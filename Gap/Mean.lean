module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Complete phases and a restriction to distinct frequencies

The character sum is unnormalized. The mean square is p times the
number of ordered collisions of f on T.
-/

@[expose] public section

open Finset ZMod ComplexConjugate
namespace Gap

variable {p : ℕ} [Fact p.Prime]

noncomputable def packet (T : Finset (ZMod p)) (f : ZMod p → ZMod p) (v : ZMod p) : ℂ :=
  ∑ w ∈ T, stdAddChar (v * f w)

theorem packet_square (T : Finset (ZMod p)) (f : ZMod p → ZMod p) (v : ZMod p) :
    ((‖packet T f v‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ T, ∑ y ∈ T, stdAddChar (v * (f x - f y)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [packet, map_sum, sum_mul, mul_sum, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, mul_add, mul_neg, sub_eq_add_neg]
  rw [sum_comm]

theorem packet_energy (T : Finset (ZMod p)) (f : ZMod p → ZMod p) :
    (∑ v : ZMod p, ‖packet T f v‖ ^ 2) =
       ∑ x ∈ T, ((T.filter fun y => f x = f y).card : ℝ) * p := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [packet_square]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card, sub_eq_zero, Complex.ofReal_mul, Complex.ofReal_natCast,
    Nat.cast_ite, Nat.cast_zero]
  rw [← sum_boole, sum_mul]
  simp

theorem packet_bound (T : Finset (ZMod p)) (f : ZMod p → ZMod p) (d : ℕ)
    (hf : ∀ z, (T.filter fun y => z = f y).card ≤ d) :
    (∑ v : ZMod p, ‖packet T f v‖ ^ 2) ≤ (p : ℝ)^2 * d := by
  rw [packet_energy]
  calc
    _ ≤ ∑ _x ∈ T, (d : ℝ) * p := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf _)) (by positivity)
    _ = T.card * ((d : ℝ) * p) := by simp
    _ ≤ (p : ℝ) * (d * p) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa [ZMod.card] using
          T.card_le_univ)) (by positivity)
    _ = _ := by ring

theorem restriction (T C : Finset (ZMod p)) (f : ZMod p → ZMod p) (d : ℕ)
    (hf : ∀ z, (T.filter fun y => z = f y).card ≤ d)
    (a : ZMod p) (ha : a ≠ 0) :
    (∑ c ∈ C, ‖packet T f (a / c)‖)^2 ≤ (C.card : ℝ) * (p^2 * d) := by
  have hinj : Set.InjOn (fun c : ZMod p => a / c) ↑C := by
    intro x _ y _ h
    simp only [div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ ha h)
  have hpart : ∑ c ∈ C, ‖packet T f (a / c)‖ ^ 2 ≤ (p : ℝ)^2 * d := by
    refine le_trans ?_ (packet_bound T f d hf)
    rw [← sum_image (f := fun v => ‖packet T f v‖^2) hinj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  have hcs := sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ))
                (fun c => ‖packet T f (a / c)‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hpart (by positivity))

end Gap
