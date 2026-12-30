module

public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Progressions with a prescribed distribution of the factors of k!

A finite check at the start of the progression suffices. The certificate
specifies exactly how every term splits at every subsequent integer.
-/

@[expose] public section

open Finset
namespace Gap

structure Certificate (k b M : ℕ) (g : ℕ → ℕ) : Prop where
  base : k < b
  size : ∏ i ∈ range k, g i = k.factorial
  cancel : ∀ i < k, g i ∣ b - i ∧ g i ∣ M
  rough : ∀ i < k, ∀ p ≤ 2*k, Nat.Prime p →
      p ∣ M / g i ∧ ¬ p ∣ (b-i) / g i

variable {k b M : ℕ} {g : ℕ → ℕ}

def piece (b M : ℕ) (g : ℕ → ℕ) (t i : ℕ) : ℕ :=
  (b-i)/g i + M/g i*t

namespace Certificate

theorem split (s : Certificate k b M g) (t : ℕ) {i : ℕ} (hi : i < k) :
    g i * piece b M g t i = b + M*t - i := by
  obtain ⟨hd, hm⟩ := s.cancel i hi
  unfold piece
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hm]
  have hb := s.base
  omega

theorem positive (s : Certificate k b M g) (t : ℕ) {i : ℕ} (hi : i < k) :
    0 < piece b M g t i := by
  have hb := s.base
  have h : 0 < g i * piece b M g t i := by rw [s.split t hi]; omega
  exact Nat.pos_of_mul_pos_left h

theorem choose_eq (s : Certificate k b M g) (t : ℕ) :
    (b + M*t).choose k = ∏ i ∈ range k, piece b M g t i := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      ← s.size, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => (s.split t (mem_range.mp hi)).symm

theorem rough_piece (s : Certificate k b M g) (t : ℕ)
    {p : ℕ} (hp : Nat.Prime p) (hp' : p ≤ 2*k) {i : ℕ} (hi : i < k) :
    ¬ p ∣ piece b M g t i := by
  obtain ⟨h, h'⟩ := s.rough i hi p hp' hp
  exact fun hdiv => h' ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h t)).mpr hdiv)

theorem rough_choose (s : Certificate k b M g) (t : ℕ) {p : ℕ}
    (hp : Nat.Prime p) (h : p ∣ (b + M*t).choose k) : 2*k < p := by
  rw [s.choose_eq t, hp.prime.dvd_finsetProd_iff] at h
  obtain ⟨i, hi, hd⟩ := h
  exact lt_of_not_ge fun hh => s.rough_piece t hp hh (mem_range.mp hi) hd

theorem small_piece (s : Certificate k b M g) (t : ℕ) (B : ℕ)
    {i : ℕ} (hi : i < k) (hg : B ≤ g i) (hs : i ≠ 0 ∨ B < g i) :
    B * piece b M g t i < b + M*t := by
  have e := s.split t hi
  rcases hs with h|h
  · have := Nat.mul_le_mul_right (piece b M g t i) hg
    have hb := s.base
    omega
  · have := Nat.mul_lt_mul_of_pos_right h (s.positive t hi)
    omega

theorem across_positions (s : Certificate k b M g) (t B : ℕ)
    (hg : ∀ i < k, B ≤ g i) (hs : B < g 0) {d : ℕ} (hd : b + M*t ≤ B*d)
    {i : ℕ} (hi : i < k) : ¬ d ∣ piece b M g t i := by
  intro h
  have hd' := Nat.le_of_dvd (s.positive t hi) h
  have hs' : i ≠ 0 ∨ B < g i := by
    by_cases he : i = 0
    · right; rwa [he]
    · exact .inl he
  exact (not_lt_of_ge (hd.trans (Nat.mul_le_mul_left B hd')))
    (s.small_piece t B hi (hg i hi) hs')

end Certificate

end Gap
