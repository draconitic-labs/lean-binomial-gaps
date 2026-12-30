module

public import Gap.Fibers

/-!
# Simultaneous dilation of pole offsets

This is the finite-field estimate at the end of the differencing argument.
There is no assumption on the distribution of the nonzero scaling factors.
-/

@[expose] public section

open Finset ZMod

namespace Gap
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def regular (U : Finset (ZMod p)) (c : ZMod p) : Finset (ZMod p) :=
  univ.filter fun x => ∀ u ∈ U, x + c * u ≠ 0

def complete (U : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (b c : ZMod p) : ℂ :=
  ∑ x ∈ regular U c, stdAddChar (b * ∑ u ∈ U, a u / (x + c * u))

theorem regular_iff {U : Finset (ZMod p)} {c : ZMod p} (hc : c ≠ 0) (w : ZMod p) :
    c * w ∈ regular U c ↔ w ∈ regular U 1 := by
  simp [regular, ← mul_add, hc]

theorem packet_identity (U : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (b : ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    complete U a b c = packet (regular U 1) (reciprocal U a) (b / c) := by
  have he : regular U c = (regular U 1).image (fun w => c*w) := by
    ext x
    rw [mem_image]
    constructor
    · intro hx
      have h : c * (x / c) = x := mul_div_cancel₀ x hc
      exact ⟨x / c, (regular_iff hc _).mp (by rwa [h]), h⟩
    · rintro ⟨w, hw, rfl⟩
      exact (regular_iff hc _).mpr hw
  have hi : Set.InjOn (fun w : ZMod p => c*w) ↑(regular U 1) :=
    fun _ _ _ _ h => mul_left_cancel₀ hc h
  unfold complete packet reciprocal
  rw [he, sum_image hi]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_add, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The squared sum of the moduli of the unnormalized complete sums
is bounded by the number of dilates times p² times the number of poles. -/
theorem common_dilation {U C : Finset (ZMod p)} {a : ZMod p → ZMod p}
    {v b : ZMod p} (hv : v ∈ U) (ha : a v ≠ 0) (hb : b ≠ 0)
    (hc : ∀ c ∈ C, c ≠ 0) :
    (∑ c ∈ C, ‖complete U a b c‖)^2 ≤ (C.card : ℝ) * (p^2 * U.card) := by
  have ht : ∀ x ∈ regular U 1, ∀ u ∈ U, x + u ≠ 0 := by simp [regular]
  have hf := fibers hv ha _ ht
  convert restriction (regular U 1) C _ U.card hf b hb using 2
  exact sum_congr rfl fun c h => congrArg norm (packet_identity U a b (hc c h))

end
end Gap
