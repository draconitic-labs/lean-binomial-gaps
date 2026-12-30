module

public import Gap.Mean
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Rational functions with finitely many simple poles

The degree bound only needs one nonzero residue at one of the distinct
poles. All the remaining coefficients may be arbitrary.
-/

@[expose] public section

open Finset Polynomial
namespace Gap
noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]

def reciprocal (U : Finset K) (a : K → K) (x : K) : K :=
  ∑ u ∈ U, a u / (x + u)

def denom (U : Finset K) : K[X] := ∏ u ∈ U, (X + C u)

def cleared (U : Finset K) (a : K → K) (b : K) : K[X] :=
  (∑ u ∈ U, C (a u) * denom (U.erase u)) - C b * denom U

omit [DecidableEq K] in
theorem denom_degree (U : Finset K) : (denom U).natDegree ≤ U.card := by
  unfold denom
  exact le_trans (natDegree_prod_le _ _) (by simp)

theorem cleared_degree (U : Finset K) (a : K → K) (b : K) :
    (cleared U a b).natDegree ≤ U.card := by
  unfold cleared
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · refine natDegree_sum_le_of_forall_le _ _ fun u _ => ?_
    exact (natDegree_C_mul_le _ _).trans ((denom_degree _).trans
      (card_le_card (erase_subset _ _)))
  · exact (natDegree_C_mul_le _ _).trans (denom_degree _)

omit [DecidableEq K] in
theorem denom_eval (U : Finset K) (x : K) :
    (denom U).eval x = ∏ u ∈ U, (x + u) := by
  simp [denom, eval_prod]

omit [DecidableEq K] in
theorem denom_at_pole {U : Finset K} {v : K} (hv : v ∈ U) :
    (denom U).eval (-v) = 0 := by
  rw [denom_eval]
  exact prod_eq_zero hv (by simp)

theorem cleared_ne {U : Finset K} {a : K → K} {v : K}
    (hv : v ∈ U) (ha : a v ≠ 0) (b : K) : cleared U a b ≠ 0 := by
  intro he
  have bot := congrArg (eval (-v)) he
  simp only [cleared, eval_sub, eval_finsetSum, eval_mul, eval_C,
    denom_at_pole hv, mul_zero, sub_zero, eval_zero] at bot
  rw [sum_eq_single_of_mem v hv] at bot
  · refine mul_ne_zero ha ?_ bot
    rw [denom_eval]
    exact prod_ne_zero_iff.mpr fun u hu => by
      simpa [neg_add_eq_zero] using (mem_erase.mp hu).1.symm
  · intro w _ hw
    rw [denom_at_pole (mem_erase.mpr ⟨Ne.symm hw, hv⟩), mul_zero]

theorem cleared_root (U : Finset K) (a : K → K) {x b : K}
    (hx : ∀ u ∈ U, x + u ≠ 0) (he : b = reciprocal U a x) :
    (cleared U a b).IsRoot x := by
  subst b
  simp only [IsRoot.def, cleared, eval_sub, eval_finsetSum, eval_mul, eval_C,
    sub_eq_zero, reciprocal, sum_mul, denom_eval]
  refine sum_congr rfl fun u hu => ?_
  conv_rhs => rw [← mul_prod_erase U (fun v => x + v) hu]
  rw [← mul_assoc, div_mul_cancel₀ _ (hx u hu)]

theorem fibers {U : Finset K} {a : K → K} {v : K} (hv : v ∈ U) (ha : a v ≠ 0)
    (T : Finset K) (ht : ∀ x ∈ T, ∀ u ∈ U, x + u ≠ 0) (b : K) :
    (T.filter fun x => b = reciprocal U a x).card ≤ U.card := by
  refine le_trans ?_ (cleared_degree U a b)
  refine le_trans ?_ (card_roots' _)
  refine le_trans ?_ (Multiset.toFinset_card_le _)
  apply card_le_card
  intro x hx
  obtain ⟨hxT, he⟩ := mem_filter.mp hx
  rw [Multiset.mem_toFinset, mem_roots (cleared_ne hv ha _)]
  exact cleared_root U a (ht x hxT) he

end
end Gap
