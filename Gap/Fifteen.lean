module

public import Gap.Progression

/-!
# An explicit progression at lower index 15
-/

@[expose] public section

open Finset
namespace Gap.Fifteen

def b := 968889969016415
def M := 2331418652362800

def g (i : ℕ) := [5, 2, 3, 4, 13, 210, 11, 8, 9, 2, 5, 12, 7, 2, 3].getD i 0

private theorem checks : ∀ i : Fin 15,
    2 ≤ g i ∧ g i ∣ b - i.val ∧ g i ∣ M ∧
    ∀ p : Fin 31, Nat.Prime p.val → p.val ∣ M / g i ∧ ¬p.val ∣ (b-i.val) / g i := by
  decide +kernel

theorem certificate : Gap.Certificate 15 b M g := by
  constructor
  · decide
  · norm_num [prod_range_succ, g, Nat.factorial, List.getD]
  · intro i hi
    exact ⟨(checks ⟨i,hi⟩).2.1, (checks ⟨i,hi⟩).2.2.1⟩
  · intro i hi p hp h
    exact (checks ⟨i,hi⟩).2.2.2 ⟨p, by omega⟩ h

def n (t : ℕ) := b + M*t

theorem factorization (t : ℕ) :
    (n t).choose 15 = ∏ i ∈ range 15, piece b M g t i :=
  certificate.choose_eq t

theorem rough {p t : ℕ} (hp : Nat.Prime p) (hd : p ∣ (n t).choose 15) : 30 < p :=
  certificate.rough_choose t hp hd

theorem below_half (t : ℕ) {i : ℕ} (hi : i < 15) :
    2 * piece b M g t i < n t := by
  refine certificate.small_piece t 2 hi (checks ⟨i,hi⟩).1 ?_
  by_cases h : i = 0
  · right; rw [h]; decide
  · exact .inl h

theorem must_mix {t d : ℕ} (hd : n t ≤ 2*d) {i : ℕ} (hi : i < 15) :
    ¬d ∣ piece b M g t i :=
  certificate.across_positions t 2 (fun j hj => (checks ⟨j,hj⟩).1) (by decide) hd hi

end Gap.Fifteen
