module

public import Gap.Primes
public import Gap.Progression
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.NumberTheory.LucasPrimality

/-! # Two consecutive divisors of the Gerbicz example
The top index and the observation that all fifteen factors are prime
are due to Robert Gerbicz. The exact gap includes all of [n/2,n].
-/

@[expose] public section

namespace Gap

/-- A positive divisor of a product of primes is either no larger than
the largest prime or at least as large as the smallest product of a pair. -/
theorem interval {l : List ℕ} {a b d : ℕ} (ha : 1 ≤ a)
    (h : ∀ p ∈ l, Nat.Prime p) (hmax : ∀ p ∈ l, p ≤ a)
    (hpair : l.Pairwise (fun p q => b ≤ p*q)) (hd : d ∣ l.prod) (hd0 : 0 < d) :
    d ≤ a ∨ b ≤ d := by
  induction l generalizing d with
  | nil =>
    simp at hd
    exact .inl (hd ▸ ha)
  | cons p l ih =>
    rw [List.prod_cons] at hd
    obtain ⟨x,y,hx,hy,rfl⟩ := dvd_mul.mp hd
    obtain ⟨pairs,tail⟩ := List.pairwise_cons.mp hpair
    have hp := h p (List.mem_cons_self ..)
    have ht : ∀ q ∈ l, Nat.Prime q := fun q hq => h q (List.mem_cons_of_mem p hq)
    rcases (Nat.dvd_prime hp).mp hx with rfl|heq
    · rw [one_mul] at hd0 ⊢
      exact ih ht (fun q hq => hmax q (List.mem_cons_of_mem p hq)) tail hy hd0
    subst x
    by_cases he : y = 1
    · rw [he, mul_one]
      exact .inl (hmax _ (List.mem_cons_self ..))
    obtain ⟨q,hq,hqy⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨r,hr,hir⟩ := hq.prime.dvd_prod_iff.mp (dvd_trans hqy hy)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (ht r hr)).mp hir
    exact .inr ((pairs q hr).trans
      (Nat.mul_le_mul_left p (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hd0) hqy)))

namespace Gerbicz

def n := 178256013517113649496495
def lo := 89128006758556824748247
def hi := 12609208871037065127640074106443495931994183

def ps : List ℕ := [
    2122095399013257732101, 5941867117237121649883, 13712001039777973038191,
    16205092137919422681499, 19806223724123738832943, 22282001689639206187061,
    25465144788159092785213, 35651202703422729899297, 35651202703422729899299,
    44564003379278412374123, 59418671172371216498827, 59418671172371216498831,
    89128006758556824748241, 89128006758556824748243, 89128006758556824748247]

theorem all_prime : ∀ p ∈ ps, Nat.Prime p := by
  simp only [ps, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨prime_00,prime_01,prime_02,prime_03,prime_04,prime_05,prime_06,prime_07,
    prime_08,prime_09,prime_10,prime_11,prime_12,prime_13,prime_14⟩

theorem exact_product : n.choose 15 = ps.prod := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos 15)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  decide +kernel

theorem distinct : ps.Nodup ∧ ps.length = 15 := by decide +kernel

theorem endpoints : lo = (n-1)/2 ∧ hi = (n-11)/84 * ((n-5)/30) := by decide +kernel

theorem adjacent : lo ∣ n.choose 15 ∧ hi ∣ n.choose 15 ∧ lo < hi ∧
    ∀ d : ℕ, d ∣ n.choose 15 → d ≤ lo ∨ hi ≤ d := by
  rw [exact_product]
  refine ⟨by decide +kernel, by decide +kernel, by decide, fun d hd => ?_⟩
  exact interval (by decide) all_prime (by decide +kernel) (by decide +kernel)
    hd (Nat.pos_of_dvd_of_pos hd (by decide +kernel))

theorem gap {d : ℕ} (hd : d ∣ n.choose 15) :
    2*d < n ∨ n^2 < 2521*d := by
  have h := adjacent.2.2.2 d hd
  unfold lo hi at h
  unfold n
  omega

theorem schinzel {i : ℕ} (hi : i < 15) : ¬n-i ∣ n.choose 15 := by
  intro hd
  have h := adjacent.2.2.2 (n-i) hd
  unfold Gerbicz.hi n lo at h
  omega

end Gerbicz

end Gap
