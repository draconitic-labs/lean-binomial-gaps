module

public import Mathlib.Tactic.Primality

/-! # The prime factors of the Gerbicz example
The top index and the factorization into fifteen primes are due to Robert Gerbicz.
See H. M. Bui, S. Naprienko, K. Pratt and A. Zaharescu, arXiv:2605.21221v3, p. 3.
These witnesses can all be checked by the Lean kernel.
-/

@[expose] public section

namespace Gap.Gerbicz

theorem prime_00 : Nat.Prime 2122095399013257732101 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 5, 61, 316177, 1100283991693] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 941] },
    .lucas { root := 5, primeFactors := [2, 3, 91690332641] },
    .lucas { root := 3, primeFactors := [2, 5, 149, 991, 3881] },
    .lucas { root := 13, primeFactors := [2, 5, 97] }])

theorem prime_01 : Nat.Prime 5941867117237121649883 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 2090147, 473799778774501] },
    .lucas { root := 2, primeFactors := [2, 29, 36037] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 11, 13] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 23, 1019, 13477259] },
    .lucas { root := 2, primeFactors := [2, 1999, 3371] },
    .lucas { root := 3, primeFactors := [2, 3, 37] },
    .lucas { root := 2, primeFactors := [2, 5, 337] }])

theorem prime_02 : Nat.Prime 13712001039777973038191 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 5, 7, 29, 102980347, 65591935859] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 2451913] },
    .lucas { root := 10, primeFactors := [2, 3, 19, 283] },
    .lucas { root := 2, primeFactors := [2, 32795967929] },
    .lucas { root := 3, primeFactors := [2, 17, 241146823] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 19, 302189] },
    .lucas { root := 2, primeFactors := [2, 31, 2437] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem prime_03 : Nat.Prime 16205092137919422681499 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 69857, 4295837193843991] },
    .lucas { root := 3, primeFactors := [2, 37, 59] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 23, 6225851005571] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 211, 269, 277, 5657] },
    .lucas { root := 3, primeFactors := [2, 7, 101] }])

theorem prime_04 : Nat.Prime 19806223724123738832943 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 11, 69857, 4295837193843991] },
    .lucas { root := 3, primeFactors := [2, 37, 59] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 23, 6225851005571] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 211, 269, 277, 5657] },
    .lucas { root := 3, primeFactors := [2, 7, 101] }])

theorem prime_05 : Nat.Prime 22282001689639206187061 := by
  primality (cert := .witnesses [
    .lucas { root := 10, primeFactors := [2, 5, 1993, 41669, 57973, 231407833] },
    .lucas { root := 5, primeFactors := [2, 3, 83] },
    .lucas { root := 2, primeFactors := [2, 11, 947] },
    .lucas { root := 5, primeFactors := [2, 3, 4831] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 23] },
    .lucas { root := 10, primeFactors := [2, 3, 89, 131, 827] }])

theorem prime_06 : Nat.Prime 25465144788159092785213 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 2122095399013257732101] },
    .lucas { root := 3, primeFactors := [2, 5, 61, 316177, 1100283991693] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 941] },
    .lucas { root := 5, primeFactors := [2, 3, 91690332641] },
    .lucas { root := 3, primeFactors := [2, 5, 149, 991, 3881] },
    .lucas { root := 13, primeFactors := [2, 5, 97] }])

theorem prime_07 : Nat.Prime 35651202703422729899297 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 1993, 41669, 57973, 231407833] },
    .lucas { root := 5, primeFactors := [2, 3, 83] },
    .lucas { root := 2, primeFactors := [2, 11, 947] },
    .lucas { root := 5, primeFactors := [2, 3, 4831] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 23] },
    .lucas { root := 10, primeFactors := [2, 3, 89, 131, 827] }])

theorem prime_08 : Nat.Prime 35651202703422729899299 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 5941867117237121649883] },
    .lucas { root := 2, primeFactors := [2, 3, 2090147, 473799778774501] },
    .lucas { root := 2, primeFactors := [2, 29, 36037] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 11, 13] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 23, 1019, 13477259] },
    .lucas { root := 2, primeFactors := [2, 1999, 3371] },
    .lucas { root := 3, primeFactors := [2, 3, 37] },
    .lucas { root := 2, primeFactors := [2, 5, 337] }])

theorem prime_09 : Nat.Prime 44564003379278412374123 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 22282001689639206187061] },
    .lucas { root := 10, primeFactors := [2, 5, 1993, 41669, 57973, 231407833] },
    .lucas { root := 5, primeFactors := [2, 3, 83] },
    .lucas { root := 2, primeFactors := [2, 11, 947] },
    .lucas { root := 5, primeFactors := [2, 3, 4831] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 23] },
    .lucas { root := 10, primeFactors := [2, 3, 89, 131, 827] }])

theorem prime_10 : Nat.Prime 59418671172371216498827 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 11, 69857, 4295837193843991] },
    .lucas { root := 3, primeFactors := [2, 37, 59] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 23, 6225851005571] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 211, 269, 277, 5657] },
    .lucas { root := 3, primeFactors := [2, 7, 101] }])

theorem prime_11 : Nat.Prime 59418671172371216498831 := by
  primality (cert := .witnesses [
    .lucas { root := 11, primeFactors := [2, 5, 5941867117237121649883] },
    .lucas { root := 2, primeFactors := [2, 3, 2090147, 473799778774501] },
    .lucas { root := 2, primeFactors := [2, 29, 36037] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 11, 13] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 23, 1019, 13477259] },
    .lucas { root := 2, primeFactors := [2, 1999, 3371] },
    .lucas { root := 3, primeFactors := [2, 3, 37] },
    .lucas { root := 2, primeFactors := [2, 5, 337] }])

theorem prime_12 : Nat.Prime 89128006758556824748241 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 5, 1993, 41669, 57973, 231407833] },
    .lucas { root := 5, primeFactors := [2, 3, 83] },
    .lucas { root := 2, primeFactors := [2, 11, 947] },
    .lucas { root := 5, primeFactors := [2, 3, 4831] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 23] },
    .lucas { root := 10, primeFactors := [2, 3, 89, 131, 827] }])

theorem prime_13 : Nat.Prime 89128006758556824748243 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 7, 2122095399013257732101] },
    .lucas { root := 3, primeFactors := [2, 5, 61, 316177, 1100283991693] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 941] },
    .lucas { root := 5, primeFactors := [2, 3, 91690332641] },
    .lucas { root := 3, primeFactors := [2, 5, 149, 991, 3881] },
    .lucas { root := 13, primeFactors := [2, 5, 97] }])

theorem prime_14 : Nat.Prime 89128006758556824748247 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 44564003379278412374123] },
    .lucas { root := 2, primeFactors := [2, 22282001689639206187061] },
    .lucas { root := 10, primeFactors := [2, 5, 1993, 41669, 57973, 231407833] },
    .lucas { root := 5, primeFactors := [2, 3, 83] },
    .lucas { root := 2, primeFactors := [2, 11, 947] },
    .lucas { root := 5, primeFactors := [2, 3, 4831] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 23] },
    .lucas { root := 10, primeFactors := [2, 3, 89, 131, 827] }])

end Gap.Gerbicz
