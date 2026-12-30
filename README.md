# Divisor gaps for binomial coefficients

The [research note](gap.pdf) considers a fixed lower index $k$. For every $B>1$ it gives a choice of $k$ and $\eta>0$ for which at least $c X/(\log X)^k$ integers $X\le n<2X$ have no divisor of $\binom{n}{k}$ in $[n/B,n^{1+\eta}]$, for all sufficiently large $X$. For $B=2$ one can take $k=15$.

[Bui, Naprienko, Pratt and Zaharescu](https://arxiv.org/abs/2605.21221v3) answered [Erdős problem 387](https://www.erdosproblems.com/387) and gave quantitative estimates with a growing lower index. The [proof here](gap.tex) fixes the lower index and extends the gap above $n$. Its short sum estimate uses a common dilation at every differencing step, followed by a mean square bound.

## A numerical instance

Robert Gerbicz found the top index $n=178256013517113649496495$ at $k=15$. See [page 3 of Bui et al.](https://arxiv.org/pdf/2605.21221v3#page=3). The Lean theorem [`Gap.Gerbicz.adjacent`](Gap/Gerbicz.lean) certifies the two consecutive divisors that bracket $n$.

| Divisor | Value |
| --- | ---: |
| Largest below $n$ | 89128006758556824748247 |
| Smallest above $n$ | 12609208871037065127640074106443495931994183 |

The [fifteen primality certificates](Gap/Primes.lean) use Mathlib's Lucas test. Each can be checked by the Lean kernel. The larger divisor is the product of the two smallest primes.

## What Lean proves

The formal proofs cover the numerical instance and two ingredients of the note. The covering construction for general $B$, the iteration of differencing, the sieve and the asymptotic counting argument are in the paper only.

| Module | Result |
| --- | --- |
| [Progression](Gap/Progression.lean) | A finite certificate implies the factorization and excludes small primes throughout the progression. |
| [Fifteen](Gap/Fifteen.lean) | For $n=968889969016415+2331418652362800t$, each individual factor is below $n/2$. Any larger divisor must use more than one position. |
| [Mean](Gap/Mean.lean) | Orthogonality expresses the Fourier mean square as a count of equal values. |
| [Fibers](Gap/Fibers.lean) | Clearing denominators and evaluating at a pole bounds the number of points in a fiber. |
| [Dilation](Gap/Dilation.lean) | The sum of absolute values over distinct nonzero dilations has square at most $|C|p^2|U|$, for pole set $U$ and dilation set $C$. |

## Verification

Install [Lean through elan](https://lean-lang.org/install/). The toolchain and Mathlib dependency are pinned to v4.36.0. Run these commands in the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v Gap
python3 examples.py
```

[`Audit.lean`](Audit.lean) prints the axiom dependencies of 49 theorems. The output uses only `propext`, `Classical.choice` and `Quot.sound`, or no axioms. The independent Python checks use the standard library. They test 88,543 local counts, three progressions, 9,134 finite sums and 45,652 dilations.

To regenerate `Gap/Primes.lean`, run `python3 gerbicz.py` with SymPy 1.14 installed. The witnesses are already included. Rebuilding the paper takes two runs of `pdflatex gap.tex`.
