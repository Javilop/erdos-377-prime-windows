# Exceptional values of a prime sum for central binomial coefficients

Javi Lopez · 23 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean guide](formal/README.md) · [Public checks](https://github.com/Javilop/erdos-377-prime-windows/actions/workflows/check.yml) · [Erdős #377](https://www.erdosproblems.com/377)

Let $B_n=\binom{2n}{n}$ and let $f(n)$ be the sum of $1/p$ over primes $p\le n$ that do not divide $B_n$. Erdős asked whether $f$ is bounded. This is a **partial result**. It limits the number of exceptions and identifies the contribution of the large primes. It gives no universal bound on the exceptional values.

## Results

Write $\gamma_0=\sum_{j\ge 2}2^{-j}\log j$.

- For fixed $m\ge 3$, consider $f(n)>\gamma_0+1/(m+1/2)$. Up to a power saving, these are exactly the $n$ whose base-$r$ digits are at most $(r-1)/2$, where $r$ is the largest prime at most $m$. Theorem 1 gives the full range of thresholds and a short interval estimate.
- For every $\varepsilon>0$, at most $O_\varepsilon(X^\varepsilon)$ integers $n\le X$ have $f(n)>1.184024400$. Theorem 2 also compares a range of level sets with the simultaneous digit condition from [Erdős #376](https://www.erdosproblems.com/376). Its error term allows an infinite set.
- As $n$ tends to infinity through all integers, the sum restricted to $\log n<p\le n$ tends to $\gamma_0$. The lower limit of $f$ is $\gamma_0$, and $\gamma_0+1/p$ is a limit point for every odd prime $p$. See Theorem 3 and Section 13.

A key step is Theorem 4. At many successive scales, powers of different primes each rule out half of a period. Even when the periods are only approximately dyadic and the phases vary, at most $1+2k$ of $2^k$ subintervals survive a good block of $k$ tests. A second moment argument supplies enough good blocks.

We use Corso and Shmerkin for intersections in fixed bases and Sander for prime exponential sums with fixed frequencies. See Section 3 and the references for earlier estimates including Mori's bound and the subsequent summation by ElonSG.

## Verification

The asymptotic proof is written in the [paper](paper.pdf). Lean covers the finite covering and carry argument. The analytic estimates and the main asymptotic theorems are outside this formalization.

| File | What to check |
| --- | --- |
| [Dyadic.lean](formal/Dyadic.lean) | Shifted residues, period perturbations, iteration over blocks |
| [Kummer.lean](formal/Kummer.lean) | Passage from a prime missing $B_n$ to the half-period test and the finite bound |
| [Audit.lean](formal/Audit.lean) and [verify.py](formal/verify.py) | Seven signatures, dependencies on axioms and rejection of altered statements |
| [certify.py](checks/certify.py) | Rational log bounds, thresholds, digit checks and nine negative controls |

Run from the root with Python 3.10 or later. Document compilation requires Tectonic or pdfLaTeX with the packages listed in the source, plus Poppler. See the [Lean guide](formal/README.md) for the separate source build and kernel replay.

```bash
shasum -a 256 -c SHA256SUMS
python3 -B checks/certify.py
bash checks/build.sh
```

The published [figure](windows.pdf) is included in the build. Its optional generator [figure.py](checks/figure.py) uses ReportLab.

## Attribution and license

Javi Lopez directed the project. OpenAI Codex contributed extensively to the research, proofs, calculations, Lean code, auditing and writing. No independent human review is claimed.

[MIT](LICENSE) for original code and [CC BY 4.0](LICENSE-DATA) for the manuscript, illustration and explanatory material. Dependencies retain their own licenses.
