# Finite dyadic half-window bounds

Use Lean and Mathlib v4.36.0, Bash and Python 3.10 or later. Dependencies are pinned by `lake-manifest.json`. From this directory, with Lean and Lake available on the path, run

```bash
export LEAN_NUM_THREADS=1
lake exe cache get Mathlib.Data.Finset.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Range Mathlib.Data.Nat.ModEq Mathlib.Data.Nat.Choose.Factorization
lake build
bash ci/check.sh
```

The check re-elaborates all three local sources in a temporary directory, verifies the seven axiom reports, and requires one type mismatch per altered statement. It also runs `leanchecker -v --fresh Audit` to replay the built module and its imports from an empty kernel environment. Logs are written to `logs/`. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. To inspect the seven expected Lean errors separately, run `lake env python3 -B verify.py --show-controls`.

## Statements

All variables in the inequalities are natural numbers unless specified. Write $B=2^k$, and let $g$ count the indices $0\le j<J$ with `good j` true.

* `HalfWindows.dyadic_bound` in `Dyadic.lean` applies to any subset of $[0,B)$ passing $(x+t_i)\bmod 2^{i+1}<2^i+2C$ for all $0\le i<k$. The cardinality is at most $1+2Ck$. Shifts $t_i$ are arbitrary, including residues representing negative shifts.
* `iterated_bound` applies this test to the digit $r=\lfloor x/B^j\rfloor\bmod B$ at every good level. Shifts may depend on the level, the test index and the entire prefix $u=\lfloor x/B^{j+1}\rfloor$. The bound is the number of occupied prefixes $\lfloor x/B^J\rfloor$ times $(1+2Ck)^g B^{J-g}$.
* `perturbed_half` and `periods_to_blocks` give $C=1$ for the actual half-period tests. At each good level $j$, for every $0\le i<k$, put $s=B^j$ and $D=2^{i+1}$. Suppose an integer $v=v_{ji}>0$ satisfies $B|Ds-v|\le v$ and $2(x\bmod v)<v$ for all $x\in S$. For a parent starting at $a=uBs$, use the shift $t=\lfloor Da/v\rfloor+2$ when $v\le Ds$ and $t=\lfloor Da/v\rfloor+1$ otherwise. Indeed for $a+rs\le x<a+(r+1)s$, the proof gives $Dx/v-1<r+t\le Dx/v+2$. The half-period test then puts the integer $r+t$ in $[D\lfloor x/v\rfloor,D\lfloor x/v\rfloor+D/2+2)$.
* `period_bound` adds the assumption $x<PB^J$ for all $x\in S$ and concludes $|S|\le P(1+2k)^g B^{J-g}$.
* `no_carry` and `missing_prime_bound` in `Kummer.lean` derive the same bound for $v_{ji}=p_{ji}^{e_{ji}}$ with $p_{ji}$ prime, $e_{ji}\ge1$, and $p_{ji}\nmid\binom{2x}{x}$ for all $x\in S$. This uses Mathlib's Kummer carry formula. The same primes may be reused at different indices.

The finite results are conditional on the supplied good levels and period approximations. The logarithmic spacing argument, selection of primes and asymptotic estimates are outside this formalization.

## Negative controls

Each altered example in a temporary copy of `Audit.lean` applies the original theorem at a changed type. A syntax error, missing import or failure in the wrong declaration does not count as a rejection. The following small examples explain the mathematical effect of each alteration. All unspecified shifts are zero.

1. Removing the initial 1 from the dyadic bound fails for $k=1,C=0,S=\{0\}$.
2. Dropping one bad-level factor fails for $k=J=1,S=\{0,1\}$ with no good level.
3. Removing the padding from the perturbed test fails for $B=4,h=2,s=1,v=4,a=r=n=0$. The shifted residue is 2.
4. Demanding zero padding in the passage to blocks fails for $k=2,J=1,S=\{0,2\}$, one good level, with periods 2 and 5. Both integers pass both tests, but a zero-padded block has at most one occupied digit.
5. Decreasing the parent count by one fails for $k=J=P=1,S=\{0\}$ with one good level and period 2.
6. Replacing nondivisibility by $p$ with nondivisibility by $p^2$ fails for $p=2,x=e=1$, since $\binom{2}{1}=2$.
7. Replacing the good-level factor by 1 fails for $k=J=P=1,S=\{0,1\}$ and one good level with $p=3,e=1$.
