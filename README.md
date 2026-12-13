# Effective heights of rational points on superelliptic curves

For a separable polynomial $f\in\mathbb Q[X]$ of degree $m$, consider the affine curve
$s^N=f(t)$. The Lean theorem
[`EffectiveSuperelliptic.effective_rational_superelliptic`](SuperellipticSolution.lean)
bounds the height of **every rational abscissa** under the conditions

$$
N\ge 2,\qquad a\in\mathbb N,\qquad D=aN\in\{m,m+1\},\qquad a(N-1)\ge 3.
$$

For $q=x/y$ in lowest terms with $y>0$, write $h(q)=\log\max(|x|,y)$.
Put $U=\sum_{i\in\operatorname{supp} f}h(f_i)$ and $B=1+U+\log(m+1)$.
With $R(D,2)$ given explicitly by `granvilleCutoff D 2` in the
[Mathlib-only statement](SuperellipticChallenge.lean), the bound is

$$
\boxed{h(t)<2\big(B+2U+D B R(D,2)\big).}
$$

All logarithms are natural. For fixed $m,N$ this is affine in $U$.
In particular, both the absolute numerator and the positive denominator
of $t$ are bounded by the exponential of the right side. This leaves
finitely many possibilities for $t$, each with at most $N$ ordinates.
The iterated exponential multiplier makes exhaustive search impractical.

## Which curves are covered?

| Exponent $N$ | Degree $m$ | $a$ | $D$ |
|---|---|---|---|
| 2 | 5 or 6 | 3 | 6 |
| 3 | 5 or 6 | 2 | 6 |
| 4 | 3 or 4 | 1 | 4 |

These examples include genus-two hyperelliptic curves. The degree condition
allows a single extra factor at infinity in a binary form. For $N=3,m=4$,
the next multiple is 6, which would give a repeated factor at infinity.
This case is outside the theorem.

The exponent and degree hypotheses follow the superelliptic condition in
Alpöge's [comparison statements](https://alpo.ge/statements_only.tar.gz)
(`EffectiveMordellSharp.lean`). The result here is over $\mathbb Q$ with a
different explicit multiplier. The smaller numerical bound in that file,
general number fields and the smooth plane curve statement remain separate
questions.

## Proof

1. **Control the integer model.** Let $d$ be the product of the positive
   reduced denominators of the nonzero coefficients. In the coefficient
   of $p=df$ at index $i$, one denominator is replaced by the corresponding
   numerator. Hence $d$ and each absolute coefficient of $p$ are at most
   $e^U$. Write $p=cg$ with $c$ the content and $g$ primitive. The same
   bounds hold for $|c|$ and the absolute coefficients of $g$. Thus
   $1+\log\lVert g\rVert_1\le B$. The nonzero scalar preserves degree
   and separability over $\mathbb Q$.
2. **Handle roots.** If $s=0$, then $t$ is a root of $p$. For $t\ne0$,
   remove the full power of $X$ dividing $p$. The rational root theorem
   bounds $|x|$ by the absolute first nonzero coefficient and $y$ by
   the absolute leading coefficient, so $h(t)\le U$. At $t=0$ the height is zero.
3. **Control all primes.** Otherwise set $V=y^D g(x/y)\in\mathbb Z\setminus\{0\}$
   and reduce $y^a s=r/b$. Then $cVb^N=dr^N$. Since $r,b$ are coprime,
   $|r|^N$ divides $|cV|$. Every prime dividing $V$ divides $d$ or $r$,
   so the product of those distinct primes divides $d|r|$. This gives

   $$
   \log\operatorname{rad}|V|\le U+\frac{U+\log|V|}{N}
   \le 2U+B+a h(t),
   $$

   using $|V|\le\lVert g\rVert_1 e^{D h(t)}$. This includes primes
   of the scaling factors and permits a nonintegral ordinate.
4. **Use the radical inequality.** The pinned [Granville development](https://github.com/saasom/effective-granville-ridout-roth/tree/c9639a711c8d4546fa6b61c793086f47a74edbe7)
   supplies `Descent.granville_additive Descent.strong`. With error $1/2$,
   it gives $(D-5/2)h(t)<\log\operatorname{rad}|V|+D B R(D,2)$.
   Subtracting $a h(t)$ leaves coefficient $a(N-1)-5/2\ge1/2$.
   This proves the strict inequality.

## Verification

Lean 4.35.0 and both direct dependencies are pinned. From the repository root run

```sh
lake --wfail build
lake build SuperellipticChallenge
lake --wfail build SuperellipticCompare
printf 'import SuperellipticAudit\nrun_meta EffectiveSuperelliptic.Audit.sweep\n' | lake env lean --stdin
```

The default targets build the solution and [audit](SuperellipticAudit.lean).
The one intentional placeholder warning belongs to the separate challenge.
Build it before [comparison](SuperellipticCompare.lean), which reads the
compiled challenge as data and kernel-checks the theorem type and referenced
definitions. Neither the solution nor the audit imports it. The last command
walks the proof dependencies with private bodies visible. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Comparator configuration](comparator.json) · [Manual preflight workflow](.github/workflows/palomar-preflight.yml)

## Provenance

Sigurd Høystad is the author and maintainer. The cutoff definitions and
comparison procedure are adapted from the Apache-2.0 Granville development
linked above. Its proof uses OpenAI's work on Vojta's conjecture and abc.
[Formalization metadata](formalization.yaml) records those sources, the
background papers by Granville and Roth, and the roles of Gemini Neon and
GPT-6.3 Astra. No priority claim is made. [Apache-2.0 license](LICENSE).
