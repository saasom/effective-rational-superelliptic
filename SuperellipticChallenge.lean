module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Separable

/-!
# Effective rational points on superelliptic curves

All logarithms are natural. The multiplier below is the explicit Granville
cutoff, reproduced here so the statement depends only on Mathlib.
-/

@[expose] public section
noncomputable section
open Real

namespace EffectiveGranville
namespace Bounds

/-- 10⁴ times m, where the theorems take m = ⌈1/ε⌉₊. -/
def E (m : ℕ) : ℕ := 10^4 * m
/-- Power of two with exponent 10¹⁰ times the degree times E. -/
def s (d m : ℕ) : ℕ := 2^(10^10 * d * E m)
/-- Apply the base-two exponential twice to the square of s. -/
def L (d m : ℕ) : ℕ := 2^(2^(s d m ^ 2))
/-- The 200th power of L. -/
def S (d m : ℕ) : ℕ := L d m ^ 200
/-- Power of two with exponent the ceiling of twice the triple exponential of S. -/
def k (d m : ℕ) : ℕ := 2^⌈2 * exp (exp (exp (S d m)))⌉₊
/-- The square of k. -/
def Q (d m : ℕ) : ℕ := k d m ^ 2
/-- The square of Q times the ceiling of the natural exponential of k. -/
def n (d m : ℕ) : ℕ := Q d m ^ 2 * ⌈exp (k d m)⌉₊

end Bounds

/-- The height multiplier, given by the double natural exponential of Bounds.n. -/
def granvilleCutoff (d m : ℕ) : ℝ := exp (exp (Bounds.n d m))

end EffectiveGranville

namespace EffectiveSuperelliptic
open EffectiveGranville

/-- Logarithmic height of a rational in reduced form with positive denominator. -/
def ratHeight (q : ℚ) : ℝ := log (max |(q.num : ℝ)| (q.den : ℝ))

/-- Sum of the logarithmic heights of the nonzero coefficients of f. -/
def polyCoeffHeightSum (f : Polynomial ℚ) : ℝ := ∑ i ∈ f.support, ratHeight (f.coeff i)

/-- Every affine rational point on sᴺ = f(t) satisfies this strict height bound
when f is separable and its degree is aN or aN − 1 with a(N − 1) ≥ 3.
The ordinate s may be zero. No integrality assumption is made. -/
public theorem effective_rational_superelliptic (f : Polynomial ℚ) (hf : f.Separable)
    (N a : ℕ) (hN : 2 ≤ N) (hlo : f.natDegree ≤ a * N) (hhi : a * N ≤ f.natDegree + 1)
    (hgap : 3 ≤ a * (N - 1)) (t s : ℚ) (hpoint : s ^ N = f.eval t) :
    let U := polyCoeffHeightSum f
    let m := f.natDegree
    let D := a * N
    ratHeight t < 2 * (1 + U + log ((m : ℝ) + 1) + 2 * U +
      (D : ℝ) * (1 + U + log ((m : ℝ) + 1)) * granvilleCutoff D 2) := by sorry

end EffectiveSuperelliptic
