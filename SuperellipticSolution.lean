module

public import EffectiveGranville.Main
import EffectiveGranville.Charts
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heights on sᴺ = f(t)

We clear the denominators of f, pass to its primitive part and apply
the additive Granville inequality. Reduced numerators give the requisite
radical bound without an integrality assumption on the ordinate.
-/

noncomputable section
namespace EffectiveSuperelliptic
open EffectiveGranville Polynomial Real

@[expose] public section
/-- Logarithmic height of a rational in reduced form with positive denominator. -/
def ratHeight (q : ℚ) : ℝ := log (max |(q.num : ℝ)| (q.den : ℝ))

/-- Sum of the logarithmic heights of the nonzero coefficients of f. -/
def polyCoeffHeightSum (f : Polynomial ℚ) : ℝ := ∑ i ∈ f.support, ratHeight (f.coeff i)
end

private theorem height_nonneg (q : ℚ) : 0 ≤ ratHeight q :=
  log_nonneg (le_max_of_le_right (by exact_mod_cast q.den_pos))

private theorem exp_height (q : ℚ) :
    exp (ratHeight q) = max |(q.num : ℝ)| (q.den : ℝ) :=
  exp_log (lt_max_of_lt_right (by exact_mod_cast q.den_pos))

private theorem denominators_le (f : ℚ[X]) (I : Finset ℕ) :
    ((∏ i ∈ I, (f.coeff i).den : ℕ) : ℝ) ≤ ∏ i ∈ I, exp (ratHeight (f.coeff i)) := by
  rw [Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => by
    rw [exp_height]
    exact le_max_right _ _

/-- The denominator of coefficient i is replaced by its numerator in the product.
Thus a single copy of the height sum controls each integral coefficient. -/
private theorem clear (f : ℚ[X]) :
    ∃ (d : ℕ) (p : ℤ[X]), 0 < d ∧ (d : ℝ) ≤ exp (polyCoeffHeightSum f) ∧
      p.map (Int.castRingHom ℚ) = C (d : ℚ) * f ∧
      ∀ i, |(p.coeff i : ℝ)| ≤ exp (polyCoeffHeightSum f) := by
  let d := ∏ i ∈ f.support, (f.coeff i).den
  let b := fun i => ∏ j ∈ f.support.erase i, (f.coeff j).den
  let z := fun i => (b i : ℤ) * (f.coeff i).num
  let p : ℤ[X] := ∑ i ∈ f.support, C (z i) * X ^ i
  have hz (i : ℕ) (hi : i ∈ f.support) : (z i : ℚ) = d * f.coeff i := by
    have he : b i * (f.coeff i).den = d := Finset.prod_erase_mul _ _ hi
    rw [← he, Nat.cast_mul]
    have hq := (div_eq_iff (by exact_mod_cast (f.coeff i).den_ne_zero :
      ((f.coeff i).den : ℚ) ≠ 0)).mp (Rat.num_div_den (f.coeff i))
    simp only [z, Int.cast_mul, Int.cast_natCast, hq]
    ring
  have hp : p.map (Int.castRingHom ℚ) = C (d : ℚ) * f := by
    conv_rhs => rhs; rw [f.as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum]
    simp only [p, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
      map_X, Int.coe_castRingHom]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hz i hi, map_mul, mul_assoc]
  refine ⟨d, p, Finset.prod_pos (fun i _ => (f.coeff i).den_pos), ?_, hp, ?_⟩
  · rw [polyCoeffHeightSum, exp_sum]
    exact denominators_le _ _
  intro i
  have h := congrArg (fun q : ℚ[X] => q.coeff i) hp
  simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul] at h
  by_cases hi : i ∈ f.support
  · have hi' : p.coeff i = z i := Int.cast_injective (α := ℚ) (h.trans (hz i hi).symm)
    rw [hi', polyCoeffHeightSum, exp_sum, ← Finset.prod_erase_mul _ _ hi]
    simp only [z, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    exact mul_le_mul (denominators_le f _) (by rw [exp_height]; exact le_max_left _ _)
      (abs_nonneg _) (by positivity)
  · rw [notMem_support_iff.mp hi, mul_zero] at h
    have h0 : p.coeff i = 0 := by exact_mod_cast h
    rw [h0, Int.cast_zero, abs_zero]
    exact (exp_pos _).le

private theorem abs_le_of_dvd {x y : ℤ} (hd : x ∣ y) (hy : y ≠ 0) :
    |(x : ℝ)| ≤ |(y : ℝ)| := by
  have h : |x| ≤ |y| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd hy
  exact_mod_cast h

private theorem primitive_bounds {p : ℤ[X]} {U : ℝ} (hp : p ≠ 0)
    (hb : ∀ i, |(p.coeff i : ℝ)| ≤ exp U) :
    |(p.content : ℝ)| ≤ exp U ∧ ∀ i, |(p.primPart.coeff i : ℝ)| ≤ exp U := by
  refine ⟨(abs_le_of_dvd (content_dvd_coeff _) (leadingCoeff_ne_zero.mpr hp)).trans
    (hb p.natDegree), ?_⟩
  intro i
  have h : p.coeff i = p.content * p.primPart.coeff i := by
    simpa only [coeff_C_mul] using congrArg (fun q : ℤ[X] => q.coeff i) p.eq_C_content_mul_primPart
  by_cases h0 : p.primPart.coeff i = 0
  · rw [h0, Int.cast_zero, abs_zero]
    exact (exp_pos _).le
  exact (abs_le_of_dvd (h.symm ▸ dvd_mul_left _ _ : p.primPart.coeff i ∣ p.coeff i)
    (by rw [h]; exact mul_ne_zero (mt content_eq_zero_iff.mp hp) h0)).trans (hb i)

/-- At a nonzero root strip all initial zero coefficients, then both
divisibilities from the rational root theorem have nonzero targets. -/
private theorem root_bound {p : ℤ[X]} {U : ℝ} (hp : p ≠ 0) (hu : 0 ≤ U)
    (hb : ∀ i, |(p.coeff i : ℝ)| ≤ exp U) (t : ℚ) (ht : aeval t p = 0) :
    ratHeight t ≤ U := by
  by_cases ht0 : t = 0
  · simpa [ht0, ratHeight] using hu
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero, sub_zero] at he hq
  rw [he, map_mul, map_pow, aeval_X] at ht
  have hroot := (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ ht0)
  have hn : t.num ∣ q.coeff 0 :=
    t.associated_num_den.1.symm.dvd.trans (num_dvd_of_is_root hroot)
  have hd : (t.den : ℤ) ∣ p.leadingCoeff := by
    apply t.associated_num_den.2.symm.dvd.trans
    apply den_dvd_of_is_root (r := t)
    rw [he, map_mul, hroot, mul_zero]
  rw [ratHeight, log_le_iff_le_exp (lt_max_of_lt_right (by exact_mod_cast t.den_pos))]
  refine max_le ((abs_le_of_dvd hn (mt X_dvd_iff.mpr hq)).trans ?_) ?_
  · have h := hb (0 + p.rootMultiplicity 0)
    conv_lhs at h => arg 1; arg 1; lhs; rw [he]
    rwa [coeff_X_pow_mul] at h
  · have h := (abs_le_of_dvd hd (leadingCoeff_ne_zero.mpr hp)).trans (hb p.natDegree)
    simpa using h

private theorem norm_bound {g : ℤ[X]} {U : ℝ} (hb : ∀ i, |(g.coeff i : ℝ)| ≤ exp U) :
    coeffNorm g ≤ (g.natDegree + 1 : ℝ) * exp U := by
  have hs : g.support ⊆ Finset.range (g.natDegree + 1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi))
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  calc
    coeffNorm g ≤ ∑ _i ∈ g.support, exp U := Finset.sum_le_sum fun i _ => hb i
    _ = (g.support.card : ℝ) * exp U := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (exp_pos _).le

private theorem norm_pos {g : ℤ[X]} (hg : g ≠ 0) : 0 < coeffNorm g := by
  have h : g.coeff g.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hg
  exact Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨_, mem_support_iff.mpr h,
    abs_pos.mpr (by exact_mod_cast h)⟩

private theorem hom_eval {g : ℤ[X]} {D : ℕ} (hD : g.natDegree ≤ D) (t : ℚ) :
    (homEval g D t.num t.den : ℚ) = (t.den : ℚ)^D * aeval t g := by
  rw [homEval, aeval_def, eval₂_eq_sum, sum_def, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : (t.den : ℚ)^D = (t.den : ℚ)^(D-i) * t.den^i := by
    rw [← pow_add, Nat.sub_add_cancel ((le_natDegree_of_mem_supp i hi).trans hD)]
  have ht := (div_eq_iff (by exact_mod_cast t.den_ne_zero : (t.den : ℚ) ≠ 0)).mp t.num_div_den
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, he, ht, mul_pow]
  change _ = _ * ((g.coeff i : ℚ) * t ^ i)
  ring

private theorem hom_bound {g : ℤ[X]} {D : ℕ} (hD : g.natDegree ≤ D) (t : ℚ) :
    |(homEval g D t.num t.den : ℝ)| ≤ coeffNorm g * exp (ratHeight t) ^ D := by
  rw [homEval, Int.cast_sum, coeffNorm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hiD := (le_natDegree_of_mem_supp i hi).trans hD
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow, Nat.abs_cast,
    exp_height, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ (t.den : ℝ)) i)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right |(t.num : ℝ)| _) (D-i))
    (by positivity) (by positivity)).trans ?_
  rw [← pow_add, Nat.add_sub_of_le hiD]

private theorem abs_nat (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Write u = r/b in lowest terms. From c V bᴺ = d rᴺ we get
|r|ᴺ ∣ |c V| and rad |V| ∣ d |r|. This handles all primes of both
scaling factors, including primes dividing the denominator of u. -/
private theorem radical_bound {V c : ℤ} {d N : ℕ} {U : ℝ} {u : ℚ}
    (hv : V ≠ 0) (hc : c ≠ 0) (hd : 0 < d) (hu : u ≠ 0)
    (hcU : |(c : ℝ)| ≤ exp U) (hdU : (d : ℝ) ≤ exp U)
    (h : (c : ℚ) * V = d * u ^ N) (hN : 2 ≤ N) :
    log (rad V.natAbs) ≤ U + (U + log |(V : ℝ)|) / N := by
  have hr : 0 < u.num.natAbs := Int.natAbs_pos.mpr (by simpa using hu)
  have hV := Int.natAbs_pos.mpr hv
  have hC := Int.natAbs_pos.mpr hc
  have he : c * V * (u.den : ℤ)^N = (d : ℤ) * u.num^N := by
    have he' : (c : ℚ) * V * (u.den : ℚ)^N = d * (u.num : ℚ)^N := by
      rw [h, mul_assoc, ← mul_pow, ← (div_eq_iff (by exact_mod_cast u.den_ne_zero :
        (u.den : ℚ) ≠ 0)).mp u.num_div_den]
    exact_mod_cast he'
  have he' := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at he'
  have hrV : u.num.natAbs ^ N ∣ c.natAbs * V.natAbs := by
    apply (u.reduced.pow N N).dvd_of_dvd_mul_right
    rw [he']
    exact dvd_mul_left _ _
  have hVr : rad V.natAbs ∣ d * u.num.natAbs := by
    apply (Nat.prod_primeFactors_dvd_iff (mul_pos hd hr).ne').mpr
    have hdvd : V.natAbs ∣ d * u.num.natAbs ^ N := by
      rw [← he']
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hsub := Nat.primeFactors_mono hdvd (mul_pos hd (pow_pos hr N)).ne'
    rwa [Nat.primeFactors_mul hd.ne' (pow_pos hr N).ne',
      Nat.primeFactors_pow _ (by omega), ← Nat.primeFactors_mul hd.ne' hr.ne'] at hsub
  have hrad : 0 < rad V.natAbs :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h1 : (rad V.natAbs : ℝ) ≤ (d : ℝ) * u.num.natAbs := by
    exact_mod_cast Nat.le_of_dvd (mul_pos hd hr) hVr
  have h2 : (u.num.natAbs : ℝ) ^ N ≤ (c.natAbs : ℝ) * V.natAbs := by
    exact_mod_cast Nat.le_of_dvd (mul_pos hC hV) hrV
  have l1 := log_le_log (by positivity) h1
  have l2 := log_le_log (by positivity) h2
  rw [log_mul (by positivity) (by positivity)] at l1
  rw [log_pow, log_mul (by positivity) (by positivity), abs_nat c, abs_nat V] at l2
  apply l1.trans
  refine add_le_add ((log_le_iff_le_exp (by positivity)).mpr hdU) ?_
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < N by omega)), mul_comm]
  exact l2.trans (add_le_add_left ((log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast hc))).mpr hcU) _)

private theorem log_hom_bound {g : ℤ[X]} {D : ℕ} (hD : g.natDegree ≤ D) (t : ℚ)
    (hv : homEval g D t.num t.den ≠ 0) (hg : g ≠ 0) :
    log |(homEval g D t.num t.den : ℝ)| ≤ log (coeffNorm g) + D * ratHeight t := by
  have h := log_le_log (abs_pos.mpr (by exact_mod_cast hv)) (hom_bound hD t)
  rwa [log_mul (norm_pos hg).ne' (by positivity), log_pow, log_exp] at h

/-- Isolate the numerical step. The remaining slope is at least one half. -/
private theorem combine {a N : ℕ} {U B L H₀ R M : ℝ}
    (hN : 2 ≤ N) (hgap : 3 ≤ a * (N - 1)) (hu : 0 ≤ U) (hb : 0 ≤ B)
    (hh : 0 ≤ H₀) (hl : L ≤ B)
    (hrad : R ≤ U + (U + (L + (↑(a * N) : ℝ) * H₀)) / N)
    (hgr : (↑(a * N) - 2 - 1/2 : ℝ) * H₀ < R + M) :
    H₀ < 2 * (B + 2 * U + M) := by
  have hs : a + 3 ≤ a * N := by rw [Nat.mul_sub, mul_one] at hgap; omega
  have hs' : (a : ℝ) + 3 ≤ (a * N : ℕ) := by exact_mod_cast hs
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hr : R ≤ U + (U + B + a * H₀) := by
    refine hrad.trans (add_le_add_right ?_ _)
    rw [div_le_iff₀ (by linarith only [hn'] : (0 : ℝ) < N), Nat.cast_mul]
    linarith only [hl, mul_le_mul_of_nonneg_left hn' (add_nonneg hu hb)]
  linarith only [hgr, hr, mul_le_mul_of_nonneg_right hs' hh]

private theorem nonzero_bound {g : ℤ[X]} {a N d : ℕ} {c : ℤ} {U : ℝ}
    (hg : g.IsPrimitive) (hs : (g.map (Int.castRingHom ℚ)).Separable)
    (hN : 2 ≤ N) (hlo : g.natDegree ≤ a * N) (hhi : a * N ≤ g.natDegree + 1)
    (hgap : 3 ≤ a * (N - 1)) (hu : 0 ≤ U) (hb : ∀ i, |(g.coeff i : ℝ)| ≤ exp U)
    (hc : c ≠ 0) (hd : 0 < d) (hcU : |(c : ℝ)| ≤ exp U) (hdU : (d : ℝ) ≤ exp U)
    (t s : ℚ) (hs0 : s ≠ 0) (he : (c : ℚ) * aeval t g = d * s ^ N) :
    let B := 1 + U + log ((g.natDegree : ℝ) + 1)
    ratHeight t < 2 * (B + 2 * U + (↑(a*N) : ℝ) * B * granvilleCutoff (a*N) 2) := by
  let B := 1 + U + log ((g.natDegree : ℝ) + 1)
  have hB : 0 ≤ B := add_nonneg (by positivity) (log_nonneg (by simp))
  have hnorm : height g ≤ B := by
    have h := log_le_log (norm_pos hg.ne_zero) (norm_bound hb)
    rw [log_mul (by positivity) (by positivity), log_exp] at h
    unfold height
    dsimp [B]
    linarith only [h]
  let D := a * N
  let V := homEval g D t.num t.den
  let u := (t.den : ℚ)^a * s
  have hy : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ hy) hs0
  have hvalue : (c : ℚ) * V = d * u ^ N := by
    dsimp only [V, D, u]
    rw [hom_eval hlo, mul_pow, ← pow_mul]
    linear_combination (t.den : ℚ)^(a*N) * he
  have hv : V ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, mul_zero] at hvalue
    exact mul_ne_zero (by positivity : (d : ℚ) ≠ 0) (pow_ne_zero _ hu0) hvalue.symm
  have hrad := radical_bound hv hc hd hu0 hcU hdU hvalue hN
  have hD : 2 ≤ D := by
    rw [Nat.mul_sub, mul_one] at hgap
    dsimp [D]
    omega
  have hgr := Descent.granville_additive Descent.strong g D hg hs hlo hhi hD
    (1/2) (by norm_num) (by norm_num) t.num t.den t.isCoprime_num_den hv
  have hH : H t.num t.den = ratHeight t := by simp [H, ratHeight]
  rw [hH, show ⌈1 / (1 / 2 : ℝ)⌉₊ = 2 by norm_num] at hgr
  refine combine (L := log (coeffNorm g)) (R := log (rad V.natAbs)) hN hgap hu hB
    (height_nonneg t) (by unfold height at hnorm; linarith only [hnorm]) ?_ ?_
  · exact hrad.trans (add_le_add_right (div_le_div_of_nonneg_right
      (add_le_add_right (log_hom_bound hlo t hv hg.ne_zero) _) (Nat.cast_nonneg _)) _)
  · exact hgr.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)) (exp_pos _).le) _)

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
      (D : ℝ) * (1 + U + log ((m : ℝ) + 1)) * granvilleCutoff D 2) := by
  let U := polyCoeffHeightSum f
  have hu : 0 ≤ U := Finset.sum_nonneg fun _ _ => height_nonneg _
  obtain ⟨d, p, hd, hdU, hp, hb⟩ := clear f
  have hdq : (d : ℚ) ≠ 0 := by positivity
  have hsep : (p.map (Int.castRingHom ℚ)).Separable := by
    rw [hp]
    exact Separable.unit_mul ((isUnit_iff_ne_zero.mpr hdq).map C) hf
  have hp0 : p ≠ 0 := by
    intro hz
    exact hsep.ne_zero (by rw [hz, Polynomial.map_zero])
  have he : aeval t p = (d : ℚ) * s ^ N := by
    rw [aeval_def, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl,
      ← eval_map, hp, eval_mul, eval_C, hpoint]
  by_cases hz : s = 0
  · rw [hz, zero_pow (by omega : N ≠ 0), mul_zero] at he
    have hr := root_bound hp0 hu hb t he
    have hl : 0 ≤ log ((f.natDegree : ℝ) + 1) := log_nonneg (by simp)
    have hpos : 0 ≤ (↑(a*N) : ℝ) * (1 + U + log ((f.natDegree : ℝ) + 1)) *
        granvilleCutoff (a*N) 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) hl)) (exp_pos _).le
    apply hr.trans_lt
    change U < 2 * (1 + U + log ((f.natDegree : ℝ) + 1) + 2 * U +
      (↑(a*N) : ℝ) * (1 + U + log ((f.natDegree : ℝ) + 1)) * granvilleCutoff (a*N) 2)
    linarith only [hu, hl, hpos]
  have hdeg : p.primPart.natDegree = f.natDegree := by
    rw [natDegree_primPart, ← natDegree_map_eq_of_injective
      (f := Int.castRingHom ℚ) Int.cast_injective p, hp, natDegree_C_mul hdq]
  have hg : (p.primPart.map (Int.castRingHom ℚ)).Separable := by
    apply hsep.of_dvd
    obtain ⟨q, hq⟩ := p.primPart_dvd
    exact ⟨q.map _, by rw [← Polynomial.map_mul, ← hq]⟩
  have he' : (p.content : ℚ) * aeval t p.primPart = d * s ^ N := by
    rw [p.eq_C_content_mul_primPart] at he
    rw [map_mul, aeval_C] at he
    exact he
  obtain ⟨hcU, hgU⟩ := primitive_bounds hp0 hb
  have Ht := nonzero_bound p.isPrimitive_primPart hg hN (by rwa [hdeg]) (by rwa [hdeg])
    hgap hu hgU (mt content_eq_zero_iff.mp hp0) hd hcU hdU t s hz he'
  rwa [hdeg] at Ht

end EffectiveSuperelliptic
