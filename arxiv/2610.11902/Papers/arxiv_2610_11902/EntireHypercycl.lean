module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2610_11902.WeightEssential
public import Papers.arxiv_2610_11902.WeightSeqBasics

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.Nat.Factorial.Basic
import Papers.arxiv_2610_11902.AssocFunTheory
import Papers.arxiv_2610_11902.EntireOperatorsA

/-!
# Hypercyclicity of Differentiation on Weighted Entire Spaces (`arXiv:2610.11902`, §3.2)

Formalizes the hypercyclicity characterizations and sequence criteria in Section 3.2 of Gerhard
Schindl, *The differentiation and integration operator on weighted spaces of analytic functions in
the weight sequence setting* (`arXiv:2610.11902`):
* Extended-real `liminf` helper characterizations (`liminf_nonneg_eq_zero_iff`,
  `exists_of_one_lt_liminf`).
* Hypercyclicity of differentiation on $H^0_u(\mathbb{C})$ for arbitrary entire weights
  (`\label{hypercyclthm34fctversion}`, `hypercyclic_diff_weight_tfae`) and on
  $H^0_{v_M}(\mathbb{C})$ for log-convex weight sequences (`\label{hypercyclthm34}`,
  `hypercyclic_diff_seqWeight_tfae`), proved via the Kitai--Gethner--Shapiro criterion
  (`Dynamics.isHypercyclic_of_dense_tendsto_zero`) and Cauchy's derivative estimates.
* Gevrey sequence `liminf` behavior (`liminf_gevreySeq_div_factorial_eq_zero`,
  `not_liminf_gevreySeq_div_factorial_eq_zero`), `SeqTriangle M G^1` sufficiency
  (`liminf_factorialDiv_eq_zero_of_seqTriangle`), two-sided constant-domination invariance
  (`\label{hypercyclthmequrem}`, `liminf_factorialDiv_eq_zero_iff_of_const_bounds`), and a
  continuous hypercyclic differentiation witness (`witness_continuous_hypercyclic_diff_scaleSeq`).
* Growth-quotient criterion (`\label{hypercyclthmequlemma}`,
  `liminf_quot_gt_one_implies_liminf_factorialDiv_pos`), necessary equivalence to $G^1$ under
  strong logarithmic convexity (`\label{hypercyclthmequlemmacor}`,
  `stronglyLogConvex_hypercyclic_implies_seqEquiv`), and non-hypercyclicity witness on $G^1$
  (`witness_seqEquiv_gevreyOne_not_hypercyclic`).

## Source correspondence

* `\label{hypercyclthm34}`, `\eqref{hypercyclthmequ}` (`hypercyclic_diff_seqWeight_tfae`)
* `\label{hypercyclthm34fctversion}` (`hypercyclic_diff_weight_tfae`)
* `\label{hypercyclthmequrem}` (`liminf_factorialDiv_eq_zero_iff_of_const_bounds`,
  `counterexample_hypercyclthmequrem_literal`)
* `\label{hypercyclthmequlemma}` (`liminf_quot_gt_one_implies_liminf_factorialDiv_pos`)
* `\label{hypercyclthmequlemmacor}` (`stronglyLogConvex_hypercyclic_implies_seqEquiv`)

## Formalization Notes

* In `\label{hypercyclthmequrem}` (TeX line 1143), the displayed two-sided bound reads
  `C^{-1}M_p \le N_p \le CN_p` (citing `\eqref{equ14}`); the right-hand term `CN_p` is a
  typographical misprint for `CM_p`, formalized as `C⁻¹ * M p ≤ N p ∧ N p ≤ C * M p` in
  `liminf_factorialDiv_eq_zero_iff_of_const_bounds` with counterexample
  `counterexample_hypercyclthmequrem_literal`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Metric Set Topology

/-! ### Section 1: Extended-Real `liminf` Helpers -/

/-- A non-negative real sequence has extended-real `liminf` equal to `0` at `atTop` if and only
if it takes arbitrarily small values `< ε` past every index `N` for all `ε > 0`. -/
theorem liminf_nonneg_eq_zero_iff {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) :
    Filter.liminf (fun p : ℕ ↦ ((a p : ℝ) : EReal)) atTop = 0 ↔
      ∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ p ≥ N, a p < ε := by
  constructor
  · intro hlim ε hε N
    by_contra hnot
    push Not at hnot
    have hle : ((ε : ℝ) : EReal) ≤
        Filter.liminf (fun p : ℕ ↦ ((a p : ℝ) : EReal)) atTop :=
      Filter.le_liminf_of_le (h := Filter.eventually_atTop.mpr
        ⟨N, fun p hp ↦ EReal.coe_le_coe (hnot p hp)⟩)
    rw [hlim] at hle
    exact (EReal.coe_pos.mpr hε).not_ge hle
  · intro hfreq
    refine le_antisymm ?_ (Filter.le_liminf_of_le
      (h := Filter.Eventually.of_forall fun p ↦ EReal.coe_nonneg.mpr (ha p)))
    rw [Filter.liminf_eq]
    refine sSup_le fun b hb ↦ ?_
    by_contra hgt
    push Not at hgt
    obtain ⟨ε, hε0, hεb⟩ := EReal.exists_between_coe_real hgt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    obtain ⟨p, hpN, hpa⟩ := hfreq ε (EReal.coe_pos.mp hε0) N
    exact (EReal.coe_lt_coe hpa).not_ge (hεb.le.trans (hN p hpN))

/-- If the extended-real `liminf` of a real sequence strictly exceeds `1`, then the sequence is
eventually bounded below by `1` past some positive index `p₁ ≥ 1`. -/
theorem exists_of_one_lt_liminf {a : ℕ → ℝ}
    (h : (1 : EReal) < Filter.liminf (fun p : ℕ ↦ ((a p : ℝ) : EReal)) atTop) :
    ∃ p₁ ≥ (1 : ℕ), ∀ p > p₁, (1 : ℝ) ≤ a p := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf h)
  refine ⟨max N 1, le_max_right N 1, fun p hp ↦ ?_⟩
  have hlt := hN p (le_trans (le_max_left N 1) hp.le)
  rw [← EReal.coe_one, EReal.coe_lt_coe_iff] at hlt
  exact hlt.le

/-! ### Section 2: Hypercyclicity of Differentiation -/

private lemma isOpen_norm_eval_gt {u : ℝ → ℝ} (hu : IsEntireWeight u) (r : ℝ) :
    IsOpen {g : WeightedEntireZero u hu | r < ‖g 0‖} := by
  have hcont : Continuous (fun g : WeightedEntireZero u hu ↦ ‖g 0‖) :=
    ((evalCLM u hu 0).comp (toInftyCLM u hu)).continuous.norm
  exact isOpen_lt continuous_const hcont

private lemma clm_pow_deriv_eq_iteratedDeriv {u : ℝ → ℝ} {hu : IsEntireWeight u}
    {D : WeightedEntireZero u hu →L[ℂ] WeightedEntireZero u hu}
    (hD : ∀ f z, D f z = deriv f z) (f : WeightedEntireZero u hu) (p : ℕ) (z : ℂ) :
    (D ^ p) f z = iteratedDeriv p f z := by
  induction p generalizing z with
  | zero => simp
  | succ k ih =>
    have hfun : ((D ^ k) f : ℂ → ℂ) = iteratedDeriv k f := funext ih
    rw [pow_succ', mul_apply_eq_comp, hD, hfun, iteratedDeriv_succ]

private lemma opNorm_pow_le_pow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {A : ℝ} (hA : 1 ≤ A) (hTA : ‖T‖ ≤ A) (r : ℕ) :
    ‖T ^ r‖ ≤ A ^ r := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ContinuousLinearMap.opNorm_le_bound (T ^ r) (pow_nonneg hA0 r) fun x ↦ ?_
  induction r generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (T.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hTA (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (ih x) hA0))

private lemma norm_iteratedDeriv_zero_mul_monomial_le {u : ℝ → ℝ} (hu : IsEntireWeight u)
    (f : WeightedEntireZero u hu) (p : ℕ) :
    ‖iteratedDeriv p f 0‖ * ‖monomialZero u hu p‖ ≤ ‖f‖ * (p.factorial : ℝ) := by
  rw [norm_monomialZero, ← assocWeightSeq_eq_norm_monomial hu p]
  obtain ⟨t, ht0, htp⟩ := exists_assocWeightSeq_eq hu p
  rw [htp]
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · cases p with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
      simpa using f.norm_apply_mul_le 0
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, mul_zero]
      positivity
  · have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ))
      p htpos f.differentiable.diffContOnCl fun w hw ↦ by
        have hwn : ‖w‖ = t := by simpa [mem_sphere_zero_iff_norm] using hw
        simpa [hwn] using f.norm_apply_le w
    have hut : 0 < u t := hu.pos ht0
    have htp_pos : 0 < t ^ p := pow_pos htpos p
    calc ‖iteratedDeriv p f 0‖ * (t ^ p * u t)
        ≤ ((p.factorial : ℝ) * (‖f‖ / u t) / t ^ p) * (t ^ p * u t) := by gcongr
      _ = ‖f‖ * (p.factorial : ℝ) := by
          field_simp [hut.ne', htp_pos.ne']

private lemma deriv_monomialZero_eq {u : ℝ → ℝ} {hu : IsEntireWeight u}
    {D : WeightedEntireZero u hu →L[ℂ] WeightedEntireZero u hu}
    (hD : ∀ f z, D f z = deriv f z) (q : ℕ) :
    D (monomialZero u hu q) = (q : ℂ) • monomialZero u hu (q - 1) :=
  WeightedEntireZero.ext fun z ↦ by
    rw [hD, WeightedEntireZero.smul_apply, monomialZero_apply]
    exact (hasDerivAt_pow q z).deriv

private lemma pow_inv_factorial_smul_monomialZero {u : ℝ → ℝ} {hu : IsEntireWeight u}
    {D : WeightedEntireZero u hu →L[ℂ] WeightedEntireZero u hu}
    (hD : ∀ f z, D f z = deriv f z) (a r : ℕ) :
    (D ^ r) ((((a + r).factorial : ℕ) : ℂ)⁻¹ • monomialZero u hu (a + r)) =
      (((a.factorial : ℕ) : ℂ)⁻¹) • monomialZero u hu a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp, map_smul, show a + (r + 1) = (a + r) + 1 by ring,
      deriv_monomialZero_eq hD, smul_smul]
    have hfac_ne : (((a + r).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hstep_ne : ((a + r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hcoef : ((((a + r + 1).factorial : ℕ) : ℂ)⁻¹ * ((a + r + 1 : ℕ) : ℂ)) =
        (((a + r).factorial : ℕ) : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hfac_ne, hstep_ne]
    rw [show a + r + 1 - 1 = a + r by omega, hcoef]
    exact ih

private lemma pow_monomialZero_eq_zero_of_lt {u : ℝ → ℝ} {hu : IsEntireWeight u}
    {D : WeightedEntireZero u hu →L[ℂ] WeightedEntireZero u hu}
    (hD : ∀ f z, D f z = deriv f z) {q r : ℕ} (hqr : q < r) :
    (D ^ r) (monomialZero u hu q) = 0 := by
  induction r generalizing q with
  | zero => omega
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp, deriv_monomialZero_eq hD, map_smul]
    cases q with
    | zero => simp
    | succ m =>
      rw [show m + 1 - 1 = m by omega, ih (by omega), smul_zero]

private lemma iteratedDeriv_zero_monomialZero {u : ℝ → ℝ} {hu : IsEntireWeight u}
    {D : WeightedEntireZero u hu →L[ℂ] WeightedEntireZero u hu}
    (hD : ∀ f z, D f z = deriv f z) (m q : ℕ) :
    iteratedDeriv m (monomialZero u hu q) 0 = if m = q then (q.factorial : ℂ) else 0 := by
  rw [← clm_pow_deriv_eq_iteratedDeriv hD (monomialZero u hu q) m 0]
  rcases lt_trichotomy q m with hlt | heq | hgt
  · have hne : m ≠ q := by omega
    simp only [hne, ↓reduceIte, pow_monomialZero_eq_zero_of_lt hD hlt,
      WeightedEntireZero.zero_apply]
  · subst heq
    simp only [↓reduceIte]
    have h0 := pow_inv_factorial_smul_monomialZero hD 0 q
    rw [zero_add, map_smul, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at h0
    have hpow : (D ^ q) (monomialZero u hu q) = (q.factorial : ℂ) • monomialZero u hu 0 := by
      calc (D ^ q) (monomialZero u hu q)
          = (q.factorial : ℂ) • ((q.factorial : ℂ)⁻¹ • (D ^ q) (monomialZero u hu q)) := by
            rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)),
              one_smul]
        _ = (q.factorial : ℂ) • monomialZero u hu 0 := by rw [h0]
    rw [hpow, WeightedEntireZero.smul_apply, monomialZero_apply, pow_zero, mul_one]
  · have hne : m ≠ q := by omega
    simp only [hne, ↓reduceIte]
    have hq : (q - m) + m = q := Nat.sub_add_cancel hgt.le
    have h0 := pow_inv_factorial_smul_monomialZero hD (q - m) m
    rw [hq, map_smul] at h0
    have hpow : (D ^ m) (monomialZero u hu q) =
        ((q.factorial : ℂ) * (((q - m).factorial : ℕ) : ℂ)⁻¹) •
          monomialZero u hu (q - m) := by
      calc (D ^ m) (monomialZero u hu q)
          = (q.factorial : ℂ) • ((q.factorial : ℂ)⁻¹ • (D ^ m) (monomialZero u hu q)) := by
            rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)),
              one_smul]
        _ = (q.factorial : ℂ) • ((((q - m).factorial : ℕ) : ℂ)⁻¹ •
              monomialZero u hu (q - m)) := by rw [h0]
        _ = ((q.factorial : ℂ) * (((q - m).factorial : ℕ) : ℂ)⁻¹) •
              monomialZero u hu (q - m) := smul_smul _ _ _
    rw [hpow, WeightedEntireZero.smul_apply, monomialZero_apply,
      zero_pow (by omega : q - m ≠ 0), mul_zero]

private lemma iteratedDeriv_zero_span_eq {u : ℝ → ℝ} {hu : IsEntireWeight u}
    {D : WeightedEntireZero u hu →L[ℂ] WeightedEntireZero u hu}
    (hD : ∀ f z, D f z = deriv f z) (c : ℕ →₀ ℂ) (m : ℕ) :
    iteratedDeriv m (⇑(∑ q ∈ c.support, c q • monomialZero u hu q)) 0 =
      ∑ q ∈ c.support, c q * (if m = q then (q.factorial : ℂ) else 0) := by
  let L : WeightedEntireZero u hu →ₗ[ℂ] ℂ :=
    ((evalCLM u hu 0).toLinearMap.comp WeightedEntireZero.toInftyLinMap).comp (D ^ m).toLinearMap
  have hL : ∀ g : WeightedEntireZero u hu, L g = iteratedDeriv m g 0 := fun g ↦ by
    change (D ^ m) g 0 = iteratedDeriv m g 0
    exact clm_pow_deriv_eq_iteratedDeriv hD g m 0
  rw [← hL, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, smul_eq_mul, hL, iteratedDeriv_zero_monomialZero hD m q]

/-- `\label{hypercyclthm34fctversion}`: for an arbitrary entire weight `u` on which the
differentiation operator `D` is continuous on $H^0_u(\mathbb{C})$, `D` is hypercyclic if and
only if $\liminf_{p \to \infty} \|z^p\|_u / p! = 0$, equivalently
$\liminf_{p \to \infty} M^u_p / p! = 0$. -/
theorem hypercyclic_diff_weight_tfae {u : ℝ → ℝ} (hu : IsEntireWeight u)
    (D : WeightedEntireZero u hu →L[ℂ] WeightedEntireZero u hu)
    (hD : ∀ f z, D f z = deriv f z) :
    [ Dynamics.IsHypercyclic D,
      Filter.liminf (fun p : ℕ ↦ ((‖monomialZero u hu p‖ / (p.factorial : ℝ) : ℝ) : EReal))
        atTop = 0,
      Filter.liminf (fun p : ℕ ↦ ((assocWeightSeq u p / (p.factorial : ℝ) : ℝ) : EReal))
        atTop = 0 ].TFAE := by
  have h12 : Dynamics.IsHypercyclic D →
      Filter.liminf (fun p : ℕ ↦ ((‖monomialZero u hu p‖ / (p.factorial : ℝ) : ℝ) : EReal))
        atTop = 0 := by
    intro hHc
    by_contra hne
    rw [liminf_nonneg_eq_zero_iff fun p ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)] at hne
    push Not at hne
    obtain ⟨c, hc, N, hN⟩ := hne
    obtain ⟨f, hf⟩ := Dynamics.isHypercyclic_iff.mp hHc
    let B : ℝ := max (‖f‖ / c) (∑ k ∈ Finset.range N, ‖(D ^ k) f 0‖)
    have hB_nn : 0 ≤ B := le_max_of_le_left (div_nonneg (norm_nonneg f) hc.le)
    have hbd : ∀ p : ℕ, ‖(D ^ p) f 0‖ ≤ B := fun p ↦ by
      rcases lt_or_ge p N with hpN | hpN
      · exact (Finset.single_le_sum (f := fun k ↦ ‖(D ^ k) f 0‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hpN)).trans (le_max_right _ _)
      · have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
        have hcp : c * (p.factorial : ℝ) ≤ ‖monomialZero u hu p‖ :=
          (le_div_iff₀ hfac_pos).mp (hN p hpN)
        have hcauchy : ‖(D ^ p) f 0‖ * ‖monomialZero u hu p‖ ≤ ‖f‖ * (p.factorial : ℝ) := by
          rw [clm_pow_deriv_eq_iteratedDeriv hD f p 0]
          exact norm_iteratedDeriv_zero_mul_monomial_le hu f p
        have hmul : ‖(D ^ p) f 0‖ * (c * (p.factorial : ℝ)) ≤ ‖f‖ * (p.factorial : ℝ) :=
          (mul_le_mul_of_nonneg_left hcp (norm_nonneg _)).trans hcauchy
        have hmul_c : ‖(D ^ p) f 0‖ * c ≤ ‖f‖ :=
          le_of_mul_le_mul_right (by linarith : (‖(D ^ p) f 0‖ * c) * (p.factorial : ℝ) ≤
            ‖f‖ * (p.factorial : ℝ)) hfac_pos
        exact ((le_div_iff₀ hc).mpr hmul_c).trans (le_max_left _ _)
    let U : Set (WeightedEntireZero u hu) := {g | B + 1 < ‖g 0‖}
    have hUne : U.Nonempty := by
      refine ⟨(((B + 2 : ℝ) : ℂ)) • monomialZero u hu 0, ?_⟩
      simp only [U, Set.mem_ofPred_eq, WeightedEntireZero.smul_apply, monomialZero_apply, pow_zero,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ B + 2)]
      linarith
    rw [Dynamics.isHypercyclicVector_iff] at hf
    obtain ⟨_, hgU, p, rfl⟩ := hf.inter_open_nonempty U (isOpen_norm_eval_gt hu (B + 1)) hUne
    simp only [U, Set.mem_ofPred_eq] at hgU
    linarith [hbd p]
  have h21 : Filter.liminf (fun p : ℕ ↦ ((‖monomialZero u hu p‖ / (p.factorial : ℝ) : ℝ) : EReal))
        atTop = 0 → Dynamics.IsHypercyclic D := by
    intro hlim
    have hzero := (liminf_nonneg_eq_zero_iff fun p ↦
      div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)).mp hlim
    let A : ℝ := max ‖D‖ 1
    have hA1 : 1 ≤ A := le_max_right _ _
    have hApos : 0 < A := zero_lt_one.trans_le hA1
    have hDA : ‖D‖ ≤ A := le_max_left _ _
    let p : ℕ → ℕ := fun k ↦
      Classical.choose (hzero (A ^ k * ((k : ℝ) + 1))⁻¹ (by positivity) (2 * k))
    have hp_ge : ∀ k : ℕ, 2 * k ≤ p k := fun k ↦
      (Classical.choose_spec (hzero (A ^ k * ((k : ℝ) + 1))⁻¹ (by positivity) (2 * k))).1
    have hp_lt : ∀ k : ℕ, ‖monomialZero u hu (p k)‖ / ((p k).factorial : ℝ) <
        (A ^ k * ((k : ℝ) + 1))⁻¹ := fun k ↦
      (Classical.choose_spec (hzero (A ^ k * ((k : ℝ) + 1))⁻¹ (by positivity) (2 * k))).2
    let n : ℕ → ℕ := fun k ↦ p k - k
    have hn_ge : ∀ k : ℕ, k ≤ n k := fun k ↦ by have := hp_ge k; dsimp [n]; omega
    have hkn : ∀ k : ℕ, k + n k = p k := fun k ↦ by have := hp_ge k; dsimp [n]; omega
    let S : ℕ → WeightedEntireZero u hu → WeightedEntireZero u hu := fun k y ↦
      ∑ m ∈ Finset.range (k + 1),
        (iteratedDeriv m y 0 / (((m + n k).factorial : ℕ) : ℂ)) • monomialZero u hu (m + n k)
    let D₁ : Set (WeightedEntireZero u hu) :=
      (Submodule.span ℂ (Set.range (monomialZero u hu)) : Set (WeightedEntireZero u hu))
    have hD₁ : Dense D₁ := dense_span_monomialZero
    have hT0 : ∀ x ∈ D₁, Filter.Tendsto (fun k : ℕ ↦ (D ^ (n k)) x) Filter.atTop (𝓝 0) := by
      intro x hx
      obtain ⟨cx, hcx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (SetLike.mem_coe.mp hx)
      rw [Finsupp.sum] at hcx
      let Kx : ℕ := cx.support.sup id
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨Kx + 1, fun k hk ↦ ?_⟩)
      dsimp only
      rw [← hcx, map_sum]
      symm
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqKx : q ≤ Kx := Finset.le_sup (f := id) hq
      have hqnk : q < n k := lt_of_le_of_lt hqKx (lt_of_lt_of_le (by omega) (hn_ge k))
      rw [map_smul, pow_monomialZero_eq_zero_of_lt hD hqnk, smul_zero]
    have hS0 : ∀ y ∈ D₁, Filter.Tendsto (fun k : ℕ ↦ S k y) Filter.atTop (𝓝 0) := by
      intro y hy
      obtain ⟨cy, hcy⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (SetLike.mem_coe.mp hy)
      rw [Finsupp.sum] at hcy
      let Ky : ℕ := cy.support.sup id
      have hvanish : ∀ m : ℕ, Ky < m → iteratedDeriv m y 0 = 0 := fun m hm ↦ by
        rw [← hcy, iteratedDeriv_zero_span_eq hD cy m]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hqKy : q ≤ Ky := Finset.le_sup (f := id) hq
        have hne : m ≠ q := by omega
        simp [hne]
      have hterm_norm : ∀ k m : ℕ, m ≤ k →
          ‖((((m + n k).factorial : ℕ) : ℂ)⁻¹) • monomialZero u hu (m + n k)‖ ≤
            ((k : ℝ) + 1)⁻¹ := fun k m hmk ↦ by
        have hadd : (m + n k) + (k - m) = p k := by have := hkn k; omega
        have heq := pow_inv_factorial_smul_monomialZero hD (m + n k) (k - m)
        rw [hadd] at heq
        rw [← heq]
        have hpow_le : ‖D ^ (k - m)‖ ≤ A ^ (k - m) := opNorm_pow_le_pow D hA1 hDA (k - m)
        have hA_mono : A ^ (k - m) ≤ A ^ k := pow_le_pow_right₀ hA1 (Nat.sub_le k m)
        have hnorm_p : ‖((((p k).factorial : ℕ) : ℂ)⁻¹) • monomialZero u hu (p k)‖ =
            ‖monomialZero u hu (p k)‖ / ((p k).factorial : ℝ) := by
          rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
        calc ‖(D ^ (k - m)) ((((p k).factorial : ℕ) : ℂ)⁻¹ • monomialZero u hu (p k))‖
            ≤ ‖D ^ (k - m)‖ * ‖((((p k).factorial : ℕ) : ℂ)⁻¹) • monomialZero u hu (p k)‖ :=
              (D ^ (k - m)).le_opNorm _
          _ ≤ A ^ (k - m) * (A ^ k * ((k : ℝ) + 1))⁻¹ := by
              rw [hnorm_p]
              exact mul_le_mul hpow_le (hp_lt k).le (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
                (pow_nonneg hApos.le _)
          _ ≤ A ^ k * (A ^ k * ((k : ℝ) + 1))⁻¹ :=
              mul_le_mul_of_nonneg_right hA_mono (by positivity)
          _ = ((k : ℝ) + 1)⁻¹ := by
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hApos.ne'), one_mul]
      let C : ℝ := ∑ m ∈ Finset.range (Ky + 1), ‖iteratedDeriv m y 0‖
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hnorm_lim : Filter.Tendsto (fun k : ℕ ↦ ‖S k y‖) Filter.atTop (𝓝 0) := by
        refine squeeze_zero' (g := fun k : ℕ ↦ C * ((k : ℝ) + 1)⁻¹)
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Filter.eventually_atTop.mpr ⟨Ky, fun k hk ↦ ?_⟩) ?_
        · have hsub : Finset.range (Ky + 1) ⊆ Finset.range (k + 1) :=
            Finset.range_mono (by omega)
          have hSeq : S k y = ∑ m ∈ Finset.range (Ky + 1),
              (iteratedDeriv m y 0 / (((m + n k).factorial : ℕ) : ℂ)) •
                monomialZero u hu (m + n k) := by
            symm
            refine Finset.sum_subset hsub fun m _ hm ↦ ?_
            rw [Finset.mem_range, not_lt] at hm
            rw [hvanish m hm, zero_div, zero_smul]
          rw [hSeq]
          calc ‖∑ m ∈ Finset.range (Ky + 1),
                  (iteratedDeriv m y 0 / (((m + n k).factorial : ℕ) : ℂ)) •
                    monomialZero u hu (m + n k)‖
              ≤ ∑ m ∈ Finset.range (Ky + 1),
                  ‖(iteratedDeriv m y 0 / (((m + n k).factorial : ℕ) : ℂ)) •
                    monomialZero u hu (m + n k)‖ := norm_sum_le _ _
            _ = ∑ m ∈ Finset.range (Ky + 1), ‖iteratedDeriv m y 0‖ *
                  ‖((((m + n k).factorial : ℕ) : ℂ)⁻¹) • monomialZero u hu (m + n k)‖ := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [div_eq_mul_inv, mul_smul, norm_smul]
            _ ≤ ∑ m ∈ Finset.range (Ky + 1), ‖iteratedDeriv m y 0‖ * ((k : ℝ) + 1)⁻¹ :=
                Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
                  (hterm_norm k m (by rw [Finset.mem_range] at hm; omega)) (norm_nonneg _)
            _ = C * ((k : ℝ) + 1)⁻¹ := (Finset.sum_mul _ _ _).symm
        · have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [mul_zero] using hinv.const_mul C
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
    have hTS : ∀ y ∈ D₁, Filter.Tendsto (fun k : ℕ ↦ (D ^ (n k)) (S k y)) Filter.atTop (𝓝 y) := by
      intro y hy
      obtain ⟨cy, hcy⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (SetLike.mem_coe.mp hy)
      rw [Finsupp.sum] at hcy
      let Ky : ℕ := cy.support.sup id
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨Ky, fun k hk ↦ ?_⟩)
      symm
      dsimp only [S]
      rw [map_sum]
      have hterm : ∀ m : ℕ, (D ^ (n k))
            ((iteratedDeriv m y 0 / (((m + n k).factorial : ℕ) : ℂ)) •
              monomialZero u hu (m + n k)) =
          (iteratedDeriv m y 0 / (m.factorial : ℂ)) • monomialZero u hu m := fun m ↦ by
        rw [div_eq_mul_inv, mul_smul, map_smul, pow_inv_factorial_smul_monomialZero hD m (n k),
          ← mul_smul, ← div_eq_mul_inv]
      simp_rw [hterm]
      have hsub : Finset.range (Ky + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
      have hsum_cut : ∑ m ∈ Finset.range (k + 1),
            (iteratedDeriv m y 0 / (m.factorial : ℂ)) • monomialZero u hu m =
          ∑ m ∈ Finset.range (Ky + 1),
            (iteratedDeriv m y 0 / (m.factorial : ℂ)) • monomialZero u hu m := by
        symm
        refine Finset.sum_subset hsub fun m _ hm ↦ ?_
        rw [Finset.mem_range, not_lt] at hm
        have hvan : iteratedDeriv m y 0 = 0 := by
          rw [← hcy, iteratedDeriv_zero_span_eq hD cy m]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hqKy : q ≤ Ky := Finset.le_sup (f := id) hq
          have hne : m ≠ q := by omega
          simp [hne]
        rw [hvan, zero_div, zero_smul]
      rw [hsum_cut, ← hcy]
      have hiter : ∀ m : ℕ, iteratedDeriv m (⇑(∑ q ∈ cy.support, cy q • monomialZero u hu q)) 0 =
          ∑ q ∈ cy.support, cy q * (if m = q then (q.factorial : ℂ) else 0) :=
        iteratedDeriv_zero_span_eq hD cy
      simp_rw [hiter]
      have hexp : ∀ m ∈ Finset.range (Ky + 1),
          ((∑ q ∈ cy.support, cy q * (if m = q then (q.factorial : ℂ) else 0)) /
              (m.factorial : ℂ)) • monomialZero u hu m =
            ∑ q ∈ cy.support, (if m = q then cy q • monomialZero u hu q else 0) := fun m _ ↦ by
        rw [Finset.sum_div, Finset.sum_smul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hmq : m = q
        · subst hmq
          have hfac0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          simp [hfac0]
        · simp [hmq]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqmem : q ∈ Finset.range (Ky + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hq))
      rw [Finset.sum_eq_single_of_mem q hqmem fun m _ hmq ↦ by simp [hmq]]
      simp
    exact Dynamics.isHypercyclic_of_dense_tendsto_zero hD₁ hD₁ hT0 hS0 hTS
  have h23 : Filter.liminf (fun p : ℕ ↦ ((‖monomialZero u hu p‖ / (p.factorial : ℝ) : ℝ) : EReal))
        atTop = 0 ↔
      Filter.liminf (fun p : ℕ ↦ ((assocWeightSeq u p / (p.factorial : ℝ) : ℝ) : EReal))
        atTop = 0 := by
    simp_rw [norm_monomialZero, ← assocWeightSeq_eq_norm_monomial hu]
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-! ### Section 3: Sequence Characterization and Gevrey Witnesses -/

/-- `\label{hypercyclthm34}`: for a log-convex weight sequence `M` such that differentiation `D`
is continuous on $H^0_{v_M}(\mathbb{C})$, `D` is hypercyclic if and only if
$\liminf_{p \to \infty} \|z^p\|_{v_M} / p! = 0$, equivalently
$\liminf_{p \to \infty} M_p / p! = 0$. -/
theorem hypercyclic_diff_seqWeight_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
      WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq))
    (hD : ∀ f z, D f z = deriv f z) :
    [ Dynamics.IsHypercyclic D,
      Filter.liminf (fun p : ℕ ↦
        ((‖monomialZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) p‖ /
          (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0,
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 ].TFAE := by
  have htfae := hypercyclic_diff_weight_tfae (isEntireWeight_seqWeight hM.isWeightSeq) D hD
  simpa only [assocWeightSeq_seqWeight hM] using htfae

/-- For any Gevrey parameter `s < 1`, $\liminf_{p \to \infty} G^s_p / p! = 0$. -/
theorem liminf_gevreySeq_div_factorial_eq_zero {s : ℝ} (hs : s < 1) :
    Filter.liminf (fun p : ℕ ↦ ((gevreySeq s p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 := by
  have ha_nn : ∀ p : ℕ, 0 ≤ gevreySeq s p / (p.factorial : ℝ) := fun p ↦
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) s) (Nat.cast_nonneg _)
  rw [liminf_nonneg_eq_zero_iff ha_nn]
  have hfac_top : Filter.Tendsto (fun p : ℕ ↦ (p.factorial : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun p ↦ by exact_mod_cast Nat.self_le_factorial p)
      tendsto_natCast_atTop_atTop
  have hpow_top : Filter.Tendsto (fun p : ℕ ↦ (p.factorial : ℝ) ^ (1 - s))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hs)).comp hfac_top
  have hlim :
      Filter.Tendsto (fun p : ℕ ↦ gevreySeq s p / (p.factorial : ℝ)) Filter.atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hpow_top).congr fun p ↦ ?_
    have hfp : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    dsimp only [Function.comp_apply]
    rw [gevreySeq_apply, ← Real.rpow_neg hfp.le, neg_sub, Real.rpow_sub hfp, Real.rpow_one]
  intro ε hε N
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  exact ⟨max K N, le_max_right K N, hK (max K N) (le_max_left K N)⟩

/-- For any Gevrey parameter `s ≥ 1`, $\liminf_{p \to \infty} G^s_p / p! \ne 0$. -/
theorem not_liminf_gevreySeq_div_factorial_eq_zero {s : ℝ} (hs : 1 ≤ s) :
    Filter.liminf (fun p : ℕ ↦ ((gevreySeq s p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ≠ 0 := by
  have ha_nn : ∀ p : ℕ, 0 ≤ gevreySeq s p / (p.factorial : ℝ) := fun p ↦
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) s) (Nat.cast_nonneg _)
  intro hlim
  rw [liminf_nonneg_eq_zero_iff ha_nn] at hlim
  obtain ⟨p, _, hp⟩ := hlim 1 zero_lt_one 0
  have h1p : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hle : (p.factorial : ℝ) ≤ gevreySeq s p := by
    simpa [gevreySeq_apply] using Real.rpow_le_rpow_of_exponent_le h1p hs
  exact hp.not_ge ((one_le_div (zero_lt_one.trans_le h1p)).mpr hle)

/-- Any positive sequence satisfying `M ◁ G¹` (`SeqTriangle M (gevreySeq 1)`) satisfies
$M_p / p! \to 0$ and in particular `\eqref{hypercyclthmequ}`
($\liminf_{p \to \infty} M_p / p! = 0$, TeX line 1139). -/
theorem liminf_factorialDiv_eq_zero_of_seqTriangle {M : ℕ → ℝ} (hpos : ∀ p, 0 < M p)
    (htri : SeqTriangle M (gevreySeq 1)) :
    Filter.Tendsto (fun p : ℕ ↦ M p / (p.factorial : ℝ)) atTop (𝓝 0) ∧
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 := by
  have hG1 : ∀ p, 0 < gevreySeq 1 p := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq.pos
  obtain ⟨C, _, hbd⟩ := (seqTriangle_iff_forall_le hpos hG1).mp htri (1 / 2) (by norm_num)
  have htend : Filter.Tendsto (fun p : ℕ ↦ M p / (p.factorial : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun p : ℕ ↦ C * (1 / 2 : ℝ) ^ p)
      (fun p ↦ div_nonneg (hpos p).le (Nat.cast_nonneg _)) (fun p ↦ ?_) ?_
    · have hfp : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      have hp := hbd p
      rw [gevreySeq_one_eq_factorial] at hp
      exact (div_le_iff₀ hfp).mpr (by linarith)
    · simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  refine ⟨htend, (liminf_nonneg_eq_zero_iff
    fun p ↦ div_nonneg (hpos p).le (Nat.cast_nonneg _)).mpr fun ε hε N ↦ ?_⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
  exact ⟨max K N, le_max_right K N, hK (max K N) (le_max_left K N)⟩

/-- `\label{hypercyclthmequrem}`: two-sided constant-factor comparison
`∃ C ≥ 1, ∀ p, C⁻¹ * M p ≤ N p ∧ N p ≤ C * M p` preserves `\eqref{hypercyclthmequ}`
($\liminf_{p \to \infty} M_p / p! = 0$). -/
theorem liminf_factorialDiv_eq_zero_iff_of_const_bounds {M N : ℕ → ℝ}
    (hM : ∀ p, 0 ≤ M p) (hN : ∀ p, 0 ≤ N p)
    (hMN : ∃ C ≥ (1 : ℝ), ∀ p : ℕ, C⁻¹ * M p ≤ N p ∧ N p ≤ C * M p) :
    Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 ↔
      Filter.liminf (fun p : ℕ ↦ ((N p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 := by
  obtain ⟨C, hC1, hbd⟩ := hMN
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  rw [liminf_nonneg_eq_zero_iff fun p ↦ div_nonneg (hM p) (Nat.cast_nonneg _),
    liminf_nonneg_eq_zero_iff fun p ↦ div_nonneg (hN p) (Nat.cast_nonneg _)]
  constructor
  · intro h ε hε K
    obtain ⟨p, hpK, hlt⟩ := h (ε / C) (div_pos hε hCpos) K
    refine ⟨p, hpK, ?_⟩
    have hle : N p / (p.factorial : ℝ) ≤ C * (M p / (p.factorial : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hbd p).2 (Nat.cast_nonneg _)
    exact hle.trans_lt (by simpa [mul_div_cancel₀ _ hCpos.ne'] using
      mul_lt_mul_of_pos_left hlt hCpos)
  · intro h ε hε K
    obtain ⟨p, hpK, hlt⟩ := h (ε / C) (div_pos hε hCpos) K
    refine ⟨p, hpK, ?_⟩
    have hMp : M p ≤ C * N p := by
      have := mul_le_mul_of_nonneg_left (hbd p).1 hCpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] at this
    have hle : M p / (p.factorial : ℝ) ≤ C * (N p / (p.factorial : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hMp (Nat.cast_nonneg _)
    exact hle.trans_lt (by simpa [mul_div_cancel₀ _ hCpos.ne'] using
      mul_lt_mul_of_pos_left hlt hCpos)

/-- Positive witness: on $M = \mathrm{scaleSeq}\;G^1\;(1/2)$, differentiation is continuous and
hypercyclic on $H^0_{v_M}(\mathbb{C})$. -/
theorem witness_continuous_hypercyclic_diff_scaleSeq :
    let M := scaleSeq (gevreySeq 1) (1 / 2)
    have hM : IsLogConvexWeightSeq M :=
      isLogConvexWeightSeq_scaleSeq isLCWeightSeq_gevreyOne.isLogConvexWeightSeq (by norm_num)
    ∃ D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
        WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      (∀ f z, D f z = deriv f z) ∧ Dynamics.IsHypercyclic D := by
  let M := scaleSeq (gevreySeq 1) (1 / 2)
  have hM : IsLogConvexWeightSeq M :=
    isLogConvexWeightSeq_scaleSeq isLCWeightSeq_gevreyOne.isLogConvexWeightSeq (by norm_num)
  have hO : ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight (seqWeight M) t ≤ C * t + C := by
    refine ⟨2, by norm_num, fun t ht ↦ ?_⟩
    rw [omegaOfWeight_apply, neg_log_seqWeight]
    have hdil : assocFun (gevreySeq 1) (2 * t) = assocFun M t := by
      simpa [M] using assocFun_dilate (gevreySeq 1) (by norm_num : (0 : ℝ) < 2) t
    rw [← hdil]
    exact (assocFun_gevreyOne_le (by linarith)).trans (by linarith)
  obtain ⟨D, hD⟩ :=
    (isContinuousEntireDiff_of_omega_bigO (isLogConvexEntireWeight_seqWeight hM.isWeightSeq) hO).2
  have ha_eq : ∀ p : ℕ, M p / (p.factorial : ℝ) = (1 / 2 : ℝ) ^ p := fun p ↦ by
    simp only [M, scaleSeq_apply, gevreySeq_one_eq_factorial]
    have hfp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    field_simp [hfp]
  have hlim : Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 := by
    simp_rw [ha_eq]
    rw [liminf_nonneg_eq_zero_iff fun p ↦ pow_nonneg (by norm_num) p]
    have htend : Filter.Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) ^ p) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    intro ε hε N
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
    exact ⟨max K N, le_max_right K N, hK (max K N) (le_max_left K N)⟩
  have h13 : Dynamics.IsHypercyclic D ↔
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 :=
    (hypercyclic_diff_seqWeight_tfae hM D hD).out 1 3
  exact ⟨D, hD, h13.mpr hlim⟩

/-! ### Section 4: Quotient Lower Bound and Strong Log-Convexity Corollary -/

private lemma factorial_mul_prod_Ioc {p q : ℕ} (hpq : p ≤ q) :
    (p.factorial : ℝ) * ∏ i ∈ Finset.Ioc p q, (i : ℝ) = (q.factorial : ℝ) := by
  induction hpq with
  | refl => simp
  | @step m hm ih =>
    rw [Finset.prod_Ioc_succ_top hm, ← mul_assoc, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- `\label{hypercyclthmequlemma}`: if a positive sequence `M` satisfies
$\liminf_{p \to \infty} \mu_p / p > 1$, then $\liminf_{p \to \infty} M_p / p! > 0$ (and hence
$\liminf_{p \to \infty} M_p / p! \ne 0$). -/
theorem liminf_quot_gt_one_implies_liminf_factorialDiv_pos {M : ℕ → ℝ} (hpos : ∀ p, 0 < M p)
    (hlim : (1 : EReal) <
      Filter.liminf (fun p : ℕ ↦ ((quotSeq M p / (p : ℝ) : ℝ) : EReal)) atTop) :
    (0 : EReal) < Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ∧
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ≠ 0 := by
  obtain ⟨p₁, _, hp₁⟩ := exists_of_one_lt_liminf hlim
  set c : ℝ := M p₁ / (p₁.factorial : ℝ)
  have hc_pos : 0 < c := div_pos (hpos p₁) (Nat.cast_pos.mpr (Nat.factorial_pos p₁))
  have hlow : ∀ q > p₁, c ≤ M q / (q.factorial : ℝ) := fun q hq ↦ by
    have hpq : p₁ ≤ q := hq.le
    have hM_prod := mul_prod_Ioc_quotSeq (fun k ↦ (hpos k).ne') hpq
    have hfac_prod := factorial_mul_prod_Ioc hpq
    have hprod_le : ∏ i ∈ Finset.Ioc p₁ q, (i : ℝ) ≤ ∏ i ∈ Finset.Ioc p₁ q, quotSeq M i :=
      Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg i) fun i hi ↦ by
        have hip : p₁ < i := (Finset.mem_Ioc.mp hi).1
        have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
        simpa using (le_div_iff₀ hi_pos).mp (hp₁ i hip)
    have hq_fac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hp₁_fac_pos : (0 : ℝ) < (p₁.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p₁)
    have hmul : M p₁ * ∏ i ∈ Finset.Ioc p₁ q, (i : ℝ) ≤ M q := by
      rw [← hM_prod]
      exact mul_le_mul_of_nonneg_left hprod_le (hpos p₁).le
    calc c = (M p₁ * ∏ i ∈ Finset.Ioc p₁ q, (i : ℝ)) / (q.factorial : ℝ) := by
          rw [← hfac_prod, mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun i hi ↦
            Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hi).1; omega))]
      _ ≤ M q / (q.factorial : ℝ) := div_le_div_of_nonneg_right hmul hq_fac_pos.le
  have hle_lim : ((c : ℝ) : EReal) ≤
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop :=
    Filter.le_liminf_of_le (h := Filter.eventually_atTop.mpr
      ⟨p₁ + 1, fun q hq ↦ EReal.coe_le_coe (hlow q (by omega))⟩)
  have hpos_lim : (0 : EReal) <
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop :=
    lt_of_lt_of_le (EReal.coe_pos.mpr hc_pos) hle_lim
  exact ⟨hpos_lim, hpos_lim.ne'⟩

/-- `\label{hypercyclthmequlemmacor}`: if a strongly log-convex weight sequence `M` satisfies
$\liminf_{p \to \infty} M_p / p! = 0$, then `M` is growth-equivalent to the Gevrey sequence
`gevreySeq 1` and its ratios satisfy `c ≤ μ_p / p ≤ C` for some `0 < c < 1 < C`. -/
theorem stronglyLogConvex_hypercyclic_implies_seqEquiv {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (hSLC : IsStronglyLogConvexSeq M)
    (hlim : Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0) :
    SeqEquiv M (gevreySeq 1) ∧
      ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 1 < C ∧
        ∀ p ≥ 1, c ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ C := by
  have hbdd :
      BddAbove (Set.range fun p : ℕ ↦ if p = 0 then (0 : ℝ) else quotSeq M p / (p : ℝ)) := by
    by_contra hnb
    have htop := (hSLC.tendsto_atTop_of_not_bddAbove hM.zero_eq hnb).1
    have h2 : ((2 : ℝ) : EReal) ≤
        Filter.liminf (fun p : ℕ ↦ ((quotSeq M p / (p : ℝ) : ℝ) : EReal)) atTop :=
      Filter.le_liminf_of_le (h := (Filter.tendsto_atTop.mp htop 2).mono fun p hp ↦
        EReal.coe_le_coe hp)
    have hgt1 : (1 : EReal) <
        Filter.liminf (fun p : ℕ ↦ ((quotSeq M p / (p : ℝ) : ℝ) : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe (by norm_num : (1 : ℝ) < 2)) h2
    exact (liminf_quot_gt_one_implies_liminf_factorialDiv_pos hM.pos hgt1).2 hlim
  obtain ⟨C₀, hC₀⟩ := hbdd
  let c : ℝ := min (M 1) (1 / 2)
  let C : ℝ := max C₀ 2
  have hc_pos : 0 < c := lt_min (hM.pos 1) (by norm_num)
  have hc_lt : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hC_gt : 1 < C := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _)
  have hmono := ((isStronglyLogConvexSeq_iff_monotoneOn M).mp hSLC).2
  have hbd : ∀ p ≥ 1, c ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ C := fun p hp ↦ by
    have h1 : M 1 ≤ quotSeq M p / (p : ℝ) := by
      have hle := hmono (Set.mem_Ici.mpr (le_rfl : 1 ≤ 1)) (Set.mem_Ici.mpr hp) hp
      simpa [quotSeq_succ, hM.zero_eq] using hle
    have h2 : quotSeq M p / (p : ℝ) ≤ C₀ := by
      simpa [show p ≠ 0 by omega] using hC₀ ⟨p, rfl⟩
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
  have h21 : (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ p ≥ 1, c ≤ quotSeq M p / (p : ℝ) ∧ quotSeq M p / (p : ℝ) ≤ C) ↔
      SeqEquiv M (gevreySeq 1) :=
    (seqEquiv_gevreyOne_tfae hM).out 2 1
  have hEq : SeqEquiv M (gevreySeq 1) := h21.mp ⟨c, C, hc_pos, hc_lt.le.trans hC_gt.le, hbd⟩
  exact ⟨hEq, c, C, hc_pos, hc_lt, hC_gt, hbd⟩

/-- Negative sharpness witness: `gevreySeq 1` is growth-equivalent to itself, yet differentiation
on $H^0_{v_{G^1}}(\mathbb{C})$ is continuous and not hypercyclic. -/
theorem witness_seqEquiv_gevreyOne_not_hypercyclic :
    SeqEquiv (gevreySeq 1) (gevreySeq 1) ∧
      ∃ D : WeightedEntireZero (seqWeight (gevreySeq 1))
            (isEntireWeight_seqWeight isLCWeightSeq_gevreyOne.isWeightSeq) →L[ℂ]
          WeightedEntireZero (seqWeight (gevreySeq 1))
            (isEntireWeight_seqWeight isLCWeightSeq_gevreyOne.isWeightSeq),
        (∀ f z, D f z = deriv f z) ∧ ¬ Dynamics.IsHypercyclic D := by
  obtain ⟨D, hD⟩ := isContinuousEntireDiff_gevreyOne.2
  refine ⟨SeqEquiv.refl (gevreySeq 1), D, hD, fun hHc ↦ ?_⟩
  have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  have h13 : Dynamics.IsHypercyclic D ↔
      Filter.liminf (fun p : ℕ ↦ ((gevreySeq 1 p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 :=
    (hypercyclic_diff_seqWeight_tfae hG1 D hD).out 1 3
  exact not_liminf_gevreySeq_div_factorial_eq_zero le_rfl (h13.mp hHc)

/-- Genuine-carrier counterexample to the literal misprint `C⁻¹ M_p ≤ N_p ≤ C N_p` in
`\label{hypercyclthmequrem}` (TeX line 1143): for $M_p = 2^{-p} p!$ and $N_p = p!$, both $M$ and
$N$ are strongly log-convex weight sequences on which differentiation $D$ is continuous on
$H^0_{v_M}(\mathbb{C})$ and $H^0_{v_N}(\mathbb{C})$, the literal bound holds with $C = 1$, and
$\liminf_{p \to \infty} M_p / p! = 0$ ($D$ hypercyclic), whereas
$\liminf_{p \to \infty} N_p / p! \ne 0$ ($D$ not hypercyclic). -/
theorem counterexample_hypercyclthmequrem_literal :
    let M := scaleSeq (gevreySeq 1) (1 / 2)
    let N := gevreySeq 1
    ∃ hM : IsLogConvexWeightSeq M, ∃ hN : IsLogConvexWeightSeq N,
      IsStronglyLogConvexSeq M ∧ IsStronglyLogConvexSeq N ∧
      (∃ C ≥ (1 : ℝ), ∀ p : ℕ, C⁻¹ * M p ≤ N p ∧ N p ≤ C * N p) ∧
      Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 ∧
      Filter.liminf (fun p : ℕ ↦ ((N p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ≠ 0 ∧
      (∃ D : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) →L[ℂ]
          WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
        (∀ f z, D f z = deriv f z) ∧ Dynamics.IsHypercyclic D) ∧
      (∃ D : WeightedEntireZero (seqWeight N) (isEntireWeight_seqWeight hN.isWeightSeq) →L[ℂ]
          WeightedEntireZero (seqWeight N) (isEntireWeight_seqWeight hN.isWeightSeq),
        (∀ f z, D f z = deriv f z) ∧ ¬ Dynamics.IsHypercyclic D) := by
  let M := scaleSeq (gevreySeq 1) (1 / 2)
  let N := gevreySeq 1
  have hN : IsLogConvexWeightSeq N := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  have hM : IsLogConvexWeightSeq M := isLogConvexWeightSeq_scaleSeq hN (by norm_num)
  have hSLCN : IsStronglyLogConvexSeq N := isStronglyLogConvexSeq_gevreySeq le_rfl
  have hSLCM : IsStronglyLogConvexSeq M := isStronglyLogConvexSeq_scaleSeq hSLCN (by norm_num)
  obtain ⟨DM, hDM, hHcM⟩ := witness_continuous_hypercyclic_diff_scaleSeq
  obtain ⟨_, DN, hDN, hNotHcN⟩ := witness_seqEquiv_gevreyOne_not_hypercyclic
  have hlimM : Filter.liminf (fun p : ℕ ↦ ((M p / (p.factorial : ℝ) : ℝ) : EReal)) atTop = 0 :=
    ((hypercyclic_diff_seqWeight_tfae hM DM hDM).out 1 3).mp hHcM
  have hlimN : Filter.liminf (fun p : ℕ ↦ ((N p / (p.factorial : ℝ) : ℝ) : EReal)) atTop ≠ 0 :=
    not_liminf_gevreySeq_div_factorial_eq_zero le_rfl
  refine ⟨hM, hN, hSLCM, hSLCN, ⟨1, le_rfl, fun p ↦ ?_⟩, hlimM, hlimN,
    ⟨DM, hDM, hHcM⟩, ⟨DN, hDN, hNotHcN⟩⟩
  simp only [inv_one, one_mul, le_rfl, and_true, scaleSeq_apply]
  exact mul_le_of_le_one_left (hN.pos p).le (pow_le_one₀ (by norm_num) (by norm_num))

end Papers.arxiv_2610_11902
