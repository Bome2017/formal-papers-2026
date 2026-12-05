module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
public import Papers.arxiv_2610_39502.BochnerDuality
public import Papers.arxiv_2610_39502.RadialPowerDual

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Existence and Optimality of `R_α` on Weighted Lebesgue Spaces `L^p_{μ₁, μ₂}(ℍ^{m+1})`

Formalizes Section 4 (`\label{ExistenceSection}`, lines 433–531) of Datta, Deshmukh, and Kumar
(`arXiv:2610.39502v1`) under standard Lean axioms:

1. **Measure equivalence & positivity**: mutual absolute continuity between `riemannianVolume` and
   `hypWeightMeasure`, and `xiKMeasure`-a.e. positivity of `distOriginXiK`.
2. **Existence Theorem (Theorem 4.1)**: `R_α` is a.e. well-defined on
   `L^p_{μ₁, μ₂}(ℍ^{m+1})` (`IsWeightedKPlaneIntegrableAt`, `eWeightedKPlaneTransform < ⊤`, and
   weighted duality bounds) for `α > 0` when `(p = 1 ∧ α - n ≤ μ₁ + μ₂)` or
   `(1 < p < ∞ ∧ (α - 1) * p.toReal < μ₁ + μ₂ + n - 1)`.
3. **Counterexamples (Examples 4.2–4.3)**: `existenceCounterexample1` (`1 ≤ p`,
   `μ₁ + μ₂ + n - 1 ≤ (α - 1) * p`), `existenceCounterexample2` (`1 ≤ p`,
   `μ₁ + μ₂ + n - 1 < (α - 1) * p`), and the sharp `ln⁻¹` variant `existenceCounterexample2Sharp`
   (`1 < p`, `μ₁ + μ₂ + n - 1 ≤ (α - 1) * p`).

## Source correspondence & errata

* Theorem 4.1: `existence_on_weightedLp_witness`,
  `existence_on_weightedLp`, `existence_on_weightedL1_boundary`,
  `norm_integral_weightedKPlaneTransform_mul_sinh_cosh_le`.
* Examples 4.2–4.3:
  `counterexample_existence_1`, `counterexample_existence_2`, `counterexample_existence_sharp`.
* **Example 4.3 (`\label{CounterExampleExistence2}`, lines 509–525) & Remark 4.4 (lines 528–531)**:
  Example 4.3 claims `existenceCounterexample2` (`ln^{1 + 1/p}`) diverges for `(μ₁ + μ₂ < α - n,
  p ≥ 1)` or `(μ₁ + μ₂ = α - n, p > 1)` with `α > 0`. In fact: (1) at `α = 1, μ₁ + μ₂ = 1 - n,
  p > 1`, `R₁ f < ∞` (`erratum_example4_3_alpha_one`); `existenceCounterexample2Sharp` (`ln^1`)
  restores `⊤`; (2) for `0 < α < 1` and `(α - 1) * p ≤ μ₁ + μ₂ + n - 1`, `R_α f < ∞`
  (`erratum_example4_3_alpha_lt_one`), and for `(α - 1) * p < μ₁ + μ₂ + n - 1`, `R_α` is
  well-defined (`existence_of_alpha_lt_one`, refuting Remark 4.4).
* Minor typos: line 446 `(μ + n)/p'` for `(μ₁ + n)/p'`, line 455 `-μ₁` for `+μ₁`, lines
  521–522 missing `^{α - 1}` on `\cosh d(0, ξ)` and `(1 - μ₂)/(2p)`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Measure Equivalence and Hypergeometric / Radial Integrability Helpers -/

private lemma ae_ne_hypOrigin (m : ℕ) :
    ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m), x ≠ hypOrigin m := by
  rw [ae_iff, show {x : HypSpace m | ¬ x ≠ hypOrigin m} = {hypOrigin m} by ext x; simp]
  exact riemannianVolume_singleton_hypSpace m (hypOrigin m)

/-- The hyperbolic Riemannian volume is absolutely continuous wrt `hypWeightMeasure m μ₁ μ₂`. -/
theorem riemannianVolume_absolutelyContinuous_hypWeightMeasure (m : ℕ) (μ₁ μ₂ : ℝ) :
    riemannianVolume (𝓡 (m + 1)) (HypSpace m) ≪ hypWeightMeasure m μ₁ μ₂ := by
  rw [hypWeightMeasure_def]
  refine withDensity_absolutelyContinuous'
    ((measurable_hypWeight m μ₁ μ₂).ennreal_ofReal.aemeasurable) ?_
  exact (ae_ne_hypOrigin m).mono fun x hx ↦
    (ENNReal.ofReal_pos.mpr (hypWeight_pos_of_ne m μ₁ μ₂ hx)).ne'

/-- `hypWeightMeasure m μ₁ μ₂` is absolutely continuous wrt the hyperbolic Riemannian volume. -/
theorem hypWeightMeasure_absolutelyContinuous_riemannianVolume (m : ℕ) (μ₁ μ₂ : ℝ) :
    hypWeightMeasure m μ₁ μ₂ ≪ riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
  rw [hypWeightMeasure_def]; exact withDensity_absolutelyContinuous _ _

/-- Strong measurability wrt `riemannianVolume` follows from `MemWeightedLpHyp`. -/
theorem aestronglyMeasurable_riemannianVolume_of_memWeightedLpHyp
    {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {m : ℕ} {p : ℝ≥0∞} {μ₁ μ₂ : ℝ} {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    AEStronglyMeasurable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
  hf.aestronglyMeasurable.mono_ac (riemannianVolume_absolutelyContinuous_hypWeightMeasure m μ₁ μ₂)

/-- Almost every `k`-plane under `xiKMeasure m k hk` has strictly positive distance from the
origin `hypOrigin m`. -/
theorem ae_distOriginXiK_pos {m k : ℕ} (hk : k ≤ m) :
    ∀ᵐ ξ ∂xiKMeasure m k hk, 0 < distOriginXiK ξ := by
  let S : Set (XiK m k) := distOriginXiK ⁻¹' Set.Iic 0
  let indS : XiK m k → ℝ≥0∞ := S.indicator fun _ ↦ 1
  have hindS : Measurable indS :=
    measurable_const.indicator (measurableSet_Iic.preimage (measurable_distOriginXiK m k))
  have h0 : ∫⁻ ξ, indS ξ ∂xiKMeasure m k hk = 0 := by
    rw [lintegral_xiKMeasure m k hk hindS]
    have hinner : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        (∫⁻ θ in Set.Ioi (0 : ℝ), indS (orthActXiK Q (stdXiKAt m k hk θ)) *
            ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k)) = 0 := fun Q ↦ by
      have hQ := (continuous_orthActXiK_right Q).comp (continuous_stdXiKAt m k hk)
      refine (setLIntegral_eq_zero_iff measurableSet_Ioi ((hindS.comp hQ.measurable).mul
        ((Real.continuous_sinh.pow (m - k)).mul
          (Real.continuous_cosh.pow k)).measurable.ennreal_ofReal)).mpr
        (Filter.Eventually.of_forall fun θ (hθ : 0 < θ) ↦ ?_)
      have hnot : orthActXiK Q (stdXiKAt m k hk θ) ∉ S := by
        change ¬ distOriginXiK (orthActXiK Q (stdXiKAt m k hk θ)) ≤ 0
        rw [distOriginXiK_orthActXiK, distOriginXiK_stdXiKAt m k hk hθ.le]; exact not_le.mpr hθ
      simp [indS, indicator_of_notMem hnot]
    simp [hinner]
  rw [lintegral_eq_zero_iff hindS] at h0
  filter_upwards [h0] with ξ hξ; by_contra hnot
  have hmem : ξ ∈ S := not_lt.mp hnot; simp [indS, hmem] at hξ

private lemma exists_bound_ordinaryHypergeometric_Ico {a b c : ℝ}
    (hc : 0 < c) (hcab : 0 < c - a - b) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, |ordinaryHypergeometric a b c t| ≤ M := by
  have htend := Real.tendsto_ordinaryHypergeometric_one_left (fun n : ℕ ↦ by positivity) hcab
  set L : ℝ := Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))
  obtain ⟨δ, hδ_lt, hδ_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (htend (Metric.ball_mem_nhds L one_pos))
  set δ' : ℝ := max (1 / 2) δ
  have hcont : ContinuousOn (ordinaryHypergeometric a b c : ℝ → ℝ) (Set.Icc 0 δ') :=
    (Hypergeometric.contDiffOn_ordinaryHypergeometric a b c (n := ⊤)).continuousOn.mono
      fun t ht ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt ht.2 (max_lt (by norm_num) hδ_lt)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := δ')).bddAbove_image hcont.abs
  refine ⟨max 1 (max M₀ (|L| + 1)), by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt t δ' with hle | hgt
  · exact (hM₀ ⟨t, ⟨ht.1, hle⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have := (abs_sub_abs_le_abs_sub (ordinaryHypergeometric a b c t) L).trans
      (hδ_sub ⟨lt_of_le_of_lt (le_max_right _ _) hgt, ht.2⟩).le
    exact (by linarith : |ordinaryHypergeometric a b c t| ≤ |L| + 1).trans
      ((le_max_right _ _).trans (le_max_right _ _))

private lemma sinh_le_cosh_one_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.sinh r ≤ Real.cosh 1 * r := by
  have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 r)
    Real.continuous_sinh.continuousOn
    (fun x _ ↦ (Real.hasDerivAt_sinh x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(Real.hasDerivAt_sinh x).deriv]
      exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (interior_subset hx).1, abs_one]
                                      exact (interior_subset hx).2.trans hr1))
    0 (left_mem_Icc.mpr hr0) r (right_mem_Icc.mpr hr0) hr0
  simpa only [Real.sinh_zero, sub_zero] using hmvt

private lemma exp_div_four_le_sinh {r : ℝ} (hr : 1 ≤ r) : Real.exp r / 4 ≤ Real.sinh r := by
  rw [Real.sinh_eq]
  have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hneg : Real.exp (-r) ≤ Real.exp r / 2 := by
    have hexp_neg2 : Real.exp (-(2 * r)) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ zero_lt_two (hexp2.trans (Real.exp_le_exp.mpr (by linarith)))
    rw [show Real.exp (-r) = Real.exp r * Real.exp (-(2 * r)) by
      rw [← Real.exp_add]; congr 1; ring]
    linarith [mul_le_mul_of_nonneg_left hexp_neg2 (Real.exp_pos r).le]
  linarith

private lemma rpow_le_max_mul_of_le {c₁ c₂ v x A : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hx : 0 < x) (hlo : c₁ * x ≤ v) (hhi : v ≤ c₂ * x) :
    v ^ A ≤ max (c₁ ^ A) (c₂ ^ A) * x ^ A := by
  have hv : 0 < v := lt_of_lt_of_le (mul_pos hc₁ hx) hlo
  rcases le_or_gt 0 A with hA | hA
  · refine (Real.rpow_le_rpow hv.le hhi hA).trans ?_
    rw [Real.mul_rpow hc₂.le hx.le]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _)
  · refine (Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hx) hlo hA.le).trans ?_
    rw [Real.mul_rpow hc₁.le hx.le]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _)

private lemma min_mul_rpow_le_of_le {c₁ c₂ v x A : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hx : 0 < x) (hlo : c₁ * x ≤ v) (hhi : v ≤ c₂ * x) :
    min (c₁ ^ A) (c₂ ^ A) * x ^ A ≤ v ^ A := by
  have hv : 0 < v := lt_of_lt_of_le (mul_pos hc₁ hx) hlo
  rcases le_or_gt 0 A with hA | hA
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx.le _)).trans ?_
    rw [← Real.mul_rpow hc₁.le hx.le]; exact Real.rpow_le_rpow (mul_pos hc₁ hx).le hlo hA
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx.le _)).trans ?_
    rw [← Real.mul_rpow hc₂.le hx.le]; exact Real.rpow_le_rpow_of_nonpos hv hhi hA.le

private lemma lintegral_Ioi_sinh_mul_cosh_lt_top {A B : ℝ} (hA : -1 < A) (hAB : A + B < 0) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh r ^ A * Real.cosh r ^ B) < ⊤ := by
  have hsm_all : ∀ s : Set ℝ, AEStronglyMeasurable
      (fun r : ℝ ↦ Real.sinh r ^ A * Real.cosh r ^ B) (volume.restrict s) := fun _ ↦
    ((Real.continuous_sinh.measurable.pow_const _).mul
      (Real.continuous_cosh.measurable.pow_const _)).aestronglyMeasurable
  have hint_01 : IntegrableOn (fun r : ℝ ↦ Real.sinh r ^ A * Real.cosh r ^ B) (Set.Ioc 0 1) := by
    let C₁ : ℝ := max (1 ^ A) (Real.cosh 1 ^ A) * max (1 ^ B) (Real.cosh 1 ^ B)
    refine (((intervalIntegral.intervalIntegrable_rpow' hA).1).const_mul C₁).mono' (hsm_all _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hshA := rpow_le_max_mul_of_le (A := A) zero_lt_one (Real.cosh_pos 1) hr.1
      (by simpa using Real.self_le_sinh_iff.mpr hr.1.le) (sinh_le_cosh_one_mul hr.1.le hr.2)
    have hchB := rpow_le_max_mul_of_le (v := Real.cosh r) (A := B) zero_lt_one
      (Real.cosh_pos 1) zero_lt_one (by simp [Real.one_le_cosh r])
      (by rw [mul_one]; exact Real.cosh_le_cosh.mpr (by
            rw [abs_of_pos hr.1, abs_one]; exact hr.2))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sinh_pos_iff.mpr hr.1).le _)
      (Real.rpow_nonneg (Real.cosh_pos r).le _))]
    refine (mul_le_mul hshA hchB (Real.rpow_nonneg (Real.cosh_pos r).le _)
      (mul_nonneg (le_max_of_le_left (by positivity)) (Real.rpow_nonneg hr.1.le _))).trans_eq
      (by nth_rw 2 [Real.one_rpow B]; rw [mul_one]; dsimp [C₁]; ring)
  have hint_1inf : IntegrableOn (fun r : ℝ ↦ Real.sinh r ^ A * Real.cosh r ^ B) (Set.Ioi 1) := by
    let C₂ : ℝ := max ((4 : ℝ)⁻¹ ^ A) (1 ^ A) * max ((2 : ℝ)⁻¹ ^ B) (1 ^ B)
    refine ((integrableOn_exp_mul_Ioi hAB 1).const_mul C₂).mono' (hsm_all _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hexp_pos := Real.exp_pos r; have hneg_pos := Real.exp_pos (-r)
    have hshA := rpow_le_max_mul_of_le (A := A) (by norm_num : (0 : ℝ) < 4⁻¹) zero_lt_one
      hexp_pos (by simpa [div_eq_mul_inv, mul_comm] using exp_div_four_le_sinh hr.le)
      (by rw [Real.sinh_eq]; linarith)
    have hchB := rpow_le_max_mul_of_le (v := Real.cosh r) (A := B)
      (by norm_num : (0 : ℝ) < 2⁻¹) zero_lt_one hexp_pos (by rw [Real.cosh_eq]; linarith)
      (by rw [Real.cosh_eq, one_mul]; linarith [Real.exp_le_exp.mpr (by linarith : -r ≤ r)])
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sinh_pos_iff.mpr
      (by linarith)).le _) (Real.rpow_nonneg (Real.cosh_pos r).le _))]
    refine (mul_le_mul hshA hchB (Real.rpow_nonneg (Real.cosh_pos r).le _)
      (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add hexp_pos, ← Real.exp_mul, mul_comm r (A + B)]
  refine (setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_).trans_lt
    (Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1) ▸
      hint_01.union hint_1inf).hasFiniteIntegral
  rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (Real.sinh_pos_iff.mpr hr).le _) (Real.rpow_nonneg (Real.cosh_pos r).le _))]

/-! ### 2. Theorem 4.1 (`ExistenceTheorem`): Well-Definedness on `L^p_{μ₁, μ₂}(ℍ^{m+1})` -/

private lemma hypDist_pos_of_ne {m : ℕ} {x : HypSpace m} (hx : x ≠ hypOrigin m) :
    0 < hypDist (hypOrigin m) x :=
  lt_of_le_of_ne (hypDist_nonneg _ _) fun h ↦ hx (hypDist_eq_zero.mp h.symm).symm

private lemma tanh_rpow_le_one {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : Real.tanh x ^ t ≤ 1 := by
  have hnn : 0 ≤ Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le
  exact Real.rpow_le_one hnn ((Real.abs_tanh_lt_one x).le.trans' (le_abs_self _)) ht

private lemma ordinaryHypergeometric_tanh_sq_le {a b c M : ℝ}
    (hM : ∀ t ∈ Set.Ico (0 : ℝ) 1, |ordinaryHypergeometric a b c t| ≤ M) (x : ℝ) :
    ordinaryHypergeometric a b c (Real.tanh x ^ 2) ≤ M :=
  (le_abs_self _).trans (hM _ ⟨sq_nonneg _, (sq_lt_one_iff_abs_lt_one _).mpr
    (Real.abs_tanh_lt_one _)⟩)

private lemma dualGammaConst_pos {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α γ₁ μ₁ : ℝ} (hα : 0 < α) (hγ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < γ₁ + μ₁) :
    0 < (1 / 2 : ℝ) * (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) *
      (Real.Gamma (((γ₁ + μ₁) + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
        Real.Gamma (((γ₁ + μ₁) + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)) :=
  mul_pos (mul_pos (by norm_num) (div_pos (mul_pos (sphereArea_pos hk1)
    (sphereArea_pos (by omega))) (sphereArea_pos (Nat.le_add_left 1 m))))
    (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))

private lemma sinh_cosh_mul_cosh_rpow_eq_hypWeight_mul_tanh {m k : ℕ} {α γ₁ γ₂ μ₁ μ₂ b : ℝ}
    (hb : γ₁ + γ₂ = -b) {x : HypSpace m} (hx : x ≠ hypOrigin m) :
    Real.sinh (hypDist (hypOrigin m) x) ^ (γ₁ + μ₁ + α - (k : ℝ)) *
        Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ + μ₂ - α + (k : ℝ)) *
        Real.cosh (hypDist (hypOrigin m) x) ^ b =
      hypWeight m μ₁ μ₂ x * Real.tanh (hypDist (hypOrigin m) x) ^ (γ₁ + α - (k : ℝ)) := by
  have hsh := Real.sinh_pos_iff.mpr (hypDist_pos_of_ne hx)
  have hch := Real.cosh_pos (hypDist (hypOrigin m) x)
  rw [hypWeight_def, Real.tanh_eq_sinh_div_cosh, Real.div_rpow hsh.le hch.le, div_eq_mul_inv,
    ← Real.rpow_neg hch.le,
    show γ₁ + μ₁ + α - (k : ℝ) = μ₁ + (γ₁ + α - (k : ℝ)) by ring, Real.rpow_add hsh,
    mul_assoc (Real.sinh _ ^ _ * _), ← Real.rpow_add hch,
    show γ₂ + μ₂ - α + (k : ℝ) + b = μ₂ + -(γ₁ + α - (k : ℝ)) by linarith, Real.rpow_add hch]
  ring

private lemma existence_of_eDual_bound {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ : ℝ)
    {p : ℝ≥0∞} {γ₁ γ₂ C : ℝ}
    (hbound : ∀ {g : HypSpace m → ℝ}, MemWeightedLpHyp m p μ₁ μ₂ g →
      ∫⁻ x, ‖g x‖ₑ * eDualWeightedKPlaneTransform hk α
          (radialXiKOf fun s ↦ ENNReal.ofReal (s ^ (γ₁ + μ₁) * (1 + s ^ 2) ^ ((γ₂ + μ₂) / 2))) x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) ≤
        ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ g)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    (∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ *
        ENNReal.ofReal (Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
          Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂)) ∂xiKMeasure m k hk ≤
      ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f) ∧
    (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
    (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤) := by
  let Φ : XiK m k → ℝ≥0∞ :=
    radialXiKOf fun s ↦ ENNReal.ofReal (s ^ (γ₁ + μ₁) * (1 + s ^ 2) ^ ((γ₂ + μ₂) / 2))
  have hΦ_eq : ∀ ξ : XiK m k, Φ ξ = ENNReal.ofReal (Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
      Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂)) := fun ξ ↦ by
    dsimp only [Φ]; rw [radialXiKOf_apply,
      show 1 + Real.sinh (distOriginXiK ξ) ^ 2 = Real.cosh (distOriginXiK ξ) ^ 2 by
        linarith [Real.cosh_sq_sub_sinh_sq (distOriginXiK ξ)],
      ← Real.rpow_natCast (Real.cosh _) 2, ← Real.rpow_mul (Real.cosh_pos _).le]
    congr 2; push_cast; ring
  have hΦ_meas : Measurable Φ := measurable_radialXiKOf (((measurable_id.pow_const _).mul
    ((continuous_const.add (continuous_id.pow 2)).measurable.pow_const _)).ennreal_ofReal)
  have hΦ_pos : ∀ᵐ ξ ∂xiKMeasure m k hk, 0 < Φ ξ := (ae_distOriginXiK_pos hk).mono fun ξ hξ ↦ by
    rw [hΦ_eq ξ, ENNReal.ofReal_pos]
    exact mul_pos (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr hξ) _)
      (Real.rpow_pos_of_pos (Real.cosh_pos _) _)
  have hf_sm := aestronglyMeasurable_riemannianVolume_of_memWeightedLpHyp hf
  have hdu := lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable hk1 hk α
    hf_sm.eNorm hΦ_meas.aemeasurable
  have h_le := hbound hf.norm; simp_rw [eNorm_norm] at h_le
  rw [show weightedELpNormHyp m p μ₁ μ₂ (fun x ↦ ‖f x‖) = weightedELpNormHyp m p μ₁ μ₂ f from
    eLpNorm_norm f hf.aestronglyMeasurable] at h_le
  have hlhs_le := (lintegral_congr fun ξ ↦ by rw [hΦ_eq ξ]).le.trans (hdu ▸ h_le)
  have hae_int := ae_isWeightedKPlaneIntegrableAt_of_eDual_lintegral_lt_top hk1 hk α
    hf_sm hΦ_meas.aemeasurable hΦ_pos
    (lt_of_le_of_lt h_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))
  refine ⟨hlhs_le, hae_int, ?_⟩
  filter_upwards [hae_int, ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk
    hf_sm.ae_eq_mk.symm] with ξ hξ_int hξ_f
  exact (isWeightedKPlaneIntegrableAt_iff_eWeightedKPlaneTransform_lt_top hk1 α
    (hf_sm.stronglyMeasurable_mk.aestronglyMeasurable.congr hξ_f)).mp hξ_int

/-- Weighted `L^p_{μ₁, μ₂}` existence of `R_α` for `1 < p < ∞` and general `α > 0`:
for `1 ≤ k ≤ m`, `α > 0`, `1 < p < ∞`, and `(α - 1) * p.toReal < μ₁ + μ₂ + (m + 1) - 1`, there
exist `γ₁, γ₂ : ℝ` and `C > 0` witnessing the `L^p_{μ₁, μ₂}` duality bound and a.e.
well-definedness of `R_α f`. -/
theorem existence_on_weightedLp_of_one_lt {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (hp_lt : (α - 1) * p.toReal < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) :
    ∃ γ₁ γ₂ C : ℝ, 0 < C ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E},
        MemWeightedLpHyp m p μ₁ μ₂ f →
        (∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ *
            ENNReal.ofReal (Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
              Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂)) ∂xiKMeasure m k hk ≤
          ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤)) := by
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set p0 : ℝ := p.toReal
  have hp0_gt1 : 1 < p0 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_toReal hp_top] at hp1
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hp_ne0 hp_top)).mp hp1
  set q0 : ℝ := p0 / (p0 - 1)
  have hpq : p0.HolderConjugate q0 := Real.holderConjugate_iff.mpr ⟨hp0_gt1, by
    dsimp only [q0]; field_simp [show p0 ≠ 0 by linarith, show p0 - 1 ≠ 0 by linarith]; ring⟩
  have hq0_pos : 0 < q0 := by linarith [hpq.symm.lt]
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  set γ₁ : ℝ := max ((k : ℝ) - nR - μ₁) ((k : ℝ) - α - (μ₁ + nR) / q0) + 1
  set γ₂ : ℝ := ((α - nR - μ₁ - μ₂) + (1 - μ₁ - μ₂ - nR) / q0) / 2 - γ₁
  have hγ₁_gt1 : (k : ℝ) - nR - μ₁ < γ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hγ₁_gt2 : (k : ℝ) - α - (μ₁ + nR) / q0 < γ₁ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hgap : α - nR - μ₁ - μ₂ < (1 - μ₁ - μ₂ - nR) / q0 := by
    have hp0_pos : 0 < p0 := by linarith
    rw [div_eq_mul_inv, show q0⁻¹ = 1 - p0⁻¹ by linarith [hpq.inv_add_inv_eq_one],
      ← mul_lt_mul_iff_left₀ hp0_pos,
      show (1 - μ₁ - μ₂ - nR) * (1 - p0⁻¹) * p0 = (1 - μ₁ - μ₂ - nR) * (p0 - 1) by
        field_simp [hp0_pos.ne']]
    linarith [hp_lt]
  have hγ_sum_lt : γ₁ + γ₂ < (1 - μ₁ - μ₂ - nR) / q0 := by dsimp [γ₂]; linarith
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_ordinaryHypergeometric_Ico
    (by linarith : 0 < (γ₁ + μ₁ + α + nR - (k : ℝ)) / 2)
    (by dsimp [γ₂]; linarith : 0 < (γ₁ + μ₁ + α + nR - (k : ℝ)) / 2 -
      (α - (k : ℝ) - (γ₂ + μ₂)) / 2 - α / 2)
  set C₀ : ℝ := (1 / 2 : ℝ) * (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) *
    (Real.Gamma (((γ₁ + μ₁) + nR - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
      Real.Gamma (((γ₁ + μ₁) + α + nR - (k : ℝ)) / 2))
  have hC₀_pos : 0 < C₀ := dualGammaConst_pos hk1 hk hα (by linarith)
  set A : ℝ := q0 * (γ₁ + α - (k : ℝ)) + μ₁ + (m : ℝ)
  set B : ℝ := q0 * (γ₂ - α + (k : ℝ)) + μ₂
  have hA_gt : -1 < A := by
    have := mul_lt_mul_of_pos_left hγ₁_gt2 hq0_pos
    rw [mul_sub, mul_div_cancel₀ _ hq0_pos.ne'] at this
    dsimp only [A]; rw [show (m : ℝ) = nR - 1 by simp [nR]]; linarith
  have hAB_lt : A + B < 0 := by
    have := mul_lt_mul_of_pos_left hγ_sum_lt hq0_pos
    rw [mul_div_cancel₀ _ hq0_pos.ne'] at this
    dsimp only [A, B]; rw [show (m : ℝ) = nR - 1 by simp [nR]]; linarith
  set I_enn : ℝ≥0∞ := ENNReal.ofReal (sphereArea (m + 1)) *
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh r ^ A * Real.cosh r ^ B)
  have hI_lt : I_enn < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioi_sinh_mul_cosh_lt_top hA_gt hAB_lt)
  set C_rad : ℝ := (I_enn ^ (1 / q0)).toReal; set C : ℝ := C₀ * M * (C_rad + 1)
  have hC_pos : 0 < C := mul_pos (mul_pos hC₀_pos hM_pos)
    (by linarith [ENNReal.toReal_nonneg (a := I_enn ^ (1 / q0))])
  refine ⟨γ₁, γ₂, C, hC_pos, fun {E} _ _ {f} hf ↦
    existence_of_eDual_bound hk1 hk α μ₁ μ₂ (fun {f'} hf' ↦ ?_) hf⟩
  let Φ : XiK m k → ℝ≥0∞ :=
    radialXiKOf fun s ↦ ENNReal.ofReal (s ^ (γ₁ + μ₁) * (1 + s ^ 2) ^ ((γ₂ + μ₂) / 2))
  let g : HypSpace m → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.sinh (hypDist (hypOrigin m) x) ^ (γ₁ + α - (k : ℝ)) *
      Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ - α + (k : ℝ)))
  have hg_meas : Measurable g := by
    have hc : Continuous (fun x : HypSpace m ↦ hypDist (hypOrigin m) x) := by
      simp_rw [hypDist_hypOrigin]
      exact Real.continuous_arsinh.comp WithMetric.continuous_ofWithMetric.norm
    exact (((Real.continuous_sinh.measurable.comp hc.measurable).pow_const _).mul
      ((Real.continuous_cosh.measurable.comp hc.measurable).pow_const _)).ennreal_ofReal
  have hdual_le : ∀ x ≠ hypOrigin m, eDualWeightedKPlaneTransform hk α Φ x ≤
      ENNReal.ofReal (C₀ * M) * ENNReal.ofReal (hypWeight m μ₁ μ₂ x) * g x := fun x hx ↦ by
    have hsh := Real.sinh_pos_iff.mpr (hypDist_pos_of_ne hx)
    have hch := Real.cosh_pos (hypDist (hypOrigin m) x)
    rw [eDualWeightedKPlaneTransform_sinh_cosh hk1 hk hα
      (by linarith : (k : ℝ) - nR < γ₁ + μ₁) hx]
    refine (ENNReal.ofReal_le_ofReal (q := (C₀ * M) * hypWeight m μ₁ μ₂ x *
        (Real.sinh (hypDist (hypOrigin m) x) ^ (γ₁ + α - (k : ℝ)) *
          Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ - α + (k : ℝ)))) ?_).trans_eq ?_
    · refine (mul_le_mul_of_nonneg_left (ordinaryHypergeometric_tanh_sq_le hM _)
        (mul_nonneg (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hsh.le _))
          (Real.rpow_nonneg hch.le _))).trans_eq ?_
      rw [show γ₁ + μ₁ + α - (k : ℝ) = μ₁ + (γ₁ + α - (k : ℝ)) by ring, Real.rpow_add hsh,
        show γ₂ + μ₂ - α + (k : ℝ) = μ₂ + (γ₂ - α + (k : ℝ)) by ring, Real.rpow_add hch,
        hypWeight_def]
      ring
    · rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC₀_pos.le hM_pos.le)
        (hypWeight_nonneg m μ₁ μ₂ x)), ENNReal.ofReal_mul (mul_nonneg hC₀_pos.le hM_pos.le)]
  have h1 : ∫⁻ x, ‖f' x‖ₑ * eDualWeightedKPlaneTransform hk α Φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) ≤
      ENNReal.ofReal (C₀ * M) * ∫⁻ x, ‖f' x‖ₑ * g x ∂hypWeightMeasure m μ₁ μ₂ := by
    have hfg_am : AEMeasurable (fun x ↦ ‖f' x‖ₑ * g x) (hypWeightMeasure m μ₁ μ₂) :=
      hf'.aestronglyMeasurable.eNorm.mul hg_meas.aemeasurable
    have h_eq : ∫⁻ x, (‖f' x‖ₑ * g x) * ENNReal.ofReal (hypWeight m μ₁ μ₂ x)
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
        ∫⁻ x, ‖f' x‖ₑ * g x ∂hypWeightMeasure m μ₁ μ₂ := by
      rw [hypWeightMeasure_def] at hfg_am ⊢
      rw [lintegral_withDensity_eq_lintegral_mul₀'
        (measurable_hypWeight m μ₁ μ₂).ennreal_ofReal.aemeasurable hfg_am]
      exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, mul_comm]
    rw [← h_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_ne_hypOrigin m).mono fun x hx ↦ ?_)
    exact (mul_le_mul_of_nonneg_left (hdual_le x hx) bot_le).trans_eq (by ring)
  have hnorm_q : ∫⁻ x, g x ^ q0 ∂hypWeightMeasure m μ₁ μ₂ = I_enn := by
    let Ψ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal
      (Real.sinh r ^ (q0 * (γ₁ + α - (k : ℝ))) * Real.cosh r ^ (q0 * (γ₂ - α + (k : ℝ))))
    have hΨ_meas : Measurable Ψ := ((Real.continuous_sinh.measurable.pow_const _).mul
      (Real.continuous_cosh.measurable.pow_const _)).ennreal_ofReal
    have hg_eq : (fun x : HypSpace m ↦ g x ^ q0) = fun x ↦ Ψ (hypDist (hypOrigin m) x) := by
      funext x; dsimp only [g, Ψ]
      have hsh_nn := Real.sinh_nonneg_iff.mpr (hypDist_nonneg (hypOrigin m) x)
      have hch_nn := (Real.cosh_pos (hypDist (hypOrigin m) x)).le
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0_pos.le,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hsh_nn,
        ← Real.rpow_mul hch_nn, mul_comm _ q0, mul_comm _ q0]
    rw [hg_eq, lintegral_hypWeightMeasure_dist μ₁ μ₂ hΨ_meas]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hsh := Real.sinh_pos_iff.mpr hr; have hch := Real.cosh_pos r; dsimp only [Ψ]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hsh.le _) (Real.rpow_nonneg hch.le _))]
    congr 1; rw [mul_mul_mul_comm, ← Real.rpow_add hsh, ← Real.rpow_add hch]
    congr 2; dsimp only [A]; ring
  have hI_pow_le : I_enn ^ (1 / q0) ≤ ENNReal.ofReal (C_rad + 1) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI_lt.ne).ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (hypWeightMeasure m μ₁ μ₂) hpq
    hf'.aestronglyMeasurable.eNorm hg_meas.aemeasurable
  rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hf'.aestronglyMeasurable,
    hnorm_q] at hhold
  refine h1.trans ?_
  rw [show C = C₀ * M * (C_rad + 1) by rfl, ENNReal.ofReal_mul (mul_nonneg hC₀_pos.le hM_pos.le),
    mul_assoc (ENNReal.ofReal (C₀ * M)), mul_comm (ENNReal.ofReal (C_rad + 1))]
  exact mul_le_mul_of_nonneg_left
    (hhold.trans (mul_le_mul_of_nonneg_left hI_pow_le bot_le)) bot_le

private lemma lintegral_enorm_mul_eDual_le_L1 {m k : ℕ} (hk : k ≤ m)
    {α μ₁ μ₂ C : ℝ} {Φ : XiK m k → ℝ≥0∞}
    (hdual_le : ∀ x ≠ hypOrigin m, eDualWeightedKPlaneTransform hk α Φ x ≤
      ENNReal.ofReal C * ENNReal.ofReal (hypWeight m μ₁ μ₂ x))
    {f' : HypSpace m → ℝ} (hf' : MemWeightedLpHyp m 1 μ₁ μ₂ f') :
    ∫⁻ x, ‖f' x‖ₑ * eDualWeightedKPlaneTransform hk α Φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) ≤
      ENNReal.ofReal C * weightedELpNormHyp m 1 μ₁ μ₂ f' := by
  have hf'_am : AEMeasurable (fun x ↦ ‖f' x‖ₑ) (hypWeightMeasure m μ₁ μ₂) :=
    hf'.aestronglyMeasurable.eNorm
  have h2 : ∫⁻ x, ‖f' x‖ₑ * ENNReal.ofReal (hypWeight m μ₁ μ₂ x)
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) = weightedELpNormHyp m 1 μ₁ μ₂ f' := by
    change _ = eLpNorm f' 1 (hypWeightMeasure m μ₁ μ₂)
    rw [eLpNorm_one_eq_lintegral_eNorm hf'.aestronglyMeasurable, hypWeightMeasure_def]
    rw [hypWeightMeasure_def] at hf'_am
    rw [lintegral_withDensity_eq_lintegral_mul₀'
      (measurable_hypWeight m μ₁ μ₂).ennreal_ofReal.aemeasurable hf'_am]
    exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, mul_comm]
  rw [← h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_ne_hypOrigin m).mono fun x hx ↦ ?_)
  exact (mul_le_mul_of_nonneg_left (hdual_le x hx) bot_le).trans_eq (by ring)

private lemma existence_on_weightedL1_of_bound {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ b_exp M : ℝ} (hα : 0 < α) (hM_pos : 0 < M)
    (hF : ∀ x ≠ hypOrigin m,
      let nR : ℝ := ((m + 1 : ℕ) : ℝ)
      let γ₁ : ℝ := max ((k : ℝ) - α) ((k : ℝ) - nR - μ₁) + 1
      let γ₂ : ℝ := -γ₁ - b_exp
      ordinaryHypergeometric ((α - (k : ℝ) - (γ₂ + μ₂)) / 2) (α / 2)
        ((γ₁ + μ₁ + α + nR - (k : ℝ)) / 2) (Real.tanh (hypDist (hypOrigin m) x) ^ 2) ≤
        Real.cosh (hypDist (hypOrigin m) x) ^ b_exp * M) :
    ∃ γ₁ γ₂ C : ℝ, 0 < C ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E},
        MemWeightedLpHyp m 1 μ₁ μ₂ f →
        (∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ *
            ENNReal.ofReal (Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
              Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂)) ∂xiKMeasure m k hk ≤
          ENNReal.ofReal C * weightedELpNormHyp m 1 μ₁ μ₂ f) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤)) := by
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  set γ₁ : ℝ := max ((k : ℝ) - α) ((k : ℝ) - nR - μ₁) + 1; set γ₂ : ℝ := -γ₁ - b_exp
  have hγ₁_gt_kα : (k : ℝ) - α < γ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hγ₁_gt_kn : (k : ℝ) - nR - μ₁ < γ₁ := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  set C₀ : ℝ := (1 / 2 : ℝ) * (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) *
    (Real.Gamma (((γ₁ + μ₁) + nR - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
      Real.Gamma (((γ₁ + μ₁) + α + nR - (k : ℝ)) / 2))
  have hC₀_pos : 0 < C₀ := dualGammaConst_pos hk1 hk hα (by linarith)
  set C : ℝ := C₀ * M; have hC_pos : 0 < C := mul_pos hC₀_pos hM_pos
  refine ⟨γ₁, γ₂, C, hC_pos, fun {E} _ _ {f} hf ↦ existence_of_eDual_bound hk1 hk α μ₁ μ₂
    (fun {f'} hf' ↦ lintegral_enorm_mul_eDual_le_L1 hk (fun x hx ↦ ?_) hf') hf⟩
  have hsh := Real.sinh_pos_iff.mpr (hypDist_pos_of_ne hx)
  have hch := Real.cosh_pos (hypDist (hypOrigin m) x)
  rw [eDualWeightedKPlaneTransform_sinh_cosh hk1 hk hα (by linarith : (k : ℝ) - nR < γ₁ + μ₁) hx]
  have htan_le := tanh_rpow_le_one (hypDist_nonneg (hypOrigin m) x)
    (by linarith : 0 ≤ γ₁ + α - (k : ℝ))
  have hpow := sinh_cosh_mul_cosh_rpow_eq_hypWeight_mul_tanh (m := m) (k := k) (α := α)
    (μ₁ := μ₁) (μ₂ := μ₂) (by dsimp [γ₂]; ring : γ₁ + γ₂ = -b_exp) hx
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_mul hC_pos.le)
  refine (mul_le_mul_of_nonneg_left (hF x hx) (mul_nonneg (mul_nonneg hC₀_pos.le
    (Real.rpow_nonneg hsh.le _)) (Real.rpow_nonneg hch.le _))).trans ?_
  rw [show C₀ * Real.sinh (hypDist (hypOrigin m) x) ^ (γ₁ + μ₁ + α - (k : ℝ)) *
      Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ + μ₂ - α + (k : ℝ)) *
      (Real.cosh (hypDist (hypOrigin m) x) ^ b_exp * M) =
      C₀ * (hypWeight m μ₁ μ₂ x * Real.tanh (hypDist (hypOrigin m) x) ^ (γ₁ + α - (k : ℝ))) * M
    by rw [← hpow]; ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    htan_le (hypWeight_nonneg m μ₁ μ₂ x)) hC₀_pos.le) hM_pos.le).trans_eq ?_
  rw [mul_one]; dsimp [C]; ring

/-- Weighted `L^1_{μ₁, μ₂}` existence of `R_α` for `μ₁ + μ₂ > α - n` and general `α > 0`:
for `1 ≤ k ≤ m`, `α > 0`, and `α - (m + 1) < μ₁ + μ₂`, there exist `γ₁, γ₂ : ℝ` and `C > 0`
witnessing the `L^1_{μ₁, μ₂}` duality bound and a.e. well-definedness of `R_α f`. -/
theorem existence_on_weightedL1_strict {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ : ℝ} (hα : 0 < α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂) :
    ∃ γ₁ γ₂ C : ℝ, 0 < C ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E},
        MemWeightedLpHyp m 1 μ₁ μ₂ f →
        (∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ *
            ENNReal.ofReal (Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
              Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂)) ∂xiKMeasure m k hk ≤
          ENNReal.ofReal C * weightedELpNormHyp m 1 μ₁ μ₂ f) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤)) := by
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  set γ₁ : ℝ := max ((k : ℝ) - α) ((k : ℝ) - nR - μ₁) + 1; set γ₂ : ℝ := -γ₁ - 0
  have hγ₁_gt_kn : (k : ℝ) - nR - μ₁ < γ₁ := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_ordinaryHypergeometric_Ico
    (by linarith : 0 < (γ₁ + μ₁ + α + nR - (k : ℝ)) / 2)
    (by dsimp [γ₂]; linarith : 0 < (γ₁ + μ₁ + α + nR - (k : ℝ)) / 2 -
      (α - (k : ℝ) - (γ₂ + μ₂)) / 2 - α / 2)
  exact existence_on_weightedL1_of_bound hk1 hk (b_exp := 0) hα hM_pos fun x _ ↦ by
    rw [Real.rpow_zero, one_mul]
    exact ordinaryHypergeometric_tanh_sq_le hM (hypDist (hypOrigin m) x)

/-- Weighted `L^1_{μ₁, μ₂}` boundary existence witness for `μ₁ + μ₂ = α - n`, `α > 0`,
proved via Euler's transformation with `γ₂ = -γ₁ - 1`. -/
theorem existence_on_weightedL1_boundary_witness {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ : ℝ} (hα : 0 < α) (hμ : μ₁ + μ₂ = α - ((m + 1 : ℕ) : ℝ)) :
    ∃ γ₁ γ₂ C : ℝ, 0 < C ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E},
        MemWeightedLpHyp m 1 μ₁ μ₂ f →
        (∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ *
            ENNReal.ofReal (Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
              Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂)) ∂xiKMeasure m k hk ≤
          ENNReal.ofReal C * weightedELpNormHyp m 1 μ₁ μ₂ f) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤)) := by
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  set γ₁ : ℝ := max ((k : ℝ) - α) ((k : ℝ) - nR - μ₁) + 1; set γ₂ : ℝ := -γ₁ - 1
  have hγ₁_gt_kn : (k : ℝ) - nR - μ₁ < γ₁ := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  set a : ℝ := (α - (k : ℝ) - (γ₂ + μ₂)) / 2; set b : ℝ := α / 2
  set c : ℝ := (γ₁ + μ₁ + α + nR - (k : ℝ)) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hcab_eq : c - a - b = -(1 / 2 : ℝ) := by
    dsimp [a, b, c, γ₂]; linarith [show μ₁ + μ₂ = α - nR from hμ]
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_ordinaryHypergeometric_Ico hc_pos
    (by linarith [hcab_eq] : 0 < c - (c - a) - (c - b))
  refine existence_on_weightedL1_of_bound hk1 hk (b_exp := 1) hα hM_pos fun x _ ↦ ?_
  have hch := Real.cosh_pos (hypDist (hypOrigin m) x)
  have h1_sub_tan : 1 - Real.tanh (hypDist (hypOrigin m) x) ^ 2 =
      Real.cosh (hypDist (hypOrigin m) x) ^ (-2 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.rpow_neg hch.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hcs := Real.cosh_sq_sub_sinh_sq (hypDist (hypOrigin m) x)
    field_simp [hch.ne']; linarith
  dsimp only
  change ordinaryHypergeometric a b c (Real.tanh (hypDist (hypOrigin m) x) ^ 2) ≤
    Real.cosh (hypDist (hypOrigin m) x) ^ (1 : ℝ) * M
  rw [Real.rpow_one, Real.ordinaryHypergeometric_euler_transform a b (fun j : ℕ ↦ by positivity)
      (by rw [abs_of_nonneg (sq_nonneg _)]
          exact (sq_lt_one_iff_abs_lt_one _).mpr (Real.abs_tanh_lt_one _)),
    hcab_eq, h1_sub_tan, ← Real.rpow_mul hch.le]
  norm_num; exact mul_le_mul_of_nonneg_left (ordinaryHypergeometric_tanh_sq_le hM _) hch.le

/-- Weighted `L^1_{μ₁, μ₂}` boundary existence for `μ₁ + μ₂ = α - n`, `α > 0`:
for every Banach-valued `f ∈ L^1_{μ₁, μ₂}(ℍ^{m+1})`, `R_α f` is well-defined a.e. wrt
`xiKMeasure m k hk`. -/
theorem existence_on_weightedL1_boundary {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ : ℝ} (hα : 0 < α) (hμ : μ₁ + μ₂ = α - ((m + 1 : ℕ) : ℝ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m 1 μ₁ μ₂ f) :
    (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
      (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤) := by
  obtain ⟨_, _, _, _, h⟩ := existence_on_weightedL1_boundary_witness hk1 hk hα hμ
  exact ⟨(h hf).2.1, (h hf).2.2⟩

/-- Weighted `L^p_{μ₁, μ₂}` existence witness for `α ≥ 1`, `μ₁ + μ₂ > α - n`, and
`(α - 1) * p < μ₁ + μ₂ + n - 1`: handles both `p = 1` and `1 < p < ∞`. -/
theorem existence_on_weightedLp_witness {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ : ℝ} (hα : 1 ≤ α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_lt : (α - 1) * p.toReal < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) :
    ∃ γ₁ γ₂ C : ℝ, 0 < C ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E},
        MemWeightedLpHyp m p μ₁ μ₂ f →
        (∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ *
            ENNReal.ofReal (Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
              Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂)) ∂xiKMeasure m k hk ≤
          ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
        (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤)) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt
  · exact existence_on_weightedL1_strict hk1 hk (by linarith) hμ
  · exact existence_on_weightedLp_of_one_lt hk1 hk (by linarith) hp_gt hp_top hp_lt

/-- Almost-everywhere existence of `R_α` on weighted Lebesgue spaces: for `1 ≤ k ≤ m`, `α ≥ 1`,
`μ₁ + μ₂ > α - (m + 1)`, and `1 ≤ p < ∞` with `(α - 1) * p.toReal < μ₁ + μ₂ + (m + 1) - 1`, every
Banach-valued `f ∈ L^p_{μ₁, μ₂}(ℍ^{m+1})` is `R_α`-integrable along `a.e.` `ξ ∈ Ξ_k(ℍ^{m+1})`. -/
theorem existence_on_weightedLp {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ : ℝ} (hα : 1 ≤ α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_lt : (α - 1) * p.toReal < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
      (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤) := by
  obtain ⟨_, _, _, _, h⟩ := existence_on_weightedLp_witness hk1 hk hα hμ hp1 hp_top hp_lt
  exact ⟨(h hf).2.1, (h hf).2.2⟩

/-- Explicit `α > 1` corollary of `existence_on_weightedLp` written with the fraction threshold
`p.toReal < (μ₁ + μ₂ + (m + 1) - 1) / (α - 1)`. -/
theorem existence_on_weightedLp_of_one_lt_alpha {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ : ℝ} (hα : 1 < α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_lt : p.toReal < (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / (α - 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
      (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤) :=
  existence_on_weightedLp hk1 hk hα.le hμ hp1 hp_top ((lt_div_iff₀' (sub_pos.mpr hα)).mp hp_lt) hf

/-- Scalar (`RCLike 𝕜`) weighted integral bound for `R_α` on `L^p_{μ₁, μ₂}(ℍ^{m+1})`:
`‖∫ ξ, R_α f(ξ) * sinh^{γ₁+μ₁} d(0, ξ) * cosh^{γ₂+μ₂} d(0, ξ) dξ‖ ≤ C * ‖f‖_{L^p_{μ₁, μ₂}}`. -/
theorem norm_integral_weightedKPlaneTransform_mul_sinh_cosh_le
    {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hcond : (p = 1 ∧ α - ((m + 1 : ℕ) : ℝ) ≤ μ₁ + μ₂) ∨
      (1 < p ∧ (α - 1) * p.toReal < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)) :
    ∃ γ₁ γ₂ C : ℝ, 0 < C ∧
      ∀ {f : HypSpace m → 𝕜}, MemWeightedLpHyp m p μ₁ μ₂ f →
        ‖∫ ξ, weightedKPlaneTransform hk1 α f ξ *
            ((Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
              Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂) : ℝ) : 𝕜) ∂xiKMeasure m k hk‖ ≤
          C * (weightedELpNormHyp m p μ₁ μ₂ f).toReal := by
  have hex : ∃ γ₁ γ₂ C : ℝ, 0 < C ∧ (∀ {f : HypSpace m → 𝕜}, MemWeightedLpHyp m p μ₁ μ₂ f →
      ∫⁻ ξ, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ * ENNReal.ofReal
        (Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
          Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂)) ∂xiKMeasure m k hk ≤
        ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f) := by
    rcases hcond with ⟨rfl, hμ⟩ | ⟨hp_gt, hp_lt⟩
    · rcases eq_or_lt_of_le hμ with hμ_eq | hμ_gt
      · obtain ⟨γ₁, γ₂, C, hC, h⟩ := existence_on_weightedL1_boundary_witness hk1 hk hα hμ_eq.symm
        exact ⟨γ₁, γ₂, C, hC, fun hf ↦ (h hf).1⟩
      · obtain ⟨γ₁, γ₂, C, hC, h⟩ := existence_on_weightedL1_strict hk1 hk hα hμ_gt
        exact ⟨γ₁, γ₂, C, hC, fun hf ↦ (h hf).1⟩
    · obtain ⟨γ₁, γ₂, C, hC, h⟩ := existence_on_weightedLp_of_one_lt hk1 hk hα hp_gt hp_top hp_lt
      exact ⟨γ₁, γ₂, C, hC, fun hf ↦ (h hf).1⟩
  obtain ⟨γ₁, γ₂, C, hC, hbound⟩ := hex
  refine ⟨γ₁, γ₂, C, hC, fun {f} hf ↦ ?_⟩
  have he_le : ‖∫ ξ, weightedKPlaneTransform hk1 α f ξ * ((Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
        Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂) : ℝ) : 𝕜) ∂xiKMeasure m k hk‖ₑ ≤
      ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun ξ ↦ ?_).trans
      (hbound hf))
    have hw_nn : 0 ≤ Real.sinh (distOriginXiK ξ) ^ (γ₁ + μ₁) *
        Real.cosh (distOriginXiK ξ) ^ (γ₂ + μ₂) :=
      mul_nonneg (Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (distOriginXiK_nonneg ξ)) _)
        (Real.rpow_nonneg (Real.cosh_pos _).le _)
    rw [eNorm_mul]
    refine mul_le_mul' (enorm_weightedKPlaneTransform_le_eWeightedKPlaneTransform hk1 α f ξ) ?_
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg hw_nn]
  simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using
    ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top).ne he_le

/-! ### 3. Radial Integrability and Divergence Helpers for Counterexamples -/

private lemma memWeightedLpHyp_radialHypOf_of_lintegral {m : ℕ} {p : ℝ} (hp : 0 < p)
    {μ₁ μ₂ : ℝ} {f₀ : ℝ → ℝ} (hf₀ : Measurable f₀)
    (hlt : ∫⁻ x, radialHypOf m (fun t ↦ ENNReal.ofReal (|f₀ t| ^ p)) x
      ∂hypWeightMeasure m μ₁ μ₂ < ⊤) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialHypOf m f₀) := by
  have hsm : AEStronglyMeasurable (radialHypOf m f₀) (hypWeightMeasure m μ₁ μ₂) :=
    (measurable_radialHypOf m hf₀).aestronglyMeasurable
  change eLpNorm (radialHypOf m f₀) (ENNReal.ofReal p) (hypWeightMeasure m μ₁ μ₂) < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hsm, ENNReal.toReal_ofReal hp.le,
    show (fun x : HypSpace m ↦ ‖radialHypOf m f₀ x‖ₑ ^ p) =
        radialHypOf m (fun t ↦ ENNReal.ofReal (|f₀ t| ^ p)) from funext fun x ↦ by
      rw [radialHypOf_apply, radialHypOf_apply, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma lintegral_Ioi_inv_eq_top {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∫⁻ t in Set.Ioi T₀, ENNReal.ofReal t⁻¹ = ⊤ := by
  by_contra hne
  have hfi : HasFiniteIntegral (fun t : ℝ ↦ t ^ (-1 : ℝ)) (volume.restrict (Set.Ioi T₀)) :=
    (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : T₀ < t) ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, Real.rpow_neg_one,
        abs_of_nonneg (inv_nonneg.mpr (by linarith))]).trans_lt (lt_top_iff_ne_top.mpr hne)
  linarith [(integrableOn_Ioi_rpow_iff hT₀).mp
    ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, hfi⟩]

private lemma lintegral_Ioi_add_inv_mul_log_rpow_eq {a c s : ℝ} (ha : 1 < c + a) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal ((c + t)⁻¹ * Real.log (c + t) ^ s) =
      ∫⁻ u in Set.Ioi (Real.log (c + a)), ENNReal.ofReal (u ^ s) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (c + t)
  have him : g '' Set.Ioi a = Set.Ioi (Real.log (c + a)) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, g]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ Real.log_lt_log (by linarith) (by linarith), fun hu ↦ ?_⟩
    have hexp : c + a < Real.exp u :=
      (Real.exp_log (by linarith : (0 : ℝ) < c + a)).symm ▸ Real.exp_lt_exp.mpr hu
    exact ⟨Real.exp u - c, by linarith, by rw [add_sub_cancel, Real.log_exp]⟩
  have hmono : MonotoneOn g (Set.Ioi a) := fun t₁ ht₁ t₂ _ _ ↦
    Real.log_le_log (by linarith [ht₁.out]) (by linarith)
  have hderiv : ∀ t ∈ Set.Ioi a, HasDerivWithinAt g (c + t)⁻¹ (Set.Ioi a) t := fun t ht ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ c + x) 1 t := by simpa using (hasDerivAt_id t).const_add c
    convert (hd.log (by linarith [ht.out])).hasDerivWithinAt using 1; ring
  rw [← him, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hderiv hmono]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : a < t) ↦ by
    dsimp only [g]; rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]

private lemma lintegral_Ioi_add_inv_mul_log_rpow_lt_top {a c q : ℝ} (ha : 1 < c + a) (hq : 1 < q) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal ((c + t)⁻¹ * Real.log (c + t) ^ (-q)) < ⊤ := by
  rw [lintegral_Ioi_add_inv_mul_log_rpow_eq ha]
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (-q)) (Set.Ioi (Real.log (c + a))) :=
    (integrableOn_Ioi_rpow_iff (Real.log_pos ha)).mpr (by linarith)
  exact (setLIntegral_congr_fun measurableSet_Ioi fun u (hu : Real.log (c + a) < u) ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos
      (lt_trans (Real.log_pos ha) hu) _)]).trans_lt hint_u.hasFiniteIntegral

private lemma lintegral_Ioi_mul_log_inv_eq_top (T₀ : ℝ) :
    ∫⁻ t in Set.Ioi T₀, ENNReal.ofReal (t⁻¹ * (Real.log (2 * t))⁻¹) = ⊤ := by
  set T₁ : ℝ := max T₀ 2; have hT₁ : 2 ≤ T₁ := le_max_right _ _
  have hlow : ENNReal.ofReal (2⁻¹ : ℝ) *
      ∫⁻ t in Set.Ioi T₁, ENNReal.ofReal ((0 + t)⁻¹ * Real.log (0 + t) ^ (-1 : ℝ)) ≤
      ∫⁻ t in Set.Ioi T₀, ENNReal.ofReal (t⁻¹ * (Real.log (2 * t))⁻¹) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioi fun t (ht : T₁ < t) ↦ ?_).trans
      (lintegral_mono_set (Set.Ioi_subset_Ioi (le_max_left _ _)))
    have ht2 : 2 < t := lt_of_le_of_lt hT₁ ht
    have hlog_le : Real.log (2 * t) ≤ 2 * Real.log t := by
      rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow, Nat.cast_ofNat]]
      exact Real.log_le_log (by linarith) (by nlinarith)
    rw [← ENNReal.ofReal_mul (by norm_num), zero_add, Real.rpow_neg_one,
      show (2 : ℝ)⁻¹ * (t⁻¹ * (Real.log t)⁻¹) = t⁻¹ * (2 * Real.log t)⁻¹ by ring]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.log_pos (by linarith)) hlog_le) (inv_nonneg.mpr (by linarith)))
  rw [lintegral_Ioi_add_inv_mul_log_rpow_eq (by linarith : 1 < 0 + T₁), zero_add] at hlow
  simp_rw [Real.rpow_neg_one] at hlow
  rw [lintegral_Ioi_inv_eq_top (Real.log_pos (by linarith)),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hlow
  exact top_unique hlow

private lemma lintegral_Ioi_rpow_sub_one_mul_log_eq_top {T₀ E q : ℝ}
    (hT₀ : 1 ≤ T₀) (hE : 0 < E) (hq : 0 < q) :
    ∫⁻ t in Set.Ioi T₀, ENNReal.ofReal (t ^ (E - 1) * Real.log (2 * t) ^ (-q)) = ⊤ := by
  set δ : ℝ := E / (2 * q); have hδ : 0 < δ := by positivity
  set Cq : ℝ := (2 ^ δ / δ) ^ (-q); have hCq : 0 < Cq := Real.rpow_pos_of_pos (by positivity) _
  have hlow : ENNReal.ofReal Cq * ∫⁻ t in Set.Ioi T₀, ENNReal.ofReal t⁻¹ ≤
      ∫⁻ t in Set.Ioi T₀, ENNReal.ofReal (t ^ (E - 1) * Real.log (2 * t) ^ (-q)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : T₀ < t) ↦ ?_
    have ht1 : 1 < t := lt_of_le_of_lt hT₀ ht
    have hpow_eq : ((2 * t) ^ δ / δ) ^ (-q) = Cq * t ^ (-(E / 2)) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), mul_div_right_comm,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith)]; congr 2; dsimp only [δ]; field_simp [hq.ne']
    have ht_ge : t⁻¹ ≤ t ^ (E - 1) * t ^ (-(E / 2)) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    rw [← ENNReal.ofReal_mul hCq.le]; refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left ht_ge hCq.le).trans ?_
    rw [mul_left_comm, ← hpow_eq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
      (Real.log_le_rpow_div (by linarith) hδ) (by linarith)) (Real.rpow_nonneg (by linarith) _)
  rw [lintegral_Ioi_inv_eq_top (by linarith),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCq).ne'] at hlow
  exact top_unique hlow

private lemma eWeightedKPlaneTransform_radialHypOf_eq_top_of_lower {m k : ℕ} (hk1 : 1 ≤ k)
    (α : ℝ) {f₀ : ℝ → ℝ} (hf₀ : Measurable f₀) (ξ : XiK m k)
    {T₀ : ℝ} (hT₀ : Real.cosh (distOriginXiK ξ) ≤ T₀) {L : ℝ → ℝ}
    (hL_eq : ∫⁻ t in Set.Ioi T₀, ENNReal.ofReal (L t) = ⊤)
    (hL_le : ∀ t > T₀,
      L t ≤ |f₀ t| * (t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1)) :
    eWeightedKPlaneTransform hk1 α (fun x ↦ ‖radialHypOf m f₀ x‖ₑ) ξ = ⊤ := by
  have he_eq : (fun x : HypSpace m ↦ ‖radialHypOf m f₀ x‖ₑ) =
      radialHypOf m (fun t ↦ ENNReal.ofReal |f₀ t|) := funext fun x ↦ by
    rw [radialHypOf_apply, radialHypOf_apply, Real.eNorm_eq_ofReal_abs]
  rw [he_eq, eWeightedKPlaneTransform_radialHypOf hk1 α
    (show Measurable (fun t : ℝ ↦ ENNReal.ofReal |f₀ t|) from
      (continuous_abs.measurable.comp hf₀).ennreal_ofReal) ξ]
  have hpref_pos : 0 < sphereArea k / Real.cosh (distOriginXiK ξ) ^ (α - 1) :=
    div_pos (sphereArea_pos hk1) (Real.rpow_pos_of_pos (Real.cosh_pos _) _)
  have h_top : ∫⁻ t in Set.Ioi (Real.cosh (distOriginXiK ξ)),
      ENNReal.ofReal |f₀ t| * ENNReal.ofReal
        ((t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1)) = ⊤ :=
    top_unique (hL_eq.symm.le.trans ((setLIntegral_mono' measurableSet_Ioi fun t (ht : T₀ < t) ↦
      (ENNReal.ofReal_mul (abs_nonneg _)).symm ▸ ENNReal.ofReal_le_ofReal (hL_le t ht)).trans
      (lintegral_mono_set (Set.Ioi_subset_Ioi hT₀))))
  rw [h_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpref_pos).ne']

private lemma not_isWeightedKPlaneIntegrableAt_radialHypOf_of_eq_top {m k : ℕ} (hk1 : 1 ≤ k)
    (α : ℝ) {f₀ : ℝ → ℝ} (hf₀ : Measurable f₀) (ξ : XiK m k)
    (htop : eWeightedKPlaneTransform hk1 α (fun x ↦ ‖radialHypOf m f₀ x‖ₑ) ξ = ⊤) :
    ¬ IsWeightedKPlaneIntegrableAt hk1 α (radialHypOf m f₀) ξ := fun h_int ↦ by
  rw [isWeightedKPlaneIntegrableAt_iff_eWeightedKPlaneTransform_lt_top hk1 α
    (measurable_radialHypOf m hf₀).aestronglyMeasurable, htop] at h_int
  exact lt_irrefl (⊤ : ℝ≥0∞) h_int

private lemma sqrt_sq_sub_one_rpow_ge {t e : ℝ} (ht : 2 ≤ t) :
    min ((Real.sqrt 3 / 2) ^ e) (1 ^ e) * t ^ e ≤ Real.sqrt (t ^ 2 - 1) ^ e := by
  refine min_mul_rpow_le_of_le (by positivity) zero_lt_one (by linarith) ?_ ?_
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 3 / 2) * t)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; nlinarith)
  · rw [one_mul]; exact (Real.sqrt_le_sqrt
      (by linarith : t ^ 2 - 1 ≤ t ^ 2)).trans_eq (Real.sqrt_sq (by linarith))

private lemma two_add_sqrt_sq_sub_one_ge {t : ℝ} (ht : 2 ≤ t) :
    t ≤ 2 + Real.sqrt (t ^ 2 - 1) := by
  have hsq : t - 2 ≤ Real.sqrt (t ^ 2 - 1) :=
    (Real.sqrt_sq (by linarith : 0 ≤ t - 2)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith : (t - 2) ^ 2 ≤ t ^ 2 - 1))
  linarith

private lemma two_add_sqrt_sq_sub_one_le {t : ℝ} (ht : 2 ≤ t) :
    2 + Real.sqrt (t ^ 2 - 1) ≤ 2 * t := by
  have := (Real.sqrt_le_sqrt (by linarith : t ^ 2 - 1 ≤ t ^ 2)).trans_eq
    (Real.sqrt_sq (by linarith))
  linarith

private lemma sq_sub_cosh_sq_rpow_ge {c t α : ℝ} (hc : 1 ≤ c) (ht : 2 * c ≤ t) :
    min ((3 / 4 : ℝ) ^ (α / 2 - 1)) (1 ^ (α / 2 - 1)) * t ^ (α - 2) ≤
      (t ^ 2 - c ^ 2) ^ (α / 2 - 1) := by
  have ht_pos : 0 < t := by linarith
  have h := min_mul_rpow_le_of_le (v := t ^ 2 - c ^ 2) (by norm_num : (0 : ℝ) < 3 / 4)
    zero_lt_one (sq_pos_of_pos ht_pos) (by nlinarith) (by nlinarith) (A := α / 2 - 1)
  rwa [show (t ^ 2) ^ (α / 2 - 1) = t ^ (α - 2) by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]; congr 1; ring] at h

private lemma integrableOn_Ioc_sq_sub_smul {c s M : ℝ} (hc : 0 < c) (hs : -1 < s) (hs0 : s ≤ 0)
    {g : ℝ → ℝ}
    (hsm : AEStronglyMeasurable (fun t : ℝ ↦ (t ^ 2 - c ^ 2) ^ s • g t)
      (volume.restrict (Set.Ioc c (2 * c))))
    (hg_bd : ∀ t ∈ Set.Ioc c (2 * c), |g t| ≤ M) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2 - c ^ 2) ^ s • g t) (Set.Ioc c (2 * c)) := by
  set M₀ : ℝ := M * (2 * c) ^ s
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ M₀ * (t - c) ^ s) (Set.Ioc c (2 * c)) := by
    have hbase := ((intervalIntegral.intervalIntegrable_rpow'
      (a := (0 : ℝ)) (b := c) (r := s) hs).comp_sub_right c).1
    rw [show (0 : ℝ) + c = c by ring, show c + c = 2 * c by ring] at hbase
    exact hbase.const_mul M₀
  refine hrpow_int.mono' hsm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : c < t ∧ t ≤ 2 * c)
  have hsq_pos : 0 < t ^ 2 - c ^ 2 := by nlinarith
  have hker : (t ^ 2 - c ^ 2) ^ s ≤ (2 * c) ^ s * (t - c) ^ s := by
    rw [show t ^ 2 - c ^ 2 = (t + c) * (t - c) by ring, Real.mul_rpow (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hs0)
      (Real.rpow_nonneg (by linarith) _)
  rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsq_pos.le _), Real.norm_eq_abs]
  exact (mul_le_mul hker (hg_bd t ht) (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _))).trans_eq (by dsimp only [M₀]; ring)

/-! ### 4. Example 4.2 (`CounterExampleExistence1`) -/

private def counterexample1Profile (m : ℕ) (p μ₁ μ₂ t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 - 1) ^ ((2 - ((m + 1 : ℕ) : ℝ) - μ₁) / p) * t ^ (-μ₂ / p) /
    ((1 + t) ^ (1 / p) * Real.log (1 + t))

private lemma measurable_counterexample1Profile (m : ℕ) (p μ₁ μ₂ : ℝ) :
    Measurable (counterexample1Profile m p μ₁ μ₂) :=
  (((Real.continuous_sqrt.measurable.comp ((continuous_id.pow 2).sub
      continuous_const).measurable).pow_const _).mul (measurable_id.pow_const _)).div
    (((measurable_const.add measurable_id).pow_const _).mul
      (Real.measurable_log.comp (measurable_const.add measurable_id)))

/-- Explicit radial counterexample function for the upper `p` existence threshold:
`sinh^{(2 - n - μ₁)/p} d(0,x) cosh^{-μ₂/p} d(0,x) / ((1 + cosh d(0,x))^{1/p} ln(1 + cosh))`. -/
def existenceCounterexample1 (m : ℕ) (p μ₁ μ₂ : ℝ) (x : HypSpace m) : ℝ :=
  Real.sinh (hypDist (hypOrigin m) x) ^ ((2 - ((m + 1 : ℕ) : ℝ) - μ₁) / p) *
    Real.cosh (hypDist (hypOrigin m) x) ^ (-μ₂ / p) /
    ((1 + Real.cosh (hypDist (hypOrigin m) x)) ^ (1 / p) *
      Real.log (1 + Real.cosh (hypDist (hypOrigin m) x)))

theorem existenceCounterexample1_def (m : ℕ) (p μ₁ μ₂ : ℝ) :
    existenceCounterexample1 m p μ₁ μ₂ = fun x ↦
      Real.sinh (hypDist (hypOrigin m) x) ^ ((2 - ((m + 1 : ℕ) : ℝ) - μ₁) / p) *
        Real.cosh (hypDist (hypOrigin m) x) ^ (-μ₂ / p) /
        ((1 + Real.cosh (hypDist (hypOrigin m) x)) ^ (1 / p) *
          Real.log (1 + Real.cosh (hypDist (hypOrigin m) x))) := by rfl

@[simp]
theorem existenceCounterexample1_apply (m : ℕ) (p μ₁ μ₂ : ℝ) (x : HypSpace m) :
    existenceCounterexample1 m p μ₁ μ₂ x =
      Real.sinh (hypDist (hypOrigin m) x) ^ ((2 - ((m + 1 : ℕ) : ℝ) - μ₁) / p) *
        Real.cosh (hypDist (hypOrigin m) x) ^ (-μ₂ / p) /
        ((1 + Real.cosh (hypDist (hypOrigin m) x)) ^ (1 / p) *
          Real.log (1 + Real.cosh (hypDist (hypOrigin m) x))) := by rfl

private lemma existenceCounterexample1_eq_radialHypOf (m : ℕ) (p μ₁ μ₂ : ℝ) :
    existenceCounterexample1 m p μ₁ μ₂ = radialHypOf m (counterexample1Profile m p μ₁ μ₂) := by
  funext x; rw [existenceCounterexample1_apply, radialHypOf_apply, counterexample1Profile,
    show Real.cosh (hypDist (hypOrigin m) x) ^ 2 - 1 = Real.sinh (hypDist (hypOrigin m) x) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (hypDist (hypOrigin m) x)],
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _))]

/-- Membership of `existenceCounterexample1` in `L^p_{μ₁, μ₂}(ℍ^{m+1})` whenever `1 < p`. -/
theorem memWeightedLpHyp_existenceCounterexample1 {m : ℕ} {p μ₁ μ₂ : ℝ} (hp : 1 < p) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (existenceCounterexample1 m p μ₁ μ₂) := by
  rw [existenceCounterexample1_eq_radialHypOf]; have hp0 : 0 < p := by linarith
  have hf_meas := measurable_counterexample1Profile m p μ₁ μ₂
  refine memWeightedLpHyp_radialHypOf_of_lintegral hp0 hf_meas ?_
  rw [lintegral_hypWeightMeasure_radialHypOf μ₁ μ₂
    (show Measurable (fun t ↦ ENNReal.ofReal (|counterexample1Profile m p μ₁ μ₂ t| ^ p)) from
      ((continuous_abs.measurable.comp hf_meas).pow_const p).ennreal_ofReal)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  have h_eq : ∀ t ∈ Set.Ioi (1 : ℝ),
      ENNReal.ofReal (|counterexample1Profile m p μ₁ μ₂ t| ^ p) *
        ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) =
      ENNReal.ofReal ((1 + t)⁻¹ * Real.log (1 + t) ^ (-p)) := fun t (ht : 1 < t) ↦ by
    have ht0 : 0 < t := by linarith
    have ht2 : 0 < t ^ 2 - 1 := by nlinarith
    have hlog : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos
      (by dsimp only [counterexample1Profile]; positivity)]
    dsimp only [counterexample1Profile]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hlog.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul ht2.le, ← Real.rpow_mul ht2.le,
      ← Real.rpow_mul ht0.le, ← Real.rpow_mul (by linarith : 0 ≤ 1 + t),
      show (1 / 2 : ℝ) * ((2 - nR - μ₁) / p) * p = (2 - nR - μ₁) / 2 by field_simp [hp0.ne'],
      show (-μ₂ / p) * p = -μ₂ by field_simp [hp0.ne'],
      show (1 / p) * p = 1 by field_simp [hp0.ne'], Real.rpow_one,
      div_eq_mul_inv _ ((1 + t) * Real.log (1 + t) ^ p), mul_inv, ← Real.rpow_neg hlog.le]
    congr 1
    rw [show (t ^ 2 - 1) ^ ((2 - nR - μ₁) / 2) * t ^ (-μ₂) *
          ((1 + t)⁻¹ * Real.log (1 + t) ^ (-p)) *
          ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) =
        ((t ^ 2 - 1) ^ ((2 - nR - μ₁) / 2) * (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2)) *
          (t ^ (-μ₂) * t ^ μ₂) * ((1 + t)⁻¹ * Real.log (1 + t) ^ (-p)) by ring,
      ← Real.rpow_add ht2, show (2 - nR - μ₁) / 2 + ((μ₁ + (m : ℝ)) / 2 - 1 / 2) = 0 by
        dsimp [nR]; push_cast; ring, Real.rpow_zero, ← Real.rpow_add ht0, neg_add_cancel,
      Real.rpow_zero, one_mul, one_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi h_eq]
  exact lintegral_Ioi_add_inv_mul_log_rpow_lt_top (by norm_num : (1 : ℝ) < 1 + 1) hp

/-- Pointwise divergence `R_α(|f₁|)(ξ) = ⊤` for all `ξ` when `μ₁ + μ₂ + n - 1 ≤ (α - 1) * p`. -/
theorem eWeightedKPlaneTransform_existenceCounterexample1_eq_top
    {m k : ℕ} (hk1 : 1 ≤ k) {α μ₁ μ₂ p : ℝ} (hp : 0 < p)
    (hp_ge : μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1 ≤ (α - 1) * p) (ξ : XiK m k) :
    eWeightedKPlaneTransform hk1 α (fun x ↦ ‖existenceCounterexample1 m p μ₁ μ₂ x‖ₑ) ξ = ⊤ := by
  rw [existenceCounterexample1_eq_radialHypOf]
  set nR : ℝ := ((m + 1 : ℕ) : ℝ); set c : ℝ := Real.cosh (distOriginXiK ξ)
  have hc : 1 ≤ c := Real.one_le_cosh _; set T₀ : ℝ := max (2 * c) 4
  have hT₀_ge_c : c ≤ T₀ := le_trans (by linarith) (le_max_left _ _)
  set Cα : ℝ := min ((3 / 4 : ℝ) ^ (α / 2 - 1)) (1 ^ (α / 2 - 1))
  set C₁ : ℝ := min ((Real.sqrt 3 / 2) ^ ((2 - nR - μ₁) / p)) (1 ^ ((2 - nR - μ₁) / p)) *
    min (1 ^ (-1 / p)) ((2 : ℝ) ^ (-1 / p)) * Cα
  have hC₁_pos : 0 < C₁ := by positivity
  refine eWeightedKPlaneTransform_radialHypOf_eq_top_of_lower hk1 α
    (measurable_counterexample1Profile m p μ₁ μ₂) ξ hT₀_ge_c
    (L := fun t ↦ C₁ * (t⁻¹ * (Real.log (2 * t))⁻¹)) ?_ (fun t ht ↦ ?_)
  · simp_rw [ENNReal.ofReal_mul hC₁_pos.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_mul_log_inv_eq_top T₀,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₁_pos).ne']
  · have ht_2c : 2 * c ≤ t := le_trans (le_max_left _ _) ht.le
    have ht_4 : 4 ≤ t := le_trans (le_max_right _ _) ht.le
    have ht_pos : 0 < t := by linarith
    have hlog_pos := Real.log_pos (by linarith : 1 < 1 + t)
    have hlog2_pos := Real.log_pos (by linarith : 1 < 2 * t)
    have hpow_sqrt := sqrt_sq_sub_one_rpow_ge (e := (2 - nR - μ₁) / p) (by linarith : 2 ≤ t)
    have hpow_1pt := min_mul_rpow_le_of_le zero_lt_one (by norm_num : (0 : ℝ) < 2) ht_pos
      (by linarith : 1 * t ≤ 1 + t) (by linarith : 1 + t ≤ 2 * t) (A := -1 / p)
    have hker := sq_sub_cosh_sq_rpow_ge (α := α) hc ht_2c
    have hE_nn : 0 ≤ α - 1 - (μ₁ + μ₂ + nR - 1) / p := by
      have := (div_le_iff₀ hp).mpr hp_ge; linarith
    have ht_E : t⁻¹ ≤ t ^ ((2 - nR - μ₁) / p) * t ^ (-μ₂ / p) * t ^ (-1 / p) * t ^ (α - 2) := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
        ← Real.rpow_neg_one t, show (2 - nR - μ₁) / p + -μ₂ / p + -1 / p + (α - 2) =
          (α - 1 - (μ₁ + μ₂ + nR - 1) / p) - 1 by ring]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [abs_of_nonneg (show 0 ≤ counterexample1Profile m p μ₁ μ₂ t by
      dsimp only [counterexample1Profile]; positivity)]
    have hinv_log : (Real.log (2 * t))⁻¹ ≤ (Real.log (1 + t))⁻¹ :=
      inv_anti₀ hlog_pos (Real.log_le_log (by linarith) (by linarith))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul ht_E hinv_log (inv_nonneg.mpr hlog2_pos.le)
      (by positivity)) hC₁_pos.le).trans ?_
    rw [show C₁ * (t ^ ((2 - nR - μ₁) / p) * t ^ (-μ₂ / p) * t ^ (-1 / p) * t ^ (α - 2) *
          (Real.log (1 + t))⁻¹) =
        (min ((Real.sqrt 3 / 2) ^ ((2 - nR - μ₁) / p)) (1 ^ ((2 - nR - μ₁) / p)) *
          t ^ ((2 - nR - μ₁) / p)) * t ^ (-μ₂ / p) *
          (min (1 ^ (-1 / p)) ((2 : ℝ) ^ (-1 / p)) * t ^ (-1 / p)) *
          (Real.log (1 + t))⁻¹ * (Cα * t ^ (α - 2)) by dsimp only [C₁]; ring]
    dsimp only [counterexample1Profile, nR]
    rw [div_eq_mul_inv _ ((1 + t) ^ (1 / p) * Real.log (1 + t)), mul_inv,
      ← Real.rpow_neg (by linarith : 0 ≤ 1 + t), show -(1 / p) = -1 / p by ring,
      ← mul_assoc (Real.sqrt (t ^ 2 - 1) ^ ((2 - ((m + 1 : ℕ) : ℝ) - μ₁) / p) * _)]
    gcongr

/-- Optimality counterexample at and above the upper `p` threshold: when `α ≥ 1`,
`μ₁ + μ₂ > α - n`, `1 ≤ p`, and `μ₁ + μ₂ + n - 1 ≤ (α - 1) * p`, `existenceCounterexample1`
belongs to `L^p_{μ₁, μ₂}(ℍ^{m+1})` yet `R_α(|f|)(ξ) = ⊤` and
`¬ IsWeightedKPlaneIntegrableAt hk1 α f ξ` for every `ξ`. -/
theorem counterexample_existence_1 {m k : ℕ} (hk1 : 1 ≤ k)
    {α μ₁ μ₂ p : ℝ} (hα : 1 ≤ α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    (hp1 : 1 ≤ p) (hp_ge : μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1 ≤ (α - 1) * p) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (existenceCounterexample1 m p μ₁ μ₂) ∧
      (∀ ξ : XiK m k, eWeightedKPlaneTransform hk1 α
        (fun x ↦ ‖existenceCounterexample1 m p μ₁ μ₂ x‖ₑ) ξ = ⊤) ∧
      (∀ ξ : XiK m k, ¬ IsWeightedKPlaneIntegrableAt hk1 α
        (existenceCounterexample1 m p μ₁ μ₂) ξ) := by
  have hp_pos : 0 < p := by linarith
  have htop := eWeightedKPlaneTransform_existenceCounterexample1_eq_top (k := k) hk1 hp_pos hp_ge
  refine ⟨memWeightedLpHyp_existenceCounterexample1 (by nlinarith), htop, fun ξ ↦ ?_⟩
  rw [existenceCounterexample1_eq_radialHypOf]
  exact not_isWeightedKPlaneIntegrableAt_radialHypOf_of_eq_top hk1 α
    (measurable_counterexample1Profile m p μ₁ μ₂) ξ
    (existenceCounterexample1_eq_radialHypOf m p μ₁ μ₂ ▸ htop ξ)

/-- Fraction form of the first non-existence counterexample for `α > 1` and
`p ≥ (μ₁ + μ₂ + n - 1) / (α - 1)`. -/
theorem counterexample_existence_1_of_one_lt_alpha {m k : ℕ} (hk1 : 1 ≤ k)
    {α μ₁ μ₂ p : ℝ} (hα : 1 < α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    (hp_ge : (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / (α - 1) ≤ p) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (existenceCounterexample1 m p μ₁ μ₂) ∧
      (∀ ξ : XiK m k, eWeightedKPlaneTransform hk1 α
        (fun x ↦ ‖existenceCounterexample1 m p μ₁ μ₂ x‖ₑ) ξ = ⊤) ∧
      (∀ ξ : XiK m k, ¬ IsWeightedKPlaneIntegrableAt hk1 α
        (existenceCounterexample1 m p μ₁ μ₂) ξ) := by
  have hp_ge' : μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1 ≤ (α - 1) * p := by
    rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr hα)).mp hp_ge
  exact counterexample_existence_1 hk1 hα.le hμ (by nlinarith) hp_ge'

/-! ### 5. Example 4.3 (`CounterExampleExistence2`), Sharp Repair, and Erratum Witnesses -/

private def counterexample2Profile (m : ℕ) (p μ₁ μ₂ q t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 - 1) ^ (-μ₁ / p) * t ^ ((1 - μ₂) / p) *
    (2 + Real.sqrt (t ^ 2 - 1)) ^ (-((m + 1 : ℕ) : ℝ) / p) *
    Real.log (2 + Real.sqrt (t ^ 2 - 1)) ^ (-q)

private lemma counterexample2Profile_nonneg {m : ℕ} {p μ₁ μ₂ q t : ℝ} (ht : 1 ≤ t) :
    0 ≤ counterexample2Profile m p μ₁ μ₂ q t := by
  have hlog := Real.log_pos (by linarith [Real.sqrt_nonneg (t ^ 2 - 1)] :
    1 < 2 + Real.sqrt (t ^ 2 - 1))
  dsimp only [counterexample2Profile]; positivity

private lemma measurable_counterexample2Profile (m : ℕ) (p μ₁ μ₂ q : ℝ) :
    Measurable (counterexample2Profile m p μ₁ μ₂ q) := by
  have hsq : Measurable (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1)) :=
    Real.continuous_sqrt.measurable.comp ((continuous_id.pow 2).sub continuous_const).measurable
  exact (((hsq.pow_const _).mul (measurable_id.pow_const _)).mul
    ((measurable_const.add hsq).pow_const _)).mul
    ((Real.measurable_log.comp (measurable_const.add hsq)).pow_const _)

/-- Explicit radial counterexample function for the `μ₁ + μ₂ ≤ α - n` weight regime:
`sinh^{-μ₁/p} cosh^{(1 - μ₂)/p} (2 + sinh)^{-n/p} ln^{-(1 + 1/p)}(2 + sinh)` in `d(0, x)`. -/
def existenceCounterexample2 (m : ℕ) (p μ₁ μ₂ : ℝ) (x : HypSpace m) : ℝ :=
  Real.sinh (hypDist (hypOrigin m) x) ^ (-μ₁ / p) *
    Real.cosh (hypDist (hypOrigin m) x) ^ ((1 - μ₂) / p) *
    (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-((m + 1 : ℕ) : ℝ) / p) *
    Real.log (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-(1 + 1 / p))

theorem existenceCounterexample2_def (m : ℕ) (p μ₁ μ₂ : ℝ) :
    existenceCounterexample2 m p μ₁ μ₂ = fun x ↦
      Real.sinh (hypDist (hypOrigin m) x) ^ (-μ₁ / p) *
        Real.cosh (hypDist (hypOrigin m) x) ^ ((1 - μ₂) / p) *
        (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-((m + 1 : ℕ) : ℝ) / p) *
        Real.log (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-(1 + 1 / p)) := by rfl

@[simp]
theorem existenceCounterexample2_apply (m : ℕ) (p μ₁ μ₂ : ℝ) (x : HypSpace m) :
    existenceCounterexample2 m p μ₁ μ₂ x =
      Real.sinh (hypDist (hypOrigin m) x) ^ (-μ₁ / p) *
        Real.cosh (hypDist (hypOrigin m) x) ^ ((1 - μ₂) / p) *
        (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-((m + 1 : ℕ) : ℝ) / p) *
        Real.log (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-(1 + 1 / p)) := by rfl

private lemma existenceCounterexample2_eq_radialHypOf (m : ℕ) (p μ₁ μ₂ : ℝ) :
    existenceCounterexample2 m p μ₁ μ₂ =
      radialHypOf m (counterexample2Profile m p μ₁ μ₂ (1 + 1 / p)) := by
  funext x; rw [existenceCounterexample2_apply, radialHypOf_apply, counterexample2Profile,
    show Real.cosh (hypDist (hypOrigin m) x) ^ 2 - 1 = Real.sinh (hypDist (hypOrigin m) x) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (hypDist (hypOrigin m) x)],
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _))]

/-- Sharp `ln⁻¹` variant of `existenceCounterexample2` repairing the critical boundary
`(α - 1) * p = μ₁ + μ₂ + n - 1` (in particular `α = 1, μ₁ + μ₂ = 1 - n, p > 1`). -/
def existenceCounterexample2Sharp (m : ℕ) (p μ₁ μ₂ : ℝ) (x : HypSpace m) : ℝ :=
  Real.sinh (hypDist (hypOrigin m) x) ^ (-μ₁ / p) *
    Real.cosh (hypDist (hypOrigin m) x) ^ ((1 - μ₂) / p) *
    (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-((m + 1 : ℕ) : ℝ) / p) *
    Real.log (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-1 : ℝ)

theorem existenceCounterexample2Sharp_def (m : ℕ) (p μ₁ μ₂ : ℝ) :
    existenceCounterexample2Sharp m p μ₁ μ₂ = fun x ↦
      Real.sinh (hypDist (hypOrigin m) x) ^ (-μ₁ / p) *
        Real.cosh (hypDist (hypOrigin m) x) ^ ((1 - μ₂) / p) *
        (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-((m + 1 : ℕ) : ℝ) / p) *
        Real.log (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-1 : ℝ) := by rfl

@[simp]
theorem existenceCounterexample2Sharp_apply (m : ℕ) (p μ₁ μ₂ : ℝ) (x : HypSpace m) :
    existenceCounterexample2Sharp m p μ₁ μ₂ x =
      Real.sinh (hypDist (hypOrigin m) x) ^ (-μ₁ / p) *
        Real.cosh (hypDist (hypOrigin m) x) ^ ((1 - μ₂) / p) *
        (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-((m + 1 : ℕ) : ℝ) / p) *
        Real.log (2 + Real.sinh (hypDist (hypOrigin m) x)) ^ (-1 : ℝ) := by rfl

private lemma existenceCounterexample2Sharp_eq_radialHypOf (m : ℕ) (p μ₁ μ₂ : ℝ) :
    existenceCounterexample2Sharp m p μ₁ μ₂ =
      radialHypOf m (counterexample2Profile m p μ₁ μ₂ 1) := by
  funext x; rw [existenceCounterexample2Sharp_apply, radialHypOf_apply, counterexample2Profile,
    show Real.cosh (hypDist (hypOrigin m) x) ^ 2 - 1 = Real.sinh (hypDist (hypOrigin m) x) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (hypDist (hypOrigin m) x)],
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _))]

private lemma memWeightedLpHyp_counterexample2_family {m : ℕ} {p μ₁ μ₂ q : ℝ}
    (hp : 0 < p) (hpq : 1 < p * q) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂
      (radialHypOf m (counterexample2Profile m p μ₁ μ₂ q)) := by
  have hf_meas := measurable_counterexample2Profile m p μ₁ μ₂ q
  refine memWeightedLpHyp_radialHypOf_of_lintegral hp hf_meas ?_
  rw [lintegral_hypWeightMeasure_radialHypOf_r μ₁ μ₂
    (show Measurable (fun t ↦ ENNReal.ofReal (|counterexample2Profile m p μ₁ μ₂ q t| ^ p)) from
      ((continuous_abs.measurable.comp hf_meas).pow_const p).ennreal_ofReal)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  have h_le : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (|counterexample2Profile m p μ₁ μ₂ q (Real.cosh r)| ^ p) *
        ENNReal.ofReal (Real.sinh r ^ (μ₁ + (m : ℝ)) * Real.cosh r ^ μ₂) ≤
      ENNReal.ofReal ((2 + Real.sinh r)⁻¹ * Real.cosh r *
        Real.log (2 + Real.sinh r) ^ (-(p * q))) := fun r (hr : 0 < r) ↦ by
    have hsh := Real.sinh_pos_iff.mpr hr; have hch := Real.cosh_pos r
    have hlog := Real.log_pos (by linarith : 1 < 2 + Real.sinh r)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), show
      counterexample2Profile m p μ₁ μ₂ q (Real.cosh r) =
        Real.sinh r ^ (-μ₁ / p) * Real.cosh r ^ ((1 - μ₂) / p) *
          (2 + Real.sinh r) ^ (-nR / p) * Real.log (2 + Real.sinh r) ^ (-q) by
      dsimp only [counterexample2Profile]
      rw [show Real.cosh r ^ 2 - 1 = Real.sinh r ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq r],
        Real.sqrt_sq hsh.le],
      abs_of_pos (by positivity), Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
      Real.mul_rpow (Real.rpow_nonneg hsh.le _) (Real.rpow_nonneg hch.le _),
      ← Real.rpow_mul hsh.le, ← Real.rpow_mul hch.le,
      ← Real.rpow_mul (by linarith : 0 ≤ 2 + Real.sinh r), ← Real.rpow_mul hlog.le,
      show (-μ₁ / p) * p = -μ₁ by field_simp [hp.ne'],
      show ((1 - μ₂) / p) * p = 1 - μ₂ by field_simp [hp.ne'],
      show (-nR / p) * p = -nR by field_simp [hp.ne'], show (-q) * p = -(p * q) by ring]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (Real.sinh r ^ (-μ₁) * Real.cosh r ^ (1 - μ₂) * (2 + Real.sinh r) ^ (-nR) *
            Real.log (2 + Real.sinh r) ^ (-(p * q))) *
            (Real.sinh r ^ (μ₁ + (m : ℝ)) * Real.cosh r ^ μ₂)
        = (Real.sinh r ^ (-μ₁) * Real.sinh r ^ (μ₁ + (m : ℝ))) * (2 + Real.sinh r) ^ (-nR) *
            (Real.cosh r ^ (1 - μ₂) * Real.cosh r ^ μ₂) *
            Real.log (2 + Real.sinh r) ^ (-(p * q)) := by ring
      _ ≤ (2 + Real.sinh r) ^ (m : ℝ) * (2 + Real.sinh r) ^ (-nR) * Real.cosh r *
            Real.log (2 + Real.sinh r) ^ (-(p * q)) := by
          rw [← Real.rpow_add hsh, show -μ₁ + (μ₁ + (m : ℝ)) = (m : ℝ) by ring,
            ← Real.rpow_add hch, sub_add_cancel, Real.rpow_one]; gcongr; linarith
      _ = (2 + Real.sinh r)⁻¹ * Real.cosh r * Real.log (2 + Real.sinh r) ^ (-(p * q)) := by
          rw [← Real.rpow_add (by linarith), show (m : ℝ) + -nR = -1 by dsimp [nR]; push_cast; ring,
            Real.rpow_neg_one]
  let g : ℝ → ℝ := fun r ↦ Real.log (2 + Real.sinh r)
  have him : g '' Set.Ioi (0 : ℝ) = Set.Ioi (Real.log 2) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, g]
    refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ Real.log_lt_log (by norm_num)
      (by linarith [Real.sinh_pos_iff.mpr hr]), fun hu ↦ ?_⟩
    have hexp : (2 : ℝ) < Real.exp u :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm ▸ Real.exp_lt_exp.mpr hu
    exact ⟨Real.arsinh (Real.exp u - 2), Real.sinh_pos_iff.mp (by rw [Real.sinh_arsinh]; linarith),
      by rw [Real.sinh_arsinh, add_sub_cancel, Real.log_exp]⟩
  have hmono : MonotoneOn g (Set.Ioi 0) := fun r₁ hr₁ _ _ hle ↦ Real.log_le_log
    (by linarith [Real.sinh_pos_iff.mpr hr₁]) (by linarith [Real.sinh_le_sinh.mpr hle])
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt g ((2 + Real.sinh r)⁻¹ * Real.cosh r) (Set.Ioi 0) r := fun r hr ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ 2 + Real.sinh x) (Real.cosh r) r := by
      simpa using (Real.hasDerivAt_sinh r).const_add (2 : ℝ)
    convert (hd.log (by linarith [Real.sinh_pos_iff.mpr hr.out])).hasDerivWithinAt using 1; ring
  refine (setLIntegral_mono' measurableSet_Ioi h_le).trans_lt (lt_of_eq_of_lt
    (b := ∫⁻ u in Set.Ioi (Real.log 2), ENNReal.ofReal (u ^ (-(p * q)))) ?_ ?_)
  · rw [← him, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hderiv hmono]
    exact setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr
        (by linarith [Real.sinh_pos_iff.mpr hr])) (Real.cosh_pos r).le), mul_assoc]
  · exact (setLIntegral_congr_fun measurableSet_Ioi fun u (hu : Real.log 2 < u) ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos
        (lt_trans (Real.log_pos (by norm_num)) hu) _)]).trans_lt
      ((integrableOn_Ioi_rpow_iff (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
        (by linarith)).hasFiniteIntegral

/-- Membership of `existenceCounterexample2` in `L^p_{μ₁, μ₂}(ℍ^{m+1})` for all `1 ≤ p`. -/
theorem memWeightedLpHyp_existenceCounterexample2 {m : ℕ} {p μ₁ μ₂ : ℝ} (hp : 1 ≤ p) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (existenceCounterexample2 m p μ₁ μ₂) := by
  rw [existenceCounterexample2_eq_radialHypOf]; have hp0 : 0 < p := by linarith
  exact memWeightedLpHyp_counterexample2_family hp0
    (by rw [mul_add, mul_one, mul_one_div_cancel hp0.ne']; linarith)

/-- Membership of `existenceCounterexample2Sharp` in `L^p_{μ₁, μ₂}(ℍ^{m+1})` for all `1 < p`. -/
theorem memWeightedLpHyp_existenceCounterexample2Sharp {m : ℕ} {p μ₁ μ₂ : ℝ} (hp : 1 < p) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (existenceCounterexample2Sharp m p μ₁ μ₂) :=
  existenceCounterexample2Sharp_eq_radialHypOf m p μ₁ μ₂ ▸
    memWeightedLpHyp_counterexample2_family (by linarith) (by linarith)

private lemma eWeightedKPlaneTransform_counterexample2_family_eq_top
    {m k : ℕ} (hk1 : 1 ≤ k) {α μ₁ μ₂ p q : ℝ} (hp : 0 < p) (hq : 0 < q) (ξ : XiK m k)
    (hdiv : ∀ T₀ : ℝ, 1 ≤ T₀ → ∫⁻ t in Set.Ioi T₀, ENNReal.ofReal
      (t ^ (α - 1 - (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p - 1) *
        Real.log (2 * t) ^ (-q)) = ⊤) :
    eWeightedKPlaneTransform hk1 α
      (fun x ↦ ‖radialHypOf m (counterexample2Profile m p μ₁ μ₂ q) x‖ₑ) ξ = ⊤ := by
  set nR : ℝ := ((m + 1 : ℕ) : ℝ); set c : ℝ := Real.cosh (distOriginXiK ξ)
  have hc : 1 ≤ c := Real.one_le_cosh _; set T₀ : ℝ := max (2 * c) 4
  have hT₀_ge_c : c ≤ T₀ := le_trans (by linarith) (le_max_left _ _)
  set Cα : ℝ := min ((3 / 4 : ℝ) ^ (α / 2 - 1)) (1 ^ (α / 2 - 1))
  set C₂ : ℝ := min ((Real.sqrt 3 / 2) ^ (-μ₁ / p)) (1 ^ (-μ₁ / p)) *
    min (1 ^ (-nR / p)) ((2 : ℝ) ^ (-nR / p)) * Cα
  have hC₂_pos : 0 < C₂ := by positivity
  set E : ℝ := α - 1 - (μ₁ + μ₂ + nR - 1) / p
  refine eWeightedKPlaneTransform_radialHypOf_eq_top_of_lower hk1 α
    (measurable_counterexample2Profile m p μ₁ μ₂ q) ξ hT₀_ge_c
    (L := fun t ↦ C₂ * (t ^ (E - 1) * Real.log (2 * t) ^ (-q))) ?_ (fun t ht ↦ ?_)
  · simp_rw [ENNReal.ofReal_mul hC₂_pos.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hdiv T₀ (le_trans hc hT₀_ge_c),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₂_pos).ne']
  · have ht_2c : 2 * c ≤ t := le_trans (le_max_left _ _) ht.le
    have ht_4 : 4 ≤ t := le_trans (le_max_right _ _) ht.le
    have ht_pos : 0 < t := by linarith
    have h2s_hi := two_add_sqrt_sq_sub_one_le (by linarith : 2 ≤ t)
    have h2s_gt1 : 1 < 2 + Real.sqrt (t ^ 2 - 1) := by linarith [Real.sqrt_nonneg (t ^ 2 - 1)]
    have hpow_sqrt := sqrt_sq_sub_one_rpow_ge (e := -μ₁ / p) (by linarith : 2 ≤ t)
    have hpow_2s := min_mul_rpow_le_of_le zero_lt_one (by norm_num : (0 : ℝ) < 2) ht_pos
      (by linarith [two_add_sqrt_sq_sub_one_ge (by linarith : 2 ≤ t)]) h2s_hi (A := -nR / p)
    have hpow_log : Real.log (2 * t) ^ (-q) ≤ Real.log (2 + Real.sqrt (t ^ 2 - 1)) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (Real.log_pos h2s_gt1) (Real.log_le_log (by linarith) h2s_hi)
        (by linarith)
    have hlog_nn := Real.rpow_nonneg (Real.log_pos (by linarith : 1 < 2 * t)).le (-q)
    have hlog2s_nn := Real.rpow_nonneg (Real.log_pos h2s_gt1).le (-q)
    have hker := sq_sub_cosh_sq_rpow_ge (α := α) hc ht_2c
    rw [abs_of_nonneg (counterexample2Profile_nonneg (by linarith))]
    have hpow_t : t ^ (E - 1) =
        t ^ (-μ₁ / p) * t ^ ((1 - μ₂) / p) * t ^ (-nR / p) * t ^ (α - 2) := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      congr 1; dsimp only [E]; field_simp [hp.ne']; ring
    rw [show C₂ * (t ^ (E - 1) * Real.log (2 * t) ^ (-q)) =
        (min ((Real.sqrt 3 / 2) ^ (-μ₁ / p)) (1 ^ (-μ₁ / p)) * t ^ (-μ₁ / p)) *
          t ^ ((1 - μ₂) / p) * (min (1 ^ (-nR / p)) ((2 : ℝ) ^ (-nR / p)) * t ^ (-nR / p)) *
          Real.log (2 * t) ^ (-q) * (Cα * t ^ (α - 2)) by rw [hpow_t]; dsimp only [C₂]; ring]
    dsimp only [counterexample2Profile]; gcongr

/-- Optimality counterexample for strict threshold exceedance: whenever `1 ≤ p` and
`μ₁ + μ₂ + n - 1 < (α - 1) * p`, `existenceCounterexample2` belongs to `L^p_{μ₁, μ₂}(ℍ^{m+1})`
yet `R_α(|f₂|)(ξ) = ⊤` and `¬ IsWeightedKPlaneIntegrableAt hk1 α f₂ ξ` for every `ξ`. -/
theorem counterexample_existence_2 {m k : ℕ} (hk1 : 1 ≤ k)
    {α μ₁ μ₂ p : ℝ} (hp1 : 1 ≤ p)
    (h_exp : μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1 < (α - 1) * p) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (existenceCounterexample2 m p μ₁ μ₂) ∧
      (∀ ξ : XiK m k, eWeightedKPlaneTransform hk1 α
        (fun x ↦ ‖existenceCounterexample2 m p μ₁ μ₂ x‖ₑ) ξ = ⊤) ∧
      (∀ ξ : XiK m k, ¬ IsWeightedKPlaneIntegrableAt hk1 α
        (existenceCounterexample2 m p μ₁ μ₂) ξ) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < 1 + 1 / p := by positivity
  have hE : 0 < α - 1 - (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p := by
    have := (div_lt_iff₀ hp_pos).mpr h_exp; linarith
  have htop : ∀ ξ : XiK m k, eWeightedKPlaneTransform hk1 α
      (fun x ↦ ‖existenceCounterexample2 m p μ₁ μ₂ x‖ₑ) ξ = ⊤ := fun ξ ↦
    existenceCounterexample2_eq_radialHypOf m p μ₁ μ₂ ▸
      eWeightedKPlaneTransform_counterexample2_family_eq_top hk1 hp_pos hq_pos ξ
        fun _ hT₀ ↦ lintegral_Ioi_rpow_sub_one_mul_log_eq_top hT₀ hE hq_pos
  refine ⟨memWeightedLpHyp_existenceCounterexample2 hp1, htop, fun ξ ↦ ?_⟩
  rw [existenceCounterexample2_eq_radialHypOf]
  exact not_isWeightedKPlaneIntegrableAt_radialHypOf_of_eq_top hk1 α
    (measurable_counterexample2Profile m p μ₁ μ₂ (1 + 1 / p)) ξ
    (existenceCounterexample2_eq_radialHypOf m p μ₁ μ₂ ▸ htop ξ)

/-- Corollary of `counterexample_existence_2` in the `1 ≤ α`, `μ₁ + μ₂ ≤ α - n` regime
(excluding the boundary `(α = 1, μ₁ + μ₂ = 1 - n, p > 1)`). -/
theorem counterexample_existence_2_of_one_le_alpha {m k : ℕ} (hk1 : 1 ≤ k)
    {α μ₁ μ₂ p : ℝ} (hα : 1 ≤ α) (hp1 : 1 ≤ p)
    (h_case : μ₁ + μ₂ < α - ((m + 1 : ℕ) : ℝ) ∨
      (1 < α ∧ μ₁ + μ₂ = α - ((m + 1 : ℕ) : ℝ) ∧ 1 < p)) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (existenceCounterexample2 m p μ₁ μ₂) ∧
      (∀ ξ : XiK m k, eWeightedKPlaneTransform hk1 α
        (fun x ↦ ‖existenceCounterexample2 m p μ₁ μ₂ x‖ₑ) ξ = ⊤) ∧
      (∀ ξ : XiK m k, ¬ IsWeightedKPlaneIntegrableAt hk1 α
        (existenceCounterexample2 m p μ₁ μ₂) ξ) :=
  counterexample_existence_2 hk1 hp1
    (by rcases h_case with hlt | ⟨hα1, heq, hp_gt⟩ <;> nlinarith)

/-- Sharp divergence counterexample replacing `ln^{1 + 1/p}` by `ln^1`: gives an
`L^p_{μ₁, μ₂}(ℍ^{m+1})` function with `R_α(|f|)(ξ) = ⊤` everywhere for `1 < p` and
`μ₁ + μ₂ + n - 1 ≤ (α - 1) * p` (covering `α = 1, μ₁ + μ₂ = 1 - n, p > 1`). -/
theorem counterexample_existence_sharp {m k : ℕ} (hk1 : 1 ≤ k)
    {α μ₁ μ₂ p : ℝ} (hp1 : 1 < p)
    (h_exp : μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1 ≤ (α - 1) * p) :
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ (existenceCounterexample2Sharp m p μ₁ μ₂) ∧
      (∀ ξ : XiK m k, eWeightedKPlaneTransform hk1 α
        (fun x ↦ ‖existenceCounterexample2Sharp m p μ₁ μ₂ x‖ₑ) ξ = ⊤) ∧
      (∀ ξ : XiK m k, ¬ IsWeightedKPlaneIntegrableAt hk1 α
        (existenceCounterexample2Sharp m p μ₁ μ₂) ξ) := by
  have hp_pos : 0 < p := by linarith
  have hE : 0 ≤ α - 1 - (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p := by
    have := (div_le_iff₀ hp_pos).mpr h_exp; linarith
  have htop : ∀ ξ : XiK m k, eWeightedKPlaneTransform hk1 α
      (fun x ↦ ‖existenceCounterexample2Sharp m p μ₁ μ₂ x‖ₑ) ξ = ⊤ := fun ξ ↦ by
    rw [existenceCounterexample2Sharp_eq_radialHypOf]
    refine eWeightedKPlaneTransform_counterexample2_family_eq_top hk1 hp_pos one_pos ξ
      fun T₀ hT₀ ↦ top_unique (lintegral_Ioi_mul_log_inv_eq_top T₀ ▸
        setLIntegral_mono' measurableSet_Ioi fun t (ht : T₀ < t) ↦ ?_)
    have ht_le : t⁻¹ ≤ t ^ (α - 1 - (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p - 1) := by
      rw [← Real.rpow_neg_one t]
      exact Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht.le) (by linarith)
    rw [Real.rpow_neg_one]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ht_le
      (inv_nonneg.mpr (Real.log_pos (by linarith)).le))
  refine ⟨memWeightedLpHyp_existenceCounterexample2Sharp hp1, htop, fun ξ ↦ ?_⟩
  rw [existenceCounterexample2Sharp_eq_radialHypOf]
  exact not_isWeightedKPlaneIntegrableAt_radialHypOf_of_eq_top hk1 α
    (measurable_counterexample2Profile m p μ₁ μ₂ 1) ξ
    (existenceCounterexample2Sharp_eq_radialHypOf m p μ₁ μ₂ ▸ htop ξ)

/-- Whenever `0 < α < 1`, `α - (m + 1) ≤ μ₁ + μ₂`, and `1 ≤ p < ∞`, `R_α` is well-defined
almost everywhere on all of `L^p_{μ₁, μ₂}(ℍ^{m+1})`, showing `α ≥ 1` is not optimal. -/
theorem existence_of_alpha_lt_one {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : α - ((m + 1 : ℕ) : ℝ) ≤ μ₁ + μ₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    (∀ᵐ ξ ∂xiKMeasure m k hk, IsWeightedKPlaneIntegrableAt hk1 α f ξ) ∧
      (∀ᵐ ξ ∂xiKMeasure m k hk, eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt
  · rcases eq_or_lt_of_le hμ with hμ_eq | hμ_gt
    · exact existence_on_weightedL1_boundary hk1 hk hα0 hμ_eq.symm hf
    · obtain ⟨_, _, _, _, h⟩ := existence_on_weightedL1_strict hk1 hk hα0 hμ_gt
      exact ⟨(h hf).2.1, (h hf).2.2⟩
  · have hp_gt' := hp_gt
    have hp_toReal_gt : 1 < p.toReal := by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_toReal hp_top] at hp_gt'
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
        (zero_lt_one.trans hp_gt).ne' hp_top)).mp hp_gt'
    obtain ⟨_, _, _, _, h⟩ := existence_on_weightedLp_of_one_lt hk1 hk hα0 hp_gt hp_top
      (by nlinarith : (α - 1) * p.toReal < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    exact ⟨(h hf).2.1, (h hf).2.2⟩

private lemma erratum_example4_3_witness {α μ₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hμ₂ : μ₂ = α - 2) :
    let f := existenceCounterexample2 1 2 0 μ₂
    MemWeightedLpHyp 1 (ENNReal.ofReal 2) 0 μ₂ f ∧
      (∀ ξ : XiK 1 1, IsWeightedKPlaneIntegrableAt (le_rfl) α f ξ ∧
        eWeightedKPlaneTransform (le_rfl) α (fun x ↦ ‖f x‖ₑ) ξ < ⊤) := by
  intro f; refine ⟨memWeightedLpHyp_existenceCounterexample2 (by norm_num), fun ξ ↦ ?_⟩
  have hf_meas := measurable_counterexample2Profile 1 2 0 μ₂ (1 + 1 / 2)
  have h_int : IsWeightedKPlaneIntegrableAt (le_rfl) α f ξ := by
    dsimp only [f]
    rw [existenceCounterexample2_eq_radialHypOf,
      isWeightedKPlaneIntegrableAt_radialHypOf_iff (le_rfl) α hf_meas.stronglyMeasurable ξ]
    set c : ℝ := Real.cosh (distOriginXiK ξ); have hc : 1 ≤ c := Real.one_le_cosh _
    have hsm : AEStronglyMeasurable (fun t : ℝ ↦ (t ^ 2 - c ^ 2) ^ (α / 2 - 1) •
        counterexample2Profile 1 2 0 μ₂ (1 + 1 / 2) t) (volume.restrict (Set.Ioi c)) :=
      ((((continuous_id.pow 2).sub continuous_const).measurable.pow_const _).smul
        hf_meas).aestronglyMeasurable
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hint_ioc := integrableOn_Ioc_sq_sub_smul (c := c) (s := α / 2 - 1)
      (M := (2 * c) ^ ((1 - μ₂) / 2) * 2⁻¹ * Real.log 2 ^ (-(1 + 1 / 2 : ℝ))) (by linarith)
      (by linarith) (by linarith) (hsm.mono_set Set.Ioc_subset_Ioi_self)
      fun t ht ↦ by
        have h2s : 2 ≤ 2 + Real.sqrt (t ^ 2 - 1) := by linarith [Real.sqrt_nonneg (t ^ 2 - 1)]
        have h1 := Real.rpow_le_rpow (by linarith [ht.1]) ht.2
          (by linarith [hμ₂] : 0 ≤ (1 - μ₂) / 2)
        have h2 : (2 + Real.sqrt (t ^ 2 - 1)) ^ (-((1 + 1 : ℕ) : ℝ) / 2) ≤ 2⁻¹ := by
          rw [show -((1 + 1 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
          exact inv_anti₀ (by norm_num) h2s
        have h3 := Real.rpow_le_rpow_of_nonpos hlog2_pos (Real.log_le_log (by norm_num) h2s)
          (by norm_num : -(1 + 1 / 2 : ℝ) ≤ 0)
        rw [abs_of_nonneg (counterexample2Profile_nonneg (by linarith [ht.1]))]
        dsimp only [counterexample2Profile]
        rw [show Real.sqrt (t ^ 2 - 1) ^ (-(0 : ℝ) / 2) = 1 by simp, one_mul]
        exact mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_nonneg (by linarith) _)) h3
          (Real.rpow_nonneg (Real.log_pos (by linarith)).le _) (by positivity)
    set C_hi : ℝ := (3 / 4 : ℝ) ^ (α / 2 - 1)
    have hint_dom : IntegrableOn (fun t : ℝ ↦ t⁻¹ * Real.log t ^ (-(1 + 1 / 2 : ℝ)))
        (Set.Ioi (2 * c)) := by
      refine ⟨(measurable_id.inv.mul (Real.measurable_log.pow_const _)).aestronglyMeasurable, ?_⟩
      refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 2 * c < t) ↦ ?_).trans_lt
        (lintegral_Ioi_add_inv_mul_log_rpow_lt_top (a := 2 * c) (c := 0) (q := 1 + 1 / 2)
          (by linarith) (by norm_num))
      have hlog := Real.log_pos (by linarith : 1 < t)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith))
        (Real.rpow_nonneg hlog.le _)), zero_add]
    have hint_ioi : IntegrableOn (fun t : ℝ ↦ (t ^ 2 - c ^ 2) ^ (α / 2 - 1) •
        counterexample2Profile 1 2 0 μ₂ (1 + 1 / 2) t) (Set.Ioi (2 * c)) := by
      refine (hint_dom.const_mul C_hi).mono' (hsm.mono_set (Set.Ioi_subset_Ioi (by linarith))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 * c < t)
      have ht_pos : 0 < t := by linarith
      have hsq_pos : 0 < t ^ 2 - c ^ 2 := by nlinarith
      have h2s := two_add_sqrt_sq_sub_one_ge (by linarith : 2 ≤ t)
      have hlogt := Real.log_pos (by linarith : 1 < t)
      have hker_le : (t ^ 2 - c ^ 2) ^ (α / 2 - 1) ≤ C_hi * t ^ (α - 2) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith : (3 / 4 : ℝ) * t ^ 2 ≤ t ^ 2 - c ^ 2) (by linarith)).trans_eq ?_
        rw [Real.mul_rpow (by norm_num) (sq_nonneg t), ← Real.rpow_natCast t 2,
          ← Real.rpow_mul ht_pos.le]; congr 2; simp; ring
      have hprof_le : |counterexample2Profile 1 2 0 μ₂ (1 + 1 / 2) t| ≤
          t ^ ((1 - μ₂) / 2 - 1) * Real.log t ^ (-(1 + 1 / 2 : ℝ)) := by
        rw [abs_of_nonneg (counterexample2Profile_nonneg (by linarith))]
        dsimp only [counterexample2Profile]
        have h2 : (2 + Real.sqrt (t ^ 2 - 1)) ^ (-((1 + 1 : ℕ) : ℝ) / 2) ≤ t⁻¹ := by
          rw [show -((1 + 1 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
          exact inv_anti₀ ht_pos h2s
        have h3 := Real.rpow_le_rpow_of_nonpos hlogt (Real.log_le_log ht_pos h2s)
          (by norm_num : -(1 + 1 / 2 : ℝ) ≤ 0)
        rw [show Real.sqrt (t ^ 2 - 1) ^ (-(0 : ℝ) / 2) = 1 by simp, one_mul,
          show (1 - μ₂) / 2 - 1 = (1 - μ₂) / 2 + -1 by ring,
          Real.rpow_add ht_pos, Real.rpow_neg_one]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht_pos.le _)) h3
          (Real.rpow_nonneg (Real.log_pos (by linarith : 1 < 2 + Real.sqrt (t ^ 2 - 1))).le _)
          (by positivity)
      have hcomb : t ^ (α - 2) * t ^ ((1 - μ₂) / 2 - 1) ≤ t⁻¹ := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_neg_one t]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hμ₂])
      have hlogt_nn := Real.rpow_nonneg hlogt.le (-(1 + 1 / 2 : ℝ))
      rw [smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hsq_pos.le _), Real.norm_eq_abs]
      refine (mul_le_mul hker_le hprof_le (abs_nonneg _) (by positivity)).trans ?_
      rw [show (C_hi * t ^ (α - 2)) * (t ^ ((1 - μ₂) / 2 - 1) * Real.log t ^ (-(1 + 1 / 2 : ℝ))) =
          C_hi * ((t ^ (α - 2) * t ^ ((1 - μ₂) / 2 - 1)) *
            Real.log t ^ (-(1 + 1 / 2 : ℝ))) by ring]
      gcongr
    exact Set.Ioc_union_Ioi_eq_Ioi (by linarith : c ≤ 2 * c) ▸ hint_ioc.union hint_ioi
  refine ⟨h_int, ?_⟩
  dsimp only [f] at h_int ⊢; rw [existenceCounterexample2_eq_radialHypOf] at h_int ⊢
  exact (isWeightedKPlaneIntegrableAt_iff_eWeightedKPlaneTransform_lt_top (le_rfl) α
    (measurable_radialHypOf 1 hf_meas).aestronglyMeasurable).mp h_int

/-- Counterexample witness at `α = 1, μ₁ + μ₂ = 1 - n, p > 1`: for `m = 1, k = 1`, `α = 1`,
`μ₁ = 0`, `μ₂ = -1` (`μ₁ + μ₂ = -1 = 1 - 2`), and `p = 2 > 1`, `existenceCounterexample2` belongs
to `L^2_{0, -1}(ℍ^2)` yet is `R_1`-integrable (`< ⊤`) for every `ξ : XiK 1 1`. -/
theorem erratum_example4_3_alpha_one :
    let f := existenceCounterexample2 1 2 0 (-1)
    MemWeightedLpHyp 1 (ENNReal.ofReal 2) 0 (-1) f ∧
      (∀ ξ : XiK 1 1, IsWeightedKPlaneIntegrableAt (le_rfl) 1 f ξ ∧
        eWeightedKPlaneTransform (le_rfl) 1 (fun x ↦ ‖f x‖ₑ) ξ < ⊤) :=
  erratum_example4_3_witness zero_lt_one le_rfl (by norm_num)

/-- Counterexample witness at `0 < α < 1, μ₁ + μ₂ = α - n, p > 1`: for `m = 1, k = 1`,
`α = 1 / 2`, `μ₁ = 0`, `μ₂ = -3 / 2` (`μ₁ + μ₂ = 1 / 2 - 2`), and `p = 2 > 1`,
`existenceCounterexample2` belongs to `L^2_{0, -3/2}(ℍ^2)` yet is `R_{1/2}`-integrable (`< ⊤`)
for every `ξ : XiK 1 1`. -/
theorem erratum_example4_3_alpha_lt_one :
    let f := existenceCounterexample2 1 2 0 (-3 / 2)
    MemWeightedLpHyp 1 (ENNReal.ofReal 2) 0 (-3 / 2) f ∧
      (∀ ξ : XiK 1 1, IsWeightedKPlaneIntegrableAt (le_rfl) (1 / 2) f ξ ∧
        eWeightedKPlaneTransform (le_rfl) (1 / 2) (fun x ↦ ‖f x‖ₑ) ξ < ⊤) :=
  erratum_example4_3_witness (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2610_39502

end
