module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Routh, Shuyang Bai, "Heavy Tailed
   Homogeneous Structural Causal Models", arXiv:2604.04118, https://arxiv.org/abs/2604.04118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04118.HTHSCMTail

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Standardized Causal Tail Coefficients and Causal Direction Identification

Formalization of Section 4 (Definition 5, Lemma 6, Theorem 7,
Table 1, and Remark 8) and the Supplementary Material proof of Lemma 6
(`main.tex`, lines 329–406 and 645–700).

## Main declarations

- `Papers.arxiv_2604_04118.IsLocalStructuralFn.ge_mul_indicator`,
  `Papers.arxiv_2604_04118.IsLocalStructuralFn.ge_mul_indicator_of_eq`:
  Remark 2 homogeneous indicator lower bounds on local structural functions.
- `Papers.arxiv_2604_04118.HTHSCM.integral_cdf_X`: probability integral transform identity
  `𝔼[G_i(X_i)] = 1 / 2` for continuous marginal CDFs.
- `Papers.arxiv_2604_04118.HTHSCM.tendsto_condTailExpectation`,
  `Papers.arxiv_2604_04118.HTHSCM.stdCTC_eq_sum_stdAirMatrix_rpow`: Lemma 6
  proving existence of the standardized Causal Tail Coefficient limit and its exact formula
  `Γ*_{ji} = ∑_{h ∈ An(i) ∩ An(j)} F̃_{hj}^α`.
- `Papers.arxiv_2604_04118.HTHSCM.origCTC`,
  `Papers.arxiv_2604_04118.HTHSCM.stdCTC_eq_two_mul_origCTC_sub_one`: affine relation
  `Γ*_{ji} = 2 Γ_{ji} - 1` with the Gnecco et al. causal tail coefficient (`main.tex` line 346).
- `Papers.arxiv_2604_04118.HTHSCM.stdCTC_eq_one_iff_mem_An`,
  `Papers.arxiv_2604_04118.HTHSCM.stdCTC_eq_zero_iff_disjoint_An`,
  `Papers.arxiv_2604_04118.HTHSCM.causal_cases_iff`: Theorem 7 and
  Table 1 resolving direct causation, reverse causation, absence of causal
  links, and latent common causes from `(Γ*_{12}, Γ*_{21})`.

## Source correspondence

- `main.tex`:
  - Remark 2 (lines 185–191): `IsLocalStructuralFn.ge_mul_indicator`,
    `IsLocalStructuralFn.ge_mul_indicator_of_eq`.
  - Line 346 & Definition 5: `HTHSCM.origCTC`,
    `HTHSCM.stdCTC_eq_two_mul_origCTC_sub_one`.
  - Lemma 6 & Supplementary Material proof (lines 358–363, 645–700):
    `HTHSCM.tendsto_condTailExpectation`, `HTHSCM.stdCTC_eq_sum_stdAirMatrix_rpow`.
  - Theorem 7, Table 1, and Remark 8 (lines 367–405):
    `HTHSCM.stdCTC_eq_one_iff_mem_An`, `HTHSCM.stdCTC_eq_zero_iff_disjoint_An`,
    `HTHSCM.causal_cases_iff`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Relation Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2604_04118

/-! ### 1. Homogeneous Indicator Lower Bound -/

section IndicatorBound

/-- Remark 2 (lines 185–191): when `x_j = c` on `J` (and `z = c` if `keepNoise = true`),
coordinate deletion monotonicity and 1-homogeneity directly give
`f(x, z) ≥ f(c 1_J) = c f(1_J)` without coordinatewise monotonicity. -/
theorem IsLocalStructuralFn.ge_mul_indicator_of_eq {ι : Type*} [DecidableEq ι]
    {f : (ι → ℝ≥0) → ℝ≥0 → ℝ≥0} (hf : IsLocalStructuralFn f)
    {x : ι → ℝ≥0} {z c : ℝ≥0} (J : Finset ι) (keepNoise : Bool)
    (hne : J.Nonempty ∨ keepNoise = true)
    (hx : ∀ i ∈ J, x i = c) (hz : keepNoise = true → z = c) :
    c * f (fun i ↦ if i ∈ J then 1 else 0) (if keepNoise then 1 else 0) ≤ f x z := by
  have h1 : (fun i ↦ if i ∈ J then x i else 0) = c • fun i ↦ if i ∈ J then (1 : ℝ≥0) else 0 := by
    funext i; by_cases hi : i ∈ J <;> simp [hi, hx]
  have h2 : (if keepNoise then z else 0) = c * if keepNoise then (1 : ℝ≥0) else 0 := by
    cases keepNoise
    · simp
    · simp [hz rfl]
  rw [← hf.homogeneous, ← h1, ← h2]
  exact hf.coordDeletionMono x z J keepNoise hne

/-- Remark 2 (lines 185–191): if a local structural function `f` is
coordinatewise monotone and `x_j ≥ c` on `J` (and `z ≥ c` when `keepNoise = true`), then
`f(x, z) ≥ f(c 1_J) = c f(1_J)`. -/
theorem IsLocalStructuralFn.ge_mul_indicator {ι : Type*} [DecidableEq ι]
    {f : (ι → ℝ≥0) → ℝ≥0 → ℝ≥0} (hf : IsLocalStructuralFn f) (hmono : IsCoordMono f)
    {x : ι → ℝ≥0} {z c : ℝ≥0} (J : Finset ι) (keepNoise : Bool)
    (hx : ∀ i ∈ J, c ≤ x i) (hz : keepNoise = true → c ≤ z) :
    c * f (fun i ↦ if i ∈ J then 1 else 0) (if keepNoise then 1 else 0) ≤ f x z := by
  rw [← hf.homogeneous]
  refine hmono.le_of_le (fun i ↦ ?_) ?_
  · by_cases hi : i ∈ J
    · simpa [hi] using hx i hi
    · simp [hi]
  · cases keepNoise
    · simp
    · simpa using hz rfl

end IndicatorBound

/-! ### 2. Continuous CDFs, Independence, and Lemma 6 -/

namespace HTHSCM

section CausalTailCoeff

variable {V : Type*} [Fintype V] [DecidableEq V] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_of_ub_of_lb {f : ℝ → ℝ} {L : ℝ}
    (hub : ∀ ε > 0, ∃ g : ℝ → ℝ, ∃ L_hi : ℝ, L_hi ≤ L + ε ∧
      Tendsto g atTop (𝓝 L_hi) ∧ ∀ᶠ x in atTop, f x ≤ g x)
    (hlb : ∀ ε > 0, ∃ h : ℝ → ℝ, ∃ L_lo : ℝ, L - ε ≤ L_lo ∧
      Tendsto h atTop (𝓝 L_lo) ∧ ∀ᶠ x in atTop, h x ≤ f x) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, L_hi, hL_hi, hg, hfg⟩ := hub (ε / 2) (half_pos hε)
  obtain ⟨h, L_lo, hL_lo, hh, hhf⟩ := hlb (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hh (ε / 2) (half_pos hε)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hfg
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp hhf
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun x hx ↦ ?_⟩
  have hx1 : N₁ ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hx
  have hx2 : N₂ ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hx
  have hx3 : N₃ ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hx4 : N₄ ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  have h1 : g x - L_hi < ε / 2 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN₁ x hx1)
  have h2 : L_lo - h x < ε / 2 := by
    have := hN₂ x hx2
    rw [Real.dist_eq, abs_sub_comm] at this
    exact (le_abs_self _).trans_lt this
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hN₃ x hx3, hN₄ x hx4]

/-- Continuity of the marginal CDF `G_i` implies that the law of `X_i` is atomless. -/
theorem nullSingletonClass_map_X (M : HTHSCM V Ω μ) (i : V) :
    NullSingletonClass (μ.map fun ω ↦ (M.X i ω : ℝ)) := by
  have : IsProbabilityMeasure (μ.map fun ω ↦ (M.X i ω : ℝ)) := M.isProbabilityMeasure_map_X i
  exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff _ x).mp (M.continuous_cdf i).continuousAt⟩

/-- Probability integral transform expectation: since `G_i` is continuous, `G_i(X_i)` is
uniformly distributed on `[0, 1]`, so `𝔼[G_i(X_i)] = 1 / 2`. -/
theorem integral_cdf_X (M : HTHSCM V Ω μ) (i : V) :
    ∫ ω, ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ)) (M.X i ω : ℝ) ∂μ = 1 / 2 := by
  let ν : Measure ℝ := μ.map fun ω ↦ (M.X i ω : ℝ)
  have : IsProbabilityMeasure ν := M.isProbabilityMeasure_map_X i
  have : NullSingletonClass ν := M.nullSingletonClass_map_X i
  have hcont : Continuous (ProbabilityTheory.cdf ν) := M.continuous_cdf i
  calc
    ∫ ω, ProbabilityTheory.cdf ν (M.X i ω : ℝ) ∂μ
        = ∫ y, ProbabilityTheory.cdf ν y ∂ν :=
          (integral_map (M.measurable_X i).aemeasurable hcont.aestronglyMeasurable).symm
    _ = ∫ u, u ∂(ν.map (ProbabilityTheory.cdf ν)) :=
          (integral_map hcont.measurable.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ u in Set.Icc (0 : ℝ) 1, u := by
          rw [Measure.cdf_map_eq_volume_restrict ν]
    _ = 1 / 2 := by
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le zero_le_one, integral_id]
          norm_num

/-- Whenever `h ∉ An(i)`, the endogenous variable `X_i` and the driving noise `ε_h` are
independent. -/
theorem indepFun_X_eps_of_not_mem_An (M : HTHSCM V Ω μ) {h i : V} (hh : h ∉ An M.D i) :
    IndepFun (fun ω ↦ (M.X i ω : ℝ)) (fun ω ↦ (M.ε h ω : ℝ)) μ := by
  classical
  let S : Finset V := AnFinset M.D i
  let T : Finset V := {h}
  have hST : Disjoint S T :=
    Finset.disjoint_singleton_right.mpr (by simpa [S, mem_AnFinset_iff] using hh)
  have hind : IndepFun (fun ω (k : S) ↦ (M.ε k.1 ω : ℝ))
      (fun ω (k : T) ↦ (M.ε k.1 ω : ℝ)) μ :=
    M.iid_ε.iIndepFun.indepFun_finset S T hST M.measurable_ε
  let φ : (S → ℝ) → ℝ := fun y ↦
    (ancestralAgg M.acyclic M.f i
      (fun k : An M.D i ↦ Real.toNNReal (y ⟨k.1, mem_AnFinset_iff.mpr k.2⟩)) : ℝ)
  have hφ_cont : Continuous φ :=
    NNReal.continuous_coe.comp ((ancestralAgg_continuous M.acyclic M.local_fn i).comp
      (continuous_pi fun k ↦ continuous_real_toNNReal.comp (continuous_apply _)))
  let ψ : (T → ℝ) → ℝ := fun y ↦ y ⟨h, Finset.mem_singleton_self h⟩
  have hψ_cont : Continuous ψ := continuous_apply _
  have hcomp := hind.comp hφ_cont.measurable hψ_cont.measurable
  have hleft : (φ ∘ fun ω (k : S) ↦ (M.ε k.1 ω : ℝ)) = fun ω ↦ (M.X i ω : ℝ) := by
    ext ω
    dsimp [φ]
    rw [M.X_eq_ancestralAgg i ω]
    congr 2
    funext k
    simp
  have hright : (ψ ∘ fun ω (k : T) ↦ (M.ε k.1 ω : ℝ)) = fun ω ↦ (M.ε h ω : ℝ) := rfl
  rwa [hleft, hright] at hcomp

private lemma setIntegral_cdf_X_singleJump_of_not_mem_An (M : HTHSCM V Ω μ) {h i j : V}
    (hh_i : h ∉ An M.D i) (hh_j : h ∈ An M.D j) (x : ℝ) :
    ∫ ω in {ω | x < M.airMatrix h j * (M.ε h ω : ℝ)},
      ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ)) (M.X i ω : ℝ) ∂μ =
      (1 / 2) * μ.real {ω | x < M.airMatrix h j * (M.ε h ω : ℝ)} := by
  have : IsProbabilityMeasure μ := M.isProbabilityMeasure
  let G : ℝ → ℝ := ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ))
  let E : Set Ω := {ω | x < M.airMatrix h j * (M.ε h ω : ℝ)}
  have hpos_air : 0 < M.airMatrix h j := M.airMatrix_pos_of_mem_An hh_j
  let U : Set ℝ := Set.Ioi ((M.airMatrix h j)⁻¹ * x)
  have hE_eq : E = (fun ω ↦ (M.ε h ω : ℝ)) ⁻¹' U := by
    ext ω
    simp only [E, U, mem_ofPred_eq, mem_preimage, mem_Ioi]
    rw [inv_mul_lt_iff₀ hpos_air]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact measurableSet_Ioi.preimage (M.measurable_ε h)
  have hind : IndepFun (fun ω ↦ G (M.X i ω : ℝ))
      (Set.indicator E (fun _ ↦ (1 : ℝ))) μ := by
    have h1 := (M.indepFun_X_eps_of_not_mem_An hh_i).comp (M.continuous_cdf i).measurable
      (measurable_const.indicator measurableSet_Ioi : Measurable (Set.indicator U fun _ ↦ (1 : ℝ)))
    have hright : ((Set.indicator U fun _ ↦ (1 : ℝ)) ∘ fun ω ↦ (M.ε h ω : ℝ)) =
        Set.indicator E (fun _ ↦ (1 : ℝ)) := by
      ext ω
      rw [Function.comp_apply, hE_eq]
      exact Set.indicator_comp_right (g := fun _ : ℝ ↦ (1 : ℝ)) (s := U)
        (f := fun ω ↦ (M.ε h ω : ℝ)) (x := ω)
    rwa [hright] at h1
  have hG_meas : AEStronglyMeasurable (fun ω ↦ G (M.X i ω : ℝ)) μ :=
    ((M.continuous_cdf i).measurable.comp (M.measurable_X i)).aestronglyMeasurable
  have h1_meas : AEStronglyMeasurable (Set.indicator E (fun _ ↦ (1 : ℝ))) μ :=
    (measurable_const.indicator hE_meas).aestronglyMeasurable
  have hmul := hind.integral_fun_mul_eq_mul_integral hG_meas h1_meas
  have hlhs : ∫ ω, G (M.X i ω : ℝ) * Set.indicator E (fun _ ↦ (1 : ℝ)) ω ∂μ =
      ∫ ω in E, G (M.X i ω : ℝ) ∂μ := by
    have hfun : (fun ω ↦ G (M.X i ω : ℝ) * Set.indicator E (fun _ ↦ (1 : ℝ)) ω) =
        Set.indicator E (fun ω ↦ G (M.X i ω : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [hω]
    rw [hfun, integral_indicator hE_meas]
  have hrhs1 : (∫ ω, G (M.X i ω : ℝ) ∂μ) = 1 / 2 := M.integral_cdf_X i
  have hrhs2 : (∫ ω, Set.indicator E (fun _ ↦ (1 : ℝ)) ω ∂μ) = μ.real E :=
    integral_indicator_one hE_meas
  rw [hlhs, hrhs1, hrhs2] at hmul
  exact hmul

private lemma integrable_cdf_X (M : HTHSCM V Ω μ) (i : V) :
    Integrable
      (fun ω ↦ ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ)) (M.X i ω : ℝ)) μ := by
  have : IsProbabilityMeasure μ := M.isProbabilityMeasure
  exact Integrable.of_bound
    (((M.continuous_cdf i).measurable.comp (M.measurable_X i)).aestronglyMeasurable) 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (ProbabilityTheory.cdf_nonneg _ _)]
      exact ProbabilityTheory.cdf_le_one _ _)

private lemma setIntegral_cdf_X_singleJump_of_mem_An (M : HTHSCM V Ω μ) {h i j : V}
    (hh_i : h ∈ An M.D i) (hh_j : h ∈ An M.D j) :
    Tendsto (fun x ↦
        (∫ ω in {ω | x < M.airMatrix h j * (M.ε h ω : ℝ)},
          ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ)) (M.X i ω : ℝ) ∂μ) /
          μ.real {ω | x < (M.X j ω : ℝ)})
      atTop (𝓝 (M.stdAirMatrix h j ^ M.α)) := by
  classical
  have : IsProbabilityMeasure μ := M.isProbabilityMeasure
  have : Fintype (An M.D i) := Subtype.fintype (· ∈ An M.D i)
  let G : ℝ → ℝ := ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ))
  let E : ℝ → Set Ω := fun x ↦ {ω | x < M.airMatrix h j * (M.ε h ω : ℝ)}
  have hpos_i : 0 < M.airMatrix h i := M.airMatrix_pos_of_mem_An hh_i
  have hpos_j : 0 < M.airMatrix h j := M.airMatrix_pos_of_mem_An hh_j
  let c : ℝ := (1 / 2 : ℝ) * (M.airMatrix h i / M.airMatrix h j)
  have hc_pos : 0 < c := mul_pos (by norm_num) (div_pos hpos_i hpos_j)
  let B_bad : ℝ → Set Ω := fun x ↦
    {ω | x < M.airMatrix h j * (M.ε h ω : ℝ) ∧ (M.X i ω : ℝ) ≤ c * x}
  have hE_meas : ∀ x : ℝ, MeasurableSet (E x) := fun x ↦
    measurableSet_lt measurable_const ((M.measurable_ε h).const_mul _)
  have hB_meas : ∀ x : ℝ, MeasurableSet (B_bad x) := fun x ↦
    (hE_meas x).inter (measurableSet_le (M.measurable_X i) measurable_const)
  have hG_int : Integrable (fun ω ↦ G (M.X i ω : ℝ)) μ := M.integrable_cdf_X i
  have hlim_ratio := M.tendsto_singleJump_div_tail_X hh_j
  have hB_lim : Tendsto (fun x ↦ μ.real (B_bad x) / μ.real {ω | x < (M.ε i ω : ℝ)})
      atTop (𝓝 0) := by
    let F_i : (An M.D i → ℝ) → ℝ :=
      fun y ↦ (ancestralAgg M.acyclic M.f i (fun k ↦ Real.toNNReal (y k)) : ℝ)
    have hF_cont : Continuous F_i := M.ancestralAgg_real_continuous i
    have hF_scale : ∀ {x : ℝ} (hx : 0 < x) (ω : Ω),
        F_i (fun k : An M.D i ↦ x⁻¹ * (M.ε k.1 ω : ℝ)) = x⁻¹ * (M.X i ω : ℝ) :=
      fun hx ω ↦ M.ancestralAgg_real_scale i hx ω
    have hF_unit : ∀ (k : An M.D i) {t : ℝ} (ht : 0 < t),
        F_i (Function.update (0 : An M.D i → ℝ) k t) = t * M.airMatrix k.1 i :=
      fun k _ ht ↦ M.ancestralAgg_real_update_zero i k ht
    let S_bad : Set (An M.D i → ℝ) :=
      {y | 1 < M.airMatrix h j * y ⟨h, hh_i⟩ ∧ F_i y ≤ c}
    let projH : (An M.D i → ℝ) → ℝ := fun y ↦ M.airMatrix h j * y ⟨h, hh_i⟩
    have hproj_cont : Continuous projH :=
      continuous_const.mul (continuous_apply (⟨h, hh_i⟩ : An M.D i))
    have hS_meas : MeasurableSet S_bad := by
      rw [show S_bad = (projH ⁻¹' Set.Ioi 1) ∩ (F_i ⁻¹' Set.Iic c) from by
        ext y; simp [S_bad, projH]]
      exact (isOpen_Ioi.preimage hproj_cont).measurableSet.inter
        (isClosed_Iic.preimage hF_cont).measurableSet
    have hr_pos : 0 < (M.airMatrix h j)⁻¹ := inv_pos.mpr hpos_j
    have hS_sep : ∀ y ∈ S_bad, ∃ k : An M.D i, (M.airMatrix h j)⁻¹ ≤ |y k| := by
      rintro y ⟨hgt, _⟩
      refine ⟨⟨h, hh_i⟩, ?_⟩
      have hy_gt : (M.airMatrix h j)⁻¹ < y ⟨h, hh_i⟩ := by
        rwa [inv_lt_iff_one_lt_mul₀' hpos_j]
      exact hy_gt.le.trans (le_abs_self _)
    have hS_front : iidAxisTailMeasure (An M.D i) M.α (frontier S_bad) = 0 := by
      have hcl1 : closure S_bad ⊆ projH ⁻¹' Set.Ici 1 :=
        closure_minimal (fun _ hy ↦ hy.1.le) (isClosed_Ici.preimage hproj_cont)
      have hcl2 : closure S_bad ⊆ F_i ⁻¹' Set.Iic c :=
        closure_minimal (fun _ hy ↦ hy.2) (isClosed_Iic.preimage hF_cont)
      let U : Set (An M.D i → ℝ) := (projH ⁻¹' Set.Ioi 1) ∩ (F_i ⁻¹' Set.Iio c)
      have hU_open : IsOpen U :=
        (isOpen_Ioi.preimage hproj_cont).inter (isOpen_Iio.preimage hF_cont)
      have hU_sub : U ⊆ interior S_bad :=
        interior_maximal (fun _ hy ↦ ⟨hy.1, hy.2.le⟩) hU_open
      have hfr_sub : frontier S_bad ⊆ (projH ⁻¹' {1}) ∪ (F_i ⁻¹' {c}) := by
        intro y ⟨hy_cl, hy_int⟩
        have hp_ge : 1 ≤ projH y := hcl1 hy_cl
        have hF_le : F_i y ≤ c := hcl2 hy_cl
        by_cases hp1 : projH y = 1
        · exact Or.inl hp1
        · refine Or.inr ?_
          by_contra hFc
          apply hy_int
          apply hU_sub
          exact ⟨lt_of_le_of_ne hp_ge (Ne.symm hp1), lt_of_le_of_ne hF_le hFc⟩
      refine measure_mono_null hfr_sub (measure_union_null ?_ ?_)
      · rw [iidAxisTailMeasure_apply M.α
          (isClosed_singleton.measurableSet.preimage hproj_cont.measurable)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkh : k = ⟨h, hh_i⟩
        · subst hkh
          have hsub : {t : ℝ | 0 < t ∧
                Function.update (0 : An M.D i → ℝ) ⟨h, hh_i⟩ t ∈ projH ⁻¹' {1}} ⊆
              {(M.airMatrix h j)⁻¹} := by
            intro t ht
            have heq1 : M.airMatrix h j * t = 1 := by simpa [projH] using ht.2
            simp only [mem_singleton_iff]
            exact eq_inv_of_mul_eq_one_right heq1
          exact measure_mono_null hsub (paretoTailMeasure_singleton M.α _)
        · have hemp : {t : ℝ | 0 < t ∧
                Function.update (0 : An M.D i → ℝ) k t ∈ projH ⁻¹' {1}} = ∅ := by
            ext t
            simp [projH, Function.update_of_ne (Ne.symm hkh)]
          rw [hemp, measure_empty]
      · exact M.iidAxisTailMeasure_preimage_ancestralAgg_eq_zero i c
    have hvague := vagueTendsto_iidAxisTailMeasure (M.iid_ε.comp_injective Subtype.val_injective)
      (fun k ↦ M.rv_ε k.1) ⟨i, self_mem_An M.D i⟩ hr_pos hS_sep hS_meas hS_front
    have hlim_val : (iidAxisTailMeasure (An M.D i) M.α).real S_bad = 0 := by
      rw [iidAxisTailMeasure_real_eq M.α_pos hr_pos hS_sep hS_meas]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hemp : {t : ℝ | 0 < t ∧ Function.update (0 : An M.D i → ℝ) k t ∈ S_bad} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro ht ⟨hgt1, hle_c⟩
        by_cases hkh : k = ⟨h, hh_i⟩
        · subst hkh
          simp only [Function.update_self] at hgt1
          have hle_c' : t * M.airMatrix h i ≤ c := by
            simpa [hF_unit ⟨h, hh_i⟩ ht] using hle_c
          have h1 : 1 / 2 * (M.airMatrix h i / M.airMatrix h j) < t * M.airMatrix h i := by
            have ht_gt : (M.airMatrix h j)⁻¹ < t := (inv_lt_iff_one_lt_mul₀' hpos_j).mpr hgt1
            calc
              1 / 2 * (M.airMatrix h i / M.airMatrix h j)
                  = (1 / 2) * ((M.airMatrix h j)⁻¹ * M.airMatrix h i) := by ring
              _ < 1 * ((M.airMatrix h j)⁻¹ * M.airMatrix h i) := by
                  nlinarith [mul_pos hr_pos hpos_i]
              _ = (M.airMatrix h j)⁻¹ * M.airMatrix h i := one_mul _
              _ < t * M.airMatrix h i := mul_lt_mul_of_pos_right ht_gt hpos_i
          dsimp [c] at hle_c'
          linarith
        · have hlt : 1 < (0 : ℝ) := by
            simpa [Function.update_of_ne (Ne.symm hkh)] using hgt1
          linarith
      rw [hemp, measureReal_empty]
    rw [hlim_val] at hvague
    refine hvague.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hnum_eq : {ω | (fun k : An M.D i ↦ x⁻¹ * (M.ε k.1 ω : ℝ)) ∈ S_bad} = B_bad x := by
      ext ω
      simp only [S_bad, B_bad, mem_ofPred_eq, hF_scale hx ω, inv_mul_le_iff₀ hx]
      rw [← mul_assoc, mul_comm (M.airMatrix h j) x⁻¹, mul_assoc, lt_inv_mul_iff₀ hx, mul_one,
        mul_comm x c]
    rw [hnum_eq]
  have hB_div_X : Tendsto (fun x ↦ μ.real (B_bad x) / μ.real {ω | x < (M.X j ω : ℝ)})
      atTop (𝓝 0) := by
    have hden_pos : ∑ k ∈ AnFinset M.D j, M.airMatrix k j ^ M.α ≠ 0 := by
      rw [← M.sum_airMatrix_rpow_eq_finset_An j]; exact (M.sum_airMatrix_rpow_pos j).ne'
    have hq := hB_lim.div (M.tendsto_tailRatio_eq_sum_airMatrix_rpow j i) hden_pos
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [(M.rv_ε i).eventually_tail_pos] with x hε_pos
    exact div_div_div_cancel_right₀ hε_pos.ne' _ _
  have hlim_G : Tendsto (fun x : ℝ ↦ G (c * x)) atTop (𝓝 1) :=
    (ProbabilityTheory.tendsto_cdf_atTop _).comp (tendsto_id.const_mul_atTop hc_pos)
  have hlim_lo : Tendsto (fun x ↦
      G (c * x) * (μ.real (E x) / μ.real {ω | x < (M.X j ω : ℝ)} -
        μ.real (B_bad x) / μ.real {ω | x < (M.X j ω : ℝ)}))
      atTop (𝓝 (M.stdAirMatrix h j ^ M.α)) := by
    simpa using hlim_G.mul (hlim_ratio.sub hB_div_X)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_ratio ?_ ?_
  · filter_upwards with x
    have hsub_BE : B_bad x ⊆ E x := fun _ hω ↦ hω.1
    have hdiff_eq : E x \ B_bad x =
        {ω | x < M.airMatrix h j * (M.ε h ω : ℝ) ∧ c * x < (M.X i ω : ℝ)} := by
      ext ω
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, lt_of_not_ge fun hle ↦ h2 ⟨h1, hle⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hmem ↦ not_le_of_gt h2 hmem.2⟩
    have hdiff_meas : MeasurableSet (E x \ B_bad x) := (hE_meas x).diff (hB_meas x)
    have hle_int1 : G (c * x) * μ.real (E x \ B_bad x) ≤
        ∫ ω in E x \ B_bad x, G (M.X i ω : ℝ) ∂μ := by
      have hconst : ∫ _ in E x \ B_bad x, G (c * x) ∂μ = G (c * x) * μ.real (E x \ B_bad x) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hG_int.integrableOn
        hdiff_meas fun ω hω ↦ ?_
      rw [hdiff_eq] at hω
      exact (ProbabilityTheory.isCdf_cdf _).monotone hω.2.le
    have hle_int2 : ∫ ω in E x \ B_bad x, G (M.X i ω : ℝ) ∂μ ≤
        ∫ ω in E x, G (M.X i ω : ℝ) ∂μ :=
      setIntegral_mono_set hG_int.integrableOn
        (ae_of_all _ fun _ ↦ ProbabilityTheory.cdf_nonneg _ _)
        (Filter.Eventually.of_forall fun _ hω ↦ hω.1)
    have hsdiff : μ.real (E x \ B_bad x) = μ.real (E x) - μ.real (B_bad x) :=
      measureReal_sdiff hsub_BE (hB_meas x) (measure_ne_top μ _)
    have hle_int := (hsdiff ▸ hle_int1).trans hle_int2
    rw [← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hle_int measureReal_nonneg
  · filter_upwards with x
    have hle_int : ∫ ω in E x, G (M.X i ω : ℝ) ∂μ ≤ μ.real (E x) := by
      have hconst : ∫ _ in E x, (1 : ℝ) ∂μ = μ.real (E x) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      rw [← hconst]
      exact setIntegral_mono_on hG_int.integrableOn (integrableOn_const (hs := measure_ne_top μ _))
        (hE_meas x) fun ω _ ↦ ProbabilityTheory.cdf_le_one _ _
    exact div_le_div_of_nonneg_right hle_int measureReal_nonneg

private lemma setIntegral_biUnion_bonferroni {α : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset α) (E : α → Set Ω) (hE : ∀ a ∈ S, MeasurableSet (E a))
    {g : Ω → ℝ} (hg_int : Integrable g μ) (hg_nn : ∀ ω, 0 ≤ g ω) (hg_le : ∀ ω, g ω ≤ 1) :
    (∑ a ∈ S, ∫ ω in E a, g ω ∂μ) - ∑ p ∈ S.offDiag, μ.real (E p.1 ∩ E p.2) ≤
      ∫ ω in ⋃ a ∈ S, E a, g ω ∂μ ∧
      ∫ ω in ⋃ a ∈ S, E a, g ω ∂μ ≤ ∑ a ∈ S, ∫ ω in E a, g ω ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hU_meas : MeasurableSet (⋃ b ∈ S, E b) :=
      Finset.measurableSet_biUnion S fun b hb ↦ hE b (Finset.mem_insert_of_mem hb)
    have ha_meas : MeasurableSet (E a) := hE a (Finset.mem_insert_self a S)
    have hbiUnion : (⋃ b ∈ insert a S, E b) = E a ∪ ⋃ b ∈ S, E b := by ext ω; simp
    have hunion_int : (∫ ω in E a ∪ ⋃ b ∈ S, E b, g ω ∂μ) +
        (∫ ω in E a ∩ ⋃ b ∈ S, E b, g ω ∂μ) =
        (∫ ω in E a, g ω ∂μ) + ∫ ω in ⋃ b ∈ S, E b, g ω ∂μ := by
      have h1 := setIntegral_union (s := E a \ ⋃ b ∈ S, E b) (t := ⋃ b ∈ S, E b)
        disjoint_sdiff_self_left hU_meas hg_int.integrableOn hg_int.integrableOn
      have h2 := setIntegral_union (s := E a \ ⋃ b ∈ S, E b) (t := E a ∩ ⋃ b ∈ S, E b)
        (disjoint_sdiff_self_left.mono_right inter_subset_right) (ha_meas.inter hU_meas)
        hg_int.integrableOn hg_int.integrableOn
      have h1_set : (E a \ ⋃ b ∈ S, E b) ∪ (⋃ b ∈ S, E b) = E a ∪ ⋃ b ∈ S, E b := by
        ext ω; simp
      rw [h1_set] at h1
      rw [sdiff_union_inter] at h2
      linarith
    have hinter_nn : 0 ≤ ∫ ω in E a ∩ ⋃ b ∈ S, E b, g ω ∂μ :=
      setIntegral_nonneg (ha_meas.inter hU_meas) fun ω _ ↦ hg_nn ω
    have hinter_le : ∫ ω in E a ∩ ⋃ b ∈ S, E b, g ω ∂μ ≤ ∑ b ∈ S, μ.real (E a ∩ E b) := by
      have hconst : ∫ _ in E a ∩ ⋃ b ∈ S, E b, (1 : ℝ) ∂μ = μ.real (E a ∩ ⋃ b ∈ S, E b) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      have hle1 : ∫ ω in E a ∩ ⋃ b ∈ S, E b, g ω ∂μ ≤ μ.real (E a ∩ ⋃ b ∈ S, E b) := by
        rw [← hconst]
        exact setIntegral_mono_on hg_int.integrableOn
          (integrableOn_const (hs := measure_ne_top μ _))
          (ha_meas.inter hU_meas) fun ω _ ↦ hg_le ω
      have hsub : E a ∩ ⋃ b ∈ S, E b = ⋃ b ∈ S, (E a ∩ E b) := by ext ω; simp
      exact hle1.trans (hsub ▸ measureReal_biUnion_finset_le S fun b ↦ E a ∩ E b)
    have ih' := ih fun b hb ↦ hE b (Finset.mem_insert_of_mem hb)
    rw [hbiUnion, Finset.sum_insert ha, Finset.offDiag_insert, Finset.sum_union, Finset.sum_union]
    · simp only [Finset.singleton_product, Finset.product_singleton, Finset.sum_map,
        Function.Embedding.sectR_apply, Function.Embedding.sectL_apply]
      have hcomm : ∑ b ∈ S, μ.real (E b ∩ E a) = ∑ b ∈ S, μ.real (E a ∩ E b) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [inter_comm]
      have hnonneg_sum : 0 ≤ ∑ b ∈ S, μ.real (E a ∩ E b) :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      rw [hcomm] at *
      constructor <;> linarith [ih'.1, ih'.2]
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_product.mp hp2 with ⟨hp2a, _⟩
      rw [Finset.mem_singleton] at hp2a
      exact ha (hp2a ▸ (Finset.mem_offDiag.mp hp1).1)
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_union.mp hp1 with hp1a | hp1b
      · exact ha ((Finset.mem_singleton.mp (Finset.mem_product.mp hp2).2) ▸
          (Finset.mem_offDiag.mp hp1a).2.1)
      · exact ha ((Finset.mem_singleton.mp (Finset.mem_product.mp hp1b).1) ▸
          (Finset.mem_product.mp hp2).1)
    · exact ha

private lemma tendsto_condExpectation_cdf (M : HTHSCM V Ω μ) (j i : V) :
    Tendsto (fun x ↦
        (∫ ω in {ω | x < (M.X j ω : ℝ)},
          ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ)) (M.X i ω : ℝ) ∂μ) /
          μ.real {ω | x < (M.X j ω : ℝ)})
      atTop (𝓝 ((1 / 2) + (1 / 2) * ∑ h ∈ AnFinset M.D i ∩ AnFinset M.D j,
        M.stdAirMatrix h j ^ M.α)) := by
  have : IsProbabilityMeasure μ := M.isProbabilityMeasure
  let G : ℝ → ℝ := ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ))
  let g : Ω → ℝ := fun ω ↦ G (M.X i ω : ℝ)
  have hg_int : Integrable g μ := M.integrable_cdf_X i
  let A_j : ℝ → Set Ω := fun x ↦ {ω | x < (M.X j ω : ℝ)}
  let E_jump : V → ℝ → Set Ω := fun h x ↦ {ω | x < M.airMatrix h j * (M.ε h ω : ℝ)}
  let M_j : ℝ → Set Ω := fun x ↦ ⋃ h ∈ AnFinset M.D j, E_jump h x
  let N_j : ℝ → Set Ω := fun x ↦
    {ω | x < (M.X j ω : ℝ) ∧ ∀ h ∈ AnFinset M.D j, M.airMatrix h j * (M.ε h ω : ℝ) ≤ x}
  let P_j : ℝ → Set Ω := fun x ↦
    {ω | (M.X j ω : ℝ) ≤ x ∧ ∃ h ∈ AnFinset M.D j, x < M.airMatrix h j * (M.ε h ω : ℝ)}
  have hE_meas : ∀ h x, MeasurableSet (E_jump h x) := fun h x ↦
    measurableSet_lt measurable_const ((M.measurable_ε h).const_mul _)
  have hM_meas : ∀ x, MeasurableSet (M_j x) := fun x ↦
    Finset.measurableSet_biUnion _ fun h _ ↦ hE_meas h x
  have hN_meas : ∀ x, MeasurableSet (N_j x) := fun x ↦ by
    rw [show N_j x = {ω | x < (M.X j ω : ℝ)} ∩
        ⋂ h ∈ AnFinset M.D j, {ω | M.airMatrix h j * (M.ε h ω : ℝ) ≤ x} from by
      ext ω; simp [N_j]]
    exact (measurableSet_lt measurable_const (M.measurable_X j)).inter
      (Finset.measurableSet_biInter _ fun h _ ↦
        measurableSet_le ((M.measurable_ε h).const_mul _) measurable_const)
  have hP_meas : ∀ x, MeasurableSet (P_j x) := fun x ↦ by
    rw [show P_j x = {ω | (M.X j ω : ℝ) ≤ x} ∩ M_j x from by
      ext ω; simp [P_j, M_j, E_jump]]
    exact (measurableSet_le (M.measurable_X j) measurable_const).inter (hM_meas x)
  have hdecomp : ∀ x, (∫ ω in A_j x, g ω ∂μ) + (∫ ω in P_j x, g ω ∂μ) =
      (∫ ω in M_j x, g ω ∂μ) + ∫ ω in N_j x, g ω ∂μ := by
    intro x
    have hunion : A_j x ∪ P_j x = M_j x ∪ N_j x := by
      ext ω
      simp only [A_j, P_j, M_j, N_j, E_jump, mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro (hx | ⟨_, h, hh, hgt⟩)
        · by_cases hex : ∃ h ∈ AnFinset M.D j, x < M.airMatrix h j * (M.ε h ω : ℝ)
          · exact Or.inl hex
          · push Not at hex; exact Or.inr ⟨hx, hex⟩
        · exact Or.inl ⟨h, hh, hgt⟩
      · rintro (⟨h, hh, hgt⟩ | ⟨hx, _⟩)
        · by_cases hx : x < (M.X j ω : ℝ)
          · exact Or.inl hx
          · push Not at hx; exact Or.inr ⟨hx, h, hh, hgt⟩
        · exact Or.inl hx
    have hdisj_AP : Disjoint (A_j x) (P_j x) := by
      rw [disjoint_left]
      rintro ω hA ⟨hP, _⟩
      exact not_lt_of_ge hP hA
    have hdisj_MN : Disjoint (M_j x) (N_j x) := by
      rw [disjoint_left]
      rintro ω hM ⟨_, hN⟩
      simp only [M_j, E_jump, mem_iUnion, exists_prop, mem_ofPred_eq] at hM
      obtain ⟨h, hh, hgt⟩ := hM
      exact not_lt_of_ge (hN h hh) hgt
    rw [← setIntegral_union hdisj_AP (hP_meas x) hg_int.integrableOn hg_int.integrableOn,
      ← setIntegral_union hdisj_MN (hN_meas x) hg_int.integrableOn hg_int.integrableOn, hunion]
  have hN_lim : Tendsto (fun x ↦ (∫ ω in N_j x, g ω ∂μ) / μ.real (A_j x)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun x ↦ μ.real (N_j x) / μ.real (A_j x)) atTop (𝓝 0) := by
      have hden_pos : ∑ h ∈ AnFinset M.D j, M.airMatrix h j ^ M.α ≠ 0 := by
        rw [← M.sum_airMatrix_rpow_eq_finset_An j]; exact (M.sum_airMatrix_rpow_pos j).ne'
      have hq := (M.tendsto_excess_without_singleJump_div_eq_zero j).div
        (M.tendsto_tailRatio_eq_sum_airMatrix_rpow j j) hden_pos
      rw [zero_div] at hq
      refine hq.congr' ?_
      filter_upwards [(M.rv_ε j).eventually_tail_pos] with x hε_pos
      exact div_div_div_cancel_right₀ hε_pos.ne' _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hratio
      (fun x ↦ div_nonneg (setIntegral_nonneg (hN_meas x) fun ω _ ↦
        ProbabilityTheory.cdf_nonneg _ _) measureReal_nonneg)
      (fun x ↦ div_le_div_of_nonneg_right ?_ measureReal_nonneg)
    have hconst : ∫ _ in N_j x, (1 : ℝ) ∂μ = μ.real (N_j x) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← hconst]
    exact setIntegral_mono_on hg_int.integrableOn (integrableOn_const (hs := measure_ne_top μ _))
      (hN_meas x) fun ω _ ↦ ProbabilityTheory.cdf_le_one _ _
  have hP_lim : Tendsto (fun x ↦ (∫ ω in P_j x, g ω ∂μ) / μ.real (A_j x)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun x ↦ μ.real (P_j x) / μ.real (A_j x)) atTop (𝓝 0) := by
      have hden_pos : ∑ h ∈ AnFinset M.D j, M.airMatrix h j ^ M.α ≠ 0 := by
        rw [← M.sum_airMatrix_rpow_eq_finset_An j]; exact (M.sum_airMatrix_rpow_pos j).ne'
      have hq := (M.tendsto_singleJump_without_excess_div_eq_zero j).div
        (M.tendsto_tailRatio_eq_sum_airMatrix_rpow j j) hden_pos
      rw [zero_div] at hq
      refine hq.congr' ?_
      filter_upwards [(M.rv_ε j).eventually_tail_pos] with x hε_pos
      exact div_div_div_cancel_right₀ hε_pos.ne' _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hratio
      (fun x ↦ div_nonneg (setIntegral_nonneg (hP_meas x) fun ω _ ↦
        ProbabilityTheory.cdf_nonneg _ _) measureReal_nonneg)
      (fun x ↦ div_le_div_of_nonneg_right ?_ measureReal_nonneg)
    have hconst : ∫ _ in P_j x, (1 : ℝ) ∂μ = μ.real (P_j x) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← hconst]
    exact setIntegral_mono_on hg_int.integrableOn (integrableOn_const (hs := measure_ne_top μ _))
      (hP_meas x) fun ω _ ↦ ProbabilityTheory.cdf_le_one _ _
  let term : V → ℝ := fun h ↦
    if h ∈ AnFinset M.D i then M.stdAirMatrix h j ^ M.α else (1 / 2) * (M.stdAirMatrix h j ^ M.α)
  have hsingle_lim : ∀ h ∈ AnFinset M.D j,
      Tendsto (fun x ↦ (∫ ω in E_jump h x, g ω ∂μ) / μ.real (A_j x)) atTop (𝓝 (term h)) := by
    intro h hh
    rw [mem_AnFinset_iff] at hh
    dsimp [term]
    by_cases hhi : h ∈ AnFinset M.D i
    · simp only [hhi, ↓reduceIte]
      exact M.setIntegral_cdf_X_singleJump_of_mem_An (mem_AnFinset_iff.mp hhi) hh
    · simp only [hhi, ↓reduceIte]
      have hnot : h ∉ An M.D i := by rwa [mem_AnFinset_iff] at hhi
      have hlim := tendsto_const_nhds (x := (1 / 2 : ℝ)).mul (M.tendsto_singleJump_div_tail_X hh)
      refine hlim.congr fun x ↦ ?_
      rw [M.setIntegral_cdf_X_singleJump_of_not_mem_An hnot hh, mul_div_assoc]
  have hM_lim : Tendsto (fun x ↦ (∫ ω in M_j x, g ω ∂μ) / μ.real (A_j x))
      atTop (𝓝 (∑ h ∈ AnFinset M.D j, term h)) := by
    have hsum_lim := tendsto_finset_sum_atTop (AnFinset M.D j) hsingle_lim
    have hoff_lim : Tendsto (fun x ↦
        ∑ p ∈ (AnFinset M.D j).offDiag, μ.real (E_jump p.1 x ∩ E_jump p.2 x) / μ.real (A_j x))
        atTop (𝓝 0) := by
      have h0 := tendsto_finset_sum_atTop (AnFinset M.D j).offDiag fun p hp ↦
        M.tendsto_pairJump_div_tail_X_eq_zero (j := j) (Finset.mem_offDiag.mp hp).2.2
      rw [Finset.sum_const_zero] at h0
      exact h0
    have hlow := hsum_lim.sub hoff_lim
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hsum_lim (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
      exact div_le_div_of_nonneg_right
        (setIntegral_biUnion_bonferroni μ (AnFinset M.D j) (fun h ↦ E_jump h x)
          (fun h _ ↦ hE_meas h x) hg_int (fun ω ↦ ProbabilityTheory.cdf_nonneg _ _)
          (fun ω ↦ ProbabilityTheory.cdf_le_one _ _)).1
        measureReal_nonneg
    · rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (setIntegral_biUnion_bonferroni μ (AnFinset M.D j) (fun h ↦ E_jump h x)
          (fun h _ ↦ hE_meas h x) hg_int (fun ω ↦ ProbabilityTheory.cdf_nonneg _ _)
          (fun ω ↦ ProbabilityTheory.cdf_le_one _ _)).2
        measureReal_nonneg
  have hsum_val : ∑ h ∈ AnFinset M.D j, term h =
      (1 / 2) + (1 / 2) * ∑ h ∈ AnFinset M.D i ∩ AnFinset M.D j, M.stdAirMatrix h j ^ M.α := by
    have hterm_eq : ∀ h ∈ AnFinset M.D j,
        term h = (1 / 2) * (M.stdAirMatrix h j ^ M.α) +
          if h ∈ AnFinset M.D i then (1 / 2) * (M.stdAirMatrix h j ^ M.α) else 0 := by
      intro h _
      dsimp [term]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
      M.sum_stdAirMatrix_rpow_An j, mul_one, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      ← Finset.mul_sum, Finset.inter_comm]
  rw [← hsum_val]
  have htot := (hM_lim.add hN_lim).sub hP_lim
  rw [add_zero, sub_zero] at htot
  refine htot.congr fun x ↦ ?_
  have hAj_eq : ∫ ω in A_j x, g ω ∂μ =
      (∫ ω in M_j x, g ω ∂μ) + (∫ ω in N_j x, g ω ∂μ) - ∫ ω in P_j x, g ω ∂μ :=
    eq_sub_of_add_eq (hdecomp x)
  rw [hAj_eq, sub_div, add_div]

/-- Lemma 6 (limit existence): for any nodes `i, j ∈ V`, the conditional
tail expectation `𝔼[2 G_i(X_i) - 1 | X_j > x]` converges as `x → ∞` to
`∑_{h ∈ An(i) ∩ An(j)} F̃_{hj}^α`. -/
theorem tendsto_condTailExpectation (M : HTHSCM V Ω μ) (j i : V) :
    Tendsto (M.condTailExpectation j i) atTop
      (𝓝 (∑ h ∈ AnFinset M.D i ∩ AnFinset M.D j, M.stdAirMatrix h j ^ M.α)) := by
  have : IsProbabilityMeasure μ := M.isProbabilityMeasure
  let G : ℝ → ℝ := ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ))
  have hG_int : Integrable (fun ω ↦ G (M.X i ω : ℝ)) μ := M.integrable_cdf_X i
  have hlim := ((tendsto_const_nhds (x := (2 : ℝ))).mul (M.tendsto_condExpectation_cdf j i)).sub
    (tendsto_const_nhds (x := (1 : ℝ)))
  have htarget : 2 * ((1 / 2) + (1 / 2) *
      ∑ h ∈ AnFinset M.D i ∩ AnFinset M.D j, M.stdAirMatrix h j ^ M.α) - 1 =
      ∑ h ∈ AnFinset M.D i ∩ AnFinset M.D j, M.stdAirMatrix h j ^ M.α := by ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [M.eventually_tail_X_pos j] with x hx_pos
  have hA_meas : MeasurableSet {ω | x < (M.X j ω : ℝ)} :=
    measurableSet_lt measurable_const (M.measurable_X j)
  have hlin : ∫ ω in {ω | x < (M.X j ω : ℝ)}, (2 * G (M.X i ω : ℝ) - 1) ∂μ =
      2 * (∫ ω in {ω | x < (M.X j ω : ℝ)}, G (M.X i ω : ℝ) ∂μ) -
        μ.real {ω | x < (M.X j ω : ℝ)} := by
    rw [integral_sub (hG_int.integrableOn.const_mul 2)
      (integrableOn_const (hs := measure_ne_top μ _)),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
  rw [condTailExpectation_def, hlin, sub_div, div_self hx_pos.ne', mul_div_assoc]

/-- Lemma 6: for any nodes `i, j ∈ V`, the standardized Causal Tail
Coefficient equals `Γ*_{ji} = ∑_{h ∈ An(i) ∩ An(j)} F̃_{hj}^α`. -/
theorem stdCTC_eq_sum_stdAirMatrix_rpow (M : HTHSCM V Ω μ) (j i : V) :
    M.stdCTC j i = ∑ h ∈ AnFinset M.D i ∩ AnFinset M.D j, M.stdAirMatrix h j ^ M.α := by
  rw [stdCTC_def]
  exact (M.tendsto_condTailExpectation j i).limUnder_eq

theorem stdCTC_nonneg (M : HTHSCM V Ω μ) (j i : V) : 0 ≤ M.stdCTC j i := by
  rw [M.stdCTC_eq_sum_stdAirMatrix_rpow]
  exact Finset.sum_nonneg fun h _ ↦ Real.rpow_nonneg (M.stdAirMatrix_nonneg h j) M.α

theorem stdCTC_le_one (M : HTHSCM V Ω μ) (j i : V) : M.stdCTC j i ≤ 1 := by
  rw [M.stdCTC_eq_sum_stdAirMatrix_rpow, ← M.sum_stdAirMatrix_rpow_An j]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun h _ _ ↦ Real.rpow_nonneg (M.stdAirMatrix_nonneg h j) M.α

theorem stdCTC_mem_Icc (M : HTHSCM V Ω μ) (j i : V) : M.stdCTC j i ∈ Set.Icc 0 1 :=
  ⟨M.stdCTC_nonneg j i, M.stdCTC_le_one j i⟩

@[simp] theorem stdCTC_self (M : HTHSCM V Ω μ) (i : V) : M.stdCTC i i = 1 := by
  rw [M.stdCTC_eq_sum_stdAirMatrix_rpow, Finset.inter_self, M.sum_stdAirMatrix_rpow_An i]

/-- The original unstandardized Causal Tail Coefficient `Γ_{ji} = lim_{x → ∞} 𝔼[G_i(X_i) | X_j > x]`
introduced in Gnecco et al. (`main.tex` line 346). -/
noncomputable def origCTC (M : HTHSCM V Ω μ) (j i : V) : ℝ :=
  limUnder atTop fun x ↦
    (∫ ω in {ω | x < (M.X j ω : ℝ)},
      ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ)) (M.X i ω : ℝ) ∂μ) /
      μ.real {ω | x < (M.X j ω : ℝ)}

/-- Affine transformation `Γ*_{ji} = 2 Γ_{ji} - 1` relating the standardized and original CTCs
(`main.tex` lines 344–349). -/
theorem stdCTC_eq_two_mul_origCTC_sub_one (M : HTHSCM V Ω μ) (j i : V) :
    M.stdCTC j i = 2 * M.origCTC j i - 1 := by
  rw [M.stdCTC_eq_sum_stdAirMatrix_rpow, origCTC, (M.tendsto_condExpectation_cdf j i).limUnder_eq]
  ring

end CausalTailCoeff

/-! ### 3. Causal Direction Identification (Theorem 7 and Table 1) -/

section CausalDirection

variable {V : Type*} [Fintype V] [DecidableEq V] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

/-- `Γ*_{ji} = 1` if and only if `j ∈ An(i)` (i.e., `i ∈ De(j)`). -/
theorem stdCTC_eq_one_iff_mem_An (M : HTHSCM V Ω μ) {j i : V} :
    M.stdCTC j i = 1 ↔ j ∈ An M.D i := by
  rw [M.stdCTC_eq_sum_stdAirMatrix_rpow]
  constructor
  · intro heq
    by_contra hnot
    have hsub : AnFinset M.D i ∩ AnFinset M.D j ⊆ (AnFinset M.D j).erase j := by
      intro h hh
      rcases Finset.mem_inter.mp hh with ⟨hhi, hhj⟩
      refine Finset.mem_erase.mpr ⟨?_, hhj⟩
      rintro rfl
      exact hnot (mem_AnFinset_iff.mp hhi)
    have hsum_le : ∑ h ∈ AnFinset M.D i ∩ AnFinset M.D j, M.stdAirMatrix h j ^ M.α ≤
        ∑ h ∈ (AnFinset M.D j).erase j, M.stdAirMatrix h j ^ M.α :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun h _ _ ↦ Real.rpow_nonneg (M.stdAirMatrix_nonneg h j) M.α
    have hsplit := Finset.add_sum_erase (AnFinset M.D j) (fun h ↦ M.stdAirMatrix h j ^ M.α)
      (mem_AnFinset_iff.mpr (self_mem_An M.D j))
    rw [M.sum_stdAirMatrix_rpow_An j] at hsplit
    have hpos : 0 < M.stdAirMatrix j j ^ M.α :=
      Real.rpow_pos_of_pos (M.stdAirMatrix_pos_iff_mem_An.mpr (self_mem_An M.D j)) M.α
    linarith
  · intro hj
    have hinter : AnFinset M.D i ∩ AnFinset M.D j = AnFinset M.D j := by
      ext h
      simp only [Finset.mem_inter, mem_AnFinset_iff]
      exact ⟨fun h2 ↦ h2.2, fun hhj ↦ ⟨An_subset_An_of_mem_An hj hhj, hhj⟩⟩
    rw [hinter, M.sum_stdAirMatrix_rpow_An j]

/-- `Γ*_{ji} = 0` if and only if `i` and `j` share no common ancestor (`An(i) ∩ An(j) = ∅`). -/
theorem stdCTC_eq_zero_iff_disjoint_An (M : HTHSCM V Ω μ) {j i : V} :
    M.stdCTC j i = 0 ↔ Disjoint (An M.D i) (An M.D j) := by
  rw [M.stdCTC_eq_sum_stdAirMatrix_rpow,
    Finset.sum_eq_zero_iff_of_nonneg fun h _ ↦ Real.rpow_nonneg (M.stdAirMatrix_nonneg h j) M.α]
  simp only [Finset.mem_inter, mem_AnFinset_iff, Set.disjoint_left]
  constructor
  · intro hall h hhi hhj
    have hpos : 0 < M.stdAirMatrix h j ^ M.α :=
      Real.rpow_pos_of_pos (M.stdAirMatrix_pos_iff_mem_An.mpr hhj) M.α
    linarith [hall h ⟨hhi, hhj⟩]
  · intro hdisj h ⟨hhi, hhj⟩
    exact absurd hhj (hdisj hhi)

/-- `Γ*_{ji} ∈ (0, 1)` if and only if `i` and `j` share a common ancestor while `j ∉ An(i)`. -/
theorem stdCTC_mem_Ioo_iff (M : HTHSCM V Ω μ) {j i : V} :
    M.stdCTC j i ∈ Set.Ioo 0 1 ↔ (An M.D i ∩ An M.D j).Nonempty ∧ j ∉ An M.D i := by
  rw [Set.mem_Ioo, lt_iff_le_and_ne, lt_iff_le_and_ne]
  refine ⟨fun ⟨⟨_, hne0⟩, ⟨_, hne1⟩⟩ ↦ ⟨?_, ?_⟩, fun ⟨hne, hnot⟩ ↦ ?_⟩
  · rw [Set.nonempty_iff_ne_empty, ne_eq, ← Set.disjoint_iff_inter_eq_empty]
    exact fun hdisj ↦ hne0.symm (M.stdCTC_eq_zero_iff_disjoint_An.mpr hdisj)
  · exact fun hj ↦ hne1 (M.stdCTC_eq_one_iff_mem_An.mpr hj)
  · refine ⟨⟨M.stdCTC_nonneg j i, Ne.symm ?_⟩, ⟨M.stdCTC_le_one j i, ?_⟩⟩
    · rw [ne_eq, M.stdCTC_eq_zero_iff_disjoint_An, Set.disjoint_iff_inter_eq_empty]
      exact Set.nonempty_iff_ne_empty.mp hne
    · exact fun heq1 ↦ hnot (M.stdCTC_eq_one_iff_mem_An.mp heq1)

/-- Theorem 7 and Table 1: for any two distinct nodes
`v₁ ≠ v₂`, the pair `(Γ*_{v₁ v₂}, Γ*_{v₂ v₁})` distinguishes the four causal regimes:
(a) `v₁` causes `v₂` (`Γ*_{12} = 1, Γ*_{21} ∈ (0, 1)`),
(b) `v₂` causes `v₁` (`Γ*_{12} ∈ (0, 1), Γ*_{21} = 1`),
(c) no causal link (`Γ*_{12} = 0, Γ*_{21} = 0`),
(d) latent common cause `j ∉ {v₁, v₂}` (`Γ*_{12} ∈ (0, 1), Γ*_{21} ∈ (0, 1)`). -/
theorem causal_cases_iff (M : HTHSCM V Ω μ) {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    (v₁ ∈ an M.D v₂ ↔ M.stdCTC v₁ v₂ = 1 ∧ M.stdCTC v₂ v₁ ∈ Set.Ioo 0 1) ∧
    (v₂ ∈ an M.D v₁ ↔ M.stdCTC v₁ v₂ ∈ Set.Ioo 0 1 ∧ M.stdCTC v₂ v₁ = 1) ∧
    (An M.D v₁ ∩ An M.D v₂ = ∅ ↔ M.stdCTC v₁ v₂ = 0 ∧ M.stdCTC v₂ v₁ = 0) ∧
    (((∃ j : V, j ≠ v₁ ∧ j ≠ v₂ ∧ j ∈ an M.D v₁ ∧ j ∈ an M.D v₂) ∧
        v₁ ∉ An M.D v₂ ∧ v₂ ∉ An M.D v₁) ↔
      M.stdCTC v₁ v₂ ∈ Set.Ioo 0 1 ∧ M.stdCTC v₂ v₁ ∈ Set.Ioo 0 1) := by
  have h12 : ∀ {a b : V}, a ≠ b →
      (a ∈ an M.D b ↔ M.stdCTC a b = 1 ∧ M.stdCTC b a ∈ Set.Ioo 0 1) := by
    intro a b hab
    rw [mem_an_iff_mem_An_and_ne M.acyclic, ← M.stdCTC_eq_one_iff_mem_An, M.stdCTC_mem_Ioo_iff]
    refine ⟨fun ⟨h1, _⟩ ↦ ⟨h1, ⟨⟨a, self_mem_An M.D a, M.stdCTC_eq_one_iff_mem_An.mp h1⟩, ?_⟩⟩,
      fun ⟨h1, _⟩ ↦ ⟨h1, hab⟩⟩
    intro hba
    have hcy : TransGen M.D.Adj a a :=
      (mem_an_iff.mp ((mem_an_iff_mem_An_and_ne M.acyclic).mpr
          ⟨M.stdCTC_eq_one_iff_mem_An.mp h1, hab⟩)).trans
        (mem_an_iff.mp ((mem_an_iff_mem_An_and_ne M.acyclic).mpr ⟨hba, hab.symm⟩))
    exact M.acyclic.not_transGen_self a hcy
  refine ⟨h12 hne, ?_, ?_, ?_⟩
  · rw [and_comm]
    exact h12 hne.symm
  · rw [← Set.disjoint_iff_inter_eq_empty, M.stdCTC_eq_zero_iff_disjoint_An,
      M.stdCTC_eq_zero_iff_disjoint_An, disjoint_comm]
    exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩
  · rw [M.stdCTC_mem_Ioo_iff, M.stdCTC_mem_Ioo_iff, Set.inter_comm (An M.D v₂)]
    constructor
    · rintro ⟨⟨j, hj1, hj2, hja1, hja2⟩, hn12, hn21⟩
      exact ⟨⟨⟨j, an_subset_An M.D v₁ hja1, an_subset_An M.D v₂ hja2⟩, hn12⟩,
        ⟨⟨j, an_subset_An M.D v₁ hja1, an_subset_An M.D v₂ hja2⟩, hn21⟩⟩
    · rintro ⟨⟨⟨j, hj1, hj2⟩, hn12⟩, ⟨_, hn21⟩⟩
      refine ⟨⟨j, fun heq ↦ hn12 (heq ▸ hj2), fun heq ↦ hn21 (heq ▸ hj1), ?_, ?_⟩, hn12, hn21⟩
      · exact (mem_an_iff_mem_An_and_ne M.acyclic).mpr ⟨hj1, fun heq ↦ hn12 (heq ▸ hj2)⟩
      · exact (mem_an_iff_mem_An_and_ne M.acyclic).mpr ⟨hj2, fun heq ↦ hn21 (heq ▸ hj1)⟩

end CausalDirection

end HTHSCM

end Papers.arxiv_2604_04118
