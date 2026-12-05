/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.ThreeDimCutProfile
public import Papers.arxiv_2607_05610.Dichotomy

/-!
# Three-Dimensional Subcritical Barriers and Single-Step Volume Estimates

Establishes invariant-region and boundary-velocity bounds, automatic strict positivity of the
initial cell density `u_0 > \Gamma u_B / \lambda`, inner and outer boundary-gradient sub-barrier
comparisons, and single-subinterval `cutProfile` parabolic volume upper bounds for classical
three-dimensional solutions `IsClassical3DSolution` on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `Papers.arxiv_2607_05610.radial_bounds_and_deriv_3D`: invariant-region density bounds and
  radial boundary-velocity bounds for classical 3D solutions with uniform shell thickness `C_K`.
* `Papers.arxiv_2607_05610.equilDensity_lt_u₀_of_outerLayer_lip_3D`: automatic strict
  positivity `u_0 > \Gamma u_B / \lambda` across `[\varepsilon, s(0)]` under the inner-layer
  lower bound and outer-layer Lipschitz condition.
* `Papers.arxiv_2607_05610.outer_subbarrier_le_3D`,
  `Papers.arxiv_2607_05610.inner_subbarrier_le_3D`: outer and inner exponential sub-barrier
  comparisons along `extractedRadialProfile U`.
* `Papers.arxiv_2607_05610.subinterval_step_upper_3D`: weak parabolic upper estimate on a
  single interior subinterval `[\tau_a, \tau_b]` tested against `cutProfile P.ε ρ c₀`.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`, lines 538–561)** & **Section 5 (`lines
  1860–2254`)**: Lemmas 5.2–5.3 and Theorem `\label{main3}` (Theorem 1.3) combined with
  rotational symmetry reduction `line 334` of classical three-dimensional solutions
  `\label{mainfinal1}`.

## Formalization Notes

None (inherits the unconditional subcritical barrier comparisons using the steepened sub-barrier
exponent `\sqrt{\lambda + \alpha_0}`; see
`Papers/arxiv_2607_05610/README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_05610

/-- Invariant-region density bounds `\Gamma u_B / \lambda \le u(r, T) \le \overline u` and
radial free-boundary velocity bounds for classical 3D solutions with uniform shell-thickness lower
bound `C_K ≤ s(t) - \varepsilon`. -/
theorem radial_bounds_and_deriv_3D {P : AngiogenesisParams} {κ C_K : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hinit : P.HasInitialBounds (s 0) u₀)
    (hsol : IsClassical3DSolution P κ u₀ U s) (hCK_pos : 0 < C_K)
    (hs_ge : ∀ t ≥ 0, C_K ≤ s t - P.ε) :
    (∀ T ≥ 0, ∀ r ∈ Icc P.ε (s T),
      P.equilDensity ≤ extractedRadialProfile U r T ∧
        extractedRadialProfile U r T ≤ P.uOver) ∧
    (∀ t > 0, -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ deriv s t ∧
      deriv s t ≤ P.μ * (P.uOver - P.uTilde) * (s t - P.ε)) := by
  have hs_gt : ∀ t ≥ 0, P.ε < s t := fun t ht ↦ by linarith [hs_ge t ht]
  set u := extractedRadialProfile U
  have hbnds : ∀ T ≥ 0, ∀ r ∈ Icc P.ε (s T), P.equilDensity ≤ u r T ∧ u r T ≤ P.uOver := by
    intro T hT
    obtain ⟨_, hu_cont, hu_ic, hu_bc, hu_r2, hu_t, hu_pde, _⟩ :=
      extractedRadialProfile_properties hsol hT fun t ht ↦ hs_gt t ht.1
    have hs_c : ContinuousOn s (Icc 0 T) := hsol.contDiffOn_s.continuousOn.mono Icc_subset_Ici_self
    have hlo : ∀ r ∈ Icc P.ε (s T), P.equilDensity ≤ u r T :=
      parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
        (c := fun _ _ ↦ P.lam) hT hsol.κ_pos hs_c (fun _ _ _ _ ↦ P.lam_pos.le)
        continuousOn_const hu_cont (fun r hr ↦ by rw [hu_ic r hr]; exact (hinit r hr).1)
        (fun τ hτ ↦ by
          rw [(hu_bc τ ⟨hτ.1.le, hτ.2⟩).1, (hu_bc τ ⟨hτ.1.le, hτ.2⟩).2]
          exact ⟨(hsurv.1.trans hsurv.2.1).le, ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2).le⟩)
        (fun _ _ _ _ ↦ differentiableAt_const _)
        (fun τ hτ r hr ↦ (hu_r2 τ hτ r hr).differentiableAt (by norm_num))
        (fun _ _ _ _ ↦ by rw [deriv_const']; exact differentiableAt_const _)
        (fun τ hτ r hr ↦
          ((hu_r2 τ hτ r hr).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (fun _ _ _ _ ↦ differentiableAt_const _) hu_t
        (fun τ hτ r hr ↦ by
          simp only [deriv_const', mul_zero, sub_self, zero_add]
          have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
            rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
          linarith [hu_pde τ hτ r hr]) T ⟨hT, le_rfl⟩
    have hhi : ∀ r ∈ Icc P.ε (s T), u r T ≤ P.uOver :=
      parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
        (c := fun _ _ ↦ P.lam) hT hsol.κ_pos hs_c (fun _ _ _ _ ↦ P.lam_pos.le)
        hu_cont continuousOn_const (fun r hr ↦ by rw [hu_ic r hr]; exact (hinit r hr).2)
        (fun τ hτ ↦ by
          rw [(hu_bc τ ⟨hτ.1.le, hτ.2⟩).1, (hu_bc τ ⟨hτ.1.le, hτ.2⟩).2]
          exact ⟨hsurv.2.2.le, le_rfl⟩)
        (fun τ hτ r hr ↦ (hu_r2 τ hτ r hr).differentiableAt (by norm_num))
        (fun _ _ _ _ ↦ differentiableAt_const _)
        (fun τ hτ r hr ↦
          ((hu_r2 τ hτ r hr).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (fun _ _ _ _ ↦ by rw [deriv_const']; exact differentiableAt_const _)
        hu_t (fun _ _ _ _ ↦ differentiableAt_const _)
        (fun τ hτ r hr ↦ by
          simp only [deriv_const', mul_zero, sub_self, zero_add]
          have hgt : P.Γ * P.uB < P.lam * P.uOver := by
            have h1 := hsurv.uOver_sub_equilDensity_pos
            rw [AngiogenesisParams.equilDensity_def] at h1
            linarith [(div_lt_iff₀ P.lam_pos).mp (sub_pos.mp h1)]
          linarith [hu_pde τ hτ r hr]) T ⟨hT, le_rfl⟩
    exact fun r hr ↦ ⟨hlo r hr, hhi r hr⟩
  refine ⟨hbnds, fun t ht ↦ ?_⟩
  obtain ⟨_, hu_cont, _, _, _, _, _, hu_fb⟩ :=
    extractedRadialProfile_properties hsol ht.le fun τ hτ ↦ hs_gt τ hτ.1
  have hst := hs_gt t ht.le
  have hs_pos : 0 < s t := P.ε_pos.trans hst
  have hsd : DifferentiableAt ℝ s t :=
    (hsol.contDiffOn_s.differentiableOn one_ne_zero t ht.le).differentiableAt (Ici_mem_nhds ht)
  have hdw : derivWithin s (Ici 0) t = deriv s t :=
    hsd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)
  have hfb := hu_fb t ⟨ht.le, le_rfl⟩
  rw [hdw] at hfb
  have hcont_r : ContinuousOn (fun r ↦ (u r t - P.uTilde) * r ^ 2) (Icc P.ε (s t)) :=
    ((hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨⟨ht.le, le_rfl⟩, hr⟩).sub continuousOn_const).mul (continuous_pow 2).continuousOn
  have hi_r := (uIcc_of_le hst.le ▸ hcont_r).intervalIntegrable (μ := volume)
  have hint_lo : -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3) ≤
      ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 := by
    calc -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3)
        = ∫ r in P.ε..(s t), -(P.uTilde - P.equilDensity) * r ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; ring
      _ ≤ ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 :=
          intervalIntegral.integral_mono_on hst.le
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s t)) hi_r
            fun r hr ↦ mul_le_mul_of_nonneg_right
              (by linarith [(hbnds t ht.le r hr).1]) (sq_nonneg r)
  have hint_hi : (∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2) ≤
      (P.uOver - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) := by
    calc ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2
        ≤ ∫ r in P.ε..(s t), (P.uOver - P.uTilde) * r ^ 2 :=
          intervalIntegral.integral_mono_on hst.le hi_r
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s t))
            fun r hr ↦ mul_le_mul_of_nonneg_right
              (by linarith [(hbnds t ht.le r hr).2]) (sq_nonneg r)
      _ = (P.uOver - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hcube_le : (s t ^ 3 - P.ε ^ 3) / 3 ≤ (s t - P.ε) * s t ^ 2 := by
    nlinarith [P.ε_pos, hst, sq_nonneg (s t - P.ε)]
  constructor
  · have h1 : -(P.uTilde - P.equilDensity) * ((s t - P.ε) * s t ^ 2) ≤
        -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3) := by
      have hsub := hsurv.uTilde_sub_equilDensity_pos; nlinarith
    have h2 : -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) * s t ^ 2 ≤
        s t ^ 2 * deriv s t := by
      rw [hfb, show -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) * s t ^ 2 =
        P.μ * (-(P.uTilde - P.equilDensity) * ((s t - P.ε) * s t ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left (h1.trans hint_lo) P.μ_pos.le
    exact le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos hs_pos)
  · have h1 : (P.uOver - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) ≤
        (P.uOver - P.uTilde) * ((s t - P.ε) * s t ^ 2) := by
      have hsub := hsurv.uOver_sub_uTilde_pos; nlinarith
    have h2 : s t ^ 2 * deriv s t ≤ P.μ * (P.uOver - P.uTilde) * (s t - P.ε) * s t ^ 2 := by
      rw [hfb, show P.μ * (P.uOver - P.uTilde) * (s t - P.ε) * s t ^ 2 =
        P.μ * ((P.uOver - P.uTilde) * ((s t - P.ε) * s t ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left (hint_hi.trans h1) P.μ_pos.le
    exact le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos hs_pos)

private theorem sub_le_outerLayerDerivSupNorm_mul_3D {s₀ C_K : ℝ} {u₀ : ℝ → ℝ}
    (hCK : 0 < C_K) (hu₀ : ContDiffOn ℝ 1 u₀ (Icc (s₀ - C_K) s₀))
    {r : ℝ} (hr : r ∈ Icc (s₀ - C_K) s₀) :
    u₀ s₀ - u₀ r ≤ outerLayerDerivSupNorm s₀ C_K u₀ * (s₀ - r) := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
  · simp
  · have hsub : Icc r s₀ ⊆ Icc (s₀ - C_K) s₀ := Icc_subset_Icc_left hr.1
    have hcont : ContinuousOn u₀ (Icc r s₀) := hu₀.continuousOn.mono hsub
    have hdiff : DifferentiableOn ℝ u₀ (Ioo r s₀) := fun x hx ↦
      ((hu₀.differentiableOn one_ne_zero x (hsub (Ioo_subset_Icc_self hx))).differentiableAt
        (Icc_mem_nhds (lt_of_le_of_lt hr.1 hx.1) hx.2)).differentiableWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope u₀ hr_lt hcont hdiff
    have hdw_eq : derivWithin u₀ (Icc (s₀ - C_K) s₀) c = deriv u₀ c :=
      derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt hr.1 hc_mem.1) hc_mem.2)
    have habs :=
      abs_derivWithin_le_outerLayerDerivSupNorm hCK hu₀ (hsub (Ioo_subset_Icc_self hc_mem))
    rw [hdw_eq] at habs
    have hle_c : deriv u₀ c ≤ outerLayerDerivSupNorm s₀ C_K u₀ := (le_abs_self _).trans habs
    rwa [hc_eq, div_le_iff₀ (sub_pos.mpr hr_lt)] at hle_c

/-- Automatic strict positivity `u_0(r) > \Gamma u_B / \lambda` on `[\varepsilon, s(0)]`
for classical 3D solutions satisfying the inner-layer lower bound and outer-layer Lipschitz
bound. -/
theorem equilDensity_lt_u₀_of_outerLayer_lip_3D {P : AngiogenesisParams} {κ C_K : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hsol : IsClassical3DSolution P κ u₀ U s)
    (hCK_pos : 0 < C_K) (hCK_le : C_K ≤ s 0 - P.ε)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s 0 - C_K) (s 0))) ∞
      (volume.restrict (Icc (s 0 - C_K) (s 0))) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K))) :
    ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r := by
  have hu₀_sub_cd : ContDiffOn ℝ 1 u₀ (Icc (s 0 - C_K) (s 0)) :=
    hsol.contDiffOn_u₀.mono (Icc_subset_Icc_left (by linarith))
  obtain ⟨_, hden_pos⟩ := outerLayerDerivSupNorm_lt_of_eLpNorm_lt hsurv hCK_pos hu₀_lip
  have hL_nonneg : 0 ≤ outerLayerDerivSupNorm (s 0) C_K u₀ :=
    outerLayerDerivSupNorm_nonneg (s 0) C_K u₀
  intro r hr
  rcases le_or_gt r (s 0 - C_K) with hr_in | hr_out
  · exact (hsurv.1.trans hsurv.2.1).trans_le (hu₀_inner r ⟨hr.1, hr_in⟩)
  · have hmvt := sub_le_outerLayerDerivSupNorm_mul_3D hCK_pos hu₀_sub_cd ⟨hr_out.le, hr.2⟩
    rw [(u₀_endpoints_3D hsol).2] at hmvt
    have hsr_lt : s 0 - r < C_K := by linarith
    have hmul_le : outerLayerDerivSupNorm (s 0) C_K u₀ * (s 0 - r) ≤
        C_K * outerLayerDerivSupNorm (s 0) C_K u₀ := by nlinarith
    linarith

/-- Outer-boundary exponential sub-barrier comparison for `extractedRadialProfile U` under a
uniform lower bound on the free-boundary velocity `\dot s(t) \ge -S`. -/
theorem outer_subbarrier_le_3D {P : AngiogenesisParams} {κ C_K S : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hsol : IsClassical3DSolution P κ u₀ U s)
    (hCK_pos : 0 < C_K) (hs_ge : ∀ t ≥ 0, C_K ≤ s t - P.ε)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s 0 - C_K) (s 0))) ∞
      (volume.restrict (Icc (s 0 - C_K) (s 0))) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)))
    (hs_deriv : ∀ t > 0, -S ≤ deriv s t) :
    let β := outerGradientBoundBeta P κ C_K S (s 0) u₀
    ∀ T ≥ 0, ∀ r ∈ Icc P.ε (s T),
      P.equilDensity + (P.uOver - P.equilDensity) * Real.exp (-β * (s T - r)) ≤
        extractedRadialProfile U r T := by
  intro β
  set L := outerLayerDerivSupNorm (s 0) C_K u₀
  have hβ_pos : 0 < β := outerGradientBoundBeta_pos P κ C_K S (s 0) u₀
  have hs_gt : ∀ τ ≥ 0, P.ε < s τ := fun τ hτ ↦ by linarith [hs_ge τ hτ]
  have hu₀_sub_cd : ContDiffOn ℝ 1 u₀ (Icc (s 0 - C_K) (s 0)) :=
    hsol.contDiffOn_u₀.mono (Icc_subset_Icc_left (by linarith [hs_ge 0 le_rfl]))
  obtain ⟨_, hden_pos⟩ := outerLayerDerivSupNorm_lt_of_eLpNorm_lt hsurv hCK_pos hu₀_lip
  let φ : ℝ → ℝ → ℝ := fun r τ ↦
    P.equilDensity + (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))
  have hφ_le_uUnder : ∀ r τ : ℝ, C_K ≤ s τ - r → φ r τ ≤ P.uUnder := fun r τ hdist ↦ by
    have hβ_ge : (1 / C_K) *
        Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity)) ≤ β := by
      dsimp only [β]; rw [outerGradientBoundBeta_def]; exact le_max_of_le_left (le_max_right _ _)
    have hmul1 : Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity)) ≤
        β * C_K := by
      have h0 := mul_le_mul_of_nonneg_right hβ_ge hCK_pos.le
      field_simp [hCK_pos.ne'] at h0; linarith
    have hexp : Real.exp (-β * (s τ - r)) ≤
        (P.uUnder - P.equilDensity) / (P.uOver - P.equilDensity) := by
      calc Real.exp (-β * (s τ - r))
          ≤ Real.exp (-Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity))) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = (P.uUnder - P.equilDensity) / (P.uOver - P.equilDensity) := by
            rw [Real.exp_neg, Real.exp_log
              (div_pos hsurv.uOver_sub_equilDensity_pos hsurv.uUnder_sub_equilDensity_pos), inv_div]
    have hprod := mul_le_mul_of_nonneg_left hexp hsurv.uOver_sub_equilDensity_pos.le
    rw [mul_div_cancel₀ _ hsurv.uOver_sub_equilDensity_pos.ne'] at hprod
    dsimp only [φ]; linarith
  have hquad_nonpos : κ * S * β - β ^ 2 + P.lam ≤ 0 := by
    set rPlus := (κ * S + Real.sqrt ((κ * S) ^ 2 + 4 * P.lam)) / 2
    set rMinus := (κ * S - Real.sqrt ((κ * S) ^ 2 + 4 * P.lam)) / 2
    have hβ_ge_rPlus : rPlus ≤ β := by
      dsimp only [β, rPlus]; rw [outerGradientBoundBeta_def]
      exact le_max_of_le_left (le_max_left _ _)
    have hsq : Real.sqrt ((κ * S) ^ 2 + 4 * P.lam) ^ 2 = (κ * S) ^ 2 + 4 * P.lam :=
      Real.sq_sqrt (by nlinarith [sq_nonneg (κ * S), P.lam_pos])
    have hrMinus_neg : rMinus < 0 := by
      have hlt : κ * S < Real.sqrt ((κ * S) ^ 2 + 4 * P.lam) := by
        refine (le_abs_self _).trans_lt ?_
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [P.lam_pos])
      dsimp only [rMinus]; linarith
    have hfac : κ * S * β - β ^ 2 + P.lam = -(β - rPlus) * (β - rMinus) := by
      dsimp only [rPlus, rMinus]; linear_combination -(1 / 4 : ℝ) * hsq
    rw [hfac]; nlinarith
  have hφ_ic : ∀ r ∈ Icc P.ε (s 0), φ r 0 ≤ u₀ r := fun r hr ↦ by
    rcases le_or_gt r (s 0 - C_K) with hr_in | hr_out
    · exact (hφ_le_uUnder r 0 (by linarith)).trans (hu₀_inner r ⟨hr.1, hr_in⟩)
    · have hmvt := sub_le_outerLayerDerivSupNorm_mul_3D hCK_pos hu₀_sub_cd ⟨hr_out.le, hr.2⟩
      rw [(u₀_endpoints_3D hsol).2] at hmvt
      have hβ_ge_lip : L / (P.uOver - P.equilDensity - C_K * L) ≤ β := by
        dsimp only [β, L]; rw [outerGradientBoundBeta_def]; exact le_max_right _ _
      have hL_le : L * (1 + β * C_K) ≤ β * (P.uOver - P.equilDensity) := by
        have h0 := (div_le_iff₀ hden_pos).mp hβ_ge_lip; linarith
      set x := β * (s 0 - r)
      have hx_nonneg : 0 ≤ x := mul_nonneg hβ_pos.le (sub_nonneg.mpr hr.2)
      have h1x_pos : 0 < 1 + x := by linarith
      have hexp_bound : (1 + x) * Real.exp (-x) ≤ 1 := by
        have h2 := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp x] : 1 + x ≤ Real.exp x) (Real.exp_pos (-x)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have h1x_le : L * (1 + x) ≤ β * (P.uOver - P.equilDensity) := by
        have hbx : 1 + x ≤ 1 + β * C_K := by dsimp only [x]; nlinarith
        exact (mul_le_mul_of_nonneg_left hbx (outerLayerDerivSupNorm_nonneg (s 0) C_K u₀)).trans
          hL_le
      have hmul_1x : (L * (s 0 - r)) * (1 + x) ≤
          ((P.uOver - P.equilDensity) * (1 - Real.exp (-x))) * (1 + x) := by
        calc (L * (s 0 - r)) * (1 + x)
            = (L * (1 + x)) * (s 0 - r) := by ring
          _ ≤ (β * (P.uOver - P.equilDensity)) * (s 0 - r) :=
              mul_le_mul_of_nonneg_right h1x_le (sub_nonneg.mpr hr.2)
          _ = (P.uOver - P.equilDensity) * x := by dsimp only [x]; ring
          _ ≤ (P.uOver - P.equilDensity) * ((1 + x) * (1 - Real.exp (-x))) :=
              mul_le_mul_of_nonneg_left (by linarith) hsurv.uOver_sub_equilDensity_pos.le
          _ = ((P.uOver - P.equilDensity) * (1 - Real.exp (-x))) * (1 + x) := by ring
      have hLsr : L * (s 0 - r) ≤ (P.uOver - P.equilDensity) * (1 - Real.exp (-x)) :=
        le_of_mul_le_mul_right hmul_1x h1x_pos
      dsimp only [φ]; rw [show -β * (s 0 - r) = -x by dsimp only [x]; ring]; linarith
  have hφ_d1 : ∀ τ r : ℝ, HasDerivAt (fun ρ ↦ φ ρ τ)
      (β * (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))) r := fun τ r ↦ by
    have hlin : HasDerivAt (fun ρ ↦ -β * (s τ - ρ)) β r :=
      (((hasDerivAt_id' r).const_sub (s τ)).const_mul (-β)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp r hlin).const_mul
      (P.uOver - P.equilDensity)).const_add P.equilDensity |>.congr_deriv (by ring)
  have hφ_d2 : ∀ τ r : ℝ, HasDerivAt (deriv (fun ρ ↦ φ ρ τ))
      (β ^ 2 * (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))) r := fun τ r ↦ by
    rw [show deriv (fun ρ ↦ φ ρ τ) = fun ρ ↦
        β * (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - ρ)) from
      funext fun ρ ↦ (hφ_d1 τ ρ).deriv]
    have hlin : HasDerivAt (fun ρ ↦ -β * (s τ - ρ)) β r :=
      (((hasDerivAt_id' r).const_sub (s τ)).const_mul (-β)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp r hlin).const_mul
      (β * (P.uOver - P.equilDensity))).congr_deriv (by ring)
  intro T hT
  obtain ⟨_, hu_cont, hu_ic, hu_bc, hu_r2, hu_t, hu_pde, _⟩ :=
    extractedRadialProfile_properties hsol hT fun τ hτ ↦ hs_gt τ hτ.1
  have hs_cont : ContinuousOn s (Icc 0 T) := hsol.contDiffOn_s.continuousOn.mono Icc_subset_Ici_self
  let dom : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)}
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) dom :=
    continuousOn_const.add (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul
        ((hs_cont.comp continuousOn_snd fun _ (hp : _ ∈ dom) ↦ hp.1).sub
          continuousOn_fst))))
  have hφ_dt : ∀ τ > 0, ∀ r : ℝ, HasDerivAt (fun θ ↦ φ r θ)
      (-β * deriv s τ * (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))) τ :=
    fun τ hτ r ↦ by
    have hs_d := ((hsol.contDiffOn_s.differentiableOn one_ne_zero τ hτ.le).differentiableAt
      (Ici_mem_nhds hτ)).hasDerivAt
    have hlin : HasDerivAt (fun θ ↦ -β * (s θ - r)) (-β * deriv s τ) τ :=
      ((hs_d.sub_const r).const_mul (-β)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp τ hlin).const_mul
      (P.uOver - P.equilDensity)).const_add P.equilDensity |>.congr_deriv (by ring)
  exact parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
    (c := fun _ _ ↦ P.lam) (v := φ) (u := extractedRadialProfile U) hT hsol.κ_pos hs_cont
    (fun _ _ _ _ ↦ P.lam_pos.le) hφ_cont hu_cont (fun r hr ↦ by rw [hu_ic r hr]; exact hφ_ic r hr)
    (fun τ hτ ↦ by
      rw [(hu_bc τ ⟨hτ.1.le, hτ.2⟩).1, (hu_bc τ ⟨hτ.1.le, hτ.2⟩).2]
      exact ⟨hφ_le_uUnder P.ε τ (hs_ge τ hτ.1.le), by simp [φ]⟩)
    (fun τ _ r _ ↦ (hφ_d1 τ r).differentiableAt)
    (fun τ hτ r hr ↦ (hu_r2 τ hτ r hr).differentiableAt (by norm_num))
    (fun τ _ r _ ↦ (hφ_d2 τ r).differentiableAt)
    (fun τ hτ r hr ↦
      ((hu_r2 τ hτ r hr).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (fun τ hτ r _ ↦ (hφ_dt τ hτ.1 r).differentiableAt) hu_t
    (fun τ hτ r hr ↦ by
      rw [(hφ_dt τ hτ.1 r).deriv, (hφ_d2 τ r).deriv]
      have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
        rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
      have hκβ : -κ * β * deriv s τ ≤ κ * S * β := by
        have h1 : 0 < κ * β := mul_pos hsol.κ_pos hβ_pos
        nlinarith [hs_deriv τ hτ.1]
      have hprod : (-κ * β * deriv s τ - β ^ 2 + P.lam) *
          ((P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (mul_pos hsurv.uOver_sub_equilDensity_pos (Real.exp_pos _)).le
      dsimp only [φ] at hu_pde ⊢; linarith [hu_pde τ hτ r hr]) T ⟨hT, le_rfl⟩

/-- Inner-boundary exponential sub-barrier comparison for `extractedRadialProfile U` using the
steepened `\kappa`-independent barrier `kappaIndepSubBarrier`. -/
theorem inner_subbarrier_le_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassical3DSolution P κ u₀ U s) (hs_gt : ∀ t ≥ 0, P.ε < s t)
    (hu₀_gt : ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r) :
    ∀ T ≥ 0, ∀ r ∈ Icc P.ε (s T),
      kappaIndepSubBarrier P (kappaIndepBarrierAlpha P (s 0) u₀) r ≤
        extractedRadialProfile U r T := by
  set α := kappaIndepBarrierAlpha P (s 0) u₀
  have hα_nn : 0 ≤ α := zero_le_one.trans (one_le_kappaIndepBarrierAlpha P (s 0) u₀)
  have hu₀_end := u₀_endpoints_3D hsol
  intro T hT
  obtain ⟨_, hu_cont, hu_ic, hu_bc, hu_r2, hu_t, hu_pde, _⟩ :=
    extractedRadialProfile_properties hsol hT fun τ hτ ↦ hs_gt τ hτ.1
  have hs_c : ContinuousOn s (Icc 0 T) := hsol.contDiffOn_s.continuousOn.mono Icc_subset_Ici_self
  have hψ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kappaIndepSubBarrier P α p.1)
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    ((contDiff_kappaIndepSubBarrier P α (n := 1)).continuous.comp continuous_fst).continuousOn
  exact parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
    (c := fun _ _ ↦ P.lam) (v := fun r _ ↦ kappaIndepSubBarrier P α r)
    (u := extractedRadialProfile U) hT hsol.κ_pos hs_c (fun _ _ _ _ ↦ P.lam_pos.le)
    hψ_cont hu_cont
    (fun r hr ↦ by
      rw [hu_ic r hr]
      exact kappaIndepSubBarrier_le_init P hsurv hsol.ε_lt_s_zero hsol.contDiffOn_u₀
        hu₀_end.1 hu₀_end.2 hu₀_gt r hr)
    (fun τ hτ ↦ by
      rw [(hu_bc τ ⟨hτ.1.le, hτ.2⟩).1, (hu_bc τ ⟨hτ.1.le, hτ.2⟩).2, kappaIndepSubBarrier_eps]
      exact ⟨le_rfl, (kappaIndepSubBarrier_le_uUnder P hsurv hα_nn
        (hs_gt τ hτ.1.le).le).trans hsurv.2.2.le⟩)
    (fun _ _ r _ ↦ (contDiff_kappaIndepSubBarrier P α (n := 1)).differentiable one_ne_zero r)
    (fun τ hτ r hr ↦ (hu_r2 τ hτ r hr).differentiableAt (by norm_num))
    (fun _ _ r _ ↦ (((contDiff_kappaIndepSubBarrier P α (n := 2)).contDiffAt).derivWithin
      (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (fun τ hτ r hr ↦
      ((hu_r2 τ hτ r hr).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (fun _ _ _ _ ↦ differentiableAt_const _) hu_t
    (fun τ hτ r hr ↦ by
      simp only [deriv_const', mul_zero]
      have hode := kappaIndepSubBarrier_ode P hα_nn r
      have hexp_nn : 0 ≤ α * (P.uUnder - P.equilDensity) *
          Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) :=
        mul_nonneg (mul_nonneg hα_nn hsurv.uUnder_sub_equilDensity_pos.le) (Real.exp_pos _).le
      linarith [hu_pde τ hτ r hr]) T ⟨hT, le_rfl⟩

private theorem cutProfile_spatial_upper_3D {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {ρ c₀ S_max sτ η₂ β ω : ℝ} {v : ℝ → ℝ}
    (hρ : 0 < ρ) (hac : P.ε + 2 * ρ ≤ c₀) (hc₀_s : c₀ ≤ sτ) (hs_S : sτ ≤ S_max)
    (hβ : 0 < β)
    (hv_cont : ContinuousOn v (Icc P.ε sτ))
    (hv_lo : ∀ r ∈ Icc P.ε sτ, P.equilDensity ≤ v r) (hv_hi : ∀ r ∈ Icc P.ε sτ, v r ≤ P.uOver)
    (hv_ε : v P.ε = P.uUnder) (hv_top : P.uOver - v c₀ ≤ η₂)
    (hv_right : ∀ r ∈ Icc (c₀ - ρ) c₀, P.uOver - v r ≤ β * (P.uOver - P.equilDensity) * (sτ - r))
    (hv_left : ∀ r ∈ Icc P.ε (P.ε + ρ),
      P.uUnder - v r ≤ ω * (P.uOver - P.equilDensity) * (r - P.ε)) :
    let h_vol : ℝ := (sτ ^ 3 - P.ε ^ 3) / 3;
    let G_s : ℝ := ∫ r in P.ε..sτ, r ^ 2 * v r;
    let Δ : ℝ := P.uOver - P.equilDensity;
    (-(cutProfileDeriv P.ε ρ c₀ c₀ * v c₀ - cutProfileDeriv P.ε ρ c₀ P.ε * v P.ε)) +
        (∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * v r -
          P.lam * cutProfile P.ε ρ c₀ r * v r + P.Γ * P.uB * cutProfile P.ε ρ c₀ r)) ≤
      -P.lam * G_s + P.Γ * P.uB * h_vol + sτ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ +
        2 * S_max ^ 2 * P.lam * P.uOver * ρ +
        ((3 * S_max ^ 2 / ρ) * β * Δ + S_max ^ 2 * P.lam * P.uOver) * (sτ - c₀) +
        2 * S_max * η₂ := by
  intro h_vol G_s Δ
  have hεc : P.ε < c₀ := by linarith [P.ε_pos]
  have hS : 0 < S_max := P.ε_pos.trans (hεc.trans_le (hc₀_s.trans hs_S))
  have hc₀_pos : 0 < c₀ := P.ε_pos.trans hεc
  have hv_c : ContinuousOn v (Icc P.ε c₀) := hv_cont.mono (Icc_subset_Icc_right hc₀_s)
  have hi_of : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun r ↦ f r * v r) volume P.ε c₀ := fun f hf ↦
    (uIcc_of_le hεc.le ▸ (hf.continuousOn.mul hv_c)).intervalIntegrable
  have hi_ζv := hi_of (cutProfile P.ε ρ c₀) (continuous_cutProfile P.ε ρ c₀)
  have hi_ζ : IntervalIntegrable (cutProfile P.ε ρ c₀) volume P.ε c₀ :=
    (continuous_cutProfile P.ε ρ c₀).intervalIntegrable P.ε c₀
  have hi_ζ''v := hi_of (cutProfileDeriv2 P.ε ρ c₀) (continuous_cutProfileDeriv2 P.ε ρ c₀)
  have hda : cutProfileDeriv P.ε ρ c₀ P.ε = 2 * P.ε + 3 * P.ε ^ 2 / ρ := by
    rw [cutProfileDeriv_def, sub_self, zero_div, sub_zero, max_eq_right zero_le_one,
      max_eq_left (sub_nonpos.mpr ((one_le_div hρ).mpr (by linarith)))]
    ring
  have hdc : cutProfileDeriv P.ε ρ c₀ c₀ = 2 * c₀ - 3 * c₀ ^ 2 / ρ := by
    rw [cutProfileDeriv_def, sub_self, zero_div, sub_zero, max_eq_right zero_le_one,
      max_eq_left (sub_nonpos.mpr ((one_le_div hρ).mpr (by linarith)))]
    ring
  have hi_int_split :
      (∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * v r -
        P.lam * cutProfile P.ε ρ c₀ r * v r + P.Γ * P.uB * cutProfile P.ε ρ c₀ r)) =
      (∫ r in P.ε..c₀, cutProfileDeriv2 P.ε ρ c₀ r * v r) -
        P.lam * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * v r) +
        P.Γ * P.uB * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r) := by
    have hcongr : (∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * v r -
        P.lam * cutProfile P.ε ρ c₀ r * v r + P.Γ * P.uB * cutProfile P.ε ρ c₀ r)) =
        ∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * v r -
          P.lam * (cutProfile P.ε ρ c₀ r * v r) + P.Γ * P.uB * cutProfile P.ε ρ c₀ r) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add (hi_ζ''v.sub (hi_ζv.const_mul P.lam))
        (hi_ζ.const_mul (P.Γ * P.uB)),
      intervalIntegral.integral_sub hi_ζ''v (hi_ζv.const_mul P.lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let L_ker : ℝ → ℝ := fun r ↦ (P.ε ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (r - P.ε) / ρ))
  let R_ker : ℝ → ℝ := fun r ↦ (c₀ ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (c₀ - r) / ρ))
  have hL_c : Continuous L_ker := by dsimp only [L_ker]; fun_prop
  have hR_c : Continuous R_ker := by dsimp only [R_ker]; fun_prop
  have hi_2v := hi_of (fun _ ↦ 2) continuous_const
  have hi_Lv := hi_of L_ker hL_c
  have hi_Rv := hi_of R_ker hR_c
  have hζ''_split : (∫ r in P.ε..c₀, cutProfileDeriv2 P.ε ρ c₀ r * v r) =
      (∫ r in P.ε..c₀, 2 * v r) - (∫ r in P.ε..c₀, L_ker r * v r) -
        (∫ r in P.ε..c₀, R_ker r * v r) := by
    have hcongr : (∫ r in P.ε..c₀, cutProfileDeriv2 P.ε ρ c₀ r * v r) =
        ∫ r in P.ε..c₀, (2 * v r - L_ker r * v r - R_ker r * v r) :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [cutProfileDeriv2_def]; ring
    rw [hcongr, intervalIntegral.integral_sub (hi_2v.sub hi_Lv) hi_Rv,
      intervalIntegral.integral_sub hi_2v hi_Lv]
  obtain ⟨hL_int, hR_int⟩ := cutProfile_ker_int_eq hρ hac
  have h_mid_est : (∫ r in P.ε..c₀, 2 * v r) - 2 * c₀ * v c₀ + 2 * P.ε * P.uUnder ≤
      2 * S_max * η₂ := by
    have h2v : (∫ r in P.ε..c₀, 2 * v r) ≤ 2 * P.uOver * (c₀ - P.ε) := by
      have hm := intervalIntegral.integral_mono_on hεc.le hi_2v
        (continuous_const.intervalIntegrable P.ε c₀) fun r hr ↦
          mul_le_mul_of_nonneg_left (hv_hi r ⟨hr.1, hr.2.trans hc₀_s⟩) zero_le_two
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (c₀ - P.ε)] at hm
    have htop : 2 * c₀ * (P.uOver - v c₀) ≤ 2 * S_max * η₂ :=
      mul_le_mul (by linarith [hc₀_s.trans hs_S]) hv_top
        (sub_nonneg.mpr (hv_hi c₀ ⟨hεc.le, hc₀_s⟩)) (by positivity)
    nlinarith [P.ε_pos, hsurv.2.2]
  have h_right_est : (3 * c₀ ^ 2 / ρ) * v c₀ - ∫ r in P.ε..c₀, R_ker r * v r ≤
      (3 * S_max ^ 2 / ρ) * β * Δ * (sτ - c₀) + sτ ^ 2 * β * Δ := by
    have hvc : (3 * c₀ ^ 2 / ρ) * v c₀ ≤ (3 * c₀ ^ 2 / ρ) * P.uOver :=
      mul_le_mul_of_nonneg_left (hv_hi c₀ ⟨hεc.le, hc₀_s⟩) (by positivity [hc₀_pos, hρ])
    have hsub_eq : (3 * c₀ ^ 2 / ρ) * P.uOver - ∫ r in P.ε..c₀, R_ker r * v r =
        ∫ r in P.ε..c₀, R_ker r * (P.uOver - v r) := by
      rw [← hR_int, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub ((hR_c.intervalIntegrable P.ε c₀).mul_const _) hi_Rv]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hi_diff : IntervalIntegrable (fun r ↦ R_ker r * (P.uOver - v r)) volume P.ε c₀ :=
      (((hR_c.intervalIntegrable P.ε c₀).mul_const P.uOver).sub hi_Rv).congr fun _ _ ↦ by ring
    have hi_lin : IntervalIntegrable
        (fun r ↦ R_ker r * (β * Δ * (sτ - c₀)) + R_ker r * (β * Δ * (c₀ - r))) volume P.ε c₀ :=
      ((hR_c.mul continuous_const).add
        (hR_c.mul (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable
        _ _
    have hmono := intervalIntegral.integral_mono_on hεc.le hi_diff hi_lin fun r hr ↦ by
      rcases le_or_gt r (c₀ - ρ) with hrl | hrl
      · have hz : R_ker r = 0 := by
          dsimp only [R_ker]
          rw [max_eq_left (sub_nonpos.mpr ((one_le_div hρ).mpr (by linarith))), mul_zero, mul_zero]
        rw [hz, zero_mul, zero_mul, zero_mul, add_zero]
      · have hR_nn : 0 ≤ R_ker r := by dsimp only [R_ker]; positivity
        have hm := mul_le_mul_of_nonneg_left (hv_right r ⟨hrl.le, hr.2⟩) hR_nn
        have hrw : R_ker r * (β * Δ * (sτ - r)) =
            R_ker r * (β * Δ * (sτ - c₀)) + R_ker r * (β * Δ * (c₀ - r)) := by ring
        linarith
    have hint_lin : (∫ r in P.ε..c₀, R_ker r * (β * Δ * (sτ - c₀)) + R_ker r * (β * Δ * (c₀ - r))) =
        (3 * c₀ ^ 2 / ρ) * β * Δ * (sτ - c₀) + c₀ ^ 2 * β * Δ := by
      have hi1 : IntervalIntegrable (fun r ↦ R_ker r * (β * Δ * (sτ - c₀))) volume P.ε c₀ :=
        (hR_c.mul_const _).intervalIntegrable P.ε c₀
      have hi2 : IntervalIntegrable (fun r ↦ R_ker r * (β * Δ * (c₀ - r))) volume P.ε c₀ :=
        (hR_c.mul (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable
          _ _
      have hcon2 : (∫ r in P.ε..c₀, R_ker r * (β * Δ * (c₀ - r))) =
          β * Δ * ∫ r in P.ε..c₀, R_ker r * (c₀ - r) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const, hR_int,
        hcon2, cutProfile_right_ker_moment_eq hρ hac]
      ring
    have hc_le1 : (3 * c₀ ^ 2 / ρ) * β * Δ * (sτ - c₀) ≤
        (3 * S_max ^ 2 / ρ) * β * Δ * (sτ - c₀) := by
      have hsq : c₀ ^ 2 ≤ S_max ^ 2 := pow_le_pow_left₀ hc₀_pos.le (hc₀_s.trans hs_S) 2
      have hfac : 0 ≤ (3 / ρ) * β * Δ * (sτ - c₀) :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hρ.le) hβ.le)
          hsurv.uOver_sub_equilDensity_pos.le) (sub_nonneg.mpr hc₀_s)
      have h0 := mul_le_mul_of_nonneg_right hsq hfac
      linarith [show c₀ ^ 2 * ((3 / ρ) * β * Δ * (sτ - c₀)) =
          (3 * c₀ ^ 2 / ρ) * β * Δ * (sτ - c₀) by ring,
        show S_max ^ 2 * ((3 / ρ) * β * Δ * (sτ - c₀)) =
          (3 * S_max ^ 2 / ρ) * β * Δ * (sτ - c₀) by ring]
    have hc_le2 : c₀ ^ 2 * β * Δ ≤ sτ ^ 2 * β * Δ := by
      have hsq : c₀ ^ 2 ≤ sτ ^ 2 := pow_le_pow_left₀ hc₀_pos.le hc₀_s 2
      have hfac : 0 ≤ β * Δ := mul_nonneg hβ.le hsurv.uOver_sub_equilDensity_pos.le
      nlinarith
    linarith
  have h_left_est : (3 * P.ε ^ 2 / ρ) * P.uUnder - ∫ r in P.ε..c₀, L_ker r * v r ≤
      P.ε ^ 2 * ω * Δ := by
    have hsub_eq : (3 * P.ε ^ 2 / ρ) * P.uUnder - ∫ r in P.ε..c₀, L_ker r * v r =
        ∫ r in P.ε..c₀, L_ker r * (P.uUnder - v r) := by
      rw [← hL_int, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub ((hL_c.intervalIntegrable P.ε c₀).mul_const _) hi_Lv]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hi_diff : IntervalIntegrable (fun r ↦ L_ker r * (P.uUnder - v r)) volume P.ε c₀ :=
      (((hL_c.intervalIntegrable P.ε c₀).mul_const P.uUnder).sub hi_Lv).congr fun _ _ ↦ by ring
    have hi_lin : IntervalIntegrable (fun r ↦ L_ker r * (ω * Δ * (r - P.ε))) volume P.ε c₀ :=
      (hL_c.mul (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hεc.le hi_diff hi_lin fun r hr ↦ by
      rcases le_or_gt r (P.ε + ρ) with hrl | hrl
      · have hL_nn : 0 ≤ L_ker r := by dsimp only [L_ker]; positivity
        exact mul_le_mul_of_nonneg_left (hv_left r ⟨hr.1, hrl⟩) hL_nn
      · have hz : L_ker r = 0 := by
          dsimp only [L_ker]
          rw [max_eq_left (sub_nonpos.mpr ((one_le_div hρ).mpr (by linarith))), mul_zero, mul_zero]
        rw [hz, zero_mul, zero_mul]
    have hint_lin : (∫ r in P.ε..c₀, L_ker r * (ω * Δ * (r - P.ε))) = P.ε ^ 2 * ω * Δ := by
      have hcon : (∫ r in P.ε..c₀, L_ker r * (ω * Δ * (r - P.ε))) =
          ω * Δ * ∫ r in P.ε..c₀, L_ker r * (r - P.ε) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcon, cutProfile_left_ker_moment_eq hρ hac]; ring
    linarith
  have h_src_est : -P.lam * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * v r) +
      P.Γ * P.uB * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r) ≤
      -P.lam * G_s + P.Γ * P.uB * h_vol + 2 * S_max ^ 2 * P.lam * P.uOver * ρ +
        S_max ^ 2 * P.lam * P.uOver * (sτ - c₀) := by
    have hr2v := hi_of (fun r ↦ r ^ 2) (continuous_pow 2)
    have hr2v_tail : IntervalIntegrable (fun r ↦ r ^ 2 * v r) volume c₀ sτ :=
      (uIcc_of_le hc₀_s ▸ ((continuous_pow 2).continuousOn.mul
        (hv_cont.mono (Icc_subset_Icc_left hεc.le)))).intervalIntegrable
    have hG_split : G_s = (∫ r in P.ε..c₀, r ^ 2 * v r) + ∫ r in c₀..sτ, r ^ 2 * v r :=
      (intervalIntegral.integral_add_adjacent_intervals hr2v hr2v_tail).symm
    have hvol_split : h_vol = (∫ r in P.ε..c₀, r ^ 2) + ∫ r in c₀..sτ, r ^ 2 := by
      rw [show h_vol = ∫ r in P.ε..sτ, r ^ 2 by dsimp only [h_vol]; rw [integral_pow]; norm_num]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_pow 2).intervalIntegrable P.ε c₀)
        ((continuous_pow 2).intervalIntegrable c₀ sτ)).symm
    let diffInt : ℝ → ℝ := fun r ↦ (r ^ 2 - cutProfile P.ε ρ c₀ r) * (P.lam * v r - P.Γ * P.uB)
    have hi_diff : IntervalIntegrable diffInt volume P.ε c₀ := by
      have h1 : IntervalIntegrable (fun r ↦ r ^ 2 * (P.lam * v r - P.Γ * P.uB)) volume P.ε c₀ :=
        ((hr2v.const_mul P.lam).sub
          (((continuous_pow 2).intervalIntegrable P.ε c₀).mul_const (P.Γ * P.uB))).congr
            fun _ _ ↦ by ring
      have h2 : IntervalIntegrable (fun r ↦ cutProfile P.ε ρ c₀ r * (P.lam * v r - P.Γ * P.uB))
          volume P.ε c₀ :=
        ((hi_ζv.const_mul P.lam).sub (hi_ζ.mul_const (P.Γ * P.uB))).congr fun _ _ ↦ by ring
      exact (h1.sub h2).congr fun _ _ ↦ by dsimp only [diffInt]; ring
    have hcon_diff :
        (-P.lam * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * v r) +
          P.Γ * P.uB * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r)) -
        (-P.lam * (∫ r in P.ε..c₀, r ^ 2 * v r) +
          P.Γ * P.uB * (∫ r in P.ε..c₀, r ^ 2)) = ∫ r in P.ε..c₀, diffInt r := by
      have h1 : -P.lam * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * v r) +
          P.Γ * P.uB * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r) =
          ∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (P.Γ * P.uB - P.lam * v r) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hi_ζv.const_mul (-P.lam))
            (hi_ζ.const_mul (P.Γ * P.uB))]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      have h2 : -P.lam * (∫ r in P.ε..c₀, r ^ 2 * v r) + P.Γ * P.uB * (∫ r in P.ε..c₀, r ^ 2) =
          ∫ r in P.ε..c₀, r ^ 2 * (P.Γ * P.uB - P.lam * v r) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hr2v.const_mul (-P.lam))
            (((continuous_pow 2).intervalIntegrable P.ε c₀).const_mul (P.Γ * P.uB))]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [h1, h2, ← intervalIntegral.integral_sub
        ((hi_ζ.const_mul (P.Γ * P.uB)).sub (hi_ζv.const_mul P.lam) |>.congr fun _ _ ↦ by ring)
        ((((continuous_pow 2).intervalIntegrable P.ε c₀).const_mul (P.Γ * P.uB)).sub
          (hr2v.const_mul P.lam) |>.congr fun _ _ ↦ by ring)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [diffInt]; ring
    have hi_a : IntervalIntegrable diffInt volume P.ε (P.ε + ρ) :=
      hi_diff.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hεc.le ▸ ⟨by linarith, by linarith⟩))
    have hi_mid : IntervalIntegrable diffInt volume (P.ε + ρ) (c₀ - ρ) :=
      (hi_diff.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hεc.le ▸
        ⟨by linarith, by linarith⟩))).mono_set (uIcc_subset_uIcc_left
          (uIcc_of_le (by linarith : P.ε + ρ ≤ c₀) ▸ ⟨by linarith, by linarith⟩))
    have hi_b : IntervalIntegrable diffInt volume (c₀ - ρ) c₀ :=
      hi_diff.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hεc.le ▸ ⟨by linarith, by linarith⟩))
    have hz_mid : (∫ r in (P.ε + ρ)..(c₀ - ρ), diffInt r) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith : P.ε + ρ ≤ c₀ - ρ)] at hr
      dsimp only [diffInt]; rw [cutProfile_mid_eq hρ hr.1 hr.2, sub_self, zero_mul]
    have hb_side : ∀ (x y : ℝ), P.ε ≤ x → x ≤ y → y ≤ c₀ → y - x = ρ →
        (∫ r in x..y, diffInt r) ≤ S_max ^ 2 * P.lam * P.uOver * ρ :=
      fun x y hx hxy hy hlen ↦ by
      have hsub : uIcc x y ⊆ uIcc P.ε c₀ := by
        rw [uIcc_of_le hxy, uIcc_of_le hεc.le]
        exact Icc_subset_Icc hx hy
      have hm := intervalIntegral.integral_mono_on hxy (hi_diff.mono_set hsub)
        (continuous_const.intervalIntegrable x y) fun r hr ↦ by
        have hrm : r ∈ Icc P.ε c₀ := ⟨hx.trans hr.1, hr.2.trans hy⟩
        have h0 := cutProfile_nonneg P.ε_pos.le hρ hac hrm
        have h1 := cutProfile_le_sq P.ε ρ c₀ r
        have hlo := hv_lo r ⟨hrm.1, hrm.2.trans hc₀_s⟩
        rw [AngiogenesisParams.equilDensity_def] at hlo
        have hlam_nn : 0 ≤ P.lam * v r - P.Γ * P.uB := by linarith [(div_le_iff₀ P.lam_pos).mp hlo]
        have hlam_le : P.lam * v r - P.Γ * P.uB ≤ P.lam * P.uOver := by
          linarith [mul_le_mul_of_nonneg_left (hv_hi r ⟨hrm.1, hrm.2.trans hc₀_s⟩) P.lam_pos.le,
            mul_pos P.Γ_pos P.uB_pos]
        have hr2 : r ^ 2 - cutProfile P.ε ρ c₀ r ≤ S_max ^ 2 := by
          have hr_sq : r ^ 2 ≤ S_max ^ 2 :=
            pow_le_pow_left₀ (P.ε_pos.le.trans hrm.1) (hrm.2.trans (hc₀_s.trans hs_S)) 2
          linarith
        exact mul_le_mul hr2 hlam_le hlam_nn (sq_nonneg S_max)
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm ρ] at hm
      linarith
    have h_a := hb_side P.ε (P.ε + ρ) le_rfl (by linarith) (by linarith) (by ring)
    have h_b := hb_side (c₀ - ρ) c₀ (by linarith) (by linarith) le_rfl (by ring)
    have hdiff_le : (∫ r in P.ε..c₀, diffInt r) ≤ 2 * S_max ^ 2 * P.lam * P.uOver * ρ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi_a.trans hi_mid) hi_b,
        ← intervalIntegral.integral_add_adjacent_intervals hi_a hi_mid, hz_mid, add_zero]
      linarith
    have htail_le : (∫ r in c₀..sτ, P.lam * (r ^ 2 * v r) - P.Γ * P.uB * r ^ 2) ≤
        S_max ^ 2 * P.lam * P.uOver * (sτ - c₀) := by
      have hm := intervalIntegral.integral_mono_on hc₀_s
        ((hr2v_tail.const_mul P.lam).sub
          (((continuous_pow 2).intervalIntegrable c₀ sτ).const_mul (P.Γ * P.uB)))
        (continuous_const.intervalIntegrable c₀ sτ) fun r hr ↦ by
        have hrm : r ∈ Icc P.ε sτ := ⟨hεc.le.trans hr.1, hr.2⟩
        have hlam_le : P.lam * v r - P.Γ * P.uB ≤ P.lam * P.uOver := by
          linarith [mul_le_mul_of_nonneg_left (hv_hi r hrm) P.lam_pos.le, mul_pos P.Γ_pos P.uB_pos]
        have hr2_le : r ^ 2 ≤ S_max ^ 2 :=
          pow_le_pow_left₀ (P.ε_pos.le.trans hrm.1) (hrm.2.trans hs_S) 2
        have hlo := hv_lo r hrm; rw [AngiogenesisParams.equilDensity_def] at hlo
        have hlam_nn : 0 ≤ P.lam * v r - P.Γ * P.uB := by linarith [(div_le_iff₀ P.lam_pos).mp hlo]
        calc P.lam * (r ^ 2 * v r) - P.Γ * P.uB * r ^ 2 = r ^ 2 * (P.lam * v r - P.Γ * P.uB) := by
              ring
          _ ≤ S_max ^ 2 * (P.lam * P.uOver) := mul_le_mul hr2_le hlam_le hlam_nn (sq_nonneg S_max)
          _ = S_max ^ 2 * P.lam * P.uOver := by ring
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (sτ - c₀)] at hm
    have htail_eq :
        -P.lam * (∫ r in c₀..sτ, r ^ 2 * v r) + P.Γ * P.uB * (∫ r in c₀..sτ, r ^ 2) =
        -(∫ r in c₀..sτ, P.lam * (r ^ 2 * v r) - P.Γ * P.uB * r ^ 2) := by
      rw [intervalIntegral.integral_sub (hr2v_tail.const_mul P.lam)
        (((continuous_pow 2).intervalIntegrable c₀ sτ).const_mul (P.Γ * P.uB)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hG_split, hvol_split] at *
    linarith [hcon_diff, hdiff_le, htail_le, htail_eq]
  have hbd_expand :
      -((2 * c₀ - 3 * c₀ ^ 2 / ρ) * v c₀ - (2 * P.ε + 3 * P.ε ^ 2 / ρ) * v P.ε) =
        -2 * c₀ * v c₀ + 2 * P.ε * P.uUnder + (3 * c₀ ^ 2 / ρ) * v c₀ +
          (3 * P.ε ^ 2 / ρ) * P.uUnder := by
    rw [hv_ε]; ring
  rw [hi_int_split, hζ''_split, hda, hdc, hbd_expand]
  linarith [h_mid_est, h_right_est, h_left_est, h_src_est]

/-- Single-subinterval weak parabolic upper bound tested against `cutProfile P.ε ρ c₀` along
`[\tau_a, \tau_b]` where `c_0 \le s(\tau)` and `s(\tau) - c_0 \le \varepsilon_b`. -/
theorem subinterval_step_upper_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    {t τa τb c₀ ρ S_max ε_b η₂ δ₂ β ω : ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassical3DSolution P κ u₀ U s) (ht : 0 < t)
    (hs_gt : ∀ τ ≥ 0, P.ε < s τ)
    (hh_cont : ContinuousOn (scaledTumorVolume P s) (Icc 0 t))
    (hG_cont : ContinuousOn (fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * extractedRadialProfile U r τ)
      (Icc 0 t))
    (hS_ge : ∀ τ ∈ Icc 0 t, s τ ≤ S_max) (hρ : 0 < ρ) (hβ : 0 < β)
    (hεb_pos : 0 < ε_b) (hεb_d2 : ε_b ≤ δ₂ / 4)
    (hu_lo : ∀ τ ∈ Icc 0 t, ∀ r ∈ Icc P.ε (s τ), P.equilDensity ≤ extractedRadialProfile U r τ)
    (hu_hi : ∀ τ ∈ Icc 0 t, ∀ r ∈ Icc P.ε (s τ), extractedRadialProfile U r τ ≤ P.uOver)
    (hu_right : ∀ τ ∈ Icc 0 t, ∀ r ∈ Icc P.ε (s τ),
      P.uOver - extractedRadialProfile U r τ ≤ β * (P.uOver - P.equilDensity) * (s τ - r))
    (hu_left : ∀ τ ∈ Icc 0 t, ∀ r ∈ Icc P.ε (s τ),
      P.uUnder - extractedRadialProfile U r τ ≤ ω * (P.uOver - P.equilDensity) * (r - P.ε))
    (hδ₂ : ∀ x ∈ {p : ℝ × ℝ | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)},
      ∀ y ∈ {p : ℝ × ℝ | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)},
        dist x y < δ₂ →
          dist (extractedRadialProfile U x.1 x.2) (extractedRadialProfile U y.1 y.2) < η₂)
    (hτa : 0 < τa) (hτab : τa < τb) (hτb : τb ≤ t)
    (hac0 : P.ε + 2 * ρ ≤ c₀) (hc₀s : ∀ τ ∈ Icc τa τb, c₀ ≤ s τ)
    (hc₀_sub : ∀ τ ∈ Icc τa τb, s τ - c₀ ≤ ε_b) :
    let u := extractedRadialProfile U
    let G : ℝ → ℝ := fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * u r τ
    let Δ := P.uOver - P.equilDensity
    let err_sp := 2 * S_max ^ 2 * P.lam * P.uOver * ρ +
      ((3 * S_max ^ 2 / ρ) * β * Δ + S_max ^ 2 * P.lam * P.uOver) * ε_b + 2 * S_max * η₂
    κ * ((∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (u r τb - P.uOver)) -
        ∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (u r τa - P.uOver)) ≤
      (∫ τ in τa..τb, (-P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ +
        s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ)) + err_sp * (τb - τa) := by
  intro u G Δ err_sp
  obtain ⟨_, hu_cont, _, hu_bc, _, _, _, _⟩ :=
    extractedRadialProfile_properties hsol ht.le fun τ hτ ↦ hs_gt τ hτ.1
  have hτ_0t : ∀ τ ∈ Icc τa τb, τ ∈ Icc 0 t := fun τ hτ ↦ ⟨hτa.le.trans hτ.1, hτ.2.trans hτb⟩
  have hac0_lt : P.ε < c₀ := by linarith [P.ε_pos]
  have hLHS_id := weak_ibp_cutProfile_3D hsol ht.le (fun τ hτ ↦ hs_gt τ hτ.1) hρ
    hac0 hτa hτab hτb hc₀s
  have hs_cont : ContinuousOn s (Icc 0 t) := hsol.contDiffOn_s.continuousOn.mono Icc_subset_Ici_self
  have hS_pos : 0 < S_max := P.ε_pos.trans ((hs_gt 0 le_rfl).trans_le (hS_ge 0 ⟨le_rfl, ht.le⟩))
  have hC_coef_nn : 0 ≤ (3 * S_max ^ 2 / ρ) * β * Δ + S_max ^ 2 * P.lam * P.uOver :=
    by positivity [hS_pos, hρ, hβ, hsurv.uOver_sub_equilDensity_pos, P.lam_pos, P.uOver_pos]
  have hRsp_bnd : ∀ τ ∈ Icc τa τb,
      -(cutProfileDeriv P.ε ρ c₀ c₀ * u c₀ τ - cutProfileDeriv P.ε ρ c₀ P.ε * u P.ε τ) +
        (∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * u r τ -
          P.lam * cutProfile P.ε ρ c₀ r * u r τ + P.Γ * P.uB * cutProfile P.ε ρ c₀ r)) ≤
      (-P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ +
        s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ) + err_sp := fun τ hτ ↦ by
    have hτm := hτ_0t τ hτ
    have hu_r : ContinuousOn (fun r ↦ u r τ) (Icc P.ε (s τ)) :=
      hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hτm, hr⟩
    have h_top : P.uOver - u c₀ τ ≤ η₂ := by
      have hdist : dist (s τ, τ) (c₀, τ) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hc₀s τ hτ))]
        linarith [hc₀_sub τ hτ]
      have hd := hδ₂ (s τ, τ) ⟨hτm, (hs_gt τ hτm.1).le, le_rfl⟩
        (c₀, τ) ⟨hτm, by linarith [P.ε_pos], hc₀s τ hτ⟩ hdist
      rw [Real.dist_eq, (hu_bc τ hτm).2] at hd; exact (le_abs_self _).trans hd.le
    have hsp := cutProfile_spatial_upper_3D hsurv hρ hac0 (hc₀s τ hτ) (hS_ge τ hτm) hβ
      hu_r (hu_lo τ hτm) (hu_hi τ hτm) (hu_bc τ hτm).1 h_top
      (fun r hr ↦ hu_right τ hτm r ⟨by linarith [hr.1], hr.2.trans (hc₀s τ hτ)⟩)
      (fun r hr ↦ hu_left τ hτm r ⟨hr.1, hr.2.trans (by linarith [hc₀s τ hτ])⟩)
    dsimp only at hsp
    have hm := mul_le_mul_of_nonneg_left (hc₀_sub τ hτ) hC_coef_nn
    rw [scaledTumorVolume_def]; dsimp only [G, err_sp, Δ]; linarith
  have hi_main : IntervalIntegrable
      (fun τ ↦ -P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ +
        s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ) volume τa τb := by
    have hc : ContinuousOn (fun τ ↦ -P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ +
        s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ) (Icc τa τb) :=
      ((((continuousOn_const.mul hG_cont).add (continuousOn_const.mul hh_cont)).add
        (((hs_cont.pow 2).mul continuousOn_const).mul continuousOn_const)).add
          continuousOn_const).mono fun _ hτ ↦ hτ_0t _ hτ
    rw [← uIcc_of_le hτab.le] at hc; exact hc.intervalIntegrable
  have hi_rsp : IntervalIntegrable (fun τ ↦
      -(cutProfileDeriv P.ε ρ c₀ c₀ * u c₀ τ - cutProfileDeriv P.ε ρ c₀ P.ε * u P.ε τ) +
        ∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * u r τ -
          P.lam * cutProfile P.ε ρ c₀ r * u r τ + P.Γ * P.uB * cutProfile P.ε ρ c₀ r))
      volume τa τb := by
    have hu_rect : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc P.ε c₀ ×ˢ Icc τa τb) :=
      hu_cont.mono fun p hp ↦ ⟨hτ_0t _ hp.2, hp.1.1, hp.1.2.trans (hc₀s _ hp.2)⟩
    have hv_pt : ∀ cₚ ∈ Icc P.ε c₀, ContinuousOn (fun τ ↦ u cₚ τ) (Icc τa τb) := fun cₚ hcₚ ↦
      hu_rect.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hcₚ, hτ⟩
    have hζ1 : ContinuousOn (fun p : ℝ × ℝ ↦ cutProfile P.ε ρ c₀ p.1) (Icc P.ε c₀ ×ˢ Icc τa τb) :=
      (continuous_cutProfile P.ε ρ c₀).continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
    have hζ''1 : ContinuousOn (fun p : ℝ × ℝ ↦ cutProfileDeriv2 P.ε ρ c₀ p.1)
        (Icc P.ε c₀ ×ˢ Icc τa τb) :=
      (continuous_cutProfileDeriv2 P.ε ρ c₀).continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
    have hint2 := rect_int_continuousOn hac0_lt.le hτab.le
      (F := fun r τ ↦ cutProfileDeriv2 P.ε ρ c₀ r * u r τ -
        P.lam * cutProfile P.ε ρ c₀ r * u r τ + P.Γ * P.uB * cutProfile P.ε ρ c₀ r)
      (((hζ''1.mul hu_rect).sub ((continuousOn_const.mul hζ1).mul hu_rect)).add
        (continuousOn_const.mul hζ1))
    have hc : ContinuousOn (fun τ ↦
        -(cutProfileDeriv P.ε ρ c₀ c₀ * u c₀ τ - cutProfileDeriv P.ε ρ c₀ P.ε * u P.ε τ) +
          ∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * u r τ -
            P.lam * cutProfile P.ε ρ c₀ r * u r τ + P.Γ * P.uB * cutProfile P.ε ρ c₀ r))
        (Icc τa τb) :=
      (((continuousOn_const.mul (hv_pt c₀ (right_mem_Icc.mpr hac0_lt.le))).sub
        (continuousOn_const.mul (hv_pt P.ε (left_mem_Icc.mpr hac0_lt.le)))).neg).add hint2
    rw [← uIcc_of_le hτab.le] at hc; exact hc.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hτab.le hi_rsp
    (hi_main.add (continuous_const.intervalIntegrable τa τb)) hRsp_bnd
  rw [intervalIntegral.integral_add hi_main (continuous_const.intervalIntegrable τa τb),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (τb - τa)] at hmono
  dsimp only [u] at hLHS_id ⊢; dsimp only [u, G, Δ, err_sp] at hmono
  linarith [hLHS_id, hmono]

end Papers.arxiv_2607_05610
