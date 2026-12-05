module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.AdaptedFrame
public import Papers.arxiv_2610_10813.Coercivity
public import Papers.arxiv_2610_10813.Completion
public import Papers.arxiv_2610_10813.Defs
public import Papers.arxiv_2610_10813.Endpoint
public import Papers.arxiv_2610_10813.LocalizationDefect
public import Papers.arxiv_2610_10813.Reparametrization
public import Papers.arxiv_2610_10813.ThirdOrderExpansion

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2610_10813.AdaptedChart
import Papers.arxiv_2610_10813.Smoothness
import Papers.arxiv_2610_10813.ThirdOrderTerms

/-!
# Separation, Rigidity, and Short-Time Length Minimality (`arXiv:2610.10813`)

Formalization of Section 5 and Theorems B and C of Francesco Boarotto,
*Strong Legendre regularity and short-time analysis of abnormal curves*:
* `separation_theorem`: quantitative separation along the abnormal coordinate `a_t`.
* `theoremB_separation` (**Theorem B**): coercivity and separation under the standing global
  hypotheses of Theorem A.
* `rigidity_corollary`: endpoint rigidity `G^t_{q(t)}(v) = 0 → v = 0` a.e.
* `short_time_minimality` and `theoremC_minimality` (**Theorem C**):
  short-time local length minimality up to reparametrization, and uniqueness of the constant-speed
  minimizer.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open AdaptedNormalization Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

/-! ### 1. Separation theorem and Theorem B -/

section SeparationAndTheoremB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-- **Separation theorem**: assuming `0 < c`, there exist `t_* ∈ (0, A.t₀]` and constants
`η > 0`, `C₄ > 0`, independent of `t`, such that for every `t ∈ (0, t_*]` and every admissible
variation `v` on `[0, t]`,
`η * hNormSq t (primitive v) - C₄ * ‖centeredEndpoint A t v‖ ^ 2 ≤`
`A.chartCovector t (centeredEndpoint A t v)` and
`η * hNormSq t (primitive v) ≤`
`A.C_ell * ‖centeredEndpoint A t v‖ + C₄ * ‖centeredEndpoint A t v‖ ^ 2`. -/
theorem separation_theorem (A : AdaptedNormalization X q₀ u q lam c) (hc : 0 < c) :
    ∃ t_star ∈ Ioc 0 A.t₀, ∃ η > 0, ∃ C₄ > 0,
      ∀ t ∈ Ioc 0 t_star, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
        IsAdmissibleVariation t v →
          η * hNormSq t (primitive v) - C₄ * ‖centeredEndpoint A t v‖ ^ 2 ≤
            A.chartCovector t (centeredEndpoint A t v) ∧
          η * hNormSq t (primitive v) ≤
            A.C_ell * ‖centeredEndpoint A t v‖ + C₄ * ‖centeredEndpoint A t v‖ ^ 2 := by
  obtain ⟨t₂, ht₂, γ_star, hγ_pos, C₃, hC₃_pos, hcoerc⟩ := perturbed_coercivity A hc
  obtain ⟨C_Q, hC_Q, C_R, hC_R, C_S, hC_S, hexp⟩ := cubic_remainder_expansion A
  set B : ℝ := C_R + C_S * C_Q
  have hB_pos : 0 < B := add_pos hC_R (mul_pos hC_S hC_Q)
  set r_thr : ℝ := (γ_star / (8 * B)) ^ 2
  have hr_pos : 0 < r_thr := sq_pos_of_pos (div_pos hγ_pos (by positivity))
  set t_star : ℝ := min t₂ r_thr
  have ht_star_pos : 0 < t_star := lt_min ht₂.1 hr_pos
  have ht_star_le_t₂ : t_star ≤ t₂ := min_le_left t₂ r_thr
  have ht_star_mem : t_star ∈ Ioc 0 A.t₀ := ⟨ht_star_pos, ht_star_le_t₂.trans ht₂.2⟩
  refine ⟨t_star, ht_star_mem, γ_star / 4, by positivity,
    C₃ / 2 + 2 * C_S ^ 2 / γ_star, by positivity, fun t ht v hv ↦ ?_⟩
  have ht_t₂ : t ∈ Ioc 0 t₂ := ⟨ht.1, ht.2.trans ht_star_le_t₂⟩
  have ht_t₀ : t ∈ Ioc 0 A.t₀ := ⟨ht.1, ht_t₂.2.trans ht₂.2⟩
  have ht_le_one : t ≤ 1 := ht_t₀.2.trans A.ht₀_le
  have hcoerc_v := hcoerc t ht_t₂ v hv
  obtain ⟨h_eq, hR_bnd, hS_bnd⟩ := hexp t ht_t₀ v hv
  set N : ℝ := hNorm t (primitive v)
  set D : ℝ := ‖centeredEndpoint A t v‖
  have hN_nn : 0 ≤ N := hNorm_nonneg t (primitive v)
  have hD_nn : 0 ≤ D := norm_nonneg _
  have hN_sq : N ^ 2 = hNormSq t (primitive v) := hNorm_sq ht.1.le (primitive v)
  have ht_le_sqrt : t ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith [ht.1, ht_le_one])
  have hsqrt_le : √t ≤ γ_star / (8 * B) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact ht.2.trans (min_le_right t₂ r_thr)
  have hsmall : C_R * √t + C_S * C_Q * t ≤ γ_star / 8 := by
    calc C_R * √t + C_S * C_Q * t
      _ ≤ C_R * √t + C_S * C_Q * √t := by gcongr
      _ = B * √t := by ring
      _ ≤ B * (γ_star / (8 * B)) := mul_le_mul_of_nonneg_left hsqrt_le hB_pos.le
      _ = γ_star / 8 := by field_simp [hB_pos.ne']
  have hyoung : C_S * N * D ≤ (γ_star / 8) * N ^ 2 + (2 * C_S ^ 2 / γ_star) * D ^ 2 := by
    have hsq : 0 ≤ (γ_star * N - 4 * C_S * D) ^ 2 := sq_nonneg _
    have hmul : 8 * γ_star * (C_S * N * D) ≤
        8 * γ_star * ((γ_star / 8) * N ^ 2 + (2 * C_S ^ 2 / γ_star) * D ^ 2) := by
      have hring : 8 * γ_star * ((γ_star / 8) * N ^ 2 + (2 * C_S ^ 2 / γ_star) * D ^ 2) -
          8 * γ_star * (C_S * N * D) = (γ_star * N - 4 * C_S * D) ^ 2 := by
        field_simp [hγ_pos.ne']; ring
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hS_le : |secondOrderChartTerm A t v| ≤
      (γ_star / 8 + C_S * C_Q * t) * N ^ 2 + (2 * C_S ^ 2 / γ_star) * D ^ 2 := by
    have hmul : C_S * N * (D + C_Q * t * N) = C_S * N * D + C_S * C_Q * t * N ^ 2 := by ring
    linarith [hS_bnd]
  have hsep : (γ_star / 4) * hNormSq t (primitive v) - (C₃ / 2 + 2 * C_S ^ 2 / γ_star) * D ^ 2 ≤
      A.chartCovector t (centeredEndpoint A t v) := by
    have h1 : -|secondOrderChartTerm A t v| ≤ secondOrderChartTerm A t v := neg_abs_le _
    have h2 : -|cubicRemainderTerm A t v| ≤ cubicRemainderTerm A t v := neg_abs_le _
    have hN_nonneg_coeff : 0 ≤ N ^ 2 := sq_nonneg N
    have h_small_N : (C_R * √t + C_S * C_Q * t) * N ^ 2 ≤ (γ_star / 8) * N ^ 2 :=
      mul_le_mul_of_nonneg_right hsmall hN_nonneg_coeff
    rw [← hN_sq] at hcoerc_v hR_bnd ⊢
    linarith
  have hcov_le : A.chartCovector t (centeredEndpoint A t v) ≤ A.C_ell * D := by
    calc A.chartCovector t (centeredEndpoint A t v)
      _ ≤ ‖A.chartCovector t (centeredEndpoint A t v)‖ := Real.le_norm_self _
      _ ≤ ‖A.chartCovector t‖ * D := (A.chartCovector t).le_opNorm _
      _ ≤ A.C_ell * D := mul_le_mul_of_nonneg_right (A.hC_ell_bnd t ⟨ht_t₀.1.le, ht_t₀.2⟩) hD_nn
  exact ⟨hsep, by linarith⟩

/-- **Theorem B (Coercivity and separation)**: under the standing hypotheses of Theorem A along a
strong-Legendre abnormal extremal `(q, λ)`, there exist an adapted frame/chart normalization `A`,
`t_* ∈ (0, A.t₀]`, and constants `η > 0`, `C₄ > 0` independent of `t` such that for every
`t ∈ (0, t_*]` and every admissible variation `v` on `[0, t]`, both the coercivity-separation
inequality and the quantitative endpoint distance bound hold. -/
theorem theoremB_separation
    (hd : 2 ≤ d) (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (hX_indep : LinearIndependent ℝ (fun i ↦ X i q₀))
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAbnormalLift X q u lam) (hgoh : SatisfiesGoh X q lam)
    (hLeg : SatisfiesStrongLegendre X u lam c) :
    ∃ A : AdaptedNormalization X q₀ u q lam c,
      ∃ t_star ∈ Ioc (0 : ℝ) A.t₀, ∃ η > 0, ∃ C₄ > 0,
        ∀ t ∈ Ioc (0 : ℝ) t_star, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
          IsAdmissibleVariation t v →
            η * hNormSq t (primitive v) - C₄ * ‖centeredEndpoint A t v‖ ^ 2 ≤
              A.chartCovector t (centeredEndpoint A t v) ∧
            η * hNormSq t (primitive v) ≤
              A.C_ell * ‖centeredEndpoint A t v‖ + C₄ * ‖centeredEndpoint A t v‖ ^ 2 := by
  obtain ⟨A⟩ := exists_adaptedFrame hd hX hX_indep hq hu hlam hgoh hLeg
  exact ⟨A, separation_theorem A ((satisfiesStrongLegendre_def X u lam c).mp hLeg).1⟩

end SeparationAndTheoremB

/-! ### 2. Rigidity and short-time minimality -/

section RigidityAndMinimality

open Matrix

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

private lemma eq_zero_ae_of_hNormSq_eq_zero {t : ℝ} (ht : 0 < t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 (volume.restrict (Icc 0 t)))
    (hH : hNormSq t (primitive v) = 0) :
    v =ᵐ[volume.restrict (Icc 0 t)] 0 := by
  have hV_int : IntervalIntegrable v volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr (hv.integrable one_le_two)
  have hV_cont : ContinuousOn (primitive v) (Icc 0 t) := by
    rw [primitive_def]
    exact uIcc_of_le ht.le ▸ intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le ht.le ▸ hv.integrable one_le_two)
  have h_int_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖primitive v τ‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.le fun _ _ ↦ sq_nonneg _
  have hvt_zero : primitive v t = 0 := by
    rw [hNormSq_apply] at hH
    have hvt_sq : ‖primitive v t‖ ^ 2 = 0 := by linarith [h_int_nonneg, sq_nonneg ‖primitive v t‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvt_sq)
  have h_int_zero : ∫ τ in (0 : ℝ)..t, ‖primitive v τ‖ ^ 2 = 0 := by
    rw [hNormSq_apply] at hH
    linarith [sq_nonneg ‖primitive v t‖]
  have h_sq_cont : ContinuousOn (fun τ ↦ ‖primitive v τ‖ ^ 2) (Icc 0 t) :=
    (continuous_norm.comp_continuousOn hV_cont).pow 2
  have h_sq_iv : IntervalIntegrable (fun τ ↦ ‖primitive v τ‖ ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr h_sq_cont.integrableOn_Icc
  have h_ioo_zero : ∀ τ ∈ Ioo 0 t, primitive v τ = 0 := fun τ hτ ↦ by
    by_contra hne
    have hpos : 0 < ‖primitive v τ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp h_sq_cont τ (Ioo_subset_Icc_self hτ)
      (‖primitive v τ‖ ^ 2 / 2) (half_pos hpos)
    let a := max 0 (τ - δ / 2)
    let b := min t (τ + δ / 2)
    have ha0 : 0 ≤ a := le_max_left 0 _
    have hbt : b ≤ t := min_le_left t _
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨ht, by linarith [hτ.2]⟩, ⟨by linarith [hτ.1], by linarith [hδ]⟩⟩
    have hsub_icc : Icc a b ⊆ Icc 0 t := Icc_subset_Icc ha0 hbt
    have h_ab_le : ∫ x in a..b, ‖primitive v x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..t, ‖primitive v x‖ ^ 2 :=
      intervalIntegral.integral_mono_interval ha0 hab.le hbt
        (Eventually.of_forall fun _ ↦ sq_nonneg _) h_sq_iv
    have h_ab_ge : (b - a) * (‖primitive v τ‖ ^ 2 / 2) ≤ ∫ x in a..b, ‖primitive v x‖ ^ 2 := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
        (h_sq_iv.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le ht.le]; exact hsub_icc))
        fun x hx ↦ ?_
      have hx_dist : dist x τ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hx1 : τ - δ / 2 ≤ x := (le_max_right 0 _).trans hx.1
        have hx2 : x ≤ τ + δ / 2 := hx.2.trans (min_le_right t _)
        constructor <;> linarith
      have hbd := hball x (hsub_icc hx) hx_dist
      rw [Real.dist_eq, abs_lt] at hbd
      linarith
    have h_ba_pos : 0 < (b - a) * (‖primitive v τ‖ ^ 2 / 2) :=
      mul_pos (sub_pos.mpr hab) (half_pos hpos)
    linarith
  have hV_zero : ∀ τ ∈ Icc 0 t, primitive v τ = 0 := fun τ hτ ↦ by
    rcases hτ.1.eq_or_lt with rfl | h0
    · exact primitive_zero v
    · rcases hτ.2.eq_or_lt with rfl | ht_lt
      · exact hvt_zero
      · exact h_ioo_zero τ ⟨h0, ht_lt⟩
  have h_ae_deriv := ae_hasDerivAt_intervalIntegral_zero ht.le hV_int
    (fun s hs ↦ by
      change (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) s = 0 + ∫ τ in (0 : ℝ)..s, v τ
      rw [zero_add, ← primitive_apply, hV_zero s hs])
  have h_ioo_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 t), v τ = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h_ae_deriv] with τ hτ_der hτ
    have hτ_uioc : τ ∈ uIoc 0 t := uIoc_of_le ht.le ▸ Ioo_subset_Ioc_self hτ
    have h1 : HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) 0 τ :=
      hasDerivAt_const τ 0
    exact (h1.unique (hτ_der hτ_uioc)).symm
  have hμ : volume.restrict (Ioo 0 t) = volume.restrict (Icc 0 t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  exact hμ ▸ h_ioo_ae

/-- **Rigidity corollary**: if `t ∈ (0, t_*]` and `v` is an admissible
variation satisfying `centeredEndpoint A t v = 0`, then `v = 0` almost everywhere on `[0, t]`. -/
theorem rigidity_corollary (A : AdaptedNormalization X q₀ u q lam c) (hc : 0 < c) :
    ∃ t_star ∈ Ioc (0 : ℝ) A.t₀,
      ∀ t ∈ Ioc (0 : ℝ) t_star, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
        IsAdmissibleVariation t v → centeredEndpoint A t v = 0 →
          v =ᵐ[volume.restrict (Icc 0 t)] 0 := by
  obtain ⟨t_star, ht_star, η, hη, C₄, _, hsep⟩ := separation_theorem A hc
  refine ⟨t_star, ht_star, fun t ht v hv hend ↦ ?_⟩
  have hbound := (hsep t ht v hv).2
  rw [hend, norm_zero, mul_zero, sq, mul_zero, mul_zero, add_zero] at hbound
  have hH_le : hNormSq t (primitive v) ≤ 0 := by nlinarith
  have hH_eq : hNormSq t (primitive v) = 0 :=
    le_antisymm hH_le (hNormSq_nonneg ht.1.le (primitive v))
  exact eq_zero_ae_of_hNormSq_eq_zero ht.1 ((isAdmissibleVariation_iff t v).mp hv).1 hH_eq

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma isControlledCurve_restrict_right {X : Fin d → (x : M) → TangentSpace I x}
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {t₁ t₂ : ℝ} {γ : ℝ → M}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hγ : IsControlledCurve X q₀ u 0 t₂ γ) :
    IsControlledCurve X q₀ u 0 t₁ γ := by
  rcases (isControlledCurve_iff X q₀ u 0 t₂ γ).mp hγ with ⟨_, hu, hγ0, hγc, heq⟩
  refine (isControlledCurve_iff X q₀ u 0 t₁ γ).mpr ⟨ht₁, ?_, hγ0, ?_, ?_⟩
  · exact hu.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht₁₂) le_rfl)
  · exact hγc.mono (Icc_subset_Icc_right ht₁₂)
  · exact fun f hf s hs ↦ heq f hf s ⟨hs.1, hs.2.trans ht₁₂⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma isControlledCurve_of_field_eqOn {X₁ X₂ : Fin d → (x : M) → TangentSpace I x}
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} {γ : ℝ → M}
    (hγ : IsControlledCurve X₁ q₀ u 0 t γ)
    (heq_field : ∀ i : Fin d, ∀ τ ∈ Icc 0 t, X₁ i (γ τ) = X₂ i (γ τ)) :
    IsControlledCurve X₂ q₀ u 0 t γ := by
  rcases (isControlledCurve_iff X₁ q₀ u 0 t γ).mp hγ with ⟨ht, hu, hγ0, hγc, heq⟩
  refine (isControlledCurve_iff X₂ q₀ u 0 t γ).mpr ⟨ht, hu, hγ0, hγc, fun f hf s hs ↦ ?_⟩
  rw [heq f hf s hs]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ_icc : τ ∈ Icc 0 t :=
    ⟨(uIcc_of_le hs.1 ▸ hτ).1, (uIcc_of_le hs.1 ▸ hτ).2.trans hs.2⟩
  congr 1
  simp only [controlField_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [heq_field i τ hτ_icc]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma isControlledCurve_congr_ae {X : Fin d → (x : M) → TangentSpace I x}
    {q₀ : M} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} {γ : ℝ → M}
    (hγ : IsControlledCurve X q₀ u₁ 0 t γ) (hu₂ : MemLp u₂ 2 (volume.restrict (Icc 0 t)))
    (hae : u₁ =ᵐ[volume.restrict (Icc 0 t)] u₂) :
    IsControlledCurve X q₀ u₂ 0 t γ := by
  rcases (isControlledCurve_iff X q₀ u₁ 0 t γ).mp hγ with ⟨ht, _, hγ0, hγc, heq⟩
  refine (isControlledCurve_iff X q₀ u₂ 0 t γ).mpr ⟨ht, hu₂, hγ0, hγc, fun f hf s hs ↦ ?_⟩
  rw [heq f hf s hs]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hae' : ∀ᵐ τ ∂volume.restrict (Ioc 0 s), u₁ τ = u₂ τ :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae'] with τ hτ hτ_mem
  rw [uIoc_of_le hs.1] at hτ_mem
  rw [hτ hτ_mem]

omit [CompleteSpace E] [T2Space M] in
private lemma integrableOn_chart_sum {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) {q₀ : M} {t : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw : MemLp w 2 (volume.restrict (Icc 0 t)))
    {γ : ℝ → M} (hγc : ContinuousOn γ (Icc 0 t))
    (hγ_src : ∀ τ ∈ Icc 0 t, γ τ ∈ (extChartAt I q₀).source) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d,
      w τ i • chartFieldCoord I q₀ (X i) (adaptedBaseChart I q₀ (γ τ))) (Icc 0 t) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hwi := integrableOn_coord (hw.integrable one_le_two) i
  have hVi : ContinuousOn
      (fun τ ↦ chartFieldCoord I q₀ (X i) (adaptedBaseChart I q₀ (γ τ))) (Icc 0 t) := by
    have hκ : ContinuousOn (adaptedBaseChart I q₀ ∘ γ) (Icc 0 t) :=
      ((modelChartEquiv E).continuous.comp_continuousOn
        ((continuousOn_extChartAt q₀).comp hγc hγ_src)).congr fun τ _ ↦
        adaptedBaseChart_apply I q₀ (γ τ)
    have hsub : MapsTo (adaptedBaseChart I q₀ ∘ γ) (Icc 0 t)
        ((modelChartEquiv E).symm ⁻¹' (extChartAt I q₀).target) := fun τ hτ ↦ by
      simp only [mem_preimage, Function.comp_apply, adaptedBaseChart_apply,
        ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I q₀).map_source (hγ_src τ hτ)
    exact ((contDiffOn_chartFieldCoord (hX i) q₀).continuousOn.comp hκ hsub).congr
      fun _ _ ↦ rfl
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hVi
  refine (hwi.norm.mul_const (max B 0)).mono'
    (hwi.aestronglyMeasurable.smul (hVi.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact (norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))

private lemma ae_eq_of_isControlledCurve_adapted (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hw₁ : IsControlledCurve A.Y q₀ w₁ 0 t q)
    (hw₂ : IsControlledCurve A.Y q₀ w₂ 0 t q) :
    w₁ =ᵐ[volume.restrict (Icc 0 t)] w₂ := by
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  have hsrc : ∀ τ ∈ Icc 0 t, q τ ∈ (extChartAt I q₀).source := fun τ hτ ↦
    A.hO_src (A.hO₁_sub (subset_closure (A.hq_O₁ τ ⟨hτ.1, hτ.2.trans ht.2⟩)))
  have h1 := adaptedBaseChart_controlledCurve_eq_add_integral A.hY_cd q₀ hw₁
    le_rfl ht.1.le le_rfl hsrc
  have h2 := adaptedBaseChart_controlledCurve_eq_add_integral A.hY_cd q₀ hw₂
    le_rfl ht.1.le le_rfl hsrc
  have hw₁_m := (isControlledCurve_iff A.Y q₀ w₁ 0 t q).mp hw₁ |>.2.1
  have hw₂_m := (isControlledCurve_iff A.Y q₀ w₂ 0 t q).mp hw₂ |>.2.1
  have hqc := (isControlledCurve_iff A.Y q₀ w₁ 0 t q).mp hw₁ |>.2.2.2.1
  let F : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun τ ↦
    ∑ i : Fin d, (w₁ τ i - w₂ τ i) • chartFieldCoord I q₀ (A.Y i) (adaptedBaseChart I q₀ (q τ))
  have hF_int : IntegrableOn F (Icc 0 t) := by
    have hi1 := integrableOn_chart_sum A.hY_cd hw₁_m hqc hsrc
    have hi2 := integrableOn_chart_sum A.hY_cd hw₂_m hqc hsrc
    exact (hi1.sub hi2).congr_fun (fun τ _ ↦ by
      simp only [F, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]) measurableSet_Icc
  have hF_zero_int : ∀ s ∈ Icc 0 t,
      (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0 + ∫ τ in (0 : ℝ)..s, F τ := by
    intro s hs
    have hs1 := h1 s hs
    have hs2 := h2 s hs
    have hi1_s : IntervalIntegrable (fun τ ↦ ∑ i : Fin d,
        w₁ τ i • chartFieldCoord I q₀ (A.Y i) (adaptedBaseChart I q₀ (q τ))) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((integrableOn_chart_sum A.hY_cd hw₁_m hqc hsrc).mono_set
          (Icc_subset_Icc_right hs.2))
    have hi2_s : IntervalIntegrable (fun τ ↦ ∑ i : Fin d,
        w₂ τ i • chartFieldCoord I q₀ (A.Y i) (adaptedBaseChart I q₀ (q τ))) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((integrableOn_chart_sum A.hY_cd hw₂_m hqc hsrc).mono_set
          (Icc_subset_Icc_right hs.2))
    have hdiff : ∫ τ in (0 : ℝ)..s, F τ =
        (∫ τ in (0 : ℝ)..s, ∑ i : Fin d,
          w₁ τ i • chartFieldCoord I q₀ (A.Y i) (adaptedBaseChart I q₀ (q τ))) -
        (∫ τ in (0 : ℝ)..s, ∑ i : Fin d,
          w₂ τ i • chartFieldCoord I q₀ (A.Y i) (adaptedBaseChart I q₀ (q τ))) := by
      rw [← intervalIntegral.integral_sub hi1_s hi2_s]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        simp only [F, sub_smul, Finset.sum_sub_distrib]
    rw [zero_add, hdiff]
    have heq_int : (∫ τ in (0 : ℝ)..s, ∑ i : Fin d,
          w₁ τ i • chartFieldCoord I q₀ (A.Y i) (adaptedBaseChart I q₀ (q τ))) =
        ∫ τ in (0 : ℝ)..s, ∑ i : Fin d,
          w₂ τ i • chartFieldCoord I q₀ (A.Y i) (adaptedBaseChart I q₀ (q τ)) :=
      add_left_cancel (hs1.symm.trans hs2)
    rw [heq_int, sub_self]
  have h_ae_der := ae_hasDerivAt_intervalIntegral_zero ht.1.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr hF_int) hF_zero_int
  have hF_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 t), F τ = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h_ae_der] with τ hτ_der hτ
    have hτ_uioc : τ ∈ uIoc 0 t := uIoc_of_le ht.1.le ▸ Ioo_subset_Ioc_self hτ
    have h_const : HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
        0 τ := hasDerivAt_const τ 0
    exact (h_const.unique (hτ_der hτ_uioc)).symm
  have hμ : volume.restrict (Ioo 0 t) = volume.restrict (Icc 0 t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hF_ae_icc : ∀ᵐ τ ∂volume.restrict (Icc 0 t), F τ = 0 := hμ ▸ hF_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hF_ae_icc] with τ hτ_zero hτ
  have hτ_t₀ : τ ∈ Icc 0 A.t₀ := ⟨hτ.1, hτ.2.trans ht.2⟩
  ext k
  have hk := congrArg (A.coframeChart τ k) (hτ_zero hτ)
  rw [map_sum, map_zero] at hk
  simp only [map_smul, smul_eq_mul, A.hcoframe_dual τ hτ_t₀ k] at hk
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
  exact sub_eq_zero.mp hk

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma isControlledCurve_of_curve_eqOn {X : Fin d → (x : M) → TangentSpace I x}
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} {γ₁ γ₂ : ℝ → M}
    (hγ₁ : IsControlledCurve X q₀ u 0 t γ₁)
    (heq_curve : ∀ τ ∈ Icc 0 t, γ₁ τ = γ₂ τ) :
    IsControlledCurve X q₀ u 0 t γ₂ := by
  rcases (isControlledCurve_iff X q₀ u 0 t γ₁).mp hγ₁ with ⟨ht, hu, hγ0, hγc, heq⟩
  refine (isControlledCurve_iff X q₀ u 0 t γ₂).mpr ⟨ht, hu, ?_, ?_, fun f hf s hs ↦ ?_⟩
  · rw [← heq_curve 0 (left_mem_Icc.mpr ht), hγ0]
  · exact hγc.congr (fun τ hτ ↦ (heq_curve τ hτ).symm)
  · rw [← heq_curve s hs, heq f hf s hs]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_icc : τ ∈ Icc 0 t :=
      ⟨(uIcc_of_le hs.1 ▸ hτ).1, (uIcc_of_le hs.1 ▸ hτ).2.trans hs.2⟩
    rw [heq_curve τ hτ_icc]

private lemma minimality_from_adapted (A : AdaptedNormalization X q₀ u q lam c)
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (hc : 0 < c)
    (hū_ae1 : continuousControl X u lam c =ᵐ[volume.restrict (Icc 0 1)] u) :
    ∃ t_star ∈ Ioc (0 : ℝ) A.t₀,
      (∀ t ∈ Ioc (0 : ℝ) t_star, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
        IsAdmissibleVariation t v → centeredEndpoint A t v = 0 →
          v =ᵐ[volume.restrict (Icc 0 t)] 0) ∧
      (∀ t ∈ Ioc (0 : ℝ) t_star, ∀ (u_tilde : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → M),
        IsControlledCurve X q₀ u_tilde 0 t γ → γ t = q t →
        controlLength t u_tilde ≤ t →
          controlLength t u_tilde = t ∧
          (∃ φ : ℝ → ℝ, MonotoneOn φ (Icc 0 t) ∧
            AbsolutelyContinuousOnInterval φ 0 t ∧
            SurjOn φ (Icc 0 t) (Icc 0 t) ∧ φ 0 = 0 ∧ φ t = t ∧
            ∀ τ ∈ Icc 0 t, γ τ = q (φ τ)) ∧
          ((∃ c_spd : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖u_tilde τ‖ = c_spd) →
            (∀ τ ∈ Icc 0 t, γ τ = q τ) ∧
            u_tilde =ᵐ[volume.restrict (Icc 0 t)] u)) := by
  obtain ⟨t_rig, ht_rig, hrig⟩ := rigidity_corollary A hc
  obtain ⟨ρ, hρ_pos, hloc⟩ := controlledCurve_mem_open_of_short_length hX q₀ A.hO₁_open A.hq₀_mem
  set t_star : ℝ := min t_rig ρ
  have ht_star_mem : t_star ∈ Ioc (0 : ℝ) A.t₀ :=
    ⟨lt_min ht_rig.1 hρ_pos, (min_le_left t_rig ρ).trans ht_rig.2⟩
  refine ⟨t_star, ht_star_mem,
    fun t ht v hv hend ↦ hrig t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ v hv hend,
    fun t ht u_tilde γ hγ hγt hlen ↦ ?_⟩
  have ht_rig_mem : t ∈ Ioc (0 : ℝ) t_rig := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have ht_ρ_mem : t ∈ Ioc (0 : ℝ) ρ := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have ht_t₀ : t ∈ Ioc (0 : ℝ) A.t₀ := ⟨ht.1, ht_rig_mem.2.trans ht_rig.2⟩
  have hγ_O₁ : ∀ τ ∈ Icc 0 t, γ τ ∈ A.O₁ := hloc t ht_ρ_mem u_tilde γ hγ hlen
  have hγ_O : ∀ τ ∈ Icc 0 t, γ τ ∈ A.O := fun τ hτ ↦ A.hO₁_sub (subset_closure (hγ_O₁ τ hτ))
  let u'_tilde : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun τ ↦ WithLp.toLp 2 ((A.R (γ τ))ᵀ *ᵥ (u_tilde τ).ofLp)
  have hu'_len : controlLength t u'_tilde = controlLength t u_tilde :=
    controlLength_frameChange A.hR_orth ht.1.le hγ_O u_tilde
  have hγ_fc : IsControlledCurve (frameChangeField X A.R) q₀ u'_tilde 0 t γ :=
    (isControlledCurve_frameChange A.hR_cd A.hR_orth hγ_O).mp hγ
  have hγ_Y : IsControlledCurve A.Y q₀ u'_tilde 0 t γ :=
    isControlledCurve_of_field_eqOn hγ_fc fun i τ hτ ↦ (A.hY_eq i (γ τ) (hγ_O τ hτ)).symm
  have hu'_mem : MemLp u'_tilde 2 (volume.restrict (Icc 0 t)) :=
    ((isControlledCurve_iff A.Y q₀ u'_tilde 0 t γ).mp hγ_Y).2.1
  have hq_res : IsControlledCurve A.Y q₀ (fun _ ↦ e1Vec d) 0 t q :=
    isControlledCurve_restrict_right ht.1.le ht_t₀.2 A.hq_ctrl
  have hlen_pos : 0 < controlLength t u_tilde := by
    by_contra hnot
    have hL0 : ∫ τ in (0 : ℝ)..t, ‖u'_tilde τ‖ = 0 := by
      rw [← controlLength_apply, hu'_len]
      exact le_antisymm (le_of_not_gt hnot) (controlLength_nonneg ht.1.le u_tilde)
    have h_int_norm : IntervalIntegrable (fun τ ↦ ‖u'_tilde τ‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
        (hu'_mem.integrable one_le_two).norm
    have h_norm_ae_ioc : (fun τ ↦ ‖u'_tilde τ‖) =ᵐ[volume.restrict (Ioc 0 t)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ht.1.le
        (Eventually.of_forall fun _ ↦ norm_nonneg _) h_int_norm).mp hL0
    have hμ_oc : volume.restrict (Ioc 0 t) = volume.restrict (Icc 0 t) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc
    have h_norm_ae_icc : ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖u'_tilde τ‖ = 0 :=
      hμ_oc ▸ h_norm_ae_ioc
    let v0 : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ u'_tilde τ - e1Vec d
    have hv0_adm : IsAdmissibleVariation t v0 := by
      rw [isAdmissibleVariation_iff]
      refine ⟨hu'_mem.sub (memLp_const _), ?_⟩
      filter_upwards [h_norm_ae_icc] with τ hτ
      have hadd : e1Vec d + v0 τ = u'_tilde τ := by simp [v0]
      rw [hadd, hτ]
      exact zero_le_one
    have hv0_end : centeredEndpoint A t v0 = 0 := by
      have hY_eq : IsControlledCurve A.Y q₀ (fun τ ↦ e1Vec d + v0 τ) 0 t γ := by
        simpa only [v0, add_sub_cancel] using hγ_Y
      rw [centeredEndpoint_apply, endpointMap_eq_of_isControlledCurve A.hY_cd hY_eq, hγt, sub_self]
    have hv0_zero := hrig t ht_rig_mem v0 hv0_adm hv0_end
    have hu'_ae : u'_tilde =ᵐ[volume.restrict (Icc 0 t)] fun _ ↦ e1Vec d := by
      filter_upwards [hv0_zero] with τ hτ
      exact sub_eq_zero.mp hτ
    have h_int_e1 : controlLength t u'_tilde = t := by
      rw [controlLength_apply]
      have hae_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), ‖u'_tilde τ‖ = 1 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hu'_ae] with τ hτ
        rw [hτ, norm_e1Vec A.hd_pos]
      have heq : (∫ τ in (0 : ℝ)..t, ‖u'_tilde τ‖) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_ioc] with τ hτ hmem
          rw [uIoc_of_le ht.1.le] at hmem
          exact hτ hmem)
      rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    linarith [ht.1, hL0, controlLength_apply t u'_tilde ▸ h_int_e1]
  have hu'_pos : 0 < controlLength t u'_tilde := hu'_len.symm ▸ hlen_pos
  obtain ⟨hconst, _, hηt, hη_ctrl, hu_φ_spd, hu_φ_len⟩ :=
    constant_speed_reparametrization A.hd_pos ht.1 hγ_Y hu'_pos
  let φ := timeReparam t u'_tilde
  let φ_inv := timeReparamInv t u'_tilde
  let η := γ ∘ φ_inv
  let u_φ := reparamControl t u'_tilde hu'_mem
  let v : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ u_φ τ - e1Vec d
  have hu_φ_mem : MemLp u_φ 2 (volume.restrict (Icc 0 t)) :=
    ((isControlledCurve_iff A.Y q₀ u_φ 0 t η).mp hη_ctrl).2.1
  have hv_adm : IsAdmissibleVariation t v := by
    rw [isAdmissibleVariation_iff]
    refine ⟨hu_φ_mem.sub (memLp_const _), Eventually.of_forall fun τ ↦ ?_⟩
    have hadd : e1Vec d + v τ = u_φ τ := by simp [v]
    rw [hadd, hu_φ_spd τ]
    exact (div_le_one ht.1).mpr (hu'_len.symm ▸ hlen)
  have hv_end : centeredEndpoint A t v = 0 := by
    have hη_v : IsControlledCurve A.Y q₀ (fun τ ↦ e1Vec d + v τ) 0 t η := by
      simpa only [v, add_sub_cancel] using hη_ctrl
    rw [centeredEndpoint_apply, endpointMap_eq_of_isControlledCurve A.hY_cd hη_v]
    dsimp only [η, φ_inv]
    rw [hηt, hγt, sub_self]
  have hv_zero := hrig t ht_rig_mem v hv_adm hv_end
  have hu_φ_ae : u_φ =ᵐ[volume.restrict (Icc 0 t)] fun _ ↦ e1Vec d := by
    filter_upwards [hv_zero] with τ hτ
    exact sub_eq_zero.mp hτ
  have hlen_t : controlLength t u_tilde = t := by
    have hae_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), ‖u_φ τ‖ = 1 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hu_φ_ae] with τ hτ
      rw [hτ, norm_e1Vec A.hd_pos]
    have h_eq_t : controlLength t u_φ = t := by
      rw [controlLength_apply]
      have heq : (∫ τ in (0 : ℝ)..t, ‖u_φ τ‖) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_ioc] with τ hτ hmem
          rw [uIoc_of_le ht.1.le] at hmem
          exact hτ hmem)
      rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [← hu'_len, ← hu_φ_len, h_eq_t]
  have hη_e1 : IsControlledCurve A.Y q₀ (fun _ ↦ e1Vec d) 0 t η :=
    isControlledCurve_congr_ae hη_ctrl (memLp_const _) hu_φ_ae
  have hη_eq_q : ∀ s ∈ Icc 0 t, η s = q s :=
    fun s hs ↦ controlledCurve_eqOn A.hY_cd hη_e1 hq_res hs
  have hγ_reparam : ∀ τ ∈ Icc 0 t, γ τ = q (φ τ) := fun τ hτ ↦
    (hconst τ hτ).trans (hη_eq_q (φ τ) (mapsTo_timeReparam t u'_tilde hτ))
  refine ⟨hlen_t, ⟨φ, monotoneOn_timeReparam t u'_tilde,
    absolutelyContinuousOnInterval_timeReparam t u'_tilde, surjOn_timeReparam t u'_tilde,
    timeReparam_zero t u'_tilde, timeReparam_self t u'_tilde, hγ_reparam⟩, ?_⟩
  rintro ⟨c_spd, hspd⟩
  have hspd' : ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖u'_tilde τ‖ = c_spd := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hspd] with τ hτ hnorm
    dsimp only [u'_tilde]
    rw [norm_frameChangeControl_eq (A.hR_orth (γ τ) (hγ_O τ hτ)), hnorm]
  have hφ_id := timeReparam_eq_id_of_const_speed ht.1 hu'_pos hu'_mem ⟨c_spd, hspd'⟩
  have hγ_eq_q : ∀ τ ∈ Icc 0 t, γ τ = q τ := fun τ hτ ↦
    (hγ_reparam τ hτ).trans (congrArg q (hφ_id.2.1 τ hτ))
  have hq_u' : IsControlledCurve A.Y q₀ u'_tilde 0 t q :=
    isControlledCurve_of_curve_eqOn hγ_Y hγ_eq_q
  have hu'_e1 : u'_tilde =ᵐ[volume.restrict (Icc 0 t)] fun _ ↦ e1Vec d :=
    ae_eq_of_isControlledCurve_adapted A ht_t₀ hq_u' hq_res
  have ht_le_one : t ≤ 1 := ht_t₀.2.trans A.ht₀_le
  have hū_ae : continuousControl X u lam c =ᵐ[volume.restrict (Icc 0 t)] u :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht_le_one) hū_ae1
  refine ⟨hγ_eq_q, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  have hu'_ae' := (ae_restrict_iff' measurableSet_Icc).mp hu'_e1
  have hū_ae' := (ae_restrict_iff' measurableSet_Icc).mp hū_ae
  filter_upwards [hu'_ae', hū_ae'] with τ h1 h2 hτ
  have hτ_t₀ : τ ∈ Icc 0 A.t₀ := ⟨hτ.1, hτ.2.trans ht_t₀.2⟩
  have hmul_id : A.R (q τ) *ᵥ (u'_tilde τ).ofLp = (u_tilde τ).ofLp := by
    dsimp only [u'_tilde]
    rw [hγ_eq_q τ hτ, Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp (A.hR_orth (q τ)
        (A.hO₁_sub (subset_closure (A.hq_O₁ τ hτ_t₀)))),
      Matrix.one_mulVec]
  have h1' := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (A.R (q τ) *ᵥ w.ofLp))
    (h1 hτ)
  dsimp only at h1'
  rw [hmul_id, WithLp.toLp_ofLp, A.hRu τ hτ_t₀, h2 hτ] at h1'
  exact h1'

/-- **Short-time length minimality up to reparametrization**:
along a strong-Legendre abnormal extremal `(q, λ)` with linearly independent `X_i(q₀)`, there
exists `t_* ∈ (0, 1]` such that for every `t ∈ (0, t_*]`, `q|_{[0, t]}` minimizes length among
all admissible controlled curves joining `q₀` to `q(t)`, up to a nondecreasing absolutely
continuous reparametrization of `[0, t]`; moreover, if the competing control has constant speed,
it agrees with `u` almost everywhere on `[0, t]`. -/
theorem short_time_minimality
    (hd : 2 ≤ d) (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (hX_indep : LinearIndependent ℝ (fun i ↦ X i q₀))
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAbnormalLift X q u lam) (hgoh : SatisfiesGoh X q lam)
    (hLeg : SatisfiesStrongLegendre X u lam c) :
    ∃ t_star ∈ Ioc (0 : ℝ) 1,
      ∀ t ∈ Ioc (0 : ℝ) t_star, ∀ (u_tilde : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → M),
        IsControlledCurve X q₀ u_tilde 0 t γ → γ t = q t →
        controlLength t u_tilde ≤ t →
          controlLength t u_tilde = t ∧
          (∃ φ : ℝ → ℝ, MonotoneOn φ (Icc 0 t) ∧
            AbsolutelyContinuousOnInterval φ 0 t ∧
            SurjOn φ (Icc 0 t) (Icc 0 t) ∧ φ 0 = 0 ∧ φ t = t ∧
            ∀ τ ∈ Icc 0 t, γ τ = q (φ τ)) ∧
          ((∃ c_spd : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖u_tilde τ‖ = c_spd) →
            (∀ τ ∈ Icc 0 t, γ τ = q τ) ∧
            u_tilde =ᵐ[volume.restrict (Icc 0 t)] u) := by
  obtain ⟨A⟩ := exists_adaptedFrame hd hX hX_indep hq hu hlam hgoh hLeg
  have hū_ae1 :=
    continuousControl_ae_eq hd hX hu ((isAbnormalLift_def X q u lam).mp hlam).1 hgoh hLeg
  obtain ⟨t_star, ht_star, -, hmin⟩ :=
    minimality_from_adapted A hX ((satisfiesStrongLegendre_def X u lam c).mp hLeg).1 hū_ae1
  exact ⟨t_star, ⟨ht_star.1, ht_star.2.trans A.ht₀_le⟩, hmin⟩

/-- **Theorem C (Rigidity and short-time minimality)**: combined statement of endpoint rigidity
and short-time local length minimality up to reparametrization under the standing hypotheses of
Theorems A and B. -/
theorem theoremC_minimality
    (hd : 2 ≤ d) (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (hX_indep : LinearIndependent ℝ (fun i ↦ X i q₀))
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAbnormalLift X q u lam) (hgoh : SatisfiesGoh X q lam)
    (hLeg : SatisfiesStrongLegendre X u lam c) :
    ∃ A : AdaptedNormalization X q₀ u q lam c,
      ∃ t_star ∈ Ioc (0 : ℝ) A.t₀,
        (∀ t ∈ Ioc (0 : ℝ) t_star, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
          IsAdmissibleVariation t v → centeredEndpoint A t v = 0 →
            v =ᵐ[volume.restrict (Icc 0 t)] 0) ∧
        (∀ t ∈ Ioc (0 : ℝ) t_star, ∀ (u_tilde : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → M),
          IsControlledCurve X q₀ u_tilde 0 t γ → γ t = q t →
          controlLength t u_tilde ≤ t →
            controlLength t u_tilde = t ∧
            (∃ φ : ℝ → ℝ, MonotoneOn φ (Icc 0 t) ∧
              AbsolutelyContinuousOnInterval φ 0 t ∧
              SurjOn φ (Icc 0 t) (Icc 0 t) ∧ φ 0 = 0 ∧ φ t = t ∧
              ∀ τ ∈ Icc 0 t, γ τ = q (φ τ)) ∧
            ((∃ c_spd : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖u_tilde τ‖ = c_spd) →
              (∀ τ ∈ Icc 0 t, γ τ = q τ) ∧
              u_tilde =ᵐ[volume.restrict (Icc 0 t)] u)) := by
  obtain ⟨A⟩ := exists_adaptedFrame hd hX hX_indep hq hu hlam hgoh hLeg
  have hū_ae1 :=
    continuousControl_ae_eq hd hX hu ((isAbnormalLift_def X q u lam).mp hlam).1 hgoh hLeg
  exact ⟨A, minimality_from_adapted A hX ((satisfiesStrongLegendre_def X u lam c).mp hLeg).1 hū_ae1⟩

end RigidityAndMinimality

end
end Papers.arxiv_2610_10813
