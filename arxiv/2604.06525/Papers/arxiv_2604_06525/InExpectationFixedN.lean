module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.FixedNPrep

/-!
# In-Expectation Convergence Guarantees for Fixed Horizon (Theorem 1 & Corollary 1)

Formalizes Section 4.2.1 of `arXiv:2604.06525` (`\label{eqn:intermedia-noise-e_k'}`,
`\label{cor:main-fixed-T-const}`, `\label{remark:weak-guarantee}`), importing the conditional-moment
and Lemma 6 (`\label{prop:exp}`) foundations from `ConditionalMoments`. All intermediate product,
martingale, fluctuation, iterate, and reduced-gradient integrability facts are derived internally
via monotone truncation and trajectory domination rather than assumed as theorem hypotheses.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_06525

/-! ### 1. Fixed-horizon stepsize and integration helpers -/


section FixedNConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration ℕ mΩ} {X : Set E} {f h : E → ℝ} {gradF : E → E}
variable {x y z g gBarCurr gBarPrev : ℕ → Ω → E}
variable {tRem Ltilde Lpop barL η v a σ δ : ℕ → Ω → ℝ} {m n : ℕ → Ω → ℕ}
variable {x₀ xStar s₀ : E} {β η₁ tildeD v₀ : ℝ} {N : ℕ}
variable (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
variable (hf_conv : ConvexOn ℝ X f) (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
variable (hgradF : ∀ x ∈ X, HasGradientAt f (gradF x) x)
variable (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
variable (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) x₀)
variable (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (htildeD : 0 < tildeD)
variable (hv₀ : 0 < v₀) (hx0_mem : x₀ ∈ X) (hx0_eq : ∀ ω, x 0 ω = x₀)
variable (hy0 : ∀ ω, y 0 ω = x₀) (hy1 : ∀ ω, y 1 ω = x₀)
variable (hz_rec : ∀ k ∈ Icc 1 (N + 1), ∀ ω,
    z k ω = anchoredProxStep X h (y (k - 1) ω) x₀ (g k ω) (η k ω) 0)
variable (hx_rec : ∀ k ∈ Icc 1 N, ∀ ω,
    x k ω = (((k : ℝ) / 2) / (1 + (k : ℝ) / 2)) • x (k - 1) ω + (1 / (1 + (k : ℝ) / 2)) • z k ω)
variable (hy_rec : ∀ k ∈ Icc 2 (N + 1), ∀ ω, y k ω = (1 - β) • y (k - 1) ω + β • z k ω)
variable (ht_nn : ∀ j ∈ Icc 1 N, ∀ ω, 0 ≤ tRem j ω)
variable (ht_zero : ∀ j ∈ Icc 1 N, ∀ ω, tRem j ω = 0 → gBarCurr j ω - gBarPrev j ω = 0)
variable (hLtilde : ∀ j ∈ Icc 1 N, ∀ ω, Ltilde j ω * ‖x j ω - x (j - 1) ω‖ ^ 2 = 2 * tRem j ω)
variable (hLpop : ∀ j ∈ Icc 1 N, ∀ ω, Lpop j ω * ‖x j ω - x (j - 1) ω‖ ^ 2 =
    2 * (f (x (j - 1) ω) - f (x j ω) - ⟪gradF (x j ω), x (j - 1) ω - x j ω⟫))
variable (hbarL_eq : ∀ j ∈ Icc 1 N, ∀ ω,
    barL j ω = empLocalSmooth (gBarCurr j ω - gBarPrev j ω) (tRem j ω))
variable (hη_eq : ∀ k ∈ Icc 1 (N + 1), ∀ ω, η k ω = stepsizeFixedN β η₁ (fun j ↦ barL j ω) k)
variable (hv_zero : ∀ ω, v 0 ω = v₀) (hv_nn : ∀ j ∈ Icc 1 N, ∀ ω, 0 ≤ v j ω)
variable (ha_eq : ∀ k ≤ N + 1, ∀ ω, a k ω = aSeq ctildeFixedN β (fun i ↦ v i ω) k)
variable (hm_pos : ∀ k ∈ Icc 1 (N + 1), ∀ ω, 1 ≤ m k ω) (hn_pos : ∀ j ∈ Icc 1 N, ∀ ω, 1 ≤ n j ω)
variable (hm_ge : ∀ k ∈ Icc 1 (N + 1), ∀ ω,
    ((N : ℝ) + 2) * η k ω ^ 2 * cFixedN * σ (k - 1) ω ^ 2 / (β ^ 2 * tildeD ^ 2) ≤ (m k ω : ℝ))
variable (hn_ge_var : ∀ j ∈ Icc 1 N, ∀ ω,
    ((N : ℝ) + 2) * η j ω ^ 2 * cFixedN * (σ (j - 1) ω ^ 2 + δ j ω ^ 2) / (β ^ 2 * tildeD ^ 2) ≤
      (n j ω : ℝ))
variable (hn_ge_a : ∀ j ∈ Icc 1 N, ∀ ω,
    ctildeFixedN * ((N : ℝ) + 2) * η j ω ^ 2 * vMax (fun i ↦ v i ω) (j - 1) / β ^ 3 ≤ (n j ω : ℝ))
variable (hbarL_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fFull ℱ j] (barL j))
variable (hv_meas : ∀ j ∈ Icc 1 (N + 1), StronglyMeasurable[fStep1 ℱ j] (v j))
variable (hz_meas : ∀ j ∈ Icc 1 (N + 1), StronglyMeasurable[fStep1 ℱ j] (z j))
variable (hσ_meas : ∀ j ≤ N, StronglyMeasurable[fFull ℱ j] (σ j))
variable (hδ_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fStep1 ℱ j] (δ j))
variable (hm_meas : ∀ k ∈ Icc 1 (N + 1), Measurable[fFull ℱ (k - 1)] (m k))
variable (hn_meas : ∀ j ∈ Icc 1 N, Measurable[fStep1 ℱ j] (n j))
variable (hg_ce : ∀ k ∈ Icc 1 (N + 1), μ[g k | fFull ℱ (k - 1)] =ᵐ[μ] fun ω ↦ gradF (x (k - 1) ω))
variable (hg_var : ∀ k ∈ Icc 1 (N + 1),
    μ[fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 | fFull ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ σ (k - 1) ω ^ 2 / (m k ω : ℝ))
variable (hgBarCurr_var : ∀ j ∈ Icc 1 N,
    μ[fun ω ↦ ‖gBarCurr j ω - gradF (x j ω)‖ ^ 2 | fStep1 ℱ j] ≤ᵐ[μ]
      fun ω ↦ δ j ω ^ 2 / (n j ω : ℝ))
variable (hgBarPrev_var : ∀ j ∈ Icc 1 N,
    μ[fun ω ↦ ‖gBarPrev j ω - gradF (x (j - 1) ω)‖ ^ 2 | fStep1 ℱ j] ≤ᵐ[μ]
      fun ω ↦ σ (j - 1) ω ^ 2 / (n j ω : ℝ))
variable (hL_var : ∀ j ∈ Icc 1 N,
    μ[fun ω ↦ (Ltilde j ω - Lpop j ω) ^ 2 | fStep1 ℱ j] ≤ᵐ[μ] fun ω ↦ v j ω / (n j ω : ℝ))
variable (hg_int : ∀ k ∈ Icc 1 (N + 1), Integrable (g k) μ)
variable (hd1_int : ∀ k ∈ Icc 1 (N + 1), Integrable (fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ)
variable (hd3_int : ∀ j ∈ Icc 1 N, Integrable (fun ω ↦ ‖gBarCurr j ω - gradF (x j ω)‖ ^ 2) μ)
variable (hd4_int : ∀ j ∈ Icc 1 N, Integrable (fun ω ↦ ‖gBarPrev j ω - gradF (x (j - 1) ω)‖ ^ 2) μ)
variable (hL_int : ∀ j ∈ Icc 1 N, Integrable (fun ω ↦ (Ltilde j ω - Lpop j ω) ^ 2) μ)


include hX_ne hX_closed hX_conv hf_conv hh_conv hh_lsc hgradF hxStar hs₀ hN hβ0 hβ hη₁ htildeD
  hv₀ hx0_mem hx0_eq hy0 hy1 hz_rec hx_rec hy_rec ht_nn ht_zero hLtilde hLpop hbarL_eq hη_eq
  hv_zero hv_nn ha_eq hm_pos hn_pos hm_ge hn_ge_var hn_ge_a hbarL_meas hv_meas hz_meas hσ_meas
  hδ_meas hm_meas hn_meas hg_ce hg_var hgBarCurr_var hgBarPrev_var hL_var hg_int hd1_int
  hd3_int hd4_int hL_int

/-- Core fixed-horizon induction proving integrability and expectation bounds for `y`, `z`, `x`,
`Ψ (x N) - Ψ xStar`, and the true reduced gradient. -/
private theorem theorem_fixedN_master_aux :
    let a₀ := ctildeFixedN / β * v₀
    let D0Sq := D0SqFixedN η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let Ψ := compositeObj f h
    (∀ K ≤ N, ∫ ω, ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω ∂μ ≤ D0Sq / a₀) ∧
    (∀ K ∈ Finset.Icc 1 N, ∫ ω, ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀)) ∧
    (∀ K ≤ N, ∫ ω, ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀)) ∧
    Integrable (fun ω ↦
      η (N + 1) ω * β * ((N : ℝ) / 2 + 1) * (Ψ (x N ω) - Ψ xStar) / a (N + 1) ω) μ ∧
    Integrable (fun ω ↦ ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω)) μ ∧
    (∀ k ∈ Finset.Icc 3 (N + 1), Integrable (fun ω ↦
      η k ω ^ 2 * ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 /
        a (k - 1) ω) μ) ∧
    (∫ ω, η (N + 1) ω * β * ((N : ℝ) / 2 + 1) * (Ψ (x N ω) - Ψ xStar) / a (N + 1) ω ∂μ +
      ∫ ω, ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω) ∂μ +
      (3 / 8) * β ^ 2 * ∑ k ∈ Finset.Icc 3 (N + 1),
        ∫ ω, η k ω ^ 2 *
          ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 /
            a (k - 1) ω ∂μ ≤
      D0Sq / (2 * a₀)) := by
  intro a₀ D0Sq Ψ
  have hβ1 : β < 1 := by linarith only [hβ]
  have hcF : (0 : ℝ) < cFixedN := by rw [cFixedN_def]; norm_num
  have hctF : (0 : ℝ) < ctildeFixedN := by rw [ctildeFixedN_def]; norm_num
  have ha₀ : 0 < a₀ := by positivity
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hD0_def : D0Sq = 36 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 + 18 * (‖xStar - x₀‖ ^ 2 + tildeD ^ 2) :=
    rfl
  have hD0_nn : 0 ≤ D0Sq := by rw [hD0_def]; positivity
  obtain ⟨ha0_eq, ha_mono, ha_pos, hη_pos, hη_meas, _, ha_meas, hx_meas, _, hx_mem⟩ :=
    fixedN_basic hX_ne hX_closed hX_conv hh_conv hh_lsc hβ0 hβ hη₁ hv₀ hx0_mem hx0_eq hz_rec hx_rec
      hη_eq hv_zero ha_eq hbarL_meas hv_meas hz_meas
  change ∀ ω, a 0 ω = a₀ at ha0_eq
  have ha_ge : ∀ j ≤ N + 1, ∀ ω, a₀ ≤ a j ω := fun j hj ω ↦
    (ha0_eq ω).symm ▸ ha_mono (Nat.zero_le j) hj ω
  have hy_meas := iterate_y_meas hy0 hy1 hy_rec hz_meas
  have hmain_step : ∀ k ∈ Icc 1 (N + 1),
      Integrable (fun ω ↦ η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ ∧
      ∫ ω, η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ∂μ ≤
        β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN) := fun k hk ↦
    fixedN_main_step_int_and_bound hβ0 htildeD (hη_meas k hk)
      (hσ_meas (k - 1) (by have := (mem_Icc.mp hk).2; omega))
      (hm_meas k hk) (hm_pos k hk) (hm_ge k hk) (hd1_int k hk) (hg_var k hk)
  obtain ⟨⟨hz1_i, hz1_le⟩, hz_pt, hx_pt⟩ :=
    fixedN_z1_and_iter_pt hX_ne hX_closed hX_conv hf_conv hh_conv hh_lsc hgradF hxStar hs₀ hN hβ0 hβ
      hη₁ htildeD hv₀ hx0_mem hx0_eq hy0 hz_rec hx_rec hy_rec hη_eq hv_zero ha_eq hm_pos hm_ge
      hbarL_meas hv_meas hz_meas hσ_meas hm_meas hg_ce hg_var hg_int hd1_int
  have hhorizon := fun K hK1 hKN hz_i hx_i hzB hxB ↦
    fixedN_horizon_bound hX_ne hX_closed hX_conv hf_conv hh_conv hh_lsc hgradF hxStar hs₀ hβ0 hβ
      hη₁ htildeD hv₀ hx0_mem hx0_eq hy0 hy1 hz_rec hx_rec hy_rec ht_nn ht_zero hLtilde hLpop
      hbarL_eq hη_eq hv_zero hv_nn ha_eq hm_pos hn_pos hm_ge hn_ge_var hn_ge_a hbarL_meas hv_meas
      hz_meas hσ_meas hδ_meas hm_meas hn_meas hg_ce hg_var hgBarCurr_var hgBarPrev_var hL_var
      hg_int hd1_int hd3_int hd4_int hL_int K hK1 hKN hz_i hx_i hzB hxB
  have hind : ∀ K ≤ N,
      (Integrable (fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω) μ ∧
        ∫ ω, ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω ∂μ ≤ D0Sq / a₀) ∧
      (1 ≤ K → Integrable (fun ω ↦ ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω) μ ∧
        ∫ ω, ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀)) ∧
      (Integrable (fun ω ↦ ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω) μ ∧
        ∫ ω, ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀)) := by
    intro K; induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro hKN; rcases Nat.eq_zero_or_pos K with rfl | hKpos
      · have h0 : ‖xStar - x₀‖ ^ 2 / a₀ ≤ D0Sq / a₀ := div_le_div_of_nonneg_right (by
          rw [hD0_def]; linarith only [(by positivity : 0 ≤ 36 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2),
            (by positivity : 0 ≤ 18 * tildeD ^ 2), sq_nonneg ‖xStar - x₀‖]) ha₀.le
        have h4 : D0Sq / a₀ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
          rw [div_le_div_iff₀ ha₀ (by positivity)]
          linarith only [mul_le_mul_of_nonneg_right (show β ^ 2 ≤ 4 by nlinarith only [hβ0, hβ])
            (mul_nonneg hD0_nn ha₀.le)]
        have hy0_eq : (fun ω ↦ ‖y 1 ω - xStar‖ ^ 2 / a 0 ω) = fun _ ↦ ‖x₀ - xStar‖ ^ 2 / a₀ :=
          funext fun ω ↦ by rw [hy1 ω, ha0_eq ω]
        have hx0_eq' : (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2 / a (0 - 1) ω) =
            fun _ ↦ ‖x₀ - xStar‖ ^ 2 / a₀ := funext fun ω ↦ by simp [hx0_eq ω, ha0_eq ω]
        refine ⟨⟨hy0_eq ▸ integrable_const _, ?_⟩, fun h ↦ absurd h (by omega),
          ⟨hx0_eq' ▸ integrable_const _, ?_⟩⟩
        · simpa only [hy0_eq, norm_sub_rev x₀ xStar, integral_const, probReal_univ, one_smul]
        · simpa only [hx0_eq', norm_sub_rev x₀ xStar, integral_const, probReal_univ, one_smul]
            using h0.trans h4
      · have hK1 : 1 ≤ K := Nat.succ_le_of_lt hKpos
        have hzK : Integrable (fun ω ↦ ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω) μ ∧
            ∫ ω, ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
          rcases eq_or_lt_of_le hK1 with rfl | hK2
          · exact ⟨hz1_i, hz1_le⟩
          · have h1 := ih (K - 1) (by omega) (by omega)
            have h2 := ih (K - 2) (by omega) (by omega)
            have h1i : Integrable (fun ω ↦ ‖y K ω - xStar‖ ^ 2 / a (K - 1) ω) μ := by
              simpa only [show K - 1 + 1 = K by omega] using h1.1.1
            have h2i : Integrable (fun ω ↦ ‖y (K - 1) ω - xStar‖ ^ 2 / a (K - 2) ω) μ := by
              simpa only [show K - 2 + 1 = K - 1 by omega] using h2.1.1
            have hzKi : Integrable (fun ω ↦ ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω) μ :=
              ((integrable_add_fun h1i h2i).const_mul (2 / β ^ 2)).mono'
                (((((hz_meas K (mem_Icc.mpr ⟨hK1, by omega⟩)).sub stronglyMeasurable_const).norm.pow
                  2).div ((ha_meas (K - 1) (by omega)).mono (fStep1_mono ℱ (by omega)))).mono
                  (fStep1_le ℱ K)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
                    rw [norm_of_nonneg (div_nonneg (sq_nonneg _) (ha_pos (K - 1) (by omega) ω).le)]
                    exact hz_pt K (mem_Icc.mpr ⟨hK2, hKN⟩) ω)
            have hmono := integral_mono hzKi ((integrable_add_fun h1i h2i).const_mul (2 / β ^ 2))
              (hz_pt K (Finset.mem_Icc.mpr ⟨hK2, hKN⟩))
            rw [integral_const_mul, integral_add h1i h2i] at hmono
            have hb1 : ∫ ω, ‖y K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ D0Sq / a₀ := by
              simpa only [show K - 1 + 1 = K by omega] using h1.1.2
            have hb2 : ∫ ω, ‖y (K - 1) ω - xStar‖ ^ 2 / a (K - 2) ω ∂μ ≤ D0Sq / a₀ := by
              simpa only [show K - 2 + 1 = K - 1 by omega] using h2.1.2
            exact ⟨hzKi, hmono.trans ((mul_le_mul_of_nonneg_left (add_le_add hb1 hb2)
              (by positivity)).trans_eq (by ring))⟩
        have hxK : Integrable (fun ω ↦ ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω) μ ∧
            ∫ ω, ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
          have hp := ih (K - 1) (by omega) (by omega)
          have h1i : Integrable (fun ω ↦ ‖x (K - 1) ω - xStar‖ ^ 2 / a (K - 2) ω) μ := by
            simpa only [show K - 1 - 1 = K - 2 by omega] using hp.2.2.1
          have hxKi : Integrable (fun ω ↦ ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω) μ :=
            (integrable_add_fun (h1i.const_mul _) (hzK.1.const_mul _)).mono'
              (((((hx_meas K hKN).sub stronglyMeasurable_const).norm.pow 2).div
                ((ha_meas (K - 1) (by omega)).mono (fStep1_mono ℱ (by omega)))).mono
                (fStep1_le ℱ K)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
                  rw [norm_of_nonneg (div_nonneg (sq_nonneg _) (ha_pos (K - 1) (by omega) ω).le)]
                  exact hx_pt K (mem_Icc.mpr ⟨hK1, hKN⟩) ω)
          have hmono := integral_mono hxKi
            (integrable_add_fun (h1i.const_mul _) (hzK.1.const_mul _))
            (hx_pt K (Finset.mem_Icc.mpr ⟨hK1, hKN⟩))
          rw [integral_add (h1i.const_mul _) (hzK.1.const_mul _), integral_const_mul,
            integral_const_mul] at hmono
          have hb1 : ∫ ω, ‖x (K - 1) ω - xStar‖ ^ 2 / a (K - 2) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
            simpa only [show K - 1 - 1 = K - 2 by omega] using hp.2.2.2
          have h1τ : (0 : ℝ) < 1 + (K : ℝ) / 2 := by positivity
          have hsum1 : ((K : ℝ) / 2) / (1 + (K : ℝ) / 2) + 1 / (1 + (K : ℝ) / 2) = 1 := by
            field_simp [h1τ.ne']; ring
          refine ⟨hxKi, hmono.trans ((add_le_add (mul_le_mul_of_nonneg_left hb1 (by positivity))
            (mul_le_mul_of_nonneg_left hzK.2 (by positivity))).trans_eq ?_)⟩
          linear_combination (4 * D0Sq / (β ^ 2 * a₀)) * hsum1
        obtain ⟨U, hU_i, hU_pt, hU_le⟩ := hhorizon K hK1 hKN
          (fun j hj ↦ (eq_or_lt_of_le (Finset.mem_Icc.mp hj).2).elim (fun h ↦ h ▸ hzK.1)
            (fun hlt ↦ (ih j hlt (by omega)).2.1 (Finset.mem_Icc.mp hj).1 |>.1))
          (fun j hj ↦ (ih j hj (by omega)).2.2.1)
          (fun j hj ↦ (eq_or_lt_of_le (Finset.mem_Icc.mp hj).2).elim (fun h ↦ h ▸ hzK.2)
            (fun hlt ↦ (ih j hlt (by omega)).2.1 (Finset.mem_Icc.mp hj).1 |>.2))
          (fun j hj ↦ (ih j hj (by omega)).2.2.2)
        have hΨK_nn : ∀ ω, 0 ≤ η (K + 1) ω * β * ((K : ℝ) / 2 + 1) * (Ψ (x K ω) - Ψ xStar) /
            a (K + 1) ω := fun ω ↦ div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (hη_pos (K + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ω).le hβ0.le)
          (by positivity)) (sub_nonneg.mpr (hxStar.2 (x K ω) (hx_mem K hKN ω))))
          (ha_pos (K + 1) (by omega) ω).le
        have hsumz_nn : ∀ ω, 0 ≤ ∑ k ∈ Finset.Icc 3 (K + 1),
            β ^ 2 * (2 - β) * ‖z k ω - y (k - 1) ω‖ ^ 2 / (4 * a (k - 1) ω) := fun ω ↦
          Finset.sum_nonneg fun k hk ↦ div_nonneg
            (mul_nonneg (mul_nonneg (sq_nonneg β) (by linarith only [hβ1])) (sq_nonneg _))
            (mul_nonneg (by norm_num) (ha_pos (k - 1)
              (by have := (Finset.mem_Icc.mp hk).2; omega) ω).le)
        have hyK_dom : ∀ ω, ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω) ≤ U ω := fun ω ↦ by
          linarith only [hU_pt ω, hΨK_nn ω, hsumz_nn ω]
        have hyK_i : Integrable (fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω)) μ :=
          hU_i.norm.mono'
            (((((hy_meas (K + 1) (by omega)).sub stronglyMeasurable_const).norm.pow 2).div
              (((ha_meas K (by omega)).mono (fStep1_le ℱ K)).const_mul 2)).aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
                (mul_nonneg two_pos.le (ha_pos K (by omega) ω).le))]
              exact (hyK_dom ω).trans (le_abs_self _))
        have hyK_full_i : Integrable (fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω) μ := by
          convert hyK_i.const_mul (2 : ℝ) using 1; ext ω; ring
        have hyK_le : ∫ ω, ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω) ∂μ ≤ D0Sq / (2 * a₀) := by
          have h1 := (integral_mono hyK_i hU_i hyK_dom).trans hU_le
          linarith only [h1,
            (by positivity : 0 ≤ (15 / 8 : ℝ) * β ^ 4 * tildeD ^ 2 / (cFixedN * a₀))]
        refine ⟨⟨hyK_full_i, ?_⟩, fun _ ↦ hzK, hxK⟩
        rw [show (fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω)) =
            fun ω ↦ (1 / 2 : ℝ) * (‖y (K + 1) ω - xStar‖ ^ 2 / a K ω) from funext fun _ ↦ by ring,
          integral_const_mul] at hyK_le
        linarith only [hyK_le, show D0Sq / (2 * a₀) = (1 / 2) * (D0Sq / a₀) by ring]
  obtain ⟨U, hU_i, hU_pt, hU_le⟩ := hhorizon N hN le_rfl
    (fun j hj ↦ (hind j (Finset.mem_Icc.mp hj).2).2.1 (Finset.mem_Icc.mp hj).1 |>.1)
    (fun j hj ↦ (hind j (by omega)).2.2.1)
    (fun j hj ↦ (hind j (Finset.mem_Icc.mp hj).2).2.1 (Finset.mem_Icc.mp hj).1 |>.2)
    (fun j hj ↦ (hind j (by omega)).2.2.2)
  have hN1 : N + 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hΨN_nn : ∀ ω, 0 ≤ η (N + 1) ω * β * ((N : ℝ) / 2 + 1) * (Ψ (x N ω) - Ψ xStar) /
      a (N + 1) ω := fun ω ↦ div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (hη_pos (N + 1) hN1 ω).le hβ0.le) (by positivity))
    (sub_nonneg.mpr (hxStar.2 (x N ω) (hx_mem N le_rfl ω)))) (ha_pos (N + 1) le_rfl ω).le
  have hsumzN_nn : ∀ ω, 0 ≤ ∑ k ∈ Finset.Icc 3 (N + 1),
      β ^ 2 * (2 - β) * ‖z k ω - y (k - 1) ω‖ ^ 2 / (4 * a (k - 1) ω) := fun ω ↦
    Finset.sum_nonneg fun k hk ↦ div_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg β) (by linarith only [hβ1])) (sq_nonneg _))
      (mul_nonneg (by norm_num) (ha_pos (k - 1) (by have := (Finset.mem_Icc.mp hk).2; omega) ω).le)
  have hΨN_i : Integrable (fun ω ↦
      η (N + 1) ω * β * ((N : ℝ) / 2 + 1) * (Ψ (x N ω) - Ψ xStar) / a (N + 1) ω) μ :=
    hU_i.norm.mono' (((((((hη_meas (N + 1) hN1).mono (fFull_le ℱ N)).mul_const β).mul_const
      ((N : ℝ) / 2 + 1)).mul ((stronglyMeasurable_compositeObj_comp hX_closed hgradF hh_lsc
        ((hx_meas N le_rfl).mono (fStep1_le ℱ N)) (hx_mem N le_rfl)).sub
        stronglyMeasurable_const)).div
      ((ha_meas (N + 1) le_rfl).mono (fStep1_le ℱ (N + 1)))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hΨN_nn ω)]
        have hy_nn : 0 ≤ ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω) :=
          div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le (ha_pos N (by omega) ω).le)
        exact (show _ ≤ U ω by linarith only [hU_pt ω, hy_nn, hsumzN_nn ω]).trans (le_abs_self _))
  have hyN_i : Integrable (fun ω ↦ ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω)) μ := by
    convert (hind N le_rfl).1.1.const_mul (1 / 2 : ℝ) using 1; ext ω; ring
  have hGtrue_i : ∀ k ∈ Finset.Icc 3 (N + 1), Integrable (fun ω ↦ η k ω ^ 2 *
      ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 / a (k - 1) ω) μ := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk3, hkN⟩
    have hkm : k ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, hkN⟩
    have hgrad_m : AEStronglyMeasurable (fun ω ↦ gradF (x (k - 1) ω)) μ :=
      (integrable_condExp.congr (hg_ce k hkm)).aestronglyMeasurable
    have hrg_m := aestronglyMeasurable_reducedGradient_comp hX_ne hX_closed hX_conv hh_conv hh_lsc
      (hη_pos k hkm) (hy_meas (k - 1) (by omega)) hgrad_m
      ((hη_meas k hkm).mono (fFull_le ℱ (k - 1)))
    have hdom_k : Integrable (fun ω ↦ (8 / (3 * β ^ 2)) * ‖U ω‖ +
        (5 / a₀) * (η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2)) μ :=
      integrable_add_fun (hU_i.norm.const_mul (8 / (3 * β ^ 2)))
        ((hmain_step k hkm).1.const_mul (5 / a₀))
    refine hdom_k.mono' (aesm_div
      (((((hη_meas k hkm).mono (fFull_le ℱ (k - 1))).pow 2).aestronglyMeasurable).mul
        (hrg_m.norm.pow 2))
      (((ha_meas (k - 1) (by omega)).mono (fStep1_le ℱ (k - 1))).aestronglyMeasurable))
      (Eventually.of_forall fun ω ↦ ?_)
    have hηk := hη_pos k hkm ω; have hak := ha_pos (k - 1) (by omega) ω
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hak.le)]
    set u := reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)
    set vG := reducedGradient X h (y (k - 1) ω) (g k ω) (η k ω)
    have hz_eq : ‖z k ω - y (k - 1) ω‖ ^ 2 = η k ω ^ 2 * ‖vG‖ ^ 2 := by
      rw [norm_sub_rev, hz_rec k hkm ω, sub_anchoredProxStep_zero_gamma hηk,
        norm_smul, Real.norm_eq_abs, abs_of_pos hηk, mul_pow]
    have hlip : ‖u - vG‖ ^ 2 ≤ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa only [norm_sub_rev (gradF (x (k - 1) ω)) (g k ω)] using
        norm_reducedGradient_sub_le hX_ne hX_closed hX_conv hh_conv hh_lsc hηk
          (x := y (k - 1) ω) (y₁ := gradF (x (k - 1) ω)) (y₂ := g k ω)
    have hmul := mul_le_mul_of_nonneg_left ((three_eighths_norm_sq_le u vG).trans
      (add_le_add (mul_le_mul_of_nonneg_right
          (show (15 / 32 : ℝ) ≤ (2 - β) / 4 by linarith only [hβ]) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hlip (by norm_num : (0 : ℝ) ≤ 15 / 8))))
      (by positivity : 0 ≤ β ^ 2 * η k ω ^ 2 / a (k - 1) ω)
    have hdiv_a := div_le_div_of_nonneg_left (by positivity :
      0 ≤ (15 / 8 : ℝ) * β ^ 2 * η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) ha₀
      (ha_ge (k - 1) (by omega) ω)
    have hterm_le : β ^ 2 * (2 - β) * ‖z k ω - y (k - 1) ω‖ ^ 2 / (4 * a (k - 1) ω) ≤ U ω := by
      have hsing := Finset.single_le_sum (f := fun j ↦
          β ^ 2 * (2 - β) * ‖z j ω - y (j - 1) ω‖ ^ 2 / (4 * a (j - 1) ω))
        (fun j hj ↦ div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg β) (by linarith only [hβ1]))
          (sq_nonneg _)) (mul_nonneg (by norm_num) (ha_pos (j - 1)
            (by have := (Finset.mem_Icc.mp hj).2; omega) ω).le)) hk
      have hy_nn : 0 ≤ ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω) :=
        div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le (ha_pos N (by omega) ω).le)
      linarith only [hU_pt ω, hΨN_nn ω, hy_nn, hsing]
    have h38 : (3 / 8) * β ^ 2 * (η k ω ^ 2 * ‖u‖ ^ 2 / a (k - 1) ω) ≤
        ‖U ω‖ + (15 / 8) * β ^ 2 / a₀ * (η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) := by
      rw [hz_eq] at hterm_le
      have hUabs : U ω ≤ ‖U ω‖ := le_abs_self _
      ring_nf at hmul hdiv_a hterm_le ⊢; linarith only [hmul, hdiv_a, hterm_le, hUabs]
    have hscale := mul_le_mul_of_nonneg_left h38 (by positivity : 0 ≤ 8 / (3 * β ^ 2))
    have hL : 8 / (3 * β ^ 2) * ((3 / 8) * β ^ 2 * (η k ω ^ 2 * ‖u‖ ^ 2 / a (k - 1) ω)) =
        η k ω ^ 2 * ‖u‖ ^ 2 / a (k - 1) ω := by field_simp [hβ0.ne']
    have hR : 8 / (3 * β ^ 2) * (‖U ω‖ + (15 / 8) * β ^ 2 / a₀ *
        (η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2)) =
        8 / (3 * β ^ 2) * ‖U ω‖ + 5 / a₀ * (η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) := by
      field_simp [hβ0.ne', ha₀.ne']; ring
    linarith only [hscale, hL, hR]
  let U8 : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 3 (N + 1),
    ((15 / 8) * β ^ 2 / a₀) * (η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2)
  have hU8_i : Integrable U8 μ := integrable_finsetSum _ fun k hk ↦
    (hmain_step k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
      (Finset.mem_Icc.mp hk).2⟩)).1.const_mul _
  have hG_i : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 3 (N + 1), (3 / 8) * β ^ 2 *
      (η k ω ^ 2 * ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 /
        a (k - 1) ω)) μ := integrable_finsetSum _ fun k hk ↦ (hGtrue_i k hk).const_mul _
  have hmono := integral_mono (integrable_add_fun (integrable_add_fun hΨN_i hyN_i) hG_i)
    (integrable_add_fun hU_i hU8_i) fun ω ↦ by
      have hsum_G : ∑ k ∈ Finset.Icc 3 (N + 1), (3 / 8) * β ^ 2 *
            (η k ω ^ 2 * ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 /
              a (k - 1) ω) ≤
          ∑ k ∈ Finset.Icc 3 (N + 1),
            β ^ 2 * (2 - β) * ‖z k ω - y (k - 1) ω‖ ^ 2 / (4 * a (k - 1) ω) + U8 ω := by
        dsimp only [U8]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk3 := (Finset.mem_Icc.mp hk).1; have hkN := (Finset.mem_Icc.mp hk).2
        have hkm : k ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, hkN⟩
        have hηk := hη_pos k hkm ω; have hak := ha_pos (k - 1) (by omega) ω
        set u := reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)
        set vG := reducedGradient X h (y (k - 1) ω) (g k ω) (η k ω)
        have hz_eq : ‖z k ω - y (k - 1) ω‖ ^ 2 = η k ω ^ 2 * ‖vG‖ ^ 2 := by
          rw [norm_sub_rev, hz_rec k hkm ω, sub_anchoredProxStep_zero_gamma hηk,
            norm_smul, Real.norm_eq_abs, abs_of_pos hηk, mul_pow]
        have hlip : ‖u - vG‖ ^ 2 ≤ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 := pow_le_pow_left₀
          (norm_nonneg _) (by
            simpa only [norm_sub_rev (gradF (x (k - 1) ω)) (g k ω)] using
              norm_reducedGradient_sub_le hX_ne hX_closed hX_conv hh_conv hh_lsc hηk
                (x := y (k - 1) ω) (y₁ := gradF (x (k - 1) ω)) (y₂ := g k ω)) 2
        have hmul := mul_le_mul_of_nonneg_left ((three_eighths_norm_sq_le u vG).trans
          (add_le_add (mul_le_mul_of_nonneg_right
              (show (15 / 32 : ℝ) ≤ (2 - β) / 4 by linarith only [hβ]) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hlip (by norm_num : (0 : ℝ) ≤ 15 / 8))))
          (by positivity : 0 ≤ β ^ 2 * η k ω ^ 2 / a (k - 1) ω)
        have hdiv_a := div_le_div_of_nonneg_left (by positivity :
          0 ≤ (15 / 8 : ℝ) * β ^ 2 * η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) ha₀
          (ha_ge (k - 1) (by omega) ω)
        rw [hz_eq]; ring_nf at hmul hdiv_a ⊢; linarith only [hmul, hdiv_a]
      linarith only [hU_pt ω, hsum_G]
  rw [integral_add (integrable_add_fun hΨN_i hyN_i) hG_i, integral_add hΨN_i hyN_i,
    integral_add hU_i hU8_i, integral_finsetSum _ fun k hk ↦ (hGtrue_i k hk).const_mul _] at hmono
  simp_rw [integral_const_mul] at hmono; rw [← Finset.mul_sum] at hmono
  have hI8 : ∫ ω, U8 ω ∂μ ≤ (15 / 8) * β ^ 4 * tildeD ^ 2 / (cFixedN * a₀) := by
    dsimp only [U8]
    rw [integral_finsetSum _ fun k hk ↦ (hmain_step k (Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)).1.const_mul _]
    have hrat : ((Finset.Icc 3 (N + 1)).card : ℝ) / ((N : ℝ) + 2) ≤ 1 :=
      (div_le_one hN2).mpr (by rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 + 1 - 3 ≤ N + 2))
    calc _ ≤ ∑ _k ∈ Finset.Icc 3 (N + 1), ((15 / 8) * β ^ 2 / a₀) *
            (β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN)) := Finset.sum_le_sum fun k hk ↦ by
          have hk3 := (Finset.mem_Icc.mp hk).1; have hkN := (Finset.mem_Icc.mp hk).2
          have hkm : k ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, hkN⟩
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hmain_step k hkm).2 (by positivity)
      _ = (((Finset.Icc 3 (N + 1)).card : ℝ) / ((N : ℝ) + 2)) *
            ((15 / 8) * β ^ 4 * tildeD ^ 2 / (cFixedN * a₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hN2.ne', hcF.ne', ha₀.ne']
      _ ≤ (15 / 8) * β ^ 4 * tildeD ^ 2 / (cFixedN * a₀) := by
          simpa using mul_le_mul_of_nonneg_right hrat (by positivity)
  exact ⟨fun K hK ↦ (hind K hK).1.2,
    fun K hK ↦ (hind K (Finset.mem_Icc.mp hK).2).2.1 (Finset.mem_Icc.mp hK).1 |>.2,
    fun K hK ↦ (hind K hK).2.2.2, hΨN_i, hyN_i, hGtrue_i, by linarith only [hmono, hU_le, hI8]⟩

/-- **Master fixed-horizon expectation bound (Theorem 1 core, eqs. `(eqn:induction-goal)` and
`(eqn:final-upper)`)**: proves by induction on `K ≤ N` the uniform expected iterate bounds on
`y_{K+1}`, `z_K`, `x_K` and establishes the sharp master inequality with coefficient `(3 / 8) β²`
on the true reduced gradient. -/
theorem theorem_fixedN_master :
    let a₀ := ctildeFixedN / β * v₀
    let D0Sq := D0SqFixedN η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let Ψ := compositeObj f h
    (∀ K ≤ N, ∫ ω, ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω ∂μ ≤ D0Sq / a₀) ∧
    (∀ K ∈ Finset.Icc 1 N, ∫ ω, ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀)) ∧
    (∀ K ≤ N, ∫ ω, ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀)) ∧
    (∫ ω, η (N + 1) ω * β * ((N : ℝ) / 2 + 1) * (Ψ (x N ω) - Ψ xStar) / a (N + 1) ω ∂μ +
      ∫ ω, ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω) ∂μ +
      (3 / 8) * β ^ 2 * ∑ k ∈ Finset.Icc 3 (N + 1),
        ∫ ω, η k ω ^ 2 *
          ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 /
            a (k - 1) ω ∂μ ≤
      D0Sq / (2 * a₀)) := by
  obtain ⟨h1, h2, h3, _, _, _, h4⟩ := theorem_fixedN_master_aux hX_ne hX_closed hX_conv hf_conv
    hh_conv hh_lsc hgradF hxStar hs₀ hN hβ0 hβ hη₁ htildeD hv₀ hx0_mem hx0_eq hy0 hy1 hz_rec hx_rec
    hy_rec ht_nn ht_zero hLtilde hLpop hbarL_eq hη_eq hv_zero hv_nn ha_eq hm_pos hn_pos hm_ge
    hn_ge_var hn_ge_a hbarL_meas hv_meas hz_meas hσ_meas hδ_meas hm_meas hn_meas hg_ce hg_var
    hgBarCurr_var hgBarPrev_var hL_var hg_int hd1_int hd3_int hd4_int hL_int
  exact ⟨h1, h2, h3, h4⟩

/-- Shared master-bound decoupling, integrability, and measurability facts for Theorem 1 and
Corollary 1. -/
private theorem fixedN_master_prep :
    let a₀ := ctildeFixedN / β * v₀
    let D0Sq := D0SqFixedN η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let Ψ := compositeObj f h
    (∫ ω, η (N + 1) ω * β * ((N : ℝ) / 2 + 1) * (Ψ (x N ω) - Ψ xStar) / a (N + 1) ω ∂μ ≤
      D0Sq / (2 * a₀)) ∧
    (∫ ω, ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω) ∂μ ≤ D0Sq / (2 * a₀)) ∧
    ((3 / 8) * β ^ 2 * ∑ k ∈ Finset.Icc 3 (N + 1), ∫ ω, η k ω ^ 2 *
      ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 / a (k - 1) ω ∂μ ≤
      D0Sq / (2 * a₀)) ∧
    Integrable (fun ω ↦
      η (N + 1) ω * β * ((N : ℝ) / 2 + 1) * (Ψ (x N ω) - Ψ xStar) / a (N + 1) ω) μ ∧
    Integrable (fun ω ↦ ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω)) μ ∧
    (∀ k ∈ Finset.Icc 3 (N + 1), Integrable (fun ω ↦ η k ω ^ 2 *
      ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 / a (k - 1) ω) μ) ∧
    (∀ j ≤ N + 1, ∀ ω, 0 < a j ω) ∧ (∀ k ∈ Finset.Icc 1 (N + 1), ∀ ω, 0 < η k ω) ∧
    (∀ j ≤ N + 1, StronglyMeasurable[fStep1 ℱ j] (v j)) ∧
    (∀ k ≤ N + 1, AEStronglyMeasurable (a k) μ) ∧ (∀ ω, 0 ≤ Ψ (x N ω) - Ψ xStar) ∧
    AEStronglyMeasurable (fun ω ↦ Ψ (x N ω) - Ψ xStar) μ ∧
    AEStronglyMeasurable (fun ω ↦ ‖y (N + 1) ω - xStar‖ ^ 2) μ ∧
    (∀ k ∈ Finset.Icc 3 (N + 1), AEStronglyMeasurable (fun ω ↦
      ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2) μ) := by
  intro a₀ D0Sq Ψ
  obtain ⟨_, _, _, hΨN_i, hyN_i, hGtrue_i, hm⟩ := theorem_fixedN_master_aux hX_ne hX_closed hX_conv
    hf_conv hh_conv hh_lsc hgradF hxStar hs₀ hN hβ0 hβ hη₁ htildeD hv₀ hx0_mem hx0_eq hy0 hy1 hz_rec
    hx_rec hy_rec ht_nn ht_zero hLtilde hLpop hbarL_eq hη_eq hv_zero hv_nn ha_eq hm_pos hn_pos hm_ge
    hn_ge_var hn_ge_a hbarL_meas hv_meas hz_meas hσ_meas hδ_meas hm_meas hn_meas hg_ce hg_var
    hgBarCurr_var hgBarPrev_var hL_var hg_int hd1_int hd3_int hd4_int hL_int
  obtain ⟨_, _, ha_pos, hη_pos, hη_meas, hv_all, ha_meas, hx_meas, _, hx_mem⟩ :=
    fixedN_basic hX_ne hX_closed hX_conv hh_conv hh_lsc hβ0 hβ hη₁ hv₀ hx0_mem hx0_eq hz_rec hx_rec
      hη_eq hv_zero ha_eq hbarL_meas hv_meas hz_meas
  have hy_meas := iterate_y_meas hy0 hy1 hy_rec hz_meas
  have ha_m : ∀ k ≤ N + 1, AEStronglyMeasurable (a k) μ := fun k hk ↦
    ((ha_meas k hk).mono (fStep1_le ℱ k)).aestronglyMeasurable
  have hxN_nn : ∀ ω, 0 ≤ Ψ (x N ω) - Ψ xStar := fun ω ↦
    sub_nonneg.mpr (hxStar.2 (x N ω) (hx_mem N le_rfl ω))
  have hN1 : N + 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hI1 : 0 ≤ ∫ ω, η (N + 1) ω * β * ((N : ℝ) / 2 + 1) * (Ψ (x N ω) - Ψ xStar) /
      a (N + 1) ω ∂μ := integral_nonneg fun ω ↦ div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (hη_pos (N + 1) hN1 ω).le hβ0.le) (by positivity)) (hxN_nn ω)) (ha_pos (N + 1) le_rfl ω).le
  have hI2 : 0 ≤ ∫ ω, ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω) ∂μ := integral_nonneg fun ω ↦
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (ha_pos N (by omega) ω).le)
  have hI3 : 0 ≤ (3 / 8) * β ^ 2 * ∑ k ∈ Finset.Icc 3 (N + 1), ∫ ω, η k ω ^ 2 *
      ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 / a (k - 1) ω ∂μ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ integral_nonneg fun ω ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (ha_pos (k - 1) (by have := (Finset.mem_Icc.mp hk).2; omega) ω).le)
  refine ⟨by linarith only [hm, hI2, hI3], by linarith only [hm, hI1, hI3],
    by linarith only [hm, hI1, hI2], hΨN_i, hyN_i, hGtrue_i, ha_pos, hη_pos, hv_all, ha_m, hxN_nn,
    ((stronglyMeasurable_compositeObj_comp hX_closed hgradF hh_lsc
      ((hx_meas N le_rfl).mono (fStep1_le ℱ N)) (hx_mem N le_rfl)).sub
      stronglyMeasurable_const).aestronglyMeasurable,
    (((hy_meas (N + 1) le_rfl).sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable,
    fun k hk ↦ ?_⟩
  have hkm : k ∈ Finset.Icc 1 (N + 1) :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩
  have hgrad_m : AEStronglyMeasurable (fun ω ↦ gradF (x (k - 1) ω)) μ :=
    (integrable_condExp.congr (hg_ce k hkm)).aestronglyMeasurable
  exact (aestronglyMeasurable_reducedGradient_comp hX_ne hX_closed hX_conv hh_conv hh_lsc
    (hη_pos k hkm) (hy_meas (k - 1) (by have := (Finset.mem_Icc.mp hk).2; omega)) hgrad_m
    ((hη_meas k hkm).mono (fFull_le ℱ (k - 1)))).norm.pow 2

/-- **Theorem 1 (`\label{cor:main-fixed-T-const}`)**:
in-expectation convergence guarantees for Stochastic AC-FGM under a fixed iteration horizon `N ≥ 1`,
establishing the optimal `O(ℒ D₀² / (β N²))` objective gap, `O(D₀²)` iterate stability, and
`O(ℒ² D₀² / (β² N³))` reduced-gradient norm bounds with exact constants `32`, `1`, and `4096`. -/
theorem theorem_fixedN_expectation {ℒ vMaxBound : ℝ}
    (hbarL_le : ∀ j ∈ Finset.Icc 1 N, ∀ ω, barL j ω ≤ ℒ)
    (hv_bound : ∀ i ∈ Finset.Icc 1 (N + 1), ∀ ω, v i ω ≤ vMaxBound) :
    let D0Sq := D0SqFixedN η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let Ψ := compositeObj f h
    let ℒ₀ := max (1 / (32 * (1 - β) * η₁)) ℒ
    let vRatio := max (vMaxBound / v₀) 1
    ∫ ω, (Ψ (x N ω) - Ψ xStar) ∂μ ≤ 32 * ℒ₀ * D0Sq / (β * (N : ℝ) ^ 2) * vRatio ∧
    ∫ ω, ‖y (N + 1) ω - xStar‖ ^ 2 ∂μ ≤ D0Sq * vRatio ∧
    ∀ hN2 : 2 ≤ N,
      (Finset.Icc 2 N).inf' (Finset.nonempty_Icc.mpr hN2)
        (fun k ↦ ∫ ω, ‖reducedGradient X h (y k ω) (gradF (x k ω)) (η (k + 1) ω)‖ ^ 2 ∂μ) ≤
        4096 * ℒ₀ ^ 2 * D0Sq / (β ^ 2 * (N : ℝ) ^ 3) * vRatio := by
  intro D0Sq Ψ ℒ₀ vRatio
  have hβ1 : β < 1 := by linarith only [hβ]
  have hctF : (0 : ℝ) < ctildeFixedN := by rw [ctildeFixedN_def]; norm_num
  set a₀ : ℝ := ctildeFixedN / β * v₀
  have ha₀ : 0 < a₀ := by positivity
  have hℒ₀ : 0 < ℒ₀ :=
    lt_of_lt_of_le (div_pos one_pos (by nlinarith only [hβ1, hη₁])) (le_max_left _ _)
  have hvR : 0 < vRatio := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hΨ_le, hy_le, hG_le, hΨN_i, hyN_i, hGtrue_i, ha_pos, hη_pos, _, _, hxN_nn, hΨ_m, hy2_m,
      hG2_m⟩ := fixedN_master_prep hX_ne hX_closed hX_conv hf_conv hh_conv hh_lsc hgradF hxStar hs₀
    hN hβ0 hβ hη₁ htildeD hv₀ hx0_mem hx0_eq hy0 hy1 hz_rec hx_rec hy_rec ht_nn ht_zero hLtilde
    hLpop
    hbarL_eq hη_eq hv_zero hv_nn ha_eq hm_pos hn_pos hm_ge hn_ge_var hn_ge_a hbarL_meas hv_meas
    hz_meas hσ_meas hδ_meas hm_meas hn_meas hg_ce hg_var hgBarCurr_var hgBarPrev_var hL_var
    hg_int hd1_int hd3_int hd4_int hL_int
  change _ ≤ D0Sq / (2 * a₀) at hΨ_le hy_le hG_le
  have ha_le : ∀ k ≤ N + 1, ∀ ω, a k ω ≤ a₀ * vRatio := fun k hk ω ↦ by
    rw [ha_eq k hk ω, aSeq_def]
    have hvM : vMax (fun i ↦ v i ω) k ≤ v₀ * vRatio := vMax_le fun i hi ↦ by
      cases i with
      | zero => rw [hv_zero ω]; exact le_mul_of_one_le_right hv₀.le (le_max_right _ _)
      | succ r =>
        have h2 := mul_le_mul_of_nonneg_left (le_max_left (vMaxBound / v₀) 1) hv₀.le
        rw [mul_div_cancel₀ _ hv₀.ne'] at h2
        exact (hv_bound (r + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos r, by omega⟩) ω).trans h2
    exact (mul_le_mul_of_nonneg_left hvM (by positivity)).trans_eq (by dsimp only [a₀]; ring)
  have hη_lb : ∀ k ∈ Finset.Icc 2 (N + 1), ∀ ω, (k : ℝ) / (32 * ℒ₀) ≤ η k ω := fun k hk ω ↦ by
    have hk2 := (Finset.mem_Icc.mp hk).1; have hkN := (Finset.mem_Icc.mp hk).2
    rw [hη_eq k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩) ω]
    have hLp : 0 < hatLFixedN β η₁ (fun j ↦ barL j ω) (k - 1) :=
      lt_of_lt_of_le (div_pos one_pos (by nlinarith only [hβ1, hη₁])) (base_le_hatLSeq _ _ _)
    exact (div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) hLp)
      (mul_le_mul_of_nonneg_left (hatLSeq_le (le_max_left _ _) fun j hj ↦
        (hbarL_le j (Finset.Icc_subset_Icc_right (by omega) hj) ω).trans (le_max_right _ _))
        (by norm_num))).trans
      (stepsizeFixedN_lower_bound (barL := fun j ↦ barL j ω) hβ0 hβ1 hη₁ hk2)
  refine ⟨?_, ?_, ?_⟩
  · have hsc := (mul_integral_le_of_le (c := β * (N : ℝ) ^ 2 / (64 * ℒ₀ * a₀ * vRatio))
      (by positivity) hxN_nn hΨ_m hΨN_i fun ω ↦ by
        have h1 : β * (N : ℝ) ^ 2 / (64 * ℒ₀) ≤ η (N + 1) ω * β * ((N : ℝ) / 2 + 1) := by
          have ha := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (show (N : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) by
              push_cast; nlinarith only [hN_pos])
            hβ0.le) (by positivity : (0 : ℝ) ≤ 64 * ℒ₀)
          have hb := mul_le_mul_of_nonneg_right
            (hη_lb (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ω)
            (by positivity : 0 ≤ β * ((N : ℝ) / 2 + 1))
          linarith only [ha, hb, show ((N + 1 : ℕ) : ℝ) / (32 * ℒ₀) * (β * ((N : ℝ) / 2 + 1)) =
            β * (((N + 1 : ℕ) : ℝ) * ((N : ℝ) + 2)) / (64 * ℒ₀) by ring]
        have hcoef : β * (N : ℝ) ^ 2 / (64 * ℒ₀ * a₀ * vRatio) ≤
            η (N + 1) ω * β * ((N : ℝ) / 2 + 1) / a (N + 1) ω := (le_of_eq (by ring)).trans
          (div_le_div₀ (mul_nonneg (mul_nonneg (hη_pos (N + 1)
              (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ω).le hβ0.le) (by positivity))
            h1 (ha_pos (N + 1) le_rfl ω) (ha_le (N + 1) le_rfl ω))
        simpa only [mul_div_right_comm] using
          mul_le_mul_of_nonneg_right hcoef (hxN_nn ω)).trans hΨ_le
    exact (le_of_pos_mul_le (by positivity) hsc).trans_eq
      (by field_simp [hβ0.ne', hN_pos.ne', ha₀.ne']; ring)
  · have hsc := (mul_integral_le_of_le (c := 1 / (2 * a₀ * vRatio)) (by positivity)
      (fun _ ↦ sq_nonneg _) hy2_m hyN_i fun ω ↦ by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _)
          (mul_pos (by norm_num) (ha_pos N (by omega) ω))
          (by linarith only [ha_le N (by omega) ω])).trans hy_le
    exact (le_of_pos_mul_le (by positivity) hsc).trans_eq (by field_simp [ha₀.ne'])
  · intro hN2
    set minG : ℝ := (Finset.Icc 2 N).inf' (Finset.nonempty_Icc.mpr hN2)
      (fun k ↦ ∫ ω, ‖reducedGradient X h (y k ω) (gradF (x k ω)) (η (k + 1) ω)‖ ^ 2 ∂μ)
    have hmin_nn : 0 ≤ minG :=
      (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hsum_lb : ((N : ℝ) ^ 3 / 3) * (minG / (1024 * ℒ₀ ^ 2 * a₀ * vRatio)) ≤
        ∑ k ∈ Finset.Icc 3 (N + 1), ∫ ω, η k ω ^ 2 *
          ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 /
            a (k - 1) ω ∂μ := by
      have h1 := mul_le_mul_of_nonneg_right (sum_Icc_sq_ge_cube_div_three hN2)
        (by positivity : 0 ≤ minG / (1024 * ℒ₀ ^ 2 * a₀ * vRatio))
      rw [Finset.sum_mul] at h1
      refine h1.trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk3 := (Finset.mem_Icc.mp hk).1; have hkN := (Finset.mem_Icc.mp hk).2
      have hsc := mul_integral_le_of_le (c := (k : ℝ) ^ 2 / (1024 * ℒ₀ ^ 2 * a₀ * vRatio))
        (by positivity) (fun _ ↦ sq_nonneg _) (hG2_m k hk) (hGtrue_i k hk) fun ω ↦ by
          have hlb2 : (k : ℝ) ^ 2 / (1024 * ℒ₀ ^ 2) ≤ η k ω ^ 2 := by
            have := pow_le_pow_left₀ (by positivity)
              (hη_lb k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩) ω) 2
            rwa [div_pow, show (32 * ℒ₀) ^ 2 = 1024 * ℒ₀ ^ 2 by ring] at this
          simpa only [mul_div_right_comm] using mul_le_mul_of_nonneg_right
            ((le_of_eq (by ring)).trans (div_le_div₀ (by positivity) hlb2
              (ha_pos (k - 1) (by omega) ω) (ha_le (k - 1) (by omega) ω))) (sq_nonneg _)
      have hmin_le : minG ≤ ∫ ω,
          ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 ∂μ := by
        simpa only [show k - 1 + 1 = k by omega] using Finset.inf'_le (f := fun j ↦ ∫ ω,
          ‖reducedGradient X h (y j ω) (gradF (x j ω)) (η (j + 1) ω)‖ ^ 2 ∂μ)
          (show k - 1 ∈ Finset.Icc 2 N from Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact (le_of_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hmin_le (by positivity)).trans hsc)
    have hmul : (β ^ 2 * (N : ℝ) ^ 3 / (8192 * ℒ₀ ^ 2 * a₀ * vRatio)) * minG ≤ D0Sq / (2 * a₀) :=
      (le_of_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hsum_lb (by positivity : (0 : ℝ) ≤ 3 / 8 * β ^ 2)).trans hG_le)
    exact (le_of_pos_mul_le (by positivity) hmul).trans_eq
      (by field_simp [hβ0.ne', hN_pos.ne', ha₀.ne']; ring)

/-- **Corollary 1 (`\label{remark:weak-guarantee}`)**:
local-smoothness and local-variance expectation guarantees for fixed horizon `N ≥ 1`, replacing
deterministic upper bounds `ℒ` and `v_max` by expectations of `hatLFixedN` and `vMax` via
Cauchy–Schwarz, with exact constants `32`, `1`, and `4096`. -/
theorem corollary_fixedN_weak_guarantee
    (hhatL2v_int : Integrable (fun ω ↦
      hatLFixedN β η₁ (fun j ↦ barL j ω) N ^ 2 * vMax (fun i ↦ v i ω) (N + 1)) μ) :
    let D0Sq := D0SqFixedN η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let Ψ := compositeObj f h
    let hatL := fun ω ↦ hatLFixedN β η₁ (fun j ↦ barL j ω) N
    (∫ ω, Real.sqrt (Ψ (x N ω) - Ψ xStar) ∂μ) ^ 2 ≤
      32 * D0Sq / (β * (N : ℝ) ^ 2) *
        max ((∫ ω, hatL ω * vMax (fun i ↦ v i ω) (N + 1) ∂μ) / v₀) (∫ ω, hatL ω ∂μ) ∧
    (∫ ω, ‖y (N + 1) ω - xStar‖ ∂μ) ^ 2 ≤
      D0Sq * max ((∫ ω, vMax (fun i ↦ v i ω) N ∂μ) / v₀) 1 ∧
    ∀ hN2 : 2 ≤ N,
      (Finset.Icc 2 N).inf' (Finset.nonempty_Icc.mpr hN2)
        (fun k ↦ (∫ ω, ‖reducedGradient X h (y k ω) (gradF (x k ω)) (η (k + 1) ω)‖ ∂μ) ^ 2) ≤
        4096 * D0Sq / (β ^ 2 * (N : ℝ) ^ 3) *
          max ((∫ ω, hatL ω ^ 2 * vMax (fun i ↦ v i ω) (N + 1) ∂μ) / v₀)
            (∫ ω, hatL ω ^ 2 ∂μ) := by
  intro D0Sq Ψ hatL
  have hβ1 : β < 1 := by linarith only [hβ]
  have hctF : (0 : ℝ) < ctildeFixedN := by rw [ctildeFixedN_def]; norm_num
  set a₀ : ℝ := ctildeFixedN / β * v₀
  have ha₀ : 0 < a₀ := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hD0_nn : 0 ≤ D0Sq := by dsimp only [D0Sq]; rw [D0SqFixedN_def]; positivity
  set bL : ℝ := 1 / (32 * (1 - β) * η₁)
  have hbL : 0 < bL := div_pos one_pos (by nlinarith only [hβ1, hη₁])
  have hhatL_ge : ∀ ω, bL ≤ hatL ω := fun ω ↦ base_le_hatLSeq bL (fun j ↦ barL j ω) N
  have hhatL_pos : ∀ ω, 0 < hatL ω := fun ω ↦ lt_of_lt_of_le hbL (hhatL_ge ω)
  obtain ⟨hΨ_le, hy_le, hG_le, hΨN_i, hyN_i, hGtrue_i, ha_pos, _, hv_all, ha_m, hxN_nn, hΨ_m,
      hy2_m, hG2_m⟩ := fixedN_master_prep hX_ne hX_closed hX_conv hf_conv hh_conv hh_lsc hgradF
    hxStar hs₀ hN hβ0 hβ hη₁ htildeD hv₀ hx0_mem hx0_eq hy0 hy1 hz_rec hx_rec hy_rec ht_nn ht_zero
    hLtilde hLpop hbarL_eq hη_eq hv_zero hv_nn ha_eq hm_pos hn_pos hm_ge hn_ge_var hn_ge_a
    hbarL_meas hv_meas hz_meas hσ_meas hδ_meas hm_meas hn_meas hg_ce hg_var hgBarCurr_var
    hgBarPrev_var hL_var hg_int hd1_int hd3_int hd4_int hL_int
  change _ ≤ D0Sq / (2 * a₀) at hΨ_le hy_le hG_le
  have ha_rat : ∀ k ≤ N + 1, ∀ ω, a k ω = a₀ * (vMax (fun i ↦ v i ω) k / v₀) := fun k hk ω ↦ by
    rw [ha_eq k hk ω, aSeq_def]; dsimp only [a₀]; field_simp [hv₀.ne', hβ0.ne']
  have hvM_pos : ∀ k ω, 0 < vMax (fun i ↦ v i ω) k := fun k ω ↦
    lt_of_lt_of_le hv₀ (hv_zero ω ▸ le_vMax (v := fun i ↦ v i ω) (Nat.zero_le k))
  have hη_lb : ∀ k ∈ Finset.Icc 2 (N + 1), ∀ ω, (k : ℝ) / (32 * hatL ω) ≤ η k ω := fun k hk ω ↦ by
    have hk2 := (Finset.mem_Icc.mp hk).1; have hkN := (Finset.mem_Icc.mp hk).2
    rw [hη_eq k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩) ω]
    have hpos : 0 < hatLFixedN β η₁ (fun j ↦ barL j ω) (k - 1) :=
      lt_of_lt_of_le hbL (base_le_hatLSeq _ _ _)
    exact (div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) hpos)
      (mul_le_mul_of_nonneg_left (monotone_hatLSeq bL (fun j ↦ barL j ω) (by omega : k - 1 ≤ N))
        (by norm_num))).trans
      (stepsizeFixedN_lower_bound (barL := fun j ↦ barL j ω) hβ0 hβ1 hη₁ hk2)
  have hvM_m : ∀ k ≤ N + 1, AEStronglyMeasurable (fun ω ↦ vMax (fun i ↦ v i ω) k) μ := fun k hk ↦
    ((stronglyMeasurable_vMax ℱ fun i hi ↦ hv_all i (hi.trans hk)).mono
      (fStep1_le ℱ k)).aestronglyMeasurable
  have hhatL_m : AEStronglyMeasurable hatL μ :=
    ((stronglyMeasurable_hatLSeq ℱ hbarL_meas).mono (fFull_le ℱ N)).aestronglyMeasurable
  have hhatLv_i : Integrable (fun ω ↦ hatL ω * vMax (fun i ↦ v i ω) (N + 1)) μ :=
    (hhatL2v_int.const_mul bL⁻¹).mono' (hhatL_m.mul (hvM_m (N + 1) le_rfl))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hhatL_pos ω).le (hvM_pos _ ω).le)]
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hhatL_ge ω)
          (hhatL_pos ω).le) (inv_pos.mpr hbL).le
        rw [← mul_assoc, inv_mul_cancel₀ hbL.ne', one_mul, ← sq] at h1
        exact (mul_le_mul_of_nonneg_right h1 (hvM_pos (N + 1) ω).le).trans_eq (by ring))
  have hvMN_i : Integrable (fun ω ↦ vMax (fun i ↦ v i ω) N) μ :=
    (hhatLv_i.const_mul bL⁻¹).mono' (hvM_m N (by omega)) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hvM_pos N ω).le]
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hhatL_ge ω) (hvM_pos (N + 1) ω).le) (inv_pos.mpr hbL).le
      rw [← mul_assoc, inv_mul_cancel₀ hbL.ne', one_mul] at h2
      exact (monotone_vMax (fun i ↦ v i ω) (Nat.le_succ N)).trans h2)
  refine ⟨?_, ?_, ?_⟩
  · set cN : ℝ := ((N : ℝ) + 1) * β * ((N : ℝ) / 2 + 1)
    have hcN : 0 < cN := by positivity
    have hcs := cs_sqrt_div_bound (c := cN) (M := 32 * a₀ / v₀) hcN hxN_nn
      (fun ω ↦ mul_pos (mul_pos (by norm_num) (hhatL_pos ω)) (ha_pos (N + 1) le_rfl ω))
      hΨ_m ((hhatL_m.const_mul 32).mul (ha_m (N + 1) le_rfl)) hΨN_i hhatLv_i
      (fun ω ↦ by
        rw [show cN * (Ψ (x N ω) - Ψ xStar) / (32 * hatL ω * a (N + 1) ω) =
          (((N + 1 : ℕ) : ℝ) / (32 * hatL ω)) *
            (β * ((N : ℝ) / 2 + 1) * (Ψ (x N ω) - Ψ xStar) / a (N + 1) ω) by
          dsimp only [cN]; push_cast; ring]
        exact (mul_le_mul_of_nonneg_right (hη_lb (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ω)
          (div_nonneg (mul_nonneg (by positivity) (hxN_nn ω))
            (ha_pos (N + 1) le_rfl ω).le)).trans_eq
          (by ring))
      (fun ω ↦ le_of_eq (by rw [ha_rat (N + 1) le_rfl ω]; ring))
    have hI_nn : 0 ≤ (∫ ω, hatL ω * vMax (fun i ↦ v i ω) (N + 1) ∂μ) / v₀ :=
      div_nonneg (integral_nonneg fun ω ↦ mul_nonneg (hhatL_pos ω).le (hvM_pos _ ω).le) hv₀.le
    have hcN_le : 16 / cN ≤ 32 / (β * (N : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hcN (by positivity)]; dsimp only [cN]; nlinarith only [hβ0, hN_pos]
    exact hcs.trans (((mul_le_mul_of_nonneg_right hΨ_le (mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ mul_nonneg (hhatL_pos ω).le (hvM_pos _ ω).le))).trans_eq
      (by field_simp [ha₀.ne', hcN.ne', hv₀.ne']; ring)).trans
      (((mul_le_mul_of_nonneg_right hcN_le (mul_nonneg hD0_nn hI_nn)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))))
  · have hcs := cs_sqrt_div_bound (c := 1) (M := 2 * a₀ / v₀) one_pos (fun _ ↦ sq_nonneg _)
      (fun ω ↦ mul_pos two_pos (ha_pos N (by omega) ω)) hy2_m ((ha_m N (by omega)).const_mul 2)
      hyN_i hvMN_i (fun ω ↦ by rw [one_mul])
      (fun ω ↦ le_of_eq (by rw [ha_rat N (by omega) ω]; ring))
    simp_rw [Real.sqrt_sq (norm_nonneg _)] at hcs
    exact hcs.trans (((mul_le_mul_of_nonneg_right hy_le (mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ (hvM_pos N ω).le))).trans_eq
      (by field_simp [ha₀.ne', hv₀.ne'])).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hD0_nn))
  · intro hN2
    set I_LV : ℝ := (∫ ω, hatL ω ^ 2 * vMax (fun i ↦ v i ω) (N + 1) ∂μ) / v₀
    set minG : ℝ := (Finset.Icc 2 N).inf' (Finset.nonempty_Icc.mpr hN2)
      (fun k ↦ (∫ ω, ‖reducedGradient X h (y k ω) (gradF (x k ω)) (η (k + 1) ω)‖ ∂μ) ^ 2)
    have hsum_cs : ((N : ℝ) ^ 3 / 3) * minG ≤ (1024 * a₀ * I_LV) * ∑ k ∈ Finset.Icc 3 (N + 1),
        ∫ ω, η k ω ^ 2 * ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 /
          a (k - 1) ω ∂μ := by
      have h1 := mul_le_mul_of_nonneg_right (sum_Icc_sq_ge_cube_div_three hN2)
        ((Finset.le_inf'_iff _ _).mpr fun _ _ ↦ sq_nonneg _ : 0 ≤ minG)
      rw [Finset.sum_mul] at h1
      refine h1.trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
      have hk3 := (Finset.mem_Icc.mp hk).1; have hkN := (Finset.mem_Icc.mp hk).2
      have hk_p : (0 : ℝ) < (k : ℝ) := by positivity
      have hcs := cs_sqrt_div_bound (c := (k : ℝ) ^ 2) (M := 1024 * a₀ / v₀) (by positivity)
        (fun _ ↦ sq_nonneg _)
        (fun ω ↦ mul_pos (mul_pos (by norm_num) (pow_pos (hhatL_pos ω) 2))
          (ha_pos (k - 1) (by omega) ω))
        (hG2_m k hk) (((hhatL_m.pow 2).const_mul 1024).mul (ha_m (k - 1) (by omega)))
        (hGtrue_i k hk) hhatL2v_int
        (fun ω ↦ by
          have hlb2 : (k : ℝ) ^ 2 / (1024 * hatL ω ^ 2) ≤ η k ω ^ 2 := by
            have := pow_le_pow_left₀ (div_nonneg (by positivity) (mul_nonneg (by norm_num)
              (hhatL_pos ω).le)) (hη_lb k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩) ω) 2
            rwa [div_pow, show (32 * hatL ω) ^ 2 = 1024 * hatL ω ^ 2 by ring] at this
          have hdiv_r : (k : ℝ) ^ 2 *
                ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 /
                (1024 * hatL ω ^ 2 * a (k - 1) ω) =
              ((k : ℝ) ^ 2 / (1024 * hatL ω ^ 2)) *
                (‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ^ 2 /
                  a (k - 1) ω) := by ring
          rw [hdiv_r]
          exact (mul_le_mul_of_nonneg_right hlb2
            (div_nonneg (sq_nonneg _) (ha_pos (k - 1) (by omega) ω).le)).trans_eq (by ring))
        (fun ω ↦ by
          rw [ha_rat (k - 1) (by omega) ω]
          exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (monotone_vMax (fun i ↦ v i ω) (by omega : k - 1 ≤ N + 1)) (sq_nonneg _))
            (by positivity)))
      simp_rw [Real.sqrt_sq (norm_nonneg _)] at hcs
      have hmin_le : minG ≤
          (∫ ω, ‖reducedGradient X h (y (k - 1) ω) (gradF (x (k - 1) ω)) (η k ω)‖ ∂μ) ^ 2 := by
        simpa only [show k - 1 + 1 = k by omega] using Finset.inf'_le (f := fun j ↦
          (∫ ω, ‖reducedGradient X h (y j ω) (gradF (x j ω)) (η (j + 1) ω)‖ ∂μ) ^ 2)
          (show k - 1 ∈ Finset.Icc 2 N from Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact (mul_le_mul_of_nonneg_left (hmin_le.trans hcs) (sq_nonneg (k : ℝ))).trans_eq
        (by dsimp only [I_LV, hatL]; field_simp [hk_p.ne', hv₀.ne'])
    have hcomb : (β ^ 2 * (N : ℝ) ^ 3 / 8) * minG ≤ (1024 * a₀ * I_LV) * (D0Sq / (2 * a₀)) :=
      ((le_of_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hsum_cs (by positivity : (0 : ℝ) ≤ 3 / 8 * β ^ 2)).trans_eq
          (by ring))).trans (mul_le_mul_of_nonneg_left hG_le (mul_nonneg (by positivity)
        (div_nonneg (integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (hvM_pos _ ω).le) hv₀.le)))
    exact ((le_of_pos_mul_le (by positivity) hcomb).trans_eq
      (by field_simp [hβ0.ne', hN_pos.ne', ha₀.ne']; ring)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

end FixedNConvergence

end Papers.arxiv_2604_06525
