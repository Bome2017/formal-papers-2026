module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.VonBahrEsseen
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2606_04416.SampleCriterion

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Stochastic Finite-Net Uniform Convergence via Von Bahr–Esseen

Formalization of stochastic uniform convergence in probability (`MeasureTheory.TendstoInMeasure`)
via the von Bahr–Esseen $(1 + \delta)$-moment inequality and compact finite-net arguments, yielding
uniform convergence of $T_s$, $\mu_{\Gamma, s}$, and $\nu_{\Gamma, s}^2$ to their population
counterparts $\theta$, $\mu_\Gamma$, and $\nu_\Gamma^2$ from Appendix B of Bekerman, Mehta, Hasson,
Robinson, Small, and Fogarty (`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **General stochastic finite-net uniform LLN** (`tendstoInMeasure_sSup_abs_sub_detAvg`):
  uniform convergence in probability on any compact metric domain under $(1 + \delta)$-moment
  envelope and Lipschitz bounds.
- **Uniform convergence of sample moments** (`tendstoInMeasure_sSup_sampleScoreAvg_sub_pop`,
  `tendstoInMeasure_sSup_sampleWorstMean_sub_pop`, `tendstoInMeasure_sSup_sampleWorstVar_sub_pop`):
  stochastic uniform convergence of $T_s \xrightarrow{p} \theta$,
  $\mu_{\Gamma, s} \xrightarrow{p} \mu_\Gamma$, and $\nu_{\Gamma, s}^2 \xrightarrow{p}
  \nu_\Gamma^2$.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Appendix B (lines 1466--1636).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Stochastic Finite-Net Uniform Convergence via Von Bahr–Esseen -/

section StochasticFiniteNet

private lemma aemeasurable_sum_finset_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ae_forall_mem_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {Q : ι → Ω → Prop} (hQ : ∀ i ∈ s, ∀ᵐ ω ∂P, Q i ω) :
    ∀ᵐ ω ∂P, ∀ i ∈ s, Q i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ae_of_all P fun _ _ h ↦ (Finset.notMem_empty _ h).elim
  | @insert a s ha ih =>
    filter_upwards [hQ a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hQ i (Finset.mem_insert_of_mem hi)] with ω hωa hωs i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hωa
    · exact hωs i his

private lemma integrable_sum_finset_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma le_rpow_add_one {u p : ℝ} (hu : 0 ≤ u) (hp : 1 ≤ p) :
    u ≤ u ^ p + 1 := by
  rcases le_or_gt u 1 with hle | hgt
  · linarith [Real.rpow_nonneg hu p]
  · have h1 : u ≤ u ^ p := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hp
    linarith

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]

private lemma exists_finite_net_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {D : Set X} (hD : IsCompact D) {τ : ℝ} (hτ : 0 < τ) :
    ∃ F : Finset X, (↑F : Set X) ⊆ D ∧ ∀ x ∈ D, ∃ q ∈ F, dist x q < τ := by
  classical
  obtain ⟨F, hFD, hcov⟩ := hD.elim_nhds_subcover (fun x ↦ Metric.ball x τ)
    fun x _ ↦ Metric.ball_mem_nhds x hτ
  refine ⟨F, fun q hq ↦ hFD q hq, fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨q, hqF, hxq⟩
  exact ⟨q, hqF, Metric.mem_ball.mp hxq⟩

/-- **General stochastic finite-net uniform convergence theorem**: for mutually independent
random elements `ξ i` and a family `g i : X → Ξ i → ℝ` on a compact nonempty metric set `D`
satisfying $(1 + \delta)$-moment envelope and Lipschitz bounds ($\delta \in (0, 1]$), the
supremum deviation between the empirical average and its deterministic expectation over `S n`
converges to `0` in probability (`TendstoInMeasure`) as `(S n).card → ∞`. -/
theorem tendstoInMeasure_sSup_abs_sub_detAvg
    {Ω ι X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℕ → Finset ι) (hS_ne : ∀ n, (S n).Nonempty)
    (hS_card : Tendsto (fun n ↦ (S n).card) atTop atTop)
    {D : Set X} (hD : IsCompact D) (hDne : D.Nonempty)
    (ξ : ∀ i : ι, Ω → Ξ i) (hξ_meas : ∀ i, Measurable (ξ i)) (hξ_indep : iIndepFun ξ P)
    (g : ∀ i : ι, X → Ξ i → ℝ)
    (hg_meas : ∀ i, ∀ x ∈ D, Measurable (g i x))
    {δ C_lip : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (M L : ι → Ω → ℝ)
    (hM_nonneg : ∀ i ω, 0 ≤ M i ω)
    (hM_int : ∀ i, Integrable (fun ω ↦ (M i ω) ^ (1 + δ)) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ∀ x ∈ D, |g i x (ξ i ω)| ≤ M i ω)
    (hL_nonneg : ∀ i ω, 0 ≤ L i ω)
    (hL_int : ∀ i, Integrable (fun ω ↦ (L i ω) ^ (1 + δ)) P)
    (hLip : ∀ i, ∀ᵐ ω ∂P, ∀ x ∈ D, ∀ y ∈ D,
      |g i x (ξ i ω) - g i y (ξ i ω)| ≤ C_lip * L i ω * dist x y)
    (hM_mom : ∃ C_M : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (M i ω) ^ (1 + δ) ∂P ≤ C_M)
    (hL_mom : ∃ C_L : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L i ω) ^ (1 + δ) ∂P ≤ C_L) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((fun x ↦
        |((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, g i x (ξ i ω) -
          ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω', g i x (ξ i ω') ∂P|) '' D))
      atTop (fun _ ↦ (0 : ℝ)) := by
  set p : ℝ := 1 + δ
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp2 : p ≤ 2 := by dsimp [p]; linarith
  have hM_L1 : ∀ i, Integrable (M i) P :=
    fun i ↦ integrable_of_nonneg_rpow_integrable P (hM_nonneg i) hp1.le (hM_int i)
  have hL_L1 : ∀ i, Integrable (L i) P :=
    fun i ↦ integrable_of_nonneg_rpow_integrable P (hL_nonneg i) hp1.le (hL_int i)
  have hg_int : ∀ i, ∀ x ∈ D, Integrable (fun ω ↦ g i x (ξ i ω)) P := by
    intro i x hx
    exact (hM_L1 i).mono' ((hg_meas i x hx).comp (hξ_meas i)).aestronglyMeasurable
      ((hbound i).mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω x hx)
  obtain ⟨C_M, hCM⟩ := hM_mom
  obtain ⟨C_L, hCL⟩ := hL_mom
  set K_M : ℝ := max 1 C_M
  set K_L : ℝ := max 0 C_L + 1
  have hKM_pos : 0 < K_M := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_M)
  have hKL_pos : 0 < K_L := by dsimp [K_L]; positivity
  let f_n : ℕ → X → Ω → ℝ := fun n x ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, g i x (ξ i ω)
  let fbar_n : ℕ → X → ℝ := fun n x ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω', g i x (ξ i ω') ∂P
  let Lbar_n : ℕ → Ω → ℝ := fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, L i ω
  have hELbar_le : ∀ n, ∫ ω, Lbar_n n ω ∂P ≤ K_L := by
    intro n
    have hsum : ∫ ω, Lbar_n n ω ∂P = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, L i ω ∂P := by
      dsimp [Lbar_n]
      rw [integral_const_mul, integral_sum_finset_real (S n) fun i _ ↦ hL_L1 i]
    rw [hsum]
    have hcard_pos : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr (hS_ne n).card_pos
    have hi_le : ∀ i ∈ S n, ∫ ω, L i ω ∂P ≤ ∫ ω, (L i ω) ^ p ∂P + 1 := fun i _ ↦ by
      calc ∫ ω, L i ω ∂P ≤ ∫ ω, ((L i ω) ^ p + 1) ∂P :=
            integral_mono (hL_L1 i) ((hL_int i).add (integrable_const 1))
              fun ω ↦ le_rpow_add_one (hL_nonneg i ω) hp1.le
        _ = ∫ ω, (L i ω) ^ p ∂P + 1 := by
            rw [integral_add (hL_int i) (integrable_const 1), integral_const, probReal_univ,
              one_smul]
    calc ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, L i ω ∂P
        ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, (∫ ω, (L i ω) ^ p ∂P + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi_le) (inv_nonneg.mpr hcard_pos.le)
      _ = ((S n).card : ℝ)⁻¹ * (∑ i ∈ S n, ∫ ω, (L i ω) ^ p ∂P) + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add,
            inv_mul_cancel₀ hcard_pos.ne']
      _ ≤ C_L + 1 := by linarith [hCL n]
      _ ≤ K_L := by dsimp [K_L]; linarith [le_max_right (0 : ℝ) C_L]
  have hpoint_tendsto : ∀ x ∈ D, ∀ r > 0,
      Tendsto (fun n ↦ P.real {ω | r ≤ |f_n n x ω - fbar_n n x|}) atTop (nhds 0) := by
    intro x hx r hr
    let Y : ι → Ω → ℝ := fun i ω ↦ g i x (ξ i ω) - ∫ ω', g i x (ξ i ω') ∂P
    have hY_indep : iIndepFun Y P :=
      hξ_indep.comp (fun i z ↦ g i x z - ∫ ω', g i x (ξ i ω') ∂P)
        fun i ↦ (hg_meas i x hx).sub measurable_const
    have hY_meas : ∀ i, AEMeasurable (Y i) P :=
      fun i ↦ (((hg_meas i x hx).comp (hξ_meas i)).sub measurable_const).aemeasurable
    have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
      dsimp [Y]
      rw [integral_sub (hg_int i x hx) (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self]
    have hY_rpow_bound : ∀ i, ∀ᵐ ω ∂P,
        |Y i ω| ^ p ≤ (2 : ℝ) ^ p * ((M i ω) ^ p + (∫ ω', M i ω' ∂P) ^ p) := by
      intro i
      have hEM_le : |∫ ω', g i x (ξ i ω') ∂P| ≤ ∫ ω', M i ω' ∂P := by
        calc |∫ ω', g i x (ξ i ω') ∂P|
            ≤ ∫ ω', |g i x (ξ i ω')| ∂P := by
              simpa using norm_integral_le_integral_norm (fun ω' ↦ g i x (ξ i ω'))
          _ ≤ ∫ ω', M i ω' ∂P := integral_mono_ae (hg_int i x hx).abs (hM_L1 i)
              ((hbound i).mono fun ω' hω' ↦ hω' x hx)
      filter_upwards [hbound i] with ω hω
      have htri : |Y i ω| ≤ M i ω + ∫ ω', M i ω' ∂P := by
        dsimp [Y]
        calc |g i x (ξ i ω) - ∫ ω', g i x (ξ i ω') ∂P|
            ≤ |g i x (ξ i ω)| + |∫ ω', g i x (ξ i ω') ∂P| := abs_sub _ _
          _ ≤ M i ω + ∫ ω', M i ω' ∂P := add_le_add (hω x hx) hEM_le
      have hEM_nonneg : 0 ≤ ∫ ω', M i ω' ∂P := integral_nonneg (hM_nonneg i)
      exact (Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)).trans
        (add_rpow_le_two_rpow_mul (hM_nonneg i ω) hEM_nonneg (by linarith))
    have hY_int : ∀ i, Integrable (fun ω ↦ |Y i ω| ^ p) P := by
      intro i
      have haesm : AEStronglyMeasurable (fun ω ↦ |Y i ω| ^ p) P :=
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp_aemeasurable
          (hY_meas i)).aestronglyMeasurable
      refine (((hM_int i).add (integrable_const ((∫ ω', M i ω' ∂P) ^ p))).const_mul
        ((2 : ℝ) ^ p)).mono' haesm ?_
      filter_upwards [hY_rpow_bound i] with ω hω
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hY_mom_i : ∀ i, ∫ ω, |Y i ω| ^ p ∂P ≤ (2 : ℝ) ^ (p + 1) * ∫ ω, (M i ω) ^ p ∂P := by
      intro i
      have hcont_rpow : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Ici (0 : ℝ)) :=
        continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
      have hjensen : (∫ ω, M i ω ∂P) ^ p ≤ ∫ ω, (M i ω) ^ p ∂P :=
        (convexOn_rpow hp1.le).map_integral_le hcont_rpow isClosed_Ici
          (ae_of_all P fun ω ↦ hM_nonneg i ω) (hM_L1 i) (hM_int i)
      calc ∫ ω, |Y i ω| ^ p ∂P
          ≤ ∫ ω, (2 : ℝ) ^ p * ((M i ω) ^ p + (∫ ω', M i ω' ∂P) ^ p) ∂P :=
            integral_mono_ae (hY_int i)
              (((hM_int i).add (integrable_const ((∫ ω', M i ω' ∂P) ^ p))).const_mul _)
              (hY_rpow_bound i)
        _ = (2 : ℝ) ^ p * (∫ ω, (M i ω) ^ p ∂P + (∫ ω', M i ω' ∂P) ^ p) := by
            rw [integral_const_mul, integral_add (hM_int i)
              (integrable_const ((∫ ω', M i ω' ∂P) ^ p)), integral_const, probReal_univ, one_smul]
        _ ≤ (2 : ℝ) ^ p * (2 * ∫ ω, (M i ω) ^ p ∂P) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two p)
        _ = (2 : ℝ) ^ (p + 1) * ∫ ω, (M i ω) ^ p ∂P := by
            rw [← mul_assoc, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    have hmarkov : ∀ n, P.real {ω | r ≤ |f_n n x ω - fbar_n n x|} ≤
        (8 * K_M / r ^ p) * ((S n).card : ℝ) ^ (-δ) := by
      intro n
      have hcard_pos : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr (hS_ne n).card_pos
      have hdiff_eq : ∀ ω, f_n n x ω - fbar_n n x = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, Y i ω := by
        intro ω; dsimp [f_n, fbar_n, Y]; rw [Finset.sum_sub_distrib, mul_sub]
      have hvbe := hY_indep.integral_abs_sum_rpow_le (s := S n) hp1 hp2
        (fun i _ ↦ hY_meas i) (fun i _ ↦ hY_int i) (fun i _ ↦ hY_mean i)
      have hsum_int : Integrable (fun ω ↦ |∑ i ∈ S n, Y i ω| ^ p) P := by
        have hsum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ S n, Y i ω) P :=
          aemeasurable_sum_finset_real (S n) fun i _ ↦ hY_meas i
        have haesm : AEStronglyMeasurable (fun ω ↦ |∑ i ∈ S n, Y i ω| ^ p) P :=
          ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp_aemeasurable
            hsum_meas).aestronglyMeasurable
        refine ((integrable_sum_finset_real (S n) fun i _ ↦ hY_int i).const_mul
          (((S n).card : ℝ) ^ p)).mono' haesm (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (S n) (fun i ↦ |Y i ω|) (hS_ne n)
        have htri : |∑ i ∈ S n, Y i ω| ≤ ((S n).card : ℝ) * |Y i₀ ω| := by
          calc |∑ i ∈ S n, Y i ω| ≤ ∑ i ∈ S n, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ S n, |Y i₀ ω| := Finset.sum_le_sum fun i hi ↦ hmax i hi
            _ = ((S n).card : ℝ) * |Y i₀ ω| := by rw [Finset.sum_const, nsmul_eq_mul]
        calc |∑ i ∈ S n, Y i ω| ^ p
            ≤ (((S n).card : ℝ) * |Y i₀ ω|) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)
          _ = ((S n).card : ℝ) ^ p * |Y i₀ ω| ^ p :=
              Real.mul_rpow hcard_pos.le (abs_nonneg _)
          _ ≤ ((S n).card : ℝ) ^ p * ∑ i ∈ S n, |Y i ω| ^ p :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun i ↦ |Y i ω| ^ p)
                  (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (Y i ω)) p) hi₀)
                (Real.rpow_nonneg hcard_pos.le p)
      have havg_rpow : ∀ ω, |f_n n x ω - fbar_n n x| ^ p =
          (((S n).card : ℝ) ^ p)⁻¹ * |∑ i ∈ S n, Y i ω| ^ p := fun ω ↦ by
        rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos),
          Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) (abs_nonneg _), Real.inv_rpow hcard_pos.le]
      have havg_int : Integrable (fun ω ↦ |f_n n x ω - fbar_n n x| ^ p) P := by
        simp_rw [havg_rpow]; exact hsum_int.const_mul _
      have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr p
      have hsub_ev : {ω | r ≤ |f_n n x ω - fbar_n n x|} ⊆
          {ω | r ^ p ≤ |f_n n x ω - fbar_n n x| ^ p} :=
        fun ω hω ↦ Real.rpow_le_rpow hr.le hω (by linarith)
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p) havg_int (r ^ p)
      have hint_bound : ∫ ω, |f_n n x ω - fbar_n n x| ^ p ∂P ≤
          8 * K_M * ((S n).card : ℝ) ^ (-δ) := by
        simp_rw [havg_rpow]; rw [integral_const_mul]
        have h2pow : (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p + 1) = 8 := by
          rw [← Real.rpow_add zero_lt_two, show (2 - p + (p + 1) : ℝ) = 3 by ring]
          norm_num
        have hsum_Y : ∑ i ∈ S n, ∫ ω, |Y i ω| ^ p ∂P ≤
            (2 : ℝ) ^ (p + 1) * (((S n).card : ℝ) * K_M) := by
          calc ∑ i ∈ S n, ∫ ω, |Y i ω| ^ p ∂P
              ≤ ∑ i ∈ S n, (2 : ℝ) ^ (p + 1) * ∫ ω, (M i ω) ^ p ∂P :=
                Finset.sum_le_sum fun i _ ↦ hY_mom_i i
            _ = (2 : ℝ) ^ (p + 1) * ∑ i ∈ S n, ∫ ω, (M i ω) ^ p ∂P := (Finset.mul_sum _ _ _).symm
            _ = (2 : ℝ) ^ (p + 1) *
                  (((S n).card : ℝ) * (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (M i ω) ^ p ∂P)) := by
                rw [← mul_assoc (((S n).card : ℝ)), mul_inv_cancel₀ hcard_pos.ne', one_mul]
            _ ≤ (2 : ℝ) ^ (p + 1) * (((S n).card : ℝ) * K_M) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ((hCM n).trans (le_max_right 1 C_M)) hcard_pos.le)
                  (Real.rpow_nonneg zero_le_two _)
        have hcard_exp : (((S n).card : ℝ) ^ p)⁻¹ * ((S n).card : ℝ) =
            ((S n).card : ℝ) ^ (-δ) := by
          rw [← Real.rpow_neg hcard_pos.le]
          conv_lhs => arg 2; rw [← Real.rpow_one ((S n).card : ℝ)]
          rw [← Real.rpow_add hcard_pos]
          congr 1; dsimp [p]; ring
        calc (((S n).card : ℝ) ^ p)⁻¹ * ∫ ω, |∑ i ∈ S n, Y i ω| ^ p ∂P
            ≤ (((S n).card : ℝ) ^ p)⁻¹ *
                ((2 : ℝ) ^ (2 - p) * ∑ i ∈ S n, ∫ ω, |Y i ω| ^ p ∂P) :=
              mul_le_mul_of_nonneg_left hvbe
                (inv_nonneg.mpr (Real.rpow_nonneg hcard_pos.le p))
          _ ≤ (((S n).card : ℝ) ^ p)⁻¹ *
                ((2 : ℝ) ^ (2 - p) * ((2 : ℝ) ^ (p + 1) * (((S n).card : ℝ) * K_M))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_Y (Real.rpow_nonneg zero_le_two _))
                (inv_nonneg.mpr (Real.rpow_nonneg hcard_pos.le p))
          _ = ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p + 1)) * K_M *
                ((((S n).card : ℝ) ^ p)⁻¹ * ((S n).card : ℝ)) := by ring
          _ = 8 * K_M * ((S n).card : ℝ) ^ (-δ) := by rw [h2pow, hcard_exp]
      calc P.real {ω | r ≤ |f_n n x ω - fbar_n n x|}
          ≤ P.real {ω | r ^ p ≤ |f_n n x ω - fbar_n n x| ^ p} := measureReal_mono hsub_ev
        _ ≤ (∫ ω, |f_n n x ω - fbar_n n x| ^ p ∂P) / r ^ p := (le_div_iff₀' hrp_pos).mpr hmk
        _ ≤ (8 * K_M * ((S n).card : ℝ) ^ (-δ)) / r ^ p :=
            div_le_div_of_nonneg_right hint_bound hrp_pos.le
        _ = (8 * K_M / r ^ p) * ((S n).card : ℝ) ^ (-δ) := by ring
    have htend0 : Tendsto (fun n ↦ (8 * K_M / r ^ p) * ((S n).card : ℝ) ^ (-δ))
        atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop hδ0).comp (tendsto_natCast_atTop_atTop.comp hS_card))
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hmarkov htend0
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  set M_L : ℝ := 4 * K_L / η
  have hML_pos : 0 < M_L := by dsimp [M_L]; positivity
  set C1 : ℝ := max 1 C_lip
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_lip)
  set τ : ℝ := ε / (3 * (C1 * (M_L + K_L)))
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨F, hFD, hFnet⟩ := exists_finite_net_of_isCompact hD hτ_pos
  have hFsum_tendsto :
      Tendsto (fun n ↦ ∑ q ∈ F, P.real {ω | ε / 3 ≤ |f_n n q ω - fbar_n n q|})
        atTop (nhds 0) :=
    tendsto_sum_finset_zero F fun q hq ↦ hpoint_tendsto q (hFD hq) (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hFsum_tendsto (η / 2) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let G_n : Set Ω := {ω | ∀ i ∈ S n,
    (∀ x ∈ D, ∀ y ∈ D, |g i x (ξ i ω) - g i y (ξ i ω)| ≤ C_lip * L i ω * dist x y) ∧
      (∀ x ∈ D, |g i x (ξ i ω)| ≤ M i ω)}
  have hGn_ae : ∀ᵐ ω ∂P, ω ∈ G_n :=
    ae_forall_mem_finset (S n) fun i _ ↦ (hLip i).and (hbound i)
  have hGn_compl_zero : P G_nᶜ = 0 := ae_iff.mp hGn_ae
  have hdet_lip : ∀ x ∈ D, ∀ y ∈ D,
      |fbar_n n x - fbar_n n y| ≤ C1 * (∫ ω, Lbar_n n ω ∂P) * dist x y := by
    intro x hx y hy
    have hcard_pos : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr (hS_ne n).card_pos
    have hdiff : fbar_n n x - fbar_n n y =
        ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (g i x (ξ i ω) - g i y (ξ i ω)) ∂P := by
      dsimp [fbar_n]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (integral_sub (hg_int i x hx) (hg_int i y hy)).symm
    have hEL : ∫ ω, Lbar_n n ω ∂P = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, L i ω ∂P := by
      dsimp [Lbar_n]; rw [integral_const_mul, integral_sum_finset_real (S n) fun i _ ↦ hL_L1 i]
    rw [hdiff, hEL, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    have hsum_le : |∑ i ∈ S n, ∫ ω, (g i x (ξ i ω) - g i y (ξ i ω)) ∂P| ≤
        ∑ i ∈ S n, C1 * (∫ ω, L i ω ∂P) * dist x y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      calc |∫ ω, (g i x (ξ i ω) - g i y (ξ i ω)) ∂P|
          ≤ ∫ ω, |g i x (ξ i ω) - g i y (ξ i ω)| ∂P := by
            simpa using norm_integral_le_integral_norm (fun ω ↦ g i x (ξ i ω) - g i y (ξ i ω))
        _ ≤ ∫ ω, C1 * L i ω * dist x y ∂P :=
            integral_mono_ae ((hg_int i x hx).sub (hg_int i y hy)).abs
              (((hL_L1 i).const_mul C1).mul_const (dist x y))
              ((hLip i).mono fun ω hω ↦ (hω x hx y hy).trans
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right 1 C_lip) (hL_nonneg i ω)) dist_nonneg))
        _ = C1 * (∫ ω, L i ω ∂P) * dist x y := by
            simp_rw [mul_assoc C1 _ (dist x y)]
            rw [integral_const_mul, integral_mul_const]
    calc ((S n).card : ℝ)⁻¹ * |∑ i ∈ S n, ∫ ω, (g i x (ξ i ω) - g i y (ξ i ω)) ∂P|
        ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, C1 * (∫ ω, L i ω ∂P) * dist x y :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      _ = C1 * (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, L i ω ∂P) * dist x y := by
          simp_rw [mul_assoc C1 _ (dist x y), ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hsubset :
      {ω | ε ≤ ‖sSup ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D) - 0‖} ⊆
        G_nᶜ ∪ ({ω | M_L ≤ Lbar_n n ω} ∪ ⋃ q ∈ F, {ω | ε / 3 ≤ |f_n n q ω - fbar_n n q|}) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      exists_prop, not_or, not_exists, not_and, not_le] at hnot
    rcases hnot with ⟨hωG_not, hLlt, hFlt⟩
    have hωG : ω ∈ G_n := Classical.not_not.mp hωG_not
    have hcard_pos : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr (hS_ne n).card_pos
    have hfn_cont_bdd : BddAbove ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D) := by
      refine ⟨((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, (M i ω + ∫ ω', M i ω' ∂P), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx_b : ∀ i ∈ S n, |g i x (ξ i ω)| ≤ M i ω := fun i hi ↦ (hωG i hi).2 x hx
      have hEx_b : ∀ i ∈ S n, |∫ ω', g i x (ξ i ω') ∂P| ≤ ∫ ω', M i ω' ∂P := fun i _ ↦ by
        have hni : |∫ ω', g i x (ξ i ω') ∂P| ≤ ∫ ω', |g i x (ξ i ω')| ∂P := by
          simpa using norm_integral_le_integral_norm (fun ω' ↦ g i x (ξ i ω'))
        exact hni.trans
          (integral_mono_ae (hg_int i x hx).abs (hM_L1 i) ((hbound i).mono fun ω' hω' ↦ hω' x hx))
      dsimp [f_n, fbar_n]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i hi ↦ (abs_sub _ _).trans (add_le_add (hx_b i hi) (hEx_b i hi))))
        (inv_nonneg.mpr hcard_pos.le)
    have hall_le : ∀ x ∈ D, |f_n n x ω - fbar_n n x| ≤ 2 * ε / 3 := by
      intro x hx
      obtain ⟨q, hqF, hdist⟩ := hFnet x hx
      have hfn_lip : |f_n n x ω - f_n n q ω| ≤ C1 * Lbar_n n ω * dist x q := by
        dsimp [f_n, Lbar_n]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
        have hsum_lip : |∑ i ∈ S n, (g i x (ξ i ω) - g i q (ξ i ω))| ≤
            ∑ i ∈ S n, C1 * L i ω * dist x q :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
            ((hωG i hi).1 x hx q (hFD hqF)).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right 1 C_lip) (hL_nonneg i ω)) dist_nonneg))
        calc ((S n).card : ℝ)⁻¹ * |∑ i ∈ S n, (g i x (ξ i ω) - g i q (ξ i ω))|
            ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, C1 * L i ω * dist x q :=
              mul_le_mul_of_nonneg_left hsum_lip (inv_nonneg.mpr hcard_pos.le)
          _ = C1 * (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, L i ω) * dist x q := by
              simp_rw [mul_assoc C1 _ (dist x q), ← Finset.mul_sum, ← Finset.sum_mul]; ring
      have hfbar_lip := hdet_lip x hx q (hFD hqF)
      have hlip_sum : C1 * Lbar_n n ω * dist x q + C1 * (∫ ω', Lbar_n n ω' ∂P) * dist x q ≤
          ε / 3 := by
        calc C1 * Lbar_n n ω * dist x q + C1 * (∫ ω', Lbar_n n ω' ∂P) * dist x q
            = C1 * (Lbar_n n ω + ∫ ω', Lbar_n n ω' ∂P) * dist x q := by ring
          _ ≤ C1 * (M_L + K_L) * τ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hLlt.le (hELbar_le n)) hC1_pos.le)
                hdist.le dist_nonneg (by positivity)
          _ = ε / 3 := by
              dsimp [τ]
              have hne : C1 * (M_L + K_L) ≠ 0 := by positivity
              field_simp [hne]
      have htri : |f_n n x ω - fbar_n n x| ≤
          |f_n n x ω - f_n n q ω| + |f_n n q ω - fbar_n n q| + |fbar_n n q - fbar_n n x| := by
        have hid : f_n n x ω - fbar_n n x =
            (f_n n x ω - f_n n q ω) + (f_n n q ω - fbar_n n q) + (fbar_n n q - fbar_n n x) := by
          ring
        rw [hid]
        linarith [abs_add_le (f_n n x ω - f_n n q ω + (f_n n q ω - fbar_n n q))
          (fbar_n n q - fbar_n n x),
          abs_add_le (f_n n x ω - f_n n q ω) (f_n n q ω - fbar_n n q)]
      rw [abs_sub_comm (fbar_n n q) (fbar_n n x)] at htri
      linarith [hFlt q hqF]
    have hsup_le : sSup ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D) ≤ 2 * ε / 3 :=
      csSup_le (hDne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hall_le x hx
    have hsup_nonneg : 0 ≤ sSup ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D) := by
      obtain ⟨x₀, hx₀⟩ := id hDne
      exact (abs_nonneg _).trans (le_csSup hfn_cont_bdd ⟨x₀, hx₀, rfl⟩)
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg hsup_nonneg] at hω
    linarith
  have hLbar_prob : P.real {ω | M_L ≤ Lbar_n n ω} ≤ η / 4 := by
    have hLbar_int : Integrable (Lbar_n n) P :=
      (integrable_sum_finset_real (S n) fun i _ ↦ hL_L1 i).const_mul _
    have hLbar_nonneg : 0 ≤ᵐ[P] Lbar_n n := ae_of_all P fun ω ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ hL_nonneg i ω)
    have hmk := mul_meas_ge_le_integral_of_nonneg hLbar_nonneg hLbar_int M_L
    have hle : P.real {ω | M_L ≤ Lbar_n n ω} ≤ K_L / M_L :=
      ((le_div_iff₀' hML_pos).mpr hmk).trans (div_le_div_of_nonneg_right (hELbar_le n) hML_pos.le)
    have heq : K_L / M_L = η / 4 := by
      dsimp [M_L]; field_simp [hKL_pos.ne', hη.ne']
    exact hle.trans_eq heq
  have hGn_real : P.real G_nᶜ = 0 := by simp [measureReal_def, hGn_compl_zero]
  have hF_lt : ∑ q ∈ F, P.real {ω | ε / 3 ≤ |f_n n q ω - fbar_n n q|} < η / 2 := by
    have hd := hN₀ n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)] at hd
    exact hd
  have hmono : P.real {ω | ε ≤ ‖sSup ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D) - 0‖} ≤
      P.real (G_nᶜ ∪ ({ω | M_L ≤ Lbar_n n ω} ∪
        ⋃ q ∈ F, {ω | ε / 3 ≤ |f_n n q ω - fbar_n n q|})) := measureReal_mono hsubset
  have hunion1 := measureReal_union_le (μ := P) G_nᶜ
    ({ω | M_L ≤ Lbar_n n ω} ∪ ⋃ q ∈ F, {ω | ε / 3 ≤ |f_n n q ω - fbar_n n q|})
  have hunion2 := measureReal_union_le (μ := P) {ω | M_L ≤ Lbar_n n ω}
    (⋃ q ∈ F, {ω | ε / 3 ≤ |f_n n q ω - fbar_n n q|})
  have hbi := measureReal_biUnion_finset_le (μ := P) F
    fun q ↦ {ω | ε / 3 ≤ |f_n n q ω - fbar_n n q|}
  linarith

/-- Triangle-inequality combination of stochastic uniform convergence around deterministic averages
and deterministic uniform convergence to a population limit. -/
theorem tendstoInMeasure_sSup_abs_sub_limit_of_uniformOn {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {D : Set X} (hDne : D.Nonempty)
    {f_n : ℕ → X → Ω → ℝ} {fbar_n : ℕ → X → ℝ} {f_lim : X → ℝ}
    (hbdd : ∀ n ω, BddAbove ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D))
    (hstoch : TendstoInMeasure P
      (fun n ω ↦ sSup ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D)) atTop (fun _ ↦ 0))
    (hdet : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D, |fbar_n n x - f_lim x| < ε) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((fun x ↦ |f_n n x ω - f_lim x|) '' D)) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hstoch ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hdet (ε / 3) (by positivity))
  have hthird := hstoch (ε / 3) (by positivity)
  rw [Metric.tendsto_atTop] at hthird ⊢
  intro η hη
  obtain ⟨N₂, hN₂⟩ := hthird η hη
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hdet_lt : ∀ x ∈ D, |fbar_n n x - f_lim x| < ε / 3 := hN₁ n (le_of_max_le_left hn)
  have hsub : {ω | ε ≤ ‖sSup ((fun x ↦ |f_n n x ω - f_lim x|) '' D) - 0‖} ⊆
      {ω | ε / 3 ≤ ‖sSup ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D) - 0‖} := by
    intro ω hω
    obtain ⟨x₀, hx₀⟩ := id hDne
    have h0_st : 0 ≤ sSup ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D) :=
      (abs_nonneg _).trans (le_csSup (hbdd n ω) ⟨x₀, hx₀, rfl⟩)
    have hbdd_lim : BddAbove ((fun x ↦ |f_n n x ω - f_lim x|) '' D) := by
      refine ⟨sSup ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D) + ε / 3, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (abs_sub_le _ _ _).trans (add_le_add (le_csSup (hbdd n ω) ⟨x, hx, rfl⟩)
        (hdet_lt x hx).le)
    have h0_lim : 0 ≤ sSup ((fun x ↦ |f_n n x ω - f_lim x|) '' D) :=
      (abs_nonneg _).trans (le_csSup hbdd_lim ⟨x₀, hx₀, rfl⟩)
    have hsup_le : sSup ((fun x ↦ |f_n n x ω - f_lim x|) '' D) ≤
        sSup ((fun x ↦ |f_n n x ω - fbar_n n x|) '' D) + ε / 3 :=
      csSup_le (hDne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸
        ((abs_sub_le _ _ _).trans (add_le_add (le_csSup (hbdd n ω) ⟨x, hx, rfl⟩)
          (hdet_lt x hx).le))
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg h0_lim,
      Real.norm_of_nonneg h0_st] at hω ⊢
    linarith
  have hd₂ := hN₂ n (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd₂ ⊢
  exact (measureReal_mono hsub).trans_lt hd₂

private lemma tendstoInMeasure_sSup_productAvg_sub_pop
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℕ → Finset ι) (hS_ne : ∀ n, (S n).Nonempty)
    (hS_card : Tendsto (fun n ↦ (S n).card) atTop atTop)
    {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U)
    (ξ : ∀ i : ι, Ω → Ξ i) (hξ_meas : ∀ i, Measurable (ξ i)) (hξ_indep : iIndepFun ξ P)
    (gMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ)
    (hg_meas : ∀ i w Γ, Measurable (gMap i w Γ))
    (hg_cont : ∀ i z, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ gMap i p.1 p.2 z)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (M L : ι → Ω → ℝ)
    (hM_nonneg : ∀ i ω, 0 ≤ M i ω) (hM_int : ∀ i, Integrable (fun ω ↦ (M i ω) ^ (1 + δ)) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      |gMap i w Γ (ξ i ω)| ≤ M i ω)
    (hL_nonneg : ∀ i ω, 0 ≤ L i ω) (hL_int : ∀ i, Integrable (fun ω ↦ (L i ω) ^ (1 + δ)) P)
    (hLip : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      ∀ w' ∈ probSimplex K, ∀ Γ' ∈ Set.Icc Γ_L Γ_U,
        |gMap i w Γ (ξ i ω) - gMap i w' Γ' (ξ i ω)| ≤ L i ω * (‖w - w'‖ + |Γ - Γ'|))
    (hM_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (M i ω) ^ (1 + δ) ∂P ≤ C)
    (hL_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L i ω) ^ (1 + δ) ∂P ≤ C)
    (f_lim : EuclideanSpace ℝ (Fin K) → ℝ → ℝ)
    (hpt : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      Tendsto (fun n ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, gMap i w Γ (ξ i ω) ∂P)
        atTop (nhds (f_lim w Γ))) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, gMap i p.1 p.2 (ξ i ω) -
          f_lim p.1 p.2|) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)))
      atTop (fun _ ↦ 0) := by
  let g_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ gMap i w Γ (ξ i ω)
  let D : Set (EuclideanSpace ℝ (Fin K) × ℝ) := probSimplex K ×ˢ Set.Icc Γ_L Γ_U
  have hD_comp : IsCompact D := (isCompact_probSimplex K).prod isCompact_Icc
  have hD_ne : D.Nonempty := (probSimplex_nonempty hK).prod ⟨Γ_L, left_mem_Icc.mpr hΓ⟩
  have hstoch : TendstoInMeasure P
      (fun n ω ↦ sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, g_i i p.1 p.2 ω -
          detWorstMean P S g_i n p.1 p.2|) '' D))
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_sSup_abs_sub_detAvg P S hS_ne hS_card hD_comp hD_ne
      ξ hξ_meas hξ_indep (fun i p z ↦ gMap i p.1 p.2 z)
      (fun i p _ ↦ hg_meas i p.1 p.2) hδ0 hδ1 (C_lip := 2)
      M L hM_nonneg hM_int
      (fun i ↦ (hbound i).mono fun ω hω p hp ↦ hω p.1 hp.1 p.2 hp.2)
      hL_nonneg hL_int
      (fun i ↦ (hLip i).mono fun ω hω p hp q hq ↦ by
        have h1 : ‖p.1 - q.1‖ ≤ dist p q := dist_eq_norm p.1 q.1 ▸ le_max_left _ _
        have h2 : |p.2 - q.2| ≤ dist p q := Real.dist_eq p.2 q.2 ▸ le_max_right _ _
        calc |gMap i p.1 p.2 (ξ i ω) - gMap i q.1 q.2 (ξ i ω)|
            ≤ L i ω * (‖p.1 - q.1‖ + |p.2 - q.2|) := hω p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2
          _ ≤ L i ω * (2 * dist p q) := mul_le_mul_of_nonneg_left (by linarith) (hL_nonneg i ω)
          _ = 2 * L i ω * dist p q := by ring)
      hM_mom hL_mom
  have hdet := detWorstMean_tendsto_uniformOn P S hS_ne g_i M L hδ0
    (fun i w Γ ↦ ((hg_meas i w Γ).comp (hξ_meas i)).aestronglyMeasurable)
    hM_nonneg hM_int hbound hL_nonneg hL_int hLip hL_mom hpt
  have hdet_cont : ∀ n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      detWorstMean P S g_i n p.1 p.2) D := by
    intro n
    have hM_L1 : ∀ i, Integrable (M i) P :=
      fun i ↦ integrable_of_nonneg_rpow_integrable P (hM_nonneg i) (by linarith) (hM_int i)
    have hL_L1 : ∀ i, Integrable (L i) P :=
      fun i ↦ integrable_of_nonneg_rpow_integrable P (hL_nonneg i) (by linarith) (hL_int i)
    refine Metric.continuousOn_iff.mpr fun p hp r hr ↦ ?_
    set B : ℝ := max 1 (2 * (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, L i ω ∂P))
    refine ⟨r / (2 * B), by positivity, fun q hq hqp ↦ ?_⟩
    rw [Real.dist_eq, detWorstMean_apply, detWorstMean_apply, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum_le : |∑ i ∈ S n, (∫ ω, g_i i q.1 q.2 ω ∂P - ∫ ω, g_i i p.1 p.2 ω ∂P)| ≤
        ∑ i ∈ S n, (∫ ω, L i ω ∂P) * (2 * dist q p) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hint_q : Integrable (fun ω ↦ g_i i q.1 q.2 ω) P :=
        (hM_L1 i).mono' (((hg_meas i q.1 q.2).comp (hξ_meas i)).aestronglyMeasurable)
          ((hbound i).mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω q.1 hq.1 q.2 hq.2)
      have hint_p : Integrable (fun ω ↦ g_i i p.1 p.2 ω) P :=
        (hM_L1 i).mono' (((hg_meas i p.1 p.2).comp (hξ_meas i)).aestronglyMeasurable)
          ((hbound i).mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω p.1 hp.1 p.2 hp.2)
      rw [← integral_sub hint_q hint_p]
      have hdist_le : ‖q.1 - p.1‖ + |q.2 - p.2| ≤ 2 * dist q p := by
        have h1 : ‖q.1 - p.1‖ ≤ dist q p := dist_eq_norm q.1 p.1 ▸ le_max_left _ _
        have h2 : |q.2 - p.2| ≤ dist q p := Real.dist_eq q.2 p.2 ▸ le_max_right _ _
        linarith
      calc |∫ ω, (g_i i q.1 q.2 ω - g_i i p.1 p.2 ω) ∂P|
          ≤ ∫ ω, |g_i i q.1 q.2 ω - g_i i p.1 p.2 ω| ∂P := by
            simpa using norm_integral_le_integral_norm
              (fun ω ↦ g_i i q.1 q.2 ω - g_i i p.1 p.2 ω)
        _ ≤ ∫ ω, L i ω * (2 * dist q p) ∂P :=
            integral_mono_ae (hint_q.sub hint_p).abs ((hL_L1 i).mul_const _)
              ((hLip i).mono fun ω hω ↦
                (hω q.1 hq.1 q.2 hq.2 p.1 hp.1 p.2 hp.2).trans
                  (mul_le_mul_of_nonneg_left hdist_le (hL_nonneg i ω)))
        _ = (∫ ω, L i ω ∂P) * (2 * dist q p) := integral_mul_const _ _
    calc ((S n).card : ℝ)⁻¹ * |∑ i ∈ S n, (∫ ω, g_i i q.1 q.2 ω ∂P - ∫ ω, g_i i p.1 p.2 ω ∂P)|
        ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, (∫ ω, L i ω ∂P) * (2 * dist q p) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = dist q p * (2 * (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, L i ω ∂P)) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ dist q p * B := mul_le_mul_of_nonneg_left (le_max_right 1 _) dist_nonneg
      _ < (r / (2 * B)) * B :=
          mul_lt_mul_of_pos_right hqp (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
      _ = r / 2 := by
          have hBne : B ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'
          field_simp [hBne]
      _ < r := by linarith
  exact tendstoInMeasure_sSup_abs_sub_limit_of_uniformOn hD_ne
    (fun n ω ↦ hD_comp.bddAbove_image (((continuousOn_const.mul
      (continuousOn_sum_finset_real (S n) fun i _ ↦ hg_cont i (ξ i ω))).sub (hdet_cont n)).abs))
    hstoch fun ε hε ↦ (hdet ε hε).mono fun n hn p hp ↦ hn p.1 hp.1 p.2 hp.2

/-- Uniform convergence in probability of `sampleScoreAvg` to the population score $\theta$ on
`probSimplex K` under `DesignSensitivityRegularity` and `SampleSensitivityRegularity`. -/
theorem tendstoInMeasure_sSup_sampleScoreAvg_sub_pop
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_crit : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1 : DesignSensitivityRegularity P S Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2 : SampleSensitivityRegularity P S Γ_L Γ_U c_crit ξ scoreMap meanMap varMap νSq) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((fun w ↦
        |sampleScoreAvg S (fun i ω' ↦ scoreMap i (ξ i ω')) n w ω - θ w|) '' probSimplex K))
      atTop (fun _ ↦ 0) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  have hT_aem : ∀ i, AEStronglyMeasurable (T_i i) P :=
    fun i ↦ ((hA2.hscore_meas i).comp (hA2.hξ_meas i)).aestronglyMeasurable
  have hT_L1 : ∀ i, Integrable (fun ω ↦ ‖T_i i ω‖) P :=
    fun i ↦ integrable_of_nonneg_rpow_integrable P (fun _ ↦ norm_nonneg _)
      (by linarith [hA2.hδ_pos]) (hA2.hT_int i)
  have hstoch : TendstoInMeasure P
      (fun n ω ↦ sSup ((fun w ↦
        |sampleScoreAvg S T_i n w ω - detScoreAvg P S T_i n w|) '' probSimplex K))
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_sSup_abs_sub_detAvg P S hA1.hS_ne hA1.hS_card
      (isCompact_probSimplex K) (probSimplex_nonempty hA1.hK) ξ hA2.hξ_meas hA2.hξ_indep
      (fun i w z ↦ ⟪w, scoreMap i z⟫_ℝ)
      (fun i w _ ↦ (continuous_const.inner continuous_id).measurable.comp (hA2.hscore_meas i))
      hA2.hδ_pos hA2.hδ_le_one
      (fun i ω ↦ ‖T_i i ω‖) (fun i ω ↦ ‖T_i i ω‖)
      (fun _ _ ↦ norm_nonneg _) hA2.hT_int
      (fun i ↦ ae_of_all P fun ω w hw ↦ (abs_real_inner_le_norm w (T_i i ω)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_mem_probSimplex hw)))
      (fun _ _ ↦ norm_nonneg _) hA2.hT_int
      (fun i ↦ ae_of_all P fun ω w _ w' _ ↦ by
        rw [← inner_sub_left, one_mul, mul_comm, dist_eq_norm]
        exact abs_real_inner_le_norm (w - w') (T_i i ω))
      hA2.hT_mom hA2.hT_mom
  have hdet := detScoreAvg_tendsto_uniformOn P S hA1.hS_ne T_i hA2.hδ_pos hT_aem
    hA2.hT_int hA2.hT_mom hA1.hθ_pt
  refine tendstoInMeasure_sSup_abs_sub_limit_of_uniformOn (probSimplex_nonempty hA1.hK)
    (fun n ω ↦ ?_) hstoch hdet
  refine ⟨((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, (‖T_i i ω‖ + ∫ ω', ‖T_i i ω'‖ ∂P), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  rw [sampleScoreAvg_apply, detScoreAvg_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hw1 := norm_le_one_of_mem_probSimplex hw
  have h1 : |⟪w, T_i i ω⟫_ℝ| ≤ ‖T_i i ω‖ :=
    (abs_real_inner_le_norm w (T_i i ω)).trans (mul_le_of_le_one_left (norm_nonneg _) hw1)
  have h2 : |∫ ω', ⟪w, T_i i ω'⟫_ℝ ∂P| ≤ ∫ ω', ‖T_i i ω'‖ ∂P := by
    have hint_w : Integrable (fun ω' ↦ ⟪w, T_i i ω'⟫_ℝ) P :=
      (hT_L1 i).mono' ((continuous_const.inner continuous_id).measurable.comp
        ((hA2.hscore_meas i).comp (hA2.hξ_meas i))).aestronglyMeasurable
        (ae_of_all P fun ω' ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm w (T_i i ω')).trans
            (mul_le_of_le_one_left (norm_nonneg _) hw1))
    have hni : |∫ ω', ⟪w, T_i i ω'⟫_ℝ ∂P| ≤ ∫ ω', |⟪w, T_i i ω'⟫_ℝ| ∂P := by
      simpa using norm_integral_le_integral_norm (fun ω' ↦ ⟪w, T_i i ω'⟫_ℝ)
    exact hni.trans (integral_mono hint_w.abs (hT_L1 i) fun ω' ↦
      (abs_real_inner_le_norm w (T_i i ω')).trans (mul_le_of_le_one_left (norm_nonneg _) hw1))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Uniform convergence in probability of `sampleWorstMean` to $\mu$ on
`probSimplex K ×ˢ Set.Icc Γ_L Γ_U` under `DesignSensitivityRegularity` and
`SampleSensitivityRegularity`. -/
theorem tendstoInMeasure_sSup_sampleWorstMean_sub_pop
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_crit : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1 : DesignSensitivityRegularity P S Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2 : SampleSensitivityRegularity P S Γ_L Γ_U c_crit ξ scoreMap meanMap varMap νSq) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleWorstMean S (fun i w Γ ω' ↦ meanMap i w Γ (ξ i ω')) n p.1 p.2 ω -
          μ p.1 p.2|) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)))
      atTop (fun _ ↦ 0) :=
  tendstoInMeasure_sSup_productAvg_sub_pop P S hA1.hS_ne hA1.hS_card hA1.hK hA1.hΓ_lt.le
    ξ hA2.hξ_meas hA2.hξ_indep meanMap hA2.hmean_meas hA2.hmean_cont hA2.hδ_pos hA2.hδ_le_one
    hA2.M_μ hA2.L_μ hA2.hMμ_nonneg hA2.hMμ_int hA2.hμ_bound hA2.hLμ_nonneg hA2.hLμ_int
    hA2.hμ_lip hA2.hMμ_mom hA2.hLμ_mom μ hA1.hμ_pt

/-- Uniform convergence in probability of `sampleWorstVar` to $\nu^2$ on
`probSimplex K ×ˢ Set.Icc Γ_L Γ_U` under `DesignSensitivityRegularity` and
`SampleSensitivityRegularity`. -/
theorem tendstoInMeasure_sSup_sampleWorstVar_sub_pop
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_crit : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1 : DesignSensitivityRegularity P S Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2 : SampleSensitivityRegularity P S Γ_L Γ_U c_crit ξ scoreMap meanMap varMap νSq) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        |sampleWorstVar S (fun i w Γ ω' ↦ varMap i w Γ (ξ i ω')) n p.1 p.2 ω -
          νSq p.1 p.2|) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)))
      atTop (fun _ ↦ 0) :=
  tendstoInMeasure_sSup_productAvg_sub_pop P S hA1.hS_ne hA1.hS_card hA1.hK hA1.hΓ_lt.le
    ξ hA2.hξ_meas hA2.hξ_indep varMap hA2.hvar_meas hA2.hvar_cont hA2.hδ_pos hA2.hδ_le_one
    hA2.M_ν hA2.L_ν hA2.hMν_nonneg hA2.hMν_int hA2.hν_bound hA2.hLν_nonneg hA2.hLν_int
    hA2.hν_lip hA2.hMν_mom hA2.hLν_mom νSq hA1.hν_pt

end StochasticFiniteNet

end

end Papers.arxiv_2606_04416
