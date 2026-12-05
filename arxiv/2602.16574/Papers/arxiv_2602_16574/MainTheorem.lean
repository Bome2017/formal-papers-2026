module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier de Frutos, Julia Novo, "Optimal
   bounds for numerical approximations of finite horizon problems based on dynamic programming
   approach", arXiv:2602.16574, https://arxiv.org/abs/2602.16574. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16574.DiscreteScheme
public import Papers.arxiv_2602_16574.ConsistencyLemma
public import Papers.arxiv_2602_16574.InterpolationAppendix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformSimplicialComplex

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Convex.Integral

/-!
# Main Convergence Error Bounds (Theorem 3, Remark 1, and Joint Non-Vacuity Witness)

Main convergence theorem (Theorem 3 / `\eqref{cota_buena_cons}`), fractional spatial convergence
rate (Remark 1), terminal error at `t = T`, convexity averaging (`(CA)` / `\eqref{mean_f}`–
`\eqref{mean_g_i}`), piecewise-constant surrogate error (`\eqref{fal_1}`–`\eqref{fal_6}`), and a
concrete joint non-vacuity witness on `(0, 1)²` for de Frutos and Novo (`arXiv:2602.16574v1`),
proved under standard Lean axioms. See `finite_horizon_rev.tex`
(Section 4) and `README.md#formalization-notes` for `discreteValueW` consistency.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16574

open FiniteElement MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Terminal Time Error at `t = T` -/

section TerminalError

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- At terminal time `s₀ = T`, the continuous value function equals `g x`. -/
theorem continuousValue_at_T (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) {U : Set Euc[m]} (hU_ne : U.Nonempty) (lam T : ℝ) (x : Euc[d]) :
    continuousValue f L g U lam T T x = g x := by
  have hcost_eq : ∀ u : ℝ → Euc[m], continuousCost f L g lam T T x u = g x := fun u ↦ by
    have hconst : IsStateTrajectory f T T x u (fun _ ↦ x) := isStateTrajectory_iff.mpr
      ⟨continuousOn_const, fun s hs ↦ by obtain rfl : s = T := le_antisymm hs.2 hs.1; simp⟩
    have hyT : continuousTrajectory f T T x u T = x := by
      rw [continuousTrajectory_def]
      exact (Classical.epsilon_spec ⟨fun _ ↦ x, hconst⟩).initial le_rfl
    rw [continuousCost_def, continuousCostOf_def, intervalIntegral.integral_same, zero_add, hyT,
      sub_self, mul_zero, Real.exp_zero, mul_one]
  obtain ⟨u₀, hu₀⟩ := hU_ne
  rw [continuousValue_def, show continuousCost f L g lam T T x '' {u | IsAdmissibleCtrl U T T u} =
    {g x} from Set.ext fun y ↦ ⟨by rintro ⟨u, _, rfl⟩; exact hcost_eq u,
      by rintro rfl; exact ⟨fun _ ↦ u₀, isAdmissibleCtrl_const hu₀ T T, hcost_eq _⟩⟩,
    csInf_singleton]

/-- Terminal mesh interpolation error `|w_{h,k}^N(x) - v(x, T)| ≤ L_g k` on `closure Ω`. -/
theorem abs_discreteValueW_N_sub_continuousValue_T_le [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ) {g : Euc[d] → ℝ}
    {U : Set Euc[m]} (hU_ne : U.Nonempty) (t₀ T lam : ℝ) (N : ℕ) {Lg : ℝ}
    (hg_lip : IsFinalCostLip g Lg) {x : Euc[d]} (hx : x ∈ closure Ω) :
    |discreteValueW f L g hmesh htri U t₀ T lam N N x - continuousValue f L g U lam T T x| ≤
      Lg * simplexMeshDiam mesh := by
  rw [discreteValueW_N f L g hmesh htri U hU_ne t₀ T lam N x,
    continuousValue_at_T f L g hU_ne lam T x, interpFinal_def, ← Real.norm_eq_abs]
  exact norm_p1NodalInterp_sub_self_le hg_lip.nonneg
    (fun y _ z _ ↦ (isFinalCostLip_iff.mp hg_lip) y z) hx

/-- Terminal mesh interpolation error `|v_{h,k}^N(x) - v(x, T)| ≤ L_g k` on `closure Ω`
(`finite_horizon_rev.tex:379`). -/
theorem abs_fullyDiscreteV_N_sub_continuousValue_T_le [NeZero d]
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ) {g : Euc[d] → ℝ}
    {U : Set Euc[m]} (hU_ne : U.Nonempty) (t₀ T lam : ℝ) (N : ℕ) {Lg : ℝ}
    (hg_lip : IsFinalCostLip g Lg) {x : Euc[d]} (hx : x ∈ closure Ω) :
    |fullyDiscreteV f L g hmesh htri U t₀ T lam N N x - continuousValue f L g U lam T T x| ≤
      Lg * simplexMeshDiam mesh := by
  rw [fullyDiscreteV_apply_N f L g hmesh htri U t₀ T lam N x,
    continuousValue_at_T f L g hU_ne lam T x, interpFinal_def, ← Real.norm_eq_abs]
  exact norm_p1NodalInterp_sub_self_le hg_lip.nonneg
    (fun y _ z _ ↦ (isFinalCostLip_iff.mp hg_lip) y z) hx

end TerminalError

/-! ### 2. Convexity Averaging under `(CA)` (`\eqref{mean_f}`, `\eqref{mean_g_i}`) -/

section ConvexityAveraging

variable {d m : ℕ}

private lemma integrableOn_comp_bound {β : Type*} [NormedAddCommGroup β] [MeasurableSpace β]
    [BorelSpace β] [SecondCountableTopology β] {F : Euc[d] → Euc[m] → ℝ → β} {U : Set Euc[m]}
    {t₀ T C s₀ a b : ℝ} (γ : ℝ → Euc[d]) (τ : ℝ → ℝ) {u : ℝ → Euc[m]} (hU_comp : IsCompact U)
    (hF_cont : ContinuousOn (fun p : Euc[d] × Euc[m] × ℝ ↦ F p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ U ×ˢ Set.Icc t₀ T))
    (hF_bd : ∀ y, ∀ u' ∈ U, ∀ s ∈ Set.Icc t₀ T, ‖F y u' s‖ ≤ C) (ha : s₀ ≤ a) (hb : b ≤ T)
    (hγ : ContinuousOn γ (Set.Icc a b)) (hτ : ContinuousOn τ (Set.Icc a b))
    (hτ_mem : ∀ s ∈ Set.Icc a b, τ s ∈ Set.Icc t₀ T) (hu : IsAdmissibleCtrl U s₀ T u) :
    IntegrableOn (fun s ↦ F (γ s) (u s) (τ s)) (Set.Icc a b) := by
  classical
  let S : Set (Euc[d] × Euc[m] × ℝ) := Set.univ ×ˢ U ×ˢ Set.Icc t₀ T
  have hΦ : Measurable (S.piecewise (fun p ↦ F p.1 p.2.1 p.2.2) (fun _ ↦ 0)) :=
    ContinuousOn.measurable_piecewise hF_cont continuousOn_const
      (isClosed_univ.prod (hU_comp.isClosed.prod isClosed_Icc)).measurableSet
  have haesm : AEStronglyMeasurable (fun s ↦ F (γ s) (u s) (τ s))
      (volume.restrict (Set.Icc a b)) := by
    refine (hΦ.comp_aemeasurable ((hγ.aestronglyMeasurable measurableSet_Icc).aemeasurable.prodMk
      (hu.measurable.aemeasurable.prodMk
        (hτ.aestronglyMeasurable measurableSet_Icc).aemeasurable))).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact Set.piecewise_eq_of_mem S _ _
      ⟨Set.mem_univ _, hu.mem ⟨ha.trans hs.1, hs.2.trans hb⟩, hτ_mem s hs⟩
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hF_bd (γ s) (u s) (hu.mem ⟨ha.trans hs.1, hs.2.trans hb⟩) (τ s) (hτ_mem s hs)

private lemma integrableOn_cost_mul_comp {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg s₀ a b : ℝ} (γ : ℝ → Euc[d]) (τ w : ℝ → ℝ) {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (hs₀ : t₀ ≤ s₀) (ha : s₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hγ : ContinuousOn γ (Set.Icc a b))
    (hτ : ContinuousOn τ (Set.Icc a b)) (hτ_mem : ∀ s ∈ Set.Icc a b, τ s ∈ Set.Icc t₀ T)
    (hw : ContinuousOn w (Set.Icc a b)) (hw_bd : ∀ s ∈ Set.Icc a b, |w s| ≤ 1)
    (hu : IsAdmissibleCtrl U s₀ T u) :
    IntegrableOn (fun s ↦ L (γ s) (u s) (τ s) * w s) (Set.Icc a b) := by
  have hML0 := hc_bdd.ML_nonneg hU_ne (hs₀.trans (ha.trans (hab.trans hb)))
  have hL := integrableOn_comp_bound (F := L) γ τ hU_comp hc_bdd.continuousOn_L
    (fun y _ hu' s hs ↦ by simpa only [Real.norm_eq_abs] using hc_bdd.abs_L_le y hu' hs)
    ha hb hγ hτ hτ_mem hu
  refine (integrableOn_const (C := ML) (hs := measure_Icc_lt_top.ne)).mono'
    (hL.aestronglyMeasurable.mul (hw.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hc_bdd.abs_L_le (γ s) (hu.mem ⟨ha.trans hs.1, hs.2.trans hb⟩)
    (hτ_mem s hs)) (hw_bd s hs) (abs_nonneg _) hML0).trans_eq (mul_one ML)

/-- Mean-value control lemma under convexity assumption `(CA)` (`\eqref{mean_f}`,
`\eqref{mean_g_i}`). -/
theorem exists_mean_dyn_cost_ctrl {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]} {t₀ T Mf ML Mg s₀ a b : ℝ}
    (hU_comp : IsCompact U) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (hca : HasConvexDynCostImage f L U t₀ T)
    (hs₀ : t₀ ≤ s₀) (ha : s₀ ≤ a) (hab : a < b) (hb : b ≤ T) (y₀ : Euc[d]) {u : ℝ → Euc[m]}
    (hu : IsAdmissibleCtrl U s₀ T u) :
    ∃ uBar ∈ U, ((b - a) • f y₀ uBar a = ∫ s in a..b, f y₀ (u s) a) ∧
      ((b - a) * L y₀ uBar a = ∫ s in a..b, L y₀ (u s) a) := by
  have ha_Icc : a ∈ Set.Icc t₀ T := ⟨hs₀.trans ha, hab.le.trans hb⟩
  let mapU : Euc[m] → Euc[d] × ℝ := fun v ↦ (f y₀ v a, L y₀ v a)
  have hcomp : ContinuousOn (fun v : Euc[m] ↦ (y₀, v, a)) U :=
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
  have hm : ∀ v ∈ U, (y₀, v, a) ∈ Set.univ ×ˢ U ×ˢ Set.Icc t₀ T :=
    fun _ hv ↦ ⟨Set.mem_univ _, hv, ha_Icc⟩
  have hS_closed := (hU_comp.image_of_continuousOn
    ((hf_bdd.continuousOn.comp hcomp hm).prodMk (hc_bdd.continuousOn_L.comp hcomp hm))).isClosed
  have hS_conv : Convex ℝ (mapU '' U) := (hasConvexDynCostImage_iff.mp hca) y₀ a ha_Icc
  have hf_int := (integrableOn_comp_bound (F := f) (fun _ ↦ y₀) (fun _ ↦ a) hU_comp
    hf_bdd.continuousOn (fun y _ hu' s hs ↦ hf_bdd.norm_le y hu' hs) ha hb continuousOn_const
    continuousOn_const (fun _ _ ↦ ha_Icc) hu).mono_set Set.Ioc_subset_Icc_self
  have hL_int := (integrableOn_comp_bound (F := L) (fun _ ↦ y₀) (fun _ ↦ a) hU_comp
    hc_bdd.continuousOn_L (fun y _ hu' s hs ↦ by
      simpa only [Real.norm_eq_abs] using hc_bdd.abs_L_le y hu' hs) ha hb continuousOn_const
    continuousOn_const (fun _ _ ↦ ha_Icc) hu).mono_set Set.Ioc_subset_Icc_self
  let φ : ℝ → Euc[d] × ℝ := fun s ↦ (f y₀ (u s) a, L y₀ (u s) a)
  have hφ_int : IntegrableOn φ (Set.Ioc a b) := by
    refine (integrableOn_const (C := max (Real.sqrt d * Mf) ML)
      (hs := measure_Ioc_lt_top.ne)).mono'
      (hf_int.aestronglyMeasurable.prodMk hL_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_s₀ : s ∈ Set.Icc s₀ T := ⟨ha.trans hs.1.le, hs.2.trans hb⟩
    simp only [Prod.norm_def, Real.norm_eq_abs]
    exact max_le_max (hf_bdd.norm_le y₀ (hu.mem hs_s₀) ha_Icc)
      (hc_bdd.abs_L_le y₀ (hu.mem hs_s₀) ha_Icc)
  have hφ_mem : ∀ᵐ s ∂volume.restrict (Set.Ioc a b), φ s ∈ mapU '' U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨u s, hu.mem ⟨ha.trans hs.1.le, hs.2.trans hb⟩, rfl⟩
  obtain ⟨uBar, huBar, huBar_eq⟩ := hS_conv.set_average_mem hS_closed
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
    measure_Ioc_lt_top.ne hφ_mem hφ_int
  have hvol_real : volume.real (Set.Ioc a b) = b - a := by
    rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hprod_eq : (b - a) • (f y₀ uBar a, L y₀ uBar a) = ∫ s in Set.Ioc a b, φ s ∂volume := by
    change (b - a) • mapU uBar = _
    rw [huBar_eq, setAverage_eq, hvol_real, smul_inv_smul₀ (sub_pos.mpr hab).ne']
  refine ⟨uBar, huBar, ?_, ?_⟩
  · have h1 := congrArg (ContinuousLinearMap.fst ℝ Euc[d] ℝ) hprod_eq
    rw [map_smul, ← (ContinuousLinearMap.fst ℝ Euc[d] ℝ).integral_comp_comm hφ_int] at h1
    change (b - a) • f y₀ uBar a = ∫ s in Set.Ioc a b, f y₀ (u s) a at h1
    rwa [← intervalIntegral.integral_of_le hab.le] at h1
  · have h2 := congrArg (ContinuousLinearMap.snd ℝ Euc[d] ℝ) hprod_eq
    rw [map_smul, ← (ContinuousLinearMap.snd ℝ Euc[d] ℝ).integral_comp_comm hφ_int] at h2
    change (b - a) * L y₀ uBar a = ∫ s in Set.Ioc a b, L y₀ (u s) a at h2
    rwa [← intervalIntegral.integral_of_le hab.le] at h2

end ConvexityAveraging

/-! ### 3. Piecewise-Constant Surrogate Error (`\eqref{fal_1}`–`\eqref{fal_6}`) -/

section SurrogateError

variable {d m : ℕ}

/-- Time-step coefficient for the surrogate trajectory discrepancy `‖y(t_l) - y^{pc}(t_l)‖`. -/
def surrTrajErrorConst (d : ℕ) (t₀ T Mf Lfx Lft : ℝ) : ℝ :=
  Real.exp (Lfx * (T - t₀)) * (T - t₀) * (2 * Lft + 2 * Lfx * Real.sqrt d * Mf)

theorem surrTrajErrorConst_def (d : ℕ) (t₀ T Mf Lfx Lft : ℝ) :
    surrTrajErrorConst d t₀ T Mf Lfx Lft =
      Real.exp (Lfx * (T - t₀)) * (T - t₀) * (2 * Lft + 2 * Lfx * Real.sqrt d * Mf) := by rfl

theorem surrTrajErrorConst_nonneg (d : ℕ) {t₀ T Mf Lfx Lft : ℝ} (ht : t₀ ≤ T) (hMf : 0 ≤ Mf)
    (hLfx : 0 ≤ Lfx) (hLft : 0 ≤ Lft) : 0 ≤ surrTrajErrorConst d t₀ T Mf Lfx Lft := by
  rw [surrTrajErrorConst_def]; have hT := sub_nonneg.mpr ht; positivity

/-- Time-step coefficient for the piecewise-constant surrogate cost comparison
`J_{x, t_n}(u^{pc}) - J_{x, t_n}(u)` (`\eqref{fal_6}`). -/
def surrTimeErrorConst (d : ℕ) (t₀ T lam Mf Lfx Lft ML LLx LLt Lg : ℝ) : ℝ :=
  (T - t₀) * (2 * LLt + LLx * (2 * Real.sqrt d * Mf + surrTrajErrorConst d t₀ T Mf Lfx Lft) +
    2 * ML * lam) + Lg * surrTrajErrorConst d t₀ T Mf Lfx Lft

theorem surrTimeErrorConst_def (d : ℕ) (t₀ T lam Mf Lfx Lft ML LLx LLt Lg : ℝ) :
    surrTimeErrorConst d t₀ T lam Mf Lfx Lft ML LLx LLt Lg =
      (T - t₀) * (2 * LLt + LLx * (2 * Real.sqrt d * Mf + surrTrajErrorConst d t₀ T Mf Lfx Lft) +
        2 * ML * lam) + Lg * surrTrajErrorConst d t₀ T Mf Lfx Lft := by rfl

theorem surrTimeErrorConst_nonneg (d : ℕ) {t₀ T lam Mf Lfx Lft ML LLx LLt Lg : ℝ}
    (ht : t₀ ≤ T) (hlam : 0 ≤ lam) (hMf : 0 ≤ Mf) (hLfx : 0 ≤ Lfx) (hLft : 0 ≤ Lft)
    (hML : 0 ≤ ML) (hLLx : 0 ≤ LLx) (hLLt : 0 ≤ LLt) (hLg : 0 ≤ Lg) :
    0 ≤ surrTimeErrorConst d t₀ T lam Mf Lfx Lft ML LLx LLt Lg := by
  rw [surrTimeErrorConst_def]
  have hT := sub_nonneg.mpr ht; have htr := surrTrajErrorConst_nonneg d ht hMf hLfx hLft
  positivity

private lemma isDynTimeLip_nonneg {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {t₀ T Lft : ℝ} (h : IsDynTimeLip f U t₀ T Lft) (hU : U.Nonempty) (ht : t₀ < T) : 0 ≤ Lft := by
  obtain ⟨u, hu⟩ := hU
  have h1 := (isDynTimeLip_iff.mp h) 0 u hu T (right_mem_Icc.mpr ht.le) t₀ (left_mem_Icc.mpr ht.le)
  rw [abs_of_pos (sub_pos.mpr ht)] at h1
  exact (mul_nonneg_iff_of_pos_right (sub_pos.mpr ht)).mp ((norm_nonneg _).trans h1)

private lemma isCostTimeLip_nonneg {L : Euc[d] → Euc[m] → ℝ → ℝ} {U : Set Euc[m]}
    {t₀ T LLt : ℝ} (h : IsCostTimeLip L U t₀ T LLt) (hU : U.Nonempty) (ht : t₀ < T) :
    0 ≤ LLt := by
  obtain ⟨u, hu⟩ := hU
  have h1 := (isCostTimeLip_iff.mp h) 0 u hu T (right_mem_Icc.mpr ht.le) t₀ (left_mem_Icc.mpr ht.le)
  rw [abs_of_pos (sub_pos.mpr ht)] at h1
  exact (mul_nonneg_iff_of_pos_right (sub_pos.mpr ht)).mp ((abs_nonneg _).trans h1)

private lemma gridTime_succ_sub (t₀ T : ℝ) (N j : ℕ) :
    gridTime t₀ T N (j + 1) - gridTime t₀ T N j = hstep t₀ T N := by rw [gridTime_succ]; ring

private lemma abs_sub_gridTime_le {t₀ T : ℝ} {N j : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (gridTime t₀ T N j) (gridTime t₀ T N (j + 1))) :
    |s - gridTime t₀ T N j| ≤ hstep t₀ T N := by
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2, gridTime_succ_sub t₀ T N j]

private lemma nat_mul_hstep_le {t₀ T : ℝ} {N k : ℕ} (ht : t₀ ≤ T) (hN : 0 < N) (hk : k ≤ N) :
    (k : ℝ) * hstep t₀ T N ≤ T - t₀ := by
  rw [hstep_def]; exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
    (div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg N))).trans_eq
    (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne'))

private lemma pcControl_ae_eq_on_uIoc {t₀ T : ℝ} (ht : t₀ < T) {N l : ℕ} (hN : 0 < N)
    (hl : l < N) (u₀ : Euc[m]) (uSeq : ℕ → Euc[m]) :
    ∀ᵐ τ : ℝ, τ ∈ Set.uIoc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1)) →
      pcControl t₀ T N u₀ uSeq τ = uSeq l := by
  have hlt : gridTime t₀ T N l < gridTime t₀ T N (l + 1) := by
    rw [gridTime_succ]; linarith [hstep_pos ht hN]
  filter_upwards [show ∀ᵐ τ : ℝ, τ ≠ gridTime t₀ T N (l + 1) by simp [ae_iff, measure_singleton]]
    with τ hτ_ne hτ
  rw [Set.uIoc_of_le hlt.le] at hτ
  exact pcControl_apply_Ico ht hN hl u₀ uSeq ⟨hτ.1.le, hτ.2.lt_of_ne hτ_ne⟩

private lemma intervalIntegral_gridTime_eq_sum_Ico {F : ℝ → ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    {N : ℕ} (hN : 0 < N) :
    ∀ k n : ℕ, n ≤ N → N - n = k → IntegrableOn F (Set.Icc (gridTime t₀ T N n) T) →
      (∫ s in (gridTime t₀ T N n)..T, F s) =
        ∑ j ∈ Finset.Ico n N, ∫ s in (gridTime t₀ T N j)..(gridTime t₀ T N (j + 1)), F s := by
  intro k; induction k with
  | zero => intro n hn hk _; obtain rfl : n = N := (by omega); simp [gridTime_N hN]
  | succ k ih =>
    intro n hn hk hF; have hn_lt : n < N := by omega
    have htn1_le_T := (gridTime_mem_Icc ht hN hn_lt).2
    have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le
      (gridTime_mono ht N (Nat.le_succ n))).mpr (hF.mono_set (Set.Icc_subset_Icc_right htn1_le_T))
    have hF' := hF.mono_set (Set.Icc_subset_Icc_left (gridTime_mono ht N (Nat.le_succ n)))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htn1_le_T).mpr hF'),
      ih (n + 1) hn_lt (by omega) hF', Finset.sum_eq_sum_Ico_succ_bot hn_lt]

private lemma continuousTrajectory_sub_step [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {U : Set Euc[m]} {t₀ T Mf Lfx a : ℝ} {x : Euc[d]} {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (ha0 : t₀ ≤ a) (haT : a ≤ T)
    (hu : IsAdmissibleCtrl U a T u) {c e : ℝ} (hc : c ∈ Set.Icc a T) (he : e ∈ Set.Icc a T) :
    continuousTrajectory f a T x u e - continuousTrajectory f a T x u c =
      ∫ s in c..e, f (continuousTrajectory f a T x u s) (u s) s := by
  have hy := continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip_x ha0 haT x hu
  have hint := (isCaratheodoryLipschitzOn_dyn hU_comp hU_ne hf_bdd hf_lip_x ha0 haT
    hu).integrableOn_comp hy.continuousOn
  rw [hy.eq_add_intervalIntegral he, hy.eq_add_intervalIntegral hc, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left
      ((intervalIntegrable_iff_integrableOn_Icc_of_le he.1).mpr
        (hint.mono_set (Set.Icc_subset_Icc_right he.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).mpr
        (hint.mono_set (Set.Icc_subset_Icc_right hc.2)))]

private lemma norm_integral_dyn_diff_le {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {t₀ T Lfx Lft C : ℝ} {N l : ℕ} (ht : t₀ < T) (hN : 0 < N)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (hf_lip_t : IsDynTimeLip f U t₀ T Lft)
    (hLfx0 : 0 ≤ Lfx) (hLft0 : 0 ≤ Lft) {γ₁ γ₂ : ℝ → Euc[d]} {v : ℝ → Euc[m]} {s₁ s₂ : ℝ → ℝ}
    (hv : ∀ s ∈ Set.Icc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1)), v s ∈ U)
    (hs₁ : ∀ s ∈ Set.Icc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1)),
      s₁ s ∈ Set.Icc t₀ T ∧ s₂ s ∈ Set.Icc t₀ T ∧ |s₁ s - s₂ s| ≤ hstep t₀ T N)
    (hγ : ∀ s ∈ Set.Icc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1)), ‖γ₁ s - γ₂ s‖ ≤ C) :
    ‖∫ s in (gridTime t₀ T N l)..(gridTime t₀ T N (l + 1)),
        (f (γ₁ s) (v s) (s₁ s) - f (γ₂ s) (v s) (s₂ s))‖ ≤
      (Lfx * C + Lft * hstep t₀ T N) * hstep t₀ T N := by
  have htl_lt : gridTime t₀ T N l < gridTime t₀ T N (l + 1) := by
    rw [gridTime_succ]; linarith [hstep_pos ht hN]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
    (by rw [gridTime_succ_sub, abs_of_pos (hstep_pos ht hN)])
  rw [Set.uIoc_of_le htl_lt.le] at hs; have hs_Icc := Set.Ioc_subset_Icc_self hs
  obtain ⟨hs1_mem, hs2_mem, hs_d⟩ := hs₁ s hs_Icc
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f (γ₂ s) (v s) (s₁ s)) _).trans (add_le_add
    (((isDynStateLip_iff.mp hf_lip_x) (γ₁ s) (γ₂ s) (v s) (hv s hs_Icc) (s₁ s) hs1_mem).trans
      (mul_le_mul_of_nonneg_left (hγ s hs_Icc) hLfx0))
    (((isDynTimeLip_iff.mp hf_lip_t) (γ₂ s) (v s) (hv s hs_Icc) (s₁ s) hs1_mem (s₂ s)
      hs2_mem).trans (mul_le_mul_of_nonneg_left hs_d hLft0)))

private lemma abs_exp_grid_diff_le {t₀ T lam : ℝ} {N n l : ℕ} {s : ℝ} (hlam0 : 0 ≤ lam)
    (htl_mem : gridTime t₀ T N n ≤ gridTime t₀ T N l)
    (hs : s ∈ Set.Icc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1))) :
    |Real.exp (-lam * (gridTime t₀ T N l - gridTime t₀ T N n)) -
      Real.exp (-lam * (s - gridTime t₀ T N n))| ≤ lam * hstep t₀ T N := by
  let t := gridTime t₀ T N
  have hfac : Real.exp (-lam * (t l - t n)) - Real.exp (-lam * (s - t n)) =
      Real.exp (-lam * (t l - t n)) * (1 - Real.exp (-lam * (s - t l))) := by
    rw [mul_one_sub, ← Real.exp_add,
      show -lam * (t l - t n) + -lam * (s - t l) = -lam * (s - t n) by ring]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hs.1]))), hfac]
  have h2e : 1 - Real.exp (-lam * (s - t l)) ≤ lam * hstep t₀ T N := by
    have hs1 := one_sub_exp_neg_le (lam * (s - t l))
    rw [show -(lam * (s - t l)) = -lam * (s - t l) by ring] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_sub_gridTime_le hs))
      hlam0)
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) h2e
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))) zero_le_one).trans_eq
    (one_mul _)

private lemma abs_integral_cost_mul_diff_le {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg LLx LLt lam C : ℝ} {N l : ℕ} (ht : t₀ < T) (hN : 0 < N)
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (hc_lip_x : IsCostStateLip L U t₀ T LLx)
    (hc_lip_t : IsCostTimeLip L U t₀ T LLt) (hLLx0 : 0 ≤ LLx) (hLLt0 : 0 ≤ LLt) (hML0 : 0 ≤ ML)
    {γ₁ γ₂ : ℝ → Euc[d]} {v : ℝ → Euc[m]} {s₁ s₂ w₁ w₂ : ℝ → ℝ}
    (hv : ∀ s ∈ Set.Icc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1)), v s ∈ U)
    (hs₁ : ∀ s ∈ Set.Icc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1)),
      s₁ s ∈ Set.Icc t₀ T ∧ s₂ s ∈ Set.Icc t₀ T ∧ |s₁ s - s₂ s| ≤ hstep t₀ T N)
    (hγ : ∀ s ∈ Set.Icc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1)),
      ‖γ₁ s - γ₂ s‖ ≤ C * hstep t₀ T N)
    (hw : ∀ s ∈ Set.Icc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1)),
      |w₁ s| ≤ 1 ∧ |w₁ s - w₂ s| ≤ lam * hstep t₀ T N) :
    |∫ s in (gridTime t₀ T N l)..(gridTime t₀ T N (l + 1)),
        (L (γ₁ s) (v s) (s₁ s) * w₁ s - L (γ₂ s) (v s) (s₂ s) * w₂ s)| ≤
      (LLt + LLx * C + ML * lam) * hstep t₀ T N * hstep t₀ T N := by
  let h := hstep t₀ T N
  have htl_lt : gridTime t₀ T N l < gridTime t₀ T N (l + 1) := by
    rw [gridTime_succ]; linarith [hstep_pos ht hN]
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
    (by rw [gridTime_succ_sub, abs_of_pos (hstep_pos ht hN)])
  rw [Set.uIoc_of_le htl_lt.le] at hs; have hs_Icc := Set.Ioc_subset_Icc_self hs
  obtain ⟨hs1_mem, hs2_mem, hs_d⟩ := hs₁ s hs_Icc; obtain ⟨hw1, hw_d⟩ := hw s hs_Icc
  have hL : |L (γ₁ s) (v s) (s₁ s) - L (γ₂ s) (v s) (s₂ s)| ≤ LLx * (C * h) + LLt * h :=
    (abs_sub_le _ (L (γ₂ s) (v s) (s₁ s)) _).trans (add_le_add
      (((isCostStateLip_iff.mp hc_lip_x) (γ₁ s) (γ₂ s) (v s) (hv s hs_Icc) (s₁ s) hs1_mem).trans
        (mul_le_mul_of_nonneg_left (hγ s hs_Icc) hLLx0))
      (((isCostTimeLip_iff.mp hc_lip_t) (γ₂ s) (v s) (hv s hs_Icc) (s₁ s) hs1_mem (s₂ s)
        hs2_mem).trans (mul_le_mul_of_nonneg_left hs_d hLLt0)))
  have ht1 := (mul_le_of_le_one_right (abs_nonneg _) hw1).trans hL
  have ht2 := (mul_le_mul (hc_bdd.abs_L_le (γ₂ s) (hv s hs_Icc) hs2_mem) hw_d
    (abs_nonneg _) hML0).trans_eq (by ring : ML * (lam * h) = ML * lam * h)
  have htr := abs_sub_le (L (γ₁ s) (v s) (s₁ s) * w₁ s) (L (γ₂ s) (v s) (s₂ s) * w₁ s)
    (L (γ₂ s) (v s) (s₂ s) * w₂ s)
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul] at htr; rw [Real.norm_eq_abs]; linarith

/-- Given any admissible continuous control `u` on `[t_n, T]`, convexity `(CA)` yields a
piecewise-constant control `uBarSeq` whose continuous cost exceeds `J_{x,t_n}(u)` by at most
`surrTimeErrorConst * h` (`\eqref{fal_1}`–`\eqref{fal_6}`). -/
theorem continuousCost_pcControl_mean_sub_le [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ} {N n : ℕ} {x : Euc[d]}
    (ht : t₀ < T) (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam) (hU_comp : IsCompact U)
    (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (hf_lip_x : IsDynStateLip f U t₀ T Lfx)
    (hf_lip_t : IsDynTimeLip f U t₀ T Lft) (hc_lip_x : IsCostStateLip L U t₀ T LLx)
    (hc_lip_t : IsCostTimeLip L U t₀ T LLt) (hg_lip : IsFinalCostLip g Lg)
    (hca : HasConvexDynCostImage f L U t₀ T) {u₀ : Euc[m]} (hu₀ : u₀ ∈ U) {u : ℝ → Euc[m]}
    (hu : IsAdmissibleCtrl U (gridTime t₀ T N n) T u) :
    ∃ uBarSeq : ℕ → Euc[m], (∀ l, n ≤ l → l < N → uBarSeq l ∈ U) ∧
      continuousCost f L g lam (gridTime t₀ T N n) T x (pcControl t₀ T N u₀ uBarSeq) -
        continuousCost f L g lam (gridTime t₀ T N n) T x u ≤
        surrTimeErrorConst d t₀ T lam Mf Lfx Lft ML LLx LLt Lg * hstep t₀ T N := by
  classical
  let h := hstep t₀ T N; let t := gridTime t₀ T N; have hh_pos := hstep_pos ht hN
  have hMf0 := hf_bdd.Mf_nonneg hU_ne ht.le; have hLfx0 := hf_lip_x.nonneg hU_ne ht.le
  have hLft0 := isDynTimeLip_nonneg hf_lip_t hU_ne ht; have hML0 := hc_bdd.ML_nonneg hU_ne ht.le
  have hLLx0 := hc_lip_x.nonneg hU_ne ht.le; have hLLt0 := isCostTimeLip_nonneg hc_lip_t hU_ne ht
  have hLg0 := hg_lip.nonneg; have htn_mem := gridTime_mem_Icc ht.le hN hn.le
  let y := continuousTrajectory f (t n) T x u
  have h_ex : ∀ l, n ≤ l → l < N → ∃ uBar ∈ U,
      (h • f (y (t l)) uBar (t l) = ∫ s in (t l)..(t (l + 1)), f (y (t l)) (u s) (t l)) ∧
      (h * L (y (t l)) uBar (t l) =
        ∫ s in (t l)..(t (l + 1)), L (y (t l)) (u s) (t l)) := fun l hnl hlN ↦ by
    have hex := exists_mean_dyn_cost_ctrl hU_comp hf_bdd hc_bdd hca htn_mem.1
      (gridTime_mono ht.le N hnl) (by rw [gridTime_succ]; linarith)
      (gridTime_mem_Icc ht.le hN hlN).2 (y (t l)) hu
    rwa [show t (l + 1) - t l = h from gridTime_succ_sub t₀ T N l] at hex
  let uBarSeq : ℕ → Euc[m] :=
    fun l ↦ if h : n ≤ l ∧ l < N then Classical.choose (h_ex l h.1 h.2) else u₀
  have huBar (l : ℕ) (hnl : n ≤ l) (hlN : l < N) : uBarSeq l ∈ U ∧
      (h • f (y (t l)) (uBarSeq l) (t l) =
        ∫ s in (t l)..(t (l + 1)), f (y (t l)) (u s) (t l)) ∧
      (h * L (y (t l)) (uBarSeq l) (t l) =
        ∫ s in (t l)..(t (l + 1)), L (y (t l)) (u s) (t l)) := by
    dsimp only [uBarSeq]; rw [dite_eq_left ⟨hnl, hlN⟩]; exact Classical.choose_spec (h_ex l hnl hlN)
  have huBar_mem : ∀ l, n ≤ l → l < N → uBarSeq l ∈ U := fun l h1 h2 ↦ (huBar l h1 h2).1
  let uPc := pcControl t₀ T N u₀ uBarSeq
  have huPc_adm := isAdmissibleCtrl_pcControl hu₀ huBar_mem hn ht
  let yPc := continuousTrajectory f (t n) T x uPc
  have hy_traj :=
    continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1 htn_mem.2 x hu
  have hyPc_traj := continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip_x
    htn_mem.1 htn_mem.2 x huPc_adm
  have hy_sub {v : ℝ → Euc[m]} := continuousTrajectory_norm_sub_le hU_comp hU_ne hf_bdd hf_lip_x
    htn_mem.1 htn_mem.2 x (u := v)
  have hgrid (l : ℕ) (hnl : n ≤ l) (hlN : l < N) : t l ∈ Set.Icc t₀ T ∧
      t l ∈ Set.Icc (t n) T ∧ t (l + 1) ∈ Set.Icc (t n) T ∧ t l < t (l + 1) :=
    ⟨gridTime_mem_Icc ht.le hN hlN.le,
      ⟨gridTime_mono ht.le N hnl, (gridTime_mem_Icc ht.le hN hlN.le).2⟩,
      ⟨gridTime_mono ht.le N (by omega), (gridTime_mem_Icc ht.le hN hlN).2⟩,
      by dsimp only [t]; rw [gridTime_succ]; linarith⟩
  let E : ℕ → ℝ := fun r ↦ ‖y (t (n + r)) - yPc (t (n + r))‖
  have hE0 : E 0 = 0 := by
    dsimp only [E, y, yPc]
    rw [Nat.add_zero, continuousTrajectory_initial hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1
      htn_mem.2 x hu, continuousTrajectory_initial hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1
      htn_mem.2 x huPc_adm, sub_self, norm_zero]
  let b : ℝ := (2 * Lft + 2 * Lfx * Real.sqrt d * Mf) * h ^ 2
  have hE_step : ∀ r < N - n, E (r + 1) ≤ (1 + Lfx * h) * E r + b := fun r hr ↦ by
    let l := n + r; have hnl : n ≤ l := Nat.le_add_right n r; have hlN : l < N := by omega
    obtain ⟨htl_t₀, htl_mem, htl1_mem, htl_lt⟩ := hgrid l hnl hlN
    have hsub := Set.Icc_subset_Icc htl_mem.1 htl1_mem.2
    have hsub0 := hsub.trans (Set.Icc_subset_Icc_left htn_mem.1)
    have hyPc_step : yPc (t (l + 1)) - yPc (t l) =
        ∫ s in (t l)..(t (l + 1)), f (yPc s) (uBarSeq l) s := by
      rw [continuousTrajectory_sub_step hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1 htn_mem.2 huPc_adm
        htl_mem htl1_mem (x := x)]
      exact intervalIntegral.integral_congr_ae (by
        filter_upwards [pcControl_ae_eq_on_uIoc ht hN hlN u₀ uBarSeq] with s hs hm; rw [hs hm])
    have hi_fy := (intervalIntegrable_iff_integrableOn_Icc_of_le htl_lt.le).mpr
      (((isCaratheodoryLipschitzOn_dyn hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1 htn_mem.2
        hu).integrableOn_comp hy_traj.continuousOn).mono_set hsub)
    have hi_fmean := (intervalIntegrable_iff_integrableOn_Icc_of_le htl_lt.le).mpr
      (integrableOn_comp_bound (F := f) (fun _ ↦ y (t l)) (fun _ ↦ t l) hU_comp
        hf_bdd.continuousOn (fun a _ ha' b hb' ↦ hf_bdd.norm_le a ha' hb') htl_mem.1 htl1_mem.2
        continuousOn_const continuousOn_const (fun _ _ ↦ htl_t₀) hu)
    have hi_fyPc : IntervalIntegrable
        (fun s ↦ f (yPc s) (uBarSeq l) s) volume (t l) (t (l + 1)) :=
      (hf_bdd.continuousOn.comp ((hyPc_traj.continuousOn.mono hsub).prodMk
        (continuousOn_const.prodMk continuousOn_id)) fun s hs ↦
          ⟨Set.mem_univ _, huBar_mem l hnl hlN, hsub0 hs⟩).intervalIntegrable_of_Icc
        (μ := volume) htl_lt.le
    have hsplit : y (t (l + 1)) - yPc (t (l + 1)) = (y (t l) - yPc (t l)) +
        ((∫ s in (t l)..(t (l + 1)), (f (y s) (u s) s - f (y (t l)) (u s) (t l))) +
          ∫ s in (t l)..(t (l + 1)), (f (y (t l)) (uBarSeq l) (t l) - f (yPc s) (uBarSeq l) s))
        := by
      have hm : (∫ s in (t l)..(t (l + 1)), f (y (t l)) (u s) (t l)) =
          ∫ _ in (t l)..(t (l + 1)), f (y (t l)) (uBarSeq l) (t l) := by
        rw [← (huBar l hnl hlN).2.1, intervalIntegral.integral_const, gridTime_succ_sub t₀ T N l]
      rw [intervalIntegral.integral_sub hi_fy hi_fmean,
        intervalIntegral.integral_sub intervalIntegrable_const hi_fyPc, ← hm,
        ← continuousTrajectory_sub_step hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1 htn_mem.2 hu
          htl_mem htl1_mem (x := x), ← hyPc_step]; abel
    have hbd1 := norm_integral_dyn_diff_le ht hN hf_lip_x hf_lip_t hLfx0 hLft0 (l := l)
      (C := Real.sqrt d * Mf * h) (γ₁ := y) (γ₂ := fun _ ↦ y (t l)) (v := u) (s₁ := fun s ↦ s)
      (s₂ := fun _ ↦ t l) (fun s hs ↦ hu.mem (hsub hs))
      (fun s hs ↦ ⟨hsub0 hs, htl_t₀, abs_sub_gridTime_le hs⟩) (fun s hs ↦ (hy_sub hu (hsub hs)
        htl_mem).trans (mul_le_mul_of_nonneg_left (abs_sub_gridTime_le hs)
          (mul_nonneg (Real.sqrt_nonneg _) hMf0)))
    have hbd2 := norm_integral_dyn_diff_le ht hN hf_lip_x hf_lip_t hLfx0 hLft0 (l := l)
      (C := ‖y (t l) - yPc (t l)‖ + Real.sqrt d * Mf * h) (γ₁ := fun _ ↦ y (t l)) (γ₂ := yPc)
      (v := fun _ ↦ uBarSeq l) (s₁ := fun _ ↦ t l) (s₂ := fun s ↦ s)
      (fun _ _ ↦ huBar_mem l hnl hlN) (fun s hs ↦ ⟨htl_t₀, hsub0 hs, abs_sub_comm (t l) s ▸
        abs_sub_gridTime_le hs⟩) (fun s hs ↦ by
        have hyPc_d := (hy_sub huPc_adm htl_mem (hsub hs)).trans (mul_le_mul_of_nonneg_left
          (abs_sub_comm (t l) s ▸ abs_sub_gridTime_le hs) (mul_nonneg (Real.sqrt_nonneg _) hMf0))
        linarith [norm_sub_le_norm_sub_add_norm_sub (y (t l)) (yPc (t l)) (yPc s)])
    have hnorm : ‖y (t (l + 1)) - yPc (t (l + 1))‖ ≤ ‖y (t l) - yPc (t l)‖ +
        ((Lfx * (Real.sqrt d * Mf * h) + Lft * h) * h +
          (Lfx * (‖y (t l) - yPc (t l)‖ + Real.sqrt d * Mf * h) + Lft * h) * h) := by
      rw [hsplit]; exact (norm_add_le _ _).trans
        (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add hbd1 hbd2)))
    simpa only [E, b, l, Nat.add_assoc] using hnorm.trans_eq (by ring)
  have htraj_node : ∀ l, n ≤ l → l ≤ N →
      ‖y (t l) - yPc (t l)‖ ≤ surrTrajErrorConst d t₀ T Mf Lfx Lft * h := fun l hnl hlN ↦ by
    have hgron := discrete_gronwall_step_affine_exp (by simp [hE0])
      (mul_nonneg hLfx0 hh_pos.le) (by positivity) hE_step (l - n) (by omega)
    have hr_mul := nat_mul_hstep_le ht.le hN (by omega : l - n ≤ N)
    have hrb_le : ((l - n : ℕ) : ℝ) * b ≤
        (T - t₀) * (2 * Lft + 2 * Lfx * Real.sqrt d * Mf) * h :=
      (le_of_eq_of_le (by dsimp only [b]; ring) (mul_le_mul_of_nonneg_right hr_mul
        (by positivity : 0 ≤ (2 * Lft + 2 * Lfx * Real.sqrt d * Mf) * h))).trans_eq (by ring)
    have hexp : Real.exp (((l - n : ℕ) : ℝ) * (Lfx * h)) ≤ Real.exp (Lfx * (T - t₀)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [show E (l - n) = ‖y (t l) - yPc (t l)‖ by simp only [E, Nat.add_sub_cancel' hnl],
      hE0, zero_add] at hgron
    exact hgron.trans ((mul_le_mul hexp hrb_le (by positivity) (Real.exp_nonneg _)).trans_eq
      (by rw [surrTrajErrorConst_def]; ring))
  let Cst := surrTrajErrorConst d t₀ T Mf Lfx Lft
  have hCst0 := surrTrajErrorConst_nonneg d ht.le hMf0 hLfx0 hLft0
  let Bt : ℝ := 2 * LLt + LLx * (2 * Real.sqrt d * Mf + Cst) + 2 * ML * lam
  have hBt0 : 0 ≤ Bt := by positivity
  have hstep_int : ∀ l ∈ Finset.Ico n N,
      |(∫ s in (t l)..(t (l + 1)), L (yPc s) (uPc s) s * Real.exp (-lam * (s - t n))) -
        ∫ s in (t l)..(t (l + 1)), L (y s) (u s) s * Real.exp (-lam * (s - t n))| ≤
        (Bt * h) * h := fun l hl ↦ by
    obtain ⟨hnl, hlN⟩ := Finset.mem_Ico.mp hl
    obtain ⟨htl_t₀, htl_mem, htl1_mem, htl_lt⟩ := hgrid l hnl hlN
    have hsub := Set.Icc_subset_Icc htl_mem.1 htl1_mem.2
    have hsub0 := hsub.trans (Set.Icc_subset_Icc_left htn_mem.1)
    let w : ℝ → ℝ := fun s ↦ Real.exp (-lam * (s - t n))
    let w₀ := Real.exp (-lam * (t l - t n))
    have hw_cont : ContinuousOn w (Set.Icc (t l) (t (l + 1))) := (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hw_bd : ∀ s ∈ Set.Icc (t l) (t (l + 1)), |w s| ≤ 1 := fun s hs ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [htl_mem.1, hs.1]
    have hw₀_bd : ∀ s ∈ Set.Icc (t l) (t (l + 1)), |w₀| ≤ 1 := fun _ _ ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [htl_mem.1]
    have hcongr_Pc : (∫ s in (t l)..(t (l + 1)), L (yPc s) (uPc s) s * w s) =
        ∫ s in (t l)..(t (l + 1)), L (yPc s) (uBarSeq l) s * w s :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards [pcControl_ae_eq_on_uIoc ht hN hlN u₀ uBarSeq] with s hs hm
        dsimp only [uPc]; rw [hs hm])
    have hi_LPc : IntervalIntegrable
        (fun s ↦ L (yPc s) (uBarSeq l) s * w s) volume (t l) (t (l + 1)) :=
      ((hc_bdd.continuousOn_L.comp ((hyPc_traj.continuousOn.mono hsub).prodMk
        (continuousOn_const.prodMk continuousOn_id)) fun s hs ↦ ⟨Set.mem_univ _,
        huBar_mem l hnl hlN, hsub0 hs⟩).mul hw_cont).intervalIntegrable_of_Icc
        (μ := volume) htl_lt.le
    have hi_Lmean := (intervalIntegrable_iff_integrableOn_Icc_of_le htl_lt.le).mpr
      (integrableOn_cost_mul_comp (fun _ ↦ y (t l)) (fun _ ↦ t l) (fun _ ↦ w₀)
        hU_comp hU_ne hc_bdd htn_mem.1 htl_mem.1 htl_lt.le htl1_mem.2 continuousOn_const
        continuousOn_const (fun _ _ ↦ htl_t₀) continuousOn_const hw₀_bd hu)
    have hi_Lu := (intervalIntegrable_iff_integrableOn_Icc_of_le htl_lt.le).mpr
      (integrableOn_cost_mul_comp y (fun s ↦ s) w hU_comp hU_ne hc_bdd htn_mem.1 htl_mem.1
        htl_lt.le htl1_mem.2 (hy_traj.continuousOn.mono hsub) continuousOn_id
        (fun s hs ↦ hsub0 hs) hw_cont hw_bd hu)
    have hdiff_eq : (∫ s in (t l)..(t (l + 1)), L (yPc s) (uPc s) s * w s) -
          ∫ s in (t l)..(t (l + 1)), L (y s) (u s) s * w s =
        (∫ s in (t l)..(t (l + 1)),
            (L (yPc s) (uBarSeq l) s * w s - L (y (t l)) (uBarSeq l) (t l) * w₀)) +
          ∫ s in (t l)..(t (l + 1)), (L (y (t l)) (u s) (t l) * w₀ - L (y s) (u s) s * w s) := by
      have hmean : (∫ _ in (t l)..(t (l + 1)), L (y (t l)) (uBarSeq l) (t l) * w₀) =
          ∫ s in (t l)..(t (l + 1)), L (y (t l)) (u s) (t l) * w₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, gridTime_succ_sub t₀ T N l,
          intervalIntegral.integral_mul_const, ← (huBar l hnl hlN).2.2]; ring
      rw [hcongr_Pc, intervalIntegral.integral_sub hi_LPc intervalIntegrable_const,
        intervalIntegral.integral_sub hi_Lmean hi_Lu, ← hmean]; ring
    have hbdA := abs_integral_cost_mul_diff_le (lam := lam) (C := Real.sqrt d * Mf + Cst) ht hN
      hc_bdd hc_lip_x hc_lip_t hLLx0 hLLt0 hML0 (γ₁ := yPc) (γ₂ := fun _ ↦ y (t l))
      (v := fun _ ↦ uBarSeq l) (s₁ := fun s ↦ s) (s₂ := fun _ ↦ t l) (w₁ := w)
      (w₂ := fun _ ↦ w₀) (fun _ _ ↦ huBar_mem l hnl hlN)
      (fun s hs ↦ ⟨hsub0 hs, htl_t₀, abs_sub_gridTime_le hs⟩) (fun s hs ↦ by
        have hy1 := (hy_sub huPc_adm (hsub hs) htl_mem).trans (mul_le_mul_of_nonneg_left
          (abs_sub_gridTime_le hs) (mul_nonneg (Real.sqrt_nonneg _) hMf0))
        have hy2 := htraj_node l hnl hlN.le
        have htr := norm_sub_le_norm_sub_add_norm_sub (yPc s) (yPc (t l)) (y (t l))
        rw [norm_sub_rev (yPc (t l)) (y (t l))] at htr; linarith)
      (fun s hs ↦ ⟨hw_bd s hs, abs_sub_comm w₀ (w s) ▸ abs_exp_grid_diff_le hlam0 htl_mem.1 hs⟩)
    have hbdB := abs_integral_cost_mul_diff_le (lam := lam) (C := Real.sqrt d * Mf) ht hN hc_bdd
      hc_lip_x hc_lip_t hLLx0 hLLt0 hML0 (γ₁ := fun _ ↦ y (t l)) (γ₂ := y) (v := u)
      (s₁ := fun _ ↦ t l) (s₂ := fun s ↦ s) (w₁ := fun _ ↦ w₀) (w₂ := w)
      (fun s hs ↦ hu.mem (hsub hs)) (fun s hs ↦ ⟨htl_t₀, hsub0 hs, abs_sub_comm (t l) s ▸
        abs_sub_gridTime_le hs⟩)
      (fun s hs ↦ (hy_sub hu htl_mem (hsub hs)).trans (mul_le_mul_of_nonneg_left
        (abs_sub_comm (t l) s ▸ abs_sub_gridTime_le hs) (mul_nonneg (Real.sqrt_nonneg _) hMf0)))
      (fun s hs ↦ ⟨hw₀_bd s hs, abs_exp_grid_diff_le hlam0 htl_mem.1 hs⟩)
    rw [hdiff_eq]
    exact (abs_add_le _ _).trans ((add_le_add hbdA hbdB).trans_eq (by dsimp only [Bt]; ring))
  have hint_diff : |(∫ s in (t n)..T, L (yPc s) (uPc s) s * Real.exp (-lam * (s - t n))) -
        ∫ s in (t n)..T, L (y s) (u s) s * Real.exp (-lam * (s - t n))| ≤
      (T - t₀) * Bt * h := by
    rw [intervalIntegral_gridTime_eq_sum_Ico ht.le hN (N - n) n hn.le rfl
        (integrableOn_continuousCost_integrand hU_comp hU_ne hf_bdd hf_lip_x hc_bdd
          htn_mem.1 htn_mem.2 lam x huPc_adm),
      intervalIntegral_gridTime_eq_sum_Ico ht.le hN (N - n) n hn.le rfl
        (integrableOn_continuousCost_integrand hU_comp hU_ne hf_bdd hf_lip_x hc_bdd
          htn_mem.1 htn_mem.2 lam x hu),
      ← Finset.sum_sub_distrib]
    calc |∑ l ∈ Finset.Ico n N, _| ≤ ∑ l ∈ Finset.Ico n N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Ico n N, (Bt * h) * h := Finset.sum_le_sum hstep_int
      _ = ((N - n : ℕ) : ℝ) * h * (Bt * h) := by
          simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ (T - t₀) * (Bt * h) :=
          mul_le_mul_of_nonneg_right (nat_mul_hstep_le ht.le hN (Nat.sub_le N n)) (by positivity)
      _ = (T - t₀) * Bt * h := by ring
  have hterm_diff : |g (yPc T) * Real.exp (-lam * (T - t n)) -
        g (y T) * Real.exp (-lam * (T - t n))| ≤ Lg * Cst * h := by
    rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hyT : ‖yPc T - y T‖ ≤ Cst * h := by
      rw [← gridTime_N (t₀ := t₀) (T := T) hN, norm_sub_rev]; exact htraj_node N hn.le le_rfl
    exact (mul_le_mul (((isFinalCostLip_iff.mp hg_lip) (yPc T) (y T)).trans
      (mul_le_mul_of_nonneg_left hyT hLg0)) (Real.exp_le_one_iff.mpr (by nlinarith [htn_mem.2]))
      (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨uBarSeq, huBar_mem, (le_abs_self _).trans ?_⟩
  rw [continuousCost_def, continuousCostOf_def, continuousCost_def, continuousCostOf_def,
    add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hint_diff hterm_diff).trans_eq (by
    rw [surrTimeErrorConst_def]; dsimp only [Bt, Cst]; ring))

end SurrogateError

/-! ### 4. Main Convergence Error Bounds (Theorem 3 / `\eqref{cota_buena_cons}`) -/

section MainTheorem3

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Full temporal error coefficient `C_1` in Theorem 3 (`\eqref{cota_buena_cons}`). -/
def mainTimeErrorConst (d : ℕ) (σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ) : ℝ :=
  consistencyTimeConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg +
    surrTimeErrorConst d t₀ T lam Mf Lfx Lft ML LLx LLt Lg

theorem mainTimeErrorConst_def (d : ℕ) (σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ) :
    mainTimeErrorConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg =
      consistencyTimeConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg +
        surrTimeErrorConst d t₀ T lam Mf Lfx Lft ML LLx LLt Lg := by rfl

theorem mainTimeErrorConst_nonneg (d : ℕ) {σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ}
    (ht : t₀ ≤ T) (hlam : 0 ≤ lam) (hMf : 0 ≤ Mf) (hLfx : 0 ≤ Lfx) (hLft : 0 ≤ Lft)
    (hML : 0 ≤ ML) (hMg : 0 ≤ Mg) (hLLx : 0 ≤ LLx) (hLLt : 0 ≤ LLt) (hLg : 0 ≤ Lg) :
    0 ≤ mainTimeErrorConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg :=
  add_nonneg (consistencyTimeConst_nonneg d ht hlam hMf hLfx hLft hML hMg hLLx hLLt hLg)
    (surrTimeErrorConst_nonneg d ht hlam hMf hLfx hLft hML hLLx hLLt hLg)

/-- Control-independent spatial error coefficient in Theorem 3 (`\eqref{cota_buena_cons}`). -/
def mainSpaceConst₀ (σ t₀ T Lfx LLx Lg : ℝ) : ℝ := consistencySpaceConst σ t₀ T Lfx LLx Lg

theorem mainSpaceConst₀_def (σ t₀ T Lfx LLx Lg : ℝ) :
    mainSpaceConst₀ σ t₀ T Lfx LLx Lg = consistencySpaceConst σ t₀ T Lfx LLx Lg := by rfl

/-- Control-Lipschitz spatial error coefficient in Theorem 3 (`\eqref{cota_buena_cons}`). -/
def mainSpaceConst₁ (σ t₀ T Lfx Lfu LLx LLu Lg : ℝ) : ℝ :=
  interpFeedbackLipConst σ t₀ T Lfx Lfu LLx LLu Lg

theorem mainSpaceConst₁_def (σ t₀ T Lfx Lfu LLx LLu Lg : ℝ) :
    mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg =
      interpFeedbackLipConst σ t₀ T Lfx Lfu LLx LLu Lg := by rfl

private lemma mainSpaceConst₁_nonneg {σ t₀ T Lfx Lfu LLx LLu Lg : ℝ} (hσ : 0 ≤ σ)
    (ht : t₀ ≤ T) (hLfu : 0 ≤ Lfu) (hLLx : 0 ≤ LLx) (hLLu : 0 ≤ LLu) (hLg : 0 ≤ Lg) :
    0 ≤ mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg := by
  rw [mainSpaceConst₁_def, interpFeedbackLipConst_def, feedbackTrajLipConst_def]
  have hT := sub_nonneg.mpr ht; positivity

private lemma mainSpaceConst₁_mul_ctrlLip_nonneg [NeZero d] {mesh : Finset MeshSimplex[d]}
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {σ t₀ T Lfx Lfu LLx LLu Lg : ℝ} {n N : ℕ} {uArr : ℕ → Euc[d] → Euc[m]}
    (hσ : 0 ≤ σ) (ht : t₀ ≤ T) (hU_ne : U.Nonempty) (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu)
    (hc_lip_x : IsCostStateLip L U t₀ T LLx) (hc_lip_u : IsCostCtrlLip L U t₀ T LLu)
    (hg_lip : IsFinalCostLip g Lg) (huArr : IsDiscreteCtrl mesh U n N uArr) :
    0 ≤ mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg * discreteCtrlLip mesh n N uArr *
      simplexMeshDiam mesh := by
  by_cases hsub : U.Subsingleton
  · obtain ⟨u₀, hu₀⟩ := hU_ne
    rw [discreteCtrlLip_congr (u₂ := fun _ _ ↦ u₀) fun l hnl hlN P hP ↦
        hsub (isDiscreteCtrl_iff.mp huArr l hnl hlN P hP) hu₀,
      discreteCtrlLip_const_space, mul_zero, zero_mul]
  · rw [Set.Subsingleton] at hsub; push Not at hsub; obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hsub
    have hLfu0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
      ((isDynCtrlLip_iff.mp hf_lip_u) 0 u₁ hu₁ u₂ hu₂ t₀ (left_mem_Icc.mpr ht)))
      (norm_sub_pos_iff.mpr hne)
    have hLLu0 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans
      ((isCostCtrlLip_iff.mp hc_lip_u) 0 u₁ hu₁ u₂ hu₂ t₀ (left_mem_Icc.mpr ht)))
      (norm_sub_pos_iff.mpr hne)
    exact mul_nonneg (mul_nonneg (mainSpaceConst₁_nonneg hσ ht hLfu0 (hc_lip_x.nonneg hU_ne ht)
      hLLu0 hg_lip.nonneg) (discreteCtrlLip_nonneg mesh n N uArr)) (simplexMeshDiam_nonneg mesh)

/-- Lower comparison bound `v(x, t_n) - w_{h,k}^n(x) ≤ C_1 h + (C_{2,0} + C_{2,1} L_u) k`
for any optimal discrete control array `uArr` attaining `discreteValueW` (`\eqref{puessi}`). -/
theorem continuousValue_sub_discreteValueW_le [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]}
    {t₀ T lam Mf Lfx Lft Lfu ML Mg LLx LLt LLu Lg : ℝ} {N n : ℕ} {x : Euc[d]} (ht : t₀ < T)
    (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hx : x ∈ closure Ω) (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (hf_lip_t : IsDynTimeLip f U t₀ T Lft)
    (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu) (hc_lip_x : IsCostStateLip L U t₀ T LLx)
    (hc_lip_t : IsCostTimeLip L U t₀ T LLt) (hc_lip_u : IsCostCtrlLip L U t₀ T LLu)
    (hg_lip : IsFinalCostLip g Lg) {uArr : ℕ → Euc[d] → Euc[m]}
    (huArr : IsDiscreteCtrl mesh U n N uArr) (huArr_min : discreteCost f L g hmesh htri t₀ T lam
      N n x uArr = discreteValueW f L g hmesh htri U t₀ T lam N n x) :
    continuousValue f L g U lam (gridTime t₀ T N n) T x -
        discreteValueW f L g hmesh htri U t₀ T lam N n x ≤
      mainTimeErrorConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg * hstep t₀ T N +
        (mainSpaceConst₀ σ t₀ T Lfx LLx Lg +
          mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg * discreteCtrlLip mesh n N uArr) *
          simplexMeshDiam mesh := by
  have ⟨u₀, hu₀⟩ := hU_ne; let uSeq := discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x uArr
  have huSeq := discreteFeedbackCtrlSeq_mem hmesh htri ht.le hN hconvΩ hinw hU_conv hx huArr
  have htn_mem := gridTime_mem_Icc ht.le hN hn.le
  have hv_le := continuousValue_le_continuousCost hc_bdd htn_mem.1 htn_mem.2 f lam x
    (isAdmissibleCtrl_pcControl hu₀ huSeq hn ht)
  have hlem1 := le_of_abs_le (abs_continuousCost_sub_discreteCost_le ht hN hn hlam0 hδ0 hmesh
    htri hconvΩ hinw hx hU_comp hU_ne hf_bdd hc_bdd hf_lip_x hf_lip_t hc_lip_x hc_lip_t hg_lip
    hu₀ huSeq)
  have hlem2 := le_of_abs_le (abs_discreteCost_feedback_sub_le ht hN hn hlam0 hδ0 hmesh htri
    hconvΩ hinw hU_ne hU_conv hx hf_lip_x hf_lip_u hc_lip_x hc_lip_u hg_lip huArr)
  have hsurr := mul_nonneg (surrTimeErrorConst_nonneg d ht.le hlam0 (hf_bdd.Mf_nonneg hU_ne ht.le)
    (hf_lip_x.nonneg hU_ne ht.le) (isDynTimeLip_nonneg hf_lip_t hU_ne ht)
    (hc_bdd.ML_nonneg hU_ne ht.le) (hc_lip_x.nonneg hU_ne ht.le)
    (isCostTimeLip_nonneg hc_lip_t hU_ne ht) hg_lip.nonneg) (hstep_pos ht hN).le
  rw [mainTimeErrorConst_def, mainSpaceConst₀_def, mainSpaceConst₁_def, ← huArr_min]; linarith

/-- Upper comparison bound `w_{h,k}^n(x) - v(x, t_n) ≤ C_1 h + C_{2,0} k` (`\eqref{fal_6}`). -/
theorem discreteValueW_sub_continuousValue_le [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]}
    {t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ} {N n : ℕ} {x : Euc[d]} (ht : t₀ < T)
    (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hx : x ∈ closure Ω) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (hf_lip_t : IsDynTimeLip f U t₀ T Lft)
    (hc_lip_x : IsCostStateLip L U t₀ T LLx) (hc_lip_t : IsCostTimeLip L U t₀ T LLt)
    (hg_lip : IsFinalCostLip g Lg) (hca : HasConvexDynCostImage f L U t₀ T) :
    discreteValueW f L g hmesh htri U t₀ T lam N n x -
        continuousValue f L g U lam (gridTime t₀ T N n) T x ≤
      mainTimeErrorConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg * hstep t₀ T N +
        mainSpaceConst₀ σ t₀ T Lfx LLx Lg * simplexMeshDiam mesh := by
  have ⟨u₀, hu₀⟩ := hU_ne; have htn_mem := gridTime_mem_Icc ht.le hN hn.le
  refine sub_le_iff_le_add.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨u, hu, hu_lt⟩ :=
    exists_eps_optimal_continuousCtrl hU_ne hc_bdd htn_mem.1 htn_mem.2 f lam x hε
  obtain ⟨uBarSeq, huBar, hsurr⟩ := continuousCost_pcControl_mean_sub_le ht hN hn hlam0 hU_comp
    hU_ne hf_bdd hc_bdd hf_lip_x hf_lip_t hc_lip_x hc_lip_t hg_lip hca hu₀ hu
  have hw_le := discreteValueW_le_discreteCost hmesh htri hc_bdd ht.le hN (isDiscreteCtrl_iff.mpr
    fun l h₁ h₂ _ _ ↦ huBar l h₁ h₂) (uArr := fun l _ ↦ uBarSeq l) (x := x) (n := n) (lam := lam)
    (f := f)
  have hlem1 := (abs_sub_le_iff.mp (abs_continuousCost_sub_discreteCost_le ht hN hn hlam0 hδ0
    hmesh htri hconvΩ hinw hx hU_comp hU_ne hf_bdd hc_bdd hf_lip_x hf_lip_t hc_lip_x hc_lip_t
    hg_lip hu₀ huBar)).2
  rw [mainTimeErrorConst_def, mainSpaceConst₀_def]; linarith

/-- Theorem 3 (`\label{th_4_cons}`, `\eqref{cota_buena_cons}`): two-sided convergence bound for
`discreteValueW` given an optimal discrete control array `uArr`. -/
theorem abs_discreteValueW_sub_continuousValue_le [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]}
    {t₀ T lam Mf Lfx Lft Lfu ML Mg LLx LLt LLu Lg : ℝ} {N n : ℕ} {x : Euc[d]} (ht : t₀ < T)
    (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hx : x ∈ closure Ω) (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (hf_lip_t : IsDynTimeLip f U t₀ T Lft)
    (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu) (hc_lip_x : IsCostStateLip L U t₀ T LLx)
    (hc_lip_t : IsCostTimeLip L U t₀ T LLt) (hc_lip_u : IsCostCtrlLip L U t₀ T LLu)
    (hg_lip : IsFinalCostLip g Lg) (hca : HasConvexDynCostImage f L U t₀ T)
    {uArr : ℕ → Euc[d] → Euc[m]} (huArr : IsDiscreteCtrl mesh U n N uArr) (huArr_min :
      discreteCost f L g hmesh htri t₀ T lam N n x uArr =
        discreteValueW f L g hmesh htri U t₀ T lam N n x) :
    |discreteValueW f L g hmesh htri U t₀ T lam N n x -
        continuousValue f L g U lam (gridTime t₀ T N n) T x| ≤
      mainTimeErrorConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg * hstep t₀ T N +
        (mainSpaceConst₀ σ t₀ T Lfx LLx Lg +
          mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg * discreteCtrlLip mesh n N uArr) *
          simplexMeshDiam mesh := by
  have hlow := continuousValue_sub_discreteValueW_le ht hN hn hlam0 hδ0 hmesh htri hconvΩ hinw hx
    hU_comp hU_ne hU_conv hf_bdd hc_bdd hf_lip_x hf_lip_t hf_lip_u hc_lip_x hc_lip_t hc_lip_u
    hg_lip huArr huArr_min
  have hup := discreteValueW_sub_continuousValue_le ht hN hn hlam0 hδ0 hmesh htri hconvΩ hinw hx
    hU_comp hU_ne hf_bdd hc_bdd hf_lip_x hf_lip_t hc_lip_x hc_lip_t hg_lip hca
  have hextra := mainSpaceConst₁_mul_ctrlLip_nonneg (σ := σ) (Lfx := Lfx)
    (by linarith [hmesh.two_le_σ]) ht.le hU_ne hf_lip_u hc_lip_x hc_lip_u hg_lip huArr
  rw [abs_sub_le_iff]; exact ⟨by linarith, hlow⟩

/-- Existence of an optimal discrete control array satisfying the Theorem 3 error bound. -/
theorem exists_optimal_discreteCtrl_abs_discreteValueW_sub_le [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf Lfx Lft Lfu ML Mg LLx LLt LLu Lg : ℝ} {N n : ℕ} {x : Euc[d]}
    (ht : t₀ < T) (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hx : x ∈ closure Ω) (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (hf_lip_t : IsDynTimeLip f U t₀ T Lft)
    (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu) (hc_lip_x : IsCostStateLip L U t₀ T LLx)
    (hc_lip_t : IsCostTimeLip L U t₀ T LLt) (hc_lip_u : IsCostCtrlLip L U t₀ T LLu)
    (hg_lip : IsFinalCostLip g Lg) (hca : HasConvexDynCostImage f L U t₀ T) :
    ∃ uArr, IsDiscreteCtrl mesh U n N uArr ∧
      discreteCost f L g hmesh htri t₀ T lam N n x uArr =
        discreteValueW f L g hmesh htri U t₀ T lam N n x ∧
      |discreteValueW f L g hmesh htri U t₀ T lam N n x -
          continuousValue f L g U lam (gridTime t₀ T N n) T x| ≤
        mainTimeErrorConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg * hstep t₀ T N +
          (mainSpaceConst₀ σ t₀ T Lfx LLx Lg +
            mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg * discreteCtrlLip mesh n N uArr) *
            simplexMeshDiam mesh := by
  obtain ⟨uArr, huArr, huArr_min⟩ := exists_min_discreteCost hmesh htri hU_comp hU_ne hf_bdd
    hc_bdd ht.le hN hn.le hconvΩ hinw x
  exact ⟨uArr, huArr, huArr_min, abs_discreteValueW_sub_continuousValue_le ht hN hn hlam0 hδ0
    hmesh htri hconvΩ hinw hx hU_comp hU_ne hU_conv hf_bdd hc_bdd hf_lip_x hf_lip_t hf_lip_u
    hc_lip_x hc_lip_t hc_lip_u hg_lip hca huArr huArr_min⟩

end MainTheorem3

/-! ### 5. Fractional Spatial Convergence Rate (Remark 1) -/

section Remark1

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Remark 1 (`finite_horizon_rev.tex`): if `L_u ≤ C_u k^{-α}`, Theorem 3 yields the
fractional spatial bound `(C_{2,0} k^α + C_{2,1} C_u) k^{1 - α}`. -/
theorem abs_discreteValueW_sub_continuousValue_le_rpow [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf Lfx Lft Lfu ML Mg LLx LLt LLu Lg α Cu : ℝ} {N n : ℕ}
    {x : Euc[d]} (ht : t₀ < T) (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam)
    (hδ0 : 0 ≤ deltaH t₀ T N lam) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (hconvΩ : Convex ℝ (closure Ω))
    (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N)) (hx : x ∈ closure Ω) (hU_comp : IsCompact U)
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (hf_lip_x : IsDynStateLip f U t₀ T Lfx)
    (hf_lip_t : IsDynTimeLip f U t₀ T Lft) (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu)
    (hc_lip_x : IsCostStateLip L U t₀ T LLx) (hc_lip_t : IsCostTimeLip L U t₀ T LLt)
    (hc_lip_u : IsCostCtrlLip L U t₀ T LLu) (hg_lip : IsFinalCostLip g Lg)
    (hca : HasConvexDynCostImage f L U t₀ T) (hLfu0 : 0 ≤ Lfu) (hLLu0 : 0 ≤ LLu)
    {uArr : ℕ → Euc[d] → Euc[m]} (huArr : IsDiscreteCtrl mesh U n N uArr) (huArr_min :
      discreteCost f L g hmesh htri t₀ T lam N n x uArr =
        discreteValueW f L g hmesh htri U t₀ T lam N n x) (hk_pos : 0 < simplexMeshDiam mesh)
    (hLu : discreteCtrlLip mesh n N uArr ≤ Cu * (simplexMeshDiam mesh) ^ (-α)) :
    |discreteValueW f L g hmesh htri U t₀ T lam N n x -
        continuousValue f L g U lam (gridTime t₀ T N n) T x| ≤
      mainTimeErrorConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg * hstep t₀ T N +
        (mainSpaceConst₀ σ t₀ T Lfx LLx Lg * (simplexMeshDiam mesh) ^ α +
          mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg * Cu) *
          (simplexMeshDiam mesh) ^ (1 - α) := by
  let k := simplexMeshDiam mesh
  have hbase := abs_discreteValueW_sub_continuousValue_le ht hN hn hlam0 hδ0 hmesh htri hconvΩ
    hinw hx hU_comp hU_ne hU_conv hf_bdd hc_bdd hf_lip_x hf_lip_t hf_lip_u hc_lip_x hc_lip_t
    hc_lip_u hg_lip hca huArr huArr_min
  have hC21 := mainSpaceConst₁_nonneg (σ := σ) (Lfx := Lfx) (by linarith [hmesh.two_le_σ]) ht.le
    hLfu0 (hc_lip_x.nonneg hU_ne ht.le) hLLu0 hg_lip.nonneg
  have hterm1 : mainSpaceConst₀ σ t₀ T Lfx LLx Lg * k =
      (mainSpaceConst₀ σ t₀ T Lfx LLx Lg * k ^ α) * k ^ (1 - α) := by
    rw [mul_assoc, ← Real.rpow_add hk_pos, add_sub_cancel, Real.rpow_one]
  have hk_neg : k ^ (-α) * k = k ^ (1 - α) := by
    simpa [Real.rpow_one, neg_add_eq_sub] using (Real.rpow_add hk_pos (-α) 1).symm
  have hterm2 : mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg * discreteCtrlLip mesh n N uArr * k ≤
      (mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg * Cu) * k ^ (1 - α) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu hC21) hk_pos.le).trans_eq (by
      dsimp only [k]; rw [← hk_neg]; ring)
  refine hbase.trans ?_; dsimp only [k] at hterm1 hterm2; linarith

/-- Remark 1 (`finite_horizon_rev.tex`): when `k ≤ 1` and `0 ≤ α`, `O(h + k^{1 - α})` holds
with spatial constant `C_{2,0} + C_{2,1} C_u`. -/
theorem abs_discreteValueW_sub_continuousValue_le_rpow_of_diam_le_one [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam Mf Lfx Lft Lfu ML Mg LLx LLt LLu Lg α Cu : ℝ} {N n : ℕ}
    {x : Euc[d]} (ht : t₀ < T) (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam)
    (hδ0 : 0 ≤ deltaH t₀ T N lam) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (hconvΩ : Convex ℝ (closure Ω))
    (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N)) (hx : x ∈ closure Ω) (hU_comp : IsCompact U)
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hc_bdd : IsCostBounded L g U t₀ T ML Mg) (hf_lip_x : IsDynStateLip f U t₀ T Lfx)
    (hf_lip_t : IsDynTimeLip f U t₀ T Lft) (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu)
    (hc_lip_x : IsCostStateLip L U t₀ T LLx) (hc_lip_t : IsCostTimeLip L U t₀ T LLt)
    (hc_lip_u : IsCostCtrlLip L U t₀ T LLu) (hg_lip : IsFinalCostLip g Lg)
    (hca : HasConvexDynCostImage f L U t₀ T) (hLfu0 : 0 ≤ Lfu) (hLLu0 : 0 ≤ LLu)
    {uArr : ℕ → Euc[d] → Euc[m]} (huArr : IsDiscreteCtrl mesh U n N uArr) (huArr_min :
      discreteCost f L g hmesh htri t₀ T lam N n x uArr =
        discreteValueW f L g hmesh htri U t₀ T lam N n x) (hk_pos : 0 < simplexMeshDiam mesh)
    (hk1 : simplexMeshDiam mesh ≤ 1) (hα0 : 0 ≤ α)
    (hLu : discreteCtrlLip mesh n N uArr ≤ Cu * (simplexMeshDiam mesh) ^ (-α)) :
    |discreteValueW f L g hmesh htri U t₀ T lam N n x -
        continuousValue f L g U lam (gridTime t₀ T N n) T x| ≤
      mainTimeErrorConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg * hstep t₀ T N +
        (mainSpaceConst₀ σ t₀ T Lfx LLx Lg +
          mainSpaceConst₁ σ t₀ T Lfx Lfu LLx LLu Lg * Cu) *
          (simplexMeshDiam mesh) ^ (1 - α) := by
  have hr := abs_discreteValueW_sub_continuousValue_le_rpow ht hN hn hlam0 hδ0 hmesh htri hconvΩ
    hinw hx hU_comp hU_ne hU_conv hf_bdd hc_bdd hf_lip_x hf_lip_t hf_lip_u hc_lip_x hc_lip_t
    hc_lip_u hg_lip hca hLfu0 hLLu0 huArr huArr_min hk_pos hLu
  have hC20 := consistencySpaceConst_nonneg (σ := σ) ht.le (hf_lip_x.nonneg hU_ne ht.le)
    (hc_lip_x.nonneg hU_ne ht.le) hg_lip.nonneg
  have hrpow_nn : 0 ≤ (simplexMeshDiam mesh) ^ (1 - α) := Real.rpow_nonneg hk_pos.le _
  have hmul : mainSpaceConst₀ σ t₀ T Lfx LLx Lg * (simplexMeshDiam mesh) ^ α ≤
      mainSpaceConst₀ σ t₀ T Lfx LLx Lg := by
    rw [mainSpaceConst₀_def]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hk_pos.le hk1 hα0) hC20).trans_eq
      (mul_one _)
  exact hr.trans (by gcongr)

end Remark1

/-! ### 6. Joint Non-Vacuity Witness on the Unit Square -/

section NonVacuityWitness

private def clamp01 (r : ℝ) : ℝ := max 0 (min 1 r)
private lemma clamp01_bounds (r : ℝ) : 0 ≤ clamp01 r ∧ clamp01 r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma abs_clamp01_sub_le (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  dsimp only [clamp01]; rw [abs_le]; constructor <;> simp only [max_def, min_def] <;> split_ifs <;>
    linarith [abs_nonneg (a - b), le_abs_self (a - b), neg_le_abs (a - b)]
private lemma clamp01_eq_self {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clamp01 r = r := by
  dsimp only [clamp01]; rw [min_eq_right h1, max_eq_right h0]
private lemma abs_zero_sub_le {k : ℕ} [NeZero k] (x y : Euc[k]) : |x 0 - y 0| ≤ ‖x - y‖ := by
  simpa only [← Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
private lemma norm_vec2_sub_vec2_zero (a b : ℝ) :
    ‖TaylorHood.vec2 a 0 - TaylorHood.vec2 b 0‖ = |a - b| := by
  have hsub : TaylorHood.vec2 a 0 - TaylorHood.vec2 b 0 = TaylorHood.vec2 (a - b) 0 :=
    PiLp.ext fun i ↦ by fin_cases i <;> simp [TaylorHood.vec2_zero, TaylorHood.vec2_one]
  have hsq : ‖TaylorHood.vec2 (a - b) 0‖ ^ 2 = |a - b| ^ 2 := by
    rw [TaylorHood.norm_vec2_sq, sq_abs]; ring
  rw [hsub]; nlinarith [norm_nonneg (TaylorHood.vec2 (a - b) 0), abs_nonneg (a - b)]

/-- Joint non-vacuity witness for Theorem 3 on `(0, 1)²` (`uniformTriMesh 2`): exhibits a
genuinely state-, control-, and time-dependent problem satisfying every standing hypothesis
simultaneously with strictly positive error constants and non-trivial control and cost sets. -/
theorem exists_mainTheorem_nondegenerate :
    let Ω := TaylorHood.unitSquareOpen; let mesh := TaylorHood.uniformTriMesh 2 Nat.zero_lt_two
    let hmesh := isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two
    ∃ (f : Euc[2] → Euc[1] → ℝ → Euc[2]) (L : Euc[2] → Euc[1] → ℝ → ℝ) (g : Euc[2] → ℝ)
      (U : Set Euc[1]) (Mf Lfx Lft Lfu ML Mg LLx LLt LLu Lg : ℝ) (x : Euc[2]),
      x ∈ closure Ω ∧ U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧ Convex ℝ (closure Ω) ∧
      IsInwardDyn f Ω U 0 1 (hstep 0 1 2) ∧ IsDynBounded f U 0 1 Mf ∧
      IsCostBounded L g U 0 1 ML Mg ∧ IsDynStateLip f U 0 1 Lfx ∧ IsDynTimeLip f U 0 1 Lft ∧
      IsDynCtrlLip f U 0 1 Lfu ∧ IsCostStateLip L U 0 1 LLx ∧ IsCostTimeLip L U 0 1 LLt ∧
      IsCostCtrlLip L U 0 1 LLu ∧ IsFinalCostLip g Lg ∧ HasConvexDynCostImage f L U 0 1 ∧
      0 ≤ Lfu ∧ 0 ≤ LLu ∧ 0 ≤ deltaH 0 1 2 (1 / 2) ∧ (∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂) ∧
      (∃ x₁ ∈ closure Ω, ∃ x₂ ∈ closure Ω, g x₁ ≠ g x₂) ∧ 0 < hstep 0 1 2 ∧
      0 < simplexMeshDiam mesh ∧
      0 < mainTimeErrorConst 2 (2 + 2 * Real.sqrt 2) 0 1 (1 / 2) Mf Lfx Lft ML Mg LLx LLt Lg ∧
      0 < mainSpaceConst₀ (2 + 2 * Real.sqrt 2) 0 1 Lfx LLx Lg ∧
      0 < mainSpaceConst₁ (2 + 2 * Real.sqrt 2) 0 1 Lfx Lfu LLx LLu Lg ∧
      ∃ uArr, IsDiscreteCtrl mesh U 0 2 uArr ∧
        discreteCost f L g hmesh htri 0 1 (1 / 2) 2 0 x uArr =
          discreteValueW f L g hmesh htri U 0 1 (1 / 2) 2 0 x ∧
        |discreteValueW f L g hmesh htri U 0 1 (1 / 2) 2 0 x -
            continuousValue f L g U (1 / 2) (gridTime 0 1 2 0) 1 x| ≤
          mainTimeErrorConst 2 (2 + 2 * Real.sqrt 2) 0 1 (1 / 2) Mf Lfx Lft ML Mg LLx LLt Lg *
            hstep 0 1 2 + (mainSpaceConst₀ (2 + 2 * Real.sqrt 2) 0 1 Lfx LLx Lg +
            mainSpaceConst₁ (2 + 2 * Real.sqrt 2) 0 1 Lfx Lfu LLx LLu Lg *
              discreteCtrlLip mesh 0 2 uArr) * simplexMeshDiam mesh := by
  intro Ω mesh hmesh htri
  let f : Euc[2] → Euc[1] → ℝ → Euc[2] := fun y u s ↦
    TaylorHood.vec2 ((1 / 2) * (1 / 2 - clamp01 (y 0)) + (1 / 8) * u 0 + (1 / 8) * clamp01 s) 0
  let L : Euc[2] → Euc[1] → ℝ → ℝ := fun y u s ↦
    clamp01 (y 0) + (1 / 2) * u 0 + (1 / 2) * clamp01 s
  let g : Euc[2] → ℝ := fun y ↦ clamp01 (y 0)
  let U : Set Euc[1] := {u | u 0 ∈ Set.Icc (-1 : ℝ) 1}; let x₀ := TaylorHood.vec2 (1 / 2) (1 / 2)
  have hx₀ : x₀ ∈ closure Ω := by
    rw [TaylorHood.closure_unitSquareOpen, TaylorHood.mem_unitSquareClosed_iff]
    simp only [x₀, TaylorHood.vec2_zero, TaylorHood.vec2_one]; norm_num
  have hU_ne : U.Nonempty := ⟨0, by simp [U]⟩
  have hU_comp : IsCompact U := by
    let e₁ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    rw [show U = (fun r : ℝ ↦ r • e₁) '' Set.Icc (-1 : ℝ) 1 from Set.ext fun u ↦
      ⟨fun hu ↦ ⟨u 0, hu, PiLp.ext fun i ↦ by fin_cases i; simp [e₁]⟩,
        by rintro ⟨r, hr, rfl⟩; simpa [U, e₁] using hr⟩]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  have hU_conv : Convex ℝ U := fun _ h₁ _ h₂ _ _ ha hb hab ↦ convex_Icc (-1 : ℝ) 1 h₁ h₂ ha hb hab
  have hconvΩ : Convex ℝ (closure Ω) := convex_unitSquareOpen.closure
  have hinw : IsInwardDyn f Ω U 0 1 (hstep 0 1 2) := isInwardDyn_iff.mpr fun y hy u hu s hs ↦ by
    rw [TaylorHood.closure_unitSquareOpen, TaylorHood.mem_unitSquareClosed_iff] at hy ⊢
    rcases hy with ⟨⟨hy0, hy1⟩, hy2⟩; rcases hs with ⟨hs0, hs1⟩
    have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := hu
    have hstep_val : hstep 0 1 2 = (1 / 2 : ℝ) := by rw [hstep_def]; norm_num
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hstep_val, f, TaylorHood.vec2_zero,
      TaylorHood.vec2_one, clamp01_eq_self hy0 hy1, clamp01_eq_self hs0 hs1, mul_zero, add_zero]
    exact ⟨⟨by linarith, by linarith⟩, hy2⟩
  have h_clamp : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
  have h_cy : Continuous (fun p : Euc[2] × Euc[1] × ℝ ↦ clamp01 (p.1 0)) :=
    h_clamp.comp ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_fst)
  have h_cu : Continuous (fun p : Euc[2] × Euc[1] × ℝ ↦ p.2.1 0) :=
    (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp (continuous_fst.comp continuous_snd)
  have h_cs : Continuous (fun p : Euc[2] × Euc[1] × ℝ ↦ clamp01 p.2.2) :=
    h_clamp.comp (continuous_snd.comp continuous_snd)
  have hf_bdd : IsDynBounded f U 0 1 (1 / 2) := isDynBounded_iff.mpr ⟨by
    have hvec : (fun p : Euc[2] × Euc[1] × ℝ ↦ f p.1 p.2.1 p.2.2) = fun p ↦
        ((1 / 2) * (1 / 2 - clamp01 (p.1 0)) + (1 / 8) * p.2.1 0 + (1 / 8) * clamp01 p.2.2) •
          TaylorHood.vec2 1 0 := by
      ext p i; fin_cases i <;> simp [f, TaylorHood.vec2_zero, TaylorHood.vec2_one]
    rw [hvec]; exact (((continuous_const.mul (continuous_const.sub h_cy)).add
      (continuous_const.mul h_cu)).add (continuous_const.mul h_cs)).smul
      continuous_const |>.continuousOn, fun y u hu s _ ↦ (supNorm_le_iff (by norm_num)).mpr
    fun i ↦ by
      have hcy := clamp01_bounds (y 0); have hcs := clamp01_bounds s
      have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := hu; fin_cases i
      · change |f y u s 0| ≤ 1 / 2; simp only [f, TaylorHood.vec2_zero, abs_le]; constructor <;>
          linarith
      · change |f y u s 1| ≤ 1 / 2; simp [f, TaylorHood.vec2_one]⟩
  have hc_bdd : IsCostBounded L g U 0 1 2 1 := isCostBounded_iff.mpr
    ⟨((h_cy.add (continuous_const.mul h_cu)).add (continuous_const.mul h_cs)).continuousOn,
      h_clamp.comp (PiLp.continuous_apply 2 _ (0 : Fin 2)), fun y u hu s _ ↦ by
        have hcy := clamp01_bounds (y 0); have hcs := clamp01_bounds s
        have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := hu
        dsimp only [L]; rw [abs_le]; constructor <;> linarith,
      fun y ↦ by have hcy := clamp01_bounds (y 0); dsimp only [g]; rw [abs_le]; constructor <;>
        linarith⟩
  have hf_sub : ∀ x y u₁ u₂ s₁ s₂, ‖f x u₁ s₁ - f y u₂ s₂‖ =
      |(1 / 2) * (clamp01 (y 0) - clamp01 (x 0)) + (1 / 8) * (u₁ 0 - u₂ 0) +
        (1 / 8) * (clamp01 s₁ - clamp01 s₂)| := fun x y u₁ u₂ s₁ s₂ ↦ by
    change ‖TaylorHood.vec2 _ 0 - TaylorHood.vec2 _ 0‖ = _; rw [norm_vec2_sub_vec2_zero]; ring_nf
  have hL_sub : ∀ x y u₁ u₂ s₁ s₂, L x u₁ s₁ - L y u₂ s₂ = (clamp01 (x 0) - clamp01 (y 0)) +
      (1 / 2) * (u₁ 0 - u₂ 0) + (1 / 2) * (clamp01 s₁ - clamp01 s₂) := fun _ _ _ _ _ _ ↦ by
    dsimp only [L]; ring
  have ⟨h012, h018⟩ : (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 8 := by constructor <;> norm_num
  have hf_lip_x : IsDynStateLip f U 0 1 (1 / 2) := isDynStateLip_iff.mpr fun x y u _ s _ ↦ by
    rw [hf_sub]; simp only [sub_self, mul_zero, add_zero, abs_mul, abs_of_pos h012, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left ((abs_clamp01_sub_le _ _).trans (abs_zero_sub_le x y)) h012.le
  have hf_lip_t : IsDynTimeLip f U 0 1 (1 / 8) := isDynTimeLip_iff.mpr fun x u _ s₁ _ s₂ _ ↦ by
    rw [hf_sub]; simp only [sub_self, mul_zero, add_zero, zero_add, abs_mul, abs_of_pos h018]
    exact mul_le_mul_of_nonneg_left (abs_clamp01_sub_le s₁ s₂) h018.le
  have hf_lip_u : IsDynCtrlLip f U 0 1 (1 / 8) := isDynCtrlLip_iff.mpr fun x u₁ _ u₂ _ s _ ↦ by
    rw [hf_sub]; simp only [sub_self, mul_zero, add_zero, zero_add, abs_mul, abs_of_pos h018]
    exact mul_le_mul_of_nonneg_left (abs_zero_sub_le u₁ u₂) h018.le
  have hc_lip_x : IsCostStateLip L U 0 1 1 := isCostStateLip_iff.mpr fun x y u _ s _ ↦ by
    rw [hL_sub]; simp only [sub_self, mul_zero, add_zero, one_mul]
    exact (abs_clamp01_sub_le _ _).trans (abs_zero_sub_le x y)
  have hc_lip_t : IsCostTimeLip L U 0 1 (1 / 2) := isCostTimeLip_iff.mpr fun x u _ s₁ _ s₂ _ ↦ by
    rw [hL_sub]; simp only [sub_self, mul_zero, add_zero, zero_add, abs_mul, abs_of_pos h012]
    exact mul_le_mul_of_nonneg_left (abs_clamp01_sub_le s₁ s₂) h012.le
  have hc_lip_u : IsCostCtrlLip L U 0 1 (1 / 2) := isCostCtrlLip_iff.mpr fun x u₁ _ u₂ _ s _ ↦ by
    rw [hL_sub]; simp only [sub_self, mul_zero, add_zero, zero_add, abs_mul, abs_of_pos h012]
    exact mul_le_mul_of_nonneg_left (abs_zero_sub_le u₁ u₂) h012.le
  have hg_lip : IsFinalCostLip g 1 := isFinalCostLip_iff.mpr fun x y ↦ by
    dsimp only [g]; rw [one_mul]; exact (abs_clamp01_sub_le _ _).trans (abs_zero_sub_le x y)
  have hca : HasConvexDynCostImage f L U 0 1 := hasConvexDynCostImage_iff.mpr fun y s _ ↦ by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
    have hc : ∀ c : ℝ, c = a * c + b * c := fun c ↦ by rw [← add_mul, hab, one_mul]
    refine ⟨a • u₁ + b • u₂, hU_conv hu₁ hu₂ ha hb hab, Prod.ext (PiLp.ext fun i ↦ ?_) ?_⟩
    · fin_cases i
      · change f y (a • u₁ + b • u₂) s 0 =
          (a • (f y u₁ s, L y u₁ s) + b • (f y u₂ s, L y u₂ s)).1 0
        simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f,
          TaylorHood.vec2_zero]
        rw [show (1 / 2) * (1 / 2 - clamp01 (y 0)) + (1 / 8) * (a * u₁ 0 + b * u₂ 0) +
            (1 / 8) * clamp01 s = (1 / 2) * (1 / 2 - clamp01 (y 0)) + (1 / 8) * clamp01 s +
            (1 / 8) * (a * u₁ 0 + b * u₂ 0) by ring,
          hc ((1 / 2) * (1 / 2 - clamp01 (y 0)) + (1 / 8) * clamp01 s)]; ring
      · change f y (a • u₁ + b • u₂) s 1 =
          (a • (f y u₁ s, L y u₁ s) + b • (f y u₂ s, L y u₂ s)).1 1; simp [f, TaylorHood.vec2_one]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, L]
      rw [show clamp01 (y 0) + 1 / 2 * (a * u₁ 0 + b * u₂ 0) + 1 / 2 * clamp01 s =
        (clamp01 (y 0) + 1 / 2 * clamp01 s) + 1 / 2 * (a * u₁ 0 + b * u₂ 0) by ring,
        hc (clamp01 (y 0) + 1 / 2 * clamp01 s)]; ring
  have hδ0 : 0 ≤ deltaH 0 1 2 (1 / 2) := by rw [deltaH_def, hstep_def]; norm_num
  have hU_nt : ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂ := by
    let u₁ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
    let u₂ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    refine ⟨u₁, by simp [U, u₁], u₂, by simp [U, u₂], fun h ↦ ?_⟩
    have hv := congrArg (fun v : Euc[1] ↦ v 0) h
    simp only [u₁, u₂, PiLp.single_apply, ite_true] at hv; norm_num at hv
  have hg_nt : ∃ x₁ ∈ closure Ω, ∃ x₂ ∈ closure Ω, g x₁ ≠ g x₂ := by
    refine ⟨TaylorHood.vec2 0 0, ?_, TaylorHood.vec2 1 0, ?_, by
      simp [g, clamp01, TaylorHood.vec2_zero]⟩ <;>
    · rw [TaylorHood.closure_unitSquareOpen, TaylorHood.mem_unitSquareClosed_iff]; simp
  have hh_pos := hstep_pos (by norm_num : (0 : ℝ) < 1) Nat.zero_lt_two
  have hk_pos : 0 < simplexMeshDiam mesh := by
    rw [show mesh = TaylorHood.uniformTriMesh 2 Nat.zero_lt_two from rfl,
      simplexMeshDiam_uniformTriMesh 2 Nat.zero_lt_two]; positivity
  have hc1_pos : 0 < mainTimeErrorConst 2 (2 + 2 * Real.sqrt 2) 0 1 (1 / 2) (1 / 2) (1 / 2)
      (1 / 8) 2 1 1 (1 / 2) 1 := by
    rw [mainTimeErrorConst_def, consistencyTimeConst_def, surrTimeErrorConst_def,
      trajTimeErrorConst_def, surrTrajErrorConst_def, sub_zero]; positivity
  have hc20_pos : 0 < mainSpaceConst₀ (2 + 2 * Real.sqrt 2) 0 1 (1 / 2) 1 1 := by
    rw [mainSpaceConst₀_def, consistencySpaceConst_def, trajSpaceErrorConst_def, sub_zero]
    positivity
  have hc21_pos : 0 < mainSpaceConst₁ (2 + 2 * Real.sqrt 2) 0 1 (1 / 2) (1 / 8) 1 (1 / 2) 1 := by
    rw [mainSpaceConst₁_def, interpFeedbackLipConst_def, feedbackTrajLipConst_def, sub_zero]
    positivity
  obtain ⟨uArr, huArr, huArr_min, hbound⟩ := exists_optimal_discreteCtrl_abs_discreteValueW_sub_le
    (f := f) (L := L) (g := g) (U := U) (t₀ := 0) (T := 1) (lam := 1 / 2) (N := 2) (n := 0)
    (x := x₀) (by norm_num) Nat.zero_lt_two Nat.zero_lt_two (by norm_num) hδ0 hmesh htri
    hconvΩ hinw hx₀ hU_comp hU_ne hU_conv hf_bdd hc_bdd hf_lip_x hf_lip_t hf_lip_u hc_lip_x
    hc_lip_t hc_lip_u hg_lip hca
  exact ⟨f, L, g, U, 1 / 2, 1 / 2, 1 / 8, 1 / 8, 2, 1, 1, 1 / 2, 1 / 2, 1, x₀, hx₀, hU_ne,
    hU_comp, hU_conv, hconvΩ, hinw, hf_bdd, hc_bdd, hf_lip_x, hf_lip_t, hf_lip_u, hc_lip_x,
    hc_lip_t, hc_lip_u, hg_lip, hca, h018.le, h012.le, hδ0, hU_nt, hg_nt, hh_pos, hk_pos,
    hc1_pos, hc20_pos, hc21_pos, uArr, huArr, huArr_min, hbound⟩

end NonVacuityWitness

end Papers.arxiv_2602_16574

end

