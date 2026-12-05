module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou,
   Tong Zhang, "StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large
   Language Models", arXiv:2604.15416 (v2), https://arxiv.org/abs/2604.15416. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15416.ConvexUpperBase
public import Papers.arxiv_2604_15416.ConvexUpperSCO

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# OCO Expected Regret Bounds for Online StoSignSGD

Formalization of the ghost-iterate expected OCO regret bounds (`thm:oco-bound-expected`,
`thm:oco-bound`), oblivious convex regret bound, and box-constrained block shifting-regret lemmas
for `arXiv:2604.15416v2`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Section 2.2–2.3 (`arxiv.tex:113-153`): `\label{alg:online-stosignsgd}`,
  `\label{eq:online-stosignsgd}`, `\label{thm:oco-bound}`.
- Appendix C.1 (`arxiv.tex:1233-1273`): telescoping bound (`\label{eq:convex-telescoping}`).
- Appendix C.2 (`arxiv.tex:1275-1351`): `\label{thm:oco-bound-expected}`, ghost-iterate analysis
  (`\label{eq:ghost-iterate}`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2604_15416

open scoped Papers.arxiv_2604_15416

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Online convex optimization expected regret (`thm:oco-bound-expected`, `thm:oco-bound`) -/

section OCO

private lemma continuous_supportFn {d : ℕ} {X : Set (RVec d)} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) :
    Continuous fun s : RVec d ↦ sSup ((fun u ↦ ⟪s, u⟫_ℝ) '' X) := by
  obtain ⟨R, hR⟩ := hX.isCompact.isBounded.subset_closedBall (0 : RVec d)
  obtain ⟨u₀, hu₀⟩ := hX.nonempty
  have hR_nn : 0 ≤ R := (norm_nonneg u₀).trans (mem_closedBall_zero_iff.mp (hR hu₀))
  refine LipschitzWith.continuous (LipschitzWith.of_le_add_mul
    (f := fun s : RVec d ↦ sSup ((fun u ↦ ⟪s, u⟫_ℝ) '' X)) ⟨R, hR_nn⟩
    fun s₁ s₂ ↦ csSup_le ⟨_, u₀, hu₀, rfl⟩ fun _ ⟨u, hu, e⟩ ↦ e ▸ ?_)
  rw [show (fun u ↦ ⟪s₁, u⟫_ℝ) u = ⟪s₂, u⟫_ℝ + ⟪s₁ - s₂, u⟫_ℝ by
      dsimp only; rw [inner_sub_left]; ring, dist_eq_norm, mul_comm _ ‖s₁ - s₂‖]
  exact add_le_add (le_csSup (hX.isCompact.image (continuous_inner.comp (continuous_const.prodMk
    continuous_id))).bddAbove ⟨u, hu, rfl⟩) ((real_inner_le_norm _ u).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hu)) (norm_nonneg _)))

private lemma sSup_add_image {α : Type*} {X : Set α} (hX_ne : X.Nonempty) (c : ℝ)
    {φ : α → ℝ} (hφ : BddAbove (φ '' X)) : sSup ((fun u ↦ c + φ u) '' X) = c + sSup (φ '' X) :=
  have ⟨u₀, hu₀⟩ := hX_ne; have ⟨M, hM⟩ := hφ
  le_antisymm (csSup_le ⟨c + φ u₀, u₀, hu₀, rfl⟩ fun _ ⟨u, hu, e⟩ ↦ e ▸ add_le_add_right
    (le_csSup ⟨M, hM⟩ ⟨u, hu, rfl⟩) c) ((add_comm c _).symm ▸ le_sub_iff_add_le.mp <| csSup_le
    ⟨φ u₀, u₀, hu₀, rfl⟩ fun _ ⟨u, hu, e⟩ ↦ le_sub_iff_add_le.mpr <| e ▸ add_comm (φ u) c ▸
    le_csSup ⟨c + M, fun _ ⟨v, hv, e'⟩ ↦ e' ▸ add_le_add_right (hM ⟨v, hv, rfl⟩) c⟩ ⟨u, hu, rfl⟩)

/-- General ghost-iterate OCO expected regret bound from arbitrary `(x₁, G₀)` and antitone
positive step sizes `η`. -/
theorem oco_expected_regret_bound_from {d T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₁_mem : ∀ ω, x₁ ω ∈ X)
    (hx₁_meas : AEStronglyMeasurable x₁ P) (hG₀_meas : AEStronglyMeasurable G₀ P)
    {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)}
    (hg_meas : ∀ t : Fin T, AEStronglyMeasurable (g t) P)
    {η : ℕ → ℝ} (hη_pos : ∀ t : Fin T, 0 < η t.1) (hη_anti : ∀ s t : Fin T, s ≤ t → η t.1 ≤ η s.1)
    {G_ub : Ω → EuclideanSpace ℝ (Fin d)} {Lsum : ℝ}
    (hG_ub_bound : ∀ ω i, (onlineStoSignSGDTrajFrom X (x₁ ω) (G₀ ω) (padSeq fun s ↦ g s ω) η
      (padSeq fun s ↦ n s ω) T).2 i ≤ G_ub ω i)
    (hG_ub_int : Integrable (fun ω ↦ Convex.lpNorm 1 (G_ub ω)) P)
    (hG_ub_exp : ∫ ω, Convex.lpNorm 1 (G_ub ω) ∂P ≤ Lsum)
    (hn_law : ∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (x₁ ω, G₀ ω, g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P) :
    let traj ω := onlineStoSignSGDTrajFrom X (x₁ ω) (G₀ ω) (padSeq fun s ↦ g s ω) η
      (padSeq fun s ↦ n s ω)
    Integrable (fun ω ↦ sSup ((fun x ↦ ∑ t : Fin T, ⟪g t ω, (traj ω t.1).1 - x⟫_ℝ) '' X)) P ∧
    ∫ ω, sSup ((fun x ↦ ∑ t : Fin T, ⟪g t ω, (traj ω t.1).1 - x⟫_ℝ) '' X) ∂P ≤
      (2 * DInf * Real.sqrt T + DInf ^ 2 / (2 * η (T - 1)) +
        (∑ t : Fin T, η t.1) / 2) * Lsum := by
  intro traj; have hn_m s := (hn_law s).aemeasurable.aestronglyMeasurable
  have htr_m k := aestronglyMeasurable_traj_fin hX hx₁_meas hG₀_meas hg_meas hn_m η k
  have hreg_int : Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T,
      ⟪g t ω, (traj ω t.1).1 - u⟫_ℝ) '' X)) P := by
    have hsSup ω : sSup ((fun u ↦ ∑ t : Fin T, ⟪g t ω, (traj ω t.1).1 - u⟫_ℝ) '' X) =
        (∑ t : Fin T, ⟪g t ω, (traj ω t.1).1⟫_ℝ) +
          sSup ((fun u ↦ ⟪- ∑ t : Fin T, g t ω, u⟫_ℝ) '' X) := by
      rw [show (fun u ↦ ∑ t : Fin T, ⟪g t ω, (traj ω t.1).1 - u⟫_ℝ) = fun u ↦ (∑ t : Fin T,
          ⟪g t ω, (traj ω t.1).1⟫_ℝ) + ⟪- ∑ t : Fin T, g t ω, u⟫_ℝ from funext fun u ↦ by
        simp_rw [inner_sub_right, Finset.sum_sub_distrib, inner_neg_left, sum_inner]; ring]
      exact sSup_add_image hX.nonempty _ (hX.isCompact.image
        (continuous_inner.comp (continuous_const.prodMk continuous_id))).bddAbove
    refine (hG_ub_int.const_mul ((T : ℝ) * DInf)).mono' (((Finset.aestronglyMeasurable_fun_sum
      Finset.univ fun t _ ↦ continuous_inner.comp_aestronglyMeasurable ((hg_meas t).prodMk
      (continuous_fst.comp_aestronglyMeasurable (htr_m t.1)))).add
      ((continuous_supportFn hX).comp_aestronglyMeasurable
        ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun t _ ↦ hg_meas t).neg))).congr
      (ae_of_all P fun ω ↦ (hsSup ω).symm)) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; obtain ⟨u₀, hu₀⟩ := hX.nonempty
    have hpt u (hu : u ∈ X) : |∑ t : Fin T, ⟪g t ω, (traj ω t.1).1 - u⟫_ℝ| ≤
        (T : ℝ) * DInf * Convex.lpNorm 1 (G_ub ω) := (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun t _ ↦
        (Convex.abs_inner_le_lpNorm_mul (p := 1) (q := ⊤) _ _).trans <|
        mul_le_mul (lpNorm_one_le_of_coord_le fun i ↦ by
          simpa only [padSeq_fin] using (onlineStoSignSGDTrajFrom_coord_le_of_lt X (x₁ ω) (G₀ ω)
            _ η _ t.2 i).trans (hG_ub_bound ω i)) (hX.lpNorm_sub_le
          (onlineStoSignSGDTrajFrom_mem hX (hx₁_mem ω) _ η _ t.1) hu) (Convex.lpNorm_nonneg ⊤ _)
          (Convex.lpNorm_nonneg 1 _)).trans_eq (by simp; ring)
    exact abs_le.mpr ⟨(abs_le.mp (hpt u₀ hu₀)).1.trans (le_csSup (hX.isCompact.image
      (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_inner.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id)))).bddAbove ⟨u₀, hu₀, rfl⟩),
      csSup_le ⟨_, u₀, hu₀, rfl⟩ fun _ ⟨u, hu, e⟩ ↦ e ▸ (abs_le.mp (hpt u hu)).2⟩
  let C : ℝ := DInf ^ 2 / (2 * η (T - 1)) + (∑ t : Fin T, η t.1) / 2
  have hC_nn : 0 ≤ C := add_nonneg (div_nonneg (sq_nonneg _) (mul_pos zero_lt_two (hη_pos
    ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩)).le) (div_nonneg (Finset.sum_nonneg fun t _ ↦
    (hη_pos t).le) zero_le_two)
  have hL_nn : 0 ≤ Lsum := (integral_nonneg fun ω ↦ Convex.lpNorm_nonneg 1 _).trans hG_ub_exp
  refine ⟨hreg_int, ?_⟩
  rcases hX.diam_nonneg.eq_or_lt with rfl | hD_pos
  · have h0 ω : sSup ((fun x ↦ ∑ t : Fin T, ⟪g t ω, (traj ω t.1).1 - x⟫_ℝ) '' X) = 0 :=
      sSup_image_eq_zero hX.nonempty fun x hx ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [eq_of_isConvexDomain_zero hX (onlineStoSignSGDTrajFrom_mem hX (hx₁_mem ω) _ η _ t.1)
          hx, sub_self, inner_zero_right]
    simp_rw [h0, integral_zero]; exact mul_nonneg (by rw [add_assoc]; positivity) hL_nn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, T = m + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  let μ : Measure (Fin (m + 1) → RVec d) := Measure.pi fun _ ↦ unifCubeMeasure d
  let γ : ℕ → ℝ := fun _ ↦ DInf / Real.sqrt (m + 1)
  let e (s : Fin (m + 1)) ω := g s ω - sgStep X x₁ G₀ g n η s ω
  let y_traj ω (nT : Fin (m + 1) → RVec d) :=
    onlineStoSignSGDTrajFrom X (x₁ ω) 0 (padSeq fun s ↦ e s ω) γ (padSeq nT)
  have hG_bd_step (s : Fin (m + 1)) ω i : (traj ω (s.1 + 1)).2 i ≤ G_ub ω i :=
    (onlineStoSignSGDTrajFrom_G_mono X (x₁ ω) (G₀ ω) _ η _ s.2 i).trans (hG_ub_bound ω i)
  have he_le (s : Fin (m + 1)) ω i : |e s ω i| ≤ 2 * G_ub ω i := by
    have hgi : |g s ω i| ≤ (traj ω (s.1 + 1)).2 i := by simp [traj, padSeq_fin]
    have hnn := (abs_nonneg _).trans hgi; dsimp only [e]
    rw [sgStep_def, trajFin_def, PiLp.sub_apply, Optimization.hadamardProd_apply]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hnn]
    linarith [mul_le_of_le_one_right hnn
      (abs_stochasticSign_le_one (traj ω (s.1 + 1)).2 (g s ω) (n s ω) i), hG_bd_step s ω i]
  have hghost_zero (t : Fin (m + 1)) : Integrable (fun ω ↦ ∫ nT, ⟪e t ω, (traj ω t.1).1 -
      (y_traj ω nT t.1).1⟫_ℝ ∂μ) P ∧ ∫ ω, (∫ nT, ⟪e t ω, (traj ω t.1).1 -
      (y_traj ω nT t.1).1⟫_ℝ ∂μ) ∂P = 0 := by
    have he_m (s : Fin (m + 1)) : AEStronglyMeasurable (e s) P :=
      let G := (continuous_snd.comp_aestronglyMeasurable (htr_m (s.1 + 1))).aemeasurable
      (hg_meas s).sub (measurable_hadamardProd.comp_aemeasurable (G.prodMk
        (measurable_stochasticSign.comp_aemeasurable (G.prodMk ((hg_meas s).aemeasurable.prodMk
          (hn_m s).aemeasurable))))).aestronglyMeasurable
    have hF_int : Integrable (fun z : Ω × (Fin (m + 1) → RVec d) ↦
        ⟪e t z.1, (traj z.1 t.1).1 - (y_traj z.1 z.2 t.1).1⟫_ℝ) (P.prod μ) :=
      integrable_inner_of_bound (he_m t).comp_fst ((continuous_fst.comp_aestronglyMeasurable
        (htr_m t.1)).comp_fst.sub (continuous_fst.comp_aestronglyMeasurable
        (aestronglyMeasurable_traj_fin hX hx₁_meas.comp_fst aestronglyMeasurable_const
          (fun s ↦ (he_m s).comp_fst) (fun s ↦ ((measurable_pi_apply s).comp
            measurable_snd).aestronglyMeasurable) γ t.1)))
        (fun z ↦ (lpNorm_one_le_of_coord_le (G := (2 : ℝ) • G_ub z.1) fun i ↦ by
          simpa using he_le t z.1 i).trans_eq (by simp [Convex.lpNorm_smul le_rfl]))
        (fun z ↦ hX.lpNorm_sub_le (onlineStoSignSGDTrajFrom_mem hX (hx₁_mem z.1) _ η _ t.1)
          (onlineStoSignSGDTrajFrom_mem hX (hx₁_mem z.1) _ γ _ t.1))
        ((hG_ub_int.comp_fst μ).const_mul 2)
    refine ⟨hF_int.integral_prod_left, ?_⟩
    rw [integral_integral_swap hF_int]; refine integral_eq_zero_of_ae (ae_of_all μ fun nT ↦ ?_)
    let tr_s (q : HistQ d (m + 1) t) :=
      onlineStoSignSGDTrajFrom X q.1 q.2.1 (prefixFst t q.2.2) η (prefixSnd t q.2.2)
    let ePre (q : HistQ d (m + 1) t) := padSeq fun s : Fin t ↦ (q.2.2 s).1 -
      Optimization.hadamardProd (tr_s q (s.1 + 1)).2
        (stochasticSign (tr_s q (s.1 + 1)).2 (q.2.2 s).1 (q.2.2 s).2)
    have hePre_m : Measurable ePre := (measurable_padSeq (T := t.1)).comp (measurable_pi_iff.mpr
      fun s ↦ let hgn := (measurable_pi_apply s).comp measurable_snd.snd
      let hG := measurable_snd.comp (measurable_traj_prefix hX η t (s.1 + 1))
      (measurable_fst.comp hgn).sub (measurable_hadamardProd.comp (hG.prodMk
        (measurable_stochasticSign.comp (hG.prodMk ((measurable_fst.comp hgn).prodMk
          (measurable_snd.comp hgn)))))))
    let vFun (q : HistQ d (m + 1) t) :=
      (tr_s q t.1).1 - (onlineStoSignSGDTrajFrom X q.1 0 (ePre q) γ (padSeq nT) t.1).1
    have hv_eq ω : vFun (x₁ ω, G₀ ω, histAt g n t ω) = (traj ω t.1).1 - (y_traj ω nT t.1).1 :=
      let htr {k} (hk : k ≤ t.1) := traj_prefix_eq X (x₁ ω) (G₀ ω) (g := (g · ω)) (n := (n · ω))
        η t hk
      congrArg₂ (· - ·) (congrArg Prod.fst (htr le_rfl)) (congrArg Prod.fst <|
        onlineStoSignSGDTrajFrom_eq_of_prefix X (x₁ ω) 0 γ (t := t.1) (fun s hs ↦ by
          simp only [ePre, padSeq_def, dite_eq_left hs, dite_eq_left (lt_trans hs t.2), e,
            sgStep_def, trajFin_def, tr_s, congrArg Prod.snd (htr (Nat.succ_le_of_lt hs))])
          fun _ _ ↦ rfl)
    obtain ⟨hint_ss, hint_g, heq_int⟩ := integral_traj_stochasticSign_inner_prefix_eq hX hx₁_meas
      hG₀_meas hg_meas η hn_law hn_indep hG_bd_step hG_ub_int t vFun
      ((measurable_fst.comp (measurable_traj_prefix hX η t t.1)).sub (measurable_fst.comp
        ((measurable_onlineStoSignSGDTrajFrom_eval hX γ t.1).comp (measurable_fst.prodMk
          (measurable_const.prodMk (hePre_m.prodMk measurable_const))))))
      fun ω ↦ by rw [hv_eq]; exact hX.lpNorm_sub_le (onlineStoSignSGDTrajFrom_mem hX
        (hx₁_mem ω) _ η _ t.1) (onlineStoSignSGDTrajFrom_mem hX (hx₁_mem ω) _ γ _ t.1)
    simp_rw [hv_eq] at hint_ss hint_g heq_int
    simpa only [e, inner_sub_left, Pi.zero_apply] using
      (integral_sub hint_g hint_ss).trans (sub_eq_zero.mpr heq_int.symm)
  have hpt (ω : Ω) : sSup ((fun x ↦ ∑ t : Fin (m + 1), ⟪g t ω, (traj ω t.1).1 - x⟫_ℝ) '' X) ≤
      (2 * DInf * Real.sqrt (m + 1) + C) * Convex.lpNorm 1 (G_ub ω) + ∑ t : Fin (m + 1),
      ∫ nT, ⟪e t ω, (traj ω t.1).1 - (y_traj ω nT t.1).1⟫_ℝ ∂μ := by
    obtain ⟨xStar, hxStar_mem, hxStar_max⟩ := hX.isCompact.exists_isMaxOn hX.nonempty
      (f := fun x : RVec d ↦ ∑ t : Fin (m + 1), ⟪g t ω, (traj ω t.1).1 - x⟫_ℝ)
      (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_inner.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id))).continuousOn
    have htel_x : ∑ t : Fin (m + 1), ⟪sgStep X x₁ G₀ g n η t ω, (traj ω t.1).1 - xStar⟫_ℝ ≤
        C * Convex.lpNorm 1 (G_ub ω) := by
      simpa only [padSeq_fin, traj, C] using onlineStoSignSGDTrajFrom_telescoping (Nat.succ_pos m)
        hX (hx₁_mem ω) _ hη_pos hη_anti _ (hG_ub_bound ω) hxStar_mem
    have hG_y η' (nT : Fin (m + 1) → RVec d) i : (onlineStoSignSGDTrajFrom X (x₁ ω) 0
        (padSeq (e · ω)) η' (padSeq nT) (m + 1)).2 i ≤ ((2 : ℝ) • G_ub ω) i := by
      have hnn := (abs_nonneg _).trans (he_le ⟨0, Nat.succ_pos m⟩ ω i)
      simpa [PiLp.smul_apply, smul_eq_mul] using (onlineStoSignSGDTrajFrom_G_le_coordHistNorm
        (T := m + 1) X (x₁ ω) 0 (padSeq (e · ω)) η' (padSeq nT) le_rfl i).trans
        (max_le hnn ((coordHistNorm_le_iff hnn).2 fun s ↦ by
          simpa only [padSeq_fin] using he_le s ω i))
    have hghost (t : Fin (m + 1)) := integral_traj_inner_eq (P := μ) hX (x₁ := fun _ ↦ x₁ ω)
      (G₀ := fun _ ↦ 0) (g := fun s _ ↦ e s ω) (n := fun s nT ↦ nT s)
      aestronglyMeasurable_const aestronglyMeasurable_const (fun _ ↦ aestronglyMeasurable_const) γ
      (fun s ↦ (measurePreserving_eval (fun _ : Fin (m + 1) ↦ unifCubeMeasure d) s).hasLaw)
      (fun s ↦ ((iIndepFun_pi (μ := fun _ : Fin (m + 1) ↦ unifCubeMeasure d)
        fun _ ↦ measurable_id.aemeasurable).indepFun_finset (Finset.Iio s) {s} (by simp)
        fun i ↦ measurable_pi_apply i).comp (measurable_const.prodMk (measurable_const.prodMk
          (measurable_const.prodMk (measurable_pi_iff.mpr fun j : Fin s ↦ measurable_const.prodMk
            (measurable_pi_apply ⟨⟨j.1, lt_trans j.2 s.2⟩, Finset.mem_Iio.mpr j.2⟩)))))
        (measurable_pi_apply (⟨s, Finset.mem_singleton_self s⟩ : ({s} : Finset (Fin (m + 1))))))
      (G_ub := fun _ ↦ (2 : ℝ) • G_ub ω) (fun s nT i ↦
        (onlineStoSignSGDTrajFrom_G_mono X (x₁ ω) 0 _ γ _ s.2 i).trans (hG_y γ nT i))
      (integrable_const _) (fun s _ ↦ hX.lpNorm_sub_le
        (onlineStoSignSGDTrajFrom_mem hX (hx₁_mem ω) _ γ _ s.1) hxStar_mem) t
    have htel_y_int : ∑ t : Fin (m + 1), ∫ nT, ⟪e t ω, (y_traj ω nT t.1).1 - xStar⟫_ℝ ∂μ ≤
        2 * DInf * Real.sqrt (m + 1) * Convex.lpNorm 1 (G_ub ω) := by
      rw [Finset.sum_congr rfl fun t _ ↦ (hghost t).2.2.symm,
        ← integral_finsetSum Finset.univ fun t _ ↦ (hghost t).1]
      refine (integral_mono (integrable_finsetSum Finset.univ fun t _ ↦ (hghost t).1)
        (integrable_const _) fun nT ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      have h := onlineStoSignSGDTrajFrom_telescoping_const (Nat.succ_pos m) hX hD_pos (hx₁_mem ω)
        (G₀ := 0) (padSeq (e · ω)) (padSeq nT) (G_ub := (2 : ℝ) • G_ub ω) (hG_y _ nT) hxStar_mem
      rw [Convex.lpNorm_smul le_rfl, abs_of_nonneg zero_le_two, Nat.cast_succ] at h
      simpa only [padSeq_fin, y_traj, γ] using h.trans_eq (by ring)
    have hdiff t : ⟪g t ω, (traj ω t.1).1 - xStar⟫_ℝ = ⟪sgStep X x₁ G₀ g n η t ω,
        (traj ω t.1).1 - xStar⟫_ℝ + (∫ nT, ⟪e t ω, (traj ω t.1).1 - (y_traj ω nT t.1).1⟫_ℝ ∂μ +
        ∫ nT, ⟪e t ω, (y_traj ω nT t.1).1 - xStar⟫_ℝ ∂μ) := by
      have hsp := (integral_sub (integrable_const ⟪e t ω, (traj ω t.1).1 - xStar⟫_ℝ)
        (hghost t).2.1).trans (by rw [integral_const, probReal_univ, one_smul])
      simp_rw [← inner_sub_right, sub_sub_sub_cancel_right] at hsp
      dsimp only [e] at hsp ⊢; rw [inner_sub_left] at hsp; linarith
    refine (csSup_le (Set.Nonempty.image _ ⟨xStar, hxStar_mem⟩) fun _ ⟨x, hx, ex⟩ ↦
      le_of_eq_of_le ex.symm (hxStar_max hx)).trans ?_
    simp_rw [hdiff, Finset.sum_add_distrib]; linarith [htel_x, htel_y_int]
  have hsum_int := integrable_finsetSum Finset.univ fun t _ ↦ (hghost_zero t).1
  refine (integral_mono hreg_int ((hG_ub_int.const_mul _).add hsum_int) hpt).trans ?_
  rw [Pi.add_def, integral_add (hG_ub_int.const_mul _) hsum_int, integral_const_mul,
    integral_finsetSum Finset.univ fun t _ ↦ (hghost_zero t).1, Finset.sum_eq_zero fun t _ ↦
    (hghost_zero t).2, add_zero, Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_left hG_ub_exp (add_nonneg (by positivity) hC_nn)).trans_eq
    (by dsimp only [C]; ring)

private theorem oco_expected_regret_from_coeff {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Set (RVec d)} {D_X : ℝ}
    (hX : IsConvexDomain X D_X) {x₁ G₀ : Ω → RVec d} (hx₁_mem : ∀ ω, x₁ ω ∈ X)
    (hx₁_m : AEStronglyMeasurable x₁ P) (hG₀_m : AEStronglyMeasurable G₀ P)
    {g n : Fin T → Ω → RVec d} (hg_m : ∀ t, AEStronglyMeasurable (g t) P) (η : ℕ → ℝ)
    {G_ub : Ω → RVec d} {Lsum : ℝ} (C_bd : ℝ) (hC_nn : 0 ≤ C_bd)
    (hG_bd : ∀ ω i, (trajFin X x₁ G₀ g n η ω T).2 i ≤ G_ub ω i)
    (hG_int : Integrable (fun ω ↦ Convex.lpNorm 1 (G_ub ω)) P)
    (hG_exp : ∫ ω, Convex.lpNorm 1 (G_ub ω) ∂P ≤ Lsum)
    (hn_law : ∀ t, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t, IndepFun (fun ω ↦ (x₁ ω, G₀ ω, g t ω, histAt g n t ω)) (n t) P)
    (hcoeff : 1 ≤ T → 0 < D_X → (∀ t : Fin T, 0 < η t.1) ∧ (∀ s t : Fin T, s ≤ t → η t.1 ≤ η s.1)
      ∧ 2 * D_X * Real.sqrt T + D_X ^ 2 / (2 * η (T - 1)) + (∑ t : Fin T, η t.1) / 2 ≤ C_bd) :
    Integrable (fun ω ↦ sSup ((fun x ↦ ∑ t : Fin T,
      ⟪g t ω, (trajFin X x₁ G₀ g n η ω t.1).1 - x⟫_ℝ) '' X)) P ∧ ∫ ω, sSup ((fun x ↦
      ∑ t : Fin T, ⟪g t ω, (trajFin X x₁ G₀ g n η ω t.1).1 - x⟫_ℝ) '' X) ∂P ≤ C_bd * Lsum := by
  have hL_nn : 0 ≤ Lsum := (integral_nonneg fun ω ↦ Convex.lpNorm_nonneg 1 _).trans hG_exp
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [sSup_image_eq_zero hX.nonempty fun _ _ ↦ rfl, mul_nonneg hC_nn hL_nn]
  rcases hX.diam_nonneg.eq_or_lt with rfl | hD_pos
  · have h0 ω : sSup ((fun u ↦ ∑ t : Fin T,
        ⟪g t ω, (trajFin X x₁ G₀ g n η ω t.1).1 - u⟫_ℝ) '' X) = 0 :=
      sSup_image_eq_zero hX.nonempty fun u hu ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [eq_of_isConvexDomain_zero hX (onlineStoSignSGDTrajFrom_mem hX (hx₁_mem ω) _ η _ t.1)
          hu, sub_self, inner_zero_right]
    simp [h0, mul_nonneg hC_nn hL_nn]
  obtain ⟨hpos, hanti, hbd⟩ := hcoeff hT hD_pos
  have h := oco_expected_regret_bound_from hT hX hx₁_mem hx₁_m hG₀_m hg_m hpos hanti
    hG_bd hG_int hG_exp hn_law hn_indep
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hbd hL_nn)⟩

/-- Expected linearized OCO regret bound for `η t = DInf / √(2(t + 1))`. -/
theorem thm_oco_bound_expected_sqrt {d T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X)
    {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (hn_law : ∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P) :
    let η : ℕ → ℝ := fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))
    let x : Fin T → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η (padSeq fun s ↦ n s ω) t.1).1
    Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T, ⟪g t ω, x t ω - u⟫_ℝ) '' X)) P ∧
    ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, ⟪g t ω, x t ω - u⟫_ℝ) '' X) ∂P ≤
      (2 + Real.sqrt 2) * DInf * (∑ i : Fin d, L i) * Real.sqrt T := by
  intro η x; dsimp only [x]; simp_rw [onlineStoSignSGDTraj_def]
  obtain ⟨hG_bd, hG_int, hG_exp⟩ := coordHistNorm_ub_setup X x₁ hL η n
  have h := oco_expected_regret_from_coeff hX (fun _ ↦ hx₁) aestronglyMeasurable_const
    aestronglyMeasurable_const hL.aestronglyMeasurable η ((2 + Real.sqrt 2) * DInf * Real.sqrt T)
    (by have := hX.diam_nonneg; positivity) hG_bd hG_int hG_exp hn_law (indepFun_lift_init x₁
    hn_indep) fun hT hD ↦ have ⟨h1, h2, h3⟩ := eta_sqrt_coeff_le hT hD
    ⟨h1, h2, by dsimp only [η] at *; linarith⟩
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- Expected linearized OCO regret bound for `η t = DInf / √T`. -/
theorem thm_oco_bound_expected_const {d T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X)
    {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (hn_law : ∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P) :
    let η : ℕ → ℝ := fun _ ↦ DInf / Real.sqrt T
    let x : Fin T → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η (padSeq fun s ↦ n s ω) t.1).1
    Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T, ⟪g t ω, x t ω - u⟫_ℝ) '' X)) P ∧
    ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, ⟪g t ω, x t ω - u⟫_ℝ) '' X) ∂P ≤
      3 * DInf * (∑ i : Fin d, L i) * Real.sqrt T := by
  intro η x; dsimp only [x]; simp_rw [onlineStoSignSGDTraj_def]
  obtain ⟨hG_bd, hG_int, hG_exp⟩ := coordHistNorm_ub_setup X x₁ hL η n
  have h := oco_expected_regret_from_coeff hX (fun _ ↦ hx₁) aestronglyMeasurable_const
    aestronglyMeasurable_const hL.aestronglyMeasurable η (3 * DInf * Real.sqrt T)
    (by have := hX.diam_nonneg; positivity) hG_bd hG_int hG_exp hn_law (indepFun_lift_init x₁
    hn_indep) fun hT hD ↦ have ⟨h1, h2, h3⟩ := eta_const_coeff_eq hT hD
    ⟨h1, h2, by dsimp only [η] at *; linarith⟩
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

private lemma expected_regret_le_linear {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Set (RVec d)} {DInf : ℝ} (hX : IsConvexDomain X DInf) (f : Fin T → Ω → RVec d → ℝ)
    (g x : Fin T → Ω → RVec d) (hf_sub : ∀ (t : Fin T) ω, IsSubgradientAt (f t ω) (x t ω) (g t ω))
    (hf_int : Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T, (f t ω (x t ω) - f t ω u)) '' X)) P)
    (hlin_int : Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T, ⟪g t ω, x t ω - u⟫_ℝ) '' X)) P) :
    ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, (f t ω (x t ω) - f t ω u)) '' X) ∂P ≤
      ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, ⟪g t ω, x t ω - u⟫_ℝ) '' X) ∂P :=
  integral_mono hf_int hlin_int fun ω ↦ have ⟨u₀, hu₀⟩ := hX.nonempty
    csSup_le ⟨_, u₀, hu₀, rfl⟩ fun _ ⟨u, hu, e⟩ ↦ e ▸ (Finset.sum_le_sum fun t _ ↦
      inner_sub_le_of_subgrad (hf_sub t ω)).trans (le_csSup (hX.isCompact.image
      (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_inner.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id)))).bddAbove ⟨u, hu, rfl⟩)

/-- **Full OCO expected regret bound (`thm:oco-bound-expected`)** covering both
`η t = DInf / √(2(t + 1))` (constant `2 + √2`) and `η t = DInf / √T` (constant `3`). -/
theorem thm_oco_bound_expected {d T : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X) (L : Fin d → ℝ) :
    (∀ {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
      (f₁ : Fin T → Ω₁ → EuclideanSpace ℝ (Fin d) → ℝ)
      {g₁ n₁ : Fin T → Ω₁ → EuclideanSpace ℝ (Fin d)},
      HasCoordGradHistBound P₁ g₁ L →
      (∀ t : Fin T, HasLaw (n₁ t) (unifCubeMeasure d) P₁) →
      (∀ t : Fin T, IndepFun (fun ω ↦ (g₁ t ω,
        fun s : Fin t ↦ (g₁ ⟨s.1, lt_trans s.2 t.2⟩ ω, n₁ ⟨s.1, lt_trans s.2 t.2⟩ ω)))
        (n₁ t) P₁) →
      (∀ (t : Fin T) (ω : Ω₁), IsSubgradientAt (f₁ t ω)
        ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g₁ s ω)
          (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n₁ s ω) t.1).1)
        (g₁ t ω)) →
      Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T,
        (f₁ t ω ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g₁ s ω)
          (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n₁ s ω) t.1).1) -
        f₁ t ω u)) '' X)) P₁ →
      let x₁_tr : Fin T → Ω₁ → EuclideanSpace ℝ (Fin d) := fun t ω ↦
        (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g₁ s ω)
          (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n₁ s ω) t.1).1
      ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, (f₁ t ω (x₁_tr t ω) - f₁ t ω u)) '' X) ∂P₁ ≤
        ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, ⟪g₁ t ω, x₁_tr t ω - u⟫_ℝ) '' X) ∂P₁ ∧
      ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, ⟪g₁ t ω, x₁_tr t ω - u⟫_ℝ) '' X) ∂P₁ ≤
        (2 + Real.sqrt 2) * DInf * (∑ i : Fin d, L i) * Real.sqrt T) ∧
    (∀ {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
      (f₂ : Fin T → Ω₂ → EuclideanSpace ℝ (Fin d) → ℝ)
      {g₂ n₂ : Fin T → Ω₂ → EuclideanSpace ℝ (Fin d)},
      HasCoordGradHistBound P₂ g₂ L →
      (∀ t : Fin T, HasLaw (n₂ t) (unifCubeMeasure d) P₂) →
      (∀ t : Fin T, IndepFun (fun ω ↦ (g₂ t ω,
        fun s : Fin t ↦ (g₂ ⟨s.1, lt_trans s.2 t.2⟩ ω, n₂ ⟨s.1, lt_trans s.2 t.2⟩ ω)))
        (n₂ t) P₂) →
      (∀ (t : Fin T) (ω : Ω₂), IsSubgradientAt (f₂ t ω)
        ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g₂ s ω)
          (fun _ ↦ DInf / Real.sqrt T) (padSeq fun s ↦ n₂ s ω) t.1).1)
        (g₂ t ω)) →
      Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T,
        (f₂ t ω ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g₂ s ω)
          (fun _ ↦ DInf / Real.sqrt T) (padSeq fun s ↦ n₂ s ω) t.1).1) -
        f₂ t ω u)) '' X)) P₂ →
      let x₂_tr : Fin T → Ω₂ → EuclideanSpace ℝ (Fin d) := fun t ω ↦
        (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g₂ s ω)
          (fun _ ↦ DInf / Real.sqrt T) (padSeq fun s ↦ n₂ s ω) t.1).1
      ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, (f₂ t ω (x₂_tr t ω) - f₂ t ω u)) '' X) ∂P₂ ≤
        ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, ⟪g₂ t ω, x₂_tr t ω - u⟫_ℝ) '' X) ∂P₂ ∧
      ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, ⟪g₂ t ω, x₂_tr t ω - u⟫_ℝ) '' X) ∂P₂ ≤
        3 * DInf * (∑ i : Fin d, L i) * Real.sqrt T) :=
  ⟨fun {_} _ {_} _ f₁ {g₁} {_} hL₁ hn₁_law hn₁_indep hf₁_sub hf₁_int ↦
    have hs := thm_oco_bound_expected_sqrt hX hx₁ hL₁ hn₁_law hn₁_indep
    ⟨expected_regret_le_linear hX f₁ g₁ _ hf₁_sub hf₁_int hs.1, hs.2⟩,
   fun {_} _ {_} _ f₂ {g₂} {_} hL₂ hn₂_law hn₂_indep hf₂_sub hf₂_int ↦
    have hc := thm_oco_bound_expected_const hX hx₁ hL₂ hn₂_law hn₂_indep
    ⟨expected_regret_le_linear hX f₂ g₂ _ hf₂_sub hf₂_int hc.1, hc.2⟩⟩

/-- **Main OCO expected regret bound (`thm:oco-bound`)** for `η t = DInf / √(2(t + 1))`:
`E[sup_{x ∈ X} ∑ t, (f_t(x_t) - f_t(x))] ≤ (2 + √2) DInf ‖L‖₁ √T`. -/
theorem thm_oco_bound {d T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X)
    (f : Fin T → Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (hn_law : ∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P)
    (hf_sub : ∀ (t : Fin T) (ω : Ω), IsSubgradientAt (f t ω)
      ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
        (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n s ω) t.1).1) (g t ω))
    (hf_int : Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T,
      (f t ω ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
        (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n s ω) t.1).1) -
      f t ω u)) '' X)) P) :
    let x : Fin T → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
        (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n s ω) t.1).1
    ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, (f t ω (x t ω) - f t ω u)) '' X) ∂P ≤
      (2 + Real.sqrt 2) * DInf * (∑ i : Fin d, L i) * Real.sqrt T :=
  have hs := thm_oco_bound_expected_sqrt hX hx₁ hL hn_law hn_indep
  (expected_regret_le_linear hX f g _ hf_sub hf_int hs.1).trans hs.2

private lemma integrable_sSup_oblivious_regret {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Set (RVec d)} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) (f : Fin T → RVec d → ℝ) (hf_cont : ∀ t, Continuous (f t))
    {x : Fin T → Ω → RVec d} (hx_m : ∀ t, AEStronglyMeasurable (x t) P)
    (hx_mem : ∀ (t : Fin T) ω, x t ω ∈ X) :
    Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T, (f t (x t ω) - f t u)) '' X)) P := by
  let Cf : ℝ := sSup ((fun u ↦ -∑ t : Fin T, f t u) '' X)
  simp_rw [show ∀ ω, sSup ((fun u ↦ ∑ t : Fin T, (f t (x t ω) - f t u)) '' X) =
      (∑ t : Fin T, (f t (x t ω) - 0)) + Cf from fun ω ↦ (congrArg (sSup <| · '' X) <|
    funext fun u ↦ by simp [sub_eq_add_neg, Finset.sum_add_distrib]).trans (sSup_add_image
    hX.nonempty _ (hX.isCompact.image (continuous_finsetSum Finset.univ fun t _ ↦
      hf_cont t).neg).bddAbove)]
  exact (integrable_finsetSum Finset.univ fun t _ ↦ integrable_continuous_sub_on hX (hf_cont t)
    (hx_m t) (hx_mem t) 0).add (integrable_const Cf)

/-- **Oblivious OCO expected regret bound** for deterministic convex losses `f_t : ℝ^d → ℝ`. -/
theorem thm_oco_bound_oblivious {d T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X)
    (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (hf_conv : ∀ t : Fin T, ConvexOn ℝ Set.univ (f t))
    {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (hn_law : ∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P)
    (hf_sub : ∀ (t : Fin T) (ω : Ω), IsSubgradientAt (f t)
      ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
        (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n s ω) t.1).1) (g t ω)) :
    let x : Fin T → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
        (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n s ω) t.1).1
    Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T, (f t (x t ω) - f t u)) '' X)) P ∧
    ∫ ω, sSup ((fun u ↦ ∑ t : Fin T, (f t (x t ω) - f t u)) '' X) ∂P ≤
      (2 + Real.sqrt 2) * DInf * (∑ i : Fin d, L i) * Real.sqrt T := by
  have hf_int : Integrable (fun ω ↦ sSup ((fun u ↦ ∑ t : Fin T,
      (f t ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
        (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n s ω) t.1).1) -
      f t u)) '' X)) P := by
    simp_rw [onlineStoSignSGDTraj_def]
    exact integrable_sSup_oblivious_regret hX f
      (fun t ↦ continuousOn_univ.mp ((hf_conv t).continuousOn isOpen_univ))
      (fun t ↦ continuous_fst.comp_aestronglyMeasurable (aestronglyMeasurable_traj_fin hX
        aestronglyMeasurable_const aestronglyMeasurable_const hL.aestronglyMeasurable
        (fun s ↦ (hn_law s).aemeasurable.aestronglyMeasurable) _ t.1))
      fun t _ ↦ onlineStoSignSGDTrajFrom_mem hX hx₁ _ _ _ t.1
  exact ⟨hf_int, thm_oco_bound hX hx₁ (fun t _ ↦ f t) hL hn_law hn_indep hf_sub hf_int⟩

private lemma isConvexDomain_boxBall_half {d : ℕ} {DInf : ℝ} (hD : 0 ≤ DInf) :
    IsConvexDomain (boxBall (d := d) (DInf / 2)) DInf := by
  rw [isConvexDomain_iff]
  refine ⟨nonempty_boxBall (by linarith), isClosed_boxBall _, convex_boxBall _, hD,
    fun x hx y hy ↦ ?_⟩
  rw [mem_boxBall_iff] at hx hy
  refine (lpNorm_top_le_iff hD).2 fun i ↦ ?_
  rw [PiLp.sub_apply]
  linarith [abs_sub (x i) (y i), hx i, hy i]

/-- Reusable block shifting-regret bound on `boxBall DInf` (`η k = √2 * DInf / √(k + 1)`)
starting from arbitrary `(x₁ ω, G₀ ω)` bounded by `G_ub`. -/
theorem oco_block_expected_regret_bound {d N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {DInf : ℝ} (hD : 0 ≤ DInf) {x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₁_mem : ∀ ω, x₁ ω ∈ boxBall DInf) (hx₁_meas : AEStronglyMeasurable x₁ P)
    (hG₀_meas : AEStronglyMeasurable G₀ P) {g n : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hg_meas : ∀ t : Fin N, AEStronglyMeasurable (g t) P)
    {G_ub : Ω → EuclideanSpace ℝ (Fin d)} {Lsum : ℝ}
    (hG_ub_bound : ∀ ω i,
      (onlineStoSignSGDTrajFrom (boxBall DInf) (x₁ ω) (G₀ ω) (padSeq fun s ↦ g s ω)
        (fun k ↦ Real.sqrt 2 * DInf / Real.sqrt ((k : ℝ) + 1))
        (padSeq fun s ↦ n s ω) N).2 i ≤ G_ub ω i)
    (hG_ub_int : Integrable (fun ω ↦ Convex.lpNorm 1 (G_ub ω)) P)
    (hG_ub_exp : ∫ ω, Convex.lpNorm 1 (G_ub ω) ∂P ≤ Lsum)
    (hn_law : ∀ t : Fin N, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin N, IndepFun (fun ω ↦ (x₁ ω, G₀ ω, g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P) :
    let η : ℕ → ℝ := fun k ↦ Real.sqrt 2 * DInf / Real.sqrt ((k : ℝ) + 1)
    let traj ω := onlineStoSignSGDTrajFrom (boxBall DInf) (x₁ ω) (G₀ ω)
      (padSeq fun s ↦ g s ω) η (padSeq fun s ↦ n s ω)
    Integrable (fun ω ↦
      sSup ((fun x ↦ ∑ t : Fin N, ⟪g t ω, (traj ω t.1).1 - x⟫_ℝ) '' boxBall DInf)) P ∧
    ∫ ω, sSup ((fun x ↦ ∑ t : Fin N, ⟪g t ω, (traj ω t.1).1 - x⟫_ℝ) '' boxBall DInf) ∂P ≤
      (4 + 2 * Real.sqrt 2) * DInf * Lsum * Real.sqrt N :=
  have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
    simpa using isConvexDomain_boxBall_half (d := d) (mul_nonneg zero_le_two hD)
  have hres := oco_expected_regret_from_coeff hX hx₁_mem hx₁_meas hG₀_meas hg_meas _
    ((4 + 2 * Real.sqrt 2) * DInf * Real.sqrt N) (by positivity) hG_ub_bound hG_ub_int hG_ub_exp
    hn_law hn_indep fun hN hD2 ↦ by
      simp_rw [show ∀ k : ℕ, Real.sqrt 2 * DInf / Real.sqrt ((k : ℝ) + 1) =
          (2 * DInf) / Real.sqrt (2 * ((k : ℝ) + 1)) from fun k ↦ by
        rw [Real.sqrt_mul zero_le_two]; field_simp; rw [Real.sq_sqrt zero_le_two]; ring]
      have ⟨h1, h2, h3⟩ := eta_sqrt_coeff_le hN hD2; exact ⟨h1, h2, by linarith⟩
  ⟨hres.1, hres.2.trans_eq (by ring)⟩

/-- Reusable block shifting-regret bound on `boxBall DInf` (`η _ = 2 * DInf / √N`). -/
theorem oco_block_expected_regret_bound_const {d N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {DInf : ℝ} (hD : 0 ≤ DInf) {x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₁_mem : ∀ ω, x₁ ω ∈ boxBall DInf) (hx₁_meas : AEStronglyMeasurable x₁ P)
    (hG₀_meas : AEStronglyMeasurable G₀ P) {g n : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hg_meas : ∀ t : Fin N, AEStronglyMeasurable (g t) P)
    {G_ub : Ω → EuclideanSpace ℝ (Fin d)} {Lsum : ℝ}
    (hG_ub_bound : ∀ ω i,
      (onlineStoSignSGDTrajFrom (boxBall DInf) (x₁ ω) (G₀ ω) (padSeq fun s ↦ g s ω)
        (fun _ ↦ 2 * DInf / Real.sqrt N) (padSeq fun s ↦ n s ω) N).2 i ≤ G_ub ω i)
    (hG_ub_int : Integrable (fun ω ↦ Convex.lpNorm 1 (G_ub ω)) P)
    (hG_ub_exp : ∫ ω, Convex.lpNorm 1 (G_ub ω) ∂P ≤ Lsum)
    (hn_law : ∀ t : Fin N, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin N, IndepFun (fun ω ↦ (x₁ ω, G₀ ω, g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P) :
    let η : ℕ → ℝ := fun _ ↦ 2 * DInf / Real.sqrt N
    let traj ω := onlineStoSignSGDTrajFrom (boxBall DInf) (x₁ ω) (G₀ ω)
      (padSeq fun s ↦ g s ω) η (padSeq fun s ↦ n s ω)
    Integrable (fun ω ↦
      sSup ((fun x ↦ ∑ t : Fin N, ⟪g t ω, (traj ω t.1).1 - x⟫_ℝ) '' boxBall DInf)) P ∧
    ∫ ω, sSup ((fun x ↦ ∑ t : Fin N, ⟪g t ω, (traj ω t.1).1 - x⟫_ℝ) '' boxBall DInf) ∂P ≤
      6 * DInf * Lsum * Real.sqrt N :=
  have hX : IsConvexDomain (boxBall (d := d) DInf) (2 * DInf) := by
    simpa using isConvexDomain_boxBall_half (d := d) (mul_nonneg zero_le_two hD)
  have hres := oco_expected_regret_from_coeff hX hx₁_mem hx₁_meas hG₀_meas hg_meas _
    (6 * DInf * Real.sqrt N) (by positivity) hG_ub_bound hG_ub_int hG_ub_exp hn_law hn_indep
    fun hN hD2 ↦ have ⟨h1, h2, h3⟩ := eta_const_coeff_eq hN hD2; ⟨h1, h2, by linarith⟩
  ⟨hres.1, hres.2.trans_eq (by ring)⟩

end OCO

end Papers.arxiv_2604_15416

end
