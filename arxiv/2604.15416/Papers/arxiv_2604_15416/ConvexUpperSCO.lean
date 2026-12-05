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

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Stochastic Convex Optimization and OCO Pseudo-Regret Bounds for Online StoSignSGD

Formalization of the prefix-unbiasedness helpers, the stochastic convex optimization (SCO)
convergence rate (`thm:convex-upper-bound`), and the OCO pseudo-regret upper bounds
(`thm:oco-bound-pseudo`) for `arXiv:2604.15416v2`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Section 2.2–2.3 (`arxiv.tex:113-172`): `\label{alg:online-stosignsgd}`,
  `\label{eq:online-stosignsgd}`.
- Appendix C.1 (`arxiv.tex:1233-1273`): `\label{eq:convex-stosignsgd}`,
  `\label{thm:convex-upper-bound}`, `\label{eq:convex-telescoping}`.
- Appendix C.2 (`arxiv.tex:1275-1351`): `\label{thm:oco-bound-pseudo}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2604_15416

open scoped Papers.arxiv_2604_15416

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma measurable_piLp_eval {d : ℕ} (i : Fin d) : Measurable fun v : RVec d ↦ v i :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

/-! ### Stochastic unbiasedness helpers and SCO upper bound (`thm:convex-upper-bound`) -/

section StochasticConvex

/-- Finite-horizon padded trajectory of Online StoSignSGD starting from `(x₁ ω, G₀ ω)`. -/
abbrev trajFin {d T : ℕ} {Ω : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)) (g n : Fin T → Ω → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ω : Ω) :=
  onlineStoSignSGDTrajFrom X (x₁ ω) (G₀ ω) (padSeq fun s ↦ g s ω) η (padSeq fun s ↦ n s ω)

theorem trajFin_def {d T : ℕ} {Ω : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)) (g n : Fin T → Ω → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ω : Ω) :
    trajFin X x₁ G₀ g n η ω =
      onlineStoSignSGDTrajFrom X (x₁ ω) (G₀ ω) (padSeq fun s ↦ g s ω) η
        (padSeq fun s ↦ n s ω) := by rfl

/-- Prefix `(g_s ω, n_s ω)_{s < t}` of subgradients and uniform noises prior to round `t`. -/
abbrev histAt {d T : ℕ} {Ω : Type*} (g n : Fin T → Ω → EuclideanSpace ℝ (Fin d))
    (t : Fin T) (ω : Ω) :
    Fin t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  fun s ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω)

/-- Scaled stochastic sign vector `G_{t+1} ⊙ S_{G_{t+1}}(g_t, n_t)` at step `t`. -/
abbrev sgStep {d T : ℕ} {Ω : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)) (g n : Fin T → Ω → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (t : Fin T) (ω : Ω) :=
  Optimization.hadamardProd (trajFin X x₁ G₀ g n η ω (t.1 + 1)).2
    (stochasticSign (trajFin X x₁ G₀ g n η ω (t.1 + 1)).2 (g t ω) (n t ω))

theorem sgStep_def {d T : ℕ} {Ω : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)) (g n : Fin T → Ω → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (t : Fin T) (ω : Ω) :
    sgStep X x₁ G₀ g n η t ω =
      Optimization.hadamardProd (trajFin X x₁ G₀ g n η ω (t.1 + 1)).2
        (stochasticSign (trajFin X x₁ G₀ g n η ω (t.1 + 1)).2 (g t ω) (n t ω)) := by rfl

/-- State-history space `(x₁, G₀, (g_s, n_s)_{s < t})` up to round `t`. -/
abbrev HistQ (d T : ℕ) (t : Fin T) :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    (Fin t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

theorem eq_of_isConvexDomain_zero {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsConvexDomain X 0) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) :
    x = y :=
  sub_eq_zero.mp <| (Convex.lpNorm_eq_zero_iff ⊤ _).mp <|
    le_antisymm (hX.lpNorm_sub_le hx hy) (Convex.lpNorm_nonneg ⊤ _)

theorem sSup_image_eq_zero {α : Type*} {X : Set α} (hX : X.Nonempty) {φ : α → ℝ}
    (hφ : ∀ x ∈ X, φ x = 0) : sSup (φ '' X) = 0 :=
  have ⟨u₀, hu₀⟩ := hX
  le_antisymm (csSup_le ⟨0, u₀, hu₀, hφ u₀ hu₀⟩ fun _ ⟨u, hu, e⟩ ↦ (e ▸ hφ u hu).le)
    (le_csSup ⟨0, fun _ ⟨u, hu, e⟩ ↦ (e ▸ hφ u hu).le⟩ ⟨u₀, hu₀, hφ u₀ hu₀⟩)

theorem inner_sub_le_of_subgrad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x u g : EuclideanSpace ℝ (Fin d)} (h : IsSubgradientAt f x g) :
    f x - f u ≤ ⟪g, x - u⟫_ℝ := by
  have hs := isSubgradientAt_iff.mp h u; rw [← neg_sub x u, inner_neg_right] at hs; linarith

theorem measurable_hadamardProd {d : ℕ} :
    Measurable fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Optimization.hadamardProd q.1 q.2 := by
  simp_rw [Optimization.hadamardProd_def]
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval
    fun i ↦ ((measurable_piLp_eval i).comp measurable_fst).mul
      ((measurable_piLp_eval i).comp measurable_snd))

theorem lpNorm_one_le_of_coord_le {d : ℕ} {g G : EuclideanSpace ℝ (Fin d)}
    (h : ∀ i : Fin d, |g i| ≤ G i) : Convex.lpNorm 1 g ≤ Convex.lpNorm 1 G :=
  (Convex.lpNorm_one_eq g).trans_le <|
    (Finset.sum_le_sum fun i _ ↦ (h i).trans (le_abs_self _)).trans_eq
      (Convex.lpNorm_one_eq G).symm

theorem integrable_inner_of_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu_m : AEStronglyMeasurable u P)
    (hv_m : AEStronglyMeasurable v P) {g_bd : Ω → ℝ}
    (hu_bd : ∀ ω, Convex.lpNorm 1 (u ω) ≤ g_bd ω) {B : ℝ}
    (hv_bd : ∀ ω, Convex.lpNorm ⊤ (v ω) ≤ B) (hg_int : Integrable g_bd P) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P :=
  (hg_int.mul_const B).mono'
    (continuous_inner.comp_aestronglyMeasurable (hu_m.prodMk hv_m))
    (ae_of_all P fun ω ↦ (Real.norm_eq_abs _).trans_le <|
      (Convex.abs_inner_le_lpNorm_mul (p := 1) (q := ⊤) _ _).trans <|
        mul_le_mul (hu_bd ω) (hv_bd ω) (Convex.lpNorm_nonneg ⊤ _)
          ((Convex.lpNorm_nonneg 1 _).trans (hu_bd ω)))

theorem integrable_continuous_sub_on {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {y : Ω → EuclideanSpace ℝ (Fin d)} (hy_m : AEStronglyMeasurable y P)
    (hy_mem : ∀ ω, y ω ∈ X) (c : ℝ) : Integrable (fun ω ↦ φ (y ω) - c) P :=
  have ⟨M, hM⟩ := hX.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  (integrable_const (M + |c|)).mono' ((hφ.comp_aestronglyMeasurable hy_m).sub
    aestronglyMeasurable_const) (ae_of_all P fun ω ↦ (Real.norm_eq_abs _).trans_le <| (abs_sub _ _
      ).trans (add_le_add ((Real.norm_eq_abs _).symm.trans_le (hM _ (hy_mem ω))) le_rfl))

theorem coordHistNorm_ub_setup {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ : EuclideanSpace ℝ (Fin d)) {g : Fin T → Ω → EuclideanSpace ℝ (Fin d)}
    {L : Fin d → ℝ} (hL : HasCoordGradHistBound P g L) (η : ℕ → ℝ)
    (n : Fin T → Ω → EuclideanSpace ℝ (Fin d)) :
    let G_ub : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ WithLp.toLp 2 fun i ↦ coordHistNorm (fun s ↦ g s ω) i
    (∀ ω i, (trajFin X (fun _ ↦ x₁) (fun _ ↦ 0) g n η ω T).2 i ≤ G_ub ω i) ∧
    Integrable (fun ω ↦ Convex.lpNorm 1 (G_ub ω)) P ∧
      ∫ ω, Convex.lpNorm 1 (G_ub ω) ∂P ≤ ∑ i : Fin d, L i := by
  intro G_ub; simp_rw [show ∀ ω, Convex.lpNorm 1 (G_ub ω) =
      ∑ i : Fin d, coordHistNorm (fun s ↦ g s ω) i
    from fun ω ↦ (Convex.lpNorm_one_eq _).trans (Finset.sum_congr rfl fun i _ ↦
      abs_of_nonneg (coordHistNorm_nonneg _ i))]
  exact ⟨fun ω i ↦ (onlineStoSignSGDTrajFrom_G_le_coordHistNorm X x₁ 0 _ η _ le_rfl i).trans_eq
    (by simp [G_ub]), integrable_finsetSum Finset.univ fun i _ ↦ hL.integrable_coordHistNorm i,
    (integral_finsetSum Finset.univ fun i _ ↦ hL.integrable_coordHistNorm i).symm ▸
      Finset.sum_le_sum fun i _ ↦ hL.integral_coordHistNorm_le i⟩

theorem indepFun_lift_init {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x₁ : EuclideanSpace ℝ (Fin d)) {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)}
    (hn_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (g t ω, histAt g n t ω)) (n t) P)
    (t : Fin T) :
    IndepFun (fun ω ↦ (x₁, (0 : EuclideanSpace ℝ (Fin d)), g t ω, histAt g n t ω)) (n t) P :=
  (hn_indep t).comp (measurable_const.prodMk (measurable_const.prodMk
    (measurable_fst.prodMk measurable_snd))) measurable_id

theorem aestronglyMeasurable_traj_fin {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) {x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₁_m : AEStronglyMeasurable x₁ P) (hG₀_m : AEStronglyMeasurable G₀ P)
    {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)}
    (hg_m : ∀ t, AEStronglyMeasurable (g t) P)
    (hn_m : ∀ t, AEStronglyMeasurable (n t) P) (η : ℕ → ℝ) (k : ℕ) :
    AEStronglyMeasurable (fun ω ↦ trajFin X x₁ G₀ g n η ω k) P :=
  ((measurable_onlineStoSignSGDTrajFrom_fin (T := T) hX η k).comp_aemeasurable
    (hx₁_m.aemeasurable.prodMk (hG₀_m.aemeasurable.prodMk ((aemeasurable_pi_iff.mpr fun s ↦
      (hg_m s).aemeasurable).prodMk (aemeasurable_pi_iff.mpr fun s ↦
      (hn_m s).aemeasurable))))).aestronglyMeasurable

/-- Zero-padded subgradient prefix sequence extracted from a `Fin t` history. -/
abbrev prefixFst {d T : ℕ} (t : Fin T)
    (h : Fin t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  padSeq ((·.1) ∘ h)

/-- Zero-padded noise prefix sequence extracted from a `Fin t` history. -/
abbrev prefixSnd {d T : ℕ} (t : Fin T)
    (h : Fin t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  padSeq ((·.2) ∘ h)

theorem measurable_traj_prefix {d T : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) (η : ℕ → ℝ) (t : Fin T) (k : ℕ) :
    Measurable fun q : HistQ d T t ↦
      onlineStoSignSGDTrajFrom X q.1 q.2.1 (prefixFst t q.2.2) η (prefixSnd t q.2.2) k :=
  (measurable_onlineStoSignSGDTrajFrom_fin (T := t.1) hX η k).comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((measurable_pi_iff.mpr fun s ↦ measurable_fst.comp
      ((measurable_pi_apply s).comp measurable_snd.snd)).prodMk (measurable_pi_iff.mpr fun s ↦
        measurable_snd.comp ((measurable_pi_apply s).comp measurable_snd.snd)))))

theorem traj_prefix_eq {d T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ G₀ : EuclideanSpace ℝ (Fin d)) {g n : Fin T → EuclideanSpace ℝ (Fin d)}
    (η : ℕ → ℝ) (t : Fin T) {k : ℕ} (hk : k ≤ t.1) :
    let h : Fin t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun s ↦ (g ⟨s.1, lt_trans s.2 t.2⟩, n ⟨s.1, lt_trans s.2 t.2⟩)
    onlineStoSignSGDTrajFrom X x₁ G₀ (prefixFst t h) η (prefixSnd t h) k =
      onlineStoSignSGDTrajFrom X x₁ G₀ (padSeq g) η (padSeq n) k :=
  onlineStoSignSGDTrajFrom_eq_of_prefix X x₁ G₀ η
    (fun _ hs ↦ by simp [padSeq_of_lt, lt_of_lt_of_le hs hk, lt_trans (lt_of_lt_of_le hs hk) t.2])
    (fun _ hs ↦ by simp [padSeq_of_lt, lt_of_lt_of_le hs hk, lt_trans (lt_of_lt_of_le hs hk) t.2])

theorem integral_traj_stochasticSign_inner_prefix_eq {d T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₁_m : AEStronglyMeasurable x₁ P)
    (hG₀_m : AEStronglyMeasurable G₀ P) {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)}
    (hg_m : ∀ t, AEStronglyMeasurable (g t) P) (η : ℕ → ℝ)
    (hn_law : ∀ t, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t, IndepFun (fun ω ↦ (x₁ ω, G₀ ω, g t ω, histAt g n t ω)) (n t) P)
    {G_ub : Ω → EuclideanSpace ℝ (Fin d)}
    (hG_ub_bd : ∀ (t : Fin T) ω i, (trajFin X x₁ G₀ g n η ω (t.1 + 1)).2 i ≤ G_ub ω i)
    (hG_ub_int : Integrable (fun ω ↦ Convex.lpNorm 1 (G_ub ω)) P) (t : Fin T)
    (vFun : HistQ d T t → EuclideanSpace ℝ (Fin d)) (hvFun_m : Measurable vFun)
    {B : ℝ} (hv_bd : ∀ ω, Convex.lpNorm ⊤ (vFun (x₁ ω, G₀ ω, histAt g n t ω)) ≤ B) :
    let v ω := vFun (x₁ ω, G₀ ω, histAt g n t ω)
    Integrable (fun ω ↦ ⟪sgStep X x₁ G₀ g n η t ω, v ω⟫_ℝ) P ∧
    Integrable (fun ω ↦ ⟪g t ω, v ω⟫_ℝ) P ∧
    ∫ ω, ⟪sgStep X x₁ G₀ g n η t ω, v ω⟫_ℝ ∂P = ∫ ω, ⟪g t ω, v ω⟫_ℝ ∂P := by
  intro v; have hn_m s := (hn_law s).aemeasurable.aestronglyMeasurable
  have hv_m := (hvFun_m.comp_aemeasurable (hx₁_m.aemeasurable.prodMk (hG₀_m.aemeasurable.prodMk
    (aemeasurable_pi_iff.mpr fun s ↦ (hg_m ⟨s.1, lt_trans s.2 t.2⟩).aemeasurable.prodMk
      (hn_m ⟨s.1, lt_trans s.2 t.2⟩).aemeasurable)))).aestronglyMeasurable
  have hG_m := continuous_snd.comp_aestronglyMeasurable
    (aestronglyMeasurable_traj_fin hX hx₁_m hG₀_m hg_m hn_m η (t.1 + 1))
  have hG_int := hG_ub_int.mono' ((continuous_lpNorm 1).comp_aestronglyMeasurable hG_m)
    (ae_of_all P fun ω ↦ (Real.norm_of_nonneg (Convex.lpNorm_nonneg 1 _)).trans_le <|
      lpNorm_one_le_of_coord_le fun i ↦ (abs_of_nonneg (onlineStoSignSGDTrajFrom_G_succ_nonneg
        X (x₁ ω) (G₀ ω) _ η _ t.1 i)).symm ▸ hG_ub_bd t ω i)
  let Q := RVec d × RVec d × RVec d × (Fin t → RVec d × RVec d)
  let gP (q : Q) k := if k < t.1 then prefixFst t q.2.2.2 k else if k = t.1 then q.2.2.1 else 0
  have hgP_m : Measurable gP := Measurable.of_eval fun k ↦ by
    dsimp only [gP]; split_ifs
    exacts [(measurable_pi_apply k).comp ((measurable_padSeq.comp (measurable_pi_iff.mpr fun s ↦
      measurable_fst.comp (measurable_pi_apply s))).comp measurable_snd.snd.snd),
      measurable_snd.snd.fst, measurable_const]
  let ψ (q : Q) := (vFun (q.1, q.2.1, q.2.2.2),
    (onlineStoSignSGDTrajFrom X q.1 q.2.1 (gP q) η (fun _ ↦ 0) (t.1 + 1)).2, q.2.2.1)
  have hψ_m : Measurable ψ := (hvFun_m.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
    measurable_snd.snd.snd))).prodMk ((measurable_snd.comp
      ((measurable_onlineStoSignSGDTrajFrom_eval hX η (t.1 + 1)).comp (measurable_fst.prodMk
        (measurable_snd.fst.prodMk (hgP_m.prodMk measurable_const))))).prodMk
      measurable_snd.snd.fst)
  let Z ω := (v ω, (trajFin X x₁ G₀ g n η ω (t.1 + 1)).2, g t ω)
  have hindep_t : IndepFun Z (n t) P := (show ψ ∘ (fun ω ↦ (x₁ ω, G₀ ω, g t ω,
      histAt g n t ω)) = Z from funext fun ω ↦ congrArg (v ω, ·, g t ω)
    (onlineStoSignSGDTrajFrom_G_eq_of_prefix X X (x₁ ω) (x₁ ω) (G₀ ω) η η (fun _ ↦ 0)
      (padSeq (n · ω)) (t := t.1 + 1) fun s hs ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl <;>
          [simp [gP, hlt, padSeq_of_lt, lt_trans hlt t.2]; simp [gP]])) ▸
    (hn_indep t).comp hψ_m measurable_id
  have hZ_m : AEMeasurable Z P := (hv_m.prodMk (hG_m.prodMk (hg_m t))).aemeasurable
  let φ (p : (RVec d × RVec d × RVec d) × RVec d) :=
    ⟪Optimization.hadamardProd p.1.2.1 (stochasticSign p.1.2.1 p.1.2.2 p.2), p.1.1⟫_ℝ
  have hφ_m : Measurable φ := continuous_inner.measurable.comp
    ((measurable_hadamardProd.comp (measurable_fst.snd.fst.prodMk
      (measurable_stochasticSign.comp (measurable_fst.snd.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_snd))))).prodMk measurable_fst.fst)
  have hbound ω i : |g t ω i| ≤ (trajFin X x₁ G₀ g n η ω (t.1 + 1)).2 i := by simp [trajFin]
  have hφ_int := integrable_inner_of_bound (measurable_hadamardProd.comp_aemeasurable
    (hG_m.aemeasurable.prodMk (measurable_stochasticSign.comp_aemeasurable
      (hG_m.aemeasurable.prodMk ((hg_m t).aemeasurable.prodMk (hn_m t).aemeasurable))))
    ).aestronglyMeasurable hv_m (fun ω ↦ (Convex.lpNorm_one_eq _).trans_le <|
    (Finset.sum_le_sum fun i _ ↦ by
      have hnn := (abs_nonneg _).trans (hbound ω i)
      dsimp only [Function.comp_apply]
      rw [Optimization.hadamardProd_apply, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (abs_stochasticSign_le_one _ _ _ i)).trans_eq
    (Convex.lpNorm_one_eq _).symm) hv_bd hG_int
  have hmap : Measure.map (fun ω ↦ (Z ω, n t ω)) P = (Measure.map Z P).prod (unifCubeMeasure d) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ_m (hn_law t).aemeasurable).mp hindep_t ▸
      (hn_law t).map_eq ▸ rfl
  have hae : ∀ᵐ z ∂(Measure.map Z P), ∀ i : Fin d, |z.2.2 i| ≤ z.2.1 i := ae_all_iff.mpr fun i ↦
    (ae_map_iff hZ_m (measurableSet_le (continuous_abs.measurable.comp
      ((measurable_piLp_eval i).comp measurable_snd.snd))
      ((measurable_piLp_eval i).comp measurable_snd.fst))).mpr (ae_of_all P fun ω ↦ hbound ω i)
  refine ⟨hφ_int, integrable_inner_of_bound (hg_m t) hv_m (fun ω ↦ lpNorm_one_le_of_coord_le
    (hbound ω)) hv_bd hG_int, ?_⟩
  rw [show (fun ω ↦ ⟪sgStep X x₁ G₀ g n η t ω, v ω⟫_ℝ) = fun ω ↦ φ (Z ω, n t ω) from rfl,
    ← integral_map (hZ_m.prodMk (hn_law t).aemeasurable) hφ_m.aestronglyMeasurable, hmap,
    integral_prod _ (by rw [← hmap]; exact (integrable_map_measure hφ_m.aestronglyMeasurable
      (hZ_m.prodMk (hn_law t).aemeasurable)).mpr hφ_int)]
  refine (integral_congr_ae (hae.mono fun z hz ↦ ?_)).trans (integral_map (f := fun z :
      RVec d × RVec d × RVec d ↦ ⟪z.2.2, z.1⟫_ℝ) hZ_m (continuous_inner.comp
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst)).aestronglyMeasurable)
  have hf := funext fun u ↦ Optimization.hadamardProd_def z.2.1 (stochasticSign z.2.1 z.2.2 u)
  rw [show (fun u ↦ φ (z, u)) = fun u ↦ (innerSL ℝ z.1)
        (Optimization.hadamardProd z.2.1 (stochasticSign z.2.1 z.2.2 u)) from funext fun _ ↦
          (real_inner_comm _ _).trans (innerSL_apply_apply ..).symm,
    (innerSL ℝ z.1).integral_comp_comm (hf ▸ (integrable_piLp_iff (q := 2)).2 fun i ↦
      (integrable_stochasticSign_coord _ _ _).const_mul _), hf,
    integral_mul_stochasticSign hz, innerSL_apply_apply, real_inner_comm]

theorem integral_traj_inner_eq {d T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ}
    (hX : IsConvexDomain X DInf) {x₁ G₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₁_m : AEStronglyMeasurable x₁ P) (hG₀_m : AEStronglyMeasurable G₀ P)
    {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)} (hg_m : ∀ t, AEStronglyMeasurable (g t) P)
    (η : ℕ → ℝ) (hn_law : ∀ t, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t, IndepFun (fun ω ↦ (x₁ ω, G₀ ω, g t ω, histAt g n t ω)) (n t) P)
    {G_ub : Ω → EuclideanSpace ℝ (Fin d)}
    (hG_ub_bd : ∀ (t : Fin T) ω i, (trajFin X x₁ G₀ g n η ω (t.1 + 1)).2 i ≤ G_ub ω i)
    (hG_ub_int : Integrable (fun ω ↦ Convex.lpNorm 1 (G_ub ω)) P)
    {xStar : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hx_bd : ∀ (t : Fin T) ω, Convex.lpNorm ⊤ ((trajFin X x₁ G₀ g n η ω t.1).1 - xStar) ≤ B)
    (t : Fin T) :
    Integrable (fun ω ↦ ⟪sgStep X x₁ G₀ g n η t ω,
      (trajFin X x₁ G₀ g n η ω t.1).1 - xStar⟫_ℝ) P ∧
    Integrable (fun ω ↦ ⟪g t ω, (trajFin X x₁ G₀ g n η ω t.1).1 - xStar⟫_ℝ) P ∧
    ∫ ω, ⟪sgStep X x₁ G₀ g n η t ω, (trajFin X x₁ G₀ g n η ω t.1).1 - xStar⟫_ℝ ∂P =
      ∫ ω, ⟪g t ω, (trajFin X x₁ G₀ g n η ω t.1).1 - xStar⟫_ℝ ∂P := by
  let vFun (q : HistQ d T t) :=
    (onlineStoSignSGDTrajFrom X q.1 q.2.1 (prefixFst t q.2.2) η (prefixSnd t q.2.2) t.1).1 - xStar
  have hv_eq ω : vFun (x₁ ω, G₀ ω, histAt g n t ω) = (trajFin X x₁ G₀ g n η ω t.1).1 - xStar :=
    congrArg (· - xStar) (congrArg Prod.fst (traj_prefix_eq X (x₁ ω) (G₀ ω) (g := fun s ↦ g s ω)
      (n := fun s ↦ n s ω) η t le_rfl))
  simpa only [hv_eq] using integral_traj_stochasticSign_inner_prefix_eq hX hx₁_m hG₀_m hg_m η
    hn_law hn_indep hG_ub_bd hG_ub_int t vFun
    ((measurable_fst.comp (measurable_traj_prefix hX η t t.1)).sub measurable_const)
    (fun ω ↦ by rw [hv_eq]; exact hx_bd t ω)

/-- **Stochastic convex optimization upper bound (`thm:convex-upper-bound`)**:
under `IsConvexDomain X DInf`, `HasConvexMinimizer f X`, `HasCoordGradHistBound P g L`,
filtered unbiased subgradients `gExp t ∈ ∂f(x t)`, and independent `unifCubeMeasure d` noises
`n t`, online StoSignSGD with `η t = DInf / √(2(t + 1))` achieves
`E[f(x̄_T) - f^*] ≤ √2 DInf ‖L‖₁ / √T`. -/
theorem thm_convex_upper_bound {d T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasConvexMinimizer f X)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X)
    {g gExp n : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L)
    (ℱ : Fin T → MeasurableSpace Ω) (hℱ_le : ∀ t, ℱ t ≤ mΩ) (hℱ_mono : Monotone ℱ)
    (hg_adapt : ∀ s : Fin T, (hs : s.1 + 1 < T) → AEStronglyMeasurable[ℱ ⟨s.1 + 1, hs⟩] (g s) P)
    (hn_adapt : ∀ s : Fin T, (hs : s.1 + 1 < T) → AEStronglyMeasurable[ℱ ⟨s.1 + 1, hs⟩] (n s) P)
    (hgExp_cond : ∀ (t : Fin T) (i : Fin d), P[fun ω ↦ g t ω i | ℱ t] =ᵐ[P] fun ω ↦ gExp t ω i)
    (hgExp_sub : ∀ (t : Fin T) (ω : Ω),
      IsSubgradientAt f
        ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
          (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1)))
          (padSeq fun s ↦ n s ω) t.1).1)
        (gExp t ω))
    (hn_law : ∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin T,
      IndepFun (fun ω ↦ (g t ω,
        fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P) :
    ∃ xStar ∈ X, IsMinOn f X xStar ∧
      ∫ ω, f ((T : ℝ)⁻¹ • ∑ t : Fin T,
        (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
          (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1)))
          (padSeq fun s ↦ n s ω) t.1).1) - f xStar ∂P ≤
        Real.sqrt 2 * DInf * (∑ i : Fin d, L i) / Real.sqrt T := by
  obtain ⟨hf_conv, xStar, hxStar_mem, hxStar_min⟩ := hasConvexMinimizer_iff.mp hf
  refine ⟨xStar, hxStar_mem, hxStar_min, ?_⟩; simp only [onlineStoSignSGDTraj_def] at hgExp_sub ⊢
  let η : ℕ → ℝ := fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))
  let x (t : Fin T) ω := (trajFin X (fun _ ↦ x₁) (fun _ ↦ 0) g n η ω t.1).1
  have hx_mem (t : Fin T) ω : x t ω ∈ X := onlineStoSignSGDTrajFrom_mem hX hx₁ _ η _ t.1
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  rcases hX.diam_nonneg.eq_or_lt with rfl | hD_pos
  · simp [show ∀ ω, (T : ℝ)⁻¹ • ∑ t : Fin T, (onlineStoSignSGDTrajFrom X x₁ 0
        (padSeq fun s ↦ g s ω) (fun _ ↦ 0) (padSeq fun s ↦ n s ω) t.1).1 = xStar from fun ω ↦ by
      rw [Finset.sum_congr rfl fun t _ ↦ eq_of_isConvexDomain_zero hX
        (onlineStoSignSGDTrajFrom_mem hX hx₁ _ _ _ t.1) hxStar_mem]
      simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hTpos.ne']]
  have hf_cont : Continuous f := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
  have hx_m (t : Fin T) := continuous_fst.comp_aestronglyMeasurable (aestronglyMeasurable_traj_fin
    hX (x₁ := fun _ ↦ x₁) (G₀ := fun _ ↦ 0) aestronglyMeasurable_const aestronglyMeasurable_const
    hL.aestronglyMeasurable (fun s ↦ (hn_law s).aemeasurable.aestronglyMeasurable) η t.1)
  have hft_int t := integrable_continuous_sub_on hX hf_cont (hx_m t) (hx_mem t) (f xStar)
  have hfbar_int := integrable_continuous_sub_on hX hf_cont ((Finset.aestronglyMeasurable_fun_sum
    Finset.univ fun t _ ↦ hx_m t).const_smul (T : ℝ)⁻¹) (fun ω ↦ by
      rw [Pi.smul_apply, Finset.smul_sum]
      exact hX.convex.sum_mem (fun _ _ ↦ by positivity) (by simp [hTpos.ne']) fun t _ ↦
        hx_mem t ω) (f xStar)
  obtain ⟨hG_bd, hG_int, hG_exp⟩ := coordHistNorm_ub_setup X x₁ hL η n
  have hunb_t := fun t : Fin T ↦ integral_traj_inner_eq hX aestronglyMeasurable_const
    aestronglyMeasurable_const hL.aestronglyMeasurable η hn_law (indepFun_lift_init x₁ hn_indep)
    (fun s ω i ↦ (onlineStoSignSGDTrajFrom_G_mono X x₁ 0 _ η _ s.2 i).trans (hG_bd ω i))
    hG_int (fun s ω ↦ hX.lpNorm_sub_le (hx_mem s ω) hxStar_mem) t
  have hsub_cond (t : Fin T) : ∫ ω, (f (x t ω) - f xStar) ∂P ≤
      ∫ ω, ⟪sgStep X (fun _ ↦ x₁) (fun _ ↦ 0) g n η t ω, x t ω - xStar⟫_ℝ ∂P := by
    have htr_ℱ (k : ℕ) (hk : k ≤ t.1) : AEStronglyMeasurable[ℱ t]
        (fun ω ↦ trajFin X (fun _ ↦ x₁) (fun _ ↦ 0) g n η ω k) P := by
      induction k with | zero => simpa [trajFin] using aestronglyMeasurable_const | succ m ih =>
        have hlt := lt_of_le_of_lt hk t.2
        have hin := (ih (Nat.lt_of_succ_le hk).le).prodMk (((hg_adapt ⟨m, lt_trans hk t.2⟩
          hlt).mono (hℱ_mono hk)).prodMk ((hn_adapt ⟨m, lt_trans hk t.2⟩ hlt).mono (hℱ_mono hk)))
        simpa only [onlineStoSignSGDTrajFrom_succ, padSeq_def, dite_eq_left (lt_trans hk t.2)]
          using ((measurable_onlineStoSignSGDStep hX (η m)).stronglyMeasurable.comp_measurable
            hin.stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr
            (hin.ae_eq_mk.symm.mono fun _ h ↦ by simp only [Function.comp_apply, h])
    have hxi_ℱ i : AEStronglyMeasurable[ℱ t] (fun ω ↦ x t ω i - xStar i) P :=
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        (continuous_fst.comp_aestronglyMeasurable (htr_ℱ t.1 le_rfl))).sub
        aestronglyMeasurable_const
    have hcoord i : Integrable (fun ω ↦ (x t ω i - xStar i) * gExp t ω i) P ∧
        Integrable (fun ω ↦ (x t ω i - xStar i) * g t ω i) P ∧
        ∫ ω, (x t ω i - xStar i) * gExp t ω i ∂P = ∫ ω, (x t ω i - xStar i) * g t ω i ∂P :=
      have hgi := (integrable_piLp_iff (q := 2)).1 (hL.integrable t) i
      have hbd := ae_of_all P fun ω ↦ (Real.norm_eq_abs _).trans_le <|
        (Convex.abs_apply_le_lpNorm ENNReal.zero_lt_top _ i).trans
          (hX.lpNorm_sub_le (hx_mem t ω) hxStar_mem)
      have hp_g := hgi.bdd_mul ((hxi_ℱ i).mono (hℱ_le t)) hbd
      ⟨(integrable_condExp.congr (hgExp_cond t i)).bdd_mul ((hxi_ℱ i).mono (hℱ_le t)) hbd, hp_g,
        by rw [← integral_congr_ae ((condExp_mul_of_aestronglyMeasurable_left (hxi_ℱ i) hp_g
          hgi).trans ((hgExp_cond t i).mono fun ω h ↦ by dsimp [Pi.mul_apply]; rw [h])),
          integral_condExp (hℱ_le t)]; rfl⟩
    have hsplit (v : Ω → RVec d) ω : ⟪v ω, x t ω - xStar⟫_ℝ = ∑ i : Fin d, (x t ω i - xStar i) *
        v ω i := (PiLp.inner_apply _ _).trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.inner_apply, mul_comm, PiLp.sub_apply])
    have hgExp_int : Integrable (fun ω ↦ ⟪gExp t ω, x t ω - xStar⟫_ℝ) P := by
      simp_rw [hsplit]; exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).1
    refine (integral_mono (hft_int t) hgExp_int fun ω ↦
      inner_sub_le_of_subgrad (hgExp_sub t ω)).trans_eq ?_
    simp_rw [hsplit (gExp t), integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1,
      Finset.sum_congr rfl fun i _ ↦ (hcoord i).2.2,
      ← integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).2.1, ← hsplit (g t)]
    exact (hunb_t t).2.2.symm
  have h1 : ∫ ω, f ((T : ℝ)⁻¹ • ∑ t : Fin T, x t ω) - f xStar ∂P ≤
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, (f (x t ω) - f xStar) ∂P := (integral_mono hfbar_int
    ((integrable_finsetSum Finset.univ fun t _ ↦ hft_int t).const_mul (T : ℝ)⁻¹) fun ω ↦ by
      simpa [x, smul_eq_mul, ← Finset.mul_sum, ← Finset.smul_sum, Finset.sum_sub_distrib,
        mul_sub, mul_assoc, hTpos.ne'] using sub_le_sub_right (hf_conv.map_sum_le
        (p := (x · ω)) (w := fun _ : Fin T ↦ (T : ℝ)⁻¹) (fun _ _ ↦ by positivity)
        (by simp [hTpos.ne']) fun _ _ ↦ mem_univ _) (f xStar)).trans_eq
    (by rw [integral_const_mul, integral_finsetSum Finset.univ fun t _ ↦ hft_int t])
  have h2 : ∑ t : Fin T, ∫ ω, ⟪sgStep X (fun _ ↦ x₁) (fun _ ↦ 0) g n η t ω, x t ω - xStar⟫_ℝ ∂P ≤
      Real.sqrt 2 * DInf * Real.sqrt T * ∑ i : Fin d, L i := by
    rw [← integral_finsetSum Finset.univ fun t _ ↦ (hunb_t t).1]
    refine (integral_mono (integrable_finsetSum Finset.univ fun t _ ↦ (hunb_t t).1)
      (hG_int.const_mul (Real.sqrt 2 * DInf * Real.sqrt T)) fun ω ↦ by
        simpa only [padSeq_fin] using (onlineStoSignSGDTrajFrom_telescoping_sqrt hT hX hD_pos hx₁
          (padSeq (g · ω)) (padSeq (n · ω)) (hG_bd ω) hxStar_mem).trans_eq (by ring)).trans ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hG_exp (by positivity)
  refine (h1.trans <| mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun t _ ↦ hsub_cond t).trans
    h2) (by positivity)).trans_eq ?_
  field_simp [hTpos.ne', (Real.sqrt_pos.mpr hTpos).ne']; rw [Real.sq_sqrt hTpos.le]

end StochasticConvex

/-! ### Online convex optimization pseudo-regret bounds (`thm:oco-bound-pseudo`) -/

section OCO

/-- General OCO pseudo-regret bound from arbitrary `(x₁, G₀)` and antitone positive `η`. -/
theorem oco_pseudo_regret_bound_from {d T : ℕ} (hT : 1 ≤ T)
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
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    let traj ω := onlineStoSignSGDTrajFrom X (x₁ ω) (G₀ ω) (padSeq fun s ↦ g s ω) η
      (padSeq fun s ↦ n s ω)
    Integrable (fun ω ↦ ∑ t : Fin T, ⟪g t ω, (traj ω t.1).1 - xStar⟫_ℝ) P ∧
    ∫ ω, ∑ t : Fin T, ⟪g t ω, (traj ω t.1).1 - xStar⟫_ℝ ∂P ≤
      (DInf ^ 2 / (2 * η (T - 1)) + (∑ t : Fin T, η t.1) / 2) * Lsum := by
  intro traj
  have hunb := fun t : Fin T ↦ integral_traj_inner_eq hX hx₁_meas hG₀_meas hg_meas η hn_law
    hn_indep (fun s ω i ↦ (onlineStoSignSGDTrajFrom_G_mono X (x₁ ω) (G₀ ω) _ η _ s.2 i).trans
      (hG_ub_bound ω i)) hG_ub_int (fun s ω ↦ hX.lpNorm_sub_le (onlineStoSignSGDTrajFrom_mem hX
      (hx₁_mem ω) _ η _ s.1) hxStar) t
  refine ⟨integrable_finsetSum Finset.univ fun t _ ↦ (hunb t).2.1, ?_⟩
  rw [integral_finsetSum _ fun t _ ↦ (hunb t).2.1, Finset.sum_congr rfl fun t _ ↦
    (hunb t).2.2.symm, ← integral_finsetSum _ fun t _ ↦ (hunb t).1]
  refine (integral_mono (integrable_finsetSum Finset.univ fun t _ ↦ (hunb t).1)
    (hG_ub_int.const_mul _) fun ω ↦ by
      simpa only [padSeq_fin, traj] using onlineStoSignSGDTrajFrom_telescoping hT hX (hx₁_mem ω)
        _ hη_pos hη_anti _ (hG_ub_bound ω) hxStar).trans ?_
  have h1 := (hη_pos ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩).le
  have h2 : 0 ≤ ∑ t : Fin T, η t.1 := Finset.sum_nonneg fun t _ ↦ (hη_pos t).le
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hG_ub_exp (by positivity)

/-- Linearized OCO pseudo-regret bound (`thm:oco-bound-pseudo`) with `η t = DInf / √(2(t+1))`. -/
theorem thm_oco_bound_pseudo_linear {d T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X)
    {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (hn_law : ∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    let η : ℕ → ℝ := fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))
    let x : Fin T → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η (padSeq fun s ↦ n s ω) t.1).1
    Integrable (fun ω ↦ ∑ t : Fin T, ⟪g t ω, x t ω - xStar⟫_ℝ) P ∧
    ∫ ω, ∑ t : Fin T, ⟪g t ω, x t ω - xStar⟫_ℝ ∂P ≤
      Real.sqrt 2 * DInf * (∑ i : Fin d, L i) * Real.sqrt T := by
  intro η x; dsimp only [x]; simp_rw [onlineStoSignSGDTraj_def]
  rcases Nat.eq_zero_or_pos T with rfl | hT; · simp
  rcases hX.diam_nonneg.eq_or_lt with rfl | hD_pos
  · simp [show ∀ ω (t : Fin T),
        (onlineStoSignSGDTrajFrom X x₁ 0 (padSeq fun s ↦ g s ω) η
          (padSeq fun s ↦ n s ω) t.1).1 = xStar from fun ω t ↦
      eq_of_isConvexDomain_zero hX (onlineStoSignSGDTrajFrom_mem hX hx₁ _ η _ t.1) hxStar]
  obtain ⟨hG_bd, hG_int, hG_exp⟩ := coordHistNorm_ub_setup X x₁ hL η n
  obtain ⟨hpos, hanti, hcoeff⟩ := eta_sqrt_coeff_le hT hD_pos
  have hpr := oco_pseudo_regret_bound_from hT hX (fun _ ↦ hx₁) aestronglyMeasurable_const
    aestronglyMeasurable_const hL.aestronglyMeasurable hpos hanti hG_bd hG_int hG_exp hn_law
    (indepFun_lift_init x₁ hn_indep) hxStar
  exact ⟨hpr.1,
    (hpr.2.trans (mul_le_mul_of_nonneg_right hcoeff hL.sum_nonneg)).trans_eq (by ring)⟩

/-- **OCO pseudo-regret bound (`thm:oco-bound-pseudo`)** for any fixed comparator `xStar ∈ X`
and losses `f_t` with subgradients `g_t ∈ ∂f_t(x_t)`. -/
theorem thm_oco_bound_pseudo {d T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} {DInf : ℝ} (hX : IsConvexDomain X DInf)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X) (f : Fin T → Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    {g n : Fin T → Ω → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ}
    (hL : HasCoordGradHistBound P g L) (hn_law : ∀ t : Fin T, HasLaw (n t) (unifCubeMeasure d) P)
    (hn_indep : ∀ t : Fin T, IndepFun (fun ω ↦ (g t ω,
      fun s : Fin t ↦ (g ⟨s.1, lt_trans s.2 t.2⟩ ω, n ⟨s.1, lt_trans s.2 t.2⟩ ω))) (n t) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X)
    (hf_sub : ∀ (t : Fin T) (ω : Ω), IsSubgradientAt (f t ω)
      ((onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω)
        (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))) (padSeq fun s ↦ n s ω) t.1).1) (g t ω))
    (hf_int : ∀ t : Fin T, Integrable (fun ω ↦ f t ω ((onlineStoSignSGDTraj X x₁
        (padSeq fun s ↦ g s ω) (fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1)))
        (padSeq fun s ↦ n s ω) t.1).1) - f t ω xStar) P) :
    let η : ℕ → ℝ := fun k ↦ DInf / Real.sqrt (2 * ((k : ℝ) + 1))
    let x : Fin T → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      (onlineStoSignSGDTraj X x₁ (padSeq fun s ↦ g s ω) η (padSeq fun s ↦ n s ω) t.1).1
    ∫ ω, ∑ t : Fin T, (f t ω (x t ω) - f t ω xStar) ∂P ≤
      ∫ ω, ∑ t : Fin T, ⟪g t ω, x t ω - xStar⟫_ℝ ∂P ∧
    ∫ ω, ∑ t : Fin T, ⟪g t ω, x t ω - xStar⟫_ℝ ∂P ≤
      Real.sqrt 2 * DInf * (∑ i : Fin d, L i) * Real.sqrt T :=
  have hlin := thm_oco_bound_pseudo_linear hX hx₁ hL hn_law hn_indep hxStar
  ⟨integral_mono (integrable_finsetSum Finset.univ fun t _ ↦ hf_int t) hlin.1 fun ω ↦
    Finset.sum_le_sum fun t _ ↦ inner_sub_le_of_subgrad (hf_sub t ω), hlin.2⟩

end OCO

end Papers.arxiv_2604_15416

end
