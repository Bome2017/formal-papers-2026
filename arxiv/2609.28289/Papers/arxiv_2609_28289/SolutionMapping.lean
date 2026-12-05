module

/- Source paper attribution (adapted work):
   Adapted from: D. Gaumont, D. Kamburova, and J. P. Revalski, "Generic variational principles
   for supinf problems with constraints", arXiv:2609.28289 (v1),
   https://arxiv.org/abs/2609.28289v1. Copyright (c) 2026 D. Gaumont, D. Kamburova, and
   J. P. Revalski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties per CC BY 4.0 Section 5. Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Topology.Semicontinuity.QuasiContinuous
public import Papers.arxiv_2609_28289.Preliminaries

/-!
# Properties of Solution Mappings for Constrained Sup-Inf Problems

This module establishes the topological regularity properties of the separable-perturbation
solution correspondence
$$S_f : C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R}) \rightrightarrows X \times Y$$
and the general-perturbation solution correspondence
$$\tilde{S}_f : C_b(X \times Y, \mathbb{R}) \rightrightarrows X \times Y$$
associated with constrained two-level optimization problems
$$\sup_{x \in X} \inf_{y \in K(x)} (f + u)(x, y).$$

Under bounded-above properness of the infimal value function and lower hemicontinuity of the
constraint correspondence $K$, semicontinuity of $f$ already suffices for the effective domains
$\mathrm{dom}(S_f)$ and $\mathrm{dom}(\tilde{S}_f)$ to be dense in their respective Banach spaces
of bounded continuous perturbations. When $f : X \times Y \to [-\infty, +\infty]$ is continuous and
$K : X \rightrightarrows Y$ is both lower and upper hemicontinuous with compact fibers, both $S_f$
and $\tilde{S}_f$ have closed graphs, are quasi-continuous in Kempisty's sense, and are open into
the constraint graph subspace $\mathrm{graph}(K) \subseteq X \times Y$.

## Main declarations

- **Dense effective domain**:
  `Papers.arxiv_2609_28289.dense_dom_separableSolMap_of_semicontinuous`,
  `Papers.arxiv_2609_28289.dense_dom_generalSolMap_of_semicontinuous`,
  `Papers.arxiv_2609_28289.dense_dom_separableSolMap`,
  `Papers.arxiv_2609_28289.dense_dom_generalSolMap`.
- **Joint continuity and closed graph**:
  `Papers.arxiv_2609_28289.abs_toReal_infValue_perturbFun_sub_le`,
  `Papers.arxiv_2609_28289.continuous_perturbFun_uncurry`,
  `Papers.arxiv_2609_28289.continuous_perturbSeparable_uncurry`,
  `Papers.arxiv_2609_28289.continuous_infValue_perturbFun`,
  `Papers.arxiv_2609_28289.continuous_infValue_perturbSeparable`,
  `Papers.arxiv_2609_28289.isClosed_graph_generalSolMap`,
  `Papers.arxiv_2609_28289.isClosed_graph_separableSolMap`.
- **Quasi-continuity**:
  `Papers.arxiv_2609_28289.isQuasiContinuous_generalSolMap`,
  `Papers.arxiv_2609_28289.isQuasiContinuous_separableSolMap`.
- **Subspace openness into $\mathrm{graph}(K)$**:
  `Papers.arxiv_2609_28289.isOpenIntoSubspace_separableSolMap`,
  `Papers.arxiv_2609_28289.isOpenIntoSubspace_generalSolMap`.
- **Bundled solution-mapping theorems**:
  `Papers.arxiv_2609_28289.separableSolMap_properties`,
  `Papers.arxiv_2609_28289.generalSolMap_properties`.

## Source correspondence

Source file: `Generic_Supinf.tex` (`arXiv:2609.28289v1`).

- Properties of the additively separable solution mapping $S_f$:
  `dense_dom_separableSolMap_of_semicontinuous`, `dense_dom_separableSolMap`,
  `continuous_infValue_perturbSeparable`, `isClosed_graph_separableSolMap`,
  `isQuasiContinuous_separableSolMap`, `isOpenIntoSubspace_separableSolMap`,
  `separableSolMap_properties`.
- Properties of the general bounded continuous solution mapping $\tilde{S}_f$:
  `dense_dom_generalSolMap_of_semicontinuous`, `dense_dom_generalSolMap`,
  `abs_toReal_infValue_perturbFun_sub_le`, `continuous_infValue_perturbFun`,
  `isClosed_graph_generalSolMap`, `isQuasiContinuous_generalSolMap`,
  `isOpenIntoSubspace_generalSolMap`, `generalSolMap_properties`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology PaperLib
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2609_28289

/-! ### Private `EReal` Order-Step and Regularity Shrinking Helpers -/

section PrivateHelpers

private lemma ereal_sub_coe_le_iff {z₁ z₂ : EReal} {r : ℝ} :
    z₁ - (r : EReal) ≤ z₂ ↔ z₁ ≤ z₂ + (r : EReal) := by
  induction z₁ <;> induction z₂ <;> simp [← EReal.coe_sub, ← EReal.coe_add]

private lemma ereal_add_coe_cancel_right (z : EReal) (r : ℝ) :
    z + ((-r : ℝ) : EReal) + (r : EReal) = z := by
  induction z with
  | bot => simp
  | coe a =>
    rw [← EReal.coe_add, ← EReal.coe_add]
    congr 1; ring
  | top => simp

private lemma ereal_coe_lt_add_coe {a b A B : ℝ} {z : EReal}
    (hz : (A : EReal) < z) (hb : B ≤ b) (hsum : a ≤ A + B) :
    (a : EReal) < z + (b : EReal) := by
  induction z with
  | bot => exact absurd hz not_lt_bot
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    rw [EReal.coe_lt_coe_iff] at hz
    linarith
  | top =>
    rw [EReal.top_add_coe]
    exact EReal.coe_lt_top a

private lemma ereal_add_coe_lt_coe {a b A B : ℝ} {z : EReal}
    (hz : z < (A : EReal)) (hb : b ≤ B) (hsum : A + B ≤ a) :
    z + (b : EReal) < (a : EReal) := by
  induction z with
  | bot =>
    rw [EReal.bot_add]
    exact EReal.bot_lt_coe a
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    rw [EReal.coe_lt_coe_iff] at hz
    linarith
  | top => exact absurd hz not_top_lt

private lemma exists_real_step_below {z b : EReal} (hb : b < z) :
    ∃ c δ : ℝ, 0 < δ ∧ b < ((c - δ : ℝ) : EReal) ∧ (c : EReal) < z := by
  induction z with
  | bot => exact absurd hb not_lt_bot
  | coe r =>
    induction b with
    | bot =>
      refine ⟨r - 1, 1, zero_lt_one, EReal.bot_lt_coe _, ?_⟩
      rw [EReal.coe_lt_coe_iff]; linarith
    | coe s =>
      have hsr : s < r := EReal.coe_lt_coe_iff.mp hb
      refine ⟨r - (r - s) / 3, (r - s) / 3, by linarith, ?_, ?_⟩
      · rw [EReal.coe_lt_coe_iff]; linarith
      · rw [EReal.coe_lt_coe_iff]; linarith
    | top => exact absurd hb not_top_lt
  | top =>
    induction b with
    | bot => exact ⟨0, 1, zero_lt_one, EReal.bot_lt_coe _, EReal.coe_lt_top 0⟩
    | coe s =>
      refine ⟨s + 2, 1, zero_lt_one, ?_, EReal.coe_lt_top (s + 2)⟩
      rw [EReal.coe_lt_coe_iff]; linarith
    | top => exact absurd hb (lt_irrefl ⊤)

private lemma exists_real_step_above {z b : EReal} (hb : z < b) :
    ∃ c δ : ℝ, 0 < δ ∧ z < (c : EReal) ∧ ((c + δ : ℝ) : EReal) < b := by
  induction z with
  | bot =>
    induction b with
    | bot => exact absurd hb (lt_irrefl ⊥)
    | coe s =>
      refine ⟨s - 2, 1, zero_lt_one, EReal.bot_lt_coe (s - 2), ?_⟩
      rw [EReal.coe_lt_coe_iff]; linarith
    | top => exact ⟨0, 1, zero_lt_one, EReal.bot_lt_coe 0, EReal.coe_lt_top _⟩
  | coe r =>
    induction b with
    | bot => exact absurd hb not_lt_bot
    | coe s =>
      have hrs : r < s := EReal.coe_lt_coe_iff.mp hb
      refine ⟨r + (s - r) / 3, (s - r) / 3, by linarith, ?_, ?_⟩
      · rw [EReal.coe_lt_coe_iff]; linarith
      · rw [EReal.coe_lt_coe_iff]; linarith
    | top =>
      refine ⟨r + 1, 1, zero_lt_one, ?_, EReal.coe_lt_top _⟩
      rw [EReal.coe_lt_coe_iff]; linarith
  | top => exact absurd hb not_top_lt

private lemma exists_isOpen_mem_closure_subset {Z : Type*} [TopologicalSpace Z] [RegularSpace Z]
    {z₀ : Z} {s : Set Z} (hs : s ∈ 𝓝 z₀) :
    ∃ W : Set Z, IsOpen W ∧ z₀ ∈ W ∧ closure W ⊆ s := by
  obtain ⟨F, hF_nhds, hF_closed, hF_sub⟩ := exists_mem_nhds_isClosed_subset hs
  obtain ⟨W, hWF, hW_open, hz₀W⟩ := mem_nhds_iff.mp hF_nhds
  exact ⟨W, hW_open, hz₀W, (closure_minimal hWF hF_closed).trans hF_sub⟩

private lemma norm_smul_le_of_norm_le_one {Z : Type*} [TopologicalSpace Z]
    {c : ℝ} {ψ : Z →ᵇ ℝ} (hψ : ‖ψ‖ ≤ 1) : ‖c • ψ‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg c) hψ

private lemma dist_add_lt_of_dist_lt_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {u u₀ c : E} {δ B r : ℝ} (hd : dist u (u₀ + c) < δ) (hc : ‖c‖ ≤ B) (hsum : δ + B ≤ r) :
    dist u u₀ < r := by
  have htri : dist u u₀ ≤ dist u (u₀ + c) + dist (u₀ + c) u₀ := dist_triangle _ _ _
  have hc_dist : dist (u₀ + c) u₀ = ‖c‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  linarith

end PrivateHelpers

/-! ### Dense Effective Domain of `separableSolMap` and `generalSolMap` -/

section DenseDomain

variable {X Y : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
  [TopologicalSpace Y] [CompletelyRegularSpace Y]
  {f : X × Y → EReal} {K : X → Set Y}

/-- Under `IsProperBoundedAboveInf f K`, upper semicontinuity of $f$, slicewise lower
semicontinuity of $y \mapsto f(x, y)$, and lower hemicontinuity of $K$ on completely regular
spaces $X$ and $Y$, the effective domain $\mathrm{dom}(S_f)$ of `separableSolMap f K` is dense in
$C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})$. -/
theorem dense_dom_separableSolMap_of_semicontinuous
    (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f)
    (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) :
    Dense (SetValuedMap.dom (separableSolMap f K)) := by
  rw [Metric.dense_iff]
  rintro ⟨g₀, h₀⟩ r hr
  have hr2 : 0 < r / 2 := half_pos hr
  let f₀ : X × Y → EReal := perturbSeparable f g₀ h₀
  have hf₀A1 : IsProperBoundedAboveInf f₀ K := hfA1.perturbSeparable g₀ h₀
  have hf₀A2 : UpperSemicontinuous f₀ := upperSemicontinuous_perturbSeparable hfA2 g₀ h₀
  have hf₀A3 : ∀ x : X, LowerSemicontinuous fun y ↦ f₀ (x, y) :=
    lowerSemicontinuous_snd_perturbSeparable hfA3 g₀ h₀
  obtain ⟨x₀, y₀, hy₀K, hx₀, hy₀⟩ := exists_approx_supInf_points hf₀A1 hr2 hr2
  obtain ⟨g₁, h₁, -, -, -, -, hg₁_norm, hh₁_norm, hsol⟩ :=
    exists_nonneg_perturb_isSupInfSolution hf₀A1 hf₀A2 hf₀A3 hK_lsc hx₀ hy₀K hy₀
  refine ⟨(g₀ - g₁, h₀ + h₁), Metric.mem_ball.mpr ?_, ?_⟩
  · rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
    · rw [dist_eq_norm, add_sub_cancel_left]; linarith
  · rw [mem_dom_separableSolMap_iff]
    refine ⟨(x₀, y₀), ?_⟩
    simpa only [sub_eq_add_neg, perturbSeparable_add] using hsol

/-- Under `IsProperBoundedAboveInf f K`, upper semicontinuity of $f$, slicewise lower
semicontinuity of $y \mapsto f(x, y)$, and lower hemicontinuity of $K$ on completely regular
spaces $X$ and $Y$, the effective domain $\mathrm{dom}(\tilde{S}_f)$ of `generalSolMap f K` is
dense in $C_b(X \times Y, \mathbb{R})$. -/
theorem dense_dom_generalSolMap_of_semicontinuous
    (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f)
    (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) :
    Dense (SetValuedMap.dom (generalSolMap f K)) := by
  rw [Metric.dense_iff]
  intro u₀ r hr
  have hr3 : 0 < r / 3 := by positivity
  let f₀ : X × Y → EReal := perturbFun f u₀
  have hf₀A1 : IsProperBoundedAboveInf f₀ K := hfA1.perturbFun u₀
  have hf₀A2 : UpperSemicontinuous f₀ := upperSemicontinuous_perturbFun hfA2 u₀
  have hf₀A3 : ∀ x : X, LowerSemicontinuous fun y ↦ f₀ (x, y) :=
    lowerSemicontinuous_snd_perturbFun hfA3 u₀
  obtain ⟨x₀, y₀, hy₀K, hx₀, hy₀⟩ := exists_approx_supInf_points hf₀A1 hr3 hr3
  obtain ⟨g₁, h₁, -, -, -, -, hg₁_norm, hh₁_norm, hsol⟩ :=
    exists_nonneg_perturb_isSupInfSolution hf₀A1 hf₀A2 hf₀A3 hK_lsc hx₀ hy₀K hy₀
  let Δu : (X × Y) →ᵇ ℝ := separablePerturb (-g₁) h₁
  refine ⟨u₀ + Δu, Metric.mem_ball.mpr ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left]
    have hΔ : ‖Δu‖ ≤ ‖-g₁‖ + ‖h₁‖ := norm_separablePerturb_le (-g₁) h₁
    rw [norm_neg] at hΔ
    linarith
  · rw [mem_dom_generalSolMap_iff]
    refine ⟨(x₀, y₀), ?_⟩
    rw [perturbFun_add]
    rwa [perturbSeparable_eq_perturbFun] at hsol

/-- Under `IsProperBoundedAboveInf f K`, continuity of $f$, and lower hemicontinuity of $K$ on
completely regular spaces $X$ and $Y$, the effective domain $\mathrm{dom}(S_f)$ of
`separableSolMap f K` is dense in $C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})$. -/
theorem dense_dom_separableSolMap
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K) :
    Dense (SetValuedMap.dom (separableSolMap f K)) :=
  dense_dom_separableSolMap_of_semicontinuous hfA1 hf.upperSemicontinuous
    (lowerSemicontinuous_snd_of_continuous hf) hK_lsc

/-- Under `IsProperBoundedAboveInf f K`, continuity of $f$, and lower hemicontinuity of $K$ on
completely regular spaces $X$ and $Y$, the effective domain $\mathrm{dom}(\tilde{S}_f)$ of
`generalSolMap f K` is dense in $C_b(X \times Y, \mathbb{R})$. -/
theorem dense_dom_generalSolMap
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K) :
    Dense (SetValuedMap.dom (generalSolMap f K)) :=
  dense_dom_generalSolMap_of_semicontinuous hfA1 hf.upperSemicontinuous
    (lowerSemicontinuous_snd_of_continuous hf) hK_lsc

end DenseDomain

/-! ### Joint Continuity of Perturbed Infimal Values and Closed Graphs -/

section JointContinuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X × Y → EReal} {K : X → Set Y}

/-- Uniform $1$-Lipschitz bound on the real-valued infimal value functions over their common
effective domain $\mathrm{dom}(\mathrm{infValue}\,f\,K)$: for all $u_1, u_2 \in
C_b(X \times Y, \mathbb{R})$ and every $x \in \mathrm{dom}(\mathrm{infValue}\,f\,K)$,
$|w_{f + u_1}(x) - w_{f + u_2}(x)| \le \mathrm{dist}(u_1, u_2)$. -/
theorem abs_toReal_infValue_perturbFun_sub_le
    (u₁ u₂ : (X × Y) →ᵇ ℝ) {x : X} (hx : x ∈ effDom (infValue f K)) :
    |(infValue (perturbFun f u₁) K x).toReal -
        (infValue (perturbFun f u₂) K x).toReal| ≤ dist u₁ u₂ := by
  have hx_mem (u : (X × Y) →ᵇ ℝ) : x ∈ effDom (infValue (perturbFun f u) K) := by
    rwa [effDom_infValue_perturbFun]
  have hle (a b : (X × Y) →ᵇ ℝ) :
      (infValue (perturbFun f a) K x).toReal -
        (infValue (perturbFun f b) K x).toReal ≤ dist a b := by
    have hbound := infValue_perturbFun_le_add_dist f K a b x
    rw [← coe_toReal_of_mem_effDom (hx_mem a), ← coe_toReal_of_mem_effDom (hx_mem b),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hbound
    linarith
  exact abs_sub_le_iff.mpr ⟨hle u₁ u₂, by simpa only [dist_comm] using hle u₂ u₁⟩

/-- If $f : X \times Y \to [-\infty, +\infty]$ is continuous, then the uncurried perturbed
evaluation map $(u, p) \mapsto (f + u)(p)$ is jointly continuous on
$C_b(X \times Y, \mathbb{R}) \times (X \times Y)$. -/
theorem continuous_perturbFun_uncurry (hf : Continuous f) :
    Continuous fun up : ((X × Y) →ᵇ ℝ) × (X × Y) ↦ perturbFun f up.1 up.2 := by
  refine continuous_iff_continuousAt.mpr fun up ↦ ?_
  have heval : Continuous fun q : ((X × Y) →ᵇ ℝ) × (X × Y) ↦ (q.1 q.2 : EReal) :=
    continuous_coe_real_ereal.comp continuous_eval
  have hsum : ContinuousAt (fun ab : EReal × EReal ↦ ab.1 + ab.2) (f up.2, (up.1 up.2 : EReal)) :=
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot (up.1 up.2)))
      (.inr (EReal.coe_ne_top (up.1 up.2)))
  have hpair : Tendsto (fun q : ((X × Y) →ᵇ ℝ) × (X × Y) ↦ (f q.2, (q.1 q.2 : EReal)))
      (𝓝 up) (𝓝 (f up.2, (up.1 up.2 : EReal))) :=
    ((hf.comp continuous_snd).continuousAt (x := up)).prodMk_nhds (heval.continuousAt (x := up))
  exact hsum.tendsto.comp hpair

/-- If $f : X \times Y \to [-\infty, +\infty]$ is continuous, then the uncurried additively
separable evaluation map $((g, h), p) \mapsto f(p) + g(p_1) + h(p_2)$ is jointly continuous on
$(C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})) \times (X \times Y)$. -/
theorem continuous_perturbSeparable_uncurry (hf : Continuous f) :
    Continuous fun ghp : ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) × (X × Y) ↦
      perturbSeparable f ghp.1.1 ghp.1.2 ghp.2 := by
  have heq : (fun ghp : ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) × (X × Y) ↦
      perturbSeparable f ghp.1.1 ghp.1.2 ghp.2) =
      fun ghp ↦ perturbFun f (separablePerturb ghp.1.1 ghp.1.2) ghp.2 := by
    ext ghp; rw [perturbSeparable_eq_perturbFun]
  rw [heq]
  exact (continuous_perturbFun_uncurry hf).comp
    ((continuous_separablePerturb.comp continuous_fst).prodMk continuous_snd)

/-- Joint continuity of $(u, x) \mapsto \inf_{y \in K(x)} (f + u)(x, y)$ on
$C_b(X \times Y, \mathbb{R}) \times X$ whenever $f$ is continuous and $K$ is both lower and upper
hemicontinuous with compact fibers. -/
theorem continuous_infValue_perturbFun
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    Continuous fun ux : ((X × Y) →ᵇ ℝ) × X ↦ infValue (perturbFun f ux.1) K ux.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨u₀, x₀⟩ ↦ ?_
  have hx_cont : Continuous (infValue (perturbFun f u₀) K) :=
    continuous_infValue (continuous_perturbFun hf u₀) hK_lsc hK_usc hK_comp
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨c, δ, hδ, hbc, hcz⟩ := exists_real_step_below hb
    have hu_ev : ∀ᶠ u in 𝓝 u₀, u ∈ Metric.ball u₀ δ := Metric.ball_mem_nhds u₀ hδ
    have hx_ev : ∀ᶠ x in 𝓝 x₀, (c : EReal) < infValue (perturbFun f u₀) K x :=
      hx_cont.continuousAt.eventually (lt_mem_nhds hcz)
    filter_upwards [prod_mem_nhds hu_ev hx_ev] with ⟨u, x⟩ ⟨hu, hx⟩
    have hneg_le : ((-δ : ℝ) : EReal) ≤ ((-dist u₀ u : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff, neg_le_neg_iff, dist_comm]
      exact (Metric.mem_ball.mp hu).le
    have hsub : ((c - δ : ℝ) : EReal) ≤ infValue (perturbFun f u₀) K x - (dist u₀ u : EReal) := by
      rw [sub_eq_add_neg c δ, EReal.coe_add, sub_eq_add_neg, ← EReal.coe_neg]
      exact add_le_add hx.le hneg_le
    have hpert : infValue (perturbFun f u₀) K x - (dist u₀ u : EReal) ≤
        infValue (perturbFun f u) K x :=
      ereal_sub_coe_le_iff.mpr (infValue_perturbFun_le_add_dist f K u₀ u x)
    exact hbc.trans_le (hsub.trans hpert)
  · obtain ⟨c, δ, hδ, hzc, hcb⟩ := exists_real_step_above hb
    have hu_ev : ∀ᶠ u in 𝓝 u₀, u ∈ Metric.ball u₀ δ := Metric.ball_mem_nhds u₀ hδ
    have hx_ev : ∀ᶠ x in 𝓝 x₀, infValue (perturbFun f u₀) K x < (c : EReal) :=
      hx_cont.continuousAt.eventually (gt_mem_nhds hzc)
    filter_upwards [prod_mem_nhds hu_ev hx_ev] with ⟨u, x⟩ ⟨hu, hx⟩
    have hdist_le : (dist u u₀ : EReal) ≤ (δ : EReal) :=
      EReal.coe_le_coe_iff.mpr (Metric.mem_ball.mp hu).le
    have hpert : infValue (perturbFun f u) K x ≤
        infValue (perturbFun f u₀) K x + (dist u u₀ : EReal) :=
      infValue_perturbFun_le_add_dist f K u u₀ x
    have hadd : infValue (perturbFun f u₀) K x + (dist u u₀ : EReal) ≤ ((c + δ : ℝ) : EReal) := by
      rw [EReal.coe_add]
      exact add_le_add hx.le hdist_le
    exact (hpert.trans hadd).trans_lt hcb

/-- Joint continuity of $((g, h), x) \mapsto \inf_{y \in K(x)} (f(x, y) + g(x) + h(y))$ on
$(C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})) \times X$ whenever $f$ is continuous and $K$ is
both lower and upper hemicontinuous with compact fibers. -/
theorem continuous_infValue_perturbSeparable
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    Continuous fun ghx : ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) × X ↦
      infValue (perturbSeparable f ghx.1.1 ghx.1.2) K ghx.2 := by
  have heq : (fun ghx : ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) × X ↦
      infValue (perturbSeparable f ghx.1.1 ghx.1.2) K ghx.2) =
      fun ghx ↦ infValue (perturbFun f (separablePerturb ghx.1.1 ghx.1.2)) K ghx.2 := by
    ext ghx; rw [perturbSeparable_eq_perturbFun]
  rw [heq]
  exact (continuous_infValue_perturbFun hf hK_lsc hK_usc hK_comp).comp
    ((continuous_separablePerturb.comp continuous_fst).prodMk continuous_snd)

end JointContinuity

section ClosedGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {f : X × Y → EReal} {K : X → Set Y}

/-- For any topological space $X$ and Hausdorff space $Y$, under `IsProperBoundedAboveInf f K`,
continuity of $f$, and lower and upper hemicontinuity of $K$ with compact fibers, the graph
$\mathrm{graph}(\tilde{S}_f)$ of `generalSolMap f K` is closed in
$C_b(X \times Y, \mathbb{R}) \times (X \times Y)$. -/
theorem isClosed_graph_generalSolMap
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    IsClosed (SetValuedMap.graph (generalSolMap f K)) := by
  have hinf_cont : Continuous (fun q : ((X × Y) →ᵇ ℝ) × (X × Y) ↦
      infValue (perturbFun f q.1) K q.2.1) :=
    (continuous_infValue_perturbFun hf hK_lsc hK_usc hK_comp).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hcl_K : IsClosed ((Prod.snd : ((X × Y) →ᵇ ℝ) × (X × Y) → X × Y) ⁻¹'
      SetValuedMap.graph K) :=
    (hK_usc.isClosed_graph hK_comp).preimage continuous_snd
  have hcl_inf : IsClosed {q : ((X × Y) →ᵇ ℝ) × (X × Y) |
      perturbFun f q.1 q.2 = infValue (perturbFun f q.1) K q.2.1} :=
    isClosed_eq (continuous_perturbFun_uncurry hf) hinf_cont
  have hcl_sup : IsClosed {q : ((X × Y) →ᵇ ℝ) × (X × Y) |
      infValue (perturbFun f q.1) K q.2.1 = supInfValue (perturbFun f q.1) K} :=
    isClosed_eq hinf_cont ((continuous_supInfValue_perturbFun hfA1).comp continuous_fst)
  have hgr_eq : SetValuedMap.graph (generalSolMap f K) =
      ((Prod.snd : ((X × Y) →ᵇ ℝ) × (X × Y) → X × Y) ⁻¹' SetValuedMap.graph K) ∩
        ({q | perturbFun f q.1 q.2 = infValue (perturbFun f q.1) K q.2.1} ∩
          {q | infValue (perturbFun f q.1) K q.2.1 = supInfValue (perturbFun f q.1) K}) := by
    ext q
    simp only [SetValuedMap.mem_graph_iff, mem_generalSolMap_iff, isSupInfSolution_iff,
      mem_inter_iff, mem_preimage, mem_ofPred_eq]
  rw [hgr_eq]
  exact hcl_K.inter (hcl_inf.inter hcl_sup)

/-- For any topological space $X$ and Hausdorff space $Y$, under `IsProperBoundedAboveInf f K`,
continuity of $f$, and lower and upper hemicontinuity of $K$ with compact fibers, the graph
$\mathrm{graph}(S_f)$ of `separableSolMap f K` is closed in
$(C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})) \times (X \times Y)$. -/
theorem isClosed_graph_separableSolMap
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    IsClosed (SetValuedMap.graph (separableSolMap f K)) := by
  let Φ : ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) × (X × Y) → ((X × Y) →ᵇ ℝ) × (X × Y) :=
    fun q ↦ (separablePerturb q.1.1 q.1.2, q.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_separablePerturb.comp continuous_fst).prodMk continuous_snd
  have hgr_eq : SetValuedMap.graph (separableSolMap f K) =
      Φ ⁻¹' SetValuedMap.graph (generalSolMap f K) := by
    ext ⟨⟨g, h⟩, p⟩
    simp only [SetValuedMap.mem_graph_iff, separableSolMap_eq_generalSolMap, mem_preimage, Φ]
  rw [hgr_eq]
  exact (isClosed_graph_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp).preimage hΦ_cont

end ClosedGraph

/-! ### Quasi-Continuity of `generalSolMap` and `separableSolMap` -/

section QuasiContinuity

variable {X Y : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
  [TopologicalSpace Y] [CompletelyRegularSpace Y]
  {f : X × Y → EReal} {K : X → Set Y}

/-- Core localization lemma at the zero perturbation: if $(x_0, y_0) \in U \times V$ solves the
unperturbed sup-inf problem for $f$ and $K$, then for every $\varepsilon > 0$ there exist bounded
continuous functions $p_0 \in C_b(X, \mathbb{R})$ and $q_0 \in C_b(Y, \mathbb{R})$ with
$\|p_0\|_\infty \le 1$ and $\|q_0\|_\infty \le 1$ such that every perturbation
$u \in B_{C_b(X \times Y)}(-7\varepsilon p_0 \oplus \varepsilon q_0, \varepsilon / 10)$ satisfies
$\tilde{S}_f(u) \subseteq U \times V$. -/
private lemma exists_ball_generalSolMap_subset_prod_of_isSupInfSolution
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x))
    {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {x₀ : X} {y₀ : Y} (hx₀U : x₀ ∈ U) (hy₀V : y₀ ∈ V)
    (hsol₀ : IsSupInfSolution f K (x₀, y₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p₀ : X →ᵇ ℝ) (q₀ : Y →ᵇ ℝ), ‖p₀‖ ≤ 1 ∧ ‖q₀‖ ≤ 1 ∧
      ∀ u ∈ Metric.ball (separablePerturb ((-7 * ε) • p₀) (ε • q₀)) (ε / 10),
        generalSolMap f K u ⊆ U ×ˢ V := by
  let v₀ : ℝ := (supInfValue f K).toReal
  have hv₀ : (v₀ : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  have hw₀ : infValue f K x₀ = (v₀ : EReal) := hsol₀.infValue_eq_supInfValue.trans hv₀.symm
  have hf₀ : f (x₀, y₀) = (v₀ : EReal) := hsol₀.apply_eq_supInfValue.trans hv₀.symm
  have hy₀K : y₀ ∈ K x₀ := hsol₀.mem
  have hIoo_mem_f : (x₀, y₀) ∈
      f ⁻¹' Set.Ioo (((v₀ - ε / 10 : ℝ) : EReal)) (((v₀ + ε / 10 : ℝ) : EReal)) := by
    simp only [mem_preimage, mem_Ioo, hf₀, EReal.coe_lt_coe_iff]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨U_f, V_f, hUf_open, hVf_open, hx₀Uf, hy₀Vf, hUVf_sub⟩ :=
    isOpen_prod_iff.mp (isOpen_Ioo.preimage hf) x₀ y₀ hIoo_mem_f
  have hw_cont : Continuous (infValue f K) := continuous_infValue hf hK_lsc hK_usc hK_comp
  let U_w : Set X :=
    (infValue f K) ⁻¹' Set.Ioo (((v₀ - ε / 10 : ℝ) : EReal)) (((v₀ + ε / 10 : ℝ) : EReal))
  have hUw_open : IsOpen U_w := isOpen_Ioo.preimage hw_cont
  have hx₀Uw : x₀ ∈ U_w := by
    simp only [U_w, mem_preimage, mem_Ioo, hw₀, EReal.coe_lt_coe_iff]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨U₁', hU₁'_open, hx₀U₁', hclU₁'⟩ := exists_isOpen_mem_closure_subset
    (((hU.inter hUf_open).inter hUw_open).mem_nhds ⟨⟨hx₀U, hx₀Uf⟩, hx₀Uw⟩)
  obtain ⟨V₁', hV₁'_open, hy₀V₁', hclV₁'⟩ := exists_isOpen_mem_closure_subset
    ((hV.inter hVf_open).mem_nhds ⟨hy₀V, hy₀Vf⟩)
  obtain ⟨q₀, hq₀_nonneg, hq₀_le_one, hq₀_norm, hq₀_y₀, hq₀_out⟩ :=
    exists_bcf_Icc_zero_one_of_isOpen hV₁'_open hy₀V₁'
  let V₁'' : Set Y := V₁' ∩ {y : Y | q₀ y < 1 / 2}
  have hV₁''_open : IsOpen V₁'' := hV₁'_open.inter (isOpen_Iio.preimage q₀.continuous)
  have hy₀V₁'' : y₀ ∈ V₁'' := ⟨hy₀V₁', by change q₀ y₀ < 1 / 2; rw [hq₀_y₀]; norm_num⟩
  have hK_meet : {x : X | (K x ∩ V₁'').Nonempty} ∈ 𝓝 x₀ :=
    lowerHemicontinuousAt_iff.mp (hK_lsc x₀) V₁'' hV₁''_open ⟨y₀, hy₀K, hy₀V₁''⟩
  obtain ⟨U₁, hU₁_open, hx₀U₁, hclU₁⟩ := exists_isOpen_mem_closure_subset
    (Filter.inter_mem (hU₁'_open.mem_nhds hx₀U₁') hK_meet)
  obtain ⟨p₀, hp₀_nonneg, hp₀_le_one, hp₀_norm, hp₀_x₀, hp₀_out⟩ :=
    exists_bcf_Icc_zero_one_of_isOpen hU₁_open hx₀U₁
  let u_c : (X × Y) →ᵇ ℝ := separablePerturb ((-7 * ε) • p₀) (ε • q₀)
  refine ⟨p₀, q₀, hp₀_norm, hq₀_norm, fun u hu p hp_sol ↦ ?_⟩
  rcases p with ⟨x_bar, y_bar⟩
  rw [mem_generalSolMap_iff] at hp_sol
  have hy_barK : y_bar ∈ K x_bar := hp_sol.mem
  let u' : (X × Y) →ᵇ ℝ := u - u_c
  have hu'_norm : ‖u'‖ < ε / 10 := by
    simpa only [u', ← dist_eq_norm] using Metric.mem_ball.mp hu
  have hu_decomp (x : X) (y : Y) : u (x, y) = -7 * ε * p₀ x + ε * q₀ y + u' (x, y) := by
    have hsub : u' (x, y) = u (x, y) - u_c (x, y) := rfl
    have huc : u_c (x, y) = -7 * ε * p₀ x + ε * q₀ y := by
      simp [u_c, separablePerturb_apply]
    linarith
  have hu'_lower (x : X) (y : Y) : -(ε / 10) < u' (x, y) :=
    lt_of_lt_of_le (neg_lt_neg hu'_norm) (u'.neg_norm_le_apply (x, y))
  have hu'_upper (x : X) (y : Y) : u' (x, y) < ε / 10 :=
    lt_of_le_of_lt (u'.apply_le_norm (x, y)) hu'_norm
  have hw'_x₀_ge : ((v₀ - ε : ℝ) : EReal) ≤ infValue (perturbFun f u) K x₀ := by
    refine le_infValue_iff.mpr fun y hyK ↦ ?_
    have hfy : (v₀ : EReal) ≤ f (x₀, y) := hw₀ ▸ infValue_le_of_mem hyK
    have huy : -ε ≤ u (x₀, y) := by
      have hdec := hu_decomp x₀ y
      have hq := hq₀_nonneg y
      have hu' := hu'_lower x₀ y
      rw [hp₀_x₀] at hdec
      nlinarith
    calc
      ((v₀ - ε : ℝ) : EReal) = (v₀ : EReal) + ((-ε : ℝ) : EReal) := by
        rw [← EReal.coe_add]; ring_nf
      _ ≤ f (x₀, y) + (u (x₀, y) : EReal) := add_le_add hfy (EReal.coe_le_coe_iff.mpr huy)
      _ = perturbFun f u (x₀, y) := rfl
  have hw'_xbar_ge : ((v₀ - ε : ℝ) : EReal) ≤ infValue (perturbFun f u) K x_bar :=
    hw'_x₀_ge.trans ((infValue_le_supInfValue (perturbFun f u) K x₀).trans
      hp_sol.infValue_eq_supInfValue.symm.le)
  have hx_bar_cl : x_bar ∈ closure U₁ := by
    by_contra hx_not_cl
    have hx_not_U₁ : x_bar ∉ U₁ := fun hx_in ↦ hx_not_cl (subset_closure hx_in)
    have hp₀_xbar : p₀ x_bar = 1 := hp₀_out x_bar hx_not_U₁
    have hfx_ge : ((v₀ + 3 * ε : ℝ) : EReal) ≤ infValue f K x_bar := by
      refine le_infValue_iff.mpr fun y hyK ↦ ?_
      have huy_le : u (x_bar, y) ≤ -4 * ε := by
        have hdec := hu_decomp x_bar y
        have hq := hq₀_le_one y
        have hu' := hu'_upper x_bar y
        rw [hp₀_xbar] at hdec
        nlinarith
      have hstep : ((v₀ - ε : ℝ) : EReal) ≤ f (x_bar, y) + ((-4 * ε : ℝ) : EReal) :=
        hw'_xbar_ge.trans ((infValue_le_of_mem hyK).trans
          (add_le_add_right (EReal.coe_le_coe_iff.mpr huy_le) (f (x_bar, y))))
      have hadd := add_le_add_left hstep ((4 * ε : ℝ) : EReal)
      have h_lhs : ((v₀ - ε : ℝ) : EReal) + ((4 * ε : ℝ) : EReal) =
          ((v₀ + 3 * ε : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
      have h_rhs : f (x_bar, y) + ((-4 * ε : ℝ) : EReal) + ((4 * ε : ℝ) : EReal) =
          f (x_bar, y) := by
        simpa only [neg_mul] using ereal_add_coe_cancel_right (f (x_bar, y)) (4 * ε)
      rwa [h_lhs, h_rhs] at hadd
    have hv_le : ((v₀ + 3 * ε : ℝ) : EReal) ≤ (v₀ : EReal) :=
      hfx_ge.trans ((infValue_le_supInfValue f K x_bar).trans hv₀.symm.le)
    linarith [EReal.coe_le_coe_iff.mp hv_le]
  have hx_bar_U₁' : x_bar ∈ U₁' := (hclU₁ hx_bar_cl).1
  have hx_bar_clU₁' : x_bar ∈ closure U₁' := subset_closure hx_bar_U₁'
  have hx_bar_U : x_bar ∈ U := (hclU₁' hx_bar_clU₁').1.1
  have hy_bar_cl : y_bar ∈ closure V₁' := by
    by_contra hy_not_cl
    have hy_not_V₁' : y_bar ∉ V₁' := fun hy_in ↦ hy_not_cl (subset_closure hy_in)
    have hq₀_ybar : q₀ y_bar = 1 := hq₀_out y_bar hy_not_V₁'
    obtain ⟨y_tilde, hy_tildeK, hy_tildeV₁', hq₀_ytilde⟩ := (hclU₁ hx_bar_cl).2
    have hy_tildeVf : y_tilde ∈ V_f := (hclV₁' (subset_closure hy_tildeV₁')).2
    have hx_barUf : x_bar ∈ U_f := (hclU₁' hx_bar_clU₁').1.2
    have hx_barUw : x_bar ∈ U_w := (hclU₁' hx_bar_clU₁').2
    have hf_ytilde_lt : f (x_bar, y_tilde) < ((v₀ + ε / 10 : ℝ) : EReal) :=
      (hUVf_sub ⟨hx_barUf, hy_tildeVf⟩).2
    have hf_ybar_gt : ((v₀ - ε / 10 : ℝ) : EReal) < f (x_bar, y_bar) :=
      hx_barUw.1.trans_le (infValue_le_of_mem hy_barK)
    let c_x : ℝ := -7 * ε * p₀ x_bar
    have hu_ybar_gt : c_x + 9 * ε / 10 < u (x_bar, y_bar) := by
      have hdec := hu_decomp x_bar y_bar
      have hu' := hu'_lower x_bar y_bar
      rw [hq₀_ybar] at hdec
      linarith
    have hu_ytilde_lt : u (x_bar, y_tilde) < c_x + 6 * ε / 10 := by
      have hdec := hu_decomp x_bar y_tilde
      have hu' := hu'_upper x_bar y_tilde
      have hq_lt : q₀ y_tilde < 1 / 2 := hq₀_ytilde
      dsimp only [c_x]
      nlinarith
    have hlow : ((v₀ + c_x + 8 * ε / 10 : ℝ) : EReal) < perturbFun f u (x_bar, y_bar) :=
      ereal_coe_lt_add_coe hf_ybar_gt hu_ybar_gt.le (by linarith)
    have hhigh : perturbFun f u (x_bar, y_tilde) < ((v₀ + c_x + 7 * ε / 10 : ℝ) : EReal) :=
      ereal_add_coe_lt_coe hf_ytilde_lt hu_ytilde_lt.le (by linarith)
    have hmin_le : perturbFun f u (x_bar, y_bar) ≤ perturbFun f u (x_bar, y_tilde) :=
      hp_sol.apply_eq_infValue.trans_le (infValue_le_of_mem hy_tildeK)
    have hlt_false : ((v₀ + c_x + 8 * ε / 10 : ℝ) : EReal) <
        ((v₀ + c_x + 7 * ε / 10 : ℝ) : EReal) :=
      (hlow.trans_le hmin_le).trans hhigh
    linarith [EReal.coe_lt_coe_iff.mp hlt_false]
  exact ⟨hx_bar_U, (hclV₁' hy_bar_cl).1⟩

/-- On completely regular spaces $X$ and $Y$, under `IsProperBoundedAboveInf f K`, continuity of
$f$, and lower and upper hemicontinuity of $K$ with compact fibers, the general-perturbation
solution mapping `generalSolMap f K` is quasi-continuous. -/
theorem isQuasiContinuous_generalSolMap
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    SetValuedMap.IsQuasiContinuous (generalSolMap f K) := by
  refine SetValuedMap.isQuasiContinuous_of_prod_open fun W U V hW hU hV hne ↦ ?_
  rcases hne with ⟨⟨x₀, y₀⟩, hpW, hx₀U, hy₀V⟩
  obtain ⟨u₀, hu₀W, hp_sol⟩ := SetValuedMap.mem_image_iff.mp hpW
  rw [mem_generalSolMap_iff] at hp_sol
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW u₀ hu₀W
  let ε : ℝ := r / 9
  have hε : 0 < ε := by positivity
  obtain ⟨p₀, q₀, hp₀_norm, hq₀_norm, hsub_UV⟩ :=
    exists_ball_generalSolMap_subset_prod_of_isSupInfSolution
      (hfA1.perturbFun u₀) (continuous_perturbFun hf u₀) hK_lsc hK_usc hK_comp
      hU hV hx₀U hy₀V hp_sol hε
  let u_c : (X × Y) →ᵇ ℝ := separablePerturb ((-7 * ε) • p₀) (ε • q₀)
  refine ⟨Metric.ball (u₀ + u_c) (ε / 10), ?_, Metric.isOpen_ball,
    ⟨u₀ + u_c, Metric.mem_ball_self (by positivity)⟩, ?_⟩
  · intro u hu
    have huc_norm : ‖u_c‖ ≤ 8 * ε := by
      have h1 : ‖(-7 * ε) • p₀‖ ≤ |-7 * ε| := norm_smul_le_of_norm_le_one hp₀_norm
      have h2 : ‖ε • q₀‖ ≤ |ε| := norm_smul_le_of_norm_le_one hq₀_norm
      have h3 : ‖u_c‖ ≤ ‖(-7 * ε) • p₀‖ + ‖ε • q₀‖ := norm_separablePerturb_le _ _
      rw [abs_of_neg (by linarith)] at h1
      rw [abs_of_pos hε] at h2
      linarith
    have hr_eq : 9 * ε = r := by dsimp [ε]; ring
    exact hr_sub (Metric.mem_ball.mpr
      (dist_add_lt_of_dist_lt_of_norm_le (Metric.mem_ball.mp hu) huc_norm (by linarith)))
  · intro p hp
    obtain ⟨u, hu_ball, hpu⟩ := SetValuedMap.mem_image_iff.mp hp
    have hdiff_mem : u - u₀ ∈ Metric.ball u_c (ε / 10) := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub]
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hu_ball
    have hpu_shift : p ∈ generalSolMap (perturbFun f u₀) K (u - u₀) := by
      rw [← generalSolMap_add, add_sub_cancel]
      exact hpu
    exact hsub_UV (u - u₀) hdiff_mem hpu_shift

/-- On completely regular spaces $X$ and $Y$, under `IsProperBoundedAboveInf f K`, continuity of
$f$, and lower and upper hemicontinuity of $K$ with compact fibers, the separable-perturbation
solution mapping `separableSolMap f K` is quasi-continuous. -/
theorem isQuasiContinuous_separableSolMap
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    SetValuedMap.IsQuasiContinuous (separableSolMap f K) := by
  refine SetValuedMap.isQuasiContinuous_of_prod_open fun W U V hW hU hV hne ↦ ?_
  rcases hne with ⟨⟨x₀, y₀⟩, hpW, hx₀U, hy₀V⟩
  obtain ⟨⟨g₀, h₀⟩, hgh₀W, hp_sol⟩ := SetValuedMap.mem_image_iff.mp hpW
  rw [mem_separableSolMap_iff] at hp_sol
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW (g₀, h₀) hgh₀W
  let ε : ℝ := r / 8
  have hε : 0 < ε := by positivity
  let f₀ : X × Y → EReal := perturbSeparable f g₀ h₀
  obtain ⟨p₀, q₀, hp₀_norm, hq₀_norm, hsub_UV⟩ :=
    exists_ball_generalSolMap_subset_prod_of_isSupInfSolution
      (hfA1.perturbSeparable g₀ h₀) (continuous_perturbSeparable hf g₀ h₀)
      hK_lsc hK_usc hK_comp hU hV hx₀U hy₀V hp_sol hε
  let g_c : X →ᵇ ℝ := (-7 * ε) • p₀
  let h_c : Y →ᵇ ℝ := ε • q₀
  let W' : Set ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) :=
    Metric.ball (g₀ + g_c) (ε / 20) ×ˢ Metric.ball (h₀ + h_c) (ε / 20)
  refine ⟨W', ?_, Metric.isOpen_ball.prod Metric.isOpen_ball,
    ⟨(g₀ + g_c, h₀ + h_c), Metric.mem_ball_self (by positivity),
      Metric.mem_ball_self (by positivity)⟩, ?_⟩
  · rintro ⟨g, h⟩ ⟨hg_ball, hh_ball⟩
    refine hr_sub (Metric.mem_ball.mpr ?_)
    rw [Prod.dist_eq]
    have hgc_norm : ‖g_c‖ ≤ 7 * ε := by
      have h1 : ‖(-7 * ε) • p₀‖ ≤ |-7 * ε| := norm_smul_le_of_norm_le_one hp₀_norm
      rw [abs_of_neg (by linarith)] at h1
      change ‖(-7 * ε) • p₀‖ ≤ 7 * ε
      linarith
    have hhc_norm : ‖h_c‖ ≤ ε := by
      have h1 : ‖ε • q₀‖ ≤ |ε| := norm_smul_le_of_norm_le_one hq₀_norm
      rwa [abs_of_pos hε] at h1
    have hr_eq : 8 * ε = r := by dsimp [ε]; ring
    exact max_lt
      (dist_add_lt_of_dist_lt_of_norm_le (Metric.mem_ball.mp hg_ball) hgc_norm (by linarith))
      (dist_add_lt_of_dist_lt_of_norm_le (Metric.mem_ball.mp hh_ball) hhc_norm (by linarith))
  · intro p hp
    obtain ⟨⟨g, h⟩, ⟨hg_ball, hh_ball⟩, hpgh⟩ := SetValuedMap.mem_image_iff.mp hp
    have hpu_shift : p ∈ generalSolMap f₀ K (separablePerturb (g - g₀) (h - h₀)) := by
      rw [← separableSolMap_eq_generalSolMap, ← separableSolMap_add, add_sub_cancel,
        add_sub_cancel]
      exact hpgh
    have hball_mem :
        separablePerturb (g - g₀) (h - h₀) ∈ Metric.ball (separablePerturb g_c h_c) (ε / 10) := by
      rw [Metric.mem_ball, dist_eq_norm, ← separablePerturb_sub]
      have hle := norm_separablePerturb_le (g - g₀ - g_c) (h - h₀ - h_c)
      have hdg : ‖g - g₀ - g_c‖ < ε / 20 := by
        rw [sub_sub]; simpa only [dist_eq_norm] using Metric.mem_ball.mp hg_ball
      have hdh : ‖h - h₀ - h_c‖ < ε / 20 := by
        rw [sub_sub]; simpa only [dist_eq_norm] using Metric.mem_ball.mp hh_ball
      linarith
    exact hsub_UV (separablePerturb (g - g₀) (h - h₀)) hball_mem hpu_shift

end QuasiContinuity

/-! ### Openness into `SetValuedMap.graph K` and Bundled Properties -/

section OpennessIntoGraph

variable {X Y : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
  [TopologicalSpace Y] [CompletelyRegularSpace Y]
  {f : X × Y → EReal} {K : X → Set Y}

/-- Neighborhood attainment helper around a solution $p_0 = (x_0, y_0)$ of an unperturbed problem:
for every $\varepsilon > 0$, there exists an open product neighborhood $U \times V$ of $p_0$ such
that every feasible pair $\bar{p} \in (U \times V) \cap \mathrm{graph}(K)$ solves the perturbed
problem for $f - \bar{g} + \bar{h}$ for some $\bar{g} \in C_b(X, \mathbb{R})$ and
$\bar{h} \in C_b(Y, \mathbb{R})$ with $\|\bar{g}\|_\infty \le \varepsilon$ and
$\|\bar{h}\|_\infty \le \varepsilon$. -/
private lemma exists_open_prod_isSupInfSolution_perturbSeparable
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x))
    {p₀ : X × Y} (hsol₀ : IsSupInfSolution f K p₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set X) (V : Set Y), IsOpen U ∧ IsOpen V ∧ p₀ ∈ U ×ˢ V ∧
      ∀ p ∈ (U ×ˢ V) ∩ SetValuedMap.graph K,
        ∃ (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ), ‖g‖ ≤ ε ∧ ‖h‖ ≤ ε ∧
          IsSupInfSolution (perturbSeparable f (-g) h) K p := by
  let v₀ : ℝ := (supInfValue f K).toReal
  have hv₀ : (v₀ : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  have hw₀ : infValue f K p₀.1 = (v₀ : EReal) := hsol₀.infValue_eq_supInfValue.trans hv₀.symm
  have hf₀ : f p₀ = (v₀ : EReal) := hsol₀.apply_eq_supInfValue.trans hv₀.symm
  have hp₀_lt : p₀ ∈ f ⁻¹' Set.Iio (((v₀ + ε / 2 : ℝ) : EReal)) := by
    simp only [mem_preimage, mem_Iio, hf₀, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨U₀, V, hU₀_open, hV_open, hp₀U₀, hp₀V, hU₀V_sub⟩ :=
    isOpen_prod_iff.mp (isOpen_Iio.preimage hf) p₀.1 p₀.2 hp₀_lt
  have hw_cont : Continuous (infValue f K) := continuous_infValue hf hK_lsc hK_usc hK_comp
  let U_w : Set X := (infValue f K) ⁻¹' Set.Ioi (((v₀ - ε / 2 : ℝ) : EReal))
  have hUw_open : IsOpen U_w := isOpen_Ioi.preimage hw_cont
  have hp₀Uw : p₀.1 ∈ U_w := by
    simp only [U_w, mem_preimage, mem_Ioi, hw₀, EReal.coe_lt_coe_iff]; linarith
  refine ⟨U₀ ∩ U_w, V, hU₀_open.inter hUw_open, hV_open, ⟨⟨hp₀U₀, hp₀Uw⟩, hp₀V⟩, ?_⟩
  rintro ⟨x_bar, y_bar⟩ ⟨⟨⟨hxU₀, hxUw⟩, hyV⟩, hyK⟩
  rw [SetValuedMap.mem_graph_iff] at hyK
  have hx_gap : supInfValue f K - (ε : EReal) < infValue f K x_bar := by
    have hlt : supInfValue f K - (ε : EReal) < ((v₀ - ε / 2 : ℝ) : EReal) := by
      rw [← hv₀, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith
    exact hlt.trans hxUw
  have hy_gap : f (x_bar, y_bar) < infValue f K x_bar + (ε : EReal) := by
    have hfx_lt : f (x_bar, y_bar) < ((v₀ + ε / 2 : ℝ) : EReal) := hU₀V_sub ⟨hxU₀, hyV⟩
    have hw_gt : ((v₀ + ε / 2 : ℝ) : EReal) < infValue f K x_bar + (ε : EReal) :=
      ereal_coe_lt_add_coe hxUw le_rfl (by linarith)
    exact hfx_lt.trans hw_gt
  obtain ⟨g, h, -, -, -, -, hg_norm, hh_norm, hsol⟩ :=
    exists_nonneg_perturb_isSupInfSolution hfA1 hf.upperSemicontinuous
      (lowerSemicontinuous_snd_of_continuous hf) hK_lsc hx_gap hyK hy_gap
  exact ⟨g, h, hg_norm, hh_norm, hsol⟩

/-- On completely regular spaces $X$ and $Y$, under `IsProperBoundedAboveInf f K`, continuity of
$f$, and lower and upper hemicontinuity of $K$ with compact fibers, `separableSolMap f K` is open
as a correspondence from $C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})$ into the subspace
$\mathrm{graph}(K) \subseteq X \times Y$. -/
theorem isOpenIntoSubspace_separableSolMap
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    SetValuedMap.IsOpenIntoSubspace (separableSolMap f K) (SetValuedMap.graph K) := by
  refine SetValuedMap.isOpenIntoSubspace_of_prod_open (separableSolMap_subset_graph f K)
    fun O hO p₀ hp₀ ↦ ?_
  obtain ⟨⟨g₀, h₀⟩, hgh₀O, hp₀_sol⟩ := SetValuedMap.mem_image_iff.mp hp₀
  rw [mem_separableSolMap_iff] at hp₀_sol
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO (g₀, h₀) hgh₀O
  obtain ⟨U, V, hU, hV, hp₀UV, hattain⟩ :=
    exists_open_prod_isSupInfSolution_perturbSeparable
      (hfA1.perturbSeparable g₀ h₀) (continuous_perturbSeparable hf g₀ h₀)
      hK_lsc hK_usc hK_comp hp₀_sol (half_pos hr_pos)
  refine ⟨U, V, hU, hV, hp₀UV, fun p hp ↦ ?_⟩
  obtain ⟨g, h, hg_norm, hh_norm, hsol⟩ := hattain p hp
  refine SetValuedMap.mem_image_iff.mpr ⟨(g₀ - g, h₀ + h), hr_sub (Metric.mem_ball.mpr ?_), ?_⟩
  · rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
    · rw [dist_eq_norm, add_sub_cancel_left]; linarith
  · rw [mem_separableSolMap_iff, sub_eq_add_neg, perturbSeparable_add]
    exact hsol

/-- On completely regular spaces $X$ and $Y$, under `IsProperBoundedAboveInf f K`, continuity of
$f$, and lower and upper hemicontinuity of $K$ with compact fibers, `generalSolMap f K` is open as
a correspondence from $C_b(X \times Y, \mathbb{R})$ into the subspace
$\mathrm{graph}(K) \subseteq X \times Y$. -/
theorem isOpenIntoSubspace_generalSolMap
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    SetValuedMap.IsOpenIntoSubspace (generalSolMap f K) (SetValuedMap.graph K) := by
  refine SetValuedMap.isOpenIntoSubspace_of_prod_open (generalSolMap_subset_graph f K)
    fun O hO p₀ hp₀ ↦ ?_
  obtain ⟨u₀, hu₀O, hp₀_sol⟩ := SetValuedMap.mem_image_iff.mp hp₀
  rw [mem_generalSolMap_iff] at hp₀_sol
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO u₀ hu₀O
  have hr3 : 0 < r / 3 := by positivity
  obtain ⟨U, V, hU, hV, hp₀UV, hattain⟩ :=
    exists_open_prod_isSupInfSolution_perturbSeparable
      (hfA1.perturbFun u₀) (continuous_perturbFun hf u₀)
      hK_lsc hK_usc hK_comp hp₀_sol hr3
  refine ⟨U, V, hU, hV, hp₀UV, fun p hp ↦ ?_⟩
  obtain ⟨g, h, hg_norm, hh_norm, hsol⟩ := hattain p hp
  let Δu : (X × Y) →ᵇ ℝ := separablePerturb (-g) h
  refine SetValuedMap.mem_image_iff.mpr ⟨u₀ + Δu, hr_sub (Metric.mem_ball.mpr ?_), ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left]
    have hΔ : ‖Δu‖ ≤ ‖-g‖ + ‖h‖ := norm_separablePerturb_le (-g) h
    rw [norm_neg] at hΔ
    linarith
  · rw [mem_generalSolMap_iff, perturbFun_add]
    rwa [perturbSeparable_eq_perturbFun] at hsol

end OpennessIntoGraph

section BundledProperties

variable {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
  {f : X × Y → EReal} {K : X → Set Y}

/-- Fundamental topological properties of the additively separable solution mapping
$S_f : C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R}) \rightrightarrows X \times Y$ on Tychonoff
spaces $X$ and $Y$: under `IsProperBoundedAboveInf f K`, continuity of $f$, and lower and upper
hemicontinuity of $K$ with compact fibers, $S_f$ has dense effective domain, closed graph,
quasi-continuity, and openness into $\mathrm{graph}(K)$. -/
theorem separableSolMap_properties
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    Dense (SetValuedMap.dom (separableSolMap f K)) ∧
      IsClosed (SetValuedMap.graph (separableSolMap f K)) ∧
      SetValuedMap.IsQuasiContinuous (separableSolMap f K) ∧
      SetValuedMap.IsOpenIntoSubspace (separableSolMap f K) (SetValuedMap.graph K) :=
  ⟨dense_dom_separableSolMap hfA1 hf hK_lsc,
    isClosed_graph_separableSolMap hfA1 hf hK_lsc hK_usc hK_comp,
    isQuasiContinuous_separableSolMap hfA1 hf hK_lsc hK_usc hK_comp,
    isOpenIntoSubspace_separableSolMap hfA1 hf hK_lsc hK_usc hK_comp⟩

/-- Fundamental topological properties of the general bounded continuous solution mapping
$\tilde{S}_f : C_b(X \times Y, \mathbb{R}) \rightrightarrows X \times Y$ on Tychonoff spaces $X$
and $Y$: under `IsProperBoundedAboveInf f K`, continuity of $f$, and lower and upper
hemicontinuity of $K$ with compact fibers, $\tilde{S}_f$ has dense effective domain, closed graph,
quasi-continuity, and openness into $\mathrm{graph}(K)$. -/
theorem generalSolMap_properties
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    Dense (SetValuedMap.dom (generalSolMap f K)) ∧
      IsClosed (SetValuedMap.graph (generalSolMap f K)) ∧
      SetValuedMap.IsQuasiContinuous (generalSolMap f K) ∧
      SetValuedMap.IsOpenIntoSubspace (generalSolMap f K) (SetValuedMap.graph K) :=
  ⟨dense_dom_generalSolMap hfA1 hf hK_lsc,
    isClosed_graph_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp,
    isQuasiContinuous_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp,
    isOpenIntoSubspace_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp⟩

end BundledProperties

end Papers.arxiv_2609_28289
