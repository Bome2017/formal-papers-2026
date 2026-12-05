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

public import PaperLib.Topology.Compactness.MooreSmithNet
public import Papers.arxiv_2609_28289.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Well-Posedness, Generalized Well-Posedness, and Solution-Map Equivalences

This module formalizes Tykhonov well-posedness for one-variable extended real-valued optimization,
leader sup-solutions and sup-well-posedness, optimizing sequences and well-posedness of constrained
two-level sup-inf problems

$$\sup_{x \in X} \inf_{y \in K(x)} f(x, y),$$

generalized well-posedness via Moore--Smith optimizing nets and Kelley subnets, and the
characterizations of both notions in terms of upper hemicontinuity and singleton or compact values
of the separable and general perturbation solution mappings $S_f$ and $\tilde{S}_f$.

## Main declarations

- **One-variable Tykhonov well-posedness**: `Papers.arxiv_2609_28289.IsTykhonovWellPosedMin`,
  `Papers.arxiv_2609_28289.IsTykhonovWellPosedMax`,
  `Papers.arxiv_2609_28289.isTykhonovWellPosedMax_iff_neg`,
  `Papers.arxiv_2609_28289.isTykhonovWellPosedMin_iff_neg`,
  `Papers.arxiv_2609_28289.isTykhonovWellPosedMax_iff_forall_maximizingSeq`,
  `Papers.arxiv_2609_28289.isTykhonovWellPosedMin_iff_forall_minimizingSeq`.
- **Sup-solutions, optimizing sequences, and well-posedness**:
  `Papers.arxiv_2609_28289.IsSupSolution`, `Papers.arxiv_2609_28289.IsSupWellPosed`,
  `Papers.arxiv_2609_28289.IsOptimizingSeq`, `Papers.arxiv_2609_28289.exists_isOptimizingSeq`,
  `Papers.arxiv_2609_28289.IsWellPosed`,
  `Papers.arxiv_2609_28289.isWellPosed_iff_existsUnique_solution_tendsto`,
  `Papers.arxiv_2609_28289.IsWellPosed.isSupWellPosed`,
  `Papers.arxiv_2609_28289.isWellPosed_punit_iff_isTykhonovWellPosedMax`,
  `Papers.arxiv_2609_28289.isWellPosed_perturbSeparable_punit_iff_isTykhonovWellPosedMax`.
- **Solution-mapping characterizations of well-posedness**:
  `Papers.arxiv_2609_28289.isWellPosed_perturbSeparable_iff_singleton_upperHemicontinuousAt`,
  `Papers.arxiv_2609_28289.isWellPosed_perturbFun_iff_singleton_upperHemicontinuousAt`.
- **Generalized well-posedness via Moore--Smith nets** (in `Papers.arxiv_2609_28289`):
  `IsOptimizingNet`, `IsGeneralizedWellPosed`,
  `isWellPosed_iff_forall_optimizingNet_tendsto`,
  `IsWellPosed.isGeneralizedWellPosed`,
  `IsGeneralizedWellPosed.nonempty_and_isCompact_solutions`,
  `isGeneralizedWellPosed_perturbSeparable_iff_isCompact_upperHemicontinuousAt`,
  `isGeneralizedWellPosed_perturbFun_iff_isCompact_upperHemicontinuousAt`.

## Source correspondence

Source file: `Generic_Supinf.tex` (`arXiv:2609.28289v1`).

- Section 3 one-variable Tykhonov well-posedness and equivalent sequence formulation (line 441):
  `IsTykhonovWellPosedMin`, `IsTykhonovWellPosedMax`, `isTykhonovWellPosedMax_iff_neg`,
  `isTykhonovWellPosedMax_iff_forall_maximizingSeq`,
  `isTykhonovWellPosedMin_iff_forall_minimizingSeq`.
- Section 3 sup-solutions, sup-well-posedness, optimizing sequences, and well-posedness of `(P)`
  (lines 450--464, 564--565): `IsSupSolution`, `IsSupWellPosed`, `IsOptimizingSeq`,
  `exists_isOptimizingSeq`, `IsWellPosed`, `isWellPosed_iff_existsUnique_solution_tendsto`,
  `IsWellPosed.isSupWellPosed`, `isWellPosed_punit_iff_isTykhonovWellPosedMax`,
  `isWellPosed_perturbSeparable_punit_iff_isTykhonovWellPosedMax`.
- Separable and general solution-mapping characterizations (`\label{equiv_separable}`, lines
  469--478):
  `isWellPosed_perturbSeparable_iff_singleton_upperHemicontinuousAt`,
  `isWellPosed_perturbFun_iff_singleton_upperHemicontinuousAt` (established without requiring closed
  fibers of $K$).
- Generalized well-posedness via optimizing nets, compactness of the solution set, reduction to
  sequences under uniqueness, and compact-valued upper hemicontinuity characterizations (line 540):
  `IsOptimizingNet`, `IsGeneralizedWellPosed`, `isWellPosed_iff_forall_optimizingNet_tendsto`,
  `IsWellPosed.isGeneralizedWellPosed`,
  `IsGeneralizedWellPosed.nonempty_and_isCompact_solutions`,
  `isGeneralizedWellPosed_perturbSeparable_iff_isCompact_upperHemicontinuousAt`,
  `isGeneralizedWellPosed_perturbFun_iff_isCompact_upperHemicontinuousAt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction

universe u v

namespace Papers.arxiv_2609_28289

/-! ### Private `EReal`, Translation, and `ULift` Net Helpers -/

section PrivateHelpers

private lemma tendsto_ereal_of_real_bounds {α : Type*} {l : Filter α} {u : α → EReal}
    {v : ℝ} {a b : α → ℝ} (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (hlo : ∀ᶠ n in l, ((v - a n : ℝ) : EReal) ≤ u n)
    (hhi : ∀ᶠ n in l, u n ≤ ((v + b n : ℝ) : EReal)) :
    Tendsto u l (𝓝 (v : EReal)) := by
  have hlo_lim : Tendsto (fun n ↦ ((v - a n : ℝ) : EReal)) l (𝓝 (v : EReal)) := by
    have hr : Tendsto (fun n ↦ v - a n) l (𝓝 v) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ha
    exact (continuous_coe_real_ereal.tendsto v).comp hr
  have hhi_lim : Tendsto (fun n ↦ ((v + b n : ℝ) : EReal)) l (𝓝 (v : EReal)) := by
    have hr : Tendsto (fun n ↦ v + b n) l (𝓝 v) := by
      simpa only [add_zero] using tendsto_const_nhds.add hb
    exact (continuous_coe_real_ereal.tendsto v).comp hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim hlo hhi

private lemma eq_of_tendsto_alternating {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {z₁ z₂ r : Z} (h : Tendsto (fun n : ℕ ↦ if n % 2 = 0 then z₁ else z₂) atTop (𝓝 r)) :
    z₁ = z₂ := by
  have heven_idx : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp only [id]; omega) tendsto_id
  have hodd_idx : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp only [id]; omega) tendsto_id
  have hz₁ : Tendsto (fun _ : ℕ ↦ z₁) atTop (𝓝 r) := by
    simpa only [Function.comp_def, Nat.mul_mod_right, ↓reduceIte] using h.comp heven_idx
  have hz₂ : Tendsto (fun _ : ℕ ↦ z₂) atTop (𝓝 r) := by
    have hmod : ∀ k : ℕ, (2 * k + 1) % 2 = 1 := fun k ↦ by omega
    simpa only [Function.comp_def, hmod, one_ne_zero, ↓reduceIte] using h.comp hodd_idx
  exact (tendsto_nhds_unique tendsto_const_nhds hz₁).trans
    (tendsto_nhds_unique tendsto_const_nhds hz₂).symm

private lemma upperHemicontinuousAt_comp_continuousAt {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {F : β → Set γ} {g : α → β} {a : α}
    (hF : UpperHemicontinuousAt F (g a)) (hg : ContinuousAt g a) :
    UpperHemicontinuousAt (fun x ↦ F (g x)) a :=
  UpperHemicontinuousAt.of_forall_isOpen fun W hW hsub ↦ hg.eventually (hF.forall_isOpen W hW hsub)

private lemma upperHemicontinuousAt_add_iff {E β : Type*} [TopologicalSpace E] [AddGroup E]
    [ContinuousAdd E] [TopologicalSpace β] (F : E → Set β) (a : E) :
    UpperHemicontinuousAt (fun v ↦ F (a + v)) 0 ↔ UpperHemicontinuousAt F a := by
  constructor
  · intro h
    have hcomp := upperHemicontinuousAt_comp_continuousAt (g := fun w ↦ -a + w)
      (a := a) (by simpa only [neg_add_cancel] using h)
      (continuous_const.add continuous_id).continuousAt
    simpa only [add_neg_cancel_left] using hcomp
  · intro h
    exact upperHemicontinuousAt_comp_continuousAt (g := fun v ↦ a + v) (a := 0)
      (by simpa only [add_zero] using h) (continuous_const.add continuous_id).continuousAt

private def uliftNatGe.{w} (a b : ULift.{w} ℕ) : Prop :=
  a.down ≥ b.down

private lemma isDirectedRel_uliftNatGe.{w} : IsDirectedRel (uliftNatGe.{w}) :=
  isDirectedRel_iff.mpr ⟨⟨ULift.up 0⟩, fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁,
    fun a b ↦ ⟨ULift.up (max a.down b.down), le_max_left _ _, le_max_right _ _⟩⟩

private lemma isNetTendsto_uliftNatGe_iff.{w} {Z : Type*} [TopologicalSpace Z]
    {u : ℕ → Z} {z₀ : Z} :
    IsNetTendsto uliftNatGe.{w} (fun d : ULift.{w} ℕ ↦ u d.down) z₀ ↔
      Tendsto u atTop (𝓝 z₀) := by
  rw [isNetTendsto_iff, Filter.tendsto_def]
  refine forall₂_congr fun U _ ↦ ?_
  rw [Filter.mem_atTop_sets]
  exact ⟨fun ⟨d₀, hd₀⟩ ↦ ⟨d₀.down, fun n hn ↦ hd₀ (ULift.up n) hn⟩,
    fun ⟨N, hN⟩ ↦ ⟨ULift.up N, fun d hd ↦ hN d.down hd⟩⟩

private lemma exists_common_tail_finset {D α : Type*} {r : D → D → Prop} (hr : IsDirectedRel r)
    (s : Finset α) (g : α → D) :
    ∃ d₁ : D, ∀ i ∈ s, r d₁ (g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨d₀⟩ := hr.nonempty
    exact ⟨d₀, by simp⟩
  | insert a s' _ ih =>
    obtain ⟨d', hd'⟩ := ih
    obtain ⟨d₁, hd₁a, hd₁d'⟩ := hr.directed (g a) d'
    refine ⟨d₁, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his'
    · exact hd₁a
    · exact hr.trans hd₁d' (hd' i his')

end PrivateHelpers

/-! ### One-Variable Tykhonov Well-Posedness -/

section TykhonovWellPosedness

variable {Z : Type*} [TopologicalSpace Z]

/-- Minimization of $\varphi : Z \to [-\infty, +\infty]$ on a topological space $Z$ is
*Tykhonov well-posed* if $\varphi$ admits a unique global minimizer $z_0 \in Z$ and every
minimizing sequence $(u_n)_{n \in \mathbb{N}}$ with $\varphi(u_n) \to \varphi(z_0)$ converges to
$z_0$ in $Z$. -/
def IsTykhonovWellPosedMin (φ : Z → EReal) : Prop :=
  ∃ z₀ : Z, (∀ z : Z, φ z₀ ≤ φ z) ∧ (∀ z : Z, (∀ z' : Z, φ z ≤ φ z') → z = z₀) ∧
    ∀ u : ℕ → Z, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ z₀)) → Tendsto u atTop (𝓝 z₀)

lemma isTykhonovWellPosedMin_def (φ : Z → EReal) :
    IsTykhonovWellPosedMin φ =
      (∃ z₀ : Z, (∀ z : Z, φ z₀ ≤ φ z) ∧ (∀ z : Z, (∀ z' : Z, φ z ≤ φ z') → z = z₀) ∧
        ∀ u : ℕ → Z, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ z₀)) → Tendsto u atTop (𝓝 z₀)) := rfl

@[simp, grind =] lemma isTykhonovWellPosedMin_iff {φ : Z → EReal} :
    IsTykhonovWellPosedMin φ ↔
      ∃ z₀ : Z, (∀ z : Z, φ z₀ ≤ φ z) ∧ (∀ z : Z, (∀ z' : Z, φ z ≤ φ z') → z = z₀) ∧
        ∀ u : ℕ → Z, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ z₀)) → Tendsto u atTop (𝓝 z₀) :=
  Iff.rfl

/-- Maximization of $\varphi : Z \to [-\infty, +\infty]$ on a topological space $Z$ is
*Tykhonov well-posed* if $\varphi$ admits a unique global maximizer $z_0 \in Z$ and every
maximizing sequence $(u_n)_{n \in \mathbb{N}}$ with $\varphi(u_n) \to \varphi(z_0)$ converges to
$z_0$ in $Z$. -/
def IsTykhonovWellPosedMax (φ : Z → EReal) : Prop :=
  ∃ z₀ : Z, (∀ z : Z, φ z ≤ φ z₀) ∧ (∀ z : Z, (∀ z' : Z, φ z' ≤ φ z) → z = z₀) ∧
    ∀ u : ℕ → Z, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ z₀)) → Tendsto u atTop (𝓝 z₀)

lemma isTykhonovWellPosedMax_def (φ : Z → EReal) :
    IsTykhonovWellPosedMax φ =
      (∃ z₀ : Z, (∀ z : Z, φ z ≤ φ z₀) ∧ (∀ z : Z, (∀ z' : Z, φ z' ≤ φ z) → z = z₀) ∧
        ∀ u : ℕ → Z, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ z₀)) → Tendsto u atTop (𝓝 z₀)) := rfl

@[simp, grind =] lemma isTykhonovWellPosedMax_iff {φ : Z → EReal} :
    IsTykhonovWellPosedMax φ ↔
      ∃ z₀ : Z, (∀ z : Z, φ z ≤ φ z₀) ∧ (∀ z : Z, (∀ z' : Z, φ z' ≤ φ z) → z = z₀) ∧
        ∀ u : ℕ → Z, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ z₀)) → Tendsto u atTop (𝓝 z₀) :=
  Iff.rfl

/-- Negation duality: maximization of $\varphi$ is Tykhonov well-posed if and only if minimization
of $-\varphi$ is Tykhonov well-posed. -/
theorem isTykhonovWellPosedMax_iff_neg {φ : Z → EReal} :
    IsTykhonovWellPosedMax φ ↔ IsTykhonovWellPosedMin (fun z ↦ -φ z) := by
  have hneg_tend {u : ℕ → Z} {z₀ : Z} :
      Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ z₀)) ↔
        Tendsto (fun n ↦ -φ (u n)) atTop (𝓝 (-φ z₀)) :=
    ⟨fun h ↦ (continuous_neg.tendsto (φ z₀)).comp h, fun h ↦ by
      simpa only [Function.comp_def, neg_neg] using (continuous_neg.tendsto (-φ z₀)).comp h⟩
  refine ⟨fun ⟨z₀, hmax, huniq, htend⟩ ↦ ⟨z₀, fun z ↦ EReal.neg_le_neg_iff.mpr (hmax z),
      fun z hz ↦ huniq z fun z' ↦ EReal.neg_le_neg_iff.mp (hz z'),
      fun u hu ↦ htend u (hneg_tend.mpr hu)⟩,
    fun ⟨z₀, hmin, huniq, htend⟩ ↦ ⟨z₀, fun z ↦ EReal.neg_le_neg_iff.mp (hmin z),
      fun z hz ↦ huniq z fun z' ↦ EReal.neg_le_neg_iff.mpr (hz z'),
      fun u hu ↦ htend u (hneg_tend.mp hu)⟩⟩

/-- Negation duality: minimization of $\varphi$ is Tykhonov well-posed if and only if maximization
of $-\varphi$ is Tykhonov well-posed. -/
theorem isTykhonovWellPosedMin_iff_neg {φ : Z → EReal} :
    IsTykhonovWellPosedMin φ ↔ IsTykhonovWellPosedMax (fun z ↦ -φ z) := by
  rw [isTykhonovWellPosedMax_iff_neg]; simp only [neg_neg]

private lemma exists_maximizingSeq_of_bddAbove_isProper {α : Type*} {φ : α → EReal}
    (hbdd : ∃ M : ℝ, ∀ z : α, φ z ≤ (M : EReal)) (hprop : IsProperEReal φ) :
    ∃ u : ℕ → α, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (⨆ z, φ z)) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨z₁, hz₁⟩ := isProperEReal_iff.mp hprop
  have hbot : ⊥ < ⨆ z, φ z := (mem_effDom_iff.mp hz₁).1.trans_le (le_iSup φ z₁)
  have htop : (⨆ z, φ z) < ⊤ := (iSup_le hM).trans_lt (EReal.coe_lt_top M)
  let S : ℝ := (⨆ z, φ z).toReal
  have hS : (S : EReal) = ⨆ z, φ z := EReal.coe_toReal htop.ne hbot.ne'
  have hex : ∀ n : ℕ, ∃ z : α, ((S - 1 / ((n : ℝ) + 1) : ℝ) : EReal) < φ z := fun n ↦ by
    refine lt_iSup_iff.mp ?_
    rw [← hS, EReal.coe_lt_coe_iff]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose u hu using hex
  refine ⟨u, ?_⟩
  rw [← hS]
  exact tendsto_ereal_of_real_bounds tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
    (Eventually.of_forall fun n ↦ (hu n).le)
    (Eventually.of_forall fun n ↦ by simpa only [add_zero, hS] using le_iSup φ (u n))

/-- On a Hausdorff space $Z$, for a proper function $\varphi : Z \to [-\infty, +\infty]$ uniformly
bounded above by a real constant, Tykhonov well-posedness of the maximization problem for $\varphi$
is equivalent to every maximizing sequence converging to some global maximizer of $\varphi$. -/
theorem isTykhonovWellPosedMax_iff_forall_maximizingSeq [T2Space Z] {φ : Z → EReal}
    (hbdd : ∃ M : ℝ, ∀ z : Z, φ z ≤ (M : EReal)) (hprop : IsProperEReal φ) :
    IsTykhonovWellPosedMax φ ↔
      ∀ u : ℕ → Z, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (⨆ z, φ z)) →
        ∃ z₀ : Z, (∀ z : Z, φ z ≤ φ z₀) ∧ Tendsto u atTop (𝓝 z₀) := by
  constructor
  · rintro ⟨z₀, hmax, -, htend⟩ u hu
    have hsup : (⨆ z, φ z) = φ z₀ := le_antisymm (iSup_le hmax) (le_iSup φ z₀)
    exact ⟨z₀, hmax, htend u (hsup ▸ hu)⟩
  · intro hall
    obtain ⟨u₀, hu₀⟩ := exists_maximizingSeq_of_bddAbove_isProper hbdd hprop
    obtain ⟨z₀, hmax₀, -⟩ := hall u₀ hu₀
    have hsup₀ : φ z₀ = ⨆ z, φ z := le_antisymm (le_iSup φ z₀) (iSup_le hmax₀)
    have huniq : ∀ z : Z, (∀ z' : Z, φ z' ≤ φ z) → z = z₀ := fun z hz ↦ by
      have hsup_z : φ z = ⨆ z', φ z' := le_antisymm (le_iSup φ z) (iSup_le hz)
      let w : ℕ → Z := fun n ↦ if n % 2 = 0 then z else z₀
      have hw_val : (fun n ↦ φ (w n)) = fun _ ↦ ⨆ z', φ z' := by
        ext n; dsimp only [w]; split_ifs <;> simp [hsup_z, hsup₀]
      obtain ⟨r, -, hr_tend⟩ := hall w (by rw [hw_val]; exact tendsto_const_nhds)
      exact eq_of_tendsto_alternating hr_tend
    refine ⟨z₀, hmax₀, huniq, fun u hu ↦ ?_⟩
    obtain ⟨z₁, hz₁_max, hu_tend⟩ := hall u (hsup₀ ▸ hu)
    rwa [huniq z₁ hz₁_max] at hu_tend

/-- On a Hausdorff space $Z$, for a proper function $\varphi : Z \to [-\infty, +\infty]$ uniformly
bounded below by a real constant, Tykhonov well-posedness of the minimization problem for $\varphi$
is equivalent to every minimizing sequence converging to some global minimizer of $\varphi$. -/
theorem isTykhonovWellPosedMin_iff_forall_minimizingSeq [T2Space Z] {φ : Z → EReal}
    (hbdd : ∃ m : ℝ, ∀ z : Z, (m : EReal) ≤ φ z) (hprop : IsProperEReal φ) :
    IsTykhonovWellPosedMin φ ↔
      ∀ u : ℕ → Z, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (⨅ z, φ z)) →
        ∃ z₀ : Z, (∀ z : Z, φ z₀ ≤ φ z) ∧ Tendsto u atTop (𝓝 z₀) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_neg : ∃ M : ℝ, ∀ z : Z, -φ z ≤ (M : EReal) :=
    ⟨-m, fun z ↦ by rw [EReal.coe_neg, EReal.neg_le_neg_iff]; exact hm z⟩
  have hprop_neg : IsProperEReal (fun z ↦ -φ z) := by
    obtain ⟨z₁, hz₁⟩ := isProperEReal_iff.mp hprop
    obtain ⟨hbot, htop⟩ := mem_effDom_iff.mp hz₁
    exact isProperEReal_iff.mpr ⟨z₁, mem_effDom_iff.mpr
      ⟨by simpa only [EReal.neg_top] using EReal.neg_lt_neg_iff.mpr htop,
        by simpa only [EReal.neg_bot] using EReal.neg_lt_neg_iff.mpr hbot⟩⟩
  rw [isTykhonovWellPosedMin_iff_neg,
    isTykhonovWellPosedMax_iff_forall_maximizingSeq hbdd_neg hprop_neg]
  have hiSup_neg : (⨆ z, -φ z) = -(⨅ z, φ z) := (EReal.negOrderIso.map_iInf φ).symm
  rw [hiSup_neg]
  refine forall_congr' fun u ↦ ?_
  have htend_iff :
      Tendsto (fun n ↦ -φ (u n)) atTop (𝓝 (-(⨅ z, φ z))) ↔
        Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (⨅ z, φ z)) :=
    ⟨fun h ↦ by
      simpa only [Function.comp_def, neg_neg] using (continuous_neg.tendsto (-(⨅ z, φ z))).comp h,
      fun h ↦ (continuous_neg.tendsto (⨅ z, φ z)).comp h⟩
  rw [htend_iff]
  exact imp_congr_right fun _ ↦ exists_congr fun z₀ ↦
    and_congr_left fun _ ↦ forall_congr' fun z ↦ EReal.neg_le_neg_iff

end TykhonovWellPosedness

/-! ### Sup-Solutions, Optimizing Sequences, and Well-Posedness of `(P)` -/

section SupAndProblemWellPosedness

/-- A point $x_0 \in X$ is a *sup-solution* (leader solution) of the constrained sup-inf problem
for $f$ and $K$ if $\inf_{y \in K(x_0)} f(x_0, y) = \sup_{x \in X} \inf_{y \in K(x)} f(x, y)$. -/
def IsSupSolution {X Y : Type*} (f : X × Y → EReal) (K : X → Set Y) (x₀ : X) : Prop :=
  infValue f K x₀ = supInfValue f K

lemma isSupSolution_def {X Y : Type*} (f : X × Y → EReal) (K : X → Set Y) (x₀ : X) :
    IsSupSolution f K x₀ = (infValue f K x₀ = supInfValue f K) := rfl

@[simp, grind =] lemma isSupSolution_iff {X Y : Type*} {f : X × Y → EReal} {K : X → Set Y}
    {x₀ : X} : IsSupSolution f K x₀ ↔ infValue f K x₀ = supInfValue f K := Iff.rfl

/-- The first coordinate of any sup-inf solution is a sup-solution. -/
lemma IsSupInfSolution.isSupSolution {X Y : Type*} {f : X × Y → EReal} {K : X → Set Y}
    {p : X × Y} (hp : IsSupInfSolution f K p) : IsSupSolution f K p.1 :=
  hp.infValue_eq_supInfValue

/-- Characterization of a sup-solution as a global maximizer of `infValue f K`. -/
lemma isSupSolution_iff_forall_infValue_le {X Y : Type*} {f : X × Y → EReal} {K : X → Set Y}
    {x₀ : X} : IsSupSolution f K x₀ ↔ ∀ x : X, infValue f K x ≤ infValue f K x₀ :=
  ⟨fun h x ↦ h ▸ infValue_le_supInfValue f K x,
    fun h ↦ le_antisymm (infValue_le_supInfValue f K x₀) (supInfValue_le_iff.mpr h)⟩

/-- The constrained sup-inf problem for $f$ and $K$ is *sup-well-posed* if maximization of the
leader value function $x \mapsto \inf_{y \in K(x)} f(x, y)$ on $X$ is Tykhonov well-posed. -/
def IsSupWellPosed {X Y : Type*} [TopologicalSpace X] (f : X × Y → EReal) (K : X → Set Y) :
    Prop := IsTykhonovWellPosedMax (infValue f K)

lemma isSupWellPosed_def {X Y : Type*} [TopologicalSpace X] (f : X × Y → EReal) (K : X → Set Y) :
    IsSupWellPosed f K = IsTykhonovWellPosedMax (infValue f K) := rfl

@[simp, grind =] lemma isSupWellPosed_iff {X Y : Type*} [TopologicalSpace X] {f : X × Y → EReal}
    {K : X → Set Y} : IsSupWellPosed f K ↔ IsTykhonovWellPosedMax (infValue f K) := Iff.rfl

/-- Every sup-well-posed problem admits a unique sup-solution. -/
theorem IsSupWellPosed.existsUnique_isSupSolution {X Y : Type*} [TopologicalSpace X]
    {f : X × Y → EReal} {K : X → Set Y} (hswp : IsSupWellPosed f K) :
    ∃! x₀ : X, IsSupSolution f K x₀ := by
  obtain ⟨x₀, hmax, huniq, -⟩ := isSupWellPosed_iff.mp hswp
  exact ⟨x₀, isSupSolution_iff_forall_infValue_le.mpr hmax,
    fun x hx ↦ huniq x (isSupSolution_iff_forall_infValue_le.mp hx)⟩

/-- A sequence $z = (x_n, y_n)_{n \in \mathbb{N}}$ in $X \times Y$ is an *optimizing sequence* for
the constrained sup-inf problem $(f, K)$ if $y_n \in K(x_n)$ for all $n \in \mathbb{N}$,
$\inf_{y \in K(x_n)} f(x_n, y) \to v_f$, and $f(x_n, y_n) \to v_f$. -/
def IsOptimizingSeq {X Y : Type*} (f : X × Y → EReal) (K : X → Set Y) (z : ℕ → X × Y) : Prop :=
  (∀ n : ℕ, (z n).2 ∈ K (z n).1) ∧
    Tendsto (fun n ↦ infValue f K (z n).1) atTop (𝓝 (supInfValue f K)) ∧
    Tendsto (fun n ↦ f (z n)) atTop (𝓝 (supInfValue f K))

lemma isOptimizingSeq_def {X Y : Type*} (f : X × Y → EReal) (K : X → Set Y) (z : ℕ → X × Y) :
    IsOptimizingSeq f K z =
      ((∀ n : ℕ, (z n).2 ∈ K (z n).1) ∧
        Tendsto (fun n ↦ infValue f K (z n).1) atTop (𝓝 (supInfValue f K)) ∧
        Tendsto (fun n ↦ f (z n)) atTop (𝓝 (supInfValue f K))) := rfl

@[simp, grind =] lemma isOptimizingSeq_iff {X Y : Type*} {f : X × Y → EReal} {K : X → Set Y}
    {z : ℕ → X × Y} :
    IsOptimizingSeq f K z ↔
      (∀ n : ℕ, (z n).2 ∈ K (z n).1) ∧
        Tendsto (fun n ↦ infValue f K (z n).1) atTop (𝓝 (supInfValue f K)) ∧
        Tendsto (fun n ↦ f (z n)) atTop (𝓝 (supInfValue f K)) := Iff.rfl

private lemma isOptimizingSeq_of_forall_isSupInfSolution {X Y : Type*} {f : X × Y → EReal}
    {K : X → Set Y} {z : ℕ → X × Y} (hz : ∀ n : ℕ, IsSupInfSolution f K (z n)) :
    IsOptimizingSeq f K z := by
  refine ⟨fun n ↦ (hz n).mem, ?_, ?_⟩
  · have heq : (fun n ↦ infValue f K (z n).1) = fun _ ↦ supInfValue f K :=
      funext fun n ↦ (hz n).infValue_eq_supInfValue
    rw [heq]; exact tendsto_const_nhds
  · have heq : (fun n ↦ f (z n)) = fun _ ↦ supInfValue f K :=
      funext fun n ↦ (hz n).apply_eq_supInfValue
    rw [heq]; exact tendsto_const_nhds

/-- Under `IsProperBoundedAboveInf f K`, the constrained sup-inf problem admits at least one
optimizing sequence. -/
theorem exists_isOptimizingSeq {X Y : Type*} {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) :
    ∃ z : ℕ → X × Y, IsOptimizingSeq f K z := by
  let v : ℝ := (supInfValue f K).toReal
  have hv : (v : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x y hyK hx_gt hy_lt using fun n : ℕ ↦
    exists_approx_supInf_points hfA1 (hε_pos n) (hε_pos n)
  refine ⟨fun n ↦ (x n, y n), fun n ↦ hyK n, ?_, ?_⟩
  · rw [← hv]
    refine tendsto_ereal_of_real_bounds hε_lim tendsto_const_nhds
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · rw [EReal.coe_sub, hv]; exact (hx_gt n).le
    · simpa only [add_zero, hv] using infValue_le_supInfValue f K (x n)
  · rw [← hv]
    refine tendsto_ereal_of_real_bounds hε_lim hε_lim
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · rw [EReal.coe_sub, hv]; exact ((hx_gt n).trans_le (infValue_le_of_mem (hyK n))).le
    · rw [EReal.coe_add, hv]
      exact (hy_lt n).le.trans (add_le_add_left (infValue_le_supInfValue f K (x n)) (ε n : EReal))

/-- The constrained sup-inf problem for $f$ and $K$ is *well-posed* if every optimizing sequence
converges in $X \times Y$ to some solution of the problem. -/
def IsWellPosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X × Y → EReal)
    (K : X → Set Y) : Prop :=
  ∀ z : ℕ → X × Y, IsOptimizingSeq f K z →
    ∃ p : X × Y, IsSupInfSolution f K p ∧ Tendsto z atTop (𝓝 p)

lemma isWellPosed_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X × Y → EReal) (K : X → Set Y) :
    IsWellPosed f K =
      (∀ z : ℕ → X × Y, IsOptimizingSeq f K z →
        ∃ p : X × Y, IsSupInfSolution f K p ∧ Tendsto z atTop (𝓝 p)) := rfl

@[simp, grind =] lemma isWellPosed_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} {K : X → Set Y} :
    IsWellPosed f K ↔
      ∀ z : ℕ → X × Y, IsOptimizingSeq f K z →
        ∃ p : X × Y, IsSupInfSolution f K p ∧ Tendsto z atTop (𝓝 p) := Iff.rfl

/-- On Hausdorff spaces $X$ and $Y$ under `IsProperBoundedAboveInf f K`, well-posedness of `(f, K)`
is equivalent to the existence of a unique sup-inf solution $p \in X \times Y$ to which every
optimizing sequence converges. -/
theorem isWellPosed_iff_existsUnique_solution_tendsto {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [T2Space Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) :
    IsWellPosed f K ↔
      ∃ p : X × Y, IsSupInfSolution f K p ∧
        (∀ q : X × Y, IsSupInfSolution f K q → q = p) ∧
        ∀ z : ℕ → X × Y, IsOptimizingSeq f K z → Tendsto z atTop (𝓝 p) := by
  constructor
  · intro hwp
    obtain ⟨z₀, hz₀⟩ := exists_isOptimizingSeq hfA1
    obtain ⟨p, hp, -⟩ := hwp z₀ hz₀
    have huniq : ∀ q : X × Y, IsSupInfSolution f K q → q = p := fun q hq ↦ by
      let w : ℕ → X × Y := fun n ↦ if n % 2 = 0 then q else p
      have hw : IsOptimizingSeq f K w := isOptimizingSeq_of_forall_isSupInfSolution fun n ↦ by
        dsimp only [w]
        split_ifs
        · exact hq
        · exact hp
      obtain ⟨r, -, hr_tend⟩ := hwp w hw
      exact eq_of_tendsto_alternating hr_tend
    refine ⟨p, hp, huniq, fun z hz ↦ ?_⟩
    obtain ⟨q, hq, hzq⟩ := hwp z hz
    rwa [huniq q hq] at hzq
  · rintro ⟨p, hp, -, htend⟩ z hz
    exact ⟨p, hp, htend z hz⟩

/-- On Hausdorff spaces $X$ and $Y$ under `IsProperBoundedAboveInf f K`, every well-posed sup-inf
problem is sup-well-posed. -/
theorem IsWellPosed.isSupWellPosed {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) (hwp : IsWellPosed f K) :
    IsSupWellPosed f K := by
  classical
  obtain ⟨hbdd, hprop⟩ := isProperBoundedAboveInf_iff.mp hfA1
  rw [isSupWellPosed_iff, isTykhonovWellPosedMax_iff_forall_maximizingSeq hbdd hprop,
    ← supInfValue_def]
  obtain ⟨p, hp, -, htend⟩ := (isWellPosed_iff_existsUnique_solution_tendsto hfA1).mp hwp
  intro u hu
  let v : ℝ := (supInfValue f K).toReal
  have hv : (v : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hy_ex : ∀ n : ℕ, ∃ y ∈ K (u n),
      ⊥ < infValue f K (u n) → f (u n, y) < infValue f K (u n) + (ε n : EReal) := fun n ↦ by
    by_cases hbot : ⊥ < infValue f K (u n)
    · let wn : ℝ := (infValue f K (u n)).toReal
      have hwn : (wn : EReal) = infValue f K (u n) :=
        EReal.coe_toReal (hfA1.infValue_lt_top (u n)).ne hbot.ne'
      have hlt : infValue f K (u n) < infValue f K (u n) + (ε n : EReal) := by
        rw [← hwn, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith [hε_pos n]
      obtain ⟨y, hyK, hy⟩ := infValue_lt_iff.mp hlt
      exact ⟨y, hyK, fun _ ↦ hy⟩
    · obtain ⟨y, hyK⟩ := hfA1.fiber_nonempty (u n)
      exact ⟨y, hyK, fun h ↦ absurd h hbot⟩
  choose y hyK hy_lt using hy_ex
  let z : ℕ → X × Y := fun n ↦ (u n, y n)
  have hz_opt : IsOptimizingSeq f K z := by
    refine ⟨fun n ↦ hyK n, hu, ?_⟩
    have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hhi_lim : Tendsto (fun n ↦ ((v + ε n : ℝ) : EReal)) atTop (𝓝 (supInfValue f K)) := by
      rw [← hv]
      have hr : Tendsto (fun n ↦ v + ε n) atTop (𝓝 v) := by
        simpa only [add_zero] using tendsto_const_nhds.add hε_lim
      exact (continuous_coe_real_ereal.tendsto v).comp hr
    have hev_bot : ∀ᶠ n in atTop, ⊥ < infValue f K (u n) :=
      hu.eventually (Ioi_mem_nhds hfA1.bot_lt_supInfValue)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hhi_lim
      (Eventually.of_forall fun n ↦ infValue_le_of_mem (hyK n)) ?_
    filter_upwards [hev_bot] with n hn_bot
    rw [EReal.coe_add, hv]
    exact (hy_lt n hn_bot).le.trans
      (add_le_add_left (infValue_le_supInfValue f K (u n)) (ε n : EReal))
  exact ⟨p.1, fun x ↦ hp.infValue_eq_supInfValue ▸ infValue_le_supInfValue f K x,
    (continuous_fst.tendsto p).comp (htend z hz_opt)⟩

/-! #### Singleton Follower Space (`PUnit`) Bridges to One-Level Optimization -/

lemma infValue_punit_univ {X : Type*} (φ : X → EReal) (x : X) :
    infValue (fun p : X × PUnit ↦ φ p.1) (fun _ ↦ Set.univ) x = φ x := by
  rw [infValue_apply]
  have himg : ((fun _ : PUnit ↦ φ x) '' (Set.univ : Set PUnit)) = {φ x} := by
    ext c; simp
  rw [himg, sInf_singleton]

@[simp] lemma supInfValue_punit_univ {X : Type*} (φ : X → EReal) :
    supInfValue (fun p : X × PUnit ↦ φ p.1) (fun _ ↦ Set.univ) = ⨆ x : X, φ x := by
  rw [supInfValue_def]; simp only [infValue_punit_univ]

lemma isSupInfSolution_punit_univ_iff {X : Type*} {φ : X → EReal} {p : X × PUnit} :
    IsSupInfSolution (fun q : X × PUnit ↦ φ q.1) (fun _ ↦ Set.univ) p ↔
      φ p.1 = ⨆ x : X, φ x := by
  simp only [isSupInfSolution_iff, mem_univ, infValue_punit_univ, supInfValue_punit_univ,
    eq_self, true_and]

lemma isProperBoundedAboveInf_punit_univ_iff {X : Type*} {φ : X → EReal} :
    IsProperBoundedAboveInf (fun p : X × PUnit ↦ φ p.1) (fun _ ↦ Set.univ) ↔
      (∃ M : ℝ, ∀ x : X, φ x ≤ (M : EReal)) ∧ IsProperEReal φ := by
  have heq : infValue (fun p : X × PUnit ↦ φ p.1) (fun _ ↦ Set.univ) = φ :=
    funext (infValue_punit_univ φ)
  rw [isProperBoundedAboveInf_iff, heq]

lemma isOptimizingSeq_punit_univ_iff {X : Type*} {φ : X → EReal} {z : ℕ → X × PUnit} :
    IsOptimizingSeq (fun p : X × PUnit ↦ φ p.1) (fun _ ↦ Set.univ) z ↔
      Tendsto (fun n ↦ φ (z n).1) atTop (𝓝 (⨆ x : X, φ x)) := by
  simp only [isOptimizingSeq_iff, mem_univ, forall_const, infValue_punit_univ,
    supInfValue_punit_univ, and_self, true_and]

/-- When the follower space is `PUnit` with unconstrained fibers `Set.univ`, well-posedness of the
sup-inf problem for $(x, \cdot) \mapsto \varphi(x)$ is equivalent to Tykhonov well-posedness of the
maximization problem for $\varphi$ on $X$. -/
theorem isWellPosed_punit_iff_isTykhonovWellPosedMax {X : Type*} [TopologicalSpace X] [T2Space X]
    {φ : X → EReal} (hbdd : ∃ M : ℝ, ∀ x : X, φ x ≤ (M : EReal)) (hprop : IsProperEReal φ) :
    IsWellPosed (fun p : X × PUnit ↦ φ p.1) (fun _ ↦ Set.univ) ↔ IsTykhonovWellPosedMax φ := by
  have hfA1 : IsProperBoundedAboveInf (fun p : X × PUnit ↦ φ p.1) (fun _ ↦ Set.univ) :=
    isProperBoundedAboveInf_punit_univ_iff.mpr ⟨hbdd, hprop⟩
  have heq_inf : infValue (fun p : X × PUnit ↦ φ p.1) (fun _ ↦ Set.univ) = φ :=
    funext (infValue_punit_univ φ)
  constructor
  · intro hwp
    have hswp := hwp.isSupWellPosed hfA1
    rwa [isSupWellPosed_iff, heq_inf] at hswp
  · intro htyk
    rw [isTykhonovWellPosedMax_iff_forall_maximizingSeq hbdd hprop] at htyk
    intro z hz
    obtain ⟨x₀, hmax₀, hx_tend⟩ := htyk (fun n ↦ (z n).1) (isOptimizingSeq_punit_univ_iff.mp hz)
    have hsup₀ : φ x₀ = ⨆ x : X, φ x := le_antisymm (le_iSup φ x₀) (iSup_le hmax₀)
    have hy_tend : Tendsto (fun n ↦ (z n).2) atTop (𝓝 PUnit.unit) := by
      have hy_eq : (fun n : ℕ ↦ (z n).2) = fun _ ↦ PUnit.unit :=
        funext fun n ↦ Subsingleton.elim _ _
      rw [hy_eq]; exact tendsto_const_nhds
    exact ⟨(x₀, PUnit.unit), isSupInfSolution_punit_univ_iff.mpr hsup₀, hx_tend.prodMk_nhds hy_tend⟩

/-- Perturbed singleton-follower bridge: for $\varphi : X \to [-\infty, +\infty]$ bounded above and
proper and any $g \in C_b(X, \mathbb{R})$, well-posedness of `perturbSeparable` on $X \times
\mathrm{PUnit}$ at $(g, 0)$ is equivalent to Tykhonov well-posedness of maximizing $\varphi + g$. -/
theorem isWellPosed_perturbSeparable_punit_iff_isTykhonovWellPosedMax {X : Type*}
    [TopologicalSpace X] [T2Space X] {φ : X → EReal}
    (hbdd : ∃ M : ℝ, ∀ x : X, φ x ≤ (M : EReal)) (hprop : IsProperEReal φ) (g : X →ᵇ ℝ) :
    IsWellPosed (perturbSeparable (fun p : X × PUnit ↦ φ p.1) g 0) (fun _ ↦ Set.univ) ↔
      IsTykhonovWellPosedMax (fun x ↦ φ x + (g x : EReal)) := by
  have hfA1 : IsProperBoundedAboveInf (fun p : X × PUnit ↦ φ p.1) (fun _ ↦ Set.univ) :=
    isProperBoundedAboveInf_punit_univ_iff.mpr ⟨hbdd, hprop⟩
  have hfA1_g := hfA1.perturbSeparable g 0
  have hobj : perturbSeparable (fun p : X × PUnit ↦ φ p.1) g 0 =
      fun p : X × PUnit ↦ φ p.1 + (g p.1 : EReal) := by
    ext p; simp
  rw [hobj] at hfA1_g ⊢
  obtain ⟨hbdd_g, hprop_g⟩ :=
    isProperBoundedAboveInf_punit_univ_iff (φ := fun x ↦ φ x + (g x : EReal)).mp hfA1_g
  exact isWellPosed_punit_iff_isTykhonovWellPosedMax hbdd_g hprop_g

end SupAndProblemWellPosedness

/-! ### Solution-Mapping Characterizations of Well-Posedness -/

section WellPosednessSolutionMapEquivalence

private lemma isOptimizingSeq_of_mem_generalSolMap_tendsto_zero {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) {u : ℕ → ((X × Y) →ᵇ ℝ)}
    (hu : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0)) {z : ℕ → X × Y}
    (hz : ∀ n : ℕ, z n ∈ generalSolMap f K (u n)) :
    IsOptimizingSeq f K z := by
  let v : ℝ := (supInfValue f K).toReal
  have hv : (v : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  let a : ℕ → ℝ := fun n ↦ 2 * ‖u n‖
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using hu.const_mul 2
  have hsol : ∀ n : ℕ, IsSupInfSolution (perturbFun f (u n)) K (z n) :=
    fun n ↦ mem_generalSolMap_iff.mp (hz n)
  refine ⟨fun n ↦ (hsol n).mem, ?_, ?_⟩
  · rw [← hv]
    refine tendsto_ereal_of_real_bounds ha_lim tendsto_const_nhds
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · have hle : supInfValue f K - (‖u n‖ : EReal) ≤ infValue f K (z n).1 + (‖u n‖ : EReal) := by
        calc
          supInfValue f K - (‖u n‖ : EReal) ≤ supInfValue (perturbFun f (u n)) K :=
            supInfValue_sub_norm_le_supInfValue_perturbFun f K (u n)
          _ = infValue (perturbFun f (u n)) K (z n).1 := (hsol n).infValue_eq_supInfValue.symm
          _ ≤ infValue f K (z n).1 + (‖u n‖ : EReal) :=
            infValue_perturbFun_le_infValue_add_norm f K (u n) (z n).1
      rw [← hv, ← EReal.coe_sub] at hle
      induction hw : infValue f K (z n).1 with
      | bot =>
        rw [hw] at hle; simp only [EReal.bot_add] at hle
        exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
      | top => exact le_top
      | coe r =>
        rw [hw, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        rw [EReal.coe_le_coe_iff]; dsimp only [a]; linarith
    · simpa only [add_zero, hv] using infValue_le_supInfValue f K (z n).1
  · rw [← hv]
    refine tendsto_ereal_of_real_bounds ha_lim ha_lim
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · have hle : supInfValue f K - (‖u n‖ : EReal) ≤ f (z n) + ((u n) (z n) : EReal) := by
        calc
          supInfValue f K - (‖u n‖ : EReal) ≤ supInfValue (perturbFun f (u n)) K :=
            supInfValue_sub_norm_le_supInfValue_perturbFun f K (u n)
          _ = perturbFun f (u n) (z n) := (hsol n).apply_eq_supInfValue.symm
          _ = f (z n) + ((u n) (z n) : EReal) := perturbFun_apply f (u n) (z n)
      rw [← hv, ← EReal.coe_sub] at hle
      induction hfz : f (z n) with
      | bot =>
        rw [hfz] at hle; simp only [EReal.bot_add] at hle
        exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
      | top => exact le_top
      | coe r =>
        rw [hfz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        rw [EReal.coe_le_coe_iff]; dsimp only [a]
        linarith [(u n).apply_le_norm (z n)]
    · have hge : f (z n) + ((u n) (z n) : EReal) ≤ supInfValue f K + (‖u n‖ : EReal) := by
        calc
          f (z n) + ((u n) (z n) : EReal) = perturbFun f (u n) (z n) :=
            (perturbFun_apply f (u n) (z n)).symm
          _ = supInfValue (perturbFun f (u n)) K := (hsol n).apply_eq_supInfValue
          _ ≤ supInfValue f K + (‖u n‖ : EReal) :=
            supInfValue_perturbFun_le_supInfValue_add_norm f K (u n)
      rw [← hv, ← EReal.coe_add] at hge
      induction hfz : f (z n) with
      | bot => exact bot_le
      | top =>
        rw [hfz, EReal.top_add_coe] at hge
        exact absurd hge (not_le_of_gt (EReal.coe_lt_top _))
      | coe r =>
        rw [hfz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hge
        rw [EReal.coe_le_coe_iff]; dsimp only [a]
        linarith [(u n).neg_norm_le_apply (z n)]

private lemma exists_counterexample_seq_of_not_upperHemicontinuousAt_generalSolMap_zero
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) (hnot : ¬ UpperHemicontinuousAt (generalSolMap f K) 0) :
    ∃ (W : Set (X × Y)) (z : ℕ → X × Y),
      IsOpen W ∧ generalSolMap f K 0 ⊆ W ∧ IsOptimizingSeq f K z ∧ ∀ n : ℕ, z n ∉ W := by
  rw [upperHemicontinuousAt_iff_forall_isOpen] at hnot
  push Not at hnot
  obtain ⟨W, hW_open, hW_sub, hW_freq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ (u : (X × Y) →ᵇ ℝ) (p : X × Y),
      ‖u‖ < 1 / ((n : ℝ) + 1) ∧ p ∈ generalSolMap f K u ∧ p ∉ W := fun n ↦ by
    obtain ⟨u, hu_not_sub, hu_ball⟩ :=
      (hW_freq.and_eventually (Metric.ball_mem_nhds 0 (by positivity :
        (0 : ℝ) < 1 / ((n : ℝ) + 1)))).exists
    rw [dist_zero_right] at hu_ball
    obtain ⟨p, hp_mem, hp_not_W⟩ := Set.not_subset.mp hu_not_sub
    exact ⟨u, p, hu_ball, hp_mem, hp_not_W⟩
  choose u z hu_norm hz_mem hz_not_W using hex
  have hu_lim : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ norm_nonneg (u n))
      (fun n ↦ (hu_norm n).le)
  exact ⟨W, z, hW_open, hW_sub,
    isOptimizingSeq_of_mem_generalSolMap_tendsto_zero hfA1 hu_lim hz_mem, hz_not_W⟩

private lemma exists_mem_separableSolMap_of_approx {X Y : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] [TopologicalSpace Y] [CompletelyRegularSpace Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f) (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) {η : ℝ} (hη : 0 < η) {q : X × Y} (hqK : q.2 ∈ K q.1)
    (hinf_gt : (((supInfValue f K).toReal - η / 2 : ℝ) : EReal) < infValue f K q.1)
    (hf_lt : f q < (((supInfValue f K).toReal + η / 2 : ℝ) : EReal)) :
    ∃ (g₀ : X →ᵇ ℝ) (h₀ : Y →ᵇ ℝ),
      ‖g₀‖ ≤ η ∧ ‖h₀‖ ≤ η ∧ q ∈ separableSolMap f K (-g₀, h₀) := by
  let v : ℝ := (supInfValue f K).toReal
  have hv : (v : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  have hx₀ : supInfValue f K - (η : EReal) < infValue f K q.1 := by
    have hlt_real : ((v - η : ℝ) : EReal) < ((v - η / 2 : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]; linarith
    rw [← hv, ← EReal.coe_sub]
    exact hlt_real.trans hinf_gt
  have hbot : ⊥ < infValue f K q.1 := (EReal.bot_lt_coe _).trans hinf_gt
  let w : ℝ := (infValue f K q.1).toReal
  have hw : (w : EReal) = infValue f K q.1 :=
    EReal.coe_toReal (hfA1.infValue_lt_top q.1).ne hbot.ne'
  have hvw : v - η / 2 < w := EReal.coe_lt_coe_iff.mp (hw.symm ▸ hinf_gt)
  have hy₀ : f (q.1, q.2) < infValue f K q.1 + (η : EReal) := by
    have hlt_real : ((v + η / 2 : ℝ) : EReal) < ((w + η : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]; linarith
    rw [Prod.mk.eta, ← hw, ← EReal.coe_add]
    exact hf_lt.trans hlt_real
  obtain ⟨g₀, h₀, -, -, -, -, hg₀_norm, hh₀_norm, hsol⟩ :=
    exists_nonneg_perturb_isSupInfSolution hfA1 hfA2 hfA3 hK_lsc hx₀ hqK hy₀
  rw [Prod.mk.eta] at hsol
  exact ⟨g₀, h₀, hg₀_norm, hh₀_norm, mem_separableSolMap_iff.mpr hsol⟩

private lemma exists_eta_separableSolMap_subset_of_upperHemicontinuousAt_zero {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X × Y → EReal} {K : X → Set Y}
    (husc : UpperHemicontinuousAt (separableSolMap f K) (0, 0)) {W : Set (X × Y)}
    (hW_open : IsOpen W) (hW_sub : separableSolMap f K (0, 0) ⊆ W) :
    ∃ η : ℝ, 0 < η ∧ ∀ (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ),
      ‖g‖ ≤ η → ‖h‖ ≤ η → separableSolMap f K (g, h) ⊆ W := by
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.eventually_nhds_iff.mp (husc.forall_isOpen W hW_open hW_sub)
  refine ⟨ε / 2, half_pos hε_pos, fun g h hg hh ↦ hε ?_⟩
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
  exact (max_le hg hh).trans_lt (half_lt_self hε_pos)

private lemma isWellPosed_imp_generalSolMap_zero {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) (hwp : IsWellPosed f K) :
    (∃ p : X × Y, generalSolMap f K 0 = {p}) ∧ UpperHemicontinuousAt (generalSolMap f K) 0 := by
  obtain ⟨p₀, hp₀, huniq, htend⟩ := (isWellPosed_iff_existsUnique_solution_tendsto hfA1).mp hwp
  have hsol_zero : generalSolMap f K 0 = {p₀} := by
    rw [generalSolMap_zero]
    ext q; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hp₀⟩
  refine ⟨⟨p₀, hsol_zero⟩, ?_⟩
  by_contra hnot
  obtain ⟨W, z, hW_open, hW_sub, hz_opt, hz_not_W⟩ :=
    exists_counterexample_seq_of_not_upperHemicontinuousAt_generalSolMap_zero hfA1 hnot
  have hp₀W : p₀ ∈ W := hW_sub (by rw [hsol_zero]; exact mem_singleton p₀)
  obtain ⟨n, hn⟩ := ((htend z hz_opt).eventually (hW_open.mem_nhds hp₀W)).exists
  exact hz_not_W n hn

private lemma generalSolMap_zero_imp_separableSolMap_zero {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X × Y → EReal} {K : X → Set Y}
    (hgen : UpperHemicontinuousAt (generalSolMap f K) 0) :
    UpperHemicontinuousAt (separableSolMap f K) (0, 0) := by
  have heq : separableSolMap f K = fun gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ) ↦
      generalSolMap f K (separablePerturb gh.1 gh.2) :=
    funext fun gh ↦ separableSolMap_eq_generalSolMap f K gh.1 gh.2
  rw [heq]
  exact upperHemicontinuousAt_comp_continuousAt (a := (0, 0))
    (by simpa only [separablePerturb_zero] using hgen)
    continuous_separablePerturb.continuousAt

private lemma separableSolMap_zero_imp_isWellPosed {X Y : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] [TopologicalSpace Y] [CompletelyRegularSpace Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f) (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) {p₀ : X × Y}
    (hsingle : separableSolMap f K (0, 0) = {p₀})
    (husc : UpperHemicontinuousAt (separableSolMap f K) (0, 0)) :
    IsWellPosed f K := by
  have hp₀ : IsSupInfSolution f K p₀ := by
    have hmem : p₀ ∈ separableSolMap f K (0, 0) := by rw [hsingle]; exact mem_singleton p₀
    rwa [separableSolMap_zero] at hmem
  intro z hz
  obtain ⟨hzK, hinf_tend, hf_tend⟩ := isOptimizingSeq_iff.mp hz
  refine ⟨p₀, hp₀, tendsto_nhds.mpr fun W hW_open hp₀W ↦ ?_⟩
  have hW_sub : separableSolMap f K (0, 0) ⊆ W := by
    rw [hsingle, singleton_subset_iff]; exact hp₀W
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    exists_eta_separableSolMap_subset_of_upperHemicontinuousAt_zero husc hW_open hW_sub
  let v : ℝ := (supInfValue f K).toReal
  have hv : (v : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  have hIoo_nhds :
      Set.Ioo (((v - η / 2 : ℝ) : EReal)) (((v + η / 2 : ℝ) : EReal)) ∈ 𝓝 (supInfValue f K) := by
    rw [← hv]
    refine Ioo_mem_nhds ?_ ?_ <;> (rw [EReal.coe_lt_coe_iff]; linarith)
  filter_upwards [hinf_tend.eventually hIoo_nhds, hf_tend.eventually hIoo_nhds] with n hinf_n hf_n
  obtain ⟨g₀, h₀, hg₀, hh₀, hmem⟩ :=
    exists_mem_separableSolMap_of_approx hfA1 hfA2 hfA3 hK_lsc hη_pos (hzK n) hinf_n.1 hf_n.2
  exact hη_sub (-g₀) h₀ (by simpa only [norm_neg] using hg₀) hh₀ hmem

/-- **Separable solution-mapping characterization of well-posedness**: on $T_{3.5}$ spaces $X$ and
$Y$, suppose $f : X \times Y \to [-\infty, +\infty]$ and $K : X \rightrightarrows Y$ satisfy
`IsProperBoundedAboveInf f K`, `UpperSemicontinuous f`, slicewise lower semicontinuity of
$y \mapsto f(x, y)$, and `LowerHemicontinuous K`. Then for every $(g, h) \in C_b(X, \mathbb{R})
\times C_b(Y, \mathbb{R})$, the sup-inf problem for $f + g + h$ is well-posed if and only if
`separableSolMap f K` is singleton-valued and upper hemicontinuous at $(g, h)$. -/
theorem isWellPosed_perturbSeparable_iff_singleton_upperHemicontinuousAt
    {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f) (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    IsWellPosed (perturbSeparable f g h) K ↔
      (∃ p : X × Y, separableSolMap f K (g, h) = {p}) ∧
        UpperHemicontinuousAt (separableSolMap f K) (g, h) := by
  let f' := perturbSeparable f g h
  have hfA1' := hfA1.perturbSeparable g h
  have hfA2' := upperSemicontinuous_perturbSeparable hfA2 g h
  have hfA3' := lowerSemicontinuous_snd_perturbSeparable hfA3 g h
  have hfun_eq : separableSolMap f' K = fun v : (X →ᵇ ℝ) × (Y →ᵇ ℝ) ↦
      separableSolMap f K ((g, h) + v) :=
    funext fun v ↦ (separableSolMap_add f K g v.1 h v.2).symm
  have hval_eq : separableSolMap f' K (0, 0) = separableSolMap f K (g, h) := by
    simpa only [Prod.mk_add_mk, add_zero] using congr_fun hfun_eq (0, 0)
  have husc_iff : UpperHemicontinuousAt (separableSolMap f' K) (0, 0) ↔
      UpperHemicontinuousAt (separableSolMap f K) (g, h) := by
    change UpperHemicontinuousAt (separableSolMap f' K) (0 : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) ↔ _
    rw [hfun_eq, upperHemicontinuousAt_add_iff]
  constructor
  · intro hwp
    obtain ⟨⟨p₀, hp₀_gen⟩, husc_gen⟩ := isWellPosed_imp_generalSolMap_zero hfA1' hwp
    have hp₀_sep : separableSolMap f' K (0, 0) = {p₀} := by
      rwa [separableSolMap_eq_generalSolMap, separablePerturb_zero]
    exact ⟨⟨p₀, hval_eq ▸ hp₀_sep⟩,
      husc_iff.mp (generalSolMap_zero_imp_separableSolMap_zero husc_gen)⟩
  · rintro ⟨⟨p₀, hp₀⟩, husc⟩
    exact separableSolMap_zero_imp_isWellPosed hfA1' hfA2' hfA3' hK_lsc
      (hval_eq.symm ▸ hp₀) (husc_iff.mpr husc)

/-- **General solution-mapping characterization of well-posedness**: on $T_{3.5}$ spaces $X$ and
$Y$, suppose $f : X \times Y \to [-\infty, +\infty]$ and $K : X \rightrightarrows Y$ satisfy
`IsProperBoundedAboveInf f K`, `UpperSemicontinuous f`, slicewise lower semicontinuity of
$y \mapsto f(x, y)$, and `LowerHemicontinuous K`. Then for every $u \in C_b(X \times Y,
\mathbb{R})$, the sup-inf problem for $f + u$ is well-posed if and only if `generalSolMap f K` is
singleton-valued and upper hemicontinuous at $u$. -/
theorem isWellPosed_perturbFun_iff_singleton_upperHemicontinuousAt
    {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f) (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) (u : (X × Y) →ᵇ ℝ) :
    IsWellPosed (perturbFun f u) K ↔
      (∃ p : X × Y, generalSolMap f K u = {p}) ∧
        UpperHemicontinuousAt (generalSolMap f K) u := by
  let f' := perturbFun f u
  have hfA1' := hfA1.perturbFun u
  have hfA2' := upperSemicontinuous_perturbFun hfA2 u
  have hfA3' := lowerSemicontinuous_snd_perturbFun hfA3 u
  have hfun_eq : generalSolMap f' K = fun v : (X × Y) →ᵇ ℝ ↦ generalSolMap f K (u + v) :=
    funext fun v ↦ (generalSolMap_add f K u v).symm
  have hval_eq : generalSolMap f' K 0 = generalSolMap f K u := by
    simpa only [add_zero] using congr_fun hfun_eq 0
  have husc_iff : UpperHemicontinuousAt (generalSolMap f' K) 0 ↔
      UpperHemicontinuousAt (generalSolMap f K) u := by
    rw [hfun_eq, upperHemicontinuousAt_add_iff]
  constructor
  · intro hwp
    obtain ⟨⟨p₀, hp₀⟩, husc⟩ := isWellPosed_imp_generalSolMap_zero hfA1' hwp
    exact ⟨⟨p₀, hval_eq ▸ hp₀⟩, husc_iff.mp husc⟩
  · rintro ⟨⟨p₀, hp₀⟩, husc⟩
    have hp₀_sep : separableSolMap f' K (0, 0) = {p₀} := by
      rw [separableSolMap_eq_generalSolMap, separablePerturb_zero, hval_eq, hp₀]
    exact separableSolMap_zero_imp_isWellPosed hfA1' hfA2' hfA3' hK_lsc hp₀_sep
      (generalSolMap_zero_imp_separableSolMap_zero (husc_iff.mpr husc))

end WellPosednessSolutionMapEquivalence

/-! ### Generalized Well-Posedness via Moore--Smith Nets and Kelley Subnets -/

section GeneralizedWellPosedness

/-- A Moore--Smith net $z : D \to X \times Y$ indexed by $(D, r)$ is an *optimizing net* for the
constrained sup-inf problem $(f, K)$ if $r$ is a directed relation, $z_d.2 \in K(z_d.1)$ for all
$d \in D$, and both $\inf_{y \in K(z_d.1)} f(z_d.1, y)$ and $f(z_d)$ converge along $r$ to $v_f$. -/
def IsOptimizingNet {X : Type u} {Y : Type v} (f : X × Y → EReal) (K : X → Set Y)
    {D : Type (max u v)} (r : D → D → Prop) (z : D → X × Y) : Prop :=
  IsDirectedRel r ∧ (∀ d : D, (z d).2 ∈ K (z d).1) ∧
    IsNetTendsto r (fun d ↦ infValue f K (z d).1) (supInfValue f K) ∧
    IsNetTendsto r (fun d ↦ f (z d)) (supInfValue f K)

lemma isOptimizingNet_def {X : Type u} {Y : Type v} (f : X × Y → EReal) (K : X → Set Y)
    {D : Type (max u v)} (r : D → D → Prop) (z : D → X × Y) :
    IsOptimizingNet f K r z =
      (IsDirectedRel r ∧ (∀ d : D, (z d).2 ∈ K (z d).1) ∧
        IsNetTendsto r (fun d ↦ infValue f K (z d).1) (supInfValue f K) ∧
        IsNetTendsto r (fun d ↦ f (z d)) (supInfValue f K)) := rfl

@[simp, grind =] lemma isOptimizingNet_iff {X : Type u} {Y : Type v} {f : X × Y → EReal}
    {K : X → Set Y} {D : Type (max u v)} {r : D → D → Prop} {z : D → X × Y} :
    IsOptimizingNet f K r z ↔
      IsDirectedRel r ∧ (∀ d : D, (z d).2 ∈ K (z d).1) ∧
        IsNetTendsto r (fun d ↦ infValue f K (z d).1) (supInfValue f K) ∧
        IsNetTendsto r (fun d ↦ f (z d)) (supInfValue f K) := Iff.rfl

private lemma isOptimizingNet_uliftNatGe_of_isOptimizingSeq {X : Type u} {Y : Type v}
    {f : X × Y → EReal} {K : X → Set Y} {z : ℕ → X × Y} (hz : IsOptimizingSeq f K z) :
    IsOptimizingNet f K uliftNatGe.{max u v} (fun d : ULift.{max u v} ℕ ↦ z d.down) := by
  obtain ⟨hzK, hinf, hf⟩ := isOptimizingSeq_iff.mp hz
  exact ⟨isDirectedRel_uliftNatGe, fun d ↦ hzK d.down,
    isNetTendsto_uliftNatGe_iff.mpr hinf, isNetTendsto_uliftNatGe_iff.mpr hf⟩

/-- The constrained sup-inf problem $(f, K)$ on $X \times Y$ is *generalized well-posed* if every
optimizing Moore--Smith net indexed in `Type (max u v)` admits a Kelley subnet indexed in
`Type (max u v)` converging in $X \times Y$ to some sup-inf solution. -/
def IsGeneralizedWellPosed {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X × Y → EReal) (K : X → Set Y) : Prop :=
  ∀ (D : Type (max u v)) (r : D → D → Prop) (z : D → X × Y),
    IsOptimizingNet f K r z →
      ∃ (B : Type (max u v)) (rB : B → B → Prop) (w : B → X × Y) (p : X × Y),
        IsKelleySubnet rB w r z ∧ IsSupInfSolution f K p ∧ IsNetTendsto rB w p

lemma isGeneralizedWellPosed_def {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X × Y → EReal) (K : X → Set Y) :
    IsGeneralizedWellPosed f K =
      (∀ (D : Type (max u v)) (r : D → D → Prop) (z : D → X × Y),
        IsOptimizingNet f K r z →
          ∃ (B : Type (max u v)) (rB : B → B → Prop) (w : B → X × Y) (p : X × Y),
            IsKelleySubnet rB w r z ∧ IsSupInfSolution f K p ∧ IsNetTendsto rB w p) := rfl

@[simp, grind =] lemma isGeneralizedWellPosed_iff {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X × Y → EReal} {K : X → Set Y} :
    IsGeneralizedWellPosed f K ↔
      ∀ (D : Type (max u v)) (r : D → D → Prop) (z : D → X × Y),
        IsOptimizingNet f K r z →
          ∃ (B : Type (max u v)) (rB : B → B → Prop) (w : B → X × Y) (p : X × Y),
            IsKelleySubnet rB w r z ∧ IsSupInfSolution f K p ∧ IsNetTendsto rB w p := Iff.rfl

/-- On Hausdorff spaces $X$ and $Y$ under `IsProperBoundedAboveInf f K`, sequential well-posedness
of $(f, K)$ is equivalent to every optimizing Moore--Smith net converging directly to some sup-inf
solution. -/
theorem isWellPosed_iff_forall_optimizingNet_tendsto {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K) :
    IsWellPosed f K ↔
      ∀ (D : Type (max u v)) (r : D → D → Prop) (z : D → X × Y),
        IsOptimizingNet f K r z → ∃ p : X × Y, IsSupInfSolution f K p ∧ IsNetTendsto r z p := by
  constructor
  · intro hwp D r z hz
    obtain ⟨p, hp, -, htend⟩ := (isWellPosed_iff_existsUnique_solution_tendsto hfA1).mp hwp
    obtain ⟨hr, hzK, hinf_tend, hf_tend⟩ := isOptimizingNet_iff.mp hz
    refine ⟨p, hp, ?_⟩
    by_contra hnot
    rw [isNetTendsto_iff] at hnot
    push Not at hnot
    obtain ⟨U, hU_nhds, hU_freq⟩ := hnot
    let v : ℝ := (supInfValue f K).toReal
    have hv : (v : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hex : ∀ n : ℕ, ∃ d : D, z d ∉ U ∧
        infValue f K (z d).1 ∈ Set.Ioo (((v - ε n : ℝ) : EReal)) (((v + ε n : ℝ) : EReal)) ∧
        f (z d) ∈ Set.Ioo (((v - ε n : ℝ) : EReal)) (((v + ε n : ℝ) : EReal)) := fun n ↦ by
      have hIoo :
          Set.Ioo (((v - ε n : ℝ) : EReal)) (((v + ε n : ℝ) : EReal)) ∈ 𝓝 (supInfValue f K) := by
        rw [← hv]
        have hpos : 0 < ε n := by positivity
        refine Ioo_mem_nhds ?_ ?_ <;> (rw [EReal.coe_lt_coe_iff]; linarith)
      obtain ⟨d₁, hd₁⟩ := isNetTendsto_iff.mp hinf_tend _ hIoo
      obtain ⟨d₂, hd₂⟩ := isNetTendsto_iff.mp hf_tend _ hIoo
      obtain ⟨d₀, hd₀₁, hd₀₂⟩ := hr.directed d₁ d₂
      obtain ⟨d, hdd₀, hzd_not_U⟩ := hU_freq d₀
      exact ⟨d, hzd_not_U, hd₁ d (hr.trans hdd₀ hd₀₁), hd₂ d (hr.trans hdd₀ hd₀₂)⟩
    choose idx hnotU hinf_mem hf_mem using hex
    have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hopt_seq : IsOptimizingSeq f K (fun n ↦ z (idx n)) := by
      refine ⟨fun n ↦ hzK (idx n), ?_, ?_⟩
      · rw [← hv]
        exact tendsto_ereal_of_real_bounds hε_lim hε_lim
          (Eventually.of_forall fun n ↦ (hinf_mem n).1.le)
          (Eventually.of_forall fun n ↦ (hinf_mem n).2.le)
      · rw [← hv]
        exact tendsto_ereal_of_real_bounds hε_lim hε_lim
          (Eventually.of_forall fun n ↦ (hf_mem n).1.le)
          (Eventually.of_forall fun n ↦ (hf_mem n).2.le)
    obtain ⟨n, hn⟩ := ((htend _ hopt_seq).eventually hU_nhds).exists
    exact hnotU n hn
  · intro hnet z hz
    obtain ⟨p, hp, hp_tend⟩ := hnet (ULift.{max u v} ℕ) uliftNatGe
      (fun d ↦ z d.down) (isOptimizingNet_uliftNatGe_of_isOptimizingSeq hz)
    exact ⟨p, hp, isNetTendsto_uliftNatGe_iff.mp hp_tend⟩

/-- On Hausdorff spaces $X$ and $Y$ under `IsProperBoundedAboveInf f K`, every well-posed sup-inf
problem is generalized well-posed. -/
theorem IsWellPosed.isGeneralizedWellPosed {X : Type u} {Y : Type v} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [T2Space Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) (hwp : IsWellPosed f K) :
    IsGeneralizedWellPosed f K := by
  intro D r z hz
  obtain ⟨p, hp, hp_tend⟩ :=
    (isWellPosed_iff_forall_optimizingNet_tendsto hfA1).mp hwp D r z hz
  have hr : IsDirectedRel r := (isOptimizingNet_iff.mp hz).1
  exact ⟨D, r, z, p, isKelleySubnet_iff.mpr ⟨hr, id, fun _ ↦ rfl, IsKelleySubnetMap.id hr⟩,
    hp, hp_tend⟩

/-- Under `IsProperBoundedAboveInf f K`, if $(f, K)$ is generalized well-posed, then its solution
set $\{p \in X \times Y \mid \mathrm{IsSupInfSolution}\,f\,K\,p\}$ is nonempty and compact. -/
theorem IsGeneralizedWellPosed.nonempty_and_isCompact_solutions {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) (hgwp : IsGeneralizedWellPosed f K) :
    {p : X × Y | IsSupInfSolution f K p}.Nonempty ∧
      IsCompact {p : X × Y | IsSupInfSolution f K p} := by
  let S : Set (X × Y) := {p : X × Y | IsSupInfSolution f K p}
  have hne : S.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := exists_isOptimizingSeq hfA1
    obtain ⟨_, _, _, p, -, hp, -⟩ := hgwp (ULift.{max u v} ℕ) uliftNatGe
      (fun d ↦ z₀ d.down) (isOptimizingNet_uliftNatGe_of_isOptimizingSeq hz₀)
    exact ⟨p, hp⟩
  refine ⟨hne, isCompact_iff_compactSpace.mpr ?_⟩
  rw [compactSpace_iff_forall_net_exists_kelleySubnet_tendsto ↥S]
  intro D r x hr
  have : Nonempty D := hr.nonempty
  let z : D → X × Y := fun d ↦ (x d).1
  have hz_opt : IsOptimizingNet f K r z := by
    refine ⟨hr, fun d ↦ (x d).2.mem, ?_, ?_⟩
    · have heq : (fun d : D ↦ infValue f K (z d).1) = fun _ ↦ supInfValue f K :=
        funext fun d ↦ (x d).2.infValue_eq_supInfValue
      rw [heq]; exact isNetTendsto_const (supInfValue f K)
    · have heq : (fun d : D ↦ f (z d)) = fun _ ↦ supInfValue f K :=
        funext fun d ↦ (x d).2.apply_eq_supInfValue
      rw [heq]; exact isNetTendsto_const (supInfValue f K)
  obtain ⟨B, rB, w, p, hsub, hp_sol, hw_tend⟩ := hgwp D r z hz_opt
  obtain ⟨hrB, φ, hwφ, hφ⟩ := isKelleySubnet_iff.mp hsub
  let y : B → ↥S := fun b ↦ x (φ b)
  let a : ↥S := ⟨p, hp_sol⟩
  refine ⟨B, rB, y, a, isKelleySubnet_iff.mpr ⟨hrB, φ, fun _ ↦ rfl, hφ⟩, ?_⟩
  rw [isNetTendsto_iff]
  intro U hU
  rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨V, hV_nhds, hV_sub⟩ := hU
  obtain ⟨b₀, hb₀⟩ := isNetTendsto_iff.mp hw_tend V hV_nhds
  refine ⟨b₀, fun b hb ↦ hV_sub ?_⟩
  have hw_eq : w b = (x (φ b)).1 := hwφ b
  change (x (φ b)).1 ∈ V
  rw [← hw_eq]
  exact hb₀ b hb

private lemma isGeneralizedWellPosed_imp_generalSolMap_zero {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K) (hgwp : IsGeneralizedWellPosed f K) :
    (generalSolMap f K 0).Nonempty ∧ IsCompact (generalSolMap f K 0) ∧
      UpperHemicontinuousAt (generalSolMap f K) 0 := by
  obtain ⟨hne, hcomp⟩ := hgwp.nonempty_and_isCompact_solutions hfA1
  rw [← generalSolMap_zero] at hne hcomp
  refine ⟨hne, hcomp, ?_⟩
  by_contra hnot
  obtain ⟨W, z, hW_open, hW_sub, hz_opt, hz_not_W⟩ :=
    exists_counterexample_seq_of_not_upperHemicontinuousAt_generalSolMap_zero hfA1 hnot
  obtain ⟨B, rB, w, p, hsub, hp_sol, hw_tend⟩ := hgwp (ULift.{max u v} ℕ) uliftNatGe
    (fun d ↦ z d.down) (isOptimizingNet_uliftNatGe_of_isOptimizingSeq hz_opt)
  obtain ⟨hrB, φ, hwφ, -⟩ := isKelleySubnet_iff.mp hsub
  have hpW : p ∈ W := hW_sub (by rw [generalSolMap_zero]; exact hp_sol)
  obtain ⟨b₀, hb₀⟩ := isNetTendsto_iff.mp hw_tend W (hW_open.mem_nhds hpW)
  obtain ⟨b₁, hb₁, -⟩ := hrB.directed b₀ b₀
  have hmemW : w b₁ ∈ W := hb₀ b₁ hb₁
  rw [hwφ b₁] at hmemW
  exact hz_not_W (φ b₁).down hmemW

private lemma separableSolMap_zero_imp_isGeneralizedWellPosed {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompletelyRegularSpace X] [TopologicalSpace Y] [CompletelyRegularSpace Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f) (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) (hcomp : IsCompact (separableSolMap f K (0, 0)))
    (husc : UpperHemicontinuousAt (separableSolMap f K) (0, 0)) :
    IsGeneralizedWellPosed f K := by
  let C : Set (X × Y) := separableSolMap f K (0, 0)
  intro D r z hz
  obtain ⟨hr, hzK, hinf_tend, hf_tend⟩ := isOptimizingNet_iff.mp hz
  suffices hex_cl : ∃ p ∈ C, IsNetClusterPt r z p by
    obtain ⟨p, hpC, hp_cl⟩ := hex_cl
    have hp_sol : IsSupInfSolution f K p := by
      change p ∈ separableSolMap f K (0, 0) at hpC
      rwa [separableSolMap_zero] at hpC
    obtain ⟨B, rB, w, hsub, hw_tend⟩ :=
      (isNetClusterPt_iff_exists_kelleySubnet_tendsto hr).mp hp_cl
    exact ⟨B, rB, w, p, hsub, hp_sol, hw_tend⟩
  by_contra hno_cl
  push Not at hno_cl
  have hex_open : ∀ p : ↥C, ∃ (U : Set (X × Y)) (d₀ : D),
      IsOpen U ∧ p.1 ∈ U ∧ ∀ d : D, r d d₀ → z d ∉ U := fun p ↦ by
    have hnot := hno_cl p.1 p.2
    rw [isNetClusterPt_iff] at hnot
    push Not at hnot
    obtain ⟨V, hV_nhds, d₀, hd₀⟩ := hnot
    obtain ⟨U, hUV, hU_open, hpU⟩ := mem_nhds_iff.mp hV_nhds
    exact ⟨U, d₀, hU_open, hpU, fun d hd hzdU ↦ hd₀ d hd (hUV hzdU)⟩
  choose U d₀ hU_open hpU hd₀_out using hex_open
  have hcov : C ⊆ ⋃ p : ↥C, U p := fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hpU ⟨q, hq⟩⟩
  obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover U hU_open hcov
  let W : Set (X × Y) := ⋃ p ∈ s, U p
  have hW_open : IsOpen W := isOpen_biUnion fun p _ ↦ hU_open p
  obtain ⟨d₁, hd₁⟩ := exists_common_tail_finset hr s d₀
  have hd₁_out : ∀ d : D, r d d₁ → z d ∉ W := fun d hd hzdW ↦ by
    obtain ⟨p, hps, hzdU⟩ := Set.mem_iUnion₂.mp hzdW
    exact hd₀_out p d (hr.trans hd (hd₁ p hps)) hzdU
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    exists_eta_separableSolMap_subset_of_upperHemicontinuousAt_zero husc hW_open hs_cov
  let v : ℝ := (supInfValue f K).toReal
  have hv : (v : EReal) = supInfValue f K := hfA1.coe_toReal_supInfValue
  have hIoo_nhds :
      Set.Ioo (((v - η / 2 : ℝ) : EReal)) (((v + η / 2 : ℝ) : EReal)) ∈ 𝓝 (supInfValue f K) := by
    rw [← hv]
    refine Ioo_mem_nhds ?_ ?_ <;> (rw [EReal.coe_lt_coe_iff]; linarith)
  obtain ⟨d₂, hd₂⟩ := isNetTendsto_iff.mp hinf_tend _ hIoo_nhds
  obtain ⟨d₃, hd₃⟩ := isNetTendsto_iff.mp hf_tend _ hIoo_nhds
  obtain ⟨d₂₃, hd₂₃₂, hd₂₃₃⟩ := hr.directed d₂ d₃
  obtain ⟨d, hdd₁, hdd₂₃⟩ := hr.directed d₁ d₂₃
  obtain ⟨g₀, h₀, hg₀, hh₀, hmem⟩ := exists_mem_separableSolMap_of_approx hfA1 hfA2 hfA3 hK_lsc
    hη_pos (hzK d) (hd₂ d (hr.trans hdd₂₃ hd₂₃₂)).1 (hd₃ d (hr.trans hdd₂₃ hd₂₃₃)).2
  exact hd₁_out d hdd₁ (hη_sub (-g₀) h₀ (by simpa only [norm_neg] using hg₀) hh₀ hmem)

/-- **Separable solution-mapping characterization of generalized well-posedness**: on $T_{3.5}$
spaces $X$ and $Y$, suppose $f : X \times Y \to [-\infty, +\infty]$ and $K : X \rightrightarrows Y$
satisfy `IsProperBoundedAboveInf f K`, `UpperSemicontinuous f`, slicewise lower semicontinuity of
$y \mapsto f(x, y)$, and `LowerHemicontinuous K`. Then for every $(g, h) \in C_b(X, \mathbb{R})
\times C_b(Y, \mathbb{R})$, the sup-inf problem for $f + g + h$ is generalized well-posed if and
only if `separableSolMap f K (g, h)` is nonempty and compact and `separableSolMap f K` is upper
hemicontinuous at $(g, h)$. -/
theorem isGeneralizedWellPosed_perturbSeparable_iff_isCompact_upperHemicontinuousAt
    {X : Type u} {Y : Type v} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f) (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) (g : X →ᵇ ℝ) (h : Y →ᵇ ℝ) :
    IsGeneralizedWellPosed (perturbSeparable f g h) K ↔
      (separableSolMap f K (g, h)).Nonempty ∧ IsCompact (separableSolMap f K (g, h)) ∧
        UpperHemicontinuousAt (separableSolMap f K) (g, h) := by
  let f' := perturbSeparable f g h
  have hfA1' := hfA1.perturbSeparable g h
  have hfA2' := upperSemicontinuous_perturbSeparable hfA2 g h
  have hfA3' := lowerSemicontinuous_snd_perturbSeparable hfA3 g h
  have hfun_eq : separableSolMap f' K = fun v : (X →ᵇ ℝ) × (Y →ᵇ ℝ) ↦
      separableSolMap f K ((g, h) + v) :=
    funext fun v ↦ (separableSolMap_add f K g v.1 h v.2).symm
  have hval_eq : separableSolMap f' K (0, 0) = separableSolMap f K (g, h) := by
    simpa only [Prod.mk_add_mk, add_zero] using congr_fun hfun_eq (0, 0)
  have husc_iff : UpperHemicontinuousAt (separableSolMap f' K) (0, 0) ↔
      UpperHemicontinuousAt (separableSolMap f K) (g, h) := by
    change UpperHemicontinuousAt (separableSolMap f' K) (0 : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) ↔ _
    rw [hfun_eq, upperHemicontinuousAt_add_iff]
  have hzero_gen : separableSolMap f' K (0, 0) = generalSolMap f' K 0 := by
    rw [separableSolMap_eq_generalSolMap, separablePerturb_zero]
  constructor
  · intro hgwp
    obtain ⟨hne, hcomp, husc_gen⟩ := isGeneralizedWellPosed_imp_generalSolMap_zero hfA1' hgwp
    rw [← hzero_gen, hval_eq] at hne hcomp
    exact ⟨hne, hcomp, husc_iff.mp (generalSolMap_zero_imp_separableSolMap_zero husc_gen)⟩
  · rintro ⟨-, hcomp, husc⟩
    exact separableSolMap_zero_imp_isGeneralizedWellPosed hfA1' hfA2' hfA3' hK_lsc
      (hval_eq.symm ▸ hcomp) (husc_iff.mpr husc)

/-- **General solution-mapping characterization of generalized well-posedness**: on $T_{3.5}$
spaces $X$ and $Y$, suppose $f : X \times Y \to [-\infty, +\infty]$ and $K : X \rightrightarrows Y$
satisfy `IsProperBoundedAboveInf f K`, `UpperSemicontinuous f`, slicewise lower semicontinuity of
$y \mapsto f(x, y)$, and `LowerHemicontinuous K`. Then for every $u \in C_b(X \times Y,
\mathbb{R})$, the sup-inf problem for $f + u$ is generalized well-posed if and only if
`generalSolMap f K u` is nonempty and compact and `generalSolMap f K` is upper hemicontinuous at
$u$. -/
theorem isGeneralizedWellPosed_perturbFun_iff_isCompact_upperHemicontinuousAt
    {X : Type u} {Y : Type v} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} {K : X → Set Y} (hfA1 : IsProperBoundedAboveInf f K)
    (hfA2 : UpperSemicontinuous f) (hfA3 : ∀ x : X, LowerSemicontinuous fun y ↦ f (x, y))
    (hK_lsc : LowerHemicontinuous K) (u : (X × Y) →ᵇ ℝ) :
    IsGeneralizedWellPosed (perturbFun f u) K ↔
      (generalSolMap f K u).Nonempty ∧ IsCompact (generalSolMap f K u) ∧
        UpperHemicontinuousAt (generalSolMap f K) u := by
  let f' := perturbFun f u
  have hfA1' := hfA1.perturbFun u
  have hfA2' := upperSemicontinuous_perturbFun hfA2 u
  have hfA3' := lowerSemicontinuous_snd_perturbFun hfA3 u
  have hfun_eq : generalSolMap f' K = fun v : (X × Y) →ᵇ ℝ ↦ generalSolMap f K (u + v) :=
    funext fun v ↦ (generalSolMap_add f K u v).symm
  have hval_eq : generalSolMap f' K 0 = generalSolMap f K u := by
    simpa only [add_zero] using congr_fun hfun_eq 0
  have husc_iff : UpperHemicontinuousAt (generalSolMap f' K) 0 ↔
      UpperHemicontinuousAt (generalSolMap f K) u := by
    rw [hfun_eq, upperHemicontinuousAt_add_iff]
  constructor
  · intro hgwp
    obtain ⟨hne, hcomp, husc⟩ := isGeneralizedWellPosed_imp_generalSolMap_zero hfA1' hgwp
    rw [hval_eq] at hne hcomp
    exact ⟨hne, hcomp, husc_iff.mp husc⟩
  · rintro ⟨-, hcomp, husc⟩
    have hcomp_sep : IsCompact (separableSolMap f' K (0, 0)) := by
      rwa [separableSolMap_eq_generalSolMap, separablePerturb_zero, hval_eq]
    exact separableSolMap_zero_imp_isGeneralizedWellPosed hfA1' hfA2' hfA3' hK_lsc hcomp_sep
      (generalSolMap_zero_imp_separableSolMap_zero (husc_iff.mpr husc))

end GeneralizedWellPosedness

end Papers.arxiv_2609_28289
