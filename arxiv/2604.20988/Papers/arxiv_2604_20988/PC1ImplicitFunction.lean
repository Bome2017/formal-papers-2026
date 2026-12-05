module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.Basic
public import PaperLib.Analysis.BrouwerDegree.Basic
import Papers.arxiv_2604_20988.PiecewiseSmooth
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.GDelta.Basic

/-!
# Piecewise Smooth (`PC¹`) Implicit Function Theorem under Coherent Orientation

This module proves the piecewise `C¹` (`PC¹`) implicit function theorem under coherent orientation
and coercive Bouligand-derivative Brouwer degree conditions on finite-dimensional Euclidean spaces,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_20988.exists_pc1_implicitFunction_of_coherentOrientation`: existence,
  local uniqueness, and `PC¹` regularity of the implicit solution branch for a coherently oriented
  parametric `PC¹` system `H(x, v) = 0`.

## Source correspondence

- `ch4.tex`: `PC¹` implicit function theorem under coherent
  orientation (Chapter 4).

## Formalization Notes

None.
-/

public section

open Filter Set Metric Topology
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_2604_20988

/-! ### 1. Nowhere-Dense Set Helpers -/

section NowhereDenseHelpers

private lemma isNowhereDense_diff_interior_of_isClosed {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsClosed s) : IsNowhereDense (s \ interior s) := by
  have hcl : IsClosed (s \ interior s) := hs.inter isOpen_interior.isClosed_compl
  rw [hcl.isNowhereDense_iff]
  refine subset_empty_iff.mp fun x hx ↦ ?_
  exact (interior_subset hx).2 (interior_mono sdiff_subset hx)

private lemma isNowhereDense_preimage_subtypeVal_of_isOpen {X : Type*} [TopologicalSpace X]
    {O s : Set X} (hO : IsOpen O) (hs : IsNowhereDense s) :
    IsNowhereDense ((Subtype.val : O → X) ⁻¹' s) := by
  change interior (closure ((Subtype.val : O → X) ⁻¹' s)) = ∅
  refine subset_empty_iff.mp fun x hx ↦ ?_
  have himg_open : IsOpen ((Subtype.val : O → X) ''
      interior (closure ((Subtype.val : O → X) ⁻¹' s))) :=
    hO.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have himg_sub : (Subtype.val : O → X) ''
      interior (closure ((Subtype.val : O → X) ⁻¹' s)) ⊆ closure s := by
    rintro _ ⟨y, hy, rfl⟩
    exact continuous_subtype_val.closure_preimage_subset s (interior_subset hy)
  have hsub : (Subtype.val : O → X) ''
      interior (closure ((Subtype.val : O → X) ⁻¹' s)) ⊆ interior (closure s) :=
    interior_maximal himg_sub himg_open
  have hmem : x.1 ∈ interior (closure s) := hsub ⟨x, hx, rfl⟩
  have hempty : interior (closure s) = ∅ := hs
  rw [hempty] at hmem
  exact hmem

private lemma isNowhereDense_image_openPartialHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} (hs : IsNowhereDense s) :
    IsNowhereDense (e '' (s ∩ e.source)) := by
  let f : e.source → Y := fun x ↦ e x.1
  have hf_eq : e '' (s ∩ e.source) = f '' ((Subtype.val : e.source → X) ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxs, hxsrc⟩, rfl⟩
      exact ⟨⟨x, hxsrc⟩, hxs, rfl⟩
    · rintro ⟨⟨x, hxsrc⟩, hxs, rfl⟩
      exact ⟨x, ⟨hxs, hxsrc⟩, rfl⟩
  rw [hf_eq]
  have hf_open : IsOpenEmbedding f := by
    have hcomp : f = (Subtype.val : e.target → Y) ∘ e.toHomeomorphSourceTarget := rfl
    rw [hcomp]
    exact e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  exact hf_open.isInducing.isNowhereDense_image
    (isNowhereDense_preimage_subtypeVal_of_isOpen e.open_source hs)

private lemma exists_mem_diff_of_isOpen_nonempty_isNowhereDense {X : Type*} [TopologicalSpace X]
    {W N : Set X} (hWo : IsOpen W) (hWne : W.Nonempty) (hN : IsNowhereDense N) :
    ∃ p ∈ W, p ∉ N := by
  by_contra h
  push Not at h
  have hsub : W ⊆ interior (closure N) :=
    interior_maximal (fun p hp ↦ subset_closure (h p hp)) hWo
  have hempty : interior (closure N) = ∅ := hN
  rcases hWne with ⟨p, hp⟩
  have : p ∈ (∅ : Set X) := hempty ▸ hsub hp
  exact this

private lemma mem_ball_prod_of_mem_ball {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x₀ x : X} {y₀ y : Y} {r : ℝ} (hx : x ∈ ball x₀ r) (hy : y ∈ ball y₀ r) :
    (x, y) ∈ ball (x₀, y₀) r := by
  rw [mem_ball, Prod.dist_eq]
  exact max_lt (mem_ball.mp hx) (mem_ball.mp hy)

end NowhereDenseHelpers

/-! ### 2. Partial-Derivative and Local-Degree Helpers -/

section LocalDegreeHelpers

/-- The partial derivative `fderiv ℝ (fun v ↦ f (x, v)) v` equals the composition of the full
Fréchet derivative `fderiv ℝ f (x, v)` with `ContinuousLinearMap.inr`. -/
private lemma fderiv_snd_eq_comp_inr {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} {x : E₁} {v : E₂}
    (hf : DifferentiableAt ℝ f (x, v)) :
    fderiv ℝ (fun w ↦ f (x, w)) v =
      (fderiv ℝ f (x, v)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) := by
  have hprod_eq : (0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂) =
      ContinuousLinearMap.inr ℝ E₁ E₂ := by
    ext w <;> simp
  have hinr : HasFDerivAt (fun w : E₂ ↦ (x, w)) (ContinuousLinearMap.inr ℝ E₁ E₂) v := by
    rw [← hprod_eq]
    exact (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  exact (hf.hasFDerivAt.comp v hinr).fderiv

/-- Helper: on a closed ball `closedBall v₀ ε` where `g` is continuous and vanishes only at `v₀`,
there is a strictly positive lower bound `η > 0` for `‖g u‖` on `sphere v₀ ε`. -/
private lemma exists_pos_le_norm_on_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E} {v₀ : E} {ε : ℝ} (hε : 0 < ε)
    (hg : ContinuousOn g (closedBall v₀ ε))
    (huniq : ∀ u ∈ closedBall v₀ ε, g u = 0 → u = v₀) :
    ∃ η > 0, ∀ u ∈ sphere v₀ ε, η ≤ ‖g u‖ := by
  by_cases hne : (sphere v₀ ε).Nonempty
  · have hcont : ContinuousOn (fun u ↦ ‖g u‖) (sphere v₀ ε) :=
      (hg.mono sphere_subset_closedBall).norm
    rcases (isCompact_sphere v₀ ε).exists_isMinOn hne hcont with ⟨u₀, hu₀, hmin⟩
    have hu₀ne : u₀ ≠ v₀ := by
      intro heq
      rw [mem_sphere, heq, dist_self] at hu₀
      linarith
    have hgu₀ : g u₀ ≠ 0 := fun h0 ↦ hu₀ne (huniq u₀ (sphere_subset_closedBall hu₀) h0)
    exact ⟨‖g u₀‖, norm_pos_iff.mpr hgu₀, fun u hu ↦ hmin hu⟩
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    exact (hne ⟨u, hu⟩).elim

/-- Helper: if `s ∈ {-1, 1}` and `0 < s * d`, then
`(SignType.sign d : ℤ) = if s = 1 then 1 else -1`. -/
private lemma sign_coe_int_eq_of_mul_pos {s d : ℝ} (hs : s = 1 ∨ s = -1) (hpos : 0 < s * d) :
    (SignType.sign d : ℤ) = if s = 1 then 1 else -1 := by
  rcases hs with rfl | rfl
  · have hd : 0 < d := by linarith
    simp [sign_pos hd]
  · have hd : d < 0 := by linarith
    simp [sign_neg hd]
    norm_num

/-- **Local Brouwer degree sign lower bound** at an isolated zero `v₀` of a coherently oriented
`PC¹` map `g`: if `g` is continuous on an open set `B₁ ⊇ closedBall v₀ ε` and covered there by
finitely many `C¹` selections `selx i` (`i ∈ I`) all satisfying `0 < s * det (D (selx i))`, and
`v₀` is the unique zero of `g` in `closedBall v₀ ε`, then
`1 ≤ (if s = 1 then 1 else -1) * brouwerDegree g (ball v₀ ε) 0`. -/
private lemma one_le_sign_mul_brouwerDegree_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    {g : E → E} {selx : Fin k → E → E}
    {I : Finset (Fin k)} {B₁ : Set E}
    {v₀ : E} {ε s : ℝ}
    (hB₁o : IsOpen B₁) (hε : 0 < ε) (hsub : closedBall v₀ ε ⊆ B₁)
    (hg : ContinuousOn g B₁)
    (hsel : ∀ i ∈ I, ContDiffOn ℝ 1 (selx i) B₁)
    (hcov : ∀ u ∈ B₁, ∃ i ∈ I, g u = selx i u)
    (hs : s = 1 ∨ s = -1)
    (horient : ∀ i ∈ I, ∀ u ∈ B₁, 0 < s * (fderiv ℝ (selx i) u).det)
    (hg0 : g v₀ = 0)
    (huniq : ∀ u ∈ closedBall v₀ ε, g u = 0 → u = v₀) :
    1 ≤ (if s = 1 then (1 : ℤ) else -1) *
      TauCeti.brouwerDegree g (ball v₀ ε) 0 := by
  have hv₀B₁ : v₀ ∈ B₁ := hsub (mem_closedBall_self hε.le)
  rcases exists_pos_le_norm_on_sphere hε (hg.mono hsub) huniq with ⟨η, hη, hη_bound⟩
  let S : Fin k → Set E := fun i ↦ {u ∈ closedBall v₀ ε | g u = selx i u}
  have hS_closed : ∀ i ∈ I, IsClosed (S i) := fun i hi ↦ by
    have hcl : IsClosed {u : closedBall v₀ ε | g u.1 = selx i u.1} :=
      isClosed_eq (hg.mono hsub).domRestrict ((hsel i hi).continuousOn.mono hsub).domRestrict
    have heq : S i = Subtype.val '' {u : closedBall v₀ ε | g u.1 = selx i u.1} := by
      ext u
      exact ⟨fun hu ↦ ⟨⟨u, hu.1⟩, hu.2, rfl⟩, fun ⟨⟨_, hu1⟩, hu2, h⟩ ↦ h ▸ ⟨hu1, hu2⟩⟩
    rw [heq]
    exact isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcl
  let U_reg : Set E := ⋃ i ∈ I, interior (S i)
  let N : Set E := ball v₀ ε \ U_reg
  have hN_sub : N ⊆ ⋃ i ∈ I, (S i \ interior (S i)) := by
    intro u hu
    rcases hcov u (hsub (ball_subset_closedBall hu.1)) with ⟨i, hiI, hgi⟩
    refine mem_iUnion₂.mpr ⟨i, hiI, ⟨ball_subset_closedBall hu.1, hgi⟩, fun hmem ↦ hu.2 ?_⟩
    exact mem_iUnion₂.mpr ⟨i, hiI, hmem⟩
  have hN_nwd : IsNowhereDense N :=
    (IsNowhereDense.biUnion fun i hi ↦
      isNowhereDense_diff_interior_of_isClosed (hS_closed i hi)).mono hN_sub
  have hlocal_oph : ∀ i ∈ I, ∀ u ∈ B₁,
      ∃ e : OpenPartialHomeomorph E E, u ∈ e.source ∧ (e : E → E) = selx i := by
    intro i hi u hu
    have hcd : ContDiffAt ℝ 1 (selx i) u := (hsel i hi u hu).contDiffAt (hB₁o.mem_nhds hu)
    have hdet : (fderiv ℝ (selx i) u).det ≠ 0 := by
      have hpos := horient i hi u hu
      intro h0
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    let L : E ≃L[ℝ] E := (fderiv ℝ (selx i) u).toContinuousLinearEquivOfDetNeZero hdet
    have hstrict : HasStrictFDerivAt (selx i) (L : E →L[ℝ] E) u := by
      simpa [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
        hcd.hasStrictFDerivAt_fderiv one_ne_zero
    exact ⟨hstrict.toOpenPartialHomeomorph (selx i),
      hstrict.mem_toOpenPartialHomeomorph_source,
      hstrict.toOpenPartialHomeomorph_coe⟩
  have hgN_nwd : IsNowhereDense (g '' N) := by
    have hsub_img : g '' N ⊆ ⋃ i ∈ I, selx i '' N := by
      rintro _ ⟨u, huN, rfl⟩
      rcases hcov u (hsub (ball_subset_closedBall huN.1)) with ⟨i, hiI, hgi⟩
      exact mem_iUnion₂.mpr ⟨i, hiI, u, huN, hgi.symm⟩
    refine (IsNowhereDense.biUnion fun i hi ↦ ?_).mono hsub_img
    choose e he_src he_coe using fun u (hu : u ∈ closedBall v₀ ε) ↦ hlocal_oph i hi u (hsub hu)
    have hcov_ball : closedBall v₀ ε ⊆ ⋃ u : closedBall v₀ ε, (e u.1 u.2).source :=
      fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, he_src u hu⟩
    rcases (isCompact_closedBall v₀ ε).elim_finite_subcover
        (fun u : closedBall v₀ ε ↦ (e u.1 u.2).source)
        (fun u ↦ (e u.1 u.2).open_source) hcov_ball with ⟨F, hF⟩
    have hselN_sub : selx i '' N ⊆ ⋃ u ∈ F, (e u.1 u.2) '' (N ∩ (e u.1 u.2).source) := by
      rintro _ ⟨w, hwN, rfl⟩
      rcases mem_iUnion₂.mp (hF (ball_subset_closedBall hwN.1)) with ⟨u, huF, hwu⟩
      refine mem_iUnion₂.mpr ⟨u, huF, w, ⟨hwN, hwu⟩, ?_⟩
      exact congrFun (he_coe u.1 u.2) w
    exact (IsNowhereDense.biUnion fun u _ ↦
      isNowhereDense_image_openPartialHomeomorph (e u.1 u.2) hN_nwd).mono hselN_sub
  have hg_cont_v₀ : ContinuousAt g v₀ := hg.continuousAt (hB₁o.mem_nhds hv₀B₁)
  have hpre_nhds : g ⁻¹' ball 0 η ∈ 𝓝 v₀ :=
    hg_cont_v₀.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [hg0] using hη))
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hpre_nhds (ball_mem_nhds v₀ hε)) with
    ⟨δ', hδ', hδ'_sub⟩
  rcases exists_mem_diff_of_isOpen_nonempty_isNowhereDense isOpen_ball
      ⟨v₀, mem_ball_self hδ'⟩ hN_nwd with ⟨u₀, hu₀_ball, hu₀_notN⟩
  have hu₀_in : u₀ ∈ ball v₀ ε := (hδ'_sub hu₀_ball).2
  have hgu₀_lt : g u₀ ∈ ball 0 η := (hδ'_sub hu₀_ball).1
  have hu₀_reg : u₀ ∈ U_reg := by
    by_contra hnot
    exact hu₀_notN ⟨hu₀_in, hnot⟩
  rcases mem_iUnion₂.mp hu₀_reg with ⟨i₀, hi₀I, hu₀_int⟩
  rcases hlocal_oph i₀ hi₀I u₀ (hsub (ball_subset_closedBall hu₀_in)) with ⟨e₀, he₀_src, he₀_coe⟩
  let O : Set E := e₀.source ∩ interior (S i₀) ∩ ball v₀ ε
  have hOo : IsOpen O := (e₀.open_source.inter isOpen_interior).inter isOpen_ball
  have hu₀O : u₀ ∈ O := ⟨⟨he₀_src, hu₀_int⟩, hu₀_in⟩
  have hO_sub_src : O ⊆ e₀.source := fun _ hu ↦ hu.1.1
  have he₀O_open : IsOpen (e₀ '' O) := by
    rw [e₀.image_eq_target_inter_inv_preimage hO_sub_src]
    exact e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hOo
  have hgu₀_mem : g u₀ ∈ e₀ '' O := by
    refine ⟨u₀, hu₀O, ?_⟩
    rw [congrFun he₀_coe u₀]
    exact (interior_subset hu₀_int).2.symm
  let W : Set E := (e₀ '' O) ∩ ball 0 η
  have hWo : IsOpen W := he₀O_open.inter isOpen_ball
  rcases exists_mem_diff_of_isOpen_nonempty_isNowhereDense hWo ⟨g u₀, hgu₀_mem, hgu₀_lt⟩ hgN_nwd
    with ⟨p, ⟨⟨u₁, hu₁O, hu₁p⟩, hp_ball⟩, hp_notN⟩
  have hp_norm : ‖p‖ < η := by simpa [mem_ball, dist_zero_right] using hp_ball
  have hu₁_in : u₁ ∈ ball v₀ ε := hu₁O.2
  have hgu₁ : g u₁ = p := by
    have hgsel : g u₁ = selx i₀ u₁ := (interior_subset hu₁O.1.2).2
    rw [hgsel, ← congrFun he₀_coe u₁, hu₁p]
  have hg_cl : ContinuousOn g (closure (ball v₀ ε)) :=
    hg.mono (closure_ball_subset_closedBall.trans hsub)
  have hdeg_eq : TauCeti.brouwerDegree g (ball v₀ ε) 0 =
      TauCeti.brouwerDegree g (ball v₀ ε) p := by
    rw [← TauCeti.brouwerDegree_sub_const g (ball v₀ ε) p]
    refine TauCeti.brouwerDegree_eq_of_norm_sub_lt isOpen_ball isBounded_ball hg_cl
      (hg_cl.sub continuousOn_const) fun u hu ↦ ?_
    have hsp : u ∈ sphere v₀ ε := frontier_ball_subset_sphere hu
    have hdiff : g u - p - g u = -p := by abel
    rw [hdiff, norm_neg, sub_zero]
    exact hp_norm.trans_le (hη_bound u hsp)
  have hp_front : p ∉ g '' frontier (ball v₀ ε) := by
    rintro ⟨u, hu, rfl⟩
    exact hp_norm.not_ge (hη_bound u (frontier_ball_subset_sphere hu))
  have hreg : ∀ u ∈ ball v₀ ε, g u = p →
      HasFDerivAt g (fderiv ℝ g u) u ∧ 0 < s * (fderiv ℝ g u).det := by
    intro u hu hgu
    have hu_reg : u ∈ U_reg := by
      by_contra hnot
      exact hp_notN ⟨u, ⟨hu, hnot⟩, hgu⟩
    rcases mem_iUnion₂.mp hu_reg with ⟨j, hjI, huj_int⟩
    have heq_nhds : g =ᶠ[𝓝 u] selx j := by
      filter_upwards [isOpen_interior.mem_nhds huj_int] with w hw
      exact (interior_subset hw).2
    have huB₁ : u ∈ B₁ := hsub (ball_subset_closedBall hu)
    have hdiff_sel : HasFDerivAt (selx j) (fderiv ℝ (selx j) u) u :=
      (((hsel j hjI u huB₁).contDiffAt (hB₁o.mem_nhds huB₁)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hdiff_g : HasFDerivAt g (fderiv ℝ (selx j) u) u :=
      hdiff_sel.congr_of_eventuallyEq heq_nhds
    rw [hdiff_g.fderiv]
    exact ⟨hdiff_g, horient j hjI u huB₁⟩
  have hderiv : ∀ u ∈ ball v₀ ε, g u = p → HasFDerivAt g (fderiv ℝ g u) u :=
    fun u hu hgu ↦ (hreg u hu hgu).1
  have hdet : ∀ u ∈ ball v₀ ε, g u = p → (fderiv ℝ g u).det ≠ 0 := fun u hu hgu h0 ↦ by
    have hpos := (hreg u hu hgu).2
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [hdeg_eq, TauCeti.brouwerDegree_eq_sum_sign_det isOpen_ball isBounded_ball hg_cl
    hp_front hderiv hdet]
  let Z := (TauCeti.finite_zeros_of_hasFDerivAt isOpen_ball isBounded_ball hg_cl
    hp_front hderiv hdet).toFinset
  have hterm : ∀ u ∈ Z, (SignType.sign (fderiv ℝ g u).det : ℤ) = if s = 1 then 1 else -1 := by
    intro u hu
    have hu' : u ∈ ball v₀ ε ∧ g u = p := by
      simpa [Z, Finite.mem_toFinset] using hu
    exact sign_coe_int_eq_of_mul_pos hs (hreg u hu'.1 hu'.2).2
  have hsum : ∑ u ∈ Z, (SignType.sign (fderiv ℝ g u).det : ℤ) =
      (Z.card : ℤ) * (if s = 1 then (1 : ℤ) else -1) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hsq : (if s = 1 then (1 : ℤ) else -1) * (if s = 1 then (1 : ℤ) else -1) = 1 := by
    split_ifs <;> norm_num
  have hmul : (if s = 1 then (1 : ℤ) else -1) *
      ((Z.card : ℤ) * (if s = 1 then (1 : ℤ) else -1)) = (Z.card : ℤ) := by
    calc (if s = 1 then (1 : ℤ) else -1) * ((Z.card : ℤ) * (if s = 1 then (1 : ℤ) else -1))
      _ = (Z.card : ℤ) *
            ((if s = 1 then (1 : ℤ) else -1) * (if s = 1 then (1 : ℤ) else -1)) := by
          ring
      _ = (Z.card : ℤ) := by rw [hsq, mul_one]
  rw [hmul]
  have hu₁Z : u₁ ∈ Z := by
    simp only [Z, Finite.mem_toFinset]
    exact ⟨hu₁_in, hgu₁⟩
  have hcard : 1 ≤ Z.card := Finset.one_le_card.mpr ⟨u₁, hu₁Z⟩
  exact_mod_cast hcard

/-- Uniform perturbation bound on a compact sphere: if `H` is continuous on an open neighborhood
`ball xBar δ₁ ×ˢ ball vBar r₁` containing `{xBar} ×ˢ closedBall vBar r₀`, then for any `ε > 0`
there exists `δ ∈ (0, δ₁]` such that `‖H (x, vBar + dv) - H (xBar, vBar + dv)‖ < ε` for all
`x ∈ ball xBar δ` and all `dv ∈ sphere 0 r₀`. -/
private lemma exists_ball_norm_sub_lt_on_sphere {E_x E_y : Type*}
    [NormedAddCommGroup E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y] [FiniteDimensional ℝ E_y]
    {H : E_x × E_y → E_y} {xBar : E_x} {vBar : E_y}
    {δ₁ r₁ r₀ ε : ℝ} (hδ₁ : 0 < δ₁) (hr₀_lt : r₀ < r₁) (hε : 0 < ε)
    (hH : ContinuousOn H (ball xBar δ₁ ×ˢ ball vBar r₁)) :
    ∃ δ > 0, δ ≤ δ₁ ∧ ∀ x ∈ ball xBar δ, ∀ dv ∈ sphere (0 : E_y) r₀,
      ‖H (x, vBar + dv) - H (xBar, vBar + dv)‖ < ε := by
  have hlocal : ∀ dv ∈ sphere (0 : E_y) r₀,
      ∃ ρ > 0, ρ ≤ δ₁ ∧
        ∀ x ∈ ball xBar ρ, ∀ w ∈ ball dv ρ,
          ‖H (x, vBar + w) - H (xBar, vBar + dv)‖ < ε / 2 := by
    intro dv hdv
    have hdv_norm : ‖dv‖ = r₀ := mem_sphere_zero_iff_norm.mp hdv
    have hmem : (xBar, vBar + dv) ∈ ball xBar δ₁ ×ˢ ball vBar r₁ := by
      refine ⟨mem_ball_self hδ₁, ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hdv_norm]
      exact hr₀_lt
    let shift : E_x × E_y → E_x × E_y := fun p ↦ (p.1, vBar + p.2)
    have hshift : Continuous shift := continuous_fst.prodMk (continuous_const.add continuous_snd)
    have hH_at : ContinuousAt H (shift (xBar, dv)) :=
      hH.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)
    have hcont_at : ContinuousAt (H ∘ shift) (xBar, dv) := hH_at.comp hshift.continuousAt
    have hnhds : (H ∘ shift) ⁻¹' ball (H (xBar, vBar + dv)) (ε / 2) ∈ 𝓝 (xBar, dv) :=
      hcont_at.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ρ', hρ', hsub⟩
    refine ⟨min ρ' δ₁, lt_min hρ' hδ₁, min_le_right _ _, fun x hx w hw ↦ ?_⟩
    have hx' : x ∈ ball xBar ρ' := ball_subset_ball (min_le_left _ _) hx
    have hw' : w ∈ ball dv ρ' := ball_subset_ball (min_le_left _ _) hw
    have hmem' := hsub (mem_ball_prod_of_mem_ball hx' hw')
    simpa [shift, Function.comp_apply, mem_ball, dist_eq_norm] using hmem'
  choose ρ_f hρ_pos hρ_le hbound using hlocal
  have hcov : sphere (0 : E_y) r₀ ⊆ ⋃ dv : sphere (0 : E_y) r₀, ball dv.1 (ρ_f dv.1 dv.2) :=
    fun dv hdv ↦ mem_iUnion.mpr ⟨⟨dv, hdv⟩, mem_ball_self (hρ_pos dv hdv)⟩
  rcases (isCompact_sphere (0 : E_y) r₀).elim_finite_subcover
      (fun dv : sphere (0 : E_y) r₀ ↦ ball dv.1 (ρ_f dv.1 dv.2))
      (fun _ ↦ isOpen_ball) hcov with ⟨F, hF⟩
  by_cases hFe : F.Nonempty
  · let δ : ℝ := F.inf' hFe fun dv ↦ ρ_f dv.1 dv.2
    have hδ_gt : 0 < δ := (Finset.lt_inf'_iff hFe).mpr fun dv _ ↦ hρ_pos dv.1 dv.2
    have hδ_le' : δ ≤ δ₁ := by
      rcases hFe with ⟨dv₀, hdv₀⟩
      exact (Finset.inf'_le (fun dv : sphere (0 : E_y) r₀ ↦ ρ_f dv.1 dv.2) hdv₀).trans
        (hρ_le dv₀.1 dv₀.2)
    refine ⟨δ, hδ_gt, hδ_le', fun x hx dv hdv ↦ ?_⟩
    rcases mem_iUnion₂.mp (hF hdv) with ⟨dv₀, hdv₀F, hdv_ball⟩
    have hx_dv₀ : x ∈ ball xBar (ρ_f dv₀.1 dv₀.2) :=
      ball_subset_ball (Finset.inf'_le (fun u : sphere (0 : E_y) r₀ ↦ ρ_f u.1 u.2) hdv₀F) hx
    have h1 := hbound dv₀.1 dv₀.2 x hx_dv₀ dv hdv_ball
    have h2 := hbound dv₀.1 dv₀.2 xBar (mem_ball_self (hρ_pos dv₀.1 dv₀.2)) dv hdv_ball
    calc ‖H (x, vBar + dv) - H (xBar, vBar + dv)‖
      _ = ‖(H (x, vBar + dv) - H (xBar, vBar + dv₀.1)) -
            (H (xBar, vBar + dv) - H (xBar, vBar + dv₀.1))‖ := by congr 1; abel
      _ ≤ ‖H (x, vBar + dv) - H (xBar, vBar + dv₀.1)‖ +
            ‖H (xBar, vBar + dv) - H (xBar, vBar + dv₀.1)‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · rw [Finset.not_nonempty_iff_eq_empty] at hFe
    refine ⟨δ₁, hδ₁, le_rfl, fun _ _ dv hdv ↦ ?_⟩
    have := hF hdv
    simp [hFe] at this

end LocalDegreeHelpers

/-! ### 3. Active Selection Pruning, Global Degree, and Uniqueness Helpers -/

section ImplicitBranchHelpers

/-- Steps 1–2 helper: prune inactive selections and construct local `C¹` implicit branches
`v_sel i` for all active selections `i ∈ I` on a uniform product ball
`ball xBar δ₁ ×ˢ ball vBar r₁ ⊆ W`. -/
private lemma exists_active_implicit_branches {E_x E_y : Type*} {k : ℕ}
    [NormedAddCommGroup E_x] [NormedSpace ℝ E_x] [CompleteSpace E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y] [FiniteDimensional ℝ E_y]
    {H : E_x × E_y → E_y}
    {sel : Fin k → E_x × E_y → E_y}
    {W : Set (E_x × E_y)}
    {xBar : E_x} {vBar : E_y}
    (hWo : IsOpen W) (hmem : (xBar, vBar) ∈ W)
    (hHcont : ContinuousOn H W) (hH0 : H (xBar, vBar) = 0)
    (hsel : ∀ i : Fin k, ContDiffOn ℝ 1 (sel i) W)
    (hcov : ∀ p ∈ W, ∃ i : Fin k, H p = sel i p)
    {s : ℝ}
    (horient : ∀ i : Fin k, sel i (xBar, vBar) = 0 →
      0 < s * LinearMap.det
        ((fderiv ℝ (fun v ↦ sel i (xBar, v)) vBar).toLinearMap)) :
    ∃ (I : Finset (Fin k))
      (v_sel : Fin k → E_x → E_y)
      (δ₁ r₁ : ℝ),
      0 < δ₁ ∧ 0 < r₁ ∧
      ball xBar δ₁ ×ˢ ball vBar r₁ ⊆ W ∧
      (∀ p ∈ ball xBar δ₁ ×ˢ ball vBar r₁, ∃ i ∈ I, H p = sel i p) ∧
      (∀ i ∈ I, v_sel i xBar = vBar) ∧
      (∀ i ∈ I, ContDiffOn ℝ 1 (v_sel i) (ball xBar δ₁)) ∧
      (∀ i ∈ I, ∀ x ∈ ball xBar δ₁, ∀ v' ∈ ball vBar r₁, sel i (x, v') = 0 ↔ v_sel i x = v') ∧
      (∀ i ∈ I, ∀ p ∈ ball xBar δ₁ ×ˢ ball vBar r₁,
        0 < s * (fderiv ℝ (fun v ↦ sel i (p.1, v)) p.2).det) := by
  classical
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ sel i (xBar, vBar) = 0
  have hev_inact : ∀ i : Fin k, i ∉ I → ∀ᶠ p in 𝓝 (xBar, vBar), H p ≠ sel i p := by
    intro i hi
    have hne : H (xBar, vBar) ≠ sel i (xBar, vBar) := by
      rw [hH0]
      exact fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.symm⟩)
    have hH_at : ContinuousAt H (xBar, vBar) := hHcont.continuousAt (hWo.mem_nhds hmem)
    have hsel_at : ContinuousAt (sel i) (xBar, vBar) :=
      (hsel i).continuousOn.continuousAt (hWo.mem_nhds hmem)
    exact (hH_at.tendsto.prodMk_nhds hsel_at.tendsto).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  have hact_data : ∀ i ∈ I, ∃ v_i : E_x → E_y,
      v_i xBar = vBar ∧
      (∃ U_i ∈ 𝓝 xBar, ContDiffOn ℝ 1 v_i U_i) ∧
      (∀ᶠ p in 𝓝 (xBar, vBar), sel i p = 0 ↔ v_i p.1 = p.2) ∧
      (∀ᶠ p in 𝓝 (xBar, vBar), 0 < s * (fderiv ℝ (fun v ↦ sel i (p.1, v)) p.2).det) := by
    intro i hi
    have hi0 : sel i (xBar, vBar) = 0 := (Finset.mem_filter.mp hi).2
    have hcd : ContDiffAt ℝ 1 (sel i) (xBar, vBar) :=
      (hsel i (xBar, vBar) hmem).contDiffAt (hWo.mem_nhds hmem)
    have hDv_eq : fderiv ℝ (fun v ↦ sel i (xBar, v)) vBar =
        (fderiv ℝ (sel i) (xBar, vBar)).comp (ContinuousLinearMap.inr ℝ E_x E_y) :=
      fderiv_snd_eq_comp_inr (hcd.differentiableAt one_ne_zero)
    have hdet_pos : 0 < s * (fderiv ℝ (fun v ↦ sel i (xBar, v)) vBar).det := horient i hi0
    have hdet_ne : (fderiv ℝ (fun v ↦ sel i (xBar, v)) vBar).det ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hdet_pos
      exact lt_irrefl 0 hdet_pos
    have hinv : ((fderiv ℝ (sel i) (xBar, vBar)).comp
        (ContinuousLinearMap.inr ℝ E_x E_y)).IsInvertible := by
      rw [← hDv_eq]
      let e := (fderiv ℝ (fun v ↦ sel i (xBar, v)) vBar).toContinuousLinearEquivOfDetNeZero hdet_ne
      simpa [e, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
        ContinuousLinearMap.isInvertible_equiv (f := e)
    let v_i : E_x → E_y := hcd.implicitFunction one_ne_zero hinv
    have hv_self : v_i xBar = vBar := hcd.implicitFunction_apply_self one_ne_zero hinv
    have hv_cdo : ∃ U_i ∈ 𝓝 xBar, ContDiffOn ℝ 1 v_i U_i :=
      (hcd.contDiffAt_implicitFunction one_ne_zero hinv).contDiffOn le_rfl (by simp)
    have hv_iff : ∀ᶠ p in 𝓝 (xBar, vBar), sel i p = 0 ↔ v_i p.1 = p.2 := by
      simpa [hi0] using hcd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
    have hdet_ev : ∀ᶠ p in 𝓝 (xBar, vBar),
        0 < s * (fderiv ℝ (fun v ↦ sel i (p.1, v)) p.2).det := by
      let compR : (E_x × E_y →L[ℝ] E_y) →L[ℝ] (E_y →L[ℝ] E_y) :=
        (ContinuousLinearMap.compL ℝ E_y (E_x × E_y) E_y).flip (ContinuousLinearMap.inr ℝ E_x E_y)
      have hfderiv_cont : ContinuousOn (fderiv ℝ (sel i)) W :=
        (hsel i).continuousOn_fderiv_of_isOpen hWo le_rfl
      have hdet_cont : ContinuousAt
          (fun p : E_x × E_y ↦ s * (compR (fderiv ℝ (sel i) p)).det) (xBar, vBar) := by
        refine continuousAt_const.mul ?_
        exact ContinuousLinearMap.continuous_det.continuousAt.comp
          (compR.continuous.continuousAt.comp (hfderiv_cont.continuousAt (hWo.mem_nhds hmem)))
      have hpos_at : 0 < s * (compR (fderiv ℝ (sel i) (xBar, vBar))).det := by
        simpa [compR, hDv_eq] using hdet_pos
      have hev_comp : ∀ᶠ p in 𝓝 (xBar, vBar),
          0 < s * (compR (fderiv ℝ (sel i) p)).det :=
        hdet_cont.eventually (isOpen_Ioi.mem_nhds hpos_at)
      filter_upwards [hev_comp, hWo.mem_nhds hmem] with p hp hpW
      have hdiff_p : DifferentiableAt ℝ (sel i) p :=
        ((hsel i p hpW).contDiffAt (hWo.mem_nhds hpW)).differentiableAt one_ne_zero
      have hEq : fderiv ℝ (fun v ↦ sel i (p.1, v)) p.2 = compR (fderiv ℝ (sel i) p) := by
        simpa [compR] using fderiv_snd_eq_comp_inr hdiff_p
      rwa [hEq]
    exact ⟨v_i, hv_self, hv_cdo, hv_iff, hdet_ev⟩
  have hact_total : ∀ i : Fin k, ∃ v_i : E_x → E_y,
      i ∈ I →
        v_i xBar = vBar ∧
        (∃ U_i ∈ 𝓝 xBar, ContDiffOn ℝ 1 v_i U_i) ∧
        (∀ᶠ p in 𝓝 (xBar, vBar), sel i p = 0 ↔ v_i p.1 = p.2) ∧
        (∀ᶠ p in 𝓝 (xBar, vBar), 0 < s * (fderiv ℝ (fun v ↦ sel i (p.1, v)) p.2).det) := by
    intro i
    by_cases hi : i ∈ I
    · rcases hact_data i hi with ⟨v_i, h⟩
      exact ⟨v_i, fun _ ↦ h⟩
    · exact ⟨fun _ ↦ vBar, fun h ↦ (hi h).elim⟩
  choose v_sel hv_prop using hact_total
  have hW_ev : ∀ᶠ p : E_x × E_y in 𝓝 (xBar, vBar), p ∈ W := hWo.mem_nhds hmem
  have hprod_ev : ∀ᶠ p : E_x × E_y in 𝓝 (xBar, vBar),
      p ∈ W ∧
      (∀ i : Fin k, i ∉ I → H p ≠ sel i p) ∧
      (∀ i ∈ I, sel i p = 0 ↔ v_sel i p.1 = p.2) ∧
      (∀ i ∈ I, 0 < s * (fderiv ℝ (fun v ↦ sel i (p.1, v)) p.2).det) := by
    refine hW_ev.and ?_
    refine (Filter.eventually_all.mpr fun i ↦ ?_).and
      ((Filter.eventually_all.mpr fun i ↦ ?_).and (Filter.eventually_all.mpr fun i ↦ ?_))
    · by_cases hi : i ∈ I
      · exact Eventually.of_forall fun _ h ↦ (h hi).elim
      · filter_upwards [hev_inact i hi] with p hp _ using hp
    · by_cases hi : i ∈ I
      · filter_upwards [(hv_prop i hi).2.2.1] with p hp _ using hp
      · exact Eventually.of_forall fun _ h ↦ (hi h).elim
    · by_cases hi : i ∈ I
      · filter_upwards [(hv_prop i hi).2.2.2] with p hp _ using hp
      · exact Eventually.of_forall fun _ h ↦ (hi h).elim
  have hcd_all : ∀ i : Fin k, ∃ U_i ∈ 𝓝 xBar, i ∈ I → ContDiffOn ℝ 1 (v_sel i) U_i := by
    intro i
    by_cases hi : i ∈ I
    · rcases (hv_prop i hi).2.1 with ⟨U_i, hU_i, hcd_i⟩
      exact ⟨U_i, hU_i, fun _ ↦ hcd_i⟩
    · exact ⟨Set.univ, Filter.univ_mem, fun h ↦ (hi h).elim⟩
  choose U_cd hU_cd hcd_on using hcd_all
  rcases Metric.mem_nhds_iff.mp (Filter.iInter_mem.mpr hU_cd) with ⟨δc, hδc, hδc_sub⟩
  rcases Metric.mem_nhds_iff.mp hprod_ev with ⟨r₁, hr₁, hprod_sub⟩
  let δ₁ : ℝ := min δc r₁
  have hδ₁ : 0 < δ₁ := lt_min hδc hr₁
  have hmem_prod : ∀ {p : E_x × E_y}, p ∈ ball xBar δ₁ ×ˢ ball vBar r₁ →
      p ∈ ball (xBar, vBar) r₁ := fun hp ↦
    mem_ball_prod_of_mem_ball (ball_subset_ball (min_le_right _ _) hp.1) hp.2
  refine ⟨I, v_sel, δ₁, r₁, hδ₁, hr₁, ?_, ?_, fun i hi ↦ (hv_prop i hi).1, ?_, ?_, ?_⟩
  · intro p hp
    exact (hprod_sub (hmem_prod hp)).1
  · intro p hp
    have hp' := hprod_sub (hmem_prod hp)
    rcases hcov p hp'.1 with ⟨i, hi⟩
    have hiI : i ∈ I := by
      by_contra hni
      exact hp'.2.1 i hni hi
    exact ⟨i, hiI, hi⟩
  · intro i hi
    exact (hcd_on i hi).mono ((ball_subset_ball (min_le_left _ _)).trans
      (hδc_sub.trans (iInter_subset U_cd i)))
  · intro i hi x hx v' hv'
    exact (hprod_sub (hmem_prod ⟨hx, hv'⟩)).2.2.1 i hi
  · intro i hi p hp
    exact (hprod_sub (hmem_prod hp)).2.2.2 i hi

/-- Step 3 helper: choose radii `0 < r₀ < r₁` and `0 < δ₀ ≤ δ₁` such that all active branches
satisfy `v_sel i x ∈ ball vBar (r₀ / 2)` and the Brouwer degree of `v ↦ H (x, v)` on
`ball vBar r₀` at `0` equals `if s = 1 then 1 else -1` for every `x ∈ ball xBar δ₀`. -/
private lemma exists_ball_brouwerDegree_eq {E_x E_y : Type*} {k : ℕ}
    [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y] [FiniteDimensional ℝ E_y]
    {H : E_x × E_y → E_y}
    {sel : Fin k → E_x × E_y → E_y}
    {I : Finset (Fin k)}
    {v_sel : Fin k → E_x → E_y}
    {xBar : E_x} {vBar : E_y}
    {δ₁ r₁ s : ℝ} (hδ₁ : 0 < δ₁) (hr₁ : 0 < r₁)
    (hHcont : ContinuousOn H (ball xBar δ₁ ×ˢ ball vBar r₁))
    (hH0 : H (xBar, vBar) = 0)
    (hsel : ∀ i : Fin k, ContDiffOn ℝ 1 (sel i) (ball xBar δ₁ ×ˢ ball vBar r₁))
    (hcov : ∀ p ∈ ball xBar δ₁ ×ˢ ball vBar r₁, ∃ i : Fin k, H p = sel i p)
    (hv_self : ∀ i ∈ I, v_sel i xBar = vBar)
    (hv_cd : ∀ i ∈ I, ContDiffOn ℝ 1 (v_sel i) (ball xBar δ₁))
    (hcoerc : ∃ c > 0, ∀ dv : E_y,
      c * ‖dv‖ ≤ ‖dirDeriv (fun v ↦ H (xBar, v)) vBar dv‖)
    (hdeg : ∀ r > 0,
      TauCeti.brouwerDegree (fun dv ↦ dirDeriv (fun v ↦ H (xBar, v)) vBar dv)
        (Metric.ball 0 r) 0 = if s = 1 then 1 else -1) :
    ∃ (δ₀ r₀ : ℝ), 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧ 0 < r₀ ∧ r₀ < r₁ ∧
      (∀ i ∈ I, ∀ x ∈ ball xBar δ₀, v_sel i x ∈ ball vBar (r₀ / 2)) ∧
      ∀ x ∈ ball xBar δ₀,
        TauCeti.brouwerDegree (fun v ↦ H (x, v)) (ball vBar r₀) 0 =
          if s = 1 then 1 else -1 := by
  let g₀ : E_y → E_y := fun v ↦ H (xBar, v)
  let Φ : E_y → E_y := fun dv ↦ dirDeriv g₀ vBar dv
  have hg₀_pc1 : IsPC1At g₀ vBar := by
    refine ⟨ball vBar r₁, isOpen_ball, mem_ball_self hr₁, ?_, k, fun i v ↦ sel i (xBar, v), ?_, ?_⟩
    · exact hHcont.comp (continuousOn_const.prodMk continuousOn_id)
        fun v hv ↦ ⟨mem_ball_self hδ₁, hv⟩
    · intro i
      exact (hsel i).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun v hv ↦ ⟨mem_ball_self hδ₁, hv⟩
    · intro v hv
      exact hcov (xBar, v) ⟨mem_ball_self hδ₁, hv⟩
  have hΦ_cont : Continuous Φ := hg₀_pc1.isBDifferentiableAt.continuous_dirDeriv
  rcases hcoerc with ⟨c, hc, hcoerc_le⟩
  have hlo_ev : ∀ᶠ dv : E_y in 𝓝 (0 : E_y), ‖H (xBar, vBar + dv) - Φ dv‖ ≤ (c / 2) * ‖dv‖ := by
    have h := Asymptotics.isLittleO_iff.mp hg₀_pc1.isLittleO_dirDeriv (half_pos hc)
    filter_upwards [h] with dv hdv
    simpa [g₀, hH0, Φ] using hdv
  rcases Metric.mem_nhds_iff.mp hlo_ev with ⟨r_lo, hr_lo, hr_lo_sub⟩
  let r₀ : ℝ := min (r₁ / 2) (r_lo / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hr₁) (half_pos hr_lo)
  have hr₀_lt_r₁ : r₀ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hlo_r₀ : ∀ dv ∈ sphere (0 : E_y) r₀, ‖H (xBar, vBar + dv) - Φ dv‖ ≤ (c / 2) * r₀ := by
    intro dv hdv
    have hnorm : ‖dv‖ = r₀ := mem_sphere_zero_iff_norm.mp hdv
    have hmem_lo : dv ∈ ball (0 : E_y) r_lo := by
      rw [mem_ball, dist_zero_right, hnorm]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_lo)
    simpa [hnorm] using hr_lo_sub hmem_lo
  rcases exists_ball_norm_sub_lt_on_sphere hδ₁ hr₀_lt_r₁ (mul_pos (half_pos hc) hr₀) hHcont with
    ⟨δ_unif, hδ_unif, hδ_unif_le, hH_unif⟩
  have hev_v : ∀ᶠ x in 𝓝 xBar, ∀ i ∈ I, v_sel i x ∈ ball vBar (r₀ / 2) := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ I
    · have hv_cont : ContinuousAt (v_sel i) xBar :=
        (hv_cd i hi).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₁))
      have hv_mem : v_sel i xBar ∈ ball vBar (r₀ / 2) := by
        rw [hv_self i hi]
        exact mem_ball_self (half_pos hr₀)
      filter_upwards [hv_cont.preimage_mem_nhds (isOpen_ball.mem_nhds hv_mem)] with x hx _ using hx
    · exact Eventually.of_forall fun _ h ↦ (hi h).elim
  rcases Metric.mem_nhds_iff.mp hev_v with ⟨δ_v, hδ_v, hδ_v_sub⟩
  let δ₀ : ℝ := min δ_unif δ_v
  have hδ₀ : 0 < δ₀ := lt_min hδ_unif hδ_v
  have hδ₀_le_δ₁ : δ₀ ≤ δ₁ := (min_le_left _ _).trans hδ_unif_le
  refine ⟨δ₀, r₀, hδ₀, hδ₀_le_δ₁, hr₀, hr₀_lt_r₁,
    fun i hi x hx ↦ hδ_v_sub (ball_subset_ball (min_le_right _ _) hx) i hi, ?_⟩
  intro x hx
  have hx_δ₁ : x ∈ ball xBar δ₁ := ball_subset_ball hδ₀_le_δ₁ hx
  have hx_unif : x ∈ ball xBar δ_unif := ball_subset_ball (min_le_left _ _) hx
  let ψ : E_y ≃ₜ E_y := Homeomorph.addLeft vBar
  have hψ_ball : ψ '' ball (0 : E_y) r₀ = ball vBar r₀ := by
    ext v
    constructor
    · rintro ⟨dv, hdv, rfl⟩
      simpa [ψ, mem_ball, dist_eq_norm] using hdv
    · intro hv
      refine ⟨v - vBar, ?_, by simp [ψ]⟩
      simpa [mem_ball, dist_eq_norm] using hv
  have htrans : TauCeti.brouwerDegree (fun v ↦ H (x, v)) (ball vBar r₀) 0 =
      TauCeti.brouwerDegree (fun dv ↦ H (x, vBar + dv)) (ball (0 : E_y) r₀) 0 := by
    have hconj := TauCeti.brouwerDegree_conj_homeomorph ψ (fun dv ↦ H (x, vBar + dv))
      (ball (0 : E_y) r₀) 0
    rw [hψ_ball, show ψ 0 = vBar by simp [ψ]] at hconj
    have hsub_eq : (fun v ↦ H (x, v)) =
        (fun v ↦ (ψ ∘ (fun dv ↦ H (x, vBar + dv)) ∘ ψ.symm) v - vBar) := by
      ext v
      have hsym : vBar + ψ.symm v = v := ψ.apply_symm_apply v
      simp [ψ, hsym]
    rw [hsub_eq, TauCeti.brouwerDegree_sub_const, hconj]
  rw [htrans, ← hdeg r₀ hr₀]
  symm
  have hHx_cont : ContinuousOn (fun dv ↦ H (x, vBar + dv)) (closure (ball (0 : E_y) r₀)) := by
    refine hHcont.comp (continuousOn_const.prodMk (continuousOn_const.add continuousOn_id))
      fun dv hdv ↦ ⟨hx_δ₁, ?_⟩
    have hnorm : ‖dv‖ ≤ r₀ := by
      simpa [mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall hdv
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hnorm.trans_lt hr₀_lt_r₁
  refine TauCeti.brouwerDegree_eq_of_norm_sub_lt isOpen_ball isBounded_ball
    hΦ_cont.continuousOn hHx_cont fun dv hdv ↦ ?_
  have hsp : dv ∈ sphere (0 : E_y) r₀ := frontier_ball_subset_sphere hdv
  have hnorm : ‖dv‖ = r₀ := mem_sphere_zero_iff_norm.mp hsp
  rw [sub_zero]
  calc ‖H (x, vBar + dv) - Φ dv‖
    _ = ‖(H (x, vBar + dv) - H (xBar, vBar + dv)) + (H (xBar, vBar + dv) - Φ dv)‖ := by
        congr 1; abel
    _ ≤ ‖H (x, vBar + dv) - H (xBar, vBar + dv)‖ + ‖H (xBar, vBar + dv) - Φ dv‖ :=
        norm_add_le _ _
    _ < (c / 2) * r₀ + (c / 2) * r₀ := add_lt_add_of_lt_of_le (hH_unif x hx_unif dv hsp)
        (hlo_r₀ dv hsp)
    _ = c * ‖dv‖ := by rw [hnorm]; ring
    _ ≤ ‖Φ dv‖ := hcoerc_le dv

/-- Steps 4–5 helper: for a fixed parameter `x` where the global degree on `ball vBar r₀` equals
`if s = 1 then 1 else -1` and all active selections have coherent orientation sign `s` and unique
zeros `v_pt i` on `ball vBar r₁ ⊇ closedBall vBar r₀`, `g` has a unique zero in `ball vBar r₀`. -/
private lemma existsUnique_zero_in_ball {m k : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {selx : Fin k → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {I : Finset (Fin k)}
    {v_pt : Fin k → EuclideanSpace ℝ (Fin m)}
    {vBar : EuclideanSpace ℝ (Fin m)} {r₀ r₁ s : ℝ}
    (hr₀_lt : r₀ < r₁)
    (hg : ContinuousOn g (ball vBar r₁))
    (hsel : ∀ i ∈ I, ContDiffOn ℝ 1 (selx i) (ball vBar r₁))
    (hcov : ∀ u ∈ ball vBar r₁, ∃ i ∈ I, g u = selx i u)
    (hiff : ∀ i ∈ I, ∀ u ∈ ball vBar r₁, selx i u = 0 ↔ v_pt i = u)
    (hs : s = 1 ∨ s = -1)
    (horient : ∀ i ∈ I, ∀ u ∈ ball vBar r₁, 0 < s * (fderiv ℝ (selx i) u).det)
    (hdeg_val : TauCeti.brouwerDegree g (ball vBar r₀) 0 = if s = 1 then 1 else -1) :
    ∃! v' : EuclideanSpace ℝ (Fin m), v' ∈ ball vBar r₀ ∧ g v' = 0 := by
  have hdeg_ne : TauCeti.brouwerDegree g (ball vBar r₀) 0 ≠ 0 := by
    rw [hdeg_val]
    split_ifs <;> norm_num
  rcases TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg_ne with ⟨v_ex, hv_ex_mem, hv_ex0⟩
  have hfin : {v ∈ ball vBar r₀ | g v = 0}.Finite := by
    refine (I.finite_toSet.image v_pt).subset ?_
    intro v ⟨hv_mem, hv0⟩
    have hv_r₁ : v ∈ ball vBar r₁ := ball_subset_ball hr₀_lt.le hv_mem
    rcases hcov v hv_r₁ with ⟨i, hiI, hgi⟩
    exact ⟨i, hiI, (hiff i hiI v hv_r₁).mp (hgi.symm.trans hv0)⟩
  have hiso_total : ∀ z : EuclideanSpace ℝ (Fin m), ∃ ε : ℝ,
      z ∈ hfin.toFinset →
        0 < ε ∧ closedBall z ε ⊆ ball vBar r₀ ∧ ∀ u ∈ closedBall z ε, g u = 0 → u = z := by
    intro z
    by_cases hz : z ∈ hfin.toFinset
    · have hz_mem : z ∈ ball vBar r₀ := (Finite.mem_toFinset hfin |>.mp hz).1
      have hopen : IsOpen (ball vBar r₀ \ ({v ∈ ball vBar r₀ | g v = 0} \ {z})) :=
        isOpen_ball.sdiff (hfin.subset sdiff_subset).isClosed
      have hz_in : z ∈ ball vBar r₀ \ ({v ∈ ball vBar r₀ | g v = 0} \ {z}) :=
        ⟨hz_mem, fun h ↦ h.2 rfl⟩
      rcases Metric.isOpen_iff.mp hopen z hz_in with ⟨r', hr', hr'_sub⟩
      refine ⟨r' / 2, fun _ ↦ ⟨half_pos hr',
        (closedBall_subset_ball (half_lt_self hr')).trans (hr'_sub.trans sdiff_subset), ?_⟩⟩
      intro u hu hgu
      have hu' := hr'_sub (closedBall_subset_ball (half_lt_self hr') hu)
      by_contra hne
      exact hu'.2 ⟨⟨hu'.1, hgu⟩, hne⟩
    · exact ⟨1, fun h ↦ (hz h).elim⟩
  choose ε_f hε_prop using hiso_total
  have hg_cl : ContinuousOn g (closure (ball vBar r₀)) :=
    hg.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr₀_lt))
  have hadd := brouwerDegree_eq_sum_ball_of_finite_zeros isOpen_ball hg_cl hfin ε_f
    (fun z hz ↦ (hε_prop z hz).1)
    (fun z hz ↦ ball_subset_closedBall.trans (hε_prop z hz).2.1)
    (fun z hz ↦ (hε_prop z hz).2.2)
  let σ : ℤ := if s = 1 then 1 else -1
  have hterm_ge : ∀ z ∈ hfin.toFinset, 1 ≤ σ * TauCeti.brouwerDegree g (ball z (ε_f z)) 0 := by
    intro z hz
    have hz_prop := hε_prop z hz
    exact one_le_sign_mul_brouwerDegree_ball isOpen_ball hz_prop.1
      (hz_prop.2.1.trans (ball_subset_ball hr₀_lt.le)) hg hsel hcov hs horient
      ((Finite.mem_toFinset hfin).mp hz).2 hz_prop.2.2
  have hsq : σ * σ = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  have hcard_le : (hfin.toFinset.card : ℤ) ≤ 1 := by
    calc (hfin.toFinset.card : ℤ)
      _ = ∑ _z ∈ hfin.toFinset, (1 : ℤ) := by simp
      _ ≤ ∑ z ∈ hfin.toFinset, σ * TauCeti.brouwerDegree g (ball z (ε_f z)) 0 :=
          Finset.sum_le_sum hterm_ge
      _ = σ * ∑ z ∈ hfin.toFinset, TauCeti.brouwerDegree g (ball z (ε_f z)) 0 := by
          rw [Finset.mul_sum]
      _ = σ * TauCeti.brouwerDegree g (ball vBar r₀) 0 := by rw [← hadd]
      _ = σ * σ := by rw [hdeg_val]
      _ = 1 := hsq
  have hcard_nat : hfin.toFinset.card ≤ 1 := by exact_mod_cast hcard_le
  refine ⟨v_ex, ⟨hv_ex_mem, hv_ex0⟩, fun v' ⟨hv'_mem, hv'0⟩ ↦ ?_⟩
  have hv_ex_in : v_ex ∈ hfin.toFinset := (Finite.mem_toFinset hfin).mpr ⟨hv_ex_mem, hv_ex0⟩
  have hv'_in : v' ∈ hfin.toFinset := (Finite.mem_toFinset hfin).mpr ⟨hv'_mem, hv'0⟩
  exact Finset.card_le_one.mp hcard_nat _ hv'_in _ hv_ex_in

end ImplicitBranchHelpers

/-! ### 4. PC¹ Implicit Function Theorem under Coherent Orientation -/

section PC1ImplicitFunctionTheorem

/-- **`PC¹` Implicit Function Theorem under Coherent Orientation**: let `H : ℝⁿ × ℝᵐ → ℝᵐ` be
continuous on an open neighborhood `W` of `(xBar, vBar)` with `H (xBar, vBar) = 0`, covered on `W`
by finitely many `C¹` selections `sel i`. Suppose that:
1. every active selection (`sel i (xBar, vBar) = 0`) has `v`-Jacobian determinant of the same
   nonzero sign `s ∈ {-1, 1}`,
2. the Bouligand directional derivative `dv ↦ dirDeriv (fun v ↦ H (xBar, v)) vBar dv` is coercive
   (`c * ‖dv‖ ≤ ‖dirDeriv ... dv‖` for some `c > 0`), and
3. its Brouwer degree on `ball 0 r` at `0` equals `if s = 1 then 1 else -1` for every `r > 0`.

Then there exist open neighborhoods `U` of `xBar` and `V` of `vBar` and a `PC¹` map `v` on `U`
with `v xBar = vBar` such that for every `x ∈ U`, `v x` is the unique zero of `H (x, ·)` in `V`. -/
theorem exists_pc1_implicitFunction_of_coherentOrientation
    {n m k : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {sel : Fin k → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {xBar : EuclideanSpace ℝ (Fin n)} {vBar : EuclideanSpace ℝ (Fin m)}
    (hWo : IsOpen W) (hmem : (xBar, vBar) ∈ W)
    (hHcont : ContinuousOn H W)
    (hH0 : H (xBar, vBar) = 0)
    (hsel : ∀ i : Fin k, ContDiffOn ℝ 1 (sel i) W)
    (hcov : ∀ p ∈ W, ∃ i : Fin k, H p = sel i p)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (horient : ∀ i : Fin k, sel i (xBar, vBar) = 0 →
      0 < s * LinearMap.det
        ((fderiv ℝ (fun v ↦ sel i (xBar, v)) vBar).toLinearMap))
    (hcoerc : ∃ c > 0, ∀ dv : EuclideanSpace ℝ (Fin m),
      c * ‖dv‖ ≤ ‖dirDeriv (fun v ↦ H (xBar, v)) vBar dv‖)
    (hdeg : ∀ r > 0,
      TauCeti.brouwerDegree (fun dv ↦ dirDeriv (fun v ↦ H (xBar, v)) vBar dv)
        (Metric.ball 0 r) 0 = if s = 1 then 1 else -1) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set (EuclideanSpace ℝ (Fin m)))
      (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      IsOpen U ∧ xBar ∈ U ∧ IsOpen V ∧ vBar ∈ V ∧
      IsPC1On v U ∧ v xBar = vBar ∧
      ∀ x ∈ U, v x ∈ V ∧ H (x, v x) = 0 ∧
        ∀ v' ∈ V, H (x, v') = 0 → v' = v x := by
  classical
  rcases exists_active_implicit_branches hWo hmem hHcont hH0 hsel hcov horient with
    ⟨I, v_sel, δ₁, r₁, hδ₁, hr₁, hprod_W, hcov_act, hv_self, hv_cd_δ₁, hiff_act, horient_act⟩
  rcases exists_ball_brouwerDegree_eq hδ₁ hr₁ (hHcont.mono hprod_W) hH0
      (fun i ↦ (hsel i).mono hprod_W) (fun p hp ↦ hcov p (hprod_W hp))
      hv_self hv_cd_δ₁ hcoerc hdeg with
    ⟨δ₀, r₀, hδ₀, hδ₀_le_δ₁, hr₀, hr₀_lt_r₁, hv_in_half, hdeg_x⟩
  have hex_uniq : ∀ x ∈ ball xBar δ₀,
      ∃! v' : EuclideanSpace ℝ (Fin m), v' ∈ ball vBar r₀ ∧ H (x, v') = 0 := by
    intro x hx
    have hx_δ₁ : x ∈ ball xBar δ₁ := ball_subset_ball hδ₀_le_δ₁ hx
    have hg_B₁ : ContinuousOn (fun v ↦ H (x, v)) (ball vBar r₁) :=
      (hHcont.mono hprod_W).comp (continuousOn_const.prodMk continuousOn_id)
        fun v hv ↦ ⟨hx_δ₁, hv⟩
    have hsel_B₁ : ∀ i ∈ I, ContDiffOn ℝ 1 (fun v ↦ sel i (x, v)) (ball vBar r₁) := fun i _ ↦
      ((hsel i).mono hprod_W).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun v hv ↦ ⟨hx_δ₁, hv⟩
    exact existsUnique_zero_in_ball hr₀_lt_r₁ hg_B₁ hsel_B₁
      (fun u hu ↦ hcov_act (x, u) ⟨hx_δ₁, hu⟩)
      (fun i hi u hu ↦ hiff_act i hi x hx_δ₁ u hu)
      hs (fun i hi u hu ↦ horient_act i hi (x, u) ⟨hx_δ₁, hu⟩) (hdeg_x x hx)
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ if hx : x ∈ ball xBar δ₀ then (hex_uniq x hx).choose else vBar
  have hv_mem : ∀ x ∈ ball xBar δ₀, v x ∈ ball vBar r₀ := fun x hx ↦ by
    simp only [v, dite_eq_left hx]
    exact (hex_uniq x hx).choose_spec.1.1
  have hv_zero : ∀ x ∈ ball xBar δ₀, H (x, v x) = 0 := fun x hx ↦ by
    simp only [v, dite_eq_left hx]
    exact (hex_uniq x hx).choose_spec.1.2
  have hv_uniq : ∀ x ∈ ball xBar δ₀, ∀ v' ∈ ball vBar r₀, H (x, v') = 0 → v' = v x :=
    fun x hx v' hv' h0 ↦ by
      simp only [v, dite_eq_left hx]
      exact (hex_uniq x hx).choose_spec.2 v' ⟨hv', h0⟩
  have hv_xBar : v xBar = vBar :=
    (hv_uniq xBar (mem_ball_self hδ₀) vBar (mem_ball_self hr₀) hH0).symm
  have hv_cov_act : ∀ x ∈ ball xBar δ₀, ∃ i ∈ I, v x = v_sel i x := by
    intro x hx
    have hx_δ₁ : x ∈ ball xBar δ₁ := ball_subset_ball hδ₀_le_δ₁ hx
    have hv_r₁ : v x ∈ ball vBar r₁ := ball_subset_ball hr₀_lt_r₁.le (hv_mem x hx)
    rcases hcov_act (x, v x) ⟨hx_δ₁, hv_r₁⟩ with ⟨i, hiI, hEq⟩
    have hsel0 : sel i (x, v x) = 0 := hEq.symm.trans (hv_zero x hx)
    exact ⟨i, hiI, ((hiff_act i hiI x hx_δ₁ (v x) hv_r₁).mp hsel0).symm⟩
  have hv_cont : ContinuousOn v (ball xBar δ₀) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hx_δ₁ : x ∈ ball xBar δ₁ := ball_subset_ball hδ₀_le_δ₁ hx
    have hev_i : ∀ i : Fin k, i ∈ I →
        (v_sel i x = v x → ∀ᶠ y in 𝓝 x, dist (v_sel i y) (v x) < ε) ∧
        (v_sel i x ≠ v x → ∀ᶠ y in 𝓝 x, H (y, v_sel i y) ≠ 0) := by
      intro i hi
      have hvi_cont : ContinuousAt (v_sel i) x :=
        (hv_cd_δ₁ i hi).continuousOn.continuousAt (isOpen_ball.mem_nhds hx_δ₁)
      refine ⟨fun hEq ↦ ?_, fun hNe ↦ ?_⟩
      · have hmem_ball : v_sel i x ∈ ball (v x) ε := by
          rw [hEq]
          exact mem_ball_self hε
        filter_upwards [hvi_cont.preimage_mem_nhds (isOpen_ball.mem_nhds hmem_ball)] with y hy
        exact hy
      · have hvi_r₀ : v_sel i x ∈ ball vBar r₀ :=
          ball_subset_ball (half_lt_self hr₀).le (hv_in_half i hi x hx)
        have hHne : H (x, v_sel i x) ≠ 0 := fun h0 ↦ hNe (hv_uniq x hx (v_sel i x) hvi_r₀ h0)
        have hmem_W : (x, v_sel i x) ∈ ball xBar δ₁ ×ˢ ball vBar r₁ :=
          ⟨hx_δ₁, ball_subset_ball hr₀_lt_r₁.le hvi_r₀⟩
        have hHcomp : ContinuousAt (fun y ↦ H (y, v_sel i y)) x :=
          ((hHcont.mono hprod_W).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem_W)).comp
            (f := fun y ↦ (y, v_sel i y)) (continuousAt_id.prodMk hvi_cont)
        exact hHcomp.eventually_ne hHne
    have hball_ev : ∀ᶠ y in 𝓝 x, y ∈ ball xBar δ₀ := isOpen_ball.mem_nhds hx
    have hev_all : ∀ᶠ y in 𝓝 x,
        y ∈ ball xBar δ₀ ∧
        (∀ i ∈ I, v_sel i x = v x → dist (v_sel i y) (v x) < ε) ∧
        (∀ i ∈ I, v_sel i x ≠ v x → H (y, v_sel i y) ≠ 0) := by
      refine hball_ev.and ?_
      refine (Filter.eventually_all.mpr fun i ↦ ?_).and (Filter.eventually_all.mpr fun i ↦ ?_)
      · by_cases hi : i ∈ I ∧ v_sel i x = v x
        · filter_upwards [(hev_i i hi.1).1 hi.2] with y hy _ _ using hy
        · exact Eventually.of_forall fun _ h1 h2 ↦ (hi ⟨h1, h2⟩).elim
      · by_cases hi : i ∈ I ∧ v_sel i x ≠ v x
        · filter_upwards [(hev_i i hi.1).2 hi.2] with y hy _ _ using hy
        · exact Eventually.of_forall fun _ h1 h2 ↦ (hi ⟨h1, h2⟩).elim
    rcases Metric.mem_nhds_iff.mp hev_all with ⟨δ', hδ', hδ'_sub⟩
    refine ⟨δ', hδ', fun y hy ↦ ?_⟩
    have hy' := hδ'_sub hy
    rcases hv_cov_act y hy'.1 with ⟨i, hiI, hvy⟩
    have hvi_eq : v_sel i x = v x := by
      by_contra hne
      have hHne := hy'.2.2 i hiI hne
      rw [← hvy] at hHne
      exact hHne (hv_zero y hy'.1)
    rw [hvy]
    exact hy'.2.1 i hiI hvi_eq
  let eI : Fin I.card ≃ {i : Fin k // i ∈ I} := I.equivFin.symm
  have hv_pc1 : IsPC1On v (ball xBar δ₀) := by
    refine ⟨hv_cont, I.card, fun j ↦ v_sel (eI j).1, ?_, ?_⟩
    · intro j
      exact (hv_cd_δ₁ (eI j).1 (eI j).2).mono (ball_subset_ball hδ₀_le_δ₁)
    · intro x hx
      rcases hv_cov_act x hx with ⟨i, hiI, hEq⟩
      refine ⟨eI.symm ⟨i, hiI⟩, ?_⟩
      simpa [eI] using hEq
  exact ⟨ball xBar δ₀, ball vBar r₀, v, isOpen_ball, mem_ball_self hδ₀,
    isOpen_ball, mem_ball_self hr₀, hv_pc1, hv_xBar,
    fun x hx ↦ ⟨hv_mem x hx, hv_zero x hx, hv_uniq x hx⟩⟩

end PC1ImplicitFunctionTheorem

end Papers.arxiv_2604_20988
