module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_13033.PlanarReflections

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Even Schwarz Reflection and Global Symmetries for Harmonic Graphs

Even Schwarz reflection principle for harmonic functions across vertical coordinate planes and
arbitrary vertical planes, unique continuation for harmonic graphs, the equivalence between
orthogonality of the surface unit normal to a vertical plane and vanishing normal derivative, and
global rotational and reflection symmetries for minimal-energy (`Λ = 0`) graphs, formalized in
standard Lean axioms from Section 5 of Rafael López, *"Separable surfaces that are critical
points of the Dirichlet energy"* (`arXiv:2605.13033`).

## Main declarations

* Even Schwarz reflection (reflection across an orthogonal vertical plane): `evenExtendX`,
  `evenExtendY`, `evenExtendLine`, `contDiffOn_evenExtendX`, `harmonicOnNhd_evenExtendX`,
  `harmonicOnNhd_evenExtendX_of_open`, `harmonicOnNhd_evenExtendY`,
  `harmonicOnNhd_evenExtendY_of_open`, `harmonicOnNhd_evenExtend_line`,
  `harmonicOnNhd_evenExtend_line_of_open`, `satisfiesDirichletPDE_zero_evenExtend_line`,
  `graph_evenExtendLine_reflect_invariant`, `inner_graphUpwardNormal_vertNormal_eq_zero_iff`.
* Unique continuation and global symmetries: `eqOn_of_harmonicOnNhd_of_eqOn_nonempty_open`,
  `reflectLine_odd_of_harmonicOnNhd`, `reflectLine_even_of_harmonicOnNhd`.
* Non-degenerate witness: `exists_nondegenerate_even_reflection_witness`.

## Source correspondence

* `separable-harmonic-for-arxiv.tex`, Section 5 ("Explicit examples
  of separable surfaces"), items (1) and (2), lines 478–482.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_13033

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped ContDiff Distributions Gradient Laplacian RealInnerProductSpace

/-! ### Part 1: Private half-plane, frame, and normal-reflection helpers -/

section Helpers

private lemma continuousOn_union_halfPlanes {β : Type*} [TopologicalSpace β]
    {a : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))} {w : EuclideanSpace ℝ (Fin 2) → β}
    (h1 : ContinuousOn w (U ∩ {p | a ≤ p 0})) (h2 : ContinuousOn w (U ∩ {p | p 0 ≤ a})) :
    ContinuousOn w U := by
  have hU_eq : U = (U ∩ {p | a ≤ p 0}) ∪ (U ∩ {p | p 0 ≤ a}) := by
    ext p; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hp ↦ by rcases le_total a (p 0) with h | h <;> tauto,
      fun h ↦ by rcases h with h | h <;> exact h.1⟩
  have hcl1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | a ≤ p 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hcl2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ a} :=
    isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
  rw [hU_eq]; intro p hp; refine continuousWithinAt_union.2 ⟨?_, ?_⟩
  · by_cases hp1 : a ≤ p 0
    · exact h1 p ⟨by rcases hp with h | h <;> exact h.1, hp1⟩
    · have hnc : p ∉ closure (U ∩ {q : EuclideanSpace ℝ (Fin 2) | a ≤ q 0}) := fun h ↦
        hp1 ((hcl1.closure_subset_iff.2 inter_subset_right) h)
      rw [ContinuousWithinAt, notMem_closure_iff_nhdsWithin_eq_bot.mp hnc]; exact tendsto_bot
  · by_cases hp2 : p 0 ≤ a
    · exact h2 p ⟨by rcases hp with h | h <;> exact h.1, hp2⟩
    · have hnc : p ∉ closure (U ∩ {q : EuclideanSpace ℝ (Fin 2) | q 0 ≤ a}) := fun h ↦
        hp2 ((hcl2.closure_subset_iff.2 inter_subset_right) h)
      rw [ContinuousWithinAt, notMem_closure_iff_nhdsWithin_eq_bot.mp hnc]; exact tendsto_bot

private lemma isOpen_inter_gt (a : ℝ) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    IsOpen (U ∩ {p | a < p 0}) :=
  hU.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)

private lemma isOpen_inter_lt (a : ℝ) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    IsOpen (U ∩ {p | p 0 < a}) :=
  hU.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const)

private lemma norm_pt_neg_one_zero : ‖pt (-1 : ℝ) 0‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)

private lemma inner_sub_pt_zero_one (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p - pt a 0, lineNormal (pt 0 1)⟫_ℝ = p 0 - a := by
  rw [lineNormal_pt_zero_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp

private lemma inner_sub_pt_neg_one_zero (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p - pt 0 b, lineNormal (pt (-1) 0)⟫_ℝ = p 1 - b := by
  rw [lineNormal_pt_neg_one_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]; simp

private lemma lineFrameAffine_eq_add (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1) :
    (lineFrameAffine p₀ dir hdir : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun q ↦ (lineFrameLinear dir hdir) q + p₀ := funext fun q ↦ by
  rw [lineFrameAffine_apply, lineFrameLinear_apply]; abel

private lemma contDiff_lineFrameAffine (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1) :
    ContDiff ℝ 1 (lineFrameAffine p₀ dir hdir : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)) := by
  rw [lineFrameAffine_eq_add]
  exact (lineFrameLinear dir hdir).toContinuousLinearEquiv.contDiff.add contDiff_const

private lemma hasFDerivAt_lineFrameAffine (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1)
    (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (lineFrameAffine p₀ dir hdir : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
      ((lineFrameLinear dir hdir).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) q := by
  rw [lineFrameAffine_eq_add]
  exact ((lineFrameLinear dir hdir).toContinuousLinearEquiv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.add_const p₀

private lemma lineFrameLinear_single_zero (dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1) :
    lineFrameLinear dir hdir (EuclideanSpace.single (0 : Fin 2) 1) = lineNormal dir := by
  rw [lineFrameLinear_apply]; simp

private lemma pt_zero_one_eq_single_one :
    pt (0 : ℝ) 1 = EuclideanSpace.single (1 : Fin 2) 1 := by ext i; fin_cases i <;> simp

private lemma uniqueDiffOn_inter_ge (a : ℝ) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) : UniqueDiffOn ℝ (U ∩ {p : EuclideanSpace ℝ (Fin 2) | a ≤ p 0}) := by
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp.1
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball p r ∩ {q | a ≤ q 0}
  have hB_conv : Convex ℝ B := (convex_ball p r).inter
    ((convex_Ici a).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap)
  have hB_int : (interior B).Nonempty := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let q : EuclideanSpace ℝ (Fin 2) := p + (r / 2) • e₀
    have hs : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀])
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hs, mul_one]; linarith
    have hq_gt : a < q 0 := by
      have hp2 : a ≤ p 0 := hp.2; have hq0 : q 0 = p 0 + r / 2 := by simp [q, e₀]
      linarith
    refine ⟨q, interior_maximal (fun z hz ↦ ?_) (isOpen_inter_gt a Metric.isOpen_ball)
      ⟨hq_ball, hq_gt⟩⟩
    exact And.intro hz.1 (show a ≤ z 0 from (hz.2 : a < z 0).le)
  refine (uniqueDiffWithinAt_convex hB_conv hB_int
    (subset_closure ⟨Metric.mem_ball_self hr, hp.2⟩)).mono fun z hz ↦ ?_
  dsimp only [B, mem_inter_iff, mem_ofPred_eq] at hz; exact ⟨hball hz.1, hz.2⟩

private def euclidToProdLp : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun p := WithLp.toLp 2 (p 0, p 1)
  invFun x := pt x.fst x.snd
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv x := by obtain ⟨⟨t, y⟩⟩ := x; simp
  map_add' p q := by simp [← WithLp.toLp_add]
  map_smul' c p := by simp [← WithLp.toLp_smul]
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖WithLp.toLp 2 (p 0, p 1)‖ ^ 2 = ‖p‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)

private lemma euclidToProdLp_symm_normalReflection (a : ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    euclidToProdLp.symm (TauCeti.normalReflection ℝ a x) =
      reflectX a (euclidToProdLp.symm x) := by
  change pt (TauCeti.normalReflection ℝ a x).fst (TauCeti.normalReflection ℝ a x).snd =
    reflectX a (pt x.fst x.snd)
  simp [reflectX_def]

private lemma grad_comp_normalReflection {a : ℝ} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hfeven : ∀ y, f (TauCeti.normalReflection ℝ a y) = f y)
    (hdfx : DifferentiableAt ℝ f x)
    (hdfρ : DifferentiableAt ℝ f (TauCeti.normalReflection ℝ a x)) :
    ∇ f (TauCeti.normalReflection ℝ a x) = TauCeti.normalLinearReflection ℝ (∇ f x) := by
  let ρ := TauCeti.normalReflection ℝ a; let R := TauCeti.normalLinearReflection ℝ
  refine ext_inner_right ℝ fun v ↦ ?_
  have hfd := hdfρ.hasFDerivAt.comp x (TauCeti.hasFDerivAt_normalReflection a x)
  rw [show f ∘ ρ = f from funext hfeven] at hfd
  have hRv := congrArg (fun L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ ↦ L (R v)) (hdfx.hasFDerivAt.unique hfd)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, R,
    TauCeti.normalLinearReflection_normalLinearReflection] at hRv
  rw [inner_gradient_left, ← hRv, ← inner_gradient_left,
    TauCeti.inner_normalLinearReflection_left_eq_right]

private lemma error_term_tendsto_zero {a : ℝ} {U : TopologicalSpace.Opens (WithLp 2 (ℝ × ℝ))}
    {ψ : 𝓓(U, ℝ)} {w : WithLp 2 (ℝ × ℝ) → ℝ} (hw_cd1 : ContDiffOn ℝ 1 w U)
    (hw_bd : ∀ x ∈ (U : Set (WithLp 2 (ℝ × ℝ))), x.fst = a → (∇ w x).fst = 0) :
    Tendsto (fun n : ℕ ↦ ∫ x : WithLp 2 (ℝ × ℝ), (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x *
        fderiv ℝ (TauCeti.normalCutoff a ((n : ℝ) + 1)) x (∇ w x)) atTop (𝓝 0) := by
  let K : Set (WithLp 2 (ℝ × ℝ)) := tsupport (ψ : WithLp 2 (ℝ × ℝ) → ℝ)
  have hKc : IsCompact K := ψ.hasCompactSupport; have hKU : K ⊆ U := ψ.tsupport_subset
  obtain ⟨Mψ, hMψ⟩ := hKc.exists_bound_of_continuousOn ψ.continuous.continuousOn
  let Bψ : ℝ := max Mψ 0; have hBψ0 : 0 ≤ Bψ := le_max_right _ _
  have hMψ' : ∀ x : WithLp 2 (ℝ × ℝ), |(ψ : WithLp 2 (ℝ × ℝ) → ℝ) x| ≤ Bψ := fun x ↦ by
    by_cases hx : x ∈ K
    · exact ((Real.norm_eq_abs _).symm ▸ hMψ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact hBψ0
  have hdst : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨Cσ, hCσ⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hdst.continuousOn (s := Icc (0 : ℝ) 1)
  have hCσ0 : 0 ≤ Cσ := (norm_nonneg _).trans (hCσ 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨R, hRpos, hKR⟩ : ∃ R > 0, K ⊆ Metric.closedBall 0 R := by
    obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall 0
    exact ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  have hGcont : ContinuousOn (fun x : WithLp 2 (ℝ × ℝ) ↦ (∇ w x).fst) U :=
    (WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp_continuousOn
      ((InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × ℝ))).symm.continuous.comp_continuousOn
        (hw_cd1.continuousOn_fderiv_of_isOpen U.isOpen le_rfl))
  have hunif : ∀ η > 0, ∃ δ > 0, ∀ x ∈ K, |x.fst - a| < δ → |(∇ w x).fst| < η := by
    intro η hη; let A : Set (WithLp 2 (ℝ × ℝ)) := {x ∈ K | x.fst = a}
    have hloc : ∀ p ∈ A, ∃ r > 0, Metric.ball p r ⊆ U ∧
        ∀ q ∈ Metric.ball p r, |(∇ w q).fst| < η := fun p hp ↦ by
      have hpU : p ∈ (U : Set _) := hKU hp.1
      obtain ⟨r₁, hr₁, hballU⟩ := Metric.isOpen_iff.mp U.isOpen p hpU
      have hcat : ContinuousWithinAt (fun x : WithLp 2 (ℝ × ℝ) ↦ (∇ w x).fst) U p := hGcont p hpU
      rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (U.isOpen.mem_nhds hpU)] at hcat
      obtain ⟨r₂, hr₂, hballG⟩ := Metric.continuousAt_iff.mp hcat η hη
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (Metric.ball_subset_ball (min_le_left _ _)).trans hballU,
        fun q hq ↦ ?_⟩
      simpa [hw_bd p hpU hp.2, Real.dist_eq] using hballG (lt_of_lt_of_le hq (min_le_right _ _))
    choose r hrpos hrU hrG using fun (p : A) ↦ hloc p.1 p.2
    let V : Set (WithLp 2 (ℝ × ℝ)) := ⋃ p : A, Metric.ball p.1 (r p)
    have hAV : A ⊆ V := fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (hrpos ⟨p, hp⟩)⟩
    have hVG : ∀ q ∈ V, |(∇ w q).fst| < η := fun q hq ↦ by
      obtain ⟨p, hp⟩ := mem_iUnion.1 hq; exact hrG p q hp
    let D : Set (WithLp 2 (ℝ × ℝ)) := K \ V
    by_cases hDne : D.Nonempty
    · obtain ⟨q₀, hq₀D, hq₀min⟩ :=
        (hKc.diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)).exists_isMinOn hDne
          (continuous_abs.comp ((WithLp.fstL 2 ℝ ℝ ℝ).continuous.sub continuous_const)).continuousOn
      have hq₀_ne : q₀.fst ≠ a := fun heq ↦ hq₀D.2 (hAV ⟨hq₀D.1, heq⟩)
      refine ⟨|q₀.fst - a|, abs_pos.mpr (sub_ne_zero.mpr hq₀_ne), fun x hxK hxδ ↦ ?_⟩
      by_cases hxV : x ∈ V
      · exact hVG x hxV
      · exact False.elim ((isMinOn_iff.mp hq₀min x ⟨hxK, hxV⟩).not_gt hxδ)
    · rw [not_nonempty_iff_eq_empty] at hDne
      refine ⟨1, zero_lt_one, fun x hxK _ ↦ hVG x ?_⟩
      by_contra hxV; have hmem : x ∈ D := ⟨hxK, hxV⟩; rw [hDne] at hmem; exact hmem
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (2 * (2 * R * Bψ * Cσ + 1)); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδG⟩ := hunif η hη; obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2n_lt : 2 / ((n : ℝ) + 1) < δ := by
    have hN' : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast le_trans hn (Nat.le_succ n)
    have hlt : 2 / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN hN'
    rwa [div_lt_iff₀ hδ, mul_comm, ← div_lt_iff₀ hn1_pos] at hlt
  let F : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦
    (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x * fderiv ℝ (TauCeti.normalCutoff a ((n : ℝ) + 1)) x (∇ w x)
  have hF_supp : ∀ x, x ∉ K → F x = 0 := fun x hx ↦ by
    simp [F, image_eq_zero_of_notMem_tsupport hx]
  have hF_deriv : ∀ x, F x = (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x *
      (deriv Real.smoothTransition (((n : ℝ) + 1) * (x.fst - a) - 1) *
        ((n : ℝ) + 1) * (∇ w x).fst) := fun x ↦ by
    simp only [F, (TauCeti.hasFDerivAt_normalCutoff a ((n : ℝ) + 1) x).fderiv,
      smul_apply, WithLp.fstL_apply, smul_eq_mul]
  have hF_cont : Continuous F := by
    have h1 : Continuous fun x : WithLp 2 (ℝ × ℝ) ↦
        deriv Real.smoothTransition (((n : ℝ) + 1) * (x.fst - a) - 1) * ((n : ℝ) + 1) :=
      (hdst.comp ((continuous_const.mul
        ((WithLp.fstL 2 ℝ ℝ ℝ).continuous.sub continuous_const)).sub continuous_const)).mul
        continuous_const
    have hcont_on_K : ContinuousOn (fun x : WithLp 2 (ℝ × ℝ) ↦
        (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x * (∇ w x).fst) U := ψ.continuous.continuousOn.mul hGcont
    rw [continuous_iff_continuousAt]; intro x
    by_cases hxK : x ∈ K
    · refine ((hcont_on_K.continuousAt (U.isOpen.mem_nhds (hKU hxK))).mul h1.continuousAt).congr
        (Eventually.of_forall fun y ↦ ?_)
      change ((ψ : WithLp 2 (ℝ × ℝ) → ℝ) y * (∇ w y).fst) *
          (deriv Real.smoothTransition (((n : ℝ) + 1) * (y.fst - a) - 1) * ((n : ℝ) + 1)) = F y
      rw [hF_deriv y]; ring
    · exact continuousAt_const.congr (eventually_of_mem
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hxK) fun y hy ↦ (hF_supp y hy).symm)
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport
    (ψ.hasCompactSupport.mono' fun x hx ↦ subset_tsupport _ (fun h0 :
      (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x = 0 ↦ hx (by simp only [F, h0, zero_mul])))
  let I : Set ℝ := Icc (a + 1 / ((n : ℝ) + 1)) (a + 2 / ((n : ℝ) + 1)); let J : Set ℝ := Icc (-R) R
  let Cbound : ℝ := Bψ * Cσ * ((n : ℝ) + 1) * η
  let maj : ℝ × ℝ → ℝ := (I ×ˢ J).indicator fun _ ↦ Cbound
  have hmaj_int : Integrable maj := IntegrableOn.integrable_indicator
    (integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod]
                            exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne))
    (measurableSet_Icc.prod measurableSet_Icc)
  have hF_prod_int : Integrable (fun z : ℝ × ℝ ↦ ‖F (WithLp.toLp 2 z)‖) :=
    (WithLp.volume_preserving_toLp ℝ ℝ).integrable_comp hF_int.norm.aestronglyMeasurable |>.mpr
      hF_int.norm
  have hle_maj : ∀ z : ℝ × ℝ, ‖F (WithLp.toLp 2 z)‖ ≤ maj z := fun z ↦ by
    have hmaj_nonneg : 0 ≤ maj z := indicator_nonneg (fun _ _ ↦ by positivity) z
    by_cases hzK : WithLp.toLp 2 z ∈ K
    swap; · simpa [hF_supp _ hzK] using hmaj_nonneg
    by_cases hlt0 : ((n : ℝ) + 1) * (z.1 - a) - 1 < 0
    · rw [hF_deriv, WithLp.toLp_fst, Real.smoothTransition.deriv_of_neg hlt0]
      simpa using hmaj_nonneg
    by_cases hgt1 : 1 < ((n : ℝ) + 1) * (z.1 - a) - 1
    · rw [hF_deriv, WithLp.toLp_fst, Real.smoothTransition.deriv_of_one_lt hgt1]
      simpa using hmaj_nonneg
    push Not at hlt0 hgt1
    have hzI : z.1 ∈ I := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ z.1 - a := (div_le_iff₀ hn1_pos).2 (by linarith)
      have h2 : z.1 - a ≤ 2 / ((n : ℝ) + 1) := (le_div_iff₀ hn1_pos).2 (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hzJ : z.2 ∈ J := by
      have hnorm : ‖WithLp.toLp 2 z‖ ≤ R := by simpa [dist_zero_right] using hKR hzK
      exact abs_le.mp (by
        simpa [Real.norm_eq_abs] using (WithLp.norm_snd_le ℝ (WithLp.toLp 2 z)).trans hnorm)
    rw [show maj z = Cbound by exact indicator_of_mem (Set.mk_mem_prod hzI hzJ) _,
      hF_deriv, WithLp.toLp_fst]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hn1_pos]
    have h1 : |(ψ : WithLp 2 (ℝ × ℝ) → ℝ) (WithLp.toLp 2 z)| ≤ Bψ := hMψ' _
    have h2 : |deriv Real.smoothTransition (((n : ℝ) + 1) * (z.1 - a) - 1)| ≤ Cσ := by
      simpa [Real.norm_eq_abs] using hCσ _ ⟨hlt0, hgt1⟩
    have h3 : |(∇ w (WithLp.toLp 2 z)).fst| ≤ η := by
      refine (hδG (WithLp.toLp 2 z) hzK ?_).le
      rw [WithLp.toLp_fst, abs_of_nonneg (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos one_pos hn1_pos; linarith [hzI.1])]
      exact lt_of_le_of_lt (by linarith [hzI.2]) h2n_lt
    calc |(ψ : WithLp 2 (ℝ × ℝ) → ℝ) (WithLp.toLp 2 z)| *
          (|deriv Real.smoothTransition (((n : ℝ) + 1) * (z.1 - a) - 1)| *
            ((n : ℝ) + 1) * |(∇ w (WithLp.toLp 2 z)).fst|)
        ≤ Bψ * (Cσ * ((n : ℝ) + 1) * η) := by gcongr
      _ = Cbound := by ring
  have hint_maj : ∫ z : ℝ × ℝ, maj z = 2 * R * Bψ * Cσ * η := by
    rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc), Measure.volume_eq_prod,
      setIntegral_const, smul_eq_mul, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    have hI : (volume I).toReal = 1 / ((n : ℝ) + 1) := by
      rw [Real.volume_Icc, show a + 2 / ((n : ℝ) + 1) - (a + 1 / ((n : ℝ) + 1)) =
        1 / ((n : ℝ) + 1) by ring, ENNReal.toReal_ofReal (by positivity)]
    have hJ : (volume J).toReal = 2 * R := by
      rw [Real.volume_Icc, show R - -R = 2 * R by ring, ENNReal.toReal_ofReal (by positivity)]
    change (volume I).toReal * (volume J).toReal * Cbound = _
    rw [hI, hJ]; dsimp only [Cbound]; field_simp [hn1_pos.ne']
  rw [dist_zero_right, Real.norm_eq_abs]
  calc |∫ x, F x| ≤ ∫ x, ‖F x‖ := abs_integral_le_integral_abs
    _ = ∫ z : ℝ × ℝ, ‖F (WithLp.toLp 2 z)‖ := by
        rw [← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
          (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding (fun x ↦ ‖F x‖)]
    _ ≤ ∫ z : ℝ × ℝ, maj z := integral_mono hF_prod_int hmaj_int hle_maj
    _ = 2 * R * Bψ * Cσ * η := hint_maj
    _ < ε := by
        dsimp [η]; have hden : 0 < 2 * (2 * R * Bψ * Cσ + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith

private lemma harmonicOnNhd_even_of_contDiffOn_normalHalfSpace
    {a : ℝ} {U : TopologicalSpace.Opens (WithLp 2 (ℝ × ℝ))}
    (hUsym : ∀ x ∈ (U : Set (WithLp 2 (ℝ × ℝ))), TauCeti.normalReflection ℝ a x ∈ (U : Set _))
    {w : WithLp 2 (ℝ × ℝ) → ℝ} (hweven : ∀ x, w (TauCeti.normalReflection ℝ a x) = w x)
    (hw_cd1 : ContDiffOn ℝ 1 w U)
    (hw_harm : HarmonicOnNhd w (U ⊓ TauCeti.normalHalfSpace a : TopologicalSpace.Opens _))
    (hw_bd : ∀ x ∈ (U : Set (WithLp 2 (ℝ × ℝ))), x.fst = a → (∇ w x).fst = 0) :
    HarmonicOnNhd w U := by
  rw [TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) hw_cd1.continuousOn,
    TauCeti.weaklyHarmonicOn_iff]
  refine ⟨hw_cd1.continuousOn.locallyIntegrableOn U.isOpen.measurableSet, fun φ ↦ ?_⟩
  let ρ := TauCeti.normalReflection ℝ a
  have hφρ_supp : tsupport (fun x ↦ (φ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ x)) ⊆ U := by
    have hfun : (fun x ↦ (φ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ x)) =
        (φ : WithLp 2 (ℝ × ℝ) → ℝ) ∘ ρ.toHomeomorph := rfl
    intro x hx; rw [hfun, tsupport_comp_eq_preimage] at hx
    simpa only [AffineIsometryEquiv.coe_toHomeomorph, ρ,
      TauCeti.normalReflection_normalReflection] using hUsym (ρ x) (φ.tsupport_subset hx)
  let φρ : 𝓓(U, ℝ) :=
    ⟨fun x ↦ (φ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ x),
      φ.contDiff.comp (TauCeti.contDiff_normalReflection a),
      φ.hasCompactSupport.comp_homeomorph ρ.toHomeomorph, hφρ_supp⟩
  let ψ : 𝓓(U, ℝ) := φ + φρ
  have hψ_even : ∀ x, (ψ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ x) = (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x := fun x ↦ by
    change (φ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ x) + (φ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ (ρ x)) =
      (φ : WithLp 2 (ℝ × ℝ) → ℝ) x + (φ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ x)
    rw [TauCeti.normalReflection_normalReflection, add_comm]
  have hswap : ∫ x, Δ (φ : WithLp 2 (ℝ × ℝ) → ℝ) x • w x =
      ∫ x, Δ (φρ : WithLp 2 (ℝ × ℝ) → ℝ) x • w x := by
    rw [← TauCeti.integral_comp_normalReflection a
      (fun x ↦ Δ (φ : WithLp 2 (ℝ × ℝ) → ℝ) x • w x)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hΔ : Δ (φρ : WithLp 2 (ℝ × ℝ) → ℝ) x = Δ (φ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ x) := by
      change Δ ((φ : WithLp 2 (ℝ × ℝ) → ℝ) ∘ ρ) x = Δ (φ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ x)
      exact congrFun
        (TauCeti.laplacian_comp_affineIsometryEquiv_right ρ (φ : WithLp 2 (ℝ × ℝ) → ℝ)) x
    change Δ (φ : WithLp 2 (ℝ × ℝ) → ℝ) (ρ x) • w (ρ x) =
      Δ (φρ : WithLp 2 (ℝ × ℝ) → ℝ) x • w x
    rw [hΔ, hweven x]
  have htwo : 2 * ∫ x, Δ (φ : WithLp 2 (ℝ × ℝ) → ℝ) x • w x =
      ∫ x, Δ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x • w x := by
    have hψΔ : ∀ x, Δ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x =
        Δ (φ : WithLp 2 (ℝ × ℝ) → ℝ) x + Δ (φρ : WithLp 2 (ℝ × ℝ) → ℝ) x := fun x ↦ by
      change Δ ((φ : WithLp 2 (ℝ × ℝ) → ℝ) + (φρ : WithLp 2 (ℝ × ℝ) → ℝ)) x = _
      exact (φ.contDiff.contDiffAt.of_le (by simp)).laplacian_add
        (φρ.contDiff.contDiffAt.of_le (by simp))
    have hi1 : Integrable (fun x ↦ Δ (φ : WithLp 2 (ℝ × ℝ) → ℝ) x • w x) volume := by
      simpa [TestFunction.laplacianCLM_apply] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ (WithLp 2 (ℝ × ℝ)) 𝓓(U, ℝ) φ)
          (hw_cd1.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
    have hi2 : Integrable (fun x ↦ Δ (φρ : WithLp 2 (ℝ × ℝ) → ℝ) x • w x) volume := by
      simpa [TestFunction.laplacianCLM_apply] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ (WithLp 2 (ℝ × ℝ)) 𝓓(U, ℝ) φρ)
          (hw_cd1.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
    simp_rw [hψΔ, add_smul]; rw [integral_add hi1 hi2, ← hswap, two_mul]
  have hw_weak : TauCeti.HasWeakFDerivOn volume U w fun x ↦ innerSL ℝ (∇ w x) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hw_cd1
  have hgreen := hw_weak.integral_laplacian_smul_eq_neg_integral_inner ψ
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ ⟪∇ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x, ∇ w x⟫_ℝ
  have hg_sym : ∀ x ∈ (U : Set (WithLp 2 (ℝ × ℝ))), g (ρ x) = g x := fun x hx ↦ by
    have hψ_grad := grad_comp_normalReflection hψ_even
      (ψ.contDiff.differentiable (by simp) x) (ψ.contDiff.differentiable (by simp) (ρ x))
    have hw_grad := grad_comp_normalReflection hweven
      ((hw_cd1.differentiableOn one_ne_zero).differentiableAt (U.isOpen.mem_nhds hx))
      ((hw_cd1.differentiableOn one_ne_zero).differentiableAt (U.isOpen.mem_nhds (hUsym x hx)))
    change ⟪∇ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) (TauCeti.normalReflection ℝ a x),
      ∇ w (TauCeti.normalReflection ℝ a x)⟫_ℝ = ⟪∇ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x, ∇ w x⟫_ℝ
    rw [hψ_grad, hw_grad]; exact (TauCeti.normalLinearReflection ℝ).inner_map_map _ _
  have hg_supp : ∀ x, x ∉ (U : Set _) → g x = 0 := fun x hx ↦ by
    have h0 := TauCeti.gradient_of_notMem_tsupport
      (fun h ↦ hx (ψ.tsupport_subset h) : x ∉ tsupport (ψ : WithLp 2 (ℝ × ℝ) → ℝ))
    simp [g, h0]
  have hwg : ContinuousOn (∇ w) U :=
    (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × ℝ))).symm.continuous.comp_continuousOn
      (hw_cd1.continuousOn_fderiv_of_isOpen U.isOpen le_rfl)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ (U : Set _)
    · exact ((ψ.contDiff.of_le (by simp)).continuous_gradient one_ne_zero).continuousAt.inner
        (hwg.continuousAt (U.isOpen.mem_nhds hx))
    · have hnot : x ∉ tsupport (ψ : WithLp 2 (ℝ × ℝ) → ℝ) := fun h ↦ hx (ψ.tsupport_subset h)
      exact (continuousAt_const (y := (0 : ℝ))).congr
        (eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy ↦ by
          have h0 : ∇ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) y = 0 := TauCeti.gradient_of_notMem_tsupport hy
          simp [g, h0])
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport
    (ψ.hasCompactSupport.gradient.mono' fun x hx ↦ subset_tsupport _ (fun h0 ↦
      hx (by simp only [g, h0, inner_zero_left])))
  let H := TauCeti.normalHalfSpace (E := ℝ) a
  have hg_split : ∫ x, g x = (2 : ℝ) • ∫ x in (U : Set _) ∩ (H : Set _), g x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_supp]
    exact TauCeti.setIntegral_eq_two_smul_setIntegral_inter_normalHalfSpace
      U.isOpen.measurableSet hUsym hg_sym hg_int.integrableOn
  have hint_half : ∫ x in (U : Set _) ∩ (H : Set _), g x = 0 := by
    let UH : TopologicalSpace.Opens (WithLp 2 (ℝ × ℝ)) := U ⊓ H
    let η : ℕ → WithLp 2 (ℝ × ℝ) → ℝ := fun n ↦ TauCeti.normalCutoff a ((n : ℝ) + 1)
    let F : ℕ → WithLp 2 (ℝ × ℝ) → ℝ := fun n x ↦
      (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x * fderiv ℝ (η n) x (∇ w x)
    have hint_eq : ∀ n : ℕ, ∫ x, η n x * g x = -∫ x, F n x := fun n ↦ by
      have hθ_supp : tsupport (η n * (ψ : WithLp 2 (ℝ × ℝ) → ℝ)) ⊆ (UH : Set _) :=
        subset_inter (tsupport_mul_subset_right.trans ψ.tsupport_subset)
          (tsupport_mul_subset_left.trans (TauCeti.tsupport_normalCutoff_subset a (by positivity)))
      let θ : 𝓓(UH, ℝ) :=
        ⟨η n * (ψ : WithLp 2 (ℝ × ℝ) → ℝ), (TauCeti.contDiff_normalCutoff a _).mul ψ.contDiff,
          ψ.hasCompactSupport.mul_left, hθ_supp⟩
      have h1 := hw_harm.integral_laplacian_smul_eq_zero (μ := volume) θ
      have h2 := ((hw_weak.mono inf_le_left).integral_laplacian_smul_eq_neg_integral_inner θ).symm
      rw [h1, neg_eq_zero] at h2
      have hsum_eq : (fun x ↦ η n x * g x + F n x) =
          fun x ↦ ⟪∇ (θ : WithLp 2 (ℝ × ℝ) → ℝ) x, ∇ w x⟫_ℝ := funext fun x ↦ by
        have hfd_mul : fderiv ℝ (η n * (ψ : WithLp 2 (ℝ × ℝ) → ℝ)) x =
            η n x • fderiv ℝ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x +
              (ψ : WithLp 2 (ℝ × ℝ) → ℝ) x • fderiv ℝ (η n) x :=
          fderiv_mul ((TauCeti.contDiff_normalCutoff a _).differentiable (by simp) x)
            (ψ.contDiff.differentiable (by simp) x)
        change η n x * g x + F n x = ⟪∇ (η n * (ψ : WithLp 2 (ℝ × ℝ) → ℝ)) x, ∇ w x⟫_ℝ
        dsimp only [F, g]; rw [inner_gradient_left]; symm
        rw [real_inner_comm, inner_gradient_right, conj_trivial, hfd_mul, add_apply,
          smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      have hsum_cont : Continuous (fun x ↦ η n x * g x + F n x) := by
        rw [hsum_eq, continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ (UH : Set _)
        · exact ((θ.contDiff.of_le (by simp)).continuous_gradient one_ne_zero).continuousAt.inner
            (hwg.continuousAt (U.isOpen.mem_nhds hx.1))
        · have hnot : x ∉ tsupport (θ : WithLp 2 (ℝ × ℝ) → ℝ) := fun h ↦ hx (θ.tsupport_subset h)
          exact (continuousAt_const (y := (0 : ℝ))).congr
            (eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy ↦ by
              have h0 : ∇ (θ : WithLp 2 (ℝ × ℝ) → ℝ) y = 0 := TauCeti.gradient_of_notMem_tsupport hy
              simp [h0])
      have hsum_int : Integrable (fun x ↦ η n x * g x + F n x) := by
        refine hsum_cont.integrable_of_hasCompactSupport ?_
        rw [hsum_eq]
        exact θ.hasCompactSupport.gradient.mono' fun x hx ↦ subset_tsupport _ (fun h0 ↦
          hx (by simp only [h0, inner_zero_left]))
      have hηg_int : Integrable (fun x ↦ η n x * g x) :=
        hg_int.bdd_mul (TauCeti.contDiff_normalCutoff a _).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (TauCeti.normalCutoff_nonneg a _ x)]
            exact TauCeti.normalCutoff_le_one a _ x)
      have hF_int : Integrable (F n) := (hsum_int.sub hηg_int).congr (ae_of_all _ fun x ↦ by simp)
      have hzero_sum : ∫ x, η n x * g x + F n x = 0 := by rw [hsum_eq]; exact h2
      rw [integral_add hηg_int hF_int] at hzero_sum; linarith
    have hlim1 : Tendsto (fun n : ℕ ↦ ∫ x, η n x * g x) atTop
        (𝓝 (∫ x in (U : Set _) ∩ (H : Set _), g x)) := by
      let gH := (H : Set (WithLp 2 (ℝ × ℝ))).indicator g
      have hgH_lim := TauCeti.tendsto_integral_normalCutoff_mul
        (hg_int.indicator H.isOpen.measurableSet) (fun x hx ↦ indicator_of_notMem hx g)
      have hgoal : ∫ x, gH x = ∫ x in (U : Set _) ∩ (H : Set _), g x := by
        rw [← integral_indicator (U.isOpen.measurableSet.inter H.isOpen.measurableSet)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hxH : x ∈ (H : Set _)
        · by_cases hxU : x ∈ (U : Set _)
          · simp [gH, hxH, hxU]
          · simp [gH, hxH, hxU, hg_supp x hxU]
        · simp [gH, hxH]
      have hcongr : ∀ n : ℕ, ∫ x, η n x * gH x = ∫ x, η n x * g x := fun n ↦ by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hxH : x ∈ (H : Set _)
        · simp [gH, hxH]
        · have hxle : ¬ a < x.fst := fun h ↦ hxH ((TauCeti.mem_normalHalfSpace a x).2 h)
          have hη0 : η n x = 0 := TauCeti.normalCutoff_eq_zero (by
            have h1 : ((n : ℝ) + 1) * (x.fst - a) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (not_lt.1 hxle))
            linarith)
          simp [η, hη0]
      refine hgoal ▸ (hgH_lim.congr fun n ↦ ?_); simpa only [η] using hcongr n
    have hlim_neg : Tendsto (fun n : ℕ ↦ -∫ x, F n x) atTop (𝓝 0) := by
      simpa using (error_term_tendsto_zero (ψ := ψ) hw_cd1 hw_bd).neg
    exact tendsto_nhds_unique hlim1 (hlim_neg.congr fun n ↦ (hint_eq n).symm)
  have hzero : 2 * ∫ x, Δ (φ : WithLp 2 (ℝ × ℝ) → ℝ) x • w x = 0 := by
    rw [htwo, hgreen, hg_split, hint_half, smul_zero, neg_zero]
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

end Helpers

/-! ### Part 2: Even Schwarz reflection (reflection across an orthogonal vertical plane) -/

section EvenSchwarzReflection

/-- Even extension across `x = a`. -/
def evenExtendX (a : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if a ≤ p 0 then u p else u (reflectX a p)

theorem evenExtendX_def (a : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evenExtendX a u p = if a ≤ p 0 then u p else u (reflectX a p) := by rfl

@[simp] theorem evenExtendX_of_le (a : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : a ≤ p 0) : evenExtendX a u p = u p := by
  simp [evenExtendX, hp]

theorem evenExtendX_of_lt (a : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 < a) :
    evenExtendX a u p = u (reflectX a p) := by simp [evenExtendX, not_le.mpr hp]

@[simp] theorem evenExtendX_reflectX (a : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : evenExtendX a u (reflectX a p) = evenExtendX a u p := by
  rcases lt_trichotomy a (p 0) with hlt | heq | hgt
  · have h1 : reflectX a p 0 < a := by simp only [reflectX_zero]; linarith
    rw [evenExtendX_of_lt a u h1, evenExtendX_of_le a u hlt.le, reflectX_reflectX]
  · rw [(reflectX_eq_self_iff a p).2 heq.symm]
  · have h1 : a ≤ reflectX a p 0 := by simp only [reflectX_zero]; linarith
    rw [evenExtendX_of_le a u h1, evenExtendX_of_lt a u hgt]

/-- Even extension across `y = b`. -/
def evenExtendY (b : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if b ≤ p 1 then u p else u (reflectY b p)

theorem evenExtendY_def (b : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evenExtendY b u p = if b ≤ p 1 then u p else u (reflectY b p) := by rfl

@[simp] theorem evenExtendY_of_le (b : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : b ≤ p 1) : evenExtendY b u p = u p := by
  simp [evenExtendY, hp]

theorem evenExtendY_of_lt (b : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 < b) :
    evenExtendY b u p = u (reflectY b p) := by simp [evenExtendY, not_le.mpr hp]

@[simp] theorem evenExtendY_reflectY (b : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : evenExtendY b u (reflectY b p) = evenExtendY b u p := by
  rcases lt_trichotomy b (p 1) with hlt | heq | hgt
  · have h1 : reflectY b p 1 < b := by simp only [reflectY_one]; linarith
    rw [evenExtendY_of_lt b u h1, evenExtendY_of_le b u hlt.le, reflectY_reflectY]
  · rw [(reflectY_eq_self_iff b p).2 heq.symm]
  · have h1 : b ≤ reflectY b p 1 := by simp only [reflectY_one]; linarith
    rw [evenExtendY_of_le b u h1, evenExtendY_of_lt b u hgt]

/-- Even extension across the vertical plane over `{p₀ + t • dir | t : ℝ}`. -/
def evenExtendLine (p₀ dir : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ then u p else u (reflectLine p₀ dir p)

theorem evenExtendLine_def (p₀ dir : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    evenExtendLine p₀ dir u p =
      if 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ then u p else u (reflectLine p₀ dir p) := by rfl

@[simp] theorem evenExtendLine_of_nonneg (p₀ dir : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ) : evenExtendLine p₀ dir u p = u p := by
  simp [evenExtendLine, hp]

theorem evenExtendLine_of_neg (p₀ dir : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ⟪p - p₀, lineNormal dir⟫_ℝ < 0) :
    evenExtendLine p₀ dir u p = u (reflectLine p₀ dir p) := by
  simp [evenExtendLine, not_le.mpr hp]

private lemma evenExtendLine_comp_lineFrameAffine {p₀ dir : EuclideanSpace ℝ (Fin 2)}
    (hdir : ‖dir‖ = 1) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    evenExtendLine p₀ dir u (lineFrameAffine p₀ dir hdir q) =
      evenExtendX 0 (u ∘ lineFrameAffine p₀ dir hdir) q := by
  dsimp only [evenExtendLine, evenExtendX, Function.comp_apply]
  rw [inner_lineFrameAffine_sub, lineFrameAffine_reflectX]

@[simp] theorem evenExtendLine_reflectLine {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    evenExtendLine p₀ dir u (reflectLine p₀ dir p) = evenExtendLine p₀ dir u p := by
  let E := lineFrameAffine p₀ dir hdir
  obtain ⟨q, rfl⟩ : ∃ q, E q = p := ⟨E.symm p, E.apply_symm_apply p⟩
  rw [← lineFrameAffine_reflectX, evenExtendLine_comp_lineFrameAffine,
    evenExtendLine_comp_lineFrameAffine, evenExtendX_reflectX]

@[simp] theorem evenExtendLine_pt_zero_one (a : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evenExtendLine (pt a 0) (pt 0 1) u p = evenExtendX a u p := by
  simp only [evenExtendLine, inner_sub_pt_zero_one, sub_nonneg, reflectLine_pt_zero_one,
    evenExtendX]

@[simp] theorem evenExtendLine_pt_neg_one_zero (b : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evenExtendLine (pt 0 b) (pt (-1) 0) u p = evenExtendY b u p := by
  simp only [evenExtendLine, inner_sub_pt_neg_one_zero, sub_nonneg, reflectLine_pt_neg_one_zero,
    evenExtendY]

/-- Orthogonality equivalence: the graphical unit normal at `(p, φ p)` is orthogonal to the
horizontal normal `(lineNormal dir, 0)` of the vertical plane over `{p₀ + t • dir | t : ℝ}` iff
the directional derivative `fderiv ℝ φ p (lineNormal dir)` vanishes. -/
theorem inner_graphUpwardNormal_vertNormal_eq_zero_iff
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ p) (dir : EuclideanSpace ℝ (Fin 2)) :
    ⟪TauCeti.graphUpwardNormal φ p,
        WithLp.toLp 2 ![lineNormal dir 0, lineNormal dir 1, 0]⟫_ℝ = 0 ↔
      fderiv ℝ φ p (lineNormal dir) = 0 := by
  have hinner :
      ⟪TauCeti.graphUpwardNormal φ p,
          WithLp.toLp 2 ![lineNormal dir 0, lineNormal dir 1, 0]⟫_ℝ =
        -(TauCeti.graphAreaElement φ p)⁻¹ * fderiv ℝ φ p (lineNormal dir) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    have h0 : TauCeti.graphUpwardNormal φ p 0 =
        -(TauCeti.graphAreaElement φ p)⁻¹ * (∇ φ p) 0 :=
      TauCeti.graphUpwardNormal_castSucc φ p (0 : Fin 2)
    have h1 : TauCeti.graphUpwardNormal φ p 1 =
        -(TauCeti.graphAreaElement φ p)⁻¹ * (∇ φ p) 1 :=
      TauCeti.graphUpwardNormal_castSucc φ p (1 : Fin 2)
    have h2 : TauCeti.graphUpwardNormal φ p 2 = (TauCeti.graphAreaElement φ p)⁻¹ :=
      TauCeti.graphUpwardNormal_last φ p
    have hgrad : fderiv ℝ φ p (lineNormal dir) =
        (∇ φ p) 0 * lineNormal dir 0 + (∇ φ p) 1 * lineNormal dir 1 := by
      rw [← hφ.hasFDerivAt.fderiv, ← inner_gradient_left,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial]; ring
    simp [h0, h1, h2, hgrad]; ring
  rw [hinner, mul_eq_zero, neg_eq_zero, inv_eq_zero,
    or_iff_right (TauCeti.graphAreaElement_ne_zero φ p)]

/-- The even reflection `evenExtendX a u` is `C¹` on `U` when `u` is `C¹` on `U ∩ {a ≤ p 0}`
with vanishing normal derivative on `U ∩ {p 0 = a}`. -/
theorem contDiffOn_evenExtendX {a : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hUsym : ∀ p ∈ U, reflectX a p ∈ U)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (huc : ContDiffOn ℝ 1 u (U ∩ {p | a ≤ p 0}))
    (hun : ∀ p ∈ U, p 0 = a →
      fderivWithin ℝ u (U ∩ {q | a ≤ q 0}) p (EuclideanSpace.single 0 1) = 0) :
    ContDiffOn ℝ 1 (evenExtendX a u) U := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := U ∩ {p | a ≤ p 0}
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fderivWithin ℝ u S
  have hL_cont : ContinuousOn L S :=
    huc.continuousOn_fderivWithin (uniqueDiffOn_inter_ge a hU) le_rfl
  have hL_deriv : ∀ p ∈ S, HasFDerivWithinAt u (L p) S p := fun p hp ↦
    ((huc.differentiableOn one_ne_zero) p hp).hasFDerivWithinAt
  let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    reflectXLinear.toContinuousLinearEquiv
  let w := evenExtendX a u
  let Lw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun p ↦
    if a ≤ p 0 then L p else (L (reflectX a p)).comp R
  have hcomp_R_eq : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ U → p 0 = a → (L p).comp R = L p := by
    intro p hpU hpa; ext v
    have hv : v - R v = (2 * v 0) • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext i; fin_cases i
      · simp [R]; ring
      · simp [R]
    have h0 : L p v - L p (R v) = 0 := by
      rw [← map_sub, hv, map_smul, smul_eq_mul, hun p hpU hpa, mul_zero]
    rw [ContinuousLinearMap.comp_apply]; linarith
  have hrx_cont : Continuous (reflectX a) := by
    simpa only [← funext (reflectXAffine_apply a)] using (reflectXAffine a).continuous
  have hw_fderiv : ∀ p ∈ U, HasFDerivAt w (Lw p) p := by
    intro p hpU
    have hrefl_fd : HasFDerivAt (reflectX a) R p := by
      have heq : reflectX a = fun q ↦ reflectXLinear q + pt (2 * a) 0 := by
        ext q i; fin_cases i <;> simp [reflectX_def, sub_eq_add_neg, add_comm]
      rw [heq]; exact R.hasFDerivAt.add_const (pt (2 * a) 0)
    rcases lt_trichotomy a (p 0) with hgt | heq | hlt
    · have hLw : Lw p = L p := by simp [Lw, hgt.le]
      rw [hLw]
      have hopen := isOpen_inter_gt a hU
      have hS_nhds : S ∈ 𝓝 p := Filter.mem_of_superset (hopen.mem_nhds ⟨hpU, hgt⟩)
        fun _ hq ↦ ⟨hq.1, show a ≤ _ from (hq.2 : a < _).le⟩
      exact ((hL_deriv p ⟨hpU, hgt.le⟩).hasFDerivAt hS_nhds).congr_of_eventuallyEq
        (eventually_of_mem (hopen.mem_nhds ⟨hpU, hgt⟩) fun q hq ↦
          evenExtendX_of_le a u (hq.2 : a < q 0).le)
    · have hLw : Lw p = L p := by simp [Lw, heq.le]
      rw [hLw]
      have hd1 : HasFDerivWithinAt w (L p) S p :=
        (hL_deriv p ⟨hpU, heq.le⟩).congr (fun q hq ↦ evenExtendX_of_le a u hq.2)
          (evenExtendX_of_le a u heq.le)
      let S' : Set (EuclideanSpace ℝ (Fin 2)) := U ∩ {q | q 0 ≤ a}
      have hmaps : MapsTo (reflectX a) S' S := fun q hq ↦ ⟨hUsym q hq.1, by
        have hq2 : q 0 ≤ a := hq.2; simp only [mem_ofPred_eq, reflectX_zero]; linarith⟩
      have hrx : reflectX a p = p := (reflectX_eq_self_iff a p).2 heq.symm
      have hu_at := hL_deriv (reflectX a p) ⟨hUsym p hpU, by simp [hrx, heq.le]⟩
      have hd2_comp : HasFDerivWithinAt (u ∘ reflectX a) ((L p).comp R) S' p := by
        simpa only [hrx] using hu_at.comp p hrefl_fd.hasFDerivWithinAt hmaps
      rw [hcomp_R_eq hpU heq.symm] at hd2_comp
      have hd2 : HasFDerivWithinAt w (L p) S' p := by
        refine hd2_comp.congr (fun q hq ↦ ?_) ?_
        · have hq2 : q 0 ≤ a := hq.2
          rcases hq2.eq_or_lt with hqa | hlt'
          · dsimp only [w, Function.comp_apply]
            rw [evenExtendX_of_le a u hqa.ge, (reflectX_eq_self_iff a q).2 hqa]
          · exact evenExtendX_of_lt a u hlt'
        · dsimp only [w, Function.comp_apply]; rw [hrx]; exact evenExtendX_of_le a u heq.le
      have hSS' : S ∪ S' = U := by
        ext q; simp only [S, S', mem_union, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ by rcases h with h | h <;> exact h.1,
          fun h ↦ by rcases le_total a (q 0) with hle | hle <;> tauto⟩
      exact (hSS' ▸ hd1.union hd2).hasFDerivAt (hU.mem_nhds hpU)
    · have hLw : Lw p = (L (reflectX a p)).comp R := by simp [Lw, not_le.mpr hlt]
      rw [hLw]
      have hrx_gt : a < reflectX a p 0 := by simp only [reflectX_zero]; linarith
      have hopen := isOpen_inter_gt a hU
      have hS_nhds : S ∈ 𝓝 (reflectX a p) :=
        Filter.mem_of_superset (hopen.mem_nhds ⟨hUsym p hpU, hrx_gt⟩)
          fun _ hq ↦ ⟨hq.1, show a ≤ _ from (hq.2 : a < _).le⟩
      have hu_fd := (hL_deriv (reflectX a p) ⟨hUsym p hpU, hrx_gt.le⟩).hasFDerivAt hS_nhds
      exact (hu_fd.comp p hrefl_fd).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_inter_lt a hU).mem_nhds ⟨hpU, hlt⟩)
          fun q hq ↦ evenExtendX_of_lt a u hq.2)
  have hLw_cont : ContinuousOn Lw U := by
    have hLw_pos : ContinuousOn Lw S := hL_cont.congr fun p hp ↦ by
      have hpa : a ≤ p 0 := hp.2; simp [Lw, hpa]
    have hLw_neg : ContinuousOn Lw (U ∩ {p | p 0 ≤ a}) := by
      let compR : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) ℝ).flip R
      have hcont_ref : ContinuousOn (fun p ↦ (L (reflectX a p)).comp R) (U ∩ {p | p 0 ≤ a}) :=
        compR.continuous.comp_continuousOn (hL_cont.comp hrx_cont.continuousOn
          fun p hp ↦ ⟨hUsym p hp.1, by
            have hp2 : p 0 ≤ a := hp.2; simp only [mem_ofPred_eq, reflectX_zero]; linarith⟩)
      refine hcont_ref.congr fun p hp ↦ ?_
      have hp2 : p 0 ≤ a := hp.2
      rcases hp2.eq_or_lt with hpa | hlt
      · have hrx : reflectX a p = p := (reflectX_eq_self_iff a p).2 hpa
        dsimp only; simp only [Lw, hpa.ge, ↓reduceIte, hrx]; exact (hcomp_R_eq hp.1 hpa).symm
      · simp [Lw, not_le.mpr hlt]
    exact continuousOn_union_halfPlanes hLw_pos hLw_neg
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun p hp ↦ (hw_fderiv p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]; exact hLw_cont.congr fun p hp ↦ (hw_fderiv p hp).fderiv

/-- **Even Schwarz reflection across `x = a`**. -/
theorem harmonicOnNhd_evenExtendX {a : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hUsym : ∀ p ∈ U, reflectX a p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContDiffOn ℝ 1 u (U ∩ {p | a ≤ p 0})) (huh : HarmonicOnNhd u (U ∩ {p | a < p 0}))
    (hun : ∀ p ∈ U, p 0 = a →
      fderivWithin ℝ u (U ∩ {q | a ≤ q 0}) p (EuclideanSpace.single 0 1) = 0) :
    HarmonicOnNhd (evenExtendX a u) U := by
  let w := evenExtendX a u
  have hw_cd1 : ContDiffOn ℝ 1 w U := contDiffOn_evenExtendX hU hUsym huc hun
  let e := euclidToProdLp
  let U₀ : TopologicalSpace.Opens (WithLp 2 (ℝ × ℝ)) :=
    ⟨e.symm ⁻¹' U, e.symm.continuous.isOpen_preimage U hU⟩
  let w₀ : WithLp 2 (ℝ × ℝ) → ℝ := w ∘ e.symm
  have hw₀_cd1 : ContDiffOn ℝ 1 w₀ U₀ :=
    hw_cd1.comp e.symm.contDiff.contDiffOn fun _ hx ↦ hx
  have hUsym₀ : ∀ x ∈ (U₀ : Set _), TauCeti.normalReflection ℝ a x ∈ (U₀ : Set _) := fun x hx ↦ by
    change e.symm (TauCeti.normalReflection ℝ a x) ∈ U
    rw [euclidToProdLp_symm_normalReflection]; exact hUsym _ hx
  have hw₀_even : ∀ x, w₀ (TauCeti.normalReflection ℝ a x) = w₀ x := fun x ↦ by
    dsimp only [w₀, Function.comp_apply]
    rw [euclidToProdLp_symm_normalReflection]; exact evenExtendX_reflectX a u _
  have hw₀_harm : HarmonicOnNhd w₀ (U₀ ⊓ TauCeti.normalHalfSpace a : TopologicalSpace.Opens _) := by
    have hw_right : HarmonicOnNhd w (U ∩ {p | a < p 0}) := fun p hp ↦
      (harmonicAt_congr_nhds (eventually_of_mem ((isOpen_inter_gt a hU).mem_nhds hp)
        fun q hq ↦ evenExtendX_of_le a u hq.2.le)).2 (huh p hp)
    rw [← TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff e.symm] at hw_right
    refine hw_right.mono fun x hx ↦ ⟨hx.1, ?_⟩
    have hx2 : a < x.fst := (TauCeti.mem_normalHalfSpace a x).1 hx.2
    change a < (pt x.fst x.snd) 0; rwa [pt_zero]
  have hw₀_bd : ∀ x ∈ (U₀ : Set _), x.fst = a → (∇ w₀ x).fst = 0 := fun x hxU hxa ↦ by
    have hdx : DifferentiableAt ℝ w (e.symm x) :=
      (hw_cd1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hfd_comp : HasFDerivAt w₀ ((fderiv ℝ w (e.symm x)).comp
        (e.symm.toContinuousLinearEquiv : WithLp 2 (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))) x :=
      hdx.hasFDerivAt.comp x e.symm.toContinuousLinearEquiv.hasFDerivAt
    have hfst : (∇ w₀ x).fst = ⟪∇ w₀ x, WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))⟫_ℝ := by
      rw [WithLp.prod_inner_apply]; simp
    rw [hfst, inner_gradient_left, hfd_comp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    have he_one : e.symm (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) =
        EuclideanSpace.single (0 : Fin 2) 1 := by
      change pt (1 : ℝ) 0 = EuclideanSpace.single (0 : Fin 2) 1; ext i; fin_cases i <;> simp
    rw [he_one]
    have hp0 : (e.symm x) 0 = a := by change (pt x.fst x.snd) 0 = a; rw [pt_zero, hxa]
    have hdw_within := hdx.hasFDerivAt.hasFDerivWithinAt (s := U ∩ {q | a ≤ q 0})
    have hdu_within : HasFDerivWithinAt u (fderiv ℝ w (e.symm x)) (U ∩ {q | a ≤ q 0})
        (e.symm x) :=
      hdw_within.congr (fun q hq ↦ (evenExtendX_of_le a u hq.2).symm)
        (evenExtendX_of_le a u hp0.ge).symm
    rw [(hdu_within.fderivWithin (uniqueDiffOn_inter_ge a hU _ ⟨hxU, hp0.ge⟩)).symm]
    exact hun (e.symm x) hxU hp0
  rw [← TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff e.symm]
  exact harmonicOnNhd_even_of_contDiffOn_normalHalfSpace hUsym₀ hw₀_even hw₀_cd1 hw₀_harm hw₀_bd

/-- Convenience wrapper for `harmonicOnNhd_evenExtendX` when `u` is `C¹` on an open
neighborhood `V ⊇ U ∩ {p | a ≤ p 0}`. -/
theorem harmonicOnNhd_evenExtendX_of_open {a : ℝ} {U V : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∩ {p | a ≤ p 0} ⊆ V)
    (hUsym : ∀ p ∈ U, reflectX a p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContDiffOn ℝ 1 u V) (huh : HarmonicOnNhd u (U ∩ {p | a < p 0}))
    (hun : ∀ p ∈ U, p 0 = a → fderiv ℝ u p (EuclideanSpace.single 0 1) = 0) :
    HarmonicOnNhd (evenExtendX a u) U := by
  refine harmonicOnNhd_evenExtendX hU hUsym (huc.mono hUV) huh fun p hpU hpa ↦ ?_
  have hdu := ((huc.differentiableOn one_ne_zero).differentiableAt
    (hV.mem_nhds (hUV ⟨hpU, hpa.ge⟩))).hasFDerivAt
  rw [hdu.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_inter_ge a hU p ⟨hpU, hpa.ge⟩)]
  exact hun p hpU hpa

/-- **Even Schwarz reflection across an arbitrary vertical plane**. -/
theorem harmonicOnNhd_evenExtend_line {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContDiffOn ℝ 1 u (U ∩ {p | 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ}))
    (huh : HarmonicOnNhd u (U ∩ {p | 0 < ⟪p - p₀, lineNormal dir⟫_ℝ}))
    (hun : ∀ p ∈ U, ⟪p - p₀, lineNormal dir⟫_ℝ = 0 →
      fderivWithin ℝ u (U ∩ {q | 0 ≤ ⟪q - p₀, lineNormal dir⟫_ℝ}) p (lineNormal dir) = 0) :
    HarmonicOnNhd (evenExtendLine p₀ dir u) U := by
  let E := lineFrameAffine p₀ dir hdir
  rw [← TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff E]
  have hconv : HarmonicOnNhd (evenExtendX 0 (u ∘ E)) (E ⁻¹' U) := by
    refine harmonicOnNhd_evenExtendX (E.continuous.isOpen_preimage U hU) (fun q hq ↦ ?_) ?_ ?_ ?_
    · rw [mem_preimage, lineFrameAffine_reflectX]; exact hUsym (E q) hq
    · exact huc.comp (contDiff_lineFrameAffine p₀ dir hdir).contDiffOn
        fun q hq ↦ ⟨hq.1, by simpa [E] using hq.2⟩
    · rw [← TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff E] at huh
      exact huh.mono fun q hq ↦ ⟨hq.1, by simpa [E] using hq.2⟩
    · intro q hq hq0
      have hmaps : MapsTo E ((E ⁻¹' U) ∩ {r | 0 ≤ r 0})
          (U ∩ {r | 0 ≤ ⟪r - p₀, lineNormal dir⟫_ℝ}) := fun r hr ↦
        ⟨hr.1, by simpa [E] using hr.2⟩
      have hcomp_fd := ((huc.differentiableOn one_ne_zero) (E q)
        ⟨hq, by simpa [E] using hq0.ge⟩).hasFDerivWithinAt.comp q
        (hasFDerivAt_lineFrameAffine p₀ dir hdir q).hasFDerivWithinAt hmaps
      rw [hcomp_fd.fderivWithin (uniqueDiffOn_inter_ge 0
          (E.continuous.isOpen_preimage U hU) q ⟨hq, hq0.ge⟩),
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, lineFrameLinear_single_zero dir hdir]
      exact hun (E q) hq (by simpa [E] using hq0)
  exact fun q hq ↦
    (harmonicAt_congr_nhds (Eventually.of_forall (evenExtendLine_comp_lineFrameAffine hdir u))).2
      (hconv q hq)

/-- Convenience wrapper for `harmonicOnNhd_evenExtend_line` when `u` is `C¹` on an open
neighborhood `V ⊇ U ∩ {p | 0 ≤ ⟪p - p₀, lineNormal dir⟫}`. -/
theorem harmonicOnNhd_evenExtend_line_of_open {p₀ dir : EuclideanSpace ℝ (Fin 2)}
    (hdir : ‖dir‖ = 1) {U V : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∩ {p | 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ} ⊆ V)
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContDiffOn ℝ 1 u V) (huh : HarmonicOnNhd u (U ∩ {p | 0 < ⟪p - p₀, lineNormal dir⟫_ℝ}))
    (hun : ∀ p ∈ U, ⟪p - p₀, lineNormal dir⟫_ℝ = 0 → fderiv ℝ u p (lineNormal dir) = 0) :
    HarmonicOnNhd (evenExtendLine p₀ dir u) U := by
  let E := lineFrameAffine p₀ dir hdir
  rw [← TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff E]
  have hconv : HarmonicOnNhd (evenExtendX 0 (u ∘ E)) (E ⁻¹' U) := by
    refine harmonicOnNhd_evenExtendX_of_open (E.continuous.isOpen_preimage U hU)
      (E.continuous.isOpen_preimage V hV)
      (fun q hq ↦ hUV ⟨hq.1, by simpa [E] using hq.2⟩)
      (fun q hq ↦ by rw [mem_preimage, lineFrameAffine_reflectX]; exact hUsym (E q) hq)
      (huc.comp (contDiff_lineFrameAffine p₀ dir hdir).contDiffOn fun _ hx ↦ hx) ?_ ?_
    · rw [← TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff E] at huh
      exact huh.mono fun q hq ↦ ⟨hq.1, by simpa [E] using hq.2⟩
    · intro q hq hq0
      have hfd := ((huc.differentiableOn one_ne_zero).differentiableAt
        (hV.mem_nhds (hUV ⟨hq, by simpa [E] using hq0.ge⟩))).hasFDerivAt.comp q
        (hasFDerivAt_lineFrameAffine p₀ dir hdir q)
      rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, lineFrameLinear_single_zero dir hdir]
      exact hun (E q) hq (by simpa [E] using hq0)
  exact fun q hq ↦
    (harmonicAt_congr_nhds (Eventually.of_forall (evenExtendLine_comp_lineFrameAffine hdir u))).2
      (hconv q hq)

/-- **Even Schwarz reflection across `y = b`**. -/
theorem harmonicOnNhd_evenExtendY {b : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hUsym : ∀ p ∈ U, reflectY b p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContDiffOn ℝ 1 u (U ∩ {p | b ≤ p 1})) (huh : HarmonicOnNhd u (U ∩ {p | b < p 1}))
    (hun : ∀ p ∈ U, p 1 = b →
      fderivWithin ℝ u (U ∩ {q | b ≤ q 1}) p (EuclideanSpace.single 1 1) = 0) :
    HarmonicOnNhd (evenExtendY b u) U := by
  have hset : U ∩ {q | 0 ≤ ⟪q - pt 0 b, lineNormal (pt (-1) 0)⟫_ℝ} = U ∩ {q | b ≤ q 1} := by
    ext q; rw [mem_inter_iff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq,
      inner_sub_pt_neg_one_zero, sub_nonneg]; rfl
  rw [show evenExtendY b u = evenExtendLine (pt 0 b) (pt (-1) 0) u from
    funext fun p ↦ (evenExtendLine_pt_neg_one_zero b u p).symm]
  refine harmonicOnNhd_evenExtend_line norm_pt_neg_one_zero hU
    (fun p hp ↦ by rw [reflectLine_pt_neg_one_zero]; exact hUsym p hp)
    (hset ▸ huc) (huh.mono fun p hp ↦ ⟨hp.1, sub_pos.mp (by
      rw [← inner_sub_pt_neg_one_zero]; exact hp.2)⟩) ?_
  intro p hpU hp0
  rw [hset, lineNormal_pt_neg_one_zero, pt_zero_one_eq_single_one]
  exact hun p hpU (sub_eq_zero.mp (by rw [← inner_sub_pt_neg_one_zero]; exact hp0))

/-- Convenience wrapper for `harmonicOnNhd_evenExtendY` when `u` is `C¹` on an open
neighborhood `V ⊇ U ∩ {p | b ≤ p 1}`. -/
theorem harmonicOnNhd_evenExtendY_of_open {b : ℝ} {U V : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∩ {p | b ≤ p 1} ⊆ V)
    (hUsym : ∀ p ∈ U, reflectY b p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContDiffOn ℝ 1 u V) (huh : HarmonicOnNhd u (U ∩ {p | b < p 1}))
    (hun : ∀ p ∈ U, p 1 = b → fderiv ℝ u p (EuclideanSpace.single 1 1) = 0) :
    HarmonicOnNhd (evenExtendY b u) U := by
  rw [show evenExtendY b u = evenExtendLine (pt 0 b) (pt (-1) 0) u from
    funext fun p ↦ (evenExtendLine_pt_neg_one_zero b u p).symm]
  refine harmonicOnNhd_evenExtend_line_of_open norm_pt_neg_one_zero hU hV
    (fun p hp ↦ hUV ⟨hp.1, sub_nonneg.mp (by rw [← inner_sub_pt_neg_one_zero]; exact hp.2)⟩)
    (fun p hp ↦ by rw [reflectLine_pt_neg_one_zero]; exact hUsym p hp) huc
    (huh.mono fun p hp ↦ ⟨hp.1, sub_pos.mp (by rw [← inner_sub_pt_neg_one_zero]; exact hp.2)⟩) ?_
  intro p hpU hp0
  rw [lineNormal_pt_neg_one_zero, pt_zero_one_eq_single_one]
  exact hun p hpU (sub_eq_zero.mp (by rw [← inner_sub_pt_neg_one_zero]; exact hp0))

theorem satisfiesDirichletPDE_zero_evenExtend_line {p₀ dir : EuclideanSpace ℝ (Fin 2)}
    (hdir : ‖dir‖ = 1) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContDiffOn ℝ 1 u (U ∩ {p | 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ}))
    (huh : HarmonicOnNhd u (U ∩ {p | 0 < ⟪p - p₀, lineNormal dir⟫_ℝ}))
    (hun : ∀ p ∈ U, ⟪p - p₀, lineNormal dir⟫_ℝ = 0 →
      fderivWithin ℝ u (U ∩ {q | 0 ≤ ⟪q - p₀, lineNormal dir⟫_ℝ}) p (lineNormal dir) = 0) :
    SatisfiesDirichletPDE 0 U (evenExtendLine p₀ dir u) :=
  (satisfiesDirichletPDE_zero_iff_harmonicOnNhd hU).2
    (harmonicOnNhd_evenExtend_line hdir hU hUsym huc huh hun)

theorem graph_evenExtendLine_reflect_invariant {p₀ dir : EuclideanSpace ℝ (Fin 2)}
    (hdir : ‖dir‖ = 1) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x y z : ℝ} (hxy : pt x y ∈ U) :
    (reflectVertPlane p₀ dir (x, y, z) ∈
        {(x', y', z') : ℝ × ℝ × ℝ |
          pt x' y' ∈ U ∧ z' = evenExtendLine p₀ dir u (pt x' y')}) ↔
      (pt x y ∈ U ∧ z = evenExtendLine p₀ dir u (pt x y)) := by
  simp only [reflectVertPlane_def, mem_ofPred_eq, pt_eta, evenExtendLine_reflectLine hdir]
  exact ⟨fun ⟨_, hz⟩ ↦ ⟨hxy, hz⟩, fun ⟨_, hz⟩ ↦ ⟨hUsym (pt x y) hxy, hz⟩⟩

end EvenSchwarzReflection

/-! ### Part 3: Unique continuation and global reflection symmetries -/

section UniqueContinuation

/-- **Unique continuation for harmonic graphs**: if `U` is preconnected, `V ⊆ U` is nonempty and
open, `u` and `v` are harmonic on `U`, and `u = v` on `V`, then `u = v` on all of `U`. -/
theorem eqOn_of_harmonicOnNhd_of_eqOn_nonempty_open
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V : Set E} {u v : E → ℝ} (hU : IsPreconnected U) (hVopen : IsOpen V)
    (hVne : V.Nonempty) (hVU : V ⊆ U) (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (heq : Set.EqOn u v V) : Set.EqOn u v U := by
  obtain ⟨x₀, hx₀⟩ := hVne
  exact hu.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hv.analyticOnNhd hU (hVU hx₀)
    (eventually_of_mem (hVopen.mem_nhds hx₀) heq)

private lemma nonempty_inter_halfPlane_of_open_symm {p₀ dir : EuclideanSpace ℝ (Fin 2)}
    (hdir : ‖dir‖ = 1) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) {p : EuclideanSpace ℝ (Fin 2)} (hpU : p ∈ U) :
    (U ∩ {q | 0 < ⟪q - p₀, lineNormal dir⟫_ℝ}).Nonempty := by
  rcases lt_trichotomy 0 ⟪p - p₀, lineNormal dir⟫_ℝ with hgt | heq | hlt
  · exact ⟨p, hpU, hgt⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hpU
    let q : EuclideanSpace ℝ (Fin 2) := p + (r / 2) • lineNormal dir
    have hnn : ‖lineNormal dir‖ = 1 := by rw [norm_lineNormal, hdir]
    have hqU : q ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hnn, mul_one]; linarith)
    have hq_pos : 0 < ⟪q - p₀, lineNormal dir⟫_ℝ := by
      have hsub : q - p₀ = (p - p₀) + (r / 2) • lineNormal dir := by dsimp only [q]; abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnn, one_pow,
        mul_one, ← heq, zero_add]; linarith
    exact ⟨q, hqU, hq_pos⟩
  · refine ⟨reflectLine p₀ dir p, hUsym p hpU, ?_⟩
    rw [reflectLine_eq_sub_normal hdir]
    have hnn : ⟪lineNormal dir, lineNormal dir⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_lineNormal, hdir, one_pow]
    have hsub : (p - (2 * ⟪p - p₀, lineNormal dir⟫_ℝ) • lineNormal dir) - p₀ =
        (p - p₀) - (2 * ⟪p - p₀, lineNormal dir⟫_ℝ) • lineNormal dir := by abel
    change 0 < ⟪(p - (2 * ⟪p - p₀, lineNormal dir⟫_ℝ) • lineNormal dir) - p₀, lineNormal dir⟫_ℝ
    rw [hsub, inner_sub_left, real_inner_smul_left, hnn, mul_one]; linarith

/-- **Global `180°` rotational symmetry across a horizontal line**. -/
theorem reflectLine_odd_of_harmonicOnNhd {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    {z₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hUconn : IsPreconnected U)
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : HarmonicOnNhd u U)
    (hub : ∀ p ∈ U, ⟪p - p₀, lineNormal dir⟫_ℝ = 0 → u p = z₀) :
    ∀ p ∈ U, u (reflectLine p₀ dir p) = 2 * z₀ - u p := fun p hpU ↦ by
  let V : Set (EuclideanSpace ℝ (Fin 2)) := U ∩ {q | 0 < ⟪q - p₀, lineNormal dir⟫_ℝ}
  have hVopen : IsOpen V := hU.inter (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const))
  have hext : HarmonicOnNhd (oddExtendLine p₀ dir z₀ u) U :=
    harmonicOnNhd_oddExtend_line hdir hU hUsym (hu.contDiffOn.continuousOn.mono inter_subset_left)
      (hu.mono inter_subset_left) hub
  have hagree : Set.EqOn u (oddExtendLine p₀ dir z₀ u) U :=
    eqOn_of_harmonicOnNhd_of_eqOn_nonempty_open hUconn hVopen
      (nonempty_inter_halfPlane_of_open_symm hdir hU hUsym hpU) inter_subset_left hu hext
      fun q hq ↦ (oddExtendLine_of_nonneg p₀ dir z₀ u (hq.2 : (0 : ℝ) < _).le).symm
  rw [hagree hpU, hagree (hUsym p hpU)]
  exact oddExtendLine_reflectLine hdir (fun h ↦ hub p hpU h)

/-- **Global vertical-plane reflection symmetry**. -/
theorem reflectLine_even_of_harmonicOnNhd {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hUconn : IsPreconnected U)
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : HarmonicOnNhd u U)
    (hun : ∀ p ∈ U, ⟪p - p₀, lineNormal dir⟫_ℝ = 0 → fderiv ℝ u p (lineNormal dir) = 0) :
    ∀ p ∈ U, u (reflectLine p₀ dir p) = u p := fun p hpU ↦ by
  let V : Set (EuclideanSpace ℝ (Fin 2)) := U ∩ {q | 0 < ⟪q - p₀, lineNormal dir⟫_ℝ}
  have hVopen : IsOpen V := hU.inter (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const))
  have hext : HarmonicOnNhd (evenExtendLine p₀ dir u) U :=
    harmonicOnNhd_evenExtend_line_of_open hdir hU hU inter_subset_left hUsym
      (hu.contDiffOn.of_le (by simp)) (hu.mono inter_subset_left) hun
  have hagree : Set.EqOn u (evenExtendLine p₀ dir u) U :=
    eqOn_of_harmonicOnNhd_of_eqOn_nonempty_open hUconn hVopen
      (nonempty_inter_halfPlane_of_open_symm hdir hU hUsym hpU) inter_subset_left hu hext
      fun q hq ↦ (evenExtendLine_of_nonneg p₀ dir u (hq.2 : (0 : ℝ) < _).le).symm
  rw [hagree hpU, hagree (hUsym p hpU)]
  exact evenExtendLine_reflectLine hdir u p

end UniqueContinuation

/-! ### Part 4: Non-degenerate even reflection witness -/

section Witness

/-- Non-degenerate even Schwarz reflection witness: the harmonic saddle `u(x, y) = x² - y²`
across `x = 0`. -/
theorem exists_nondegenerate_even_reflection_witness :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen U ∧ U.Nonempty ∧ (∀ p ∈ U, reflectX 0 p ∈ U) ∧ ContDiffOn ℝ 1 u U ∧
      HarmonicOnNhd u (U ∩ {p | 0 < p 0}) ∧
      (∀ p ∈ U, p 0 = 0 → fderiv ℝ u p (EuclideanSpace.single 0 1) = 0) ∧
      HarmonicOnNhd (evenExtendX 0 u) U := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0 ^ 2 - p 1 ^ 2
  have hu_cd : ContDiff ℝ ∞ u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hu_harm : HarmonicOnNhd u univ := by
    refine (satisfiesDirichletPDE_zero_iff_harmonicOnNhd isOpen_univ).1 ?_
    rw [satisfiesDirichletPDE_pt_iff isOpen_univ]
    refine ⟨hu_cd.contDiffOn.of_le (by simp), fun x y _ ↦ ?_⟩
    have hpdX : ∀ t : ℝ, pdX u t y = 2 * t := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 - y ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).sub_const (y ^ 2)
      rw [pdX_def]; simpa only [u, pt_zero, pt_one] using hd.deriv
    have hpdY : ∀ s : ℝ, pdY u x s = -(2 * s) := fun s ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ x ^ 2 - r ^ 2) (-(2 * s)) s := by
        simpa using (hasDerivAt_const s (x ^ 2)).fun_sub (hasDerivAt_pow 2 s)
      rw [pdY_def]; simpa only [u, pt_zero, pt_one] using hd.deriv
    have hxx : pdXX u x y = 2 := by
      have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      rw [pdXX_def, funext hpdX, hd.deriv]
    have hyy : pdYY u x y = -2 := by
      have hd : HasDerivAt (fun s : ℝ ↦ -(2 * s)) (-2) y := by
        simpa using ((hasDerivAt_id y).const_mul 2).fun_neg
      rw [pdYY_def, funext hpdY, hd.deriv]
    rw [hxx, hyy]; norm_num
  have hun : ∀ p ∈ (univ : Set _), p 0 = 0 → fderiv ℝ u p (EuclideanSpace.single 0 1) = 0 := by
    intro p _ hp0
    have hd : HasDerivAt (fun t : ℝ ↦ u (p + t • EuclideanSpace.single (0 : Fin 2) 1)) 0 0 := by
      have heq : (fun t : ℝ ↦ u (p + t • EuclideanSpace.single (0 : Fin 2) 1)) =
          fun t : ℝ ↦ t ^ 2 - p 1 ^ 2 := funext fun t ↦ by simp [u, hp0]
      rw [heq]; simpa using (hasDerivAt_pow 2 (0 : ℝ)).sub_const (p 1 ^ 2)
    have hγ : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add p
    have hcomp : HasDerivAt (fun t : ℝ ↦ u (p + t • EuclideanSpace.single (0 : Fin 2) 1))
        (fderiv ℝ u p (EuclideanSpace.single (0 : Fin 2) 1)) 0 := by
      have hfd := (hu_cd.differentiable (by simp) p).hasFDerivAt
      have h0 : p + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = p := by simp
      rw [← h0] at hfd; simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hγ
    exact hcomp.unique hd
  refine ⟨u, univ, isOpen_univ, ⟨0, mem_univ _⟩, fun _ _ ↦ mem_univ _,
    hu_cd.contDiffOn.of_le (by simp), hu_harm.mono inter_subset_left, hun, ?_⟩
  exact harmonicOnNhd_evenExtendX_of_open isOpen_univ isOpen_univ inter_subset_left
    (fun _ _ ↦ mem_univ _) (hu_cd.contDiffOn.of_le (by simp))
    (hu_harm.mono inter_subset_left) hun

end Witness

end Papers.arxiv_2605_13033

end
