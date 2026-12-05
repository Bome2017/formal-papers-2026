module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Polyhedral norms and smooth
   Hahn-Banach extension", arXiv:2606.03701, https://arxiv.org/abs/2606.03701, DOI:
   https://doi.org/10.1090/proc/17812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.SmoothPoint

import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Smooth Hahn--Banach Extensions and Restrictions of Extreme Functionals in Polyhedral Spaces

Complete, `sorry`-free Lean 4 formalization of the main theorems and corollaries in Sections 1 and 3
of Saikat Roy, *Polyhedral norms and smooth Hahn--Banach extension* (`arXiv:2606.03701`,
`Manuscript.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03701.exists_smooth_hahnBanach_extension_iff`: characterization of when a
  unit smooth functional on a subspace `Y` of a finite-dimensional polyhedral space `X` admits a
  norm-preserving smooth extension to `X` (Theorem 1.2).
- `Papers.arxiv_2606_03701.exists_smooth_hahnBanach_extension_of_ne_zero_iff`: unnormalized
  form of Theorem 1.2 for arbitrary nonzero smooth functionals
  `(f ≠ 0 ∧ (dualitySet ℝ f).Subsingleton)`.
- `Papers.arxiv_2606_03701.forall_smooth_exists_extension_iff_extremePoints_subset`:
  characterization of nonzero subspaces `Y ≤ X` on which every smooth functional admits a smooth
  Hahn--Banach extension as those satisfying `ext(B_Y) ⊆ ext(B_X)` (Corollary 1.3).
- `Papers.arxiv_2606_03701.smoothPoints_dual_eq_restrict_iff_extremePoints_subset`:
  characterization of nonzero subspaces `Y ≤ X` whose dual smooth points coincide with
  norm-preserving restrictions of dual smooth points of `X` (Corollary 1.4).
- `Papers.arxiv_2606_03701.restrict_mem_extremePoints_iff_absNormAttainmentSet_inter_smoothPoints`
  and `Papers.arxiv_2606_03701.extremePoints_dual_eq_restrict_of_inter_smoothPoints_nonempty`:
  characterization of when an extreme functional on `X` restricts to an extreme functional on a
  nonzero subspace `Y ≤ X` (Theorem 3.1) and description of `ext(B_{Y^*})` (Corollary 3.2).

## Source correspondence

- Specification file: `Manuscript.tex`
  (Sections 1 and 3, lines 101–116 and 168–321).
- `\label{smooth HB liftings}` (Theorem 1.2, lines 102–104; proof lines 174–292):
  `exists_smooth_hahnBanach_extension_iff` and
  `exists_smooth_hahnBanach_extension_of_ne_zero_iff`.
- `\label{first cor}` (Corollary 1.3, lines 106–108; proof lines 296–298):
  `forall_smooth_exists_extension_iff_extremePoints_subset`.
- `\label{second cor}` and `\label{Equation: smooth}` (Corollary 1.4, lines 110–116; line 300):
  `smoothPoints_dual_eq_restrict_iff_extremePoints_subset`.
- `\label{Restr. extr.}` (Theorem 3.1, lines 309–311; proof lines 313–315):
  `restrict_mem_extremePoints_iff_absNormAttainmentSet_inter_smoothPoints`.
- Corollary 3.2 (lines 317–319):
  `extremePoints_dual_eq_restrict_of_inter_smoothPoints_nonempty`.
-/

public section

open Metric Set

namespace Papers.arxiv_2606_03701

/-! ### Private linear-algebraic and geometric helpers -/

section BasicHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma nontrivial_of_submodule_ne_bot {Y : Submodule ℝ X} (hY : Y ≠ ⊥) : Nontrivial Y := by
  rw [Submodule.ne_bot_iff] at hY
  obtain ⟨y, hy, hy0⟩ := hY
  exact ⟨⟨⟨y, hy⟩, 0, fun h ↦ hy0 (congrArg Subtype.val h)⟩⟩

private lemma nontrivial_ambient_of_nontrivial {Y : Submodule ℝ X} [Nontrivial Y] :
    Nontrivial X := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  exact ⟨⟨(y : X), 0, fun h ↦ hy (Subtype.ext h)⟩⟩

private lemma comp_subtypeL_apply {Y : Submodule ℝ X} (g : StrongDual ℝ X) (y : Y) :
    g.comp Y.subtypeL y = g (y : X) := rfl

private lemma norm_comp_subtypeL_le {Y : Submodule ℝ X} (g : StrongDual ℝ X) :
    ‖g.comp Y.subtypeL‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun y ↦ by
    simpa [comp_subtypeL_apply] using g.le_opNorm (y : X)

/-- For any positive-weight finite convex combination `g = ∑ i ∈ I, w i • l i` of unit-ball
functionals attaining `1` at `x₀` (with `‖x₀‖ = 1`), `g` has norm `1`, `g x₀ = 1`, and every
`x ∈ g.absNormAttainmentSet` satisfies `l i x = 1` for all `i ∈ I`. -/
private lemma convexCombo_absNormAttainmentSet {ι : Type*} {I : Finset ι} {w : ι → ℝ}
    {l : ι → StrongDual ℝ X} {x₀ : X} (hx₀ : ‖x₀‖ = 1)
    (hw_pos : ∀ i ∈ I, 0 < w i) (hw_sum : ∑ i ∈ I, w i = 1)
    (hl_ball : ∀ i ∈ I, ‖l i‖ ≤ 1) (hl_x₀ : ∀ i ∈ I, l i x₀ = 1) :
    let g : StrongDual ℝ X := ∑ i ∈ I, w i • l i
    ‖g‖ = 1 ∧ g x₀ = 1 ∧ ∀ x ∈ g.absNormAttainmentSet, ∀ i ∈ I, l i x = 1 := by
  intro g
  have hgx₀ : g x₀ = 1 := by
    simp only [g, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    calc ∑ i ∈ I, w i * l i x₀ = ∑ i ∈ I, w i * 1 :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hl_x₀ i hi]
      _ = 1 := by simpa using hw_sum
  have hgn_le : ‖g‖ ≤ 1 := by
    calc ‖g‖ ≤ ∑ i ∈ I, ‖w i • l i‖ := norm_sum_le I (fun i ↦ w i • l i)
      _ = ∑ i ∈ I, w i * ‖l i‖ := Finset.sum_congr rfl fun i hi ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hw_pos i hi).le]
      _ ≤ ∑ i ∈ I, w i * 1 := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hl_ball i hi) (hw_pos i hi).le
      _ = 1 := by simpa using hw_sum
  have hgn : ‖g‖ = 1 := le_antisymm hgn_le <| by
    have hop := g.le_opNorm x₀
    rwa [hgx₀, hx₀, mul_one, Real.norm_eq_abs, abs_one] at hop
  refine ⟨hgn, hgx₀, fun x hx i hi ↦ ?_⟩
  obtain ⟨hx_norm, hgx⟩ := StrongDual.mem_absNormAttainmentSet_iff.mp hx
  rw [hgn] at hgx
  have hle : ∀ j ∈ I, l j x ≤ 1 := fun j hj ↦
    (Real.le_norm_self _).trans <| (l j).le_opNorm x |>.trans <| by
      rw [hx_norm, mul_one]; exact hl_ball j hj
  have hsum_val : ∑ j ∈ I, w j * l j x = 1 := by
    simpa [g, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] using hgx
  have hdiff_zero : ∑ j ∈ I, w j * (1 - l j x) = 0 := by
    calc ∑ j ∈ I, w j * (1 - l j x)
        = (∑ j ∈ I, w j) - ∑ j ∈ I, w j * l j x := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = 0 := by rw [hw_sum, hsum_val, sub_self]
  have hterm : w i * (1 - l i x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      mul_nonneg (hw_pos j hj).le (sub_nonneg.mpr (hle j hj))).mp hdiff_zero i hi
  linarith [(mul_eq_zero.mp hterm).resolve_left (hw_pos i hi).ne']

end BasicHelpers

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private noncomputable def strongDualEquivDual (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : StrongDual ℝ E ≃ₗ[ℝ] Module.Dual ℝ E :=
  { toFun := ContinuousLinearMap.toLinearMap, invFun := LinearMap.toContinuousLinearMap,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma finrank_strongDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E := by
  rw [(strongDualEquivDual E).finrank_eq, Subspace.dual_finrank_eq]

private lemma finiteDim_strongDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : FiniteDimensional ℝ (StrongDual ℝ E) :=
  (strongDualEquivDual E).symm.finiteDimensional

private lemma nontrivial_strongDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] : Nontrivial (StrongDual ℝ E) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_strongDual]; exact Module.finrank_pos)

private noncomputable def evalDoubleDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
  let inc : E →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) := NormedSpace.inclusionInDoubleDualLi ℝ
  have : FiniteDimensional ℝ (StrongDual ℝ E) := finiteDim_strongDual E
  have : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ E)) :=
    finiteDim_strongDual (StrongDual ℝ E)
  { LinearEquiv.ofBijective inc.toLinearMap
      ⟨inc.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_strongDual, finrank_strongDual])).mp inc.injective⟩ with
    norm_map' := inc.norm_map }

private lemma evalDoubleDual_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) (f : StrongDual ℝ E) :
    evalDoubleDual E x f = f x := rfl

private lemma eval_mem_extremePoints_bidual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} (hv : v ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ) :
    evalDoubleDual E v ∈
      (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1).extremePoints ℝ := by
  let e := evalDoubleDual E
  have himg : e.toLinearEquiv '' Metric.closedBall (0 : E) 1 =
      Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1 := by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [mem_closedBall_zero_iff, e.norm_map] using hx,
      fun hy ↦ ⟨e.symm y, by simpa [mem_closedBall_zero_iff, e.symm.norm_map] using hy,
        e.apply_symm_apply y⟩⟩
  have hext := image_extremePoints e.toLinearEquiv (Metric.closedBall (0 : E) 1)
  rw [himg] at hext
  exact hext ▸ ⟨v, hv, rfl⟩

/-- Any two points of `X` agreeing on a spanning set `S ⊆ StrongDual ℝ X` are equal. -/
private lemma eq_of_forall_mem_span_top {S : Set (StrongDual ℝ X)}
    (hS : Submodule.span ℝ S = ⊤) {x y : X} (hxy : ∀ l ∈ S, l x = l y) : x = y := by
  have hall : ∀ l : StrongDual ℝ X, l x = l y := fun l ↦
    Submodule.span_induction (p := fun u _ ↦ u x = u y)
      (fun u hu ↦ hxy u hu) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
      (fun r _ _ h1 ↦ by simp [h1]) (hS ▸ Submodule.mem_top)
  exact (evalDoubleDual X).injective (ContinuousLinearMap.ext fun l ↦ by
    simpa [evalDoubleDual_apply] using hall l)

/-- In a finite-dimensional polyhedral space, the dual extreme points attaining `1` at an extreme
point `v` of `B_X` span `StrongDual ℝ X`. -/
private lemma span_dual_extremePoints_at_eq_top (hX : NormedSpace.IsPolyhedral X) {v : X}
    (hv : v ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    Submodule.span ℝ {l : StrongDual ℝ X |
      l ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ∧ l v = 1} = ⊤ := by
  have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual X
  obtain ⟨f, hf_li, hf_ext, hf_val⟩ :=
    NormedSpace.exists_linearIndependent_dual_extremePoints_of_mem_extremePoints hX hv
  have hrange_top : Submodule.span ℝ (Set.range f) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hf_li, Fintype.card_fin, finrank_strongDual]
  exact top_unique <| hrange_top ▸ Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩; exact ⟨hf_ext i, hf_val i⟩)

/-- For a unit extreme point `y₀` of `B_Y` in a nontrivial polyhedral space `Y`, the set
`W = {l ∈ B_{Y*} | l y₀ = 1}` is a facet of `B_{Y*}`. -/
private lemma supportFace_isFacet_dual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Nontrivial Y] (hY : NormedSpace.IsPolyhedral Y) {y₀ : Y}
    (hy₀ : y₀ ∈ (Metric.closedBall (0 : Y) 1).extremePoints ℝ) :
    Convex.IsFacet (Metric.closedBall (0 : StrongDual ℝ Y) 1)
      {l ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 | l y₀ = 1} := by
  have : FiniteDimensional ℝ (StrongDual ℝ Y) := finiteDim_strongDual Y
  have : Nontrivial (StrongDual ℝ Y) := nontrivial_strongDual Y
  have hEq : {l ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 | l y₀ = 1} =
      (evalDoubleDual Y y₀).normExposedFace := by
    ext l; simp [StrongDual.mem_normExposedFace_iff, evalDoubleDual_apply]
  rw [hEq]
  have hev_ext := eval_mem_extremePoints_bidual hy₀
  exact (NormedSpace.normExposedFace_isFacet_iff_mem_extremePoints_dual hY.dual
    (extremePoints_closedBall_subset_sphere hev_ext)).mpr hev_ext

/-- Every nonempty polytope in a finite-dimensional real normed space has nonempty intrinsic
interior (witnessed by the barycenter of its extreme points). -/
private lemma isPolytope_intrinsicInterior_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    (hPne : P.Nonempty) : (intrinsicInterior ℝ P).Nonempty := by
  classical
  set S : Finset E := hP.extremePoints_finite.toFinset
  have hPeq : P = convexHull ℝ (S : Set E) := by
    rw [Set.Finite.coe_toFinset]; exact hP.convexHull_extremePoints
  have hSne : S.Nonempty := by
    by_contra hSe
    rw [Finset.not_nonempty_iff_eq_empty] at hSe
    obtain ⟨x, hx⟩ := hPne
    rw [hPeq, hSe, Finset.coe_empty, convexHull_empty] at hx
    exact hx
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  refine ⟨∑ v ∈ S, (S.card : ℝ)⁻¹ • v,
    hP.mem_intrinsicInterior_iff_exists_pos_combo.mpr ⟨fun _ ↦ (S.card : ℝ)⁻¹,
      fun _ _ ↦ inv_pos.mpr hcard_pos, ?_, rfl⟩⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']

/-- If `f` is a unit smooth point of `StrongDual ℝ Y` attaining `1` at an extreme point `y₀` of
`B_Y`, then `f` lies in the intrinsic interior of the dual facet `{l ∈ B_{Y*} | l y₀ = 1}`. -/
private lemma mem_intrinsicInterior_supportFace_of_mem_smoothPoints {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Nontrivial Y]
    (hY : NormedSpace.IsPolyhedral Y) {f : StrongDual ℝ Y}
    (hf : f ∈ NormedSpace.smoothPoints (StrongDual ℝ Y)) {y₀ : Y}
    (hy₀_extY : y₀ ∈ (Metric.closedBall (0 : Y) 1).extremePoints ℝ) (hfy₀ : f y₀ = 1) :
    f ∈ intrinsicInterior ℝ {l ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 | l y₀ = 1} := by
  have : FiniteDimensional ℝ (StrongDual ℝ Y) := finiteDim_strongDual Y
  have hfn : ‖f‖ = 1 := (NormedSpace.mem_smoothPoints_iff.mp hf).1
  let W : Set (StrongDual ℝ Y) := {l ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 | l y₀ = 1}
  have hW_facet : Convex.IsFacet (Metric.closedBall (0 : StrongDual ℝ Y) 1) W :=
    supportFace_isFacet_dual hY hy₀_extY
  have hB_poly := hY.dual.isPolytope_closedBall
  have hfB : f ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 := mem_closedBall_zero_iff.mpr hfn.le
  obtain ⟨F, hF_facet, hf_intF⟩ :=
    hY.dual.mem_smoothPoints_iff_exists_isFacet_intrinsicInterior.mp hf
  have hFW : F = W := by
    have hFmin : F = Convex.minimalFace (Metric.closedBall (0 : StrongDual ℝ Y) 1) f :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hB_poly hF_facet.1 hfB).mpr hf_intF
    have hfW : f ∈ W := ⟨hfB, hfy₀⟩
    have hF_sub_W : F ⊆ W := hFmin ▸ Convex.minimalFace_subset hW_facet.1 hfW
    have hdim_eq : Convex.affineDim F = Convex.affineDim W := by
      have h1 := hF_facet.2.2.2; have h2 := hW_facet.2.2.2; omega
    by_contra hne
    obtain ⟨u, huW, huF⟩ := exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hF_sub_W, hne⟩)
    have hFW_face : Convex.IsFace W F := by
      rintro ⟨x₀, hx₀⟩
      obtain ⟨Φ, hΦ⟩ := hF_facet.1 ⟨x₀, hx₀⟩
      refine ⟨Φ, ?_⟩
      ext z; rw [hΦ]
      exact ⟨fun ⟨hzB, hmax⟩ ↦
          ⟨hF_sub_W (hΦ ▸ ⟨hzB, hmax⟩), fun w hw ↦ hmax w (hW_facet.1.subset hw)⟩,
        fun ⟨hzW, hmax⟩ ↦ ⟨hW_facet.1.subset hzW, fun w hw ↦ by
          have hx₀_mem : x₀ ∈ {y ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 |
              ∀ z ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1, Φ z ≤ Φ y} := hΦ ▸ hx₀
          exact (hx₀_mem.2 w hw).trans (hmax x₀ (hF_sub_W hx₀))⟩⟩
    obtain ⟨Φ, hΦ⟩ := hFW_face hF_facet.2.1
    have hΦ_lt : Φ u < Φ f := by
      have hf_eq := hΦ ▸ intrinsicInterior_subset hf_intF
      refine lt_of_le_of_ne (hf_eq.2 u huW) fun heq ↦ huF ?_
      rw [hΦ]
      exact ⟨huW, fun w hw ↦ (hf_eq.2 w hw).trans heq.symm.le⟩
    have hu_not_span : u - f ∉ vectorSpan ℝ F := by
      intro hmem
      have hconst : ∀ z ∈ vectorSpan ℝ F, Φ z = 0 := fun z hz ↦ by
        refine Submodule.span_induction (p := fun v _ ↦ Φ v = 0) ?_ (by simp)
          (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun r _ _ h1 ↦ by simp [h1]) hz
        rintro _ ⟨a, haF, b, hbF, rfl⟩
        have ha' := hΦ ▸ haF; have hb' := hΦ ▸ hbF
        have heq : Φ a = Φ b := le_antisymm (hb'.2 a (hF_sub_W haF)) (ha'.2 b (hF_sub_W hbF))
        simpa [vsub_eq_sub, map_sub] using sub_eq_zero.mpr heq
      have h0 := hconst (u - f) hmem
      rw [map_sub, sub_eq_zero] at h0
      linarith
    have hlt_dim : Convex.affineDim F < Convex.affineDim W :=
      Submodule.finrank_lt_finrank_of_lt <|
        lt_of_le_of_ne (vectorSpan_mono ℝ hF_sub_W) fun hEq ↦ hu_not_span <| by
          rw [hEq]; exact vsub_mem_vectorSpan ℝ huW hfW
    omega
  change f ∈ intrinsicInterior ℝ W
  exact hFW ▸ hf_intF

/-- Core sufficiency construction for smooth Hahn--Banach extensions: given a unit smooth
functional `f` on `Y ≤ X` whose unique absolute norm-attainment point `y₀` is an extreme point of
`B_X`, construct a smooth norm-preserving extension `g` of `f` to `X`. -/
private lemma exists_smooth_extension_of_extreme (hX : NormedSpace.IsPolyhedral X)
    (Y : Submodule ℝ X) {f : StrongDual ℝ Y} (hf : f ∈ NormedSpace.smoothPoints (StrongDual ℝ Y))
    {y₀ : Y} (hy₀_att : f.absNormAttainmentSet = {y₀})
    (hy₀_extX : (y₀ : X) ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    ∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ X),
      g.comp Y.subtypeL = f ∧ ‖g‖ = ‖f‖ := by
  classical
  have hfn : ‖f‖ = 1 := (NormedSpace.mem_smoothPoints_iff.mp hf).1
  have hy₀_mem : y₀ ∈ f.absNormAttainmentSet := hy₀_att ▸ Set.mem_singleton y₀
  obtain ⟨hy₀_norm, hfy₀⟩ := StrongDual.mem_absNormAttainmentSet_iff.mp hy₀_mem
  rw [hfn] at hfy₀
  have : Nontrivial Y := ⟨⟨y₀, 0, fun h ↦ by simp [h] at hy₀_norm⟩⟩
  have : Nontrivial X := nontrivial_ambient_of_nontrivial (Y := Y)
  have : FiniteDimensional ℝ (StrongDual ℝ Y) := finiteDim_strongDual Y
  have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual X
  have hY : NormedSpace.IsPolyhedral Y := hX.submodule Y
  have hy₀_extY : y₀ ∈ (Metric.closedBall (0 : Y) 1).extremePoints ℝ :=
    StrongDual.mem_extremePoints_of_absNormAttainmentSet_eq_singleton
      (fun h0 ↦ by simp [h0] at hfn) hy₀_att
  let W : Set (StrongDual ℝ Y) := {l ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 | l y₀ = 1}
  have hW_facet : Convex.IsFacet (Metric.closedBall (0 : StrongDual ℝ Y) 1) W :=
    supportFace_isFacet_dual hY hy₀_extY
  have hW_poly : Convex.IsPolytope W := hY.dual.isPolytope_closedBall.of_isFace hW_facet.1
  have hf_intW : f ∈ intrinsicInterior ℝ W :=
    mem_intrinsicInterior_supportFace_of_mem_smoothPoints hY hf hy₀_extY hfy₀
  -- Express `f` as a strictly positive convex combination of `ext(W)`.
  obtain ⟨lam, hlam_pos, hlam_sum, hlam_eq⟩ :=
    hW_poly.mem_intrinsicInterior_iff_exists_pos_combo.mp hf_intW
  set E_W : Finset (StrongDual ℝ Y) := hW_poly.extremePoints_finite.toFinset
  have hEW_ne : E_W.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE, Finset.sum_empty] at hlam_sum; norm_num at hlam_sum
  have hEW_extB : ∀ φ ∈ E_W, φ ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ := by
    intro φ hφ
    have hφW : φ ∈ W.extremePoints ℝ := hW_poly.extremePoints_finite.mem_toFinset.mp hφ
    rw [hW_facet.1.extremePoints_eq] at hφW
    exact hφW.1
  have hEW_W : ∀ φ ∈ E_W, φ ∈ W := fun φ hφ ↦
    extremePoints_subset (hW_poly.extremePoints_finite.mem_toFinset.mp hφ)
  -- Step 2: Finite set `S_y₀ = {l ∈ ext(B_{X*}) | l y₀ = 1}` spans `X*`.
  let S_set : Set (StrongDual ℝ X) :=
    {l : StrongDual ℝ X | l ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ∧
      l (y₀ : X) = 1}
  have hS_fin : S_set.Finite :=
    (NormedSpace.isPolyhedral_iff.mp hX.dual).subset fun _ hl ↦ hl.1
  have hS_span : Submodule.span ℝ S_set = ⊤ :=
    span_dual_extremePoints_at_eq_top hX hy₀_extX
  set S : Finset (StrongDual ℝ X) := hS_fin.toFinset
  have hS_mem : ∀ l : StrongDual ℝ X, l ∈ S ↔
      l ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ∧ l (y₀ : X) = 1 :=
    fun l ↦ hS_fin.mem_toFinset
  -- Partition `S` into `S'` (restricts into `E_W`) and `C` (restricts outside `E_W`).
  -- For each `φ ∈ E_W`, the fiber `I φ = {l ∈ S | l|_Y = φ}` is nonempty by Singer's theorem.
  let I : StrongDual ℝ Y → Finset (StrongDual ℝ X) := fun φ ↦
    S.filter (fun l ↦ l.comp Y.subtypeL = φ)
  have hI_ne : ∀ φ ∈ E_W, (I φ).Nonempty := fun φ hφ ↦ by
    obtain ⟨l, hl_ext, hl_comp⟩ := StrongDual.exists_extremePoints_extension Y (hEW_extB φ hφ)
    refine ⟨l, Finset.mem_filter.mpr ⟨(hS_mem l).mpr ⟨hl_ext, ?_⟩, hl_comp⟩⟩
    have hly : l (y₀ : X) = φ y₀ := by
      simpa [comp_subtypeL_apply] using congrArg (fun u : StrongDual ℝ Y ↦ u y₀) hl_comp
    rw [hly]; exact (hEW_W φ hφ).2
  set C : Finset (StrongDual ℝ X) := S.filter (fun l ↦ l.comp Y.subtypeL ∉ E_W)
  -- Every `l ∈ C` restricts into `W = convexHull ℝ E_W`, so it has convex coordinates `μ l`.
  have hC_in_W : ∀ l ∈ C, l.comp Y.subtypeL ∈ W := fun l hl ↦ by
    have hlS := (hS_mem l).mp (Finset.mem_filter.mp hl).1
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · exact (norm_comp_subtypeL_le l).trans
        (mem_closedBall_zero_iff.mp (extremePoints_subset hlS.1))
    · simpa [comp_subtypeL_apply] using hlS.2
  have hC_combo : ∀ l ∈ C, ∃ μ : StrongDual ℝ Y → ℝ,
      (∀ φ ∈ E_W, 0 ≤ μ φ) ∧ (∑ φ ∈ E_W, μ φ = 1) ∧
        ∑ φ ∈ E_W, μ φ • φ = l.comp Y.subtypeL := fun l hl ↦ by
    have hmem : l.comp Y.subtypeL ∈ convexHull ℝ (E_W : Set (StrongDual ℝ Y)) := by
      rw [Set.Finite.coe_toFinset, ← hW_poly.convexHull_extremePoints]
      exact hC_in_W l hl
    exact Finset.mem_convexHull'.mp hmem
  choose μ hμ_nn hμ_sum hμ_eq using hC_combo
  -- Choose uniform `β > 0` small enough that `∑ l ∈ C, β * μ l φ < lam φ` for all `φ ∈ E_W`.
  let m : ℝ := E_W.inf' hEW_ne lam
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hEW_ne).mpr fun φ hφ ↦ hlam_pos φ hφ
  let β : ℝ := m / (2 * (C.card + 1 : ℝ))
  have hβ_pos : 0 < β := div_pos hm_pos (by positivity)
  have hβ_lt : ∀ φ ∈ E_W, ∑ l ∈ C.attach, β * μ l.1 l.2 φ < lam φ := fun φ hφ ↦ by
    have hμ_le : ∀ l : {x // x ∈ C}, μ l.1 l.2 φ ≤ 1 := fun l ↦ by
      calc μ l.1 l.2 φ ≤ ∑ ψ ∈ E_W, μ l.1 l.2 ψ :=
              Finset.single_le_sum (fun ψ hψ ↦ hμ_nn l.1 l.2 ψ hψ) hφ
        _ = 1 := hμ_sum l.1 l.2
    have hsum_le : ∑ l ∈ C.attach, β * μ l.1 l.2 φ ≤ C.card * β := by
      calc ∑ l ∈ C.attach, β * μ l.1 l.2 φ
          ≤ ∑ _l ∈ C.attach, β := Finset.sum_le_sum fun l _ ↦ by
              simpa using mul_le_mul_of_nonneg_left (hμ_le l) hβ_pos.le
        _ = C.card * β := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    have hm_le : m ≤ lam φ := Finset.inf'_le lam hφ
    have hC_lt : (C.card : ℝ) * β < m := by
      dsimp [β]
      have hden : (0 : ℝ) < 2 * (C.card + 1 : ℝ) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    linarith
  let α : StrongDual ℝ Y → ℝ := fun φ ↦ lam φ - ∑ l ∈ C.attach, β * μ l.1 l.2 φ
  have hα_pos : ∀ φ ∈ E_W, 0 < α φ := fun φ hφ ↦ sub_pos.mpr (hβ_lt φ hφ)
  -- Define weights `w : StrongDual ℝ X → ℝ` on `S`:
  -- for `l ∈ S`, if `l|_Y ∈ E_W` then `α (l|_Y) / (I (l|_Y)).card`, else `β`.
  let w : StrongDual ℝ X → ℝ := fun l ↦
    if l.comp Y.subtypeL ∈ E_W then α (l.comp Y.subtypeL) / ((I (l.comp Y.subtypeL)).card : ℝ)
    else β
  have hw_pos : ∀ l ∈ S, 0 < w l := fun l _ ↦ by
    dsimp [w]
    split_ifs with hmem
    · exact div_pos (hα_pos _ hmem) (Nat.cast_pos.mpr (hI_ne _ hmem).card_pos)
    · exact hβ_pos
  -- Partition `S` into `S' = S.filter (fun l ↦ l|_Y ∈ E_W)` and `C`.
  set S' : Finset (StrongDual ℝ X) := S.filter (fun l ↦ l.comp Y.subtypeL ∈ E_W)
  have hS_union : S = S' ∪ C := by
    ext l; simp only [S', C, Finset.mem_union, Finset.mem_filter]; tauto
  have hS'_disj_C : Disjoint S' C := Finset.disjoint_left.mpr fun l h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hS'_eq_biUnion : S' = E_W.biUnion I := by
    ext l; simp only [S', I, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hlS, hmem⟩ ↦ ⟨l.comp Y.subtypeL, hmem, hlS, rfl⟩,
      fun ⟨φ, hφ, hlS, hcomp⟩ ↦ ⟨hlS, hcomp ▸ hφ⟩⟩
  have hI_disj : (E_W : Set (StrongDual ℝ Y)).PairwiseDisjoint I := fun φ₁ _ φ₂ _ hne ↦
    Finset.disjoint_left.mpr fun l h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Sum of weights over `S` equals `1`.
  have hw_sum : ∑ l ∈ S, w l = 1 := by
    rw [hS_union, Finset.sum_union hS'_disj_C, hS'_eq_biUnion, Finset.sum_biUnion hI_disj]
    have hsum_S' : ∑ φ ∈ E_W, ∑ l ∈ I φ, w l = ∑ φ ∈ E_W, α φ := by
      refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      have hcard_ne : ((I φ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hI_ne φ hφ).card_pos.ne'
      calc ∑ l ∈ I φ, w l = ∑ _l ∈ I φ, (α φ / ((I φ).card : ℝ)) :=
              Finset.sum_congr rfl fun l hl ↦ by
                have hcomp := (Finset.mem_filter.mp hl).2
                simp [w, hcomp, hφ]
        _ = ((I φ).card : ℝ) * (α φ / ((I φ).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = α φ := mul_div_cancel₀ _ hcard_ne
    have hsum_C : ∑ l ∈ C, w l = ∑ l ∈ C.attach, ∑ φ ∈ E_W, β * μ l.1 l.2 φ := by
      calc ∑ l ∈ C, w l = ∑ _l ∈ C, β := Finset.sum_congr rfl fun l hl ↦ by
              simp [w, (Finset.mem_filter.mp hl).2]
        _ = ∑ _l ∈ C.attach, β := by rw [Finset.sum_const, Finset.sum_const, Finset.card_attach]
        _ = ∑ l ∈ C.attach, ∑ φ ∈ E_W, β * μ l.1 l.2 φ := Finset.sum_congr rfl fun l _ ↦ by
              rw [← Finset.mul_sum, hμ_sum l.1 l.2, mul_one]
    rw [hsum_S', hsum_C, Finset.sum_comm]
    calc (∑ φ ∈ E_W, α φ) + ∑ φ ∈ E_W, ∑ l ∈ C.attach, β * μ l.1 l.2 φ
        = ∑ φ ∈ E_W, (α φ + ∑ l ∈ C.attach, β * μ l.1 l.2 φ) := (Finset.sum_add_distrib).symm
      _ = ∑ φ ∈ E_W, lam φ := Finset.sum_congr rfl fun φ _ ↦ by dsimp [α]; ring
      _ = 1 := hlam_sum
  -- Define `g = ∑ l ∈ S, w l • l`.
  let g : StrongDual ℝ X := ∑ l ∈ S, w l • l
  -- Check that `g.comp Y.subtypeL = f`.
  have hg_comp : g.comp Y.subtypeL = f := by
    have hcomp_sum : g.comp Y.subtypeL = ∑ l ∈ S, w l • l.comp Y.subtypeL := by
      ext y; simp [g, ContinuousLinearMap.comp_apply]
    rw [hcomp_sum, hS_union, Finset.sum_union hS'_disj_C, hS'_eq_biUnion,
      Finset.sum_biUnion hI_disj]
    have hS'_part : ∑ φ ∈ E_W, ∑ l ∈ I φ, w l • l.comp Y.subtypeL = ∑ φ ∈ E_W, α φ • φ := by
      refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      have hcard_ne : ((I φ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hI_ne φ hφ).card_pos.ne'
      calc ∑ l ∈ I φ, w l • l.comp Y.subtypeL
          = ∑ _l ∈ I φ, (α φ / ((I φ).card : ℝ)) • φ :=
              Finset.sum_congr rfl fun l hl ↦ by
                have hcomp := (Finset.mem_filter.mp hl).2
                simp [w, hcomp, hφ]
        _ = (∑ _l ∈ I φ, (α φ / ((I φ).card : ℝ))) • φ := by rw [Finset.sum_smul]
        _ = α φ • φ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]
    have hC_part : ∑ l ∈ C, w l • l.comp Y.subtypeL =
        ∑ φ ∈ E_W, (∑ l ∈ C.attach, β * μ l.1 l.2 φ) • φ := by
      calc ∑ l ∈ C, w l • l.comp Y.subtypeL
          = ∑ l ∈ C.attach, β • l.1.comp Y.subtypeL := by
              rw [← Finset.sum_attach C (fun l ↦ w l • l.comp Y.subtypeL)]
              refine Finset.sum_congr rfl fun l _ ↦ by simp [w, (Finset.mem_filter.mp l.2).2]
        _ = ∑ l ∈ C.attach, ∑ φ ∈ E_W, (β * μ l.1 l.2 φ) • φ := Finset.sum_congr rfl fun l _ ↦ by
              rw [← hμ_eq l.1 l.2, Finset.smul_sum]
              exact Finset.sum_congr rfl fun φ _ ↦ by rw [smul_smul]
        _ = ∑ φ ∈ E_W, ∑ l ∈ C.attach, (β * μ l.1 l.2 φ) • φ := Finset.sum_comm
        _ = ∑ φ ∈ E_W, (∑ l ∈ C.attach, β * μ l.1 l.2 φ) • φ := Finset.sum_congr rfl fun φ _ ↦ by
              rw [Finset.sum_smul]
    rw [hS'_part, hC_part, ← Finset.sum_add_distrib]
    calc ∑ φ ∈ E_W, (α φ • φ + (∑ l ∈ C.attach, β * μ l.1 l.2 φ) • φ)
        = ∑ φ ∈ E_W, lam φ • φ := Finset.sum_congr rfl fun φ _ ↦ by
            rw [← add_smul]; congr 1; dsimp [α]; ring
      _ = f := hlam_eq
  -- Check norm preservation and unique absolute norm attainment at `(y₀ : X)`.
  have hl_ball : ∀ l ∈ S, ‖l‖ ≤ 1 := fun l hl ↦
    mem_closedBall_zero_iff.mp (extremePoints_subset ((hS_mem l).mp hl).1)
  have hl_y₀ : ∀ l ∈ S, l (y₀ : X) = 1 := fun l hl ↦ ((hS_mem l).mp hl).2
  have hy₀X_norm : ‖(y₀ : X)‖ = 1 := by simpa using hy₀_norm
  obtain ⟨hgn, hgy₀, hg_att⟩ :=
    convexCombo_absNormAttainmentSet hy₀X_norm hw_pos hw_sum hl_ball hl_y₀
  have hg_singleton : g.absNormAttainmentSet = {(y₀ : X)} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      exact eq_of_forall_mem_span_top hS_span fun l hl ↦ by
        have hlS : l ∈ S := hS_fin.mem_toFinset.mpr hl
        rw [hg_att x hx l hlS, hl.2]
    · rintro rfl
      exact StrongDual.mem_absNormAttainmentSet_iff.mpr ⟨hy₀X_norm, by rw [hgn]; exact hgy₀⟩
  have hg_smooth : g ∈ NormedSpace.smoothPoints (StrongDual ℝ X) :=
    NormedSpace.mem_smoothPoints_strongDual_iff.mpr
      ⟨hgn, (y₀ : X), mem_sphere_zero_iff_norm.mpr hy₀X_norm, hg_singleton⟩
  exact ⟨g, hg_smooth, hg_comp, hgn.trans hfn.symm⟩

end Helpers

/-! ### Theorem 1.2: Smooth Hahn--Banach extension characterization -/

section MainTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Main smooth Hahn--Banach extension theorem**: in a finite-dimensional polyhedral real Banach
space `X`, a smooth unit functional `f` on a subspace `Y ≤ X` extends to a norm-preserving smooth
functional on `X` if and only if `f` attains its absolute norm at an extreme point of `B_Y` that is
also an extreme point of `B_X`. -/
theorem exists_smooth_hahnBanach_extension_iff (hX : NormedSpace.IsPolyhedral X)
    (Y : Submodule ℝ X) {f : StrongDual ℝ Y}
    (hf : f ∈ NormedSpace.smoothPoints (StrongDual ℝ Y)) :
    (∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ X), g.comp Y.subtypeL = f ∧ ‖g‖ = ‖f‖) ↔
      ∃ y₀ ∈ f.absNormAttainmentSet,
        y₀ ∈ (Metric.closedBall (0 : Y) 1).extremePoints ℝ ∧
          (y₀ : X) ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  obtain ⟨hfn, y₀, hy₀_sph, hy₀_att⟩ := NormedSpace.mem_smoothPoints_strongDual_iff.mp hf
  have hy₀_mem : y₀ ∈ f.absNormAttainmentSet := hy₀_att ▸ Set.mem_singleton y₀
  have hy₀_extY : y₀ ∈ (Metric.closedBall (0 : Y) 1).extremePoints ℝ :=
    StrongDual.mem_extremePoints_of_absNormAttainmentSet_eq_singleton
      (fun h0 ↦ by simp [h0] at hfn) hy₀_att
  constructor
  · rintro ⟨g, hg_smooth, hg_comp, hg_norm⟩
    obtain ⟨hgn, x₀, -, hx₀_att⟩ := NormedSpace.mem_smoothPoints_strongDual_iff.mp hg_smooth
    have hsub := StrongDual.absNormAttainmentSet_subset_of_comp_subtypeL hg_comp hg_norm
    have hy₀_in_g : (y₀ : X) ∈ g.absNormAttainmentSet := hsub ⟨y₀, hy₀_mem, rfl⟩
    have heq : (y₀ : X) = x₀ := Set.mem_singleton_iff.mp (hx₀_att ▸ hy₀_in_g)
    have hx₀_extX : x₀ ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ :=
      StrongDual.mem_extremePoints_of_absNormAttainmentSet_eq_singleton
        (fun h0 ↦ by simp [h0] at hgn) hx₀_att
    exact ⟨y₀, hy₀_mem, hy₀_extY, heq ▸ hx₀_extX⟩
  · rintro ⟨y₁, hy₁_att, -, hy₁_extX⟩
    have hy₁_eq : y₁ = y₀ := Set.mem_singleton_iff.mp (hy₀_att ▸ hy₁_att)
    exact exists_smooth_extension_of_extreme hX Y hf hy₀_att (hy₁_eq ▸ hy₁_extX)

/-- Unnormalized form of the smooth Hahn--Banach extension theorem for an arbitrary nonzero smooth
functional `f : StrongDual ℝ Y` (satisfying `(TauCeti.dualitySet ℝ f).Subsingleton`). -/
theorem exists_smooth_hahnBanach_extension_of_ne_zero_iff (hX : NormedSpace.IsPolyhedral X)
    (Y : Submodule ℝ X) {f : StrongDual ℝ Y} (hf0 : f ≠ 0)
    (hf : (TauCeti.dualitySet ℝ f).Subsingleton) :
    (∃ g : StrongDual ℝ X,
      (TauCeti.dualitySet ℝ g).Subsingleton ∧ g.comp Y.subtypeL = f ∧ ‖g‖ = ‖f‖) ↔
      ∃ y₀ ∈ f.absNormAttainmentSet,
        y₀ ∈ (Metric.closedBall (0 : Y) 1).extremePoints ℝ ∧
          (y₀ : X) ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  have hfn_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  let u : StrongDual ℝ Y := ‖f‖⁻¹ • f
  have hun : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn_pos.le), inv_mul_cancel₀ hfn_pos.ne']
  have hu_att : u.absNormAttainmentSet = f.absNormAttainmentSet :=
    StrongDual.absNormAttainmentSet_smul_of_pos f (inv_pos.mpr hfn_pos)
  have hu_smooth : u ∈ NormedSpace.smoothPoints (StrongDual ℝ Y) := by
    obtain ⟨y₀, hy₀_sph, hy₀_att⟩ := (NormedSpace.dualitySet_subsingleton_strongDual_iff hf0).mp hf
    exact NormedSpace.mem_smoothPoints_strongDual_iff.mpr ⟨hun, y₀, hy₀_sph, hu_att.trans hy₀_att⟩
  rw [← hu_att, ← exists_smooth_hahnBanach_extension_iff hX Y hu_smooth]
  constructor
  · rintro ⟨g, hg_sub, hg_comp, hg_norm⟩
    have hg0 : g ≠ 0 := fun h0 ↦ hf0 (by rw [← hg_comp, h0]; ext; simp)
    obtain ⟨x₀, hx₀_sph, hx₀_att⟩ :=
      (NormedSpace.dualitySet_subsingleton_strongDual_iff hg0).mp hg_sub
    let v : StrongDual ℝ X := ‖f‖⁻¹ • g
    have hvn : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn_pos.le), hg_norm,
        inv_mul_cancel₀ hfn_pos.ne']
    have hv_att : v.absNormAttainmentSet = {x₀} :=
      (StrongDual.absNormAttainmentSet_smul_of_pos g (inv_pos.mpr hfn_pos)).trans hx₀_att
    refine ⟨v, NormedSpace.mem_smoothPoints_strongDual_iff.mpr ⟨hvn, x₀, hx₀_sph, hv_att⟩, ?_,
      hvn.trans hun.symm⟩
    ext y
    have hgy : g (y : X) = f y := by
      simpa [comp_subtypeL_apply] using congrArg (fun l : StrongDual ℝ Y ↦ l y) hg_comp
    change ‖f‖⁻¹ * g (y : X) = ‖f‖⁻¹ * f y
    rw [hgy]
  · rintro ⟨v, hv_smooth, hv_comp, hv_norm⟩
    obtain ⟨hvn, x₀, hx₀_sph, hx₀_att⟩ := NormedSpace.mem_smoothPoints_strongDual_iff.mp hv_smooth
    let g : StrongDual ℝ X := ‖f‖ • v
    have hgn : ‖g‖ = ‖f‖ := by
      rw [norm_smul, Real.norm_of_nonneg hfn_pos.le, hvn, mul_one]
    have hg0 : g ≠ 0 := norm_pos_iff.mp (hgn.symm ▸ hfn_pos)
    have hg_att : g.absNormAttainmentSet = {x₀} :=
      (StrongDual.absNormAttainmentSet_smul_of_pos v hfn_pos).trans hx₀_att
    refine ⟨g, (NormedSpace.dualitySet_subsingleton_strongDual_iff hg0).mpr ⟨x₀, hx₀_sph, hg_att⟩,
      ?_, hgn⟩
    ext y
    have hvy : v (y : X) = ‖f‖⁻¹ * f y := by
      simpa [u, comp_subtypeL_apply, smul_eq_mul] using
        congrArg (fun l : StrongDual ℝ Y ↦ l y) hv_comp
    change ‖f‖ * v (y : X) = f y
    rw [hvy, ← mul_assoc, mul_inv_cancel₀ hfn_pos.ne', one_mul]

/-! ### Corollaries 1.3 and 1.4: Subspaces with universal smooth extensions -/

/-- For a nonzero subspace `Y` of a finite-dimensional polyhedral real Banach space `X`, every
smooth functional on `Y` admits a norm-preserving smooth extension to `X` if and only if
`ext(B_Y) ⊆ ext(B_X)`. -/
theorem forall_smooth_exists_extension_iff_extremePoints_subset (hX : NormedSpace.IsPolyhedral X)
    {Y : Submodule ℝ X} (hY : Y ≠ ⊥) :
    (∀ f ∈ NormedSpace.smoothPoints (StrongDual ℝ Y),
      ∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ X), g.comp Y.subtypeL = f ∧ ‖g‖ = ‖f‖) ↔
      Subtype.val '' (Metric.closedBall (0 : Y) 1).extremePoints ℝ ⊆
        (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  have : Nontrivial Y := nontrivial_of_submodule_ne_bot hY
  have : FiniteDimensional ℝ (StrongDual ℝ Y) := finiteDim_strongDual Y
  have hYpoly : NormedSpace.IsPolyhedral Y := hX.submodule Y
  constructor
  · rintro hall _ ⟨y₀, hy₀_ext, rfl⟩
    let W : Set (StrongDual ℝ Y) := {l ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 | l y₀ = 1}
    have hW_facet : Convex.IsFacet (Metric.closedBall (0 : StrongDual ℝ Y) 1) W :=
      supportFace_isFacet_dual hYpoly hy₀_ext
    obtain ⟨f, hf_int⟩ :=
      isPolytope_intrinsicInterior_nonempty
        (hYpoly.dual.isPolytope_closedBall.of_isFace hW_facet.1) hW_facet.2.1
    have hf_smooth : f ∈ NormedSpace.smoothPoints (StrongDual ℝ Y) :=
      hYpoly.dual.mem_smoothPoints_iff_exists_isFacet_intrinsicInterior.mpr ⟨W, hW_facet, hf_int⟩
    have hfW : f ∈ W := intrinsicInterior_subset hf_int
    have hfn : ‖f‖ = 1 := (NormedSpace.mem_smoothPoints_iff.mp hf_smooth).1
    have hy₀_norm : ‖y₀‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hy₀_ext)
    have hy₀_att : y₀ ∈ f.absNormAttainmentSet :=
      StrongDual.mem_absNormAttainmentSet_iff.mpr ⟨hy₀_norm, by rw [hfn]; exact hfW.2⟩
    obtain ⟨y₁, hy₁_att, -, hy₁_extX⟩ :=
      (exists_smooth_hahnBanach_extension_iff hX Y hf_smooth).mp (hall f hf_smooth)
    obtain ⟨-, z₀, -, hz₀_att⟩ := NormedSpace.mem_smoothPoints_strongDual_iff.mp hf_smooth
    have hy₀_eq : y₀ = y₁ := by
      have h0 : y₀ = z₀ := Set.mem_singleton_iff.mp (hz₀_att ▸ hy₀_att)
      have h1 : y₁ = z₀ := Set.mem_singleton_iff.mp (hz₀_att ▸ hy₁_att)
      exact h0.trans h1.symm
    exact hy₀_eq ▸ hy₁_extX
  · intro hsub f hf_smooth
    obtain ⟨hfn, y₀, -, hy₀_att⟩ := NormedSpace.mem_smoothPoints_strongDual_iff.mp hf_smooth
    have hy₀_extY : y₀ ∈ (Metric.closedBall (0 : Y) 1).extremePoints ℝ :=
      StrongDual.mem_extremePoints_of_absNormAttainmentSet_eq_singleton
        (fun h0 ↦ by simp [h0] at hfn) hy₀_att
    exact (exists_smooth_hahnBanach_extension_iff hX Y hf_smooth).mpr
      ⟨y₀, hy₀_att ▸ Set.mem_singleton y₀, hy₀_extY, hsub ⟨y₀, hy₀_extY, rfl⟩⟩

/-- For a nonzero subspace `Y` of a finite-dimensional polyhedral real Banach space `X`, the smooth
points of `Y^*` coincide with the unit-norm restrictions of smooth points of `X^*` if and only if
`ext(B_Y) ⊆ ext(B_X)`. -/
theorem smoothPoints_dual_eq_restrict_iff_extremePoints_subset (hX : NormedSpace.IsPolyhedral X)
    {Y : Submodule ℝ X} (hY : Y ≠ ⊥) :
    NormedSpace.smoothPoints (StrongDual ℝ Y) =
      {f : StrongDual ℝ Y | ∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ X),
        f = g.comp Y.subtypeL ∧ ‖g.comp Y.subtypeL‖ = 1} ↔
      Subtype.val '' (Metric.closedBall (0 : Y) 1).extremePoints ℝ ⊆
        (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  have hRHS_sub : {f : StrongDual ℝ Y | ∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ X),
      f = g.comp Y.subtypeL ∧ ‖g.comp Y.subtypeL‖ = 1} ⊆
      NormedSpace.smoothPoints (StrongDual ℝ Y) := by
    rintro f ⟨g, hg_smooth, rfl, hres_norm⟩
    have : Nontrivial Y := nontrivial_of_submodule_ne_bot hY
    obtain ⟨hgn, x₀, -, hx₀_att⟩ := NormedSpace.mem_smoothPoints_strongDual_iff.mp hg_smooth
    let res : StrongDual ℝ Y := g.comp Y.subtypeL
    obtain ⟨y₀, hy₀_att⟩ := res.absNormAttainmentSet_nonempty
    have hsub := StrongDual.absNormAttainmentSet_subset_of_comp_subtypeL (f := res) rfl
      (hgn.trans hres_norm.symm)
    have huniq : res.absNormAttainmentSet = {y₀} := by
      ext y
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ hy₀_att⟩
      have h1 : (y : X) = x₀ := Set.mem_singleton_iff.mp (hx₀_att ▸ hsub ⟨y, hy, rfl⟩)
      have h2 : (y₀ : X) = x₀ := Set.mem_singleton_iff.mp (hx₀_att ▸ hsub ⟨y₀, hy₀_att, rfl⟩)
      exact Subtype.ext (h1.trans h2.symm)
    exact NormedSpace.mem_smoothPoints_strongDual_iff.mpr
      ⟨hres_norm, y₀, res.absNormAttainmentSet_subset_sphere hy₀_att, huniq⟩
  rw [← forall_smooth_exists_extension_iff_extremePoints_subset hX hY]
  constructor
  · intro hEq f hf
    have hfn : ‖f‖ = 1 := (NormedSpace.mem_smoothPoints_iff.mp hf).1
    obtain ⟨g, hg_smooth, hf_eq, -⟩ := hEq ▸ hf
    have hgn : ‖g‖ = 1 := (NormedSpace.mem_smoothPoints_iff.mp hg_smooth).1
    exact ⟨g, hg_smooth, hf_eq.symm, hgn.trans hfn.symm⟩
  · intro hall
    refine Subset.antisymm (fun f hf ↦ ?_) hRHS_sub
    have hfn : ‖f‖ = 1 := (NormedSpace.mem_smoothPoints_iff.mp hf).1
    obtain ⟨g, hg_smooth, hg_comp, -⟩ := hall f hf
    exact ⟨g, hg_smooth, hg_comp.symm, by rw [hg_comp, hfn]⟩

/-! ### Theorem 3.1 and Corollary 3.2: Restrictions of extreme functionals -/

/-- **Extreme restriction theorem**: in a finite-dimensional polyhedral real Banach space `X` with
a nonzero subspace `Y ≤ X`, an extreme point `g` of `B_{X^*}` restricts to an extreme point of
`B_{Y^*}` if and only if the absolute norm-attainment set of `g` contains a smooth point of `Y`. -/
theorem restrict_mem_extremePoints_iff_absNormAttainmentSet_inter_smoothPoints
    (hX : NormedSpace.IsPolyhedral X) {Y : Submodule ℝ X} (hY : Y ≠ ⊥) {g : StrongDual ℝ X}
    (hg : g ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :
    g.comp Y.subtypeL ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ ↔
      (g.absNormAttainmentSet ∩ Subtype.val '' NormedSpace.smoothPoints Y).Nonempty := by
  have : Nontrivial Y := nontrivial_of_submodule_ne_bot hY
  have : Nontrivial X := nontrivial_ambient_of_nontrivial (Y := Y)
  have hYpoly : NormedSpace.IsPolyhedral Y := hX.submodule Y
  have hgn : ‖g‖ = 1 := mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hg)
  let f : StrongDual ℝ Y := g.comp Y.subtypeL
  constructor
  · intro hf_ext
    have hfn : ‖f‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hf_ext)
    have hF_facet : Convex.IsFacet (Metric.closedBall (0 : Y) 1) f.absNormAttainmentSet :=
      hYpoly.isFacet_iff_existsUnique_absNormAttainmentSet.mpr
        ⟨f, ⟨hf_ext, rfl⟩, fun f' ⟨hf'_ext, hf'_eq⟩ ↦ by
          have h1 : f.absNormAttainmentSet = f.normExposedFace :=
            StrongDual.absNormAttainmentSet_eq_normExposedFace_of_norm_eq_one hfn
          have hf'n : ‖f'‖ = 1 :=
            mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hf'_ext)
          have h2 : f'.absNormAttainmentSet = f'.normExposedFace :=
            StrongDual.absNormAttainmentSet_eq_normExposedFace_of_norm_eq_one hf'n
          have hF : Convex.IsFacet (Metric.closedBall (0 : Y) 1) f.normExposedFace :=
            (NormedSpace.normExposedFace_isFacet_iff_mem_extremePoints_dual hYpoly
              (mem_sphere_zero_iff_norm.mpr hfn)).mpr hf_ext
          obtain ⟨_, _, huniq⟩ := NormedSpace.existsUnique_dual_of_isFacet hYpoly hF
          exact (huniq f' ⟨hf'_ext, by rw [← h2, ← hf'_eq, h1]⟩).trans
            (huniq f ⟨hf_ext, rfl⟩).symm⟩
    obtain ⟨y₀, hy₀_int⟩ :=
      isPolytope_intrinsicInterior_nonempty
        (hYpoly.isPolytope_closedBall.of_isFace hF_facet.1) hF_facet.2.1
    have hy₀_smooth : y₀ ∈ NormedSpace.smoothPoints Y :=
      hYpoly.mem_smoothPoints_iff_exists_isFacet_intrinsicInterior.mpr
        ⟨f.absNormAttainmentSet, hF_facet, hy₀_int⟩
    have hsub := StrongDual.absNormAttainmentSet_subset_of_comp_subtypeL (f := f) rfl
      (hgn.trans hfn.symm)
    exact ⟨(y₀ : X), hsub ⟨y₀, intrinsicInterior_subset hy₀_int, rfl⟩, ⟨y₀, hy₀_smooth, rfl⟩⟩
  · rintro ⟨_, hy₀_g, ⟨y₀, hy₀_smooth, rfl⟩⟩
    obtain ⟨hy₀_norm, hgy₀⟩ := StrongDual.mem_absNormAttainmentSet_iff.mp hy₀_g
    rw [hgn] at hgy₀
    have hy₀Y_norm : ‖y₀‖ = 1 := by simpa using hy₀_norm
    have hfn : ‖f‖ = 1 := le_antisymm ((norm_comp_subtypeL_le g).trans hgn.le) <| by
      have hop := f.le_opNorm y₀
      have hfy₀ : f y₀ = 1 := hgy₀
      rwa [hfy₀, hy₀Y_norm, mul_one, Real.norm_eq_abs, abs_one] at hop
    have hfy₀ : f y₀ = 1 := hgy₀
    obtain ⟨_, h, ⟨hhn, hhy₀⟩, huniq⟩ :=
      NormedSpace.mem_smoothPoints_iff_existsUnique_dual.mp hy₀_smooth
    have hfh : f = h := huniq f ⟨hfn, hfy₀⟩
    refine mem_extremePoints_iff_left.mpr ⟨mem_closedBall_zero_iff.mpr hfn.le,
      fun f₁ hf₁ f₂ hf₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have h1_le : f₁ y₀ ≤ 1 := (Real.le_norm_self _).trans <| (f₁.le_opNorm y₀).trans <| by
      rw [hy₀Y_norm, mul_one]; exact mem_closedBall_zero_iff.mp hf₁
    have h2_le : f₂ y₀ ≤ 1 := (Real.le_norm_self _).trans <| (f₂.le_opNorm y₀).trans <| by
      rw [hy₀Y_norm, mul_one]; exact mem_closedBall_zero_iff.mp hf₂
    have hsum : a * f₁ y₀ + b * f₂ y₀ = 1 := by
      have hc := congrArg (fun l : StrongDual ℝ Y ↦ l y₀) hcomb
      simpa [hgy₀] using hc
    have hf₁y₀ : f₁ y₀ = 1 := by
      have h1 : 0 ≤ a * (1 - f₁ y₀) := mul_nonneg ha.le (sub_nonneg.mpr h1_le)
      have h2 : 0 ≤ b * (1 - f₂ y₀) := mul_nonneg hb.le (sub_nonneg.mpr h2_le)
      have h0 : a * (1 - f₁ y₀) + b * (1 - f₂ y₀) = 0 := by nlinarith
      have hmul0 : a * (1 - f₁ y₀) = 0 := by linarith
      have hsub0 : 1 - f₁ y₀ = 0 := (mul_eq_zero.mp hmul0).resolve_left ha.ne'
      linarith
    have hf₁n : ‖f₁‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hf₁) <| by
      have hop := f₁.le_opNorm y₀
      rwa [hf₁y₀, hy₀Y_norm, mul_one, Real.norm_eq_abs, abs_one] at hop
    exact (huniq f₁ ⟨hf₁n, hf₁y₀⟩).trans hfh.symm

/-- For a nonzero subspace `Y` of a finite-dimensional polyhedral real Banach space `X`, the extreme
points of `B_{Y^*}` are precisely the restrictions of extreme points `g` of `B_{X^*}` whose
absolute norm-attainment set meets the smooth points of `Y`. -/
theorem extremePoints_dual_eq_restrict_of_inter_smoothPoints_nonempty
    (hX : NormedSpace.IsPolyhedral X) {Y : Submodule ℝ X} (hY : Y ≠ ⊥) :
    (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ =
      {f : StrongDual ℝ Y | ∃ g ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ,
        f = g.comp Y.subtypeL ∧
          (g.absNormAttainmentSet ∩ Subtype.val '' NormedSpace.smoothPoints Y).Nonempty} := by
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hf_ext
    obtain ⟨g, hg_ext, hg_comp⟩ := StrongDual.exists_extremePoints_extension Y hf_ext
    have hne := (restrict_mem_extremePoints_iff_absNormAttainmentSet_inter_smoothPoints
      hX hY hg_ext).mp (hg_comp.symm ▸ hf_ext)
    exact ⟨g, hg_ext, hg_comp.symm, hne⟩
  · rintro ⟨g, hg_ext, rfl, hne⟩
    exact (restrict_mem_extremePoints_iff_absNormAttainmentSet_inter_smoothPoints
      hX hY hg_ext).mpr hne

end MainTheorems

end Papers.arxiv_2606_03701
