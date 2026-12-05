module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani, "On Parallel and
   Batch-Cutting Strategies for Norm-Minimization-Based Convex Vector Optimization",
   arXiv:2606.05617, https://arxiv.org/abs/2606.05617, DOI:
   https://doi.org/10.1016/j.cam.2026.118013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.Conic.ProperCone

import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Convex Vector Optimization Setting and Supporting Halfspaces

This module formalizes the foundational convex vector optimization (CVOP) setting, standing
hypotheses, upper image, compact convex slices, and supporting halfspaces:

1. **Ordering cone and partial order**: `ConvexVectorOpt.IsCvopCone` characterizes closed, solid,
   salient, nontrivial, finitely generated (polyhedral) ordering cones in
   `EuclideanSpace ℝ (Fin q)`, together with the Minkowski–Weyl equivalence to
   `TauCeti.IsConvexPolyhedron` (`ConvexVectorOpt.isCvopCone_iff_isConvexPolyhedron`), the
   nonnegative orthant witness (`ConvexVectorOpt.isCvopCone_nonnegOrthant`), and the induced cone
   partial order `ConvexVectorOpt.coneLe`.
2. **$C$-convexity and standing hypotheses**: `ConvexVectorOpt.IsConeConvexOn` (including its
   characterization and construction for the nonnegative orthant) and
   `ConvexVectorOpt.StandingAssumptions` bundling all regularity hypotheses on `(C, X, Γ)`.
3. **Upper image and compact convex slices**: `ConvexVectorOpt.upperImage` (nonemptiness, convexity,
   closedness, and nonempty interior), `ConvexVectorOpt.IsUpperImageSlice`, and the existence
   theorem `ConvexVectorOpt.exists_isUpperImageSlice_of_standingAssumptions`.
4. **Supporting halfspaces and polyhedral cuts**: `ConvexVectorOpt.outerHalfspace` and
   `ConvexVectorOpt.inwardHalfspace`, their duality under normal negation
   (`ConvexVectorOpt.inwardHalfspace_eq_outerHalfspace_neg`), containment, convexity, closedness,
   polyhedrality (`ConvexVectorOpt.isConvexPolyhedron_inwardHalfspace`), polytopality preservation
   under single and finite batch cuts (`ConvexVectorOpt.isPolytope_inter_inwardHalfspace`,
   `ConvexVectorOpt.isPolytope_inter_biInter_inwardHalfspace`), and inball existence from nonempty
   interior (`ConvexVectorOpt.inball_subset_of_nonempty_interior`).

## Main declarations

- `ConvexVectorOpt.IsCvopCone`, `ConvexVectorOpt.isCvopCone_iff_isConvexPolyhedron`,
  `ConvexVectorOpt.isCvopCone_nonnegOrthant`, `ConvexVectorOpt.coneLe`,
  `ConvexVectorOpt.coneLe_refl`, `ConvexVectorOpt.coneLe_trans`,
  `ConvexVectorOpt.coneLe_antisymm`, `ConvexVectorOpt.coneLe_nonnegOrthant_iff`.
- `ConvexVectorOpt.IsConeConvexOn`, `ConvexVectorOpt.isConeConvexOn_nonnegOrthant_iff`,
  `ConvexVectorOpt.IsConeConvexOn.of_convexOn_coords`, `ConvexVectorOpt.StandingAssumptions`.
- `ConvexVectorOpt.upperImage`, `ConvexVectorOpt.image_subset_upperImage`,
  `ConvexVectorOpt.upperImage_nonempty`, `ConvexVectorOpt.convex_upperImage`,
  `ConvexVectorOpt.isClosed_upperImage`, `ConvexVectorOpt.nonempty_interior_upperImage`,
  `ConvexVectorOpt.IsUpperImageSlice`,
  `ConvexVectorOpt.exists_isUpperImageSlice_of_standingAssumptions`.
- `ConvexVectorOpt.outerHalfspace`, `ConvexVectorOpt.inwardHalfspace`,
  `ConvexVectorOpt.inwardHalfspace_eq_outerHalfspace_neg`,
  `ConvexVectorOpt.subset_outerHalfspace`, `ConvexVectorOpt.subset_inwardHalfspace`,
  `ConvexVectorOpt.isClosed_inwardHalfspace`, `ConvexVectorOpt.convex_inwardHalfspace`,
  `ConvexVectorOpt.isConvexPolyhedron_inwardHalfspace`,
  `ConvexVectorOpt.isPolytope_inter_inwardHalfspace`,
  `ConvexVectorOpt.isPolytope_inter_biInter_inwardHalfspace`,
  `ConvexVectorOpt.inball_subset_of_nonempty_interior`.

## Source correspondence

Formalizes Section 2 (`\label{sec:prelim}`, `\label{ass:standing}`) and supporting halfspace cuts
from Section 4 (`\label{sec:batch}`) of `main.tex`.

-/

@[expose] public section

open Set
open scoped Pointwise

namespace Papers.arxiv_2606_05617.ConvexVectorOpt

/-! ### Ordering cone and induced partial order -/

section OrderingCone

/-- A CVOP ordering cone in `EuclideanSpace ℝ (Fin q)` is a proper cone that is salient (pointed),
solid (nonempty interior), nontrivial (`C ≠ ⊥`), and finitely generated (polyhedral). -/
def IsCvopCone {q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))) : Prop :=
  C.IsSalient ∧ C.IsSolid ∧ C ≠ ⊥ ∧ (C : PointedCone ℝ (EuclideanSpace ℝ (Fin q))).FG

/-- Definitional equality for `ConvexVectorOpt.IsCvopCone`. -/
lemma isCvopCone_def {q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))) :
    IsCvopCone C =
      (C.IsSalient ∧ C.IsSolid ∧ C ≠ ⊥ ∧ (C : PointedCone ℝ (EuclideanSpace ℝ (Fin q))).FG) :=
  rfl

/-- Characterization of `ConvexVectorOpt.IsCvopCone`. -/
@[simp, grind =] lemma isCvopCone_iff {q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))} :
    IsCvopCone C ↔
      C.IsSalient ∧ C.IsSolid ∧ C ≠ ⊥ ∧ (C : PointedCone ℝ (EuclideanSpace ℝ (Fin q))).FG :=
  .rfl

/-- A CVOP ordering cone is salient. -/
theorem IsCvopCone.isSalient {q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    (hC : IsCvopCone C) : C.IsSalient := hC.1

/-- A CVOP ordering cone is solid. -/
theorem IsCvopCone.isSolid {q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    (hC : IsCvopCone C) : C.IsSolid := hC.2.1

/-- A CVOP ordering cone is nontrivial (`C ≠ ⊥`). -/
theorem IsCvopCone.ne_bot {q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    (hC : IsCvopCone C) : C ≠ ⊥ := hC.2.2.1

/-- A CVOP ordering cone is finitely generated as a pointed cone. -/
theorem IsCvopCone.fg {q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    (hC : IsCvopCone C) : (C : PointedCone ℝ (EuclideanSpace ℝ (Fin q))).FG := hC.2.2.2

/-- A CVOP ordering cone is regular (salient and solid). -/
theorem IsCvopCone.isRegular {q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    (hC : IsCvopCone C) : C.IsRegular := ⟨hC.isSalient, hC.isSolid⟩

private lemma fg_iff_isConvexPolyhedron {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : ProperCone ℝ E) :
    (C : PointedCone ℝ E).FG ↔ TauCeti.IsConvexPolyhedron (C : Set E) := by
  classical
  constructor
  · intro hfg
    obtain ⟨s, hs⟩ := hfg.cone_dualFG
    let g : s → (E →ᴬ[ℝ] ℝ) := fun f ↦ (-f.1.toContinuousLinearMap).toContinuousAffineMap
    convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
    ext v
    have hmem : v ∈ C ↔ ∀ f ∈ s, 0 ≤ f v := by
      change v ∈ (C : PointedCone ℝ E) ↔ _; rw [← hs]; exact Iff.rfl
    simp only [SetLike.mem_coe, hmem, Set.mem_ofPred_eq, Subtype.forall, g,
      ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply,
      LinearMap.coe_toContinuousLinearMap', neg_nonpos]
  · intro hpoly
    obtain ⟨m, g, hCeq⟩ := TauCeti.isConvexPolyhedron_iff.mp hpoly
    let F : Finset (Module.Dual ℝ E) :=
      Finset.univ.image fun i : Fin m ↦ -(g i).contLinear.toLinearMap
    have hdual : (C : PointedCone ℝ E) = PointedCone.dual LinearMap.id (F : Set _) := by
      ext x
      simp only [SetLike.mem_coe, PointedCone.mem_dual, LinearMap.id_apply,
        Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Left.nonneg_neg_iff, F]
      constructor
      · intro hx i
        by_contra hpos
        push Not at hpos
        let t : ℝ := (|g i 0| + 1) / (g i).contLinear x
        have ht_pos : 0 < t := div_pos (by positivity) hpos
        have htx : t • x ∈ (C : Set E) := C.smul_mem hx ht_pos.le
        rw [hCeq] at htx
        have hval : g i (t • x) - g i 0 = t * (g i).contLinear x := by
          have hsub := (g i).contLinear_apply_vsub (t • x) 0
          simp only [vsub_eq_sub, sub_zero, map_smul, smul_eq_mul] at hsub
          exact hsub.symm
        have hmul : t * (g i).contLinear x = |g i 0| + 1 := by
          dsimp [t]
          exact div_mul_cancel₀ _ hpos.ne'
        have hgt : 0 < g i (t • x) := by linarith [neg_abs_le (g i 0)]
        exact (not_le_of_gt hgt) (htx i)
      · intro hlin
        have h0 : ∀ i, g i 0 ≤ 0 := by
          have hzero : (0 : E) ∈ (C : Set E) := C.zero_mem
          rw [hCeq] at hzero
          exact hzero
        have hxC : x ∈ (C : Set E) := by
          rw [hCeq]
          intro i
          have hsub := (g i).contLinear_apply_vsub x 0
          simp only [vsub_eq_sub, sub_zero] at hsub
          linarith [hlin i, h0 i]
        exact hxC
    exact PointedCone.fg_iff_dualFG.mpr ⟨F, hdual.symm⟩

/-- Equivalence between finite generation of a CVOP ordering cone and being a convex polyhedron
(`TauCeti.IsConvexPolyhedron`). -/
theorem isCvopCone_iff_isConvexPolyhedron {q : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))} :
    IsCvopCone C ↔
      C.IsSalient ∧ C.IsSolid ∧ C ≠ ⊥ ∧
        TauCeti.IsConvexPolyhedron (C : Set (EuclideanSpace ℝ (Fin q))) := by
  rw [isCvopCone_iff, fg_iff_isConvexPolyhedron]

/-- For `1 ≤ q`, the nonnegative orthant in `EuclideanSpace ℝ (Fin q)` is a CVOP ordering cone. -/
theorem isCvopCone_nonnegOrthant {q : ℕ} (hq : 1 ≤ q) :
    IsCvopCone (ProperCone.nonnegOrthant (Fin q)) := by
  have hreg : (ProperCone.nonnegOrthant (Fin q)).IsRegular :=
    ProperCone.isRegular_nonnegOrthant (Fin q)
  have hne : ProperCone.nonnegOrthant (Fin q) ≠ ⊥ := by
    intro hbot
    let i₀ : Fin q := ⟨0, hq⟩
    have hmem : EuclideanSpace.single i₀ (1 : ℝ) ∈ ProperCone.nonnegOrthant (Fin q) := by
      rw [ProperCone.mem_nonnegOrthant_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin q) ↦ z.ofLp i₀) hmem
    simp at h0
  let g : Fin q → (EuclideanSpace ℝ (Fin q) →ᴬ[ℝ] ℝ) := fun i ↦
    (-(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin q ↦ ℝ) i)).toContinuousAffineMap
  have hpoly : TauCeti.IsConvexPolyhedron
      (ProperCone.nonnegOrthant (Fin q) : Set (EuclideanSpace ℝ (Fin q))) := by
    convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
    ext x
    simp only [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff, Set.mem_ofPred_eq, g,
      ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply, PiLp.proj_apply, neg_nonpos]
  exact isCvopCone_iff_isConvexPolyhedron.mpr ⟨hreg.isSalient, hreg.isSolid, hne, hpoly⟩

/-- Cone partial order `x ≤_C y` induced by a proper cone `C`: `y - x ∈ C`. -/
def coneLe {q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (x y : EuclideanSpace ℝ (Fin q)) : Prop :=
  y - x ∈ C

/-- Definitional equality for `ConvexVectorOpt.coneLe`. -/
lemma coneLe_def {q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (x y : EuclideanSpace ℝ (Fin q)) :
    coneLe C x y = (y - x ∈ C) := rfl

/-- Characterization of `ConvexVectorOpt.coneLe`. -/
@[simp, grind =] lemma coneLe_iff {q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {x y : EuclideanSpace ℝ (Fin q)} :
    coneLe C x y ↔ y - x ∈ C := .rfl

/-- Reflexivity of the cone order `coneLe C`. -/
theorem coneLe_refl {q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (x : EuclideanSpace ℝ (Fin q)) : coneLe C x x := by
  rw [coneLe_iff, sub_self]
  exact C.zero_mem

/-- Transitivity of the cone order `coneLe C`. -/
theorem coneLe_trans {q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {x y z : EuclideanSpace ℝ (Fin q)} (hxy : coneLe C x y) (hyz : coneLe C y z) :
    coneLe C x z := by
  rw [coneLe_iff] at hxy hyz ⊢
  rw [show z - x = (z - y) + (y - x) by abel]
  exact C.add_mem hyz hxy

/-- Antisymmetry of the cone order `coneLe C` for a salient proper cone `C`. -/
theorem coneLe_antisymm {q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    (hC : C.IsSalient) {x y : EuclideanSpace ℝ (Fin q)}
    (hxy : coneLe C x y) (hyx : coneLe C y x) : x = y := by
  rw [coneLe_iff] at hxy hyx
  have hneg : -(y - x) ∈ C := by simpa [neg_sub] using hyx
  have h0 : y - x = 0 := hC hxy hneg
  exact (sub_eq_zero.mp h0).symm

/-- Characterization of the cone order for the nonnegative orthant in `EuclideanSpace ℝ (Fin q)`. -/
theorem coneLe_nonnegOrthant_iff {q : ℕ} {x y : EuclideanSpace ℝ (Fin q)} :
    coneLe (ProperCone.nonnegOrthant (Fin q)) x y ↔ ∀ i : Fin q, x.ofLp i ≤ y.ofLp i := by
  rw [coneLe_iff, ProperCone.mem_nonnegOrthant_iff]
  exact forall_congr' fun i ↦ by
    rw [WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg]

end OrderingCone

/-! ### $C$-convexity and standing hypotheses -/

section ConeConvexAndStanding

/-- A map `Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)` is `$C$-convex` on `X` if
`Γ (a • x + b • y) ≤_C a • Γ x + b • Γ y` for all `x, y ∈ X` and `a, b ≥ 0` with `a + b = 1`. -/
def IsConeConvexOn {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    coneLe C (Γ (a • x + b • y)) (a • Γ x + b • Γ y)

/-- Definitional equality for `ConvexVectorOpt.IsConeConvexOn`. -/
lemma isConeConvexOn_def {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)) :
    IsConeConvexOn C X Γ =
      (∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        coneLe C (Γ (a • x + b • y)) (a • Γ x + b • Γ y)) :=
  rfl

/-- Characterization of `ConvexVectorOpt.IsConeConvexOn`. -/
@[simp, grind =] lemma isConeConvexOn_iff {n q : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)} :
    IsConeConvexOn C X Γ ↔
      ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        coneLe C (Γ (a • x + b • y)) (a • Γ x + b • Γ y) :=
  .rfl

/-- Over a convex feasible set `X`, `Γ` is convex with respect to the nonnegative orthant if and
only if each coordinate function `x ↦ (Γ x).ofLp i` is convex on `X`. -/
theorem isConeConvexOn_nonnegOrthant_iff {n q : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : Convex ℝ X) {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)} :
    IsConeConvexOn (ProperCone.nonnegOrthant (Fin q)) X Γ ↔
      ∀ i : Fin q, ConvexOn ℝ X (fun x ↦ (Γ x).ofLp i) := by
  simp only [isConeConvexOn_iff, coneLe_nonnegOrthant_iff, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h i
    refine ⟨hX, fun x hx y hy a b ha hb hab ↦ h hx hy ha hb hab i⟩
  · intro h x hx y hy a b ha hb hab i
    exact (h i).2 hx hy ha hb hab

/-- Coordinatewise convexity on `X` implies `$C$-convexity` with respect to the nonnegative
orthant. -/
theorem IsConeConvexOn.of_convexOn_coords {n q : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
    (h : ∀ i : Fin q, ConvexOn ℝ X (fun x ↦ (Γ x).ofLp i)) :
    IsConeConvexOn (ProperCone.nonnegOrthant (Fin q)) X Γ := by
  intro x hx y hy a b ha hb hab
  rw [coneLe_nonnegOrthant_iff]
  intro i
  simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (h i).2 hx hy ha hb hab

/-- Standing hypotheses for a convex vector optimization problem `(C, X, Γ)`:
`2 ≤ q`, `C` is a CVOP ordering cone, `X` is nonempty compact convex with nonempty interior, and
`Γ` is continuous and `$C$-convex` on `X`. -/
def StandingAssumptions {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)) : Prop :=
  2 ≤ q ∧ IsCvopCone C ∧ X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ (interior X).Nonempty ∧
    ContinuousOn Γ X ∧ IsConeConvexOn C X Γ

/-- Definitional equality for `ConvexVectorOpt.StandingAssumptions`. -/
lemma standingAssumptions_def {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)) :
    StandingAssumptions C X Γ =
      (2 ≤ q ∧ IsCvopCone C ∧ X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ (interior X).Nonempty ∧
        ContinuousOn Γ X ∧ IsConeConvexOn C X Γ) :=
  rfl

/-- Characterization of `ConvexVectorOpt.StandingAssumptions`. -/
@[simp, grind =] lemma standingAssumptions_iff {n q : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)} :
    StandingAssumptions C X Γ ↔
      2 ≤ q ∧ IsCvopCone C ∧ X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ (interior X).Nonempty ∧
        ContinuousOn Γ X ∧ IsConeConvexOn C X Γ :=
  .rfl

section StandingProjections

variable {n q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}

/-- Objective dimension is at least `2` under `StandingAssumptions`. -/
theorem StandingAssumptions.two_le (h : StandingAssumptions C X Γ) : 2 ≤ q := h.1

/-- Ordering cone satisfies `IsCvopCone` under `StandingAssumptions`. -/
theorem StandingAssumptions.isCvopCone (h : StandingAssumptions C X Γ) : IsCvopCone C := h.2.1

/-- Feasible set `X` is nonempty under `StandingAssumptions`. -/
theorem StandingAssumptions.nonempty_X (h : StandingAssumptions C X Γ) : X.Nonempty := h.2.2.1

/-- Feasible set `X` is compact under `StandingAssumptions`. -/
theorem StandingAssumptions.isCompact_X (h : StandingAssumptions C X Γ) : IsCompact X := h.2.2.2.1

/-- Feasible set `X` is convex under `StandingAssumptions`. -/
theorem StandingAssumptions.convex_X (h : StandingAssumptions C X Γ) : Convex ℝ X := h.2.2.2.2.1

/-- Feasible set `X` has nonempty interior under `StandingAssumptions`. -/
theorem StandingAssumptions.nonempty_interior_X (h : StandingAssumptions C X Γ) :
    (interior X).Nonempty := h.2.2.2.2.2.1

/-- Objective map `Γ` is continuous on `X` under `StandingAssumptions`. -/
theorem StandingAssumptions.continuousOn_Gamma (h : StandingAssumptions C X Γ) :
    ContinuousOn Γ X := h.2.2.2.2.2.2.1

/-- Objective map `Γ` is `$C$-convex` on `X` under `StandingAssumptions`. -/
theorem StandingAssumptions.isConeConvexOn_Gamma (h : StandingAssumptions C X Γ) :
    IsConeConvexOn C X Γ := h.2.2.2.2.2.2.2

end StandingProjections

end ConeConvexAndStanding

/-! ### Upper image and compact convex slices -/

section UpperImageAndSlices

/-- The upper image `Γ(X) + C` of the CVOP `(C, X, Γ)` in `EuclideanSpace ℝ (Fin q)`. -/
def upperImage {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  Γ '' X + (C : Set (EuclideanSpace ℝ (Fin q)))

/-- Definitional equality for `ConvexVectorOpt.upperImage`. -/
lemma upperImage_def {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)) :
    upperImage C X Γ = Γ '' X + (C : Set (EuclideanSpace ℝ (Fin q))) :=
  rfl

/-- Membership criterion for `ConvexVectorOpt.upperImage`. -/
@[simp, grind =] lemma mem_upperImage_iff {n q : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
    {y : EuclideanSpace ℝ (Fin q)} :
    y ∈ upperImage C X Γ ↔ ∃ x ∈ X, ∃ c ∈ C, Γ x + c = y := by
  rw [upperImage_def, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, c, hc, rfl⟩
    exact ⟨x, hx, c, hc, rfl⟩
  · rintro ⟨x, hx, c, hc, rfl⟩
    exact ⟨Γ x, ⟨x, hx, rfl⟩, c, hc, rfl⟩

/-- Order characterization of membership in `ConvexVectorOpt.upperImage`. -/
theorem mem_upperImage_iff_exists_coneLe {n q : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
    {y : EuclideanSpace ℝ (Fin q)} :
    y ∈ upperImage C X Γ ↔ ∃ x ∈ X, coneLe C (Γ x) y := by
  rw [mem_upperImage_iff]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦
    ⟨fun ⟨c, hc, hce⟩ ↦ by rwa [coneLe_iff, ← hce, add_sub_cancel_left],
      fun hle ↦ ⟨y - Γ x, hle, add_sub_cancel _ _⟩⟩

/-- The image `Γ '' X` is contained in `upperImage C X Γ`. -/
theorem image_subset_upperImage {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)) :
    Γ '' X ⊆ upperImage C X Γ := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_upperImage_iff.mpr ⟨x, hx, 0, C.zero_mem, add_zero _⟩

/-- If `X` is nonempty, then `upperImage C X Γ` is nonempty. -/
theorem upperImage_nonempty {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)) :
    (upperImage C X Γ).Nonempty :=
  (hX.image Γ).mono (image_subset_upperImage C X Γ)

/-- If `X` is convex and `Γ` is `$C$-convex` on `X`, then `upperImage C X Γ` is convex. -/
theorem convex_upperImage {n q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)} (hΓ : IsConeConvexOn C X Γ) :
    Convex ℝ (upperImage C X Γ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  obtain ⟨x₁, hx₁, c₁, hc₁, rfl⟩ := mem_upperImage_iff.mp hy₁
  obtain ⟨x₂, hx₂, c₂, hc₂, rfl⟩ := mem_upperImage_iff.mp hy₂
  have hxab : a • x₁ + b • x₂ ∈ X := hX hx₁ hx₂ ha hb hab
  have hle : a • Γ x₁ + b • Γ x₂ - Γ (a • x₁ + b • x₂) ∈ C :=
    coneLe_iff.mp (hΓ hx₁ hx₂ ha hb hab)
  have hc_mem : (a • Γ x₁ + b • Γ x₂ - Γ (a • x₁ + b • x₂)) + (a • c₁ + b • c₂) ∈ C :=
    C.add_mem hle (C.add_mem (C.smul_mem hc₁ ha) (C.smul_mem hc₂ hb))
  refine mem_upperImage_iff.mpr ⟨a • x₁ + b • x₂, hxab, _, hc_mem, ?_⟩
  rw [smul_add, smul_add]
  abel

/-- If `X` is compact and `Γ` is continuous on `X`, then `upperImage C X Γ` is closed. -/
theorem isClosed_upperImage {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)} (hΓ : ContinuousOn Γ X) :
    IsClosed (upperImage C X Γ) := by
  rw [upperImage_def]
  change IsClosed (Γ '' X +ᵥ (C : Set (EuclideanSpace ℝ (Fin q))))
  exact C.isClosed.vadd_left_of_isCompact (hX.image_of_continuousOn hΓ)

/-- If `X` is nonempty and `C` is solid, then `upperImage C X Γ` has nonempty interior. -/
theorem nonempty_interior_upperImage {n q : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))} (hC : C.IsSolid)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)) :
    (interior (upperImage C X Γ)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨c₀, hc₀⟩ := hC
  refine ⟨Γ x₀ + c₀, subset_interior_add_right ?_⟩
  exact Set.add_mem_add (Set.mem_image_of_mem Γ hx₀) hc₀

/-- A set `A ⊆ EuclideanSpace ℝ (Fin q)` is a compact convex slice of the upper image if it equals
`upperImage C X Γ ∩ {y | inner ℝ c y ≤ M}` for some `c` and `M`, and is compact, convex, with
nonempty interior. -/
def IsUpperImageSlice {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) : Prop :=
  (∃ c : EuclideanSpace ℝ (Fin q), ∃ M : ℝ, A = upperImage C X Γ ∩ {y | inner ℝ c y ≤ M}) ∧
    IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty

/-- Definitional equality for `ConvexVectorOpt.IsUpperImageSlice`. -/
lemma isUpperImageSlice_def {n q : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) :
    IsUpperImageSlice C X Γ A =
      ((∃ c : EuclideanSpace ℝ (Fin q), ∃ M : ℝ, A = upperImage C X Γ ∩ {y | inner ℝ c y ≤ M}) ∧
        IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty) :=
  rfl

/-- Characterization of `ConvexVectorOpt.IsUpperImageSlice`. -/
@[simp, grind =] lemma isUpperImageSlice_iff {n q : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
    {A : Set (EuclideanSpace ℝ (Fin q))} :
    IsUpperImageSlice C X Γ A ↔
      (∃ c : EuclideanSpace ℝ (Fin q), ∃ M : ℝ, A = upperImage C X Γ ∩ {y | inner ℝ c y ≤ M}) ∧
        IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty :=
  .rfl

section SliceProjections

variable {n q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
  {A : Set (EuclideanSpace ℝ (Fin q))}

/-- A compact convex slice of the upper image is nonempty. -/
theorem IsUpperImageSlice.nonempty (hA : IsUpperImageSlice C X Γ A) : A.Nonempty :=
  hA.2.2.2.mono interior_subset

/-- A compact convex slice of the upper image is a subset of `upperImage C X Γ`. -/
theorem IsUpperImageSlice.subset_upperImage (hA : IsUpperImageSlice C X Γ A) :
    A ⊆ upperImage C X Γ := by
  obtain ⟨c, M, rfl⟩ := hA.1
  exact Set.inter_subset_left

/-- A compact convex slice of the upper image is compact. -/
theorem IsUpperImageSlice.isCompact (hA : IsUpperImageSlice C X Γ A) : IsCompact A := hA.2.1

/-- A compact convex slice of the upper image is convex. -/
theorem IsUpperImageSlice.convex (hA : IsUpperImageSlice C X Γ A) : Convex ℝ A := hA.2.2.1

/-- A compact convex slice of the upper image has nonempty interior. -/
theorem IsUpperImageSlice.nonempty_interior (hA : IsUpperImageSlice C X Γ A) :
    (interior A).Nonempty := hA.2.2.2

end SliceProjections

/-- Under `StandingAssumptions`, the upper image admits a compact convex slice with nonempty
interior. -/
theorem exists_isUpperImageSlice_of_standingAssumptions {n q : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
    (h : StandingAssumptions C X Γ) :
    ∃ A, IsUpperImageSlice C X Γ A := by
  have hDualSolid : (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin q)))).IsSolid :=
    ProperCone.isSolid_innerDual_iff_isSalient.mpr h.isCvopCone.isSalient
  obtain ⟨c, hc⟩ := hDualSolid
  have hc_pos := ProperCone.mem_interior_iff_forall_innerDual_pos.mp hc
  obtain ⟨δ, hδ, hcoercive⟩ :=
    ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hc_pos
  have hcoercive_C : ∀ d ∈ C, δ * ‖d‖ ≤ inner ℝ c d := fun d hd ↦
    hcoercive d (by rwa [ProperCone.innerDual_innerDual])
  obtain ⟨y₀, hy₀⟩ := nonempty_interior_upperImage h.isCvopCone.isSolid h.nonempty_X Γ
  let M : ℝ := inner ℝ c y₀ + 1
  let H : Set (EuclideanSpace ℝ (Fin q)) := {y | inner ℝ c y ≤ M}
  let A : Set (EuclideanSpace ℝ (Fin q)) := upperImage C X Γ ∩ H
  have hClosedH : IsClosed H :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hClosedA : IsClosed A :=
    (isClosed_upperImage C h.isCompact_X h.continuousOn_Gamma).inter hClosedH
  have himg_cpt : IsCompact (Γ '' X) := h.isCompact_X.image_of_continuousOn h.continuousOn_Gamma
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall
    (c := (0 : EuclideanSpace ℝ (Fin q))).mp himg_cpt.isBounded
  have hBoundA : A ⊆ Metric.closedBall 0 (max R₀ 0 + max ((M + ‖c‖ * max R₀ 0) / δ) 0) := by
    intro y ⟨hyP, hyH⟩
    obtain ⟨x, hx, d, hd, rfl⟩ := mem_upperImage_iff.mp hyP
    have hzx : ‖Γ x‖ ≤ max R₀ 0 := by
      have hmem := hR₀ (Set.mem_image_of_mem Γ hx)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R₀ 0)
    have hinner_le : inner ℝ c (Γ x) + inner ℝ c d ≤ M := by
      simpa [H, inner_add_right] using hyH
    have hinner_neg : -inner ℝ c (Γ x) ≤ ‖c‖ * ‖Γ x‖ := by
      rw [← inner_neg_right]
      exact (real_inner_le_norm c (-Γ x)).trans_eq (by rw [norm_neg])
    have hc_d : δ * ‖d‖ ≤ M + ‖c‖ * max R₀ 0 := by
      have h1 := hcoercive_C d hd
      have h2 : ‖c‖ * ‖Γ x‖ ≤ ‖c‖ * max R₀ 0 :=
        mul_le_mul_of_nonneg_left hzx (norm_nonneg c)
      linarith
    have hd_norm : ‖d‖ ≤ max ((M + ‖c‖ * max R₀ 0) / δ) 0 :=
      ((le_div_iff₀' hδ).mpr hc_d).trans (le_max_left _ 0)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le (Γ x) d).trans (add_le_add hzx hd_norm)
  have hCompactA : IsCompact A :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin q)) _).of_isClosed_subset hClosedA hBoundA
  have hConvexH : Convex ℝ H :=
    (convex_Iic M).linear_preimage (innerSL ℝ c).toLinearMap
  have hConvexA : Convex ℝ A :=
    (convex_upperImage h.convex_X h.isConeConvexOn_Gamma).inter hConvexH
  have hy₀_H : y₀ ∈ interior H := by
    have hsub : {y : EuclideanSpace ℝ (Fin q) | inner ℝ c y < M} ⊆ H :=
      fun _ hz ↦ le_of_lt (Set.mem_ofPred_eq.mp hz)
    refine interior_maximal hsub
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const) ?_
    change inner ℝ c y₀ < inner ℝ c y₀ + 1
    linarith
  have hIntA : (interior A).Nonempty := by
    refine ⟨y₀, ?_⟩
    rw [interior_inter]
    exact ⟨hy₀, hy₀_H⟩
  exact ⟨A, ⟨c, M, rfl⟩, hCompactA, hConvexA, hIntA⟩

end UpperImageAndSlices

/-! ### Supporting halfspaces, polyhedral cuts, and inballs -/

section Halfspaces

/-- Supporting halfspace `{y | inner ℝ w y ≤ sSup ((inner ℝ w ·) '' A)}` of `A` with outer
normal `w`. -/
noncomputable def outerHalfspace {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) : Set (EuclideanSpace ℝ (Fin q)) :=
  {y | inner ℝ w y ≤ sSup ((inner ℝ w ·) '' A)}

/-- Definitional equality for `ConvexVectorOpt.outerHalfspace`. -/
lemma outerHalfspace_def {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) :
    outerHalfspace w A = {y | inner ℝ w y ≤ sSup ((inner ℝ w ·) '' A)} := rfl

/-- Membership criterion for `ConvexVectorOpt.outerHalfspace`. -/
@[simp, grind =] lemma mem_outerHalfspace_iff {q : ℕ} {w : EuclideanSpace ℝ (Fin q)}
    {A : Set (EuclideanSpace ℝ (Fin q))} {y : EuclideanSpace ℝ (Fin q)} :
    y ∈ outerHalfspace w A ↔ inner ℝ w y ≤ sSup ((inner ℝ w ·) '' A) := .rfl

/-- Supporting halfspace `{y | sInf ((inner ℝ w ·) '' A) ≤ inner ℝ w y}` of `A` with inward
normal `w`. -/
noncomputable def inwardHalfspace {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) : Set (EuclideanSpace ℝ (Fin q)) :=
  {y | sInf ((inner ℝ w ·) '' A) ≤ inner ℝ w y}

/-- Definitional equality for `ConvexVectorOpt.inwardHalfspace`. -/
lemma inwardHalfspace_def {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) :
    inwardHalfspace w A = {y | sInf ((inner ℝ w ·) '' A) ≤ inner ℝ w y} := rfl

/-- Membership criterion for `ConvexVectorOpt.inwardHalfspace`. -/
@[simp, grind =] lemma mem_inwardHalfspace_iff {q : ℕ} {w : EuclideanSpace ℝ (Fin q)}
    {A : Set (EuclideanSpace ℝ (Fin q))} {y : EuclideanSpace ℝ (Fin q)} :
    y ∈ inwardHalfspace w A ↔ sInf ((inner ℝ w ·) '' A) ≤ inner ℝ w y := .rfl

/-- The inward supporting halfspace with normal `w` equals the outer supporting halfspace with
normal `-w`. -/
theorem inwardHalfspace_eq_outerHalfspace_neg {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) :
    inwardHalfspace w A = outerHalfspace (-w) A := by
  ext y
  rw [mem_inwardHalfspace_iff, mem_outerHalfspace_iff, inner_neg_left]
  have himg : (inner ℝ (-w) ·) '' A = -((inner ℝ w ·) '' A) := by
    ext r
    simp only [Set.mem_image, Set.mem_neg, inner_neg_left]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by linarith⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by linarith⟩⟩
  rw [himg, Real.sInf_def, neg_le]

private lemma bddAbove_inner_image {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : Bornology.IsBounded A) :
    BddAbove ((inner ℝ w ·) '' A) := by
  obtain ⟨R, hR⟩ :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin q))).mp hA
  refine ⟨‖w‖ * max R 0, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have ha_le : ‖a‖ ≤ max R 0 := by
    have hmem := hR ha
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  exact (real_inner_le_norm w a).trans (mul_le_mul_of_nonneg_left ha_le (norm_nonneg w))

private lemma bddBelow_inner_image {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : Bornology.IsBounded A) :
    BddBelow ((inner ℝ w ·) '' A) := by
  obtain ⟨R, hR⟩ :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin q))).mp hA
  refine ⟨-(‖w‖ * max R 0), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have ha_le : ‖a‖ ≤ max R 0 := by
    have hmem := hR ha
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  have hneg : -inner ℝ w a ≤ ‖w‖ * max R 0 := by
    rw [← inner_neg_right]
    exact (real_inner_le_norm w (-a)).trans
      (by rw [norm_neg]; exact mul_le_mul_of_nonneg_left ha_le (norm_nonneg w))
  linarith

/-- A bounded set `A` is contained in every outer supporting halfspace `outerHalfspace w A`. -/
theorem subset_outerHalfspace {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : Bornology.IsBounded A) :
    A ⊆ outerHalfspace w A := fun _ ha ↦
  le_csSup (bddAbove_inner_image w hA) (Set.mem_image_of_mem _ ha)

/-- A bounded set `A` is contained in every inward supporting halfspace `inwardHalfspace w A`. -/
theorem subset_inwardHalfspace {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : Bornology.IsBounded A) :
    A ⊆ inwardHalfspace w A := fun _ ha ↦
  csInf_le (bddBelow_inner_image w hA) (Set.mem_image_of_mem _ ha)

/-- Every inward supporting halfspace `inwardHalfspace w A` is closed. -/
theorem isClosed_inwardHalfspace {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) :
    IsClosed (inwardHalfspace w A) :=
  isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- Every inward supporting halfspace `inwardHalfspace w A` is convex. -/
theorem convex_inwardHalfspace {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) :
    Convex ℝ (inwardHalfspace w A) :=
  (convex_Ici _).linear_preimage (innerSL ℝ w).toLinearMap

/-- Every inward supporting halfspace `inwardHalfspace w A` is a convex polyhedron
(`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_inwardHalfspace {q : ℕ} (w : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) :
    TauCeti.IsConvexPolyhedron (inwardHalfspace w A) := by
  let g : EuclideanSpace ℝ (Fin q) →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ _ (sInf ((inner ℝ w ·) '' A)) - (innerSL ℝ w).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_le g using 1
  ext y
  simp [g]

/-- Intersecting a convex polytope `P` with an inward supporting halfspace `inwardHalfspace w A`
produces a convex polytope. -/
theorem isPolytope_inter_inwardHalfspace {q : ℕ} {P : Set (EuclideanSpace ℝ (Fin q))}
    (hP : Convex.IsPolytope P) (w : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) :
    Convex.IsPolytope (P ∩ inwardHalfspace w A) := by
  by_cases hne : (P ∩ inwardHalfspace w A).Nonempty
  · have hPne : P.Nonempty := hne.mono Set.inter_subset_left
    have hPcp : Convex.IsCompactPolyhedron P :=
      Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩
    have hcomp : IsCompact (P ∩ inwardHalfspace w A) :=
      hP.isCompact.inter_right (isClosed_inwardHalfspace w A)
    have hpoly : TauCeti.IsConvexPolyhedron (P ∩ inwardHalfspace w A) :=
      hPcp.isConvexPolyhedron.inter (isConvexPolyhedron_inwardHalfspace w A)
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Convex.isPolytope_empty

/-- Intersecting a convex polytope `P` with finitely many inward supporting halfspaces indexed by
a `Finset` produces a convex polytope. -/
theorem isPolytope_inter_biInter_inwardHalfspace {q : ℕ} {P : Set (EuclideanSpace ℝ (Fin q))}
    (hP : Convex.IsPolytope P) {ι : Type*} (S : Finset ι)
    (w : ι → EuclideanSpace ℝ (Fin q)) (A : Set (EuclideanSpace ℝ (Fin q))) :
    Convex.IsPolytope (P ∩ ⋂ v ∈ S, inwardHalfspace (w v) A) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hP
  | @insert v S _ ih =>
    rw [Finset.set_biInter_insert, ← Set.inter_assoc, Set.inter_comm P (inwardHalfspace (w v) A),
      Set.inter_assoc, Set.inter_comm (inwardHalfspace (w v) A)]
    exact isPolytope_inter_inwardHalfspace ih (w v) A

/-- Any subset `A ⊆ EuclideanSpace ℝ (Fin q)` with nonempty interior contains a closed ball of
strictly positive radius. -/
theorem inball_subset_of_nonempty_interior {q : ℕ} {A : Set (EuclideanSpace ℝ (Fin q))}
    (hA : (interior A).Nonempty) :
    ∃ a₀ : EuclideanSpace ℝ (Fin q), ∃ η > 0, Metric.closedBall a₀ η ⊆ A := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha₀)
  exact ⟨a₀, r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩

end Halfspaces

/-! ### Non-vacuity witness -/

section Witness

/-- Concrete intended-domain witness: the `2`-dimensional Euclidean unit ball with identity
objective and nonnegative orthant satisfies `StandingAssumptions` and admits a slice. -/
theorem exists_standingAssumptions_and_slice_fin_two :
    ∃ (C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)))
      (X : Set (EuclideanSpace ℝ (Fin 2)))
      (Γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (A : Set (EuclideanSpace ℝ (Fin 2))),
      StandingAssumptions C X Γ ∧ IsUpperImageSlice C X Γ A := by
  let C := ProperCone.nonnegOrthant (Fin 2)
  let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let Γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hStand : StandingAssumptions C X Γ := by
    refine ⟨le_rfl, isCvopCone_nonnegOrthant (by norm_num),
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
      convex_closedBall 0 1, ⟨0, Metric.ball_subset_interior_closedBall
        (Metric.mem_ball_self zero_lt_one)⟩, continuous_id.continuousOn, ?_⟩
    intro x _ y _ a b _ _ _
    dsimp only [Γ, id_eq]
    rw [coneLe_iff, sub_self]
    exact C.zero_mem
  obtain ⟨A, hA⟩ := exists_isUpperImageSlice_of_standingAssumptions hStand
  exact ⟨C, X, Γ, A, hStand, hA⟩

end Witness

end Papers.arxiv_2606_05617.ConvexVectorOpt
