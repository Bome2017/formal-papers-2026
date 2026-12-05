module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanlin Guan, Yuqin Guo, "Constant Chern
   holomorphic sectional curvature on two-step solvmanifolds", arXiv:2610.34820,
   https://arxiv.org/abs/2610.34820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Papers.arxiv_2610_34820.FrameAndDecomposition

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Freibert–Swann Decomposition and Admissible Frame Interface

Formalizes the Freibert–Swann orthogonal decomposition of a Hermitian Lie algebra, pure and mixed
types, complexified `(1,0)` submodules, and the `AdmissibleFrame` structure for `arXiv:2610.34820`.

## Main declarations

- `Papers.arxiv_2610_34820.fsDeriv`, `fsH`, `fsV`, `fsW`: the derived ideal `𝔤'` and the
  Freibert–Swann subspaces `𝔥 = 𝔤' ∩ J𝔤'`, `V = 𝔤' ∩ 𝔥^⊥`, and `W = (𝔤' + J𝔤')^⊥`.
- `Papers.arxiv_2610_34820.fsDeriv_eq_fsH_sup_fsV`, `fsH_sup_fsV_sup_J_sup_fsW_eq_top`,
  `finrank_fs_decomp`: orthogonal direct-sum decomposition `𝔤 = 𝔥 ⊕ (V ⊕ JV) ⊕ W`,
  `𝔤' = 𝔥 ⊕ V`.
- `Papers.arxiv_2610_34820.IsPureTypeI`, `IsPureTypeII`, `IsPureTypeIII`,
  `IsMixedFreibertSwannType`, `freibertSwann_cases_of_fsV_ne_bot`: pure/mixed type predicates and
  exhaustion when `V ≠ 0`.
- `Papers.arxiv_2610_34820.complexSub`, `oneZeroSub`, `two_mul_finrank_oneZeroSub`:
  complexifications and `(1,0)` submodules of `J`-invariant subspaces.
- `Papers.arxiv_2610_34820.fsIdxH`, `fsIdxV`, `fsIdxW`, `AdmissibleFrame`: Chen–Zheng admissible
  `(1,0)` frames adapted to `𝔥 ⊕ (V ⊕ JV) ⊕ W`.

## Source correspondence

- Section 1 of `arXiv:2610.34820`: Eq. (1) (`fsH`, `fsV`, `fsW`, `fsDeriv_eq_fsH_sup_fsV`,
  `fsH_sup_fsV_sup_J_sup_fsW_eq_top`) and pure/mixed types (`IsPureTypeI`, `IsPureTypeII`,
  `IsPureTypeIII`, `IsMixedFreibertSwannType`).
- Sections 4 and 5 of `arXiv:2610.34820`: admissible `(1,0)` frame specification
  (`AdmissibleFrame`).
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2610_34820

section FreibertSwannSubspaces

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

/-- The derived ideal `[L, L]` viewed as an `ℝ`-submodule of `L`. -/
@[expose] def fsDeriv : Submodule ℝ L :=
  (LieAlgebra.derivedSeries ℝ L 1).toSubmodule

variable {L}

@[simp] theorem mem_fsDeriv {x : L} :
    x ∈ fsDeriv L ↔ x ∈ LieAlgebra.derivedSeries ℝ L 1 := Iff.rfl

theorem lie_mem_fsDeriv (x y : L) : ⁅x, y⁆ ∈ fsDeriv L := by
  change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L)
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  exact Submodule.subset_span ⟨x, y, rfl⟩

theorem fsDeriv_bracket_eq_zero (htwo : IsTwoStepSolvable L) {x y : L}
    (hx : x ∈ fsDeriv L) (hy : y ∈ fsDeriv L) : ⁅x, y⁆ = 0 := by
  rw [isTwoStepSolvable_def] at htwo
  exact congrArg Subtype.val (htwo.trivial ⟨x, hx⟩ ⟨y, hy⟩)

variable (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L)

/-- The maximal `J`-invariant subspace `𝔥 = 𝔤' ∩ J𝔤'` of the derived ideal. -/
@[expose] def fsH : Submodule ℝ L :=
  fsDeriv L ⊓ (fsDeriv L).map J

/-- The `g`-orthogonal complement `V = 𝔤' ∩ 𝔥^⊥` of `𝔥` inside `𝔤'`. -/
@[expose] def fsV : Submodule ℝ L :=
  fsDeriv L ⊓ g.orthogonal (fsH J)

/-- The `g`-orthogonal complement `W = (𝔤' + J𝔤')^⊥` in `L`. -/
@[expose] def fsW : Submodule ℝ L :=
  g.orthogonal (fsDeriv L ⊔ (fsDeriv L).map J)

variable {J g}

theorem fsH_def : fsH J = fsDeriv L ⊓ (fsDeriv L).map J := rfl
theorem fsV_def : fsV J g = fsDeriv L ⊓ g.orthogonal (fsH J) := rfl
theorem fsW_def : fsW J g = g.orthogonal (fsDeriv L ⊔ (fsDeriv L).map J) := rfl

theorem fsH_le_fsDeriv : fsH J ≤ fsDeriv L := inf_le_left
theorem fsH_le_map_J_fsDeriv : fsH J ≤ (fsDeriv L).map J := inf_le_right
theorem fsV_le_fsDeriv : fsV J g ≤ fsDeriv L := inf_le_left

@[simp] theorem mem_fsH {x : L} :
    x ∈ fsH J ↔ x ∈ fsDeriv L ∧ ∃ y ∈ fsDeriv L, J y = x := Iff.rfl

@[simp] theorem mem_fsV {x : L} :
    x ∈ fsV J g ↔ x ∈ fsDeriv L ∧ ∀ u ∈ fsH J, g u x = 0 := by
  simp [fsV_def, LinearMap.BilinForm.mem_orthogonal_iff]

@[simp] theorem mem_fsW {x : L} :
    x ∈ fsW J g ↔ ∀ u ∈ fsDeriv L ⊔ (fsDeriv L).map J, g u x = 0 := by
  simp [fsW_def, LinearMap.BilinForm.mem_orthogonal_iff]

theorem mem_fsH_iff_J (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {x : L} : x ∈ fsH J ↔ x ∈ fsDeriv L ∧ J x ∈ fsDeriv L := by
  refine ⟨fun ⟨hx, y, hy, hyx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hJx⟩ ↦ ⟨hx, -J x, ?_, ?_⟩⟩
  · subst hyx; rw [hJ.apply_apply]; exact Submodule.neg_mem _ hy
  · exact Submodule.neg_mem _ hJx
  · simp [map_neg, hJ.apply_apply]

theorem fsH_J_mem (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    ∀ x ∈ fsH J, J x ∈ fsH J := by
  intro x hx
  rw [mem_fsH_iff_J hJ] at hx ⊢
  exact ⟨hx.2, by rw [hJ.apply_apply]; exact Submodule.neg_mem _ hx.1⟩

theorem map_J_fsH_eq (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    (fsH J).map J = fsH J := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact fsH_J_mem hJ y hy
  · intro hx
    exact ⟨-J x, Submodule.neg_mem _ (fsH_J_mem hJ x hx), by simp [map_neg, hJ.apply_apply]⟩

theorem fsW_J_mem (h : IsHermitianLieAlgebra J g) :
    ∀ x ∈ fsW J g, J x ∈ fsW J g := by
  intro x hx
  rw [mem_fsW] at hx ⊢
  intro u hu
  rw [h.apply_J_right u x]
  rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
  have hJu : J (a + b) ∈ fsDeriv L ⊔ (fsDeriv L).map J := by
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_right ⟨a, ha, rfl⟩) ?_
    rcases hb with ⟨b₀, hb₀, rfl⟩
    rw [h.J_apply_J]
    exact Submodule.mem_sup_left (Submodule.neg_mem _ hb₀)
  rw [hx (J (a + b)) hJu, neg_zero]

theorem map_J_fsW_eq (h : IsHermitianLieAlgebra J g) : (fsW J g).map J = fsW J g := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact fsW_J_mem h y hy
  · intro hx
    exact ⟨-J x, Submodule.neg_mem _ (fsW_J_mem h x hx), by simp [map_neg, h.J_apply_J]⟩

theorem fsH_bracket_eq_zero (htwo : IsTwoStepSolvable L) {x y : L}
    (hx : x ∈ fsH J) (hy : y ∈ fsH J) : ⁅x, y⁆ = 0 :=
  fsDeriv_bracket_eq_zero htwo (fsH_le_fsDeriv hx) (fsH_le_fsDeriv hy)

theorem g_eq_zero_of_mem_fsH_fsV {u v : L} (hu : u ∈ fsH J) (hv : v ∈ fsV J g) : g u v = 0 :=
  (mem_fsV.mp hv).2 u hu

theorem g_eq_zero_of_mem_fsH_J_fsV (h : IsHermitianLieAlgebra J g) {u v : L}
    (hu : u ∈ fsH J) (hv : v ∈ fsV J g) : g u (J v) = 0 := by
  rw [h.apply_J_right u v, g_eq_zero_of_mem_fsH_fsV (fsH_J_mem h.isComplex u hu) hv, neg_zero]

theorem g_eq_zero_of_mem_fsDeriv_fsW {u w : L} (hu : u ∈ fsDeriv L) (hw : w ∈ fsW J g) :
    g u w = 0 :=
  (mem_fsW.mp hw) u (Submodule.mem_sup_left hu)

theorem g_eq_zero_of_mem_J_fsDeriv_fsW {u w : L} (hu : u ∈ fsDeriv L) (hw : w ∈ fsW J g) :
    g (J u) w = 0 :=
  (mem_fsW.mp hw) (J u) (Submodule.mem_sup_right ⟨u, hu, rfl⟩)

theorem g_eq_zero_of_mem_fsH_fsW {u w : L} (hu : u ∈ fsH J) (hw : w ∈ fsW J g) : g u w = 0 :=
  g_eq_zero_of_mem_fsDeriv_fsW (fsH_le_fsDeriv hu) hw

theorem g_eq_zero_of_mem_fsV_fsW {v w : L} (hv : v ∈ fsV J g) (hw : w ∈ fsW J g) : g v w = 0 :=
  g_eq_zero_of_mem_fsDeriv_fsW (fsV_le_fsDeriv hv) hw

theorem g_eq_zero_of_mem_J_fsV_fsW {v w : L} (hv : v ∈ fsV J g) (hw : w ∈ fsW J g) :
    g (J v) w = 0 :=
  g_eq_zero_of_mem_J_fsDeriv_fsW (fsV_le_fsDeriv hv) hw

theorem disjoint_fsH_fsV (h : IsHermitianLieAlgebra J g) : Disjoint (fsH J) (fsV J g) := by
  rw [Submodule.disjoint_def]
  intro x hxH hxV
  have hgx : g x x = 0 := g_eq_zero_of_mem_fsH_fsV hxH hxV
  by_contra hx0
  exact (h.apply_self_pos hx0).ne' hgx

theorem disjoint_fsV_map_J (h : IsHermitianLieAlgebra J g) :
    Disjoint (fsV J g) ((fsV J g).map J) := by
  rw [Submodule.disjoint_def]
  rintro x hxV ⟨y, hyV, rfl⟩
  have hJyH : J y ∈ fsH J := ⟨fsV_le_fsDeriv hxV, y, fsV_le_fsDeriv hyV, rfl⟩
  exact Submodule.disjoint_def.mp (disjoint_fsH_fsV h) (J y) hJyH hxV

theorem disjoint_fsH_fsV_sup_map_J (h : IsHermitianLieAlgebra J g) :
    Disjoint (fsH J) (fsV J g ⊔ (fsV J g).map J) := by
  rw [Submodule.disjoint_def]
  intro x hxH hxV
  rcases Submodule.mem_sup.mp hxV with ⟨v₁, hv₁, b, ⟨v₂, hv₂, rfl⟩, rfl⟩
  have h0 : g (v₁ + J v₂) (v₁ + J v₂) = 0 := by
    rw [map_add, g_eq_zero_of_mem_fsH_fsV hxH hv₁, g_eq_zero_of_mem_fsH_J_fsV h hxH hv₂, add_zero]
  by_contra hx0
  exact (h.apply_self_pos hx0).ne' h0

theorem disjoint_fsDeriv_sup_J_fsW (h : IsHermitianLieAlgebra J g) :
    Disjoint (fsDeriv L ⊔ (fsDeriv L).map J) (fsW J g) := by
  rw [Submodule.disjoint_def]
  intro x hxD hxW
  have h0 : g x x = 0 := (mem_fsW.mp hxW) x hxD
  by_contra hx0
  exact (h.apply_self_pos hx0).ne' h0

section FiniteDimensionalDecomp

@[instance_reducible]
private noncomputable def realCore (h : IsHermitianLieAlgebra J g) :
    InnerProductSpace.Core ℝ L where
  inner x y := g x y
  conj_inner_symm x y := by rw [starRingEnd_apply, star_trivial, h.symm_eq]
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · subst hx; simp
    · exact (h.apply_self_pos hx).le
  add_left x y z := g.add_left x y z
  smul_left x y r := by simp
  definite x hx := by
    by_contra hx0
    exact (h.apply_self_pos hx0).ne' hx

private lemma orthogonal_eq_g_orthogonal (h : IsHermitianLieAlgebra J g) (S : Submodule ℝ L) :
    let _ := (realCore h).toNormedAddCommGroup
    let _ := InnerProductSpace.ofCore (realCore h).toCore
    Sᗮ = g.orthogonal S := by
  let _ := (realCore h).toNormedAddCommGroup
  let _ := InnerProductSpace.ofCore (realCore h).toCore
  ext x
  rw [Submodule.mem_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx u hu ↦ ?_, fun hx u hu ↦ ?_⟩
  · have hxu := hx u hu
    change g u x = 0 at hxu
    exact hxu
  · change g u x = 0
    exact hx u hu

variable [FiniteDimensional ℝ L]

/-- Orthogonal decomposition of the derived ideal: `𝔤' = 𝔥 ⊔ V`. -/
theorem fsDeriv_eq_fsH_sup_fsV (h : IsHermitianLieAlgebra J g) :
    fsDeriv L = fsH J ⊔ fsV J g := by
  let _ : NormedAddCommGroup L := (realCore h).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ L := InnerProductSpace.ofCore (realCore h).toCore
  have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (K₁ := fsH J) (K₂ := fsDeriv L) fsH_le_fsDeriv
  rw [orthogonal_eq_g_orthogonal h (fsH J), inf_comm] at hsup
  exact hsup.symm

/-- `fsH J` and `fsV J g` are complementary inside `fsDeriv L`. -/
theorem fsH_sup_fsV_eq_fsDeriv_and_disjoint (h : IsHermitianLieAlgebra J g) :
    fsH J ⊔ fsV J g = fsDeriv L ∧ Disjoint (fsH J) (fsV J g) :=
  ⟨(fsDeriv_eq_fsH_sup_fsV h).symm, disjoint_fsH_fsV h⟩

/-- Pure type II (`V = 0`) is equivalent to `J`-invariance of the derived ideal `𝔤'`. -/
theorem fsV_eq_bot_iff_map_J_eq (h : IsHermitianLieAlgebra J g) :
    fsV J g = ⊥ ↔ (fsDeriv L).map J = fsDeriv L := by
  constructor
  · intro hV
    have hH : fsH J = fsDeriv L := by rw [fsDeriv_eq_fsH_sup_fsV h, hV, sup_bot_eq]
    have hle : fsDeriv L ≤ (fsDeriv L).map J := by
      calc fsDeriv L = fsH J := hH.symm
        _ ≤ (fsDeriv L).map J := fsH_le_map_J_fsDeriv
    have hJinj : Function.Injective J := fun x y hxy ↦ by
      have h2 := congrArg J hxy
      simpa [h.J_apply_J] using h2
    have hfin : Module.finrank ℝ ((fsDeriv L).map J) = Module.finrank ℝ (fsDeriv L) :=
      (Submodule.equivMapOfInjective J hJinj (fsDeriv L)).symm.finrank_eq
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin.symm).symm
  · intro hJeq
    have hH : fsH J = fsDeriv L := by rw [fsH_def, hJeq, inf_idem]
    rw [fsV_def, hH, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff] at hx
    by_contra hx0
    exact (h.apply_self_pos hx0).ne' (hx.2 x hx.1)

/-- Decomposition of `𝔤' ⊔ J𝔤'` as `𝔥 ⊔ (V ⊔ JV)`. -/
theorem fsDeriv_sup_map_J_eq (h : IsHermitianLieAlgebra J g) :
    fsDeriv L ⊔ (fsDeriv L).map J = fsH J ⊔ (fsV J g ⊔ (fsV J g).map J) := by
  calc fsDeriv L ⊔ (fsDeriv L).map J
      = (fsH J ⊔ fsV J g) ⊔ (fsH J ⊔ fsV J g).map J := by rw [← fsDeriv_eq_fsH_sup_fsV h]
    _ = (fsH J ⊔ fsV J g) ⊔ (fsH J ⊔ (fsV J g).map J) := by
        rw [Submodule.map_sup, map_J_fsH_eq h.isComplex]
    _ = fsH J ⊔ (fsV J g ⊔ (fsV J g).map J) := by
        simp only [sup_assoc, sup_left_comm, sup_left_idem]

/-- Orthogonal Freibert–Swann decomposition of the entire Lie algebra: `𝔤 = 𝔥 ⊔ (V ⊔ JV) ⊔ W`. -/
theorem fsH_sup_fsV_sup_J_sup_fsW_eq_top (h : IsHermitianLieAlgebra J g) :
    fsH J ⊔ (fsV J g ⊔ (fsV J g).map J) ⊔ fsW J g = ⊤ := by
  let _ : NormedAddCommGroup L := (realCore h).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ L := InnerProductSpace.ofCore (realCore h).toCore
  rw [← fsDeriv_sup_map_J_eq h, fsW_def, ← orthogonal_eq_g_orthogonal h]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Dimension formula `dim L = dim 𝔥 + 2 * dim V + dim W` for the Freibert–Swann decomposition. -/
theorem finrank_fs_decomp (h : IsHermitianLieAlgebra J g) :
    Module.finrank ℝ L =
      Module.finrank ℝ (fsH J) + 2 * Module.finrank ℝ (fsV J g) + Module.finrank ℝ (fsW J g) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (fsDeriv L ⊔ (fsDeriv L).map J) (fsW J g)
  have hsup1 : (fsDeriv L ⊔ (fsDeriv L).map J) ⊔ fsW J g = ⊤ := by
    rw [fsDeriv_sup_map_J_eq h]; exact fsH_sup_fsV_sup_J_sup_fsW_eq_top h
  have hinf1 : (fsDeriv L ⊔ (fsDeriv L).map J) ⊓ fsW J g = ⊥ :=
    (disjoint_fsDeriv_sup_J_fsW h).eq_bot
  rw [hsup1, hinf1, finrank_top, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (fsH J) (fsV J g ⊔ (fsV J g).map J)
  rw [← fsDeriv_sup_map_J_eq h, (disjoint_fsH_fsV_sup_map_J h).eq_bot, finrank_bot, add_zero] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (fsV J g) ((fsV J g).map J)
  rw [(disjoint_fsV_map_J h).eq_bot, finrank_bot, add_zero] at h3
  have hJinj : Function.Injective J := fun x y hxy ↦ by
    have hz := congrArg J hxy
    simpa [h.J_apply_J] using hz
  have hJV : Module.finrank ℝ ((fsV J g).map J) = Module.finrank ℝ (fsV J g) :=
    (Submodule.equivMapOfInjective J hJinj (fsV J g)).symm.finrank_eq
  omega

end FiniteDimensionalDecomp

end FreibertSwannSubspaces

section PureAndMixedTypes

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

/-- A Hermitian Lie algebra is of pure type I when `𝔥 = 0`. -/
@[expose] def IsPureTypeI (J : Module.End ℝ L) : Prop :=
  fsH J = ⊥

/-- A Hermitian Lie algebra is of pure type II when `V = 0` (i.e. `J𝔤' = 𝔤'`). -/
@[expose] def IsPureTypeII (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) : Prop :=
  fsV J g = ⊥

/-- A Hermitian Lie algebra is of pure type III when `W = 0` (i.e. `𝔤 = 𝔤' + J𝔤'`). -/
@[expose] def IsPureTypeIII (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) : Prop :=
  fsW J g = ⊥

/-- A Hermitian Lie algebra is of mixed Freibert–Swann type when `𝔥 ≠ 0`, `V ≠ 0`, and `W ≠ 0`. -/
@[expose] def IsMixedFreibertSwannType (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) : Prop :=
  fsH J ≠ ⊥ ∧ fsV J g ≠ ⊥ ∧ fsW J g ≠ ⊥

variable {L} (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L)

theorem isPureTypeI_def : IsPureTypeI L J ↔ fsH J = ⊥ := Iff.rfl
theorem isPureTypeII_def : IsPureTypeII L J g ↔ fsV J g = ⊥ := Iff.rfl
theorem isPureTypeIII_def : IsPureTypeIII L J g ↔ fsW J g = ⊥ := Iff.rfl
theorem isMixedFreibertSwannType_def :
    IsMixedFreibertSwannType L J g ↔ fsH J ≠ ⊥ ∧ fsV J g ≠ ⊥ ∧ fsW J g ≠ ⊥ := Iff.rfl

theorem isPureTypeII_iff_map_J_eq [FiniteDimensional ℝ L] (h : IsHermitianLieAlgebra J g) :
    IsPureTypeII L J g ↔ (fsDeriv L).map J = fsDeriv L :=
  fsV_eq_bot_iff_map_J_eq h

/-- When `V ≠ 0`, the Hermitian Lie algebra is either pure type I (`𝔥 = 0`), pure type III with
`𝔥 ≠ 0`, or of mixed Freibert–Swann type (`𝔥 ≠ 0`, `V ≠ 0`, `W ≠ 0`). -/
theorem freibertSwann_cases_of_fsV_ne_bot (hV : fsV J g ≠ ⊥) :
    IsPureTypeI L J ∨ (fsH J ≠ ⊥ ∧ IsPureTypeIII L J g) ∨ IsMixedFreibertSwannType L J g := by
  by_cases hH : fsH J = ⊥
  · exact Or.inl hH
  · by_cases hW : fsW J g = ⊥
    · exact Or.inr (Or.inl ⟨hH, hW⟩)
    · exact Or.inr (Or.inr ⟨hH, hV, hW⟩)

end PureAndMixedTypes

section ComplexSubAndOneZeroSub

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {J : Module.End ℝ L}

/-- The complexification `ℂ ⊗ S` of an `ℝ`-submodule `S ≤ L` inside `ℂ ⊗[ℝ] L`. -/
@[expose] noncomputable def complexSub (S : Submodule ℝ L) : Submodule ℂ (ℂ ⊗[ℝ] L) :=
  Submodule.span ℂ ((fun x : L ↦ (1 : ℂ) ⊗ₜ[ℝ] x) '' (S : Set L))

theorem tmul_mem_complexSub {S : Submodule ℝ L} {x : L} (hx : x ∈ S) :
    (1 : ℂ) ⊗ₜ[ℝ] x ∈ complexSub S :=
  Submodule.subset_span ⟨x, hx, rfl⟩

@[simp] theorem mem_complexSub_iff {S : Submodule ℝ L} {u : ℂ ⊗[ℝ] L} :
    u ∈ complexSub S ↔ TauCeti.realPart L u ∈ S ∧ TauCeti.imaginaryPart L u ∈ S := by
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨x, hxS, rfl⟩
      exact ⟨by simpa using hxS, by simp⟩
    | zero => simp
    | add _ _ _ _ ha hb =>
      rw [map_add, map_add]
      exact ⟨S.add_mem ha.1 hb.1, S.add_mem ha.2 hb.2⟩
    | smul c w _ hw =>
      obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul w
      simp only [TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, map_add,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul,
        add_zero, zero_add] at hw
      have hcw : c • ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) =
          c ⊗ₜ[ℝ] x + (c * Complex.I) ⊗ₜ[ℝ] y := by
        rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
          smul_eq_mul, mul_one]
      rw [hcw, map_add, map_add, TauCeti.realPart_tmul, TauCeti.realPart_tmul,
        TauCeti.imaginaryPart_tmul, TauCeti.imaginaryPart_tmul]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        zero_sub, add_zero, neg_smul, ← sub_eq_add_neg]
      exact ⟨S.sub_mem (S.smul_mem c.re hw.1) (S.smul_mem c.im hw.2),
        S.add_mem (S.smul_mem c.im hw.1) (S.smul_mem c.re hw.2)⟩
  · rintro ⟨hre, him⟩
    obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
    simp only [map_add, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add]
      at hre him
    have hI : Complex.I ⊗ₜ[ℝ] y = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hI]
    exact Submodule.add_mem _ (tmul_mem_complexSub hre)
      (Submodule.smul_mem _ _ (tmul_mem_complexSub him))

theorem tmulConj_mem_complexSub {S : Submodule ℝ L} {u : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexSub S) : TauCeti.tmulConj L u ∈ complexSub S := by
  rw [mem_complexSub_iff] at hu ⊢
  obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  simp only [map_add, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add] at hu
  have hconj : TauCeti.tmulConj L ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) =
      (1 : ℂ) ⊗ₜ[ℝ] x + (-Complex.I) ⊗ₜ[ℝ] y := by
    rw [map_add, TauCeti.tmulConj_tmul, TauCeti.tmulConj_tmul, map_one, Complex.conj_I]
  rw [hconj, map_add, map_add, TauCeti.realPart_tmul, TauCeti.realPart_tmul,
    TauCeti.imaginaryPart_tmul, TauCeti.imaginaryPart_tmul]
  simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, neg_zero, one_smul, zero_smul, add_zero, zero_add, neg_smul]
  exact ⟨hu.1, S.neg_mem hu.2⟩

theorem bracket_mem_complexSub_fsDeriv (u v : ℂ ⊗[ℝ] L) :
    ⁅u, v⁆ ∈ complexSub (fsDeriv L) := by
  rw [mem_complexSub_iff]
  obtain ⟨x₁, y₁, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  obtain ⟨x₂, y₂, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul v
  have hbr : ⁅(1 : ℂ) ⊗ₜ[ℝ] x₁ + Complex.I ⊗ₜ[ℝ] y₁,
        (1 : ℂ) ⊗ₜ[ℝ] x₂ + Complex.I ⊗ₜ[ℝ] y₂⁆ =
      (1 : ℂ) ⊗ₜ[ℝ] (⁅x₁, x₂⁆ - ⁅y₁, y₂⁆) +
        Complex.I ⊗ₜ[ℝ] (⁅x₁, y₂⁆ + ⁅y₁, x₂⁆) := by
    simp only [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
      Complex.I_mul_I, TensorProduct.neg_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_add]
    module
  rw [hbr]
  simp only [map_add, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add]
  exact ⟨(fsDeriv L).sub_mem (lie_mem_fsDeriv x₁ x₂) (lie_mem_fsDeriv y₁ y₂),
    (fsDeriv L).add_mem (lie_mem_fsDeriv x₁ y₂) (lie_mem_fsDeriv y₁ x₂)⟩

theorem complexSub_fsDeriv_bracket_eq_zero (htwo : IsTwoStepSolvable L) {u v : ℂ ⊗[ℝ] L}
    (hu : u ∈ complexSub (fsDeriv L)) (hv : v ∈ complexSub (fsDeriv L)) : ⁅u, v⁆ = 0 := by
  rw [mem_complexSub_iff] at hu hv
  obtain ⟨x₁, y₁, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  obtain ⟨x₂, y₂, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul v
  simp only [map_add, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add]
    at hu hv
  simp only [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
    fsDeriv_bracket_eq_zero htwo hu.1 hv.1, fsDeriv_bracket_eq_zero htwo hu.1 hv.2,
    fsDeriv_bracket_eq_zero htwo hu.2 hv.1, fsDeriv_bracket_eq_zero htwo hu.2 hv.2,
    TensorProduct.tmul_zero, add_zero]

/-- The `(1,0)` subspace `S^{1,0} ≤ oneZeroSpace hJ` associated to a `J`-invariant `ℝ`-submodule
`S ≤ L`. -/
@[expose] def oneZeroSub (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (S : Submodule ℝ L) (hSJ : ∀ x ∈ S, J x ∈ S) : Submodule ℂ (oneZeroSpace hJ) where
  carrier := { Z : oneZeroSpace hJ | TauCeti.realPart L (Z : ℂ ⊗[ℝ] L) ∈ S }
  add_mem' {a b} ha hb := by
    change TauCeti.realPart L ((a + b : oneZeroSpace hJ) : ℂ ⊗[ℝ] L) ∈ S
    rw [Submodule.coe_add, map_add]
    exact S.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c Z hZ := by
    change TauCeti.realPart L ((c • Z : oneZeroSpace hJ) : ℂ ⊗[ℝ] L) ∈ S
    have hZ' : (Z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L (Z : ℂ ⊗[ℝ] L) -
        Complex.I ⊗ₜ[ℝ] J (TauCeti.realPart L (Z : ℂ ⊗[ℝ] L)) := by
      conv_lhs => rw [← oneZeroVec_realPart hJ Z, coe_oneZeroVec]
    have hcZ : ((c • Z : oneZeroSpace hJ) : ℂ ⊗[ℝ] L) =
        c ⊗ₜ[ℝ] TauCeti.realPart L (Z : ℂ ⊗[ℝ] L) -
          (c * Complex.I) ⊗ₜ[ℝ] J (TauCeti.realPart L (Z : ℂ ⊗[ℝ] L)) := by
      rw [SetLike.val_smul]
      conv_lhs => rw [hZ']
      rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
        smul_eq_mul, mul_one]
    rw [hcZ, map_sub, TauCeti.realPart_tmul, TauCeti.realPart_tmul, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, neg_smul, sub_neg_eq_add]
    exact S.add_mem (S.smul_mem c.re hZ) (S.smul_mem c.im (hSJ _ hZ))

@[simp] theorem mem_oneZeroSub_iff
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    {S : Submodule ℝ L} {hSJ : ∀ x ∈ S, J x ∈ S} {Z : oneZeroSpace hJ} :
    Z ∈ oneZeroSub hJ S hSJ ↔ TauCeti.realPart L (Z : ℂ ⊗[ℝ] L) ∈ S := Iff.rfl

theorem oneZeroVec_mem_oneZeroSub_iff
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    {S : Submodule ℝ L} {hSJ : ∀ x ∈ S, J x ∈ S} {x : L} :
    oneZeroVec hJ x ∈ oneZeroSub hJ S hSJ ↔ x ∈ S := by
  simp

theorem halfOneZeroVec_mem_oneZeroSub_iff
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    {S : Submodule ℝ L} {hSJ : ∀ x ∈ S, J x ∈ S} {x : L} :
    halfOneZeroVec hJ x ∈ oneZeroSub hJ S hSJ ↔ x ∈ S := by
  rw [mem_oneZeroSub_iff, coe_halfOneZeroVec, smul_sub]
  have h1 : (2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) = (2⁻¹ : ℂ) ⊗ₜ[ℝ] x := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h2 : (2⁻¹ : ℂ) • (Complex.I ⊗ₜ[ℝ] J x) = ((2⁻¹ : ℂ) * Complex.I) ⊗ₜ[ℝ] J x := by
    rw [TensorProduct.smul_tmul', smul_eq_mul]
  rw [h1, h2, map_sub, TauCeti.realPart_tmul, TauCeti.realPart_tmul]
  have hre1 : (2⁻¹ : ℂ).re = (2⁻¹ : ℝ) := by norm_num
  have hre2 : ((2⁻¹ : ℂ) * Complex.I).re = 0 := by norm_num
  rw [hre1, hre2, zero_smul, sub_zero]
  exact ⟨fun hx ↦ by simpa [smul_smul] using S.smul_mem (2 : ℝ) hx, fun hx ↦ S.smul_mem 2⁻¹ hx⟩

theorem coe_mem_complexSub_of_mem_oneZeroSub
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    {S : Submodule ℝ L} {hSJ : ∀ x ∈ S, J x ∈ S} {Z : oneZeroSpace hJ}
    (hZ : Z ∈ oneZeroSub hJ S hSJ) : (Z : ℂ ⊗[ℝ] L) ∈ complexSub S := by
  rw [mem_oneZeroSub_iff] at hZ
  have hZ' : (Z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L (Z : ℂ ⊗[ℝ] L) -
      Complex.I ⊗ₜ[ℝ] J (TauCeti.realPart L (Z : ℂ ⊗[ℝ] L)) := by
    conv_lhs => rw [← oneZeroVec_realPart hJ Z, coe_oneZeroVec]
  rw [hZ', sub_eq_add_neg, ← TensorProduct.neg_tmul]
  have hI : (-Complex.I) ⊗ₜ[ℝ] J (TauCeti.realPart L (Z : ℂ ⊗[ℝ] L)) =
      (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] J (TauCeti.realPart L (Z : ℂ ⊗[ℝ] L))) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hI]
  exact Submodule.add_mem _ (tmul_mem_complexSub hZ)
    (Submodule.smul_mem _ _ (tmul_mem_complexSub (hSJ _ hZ)))

theorem mem_oneZeroSub_fsH_of_mem_complexSub_fsDeriv
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    {Z : oneZeroSpace hJ} (hZ : (Z : ℂ ⊗[ℝ] L) ∈ complexSub (fsDeriv L)) :
    Z ∈ oneZeroSub hJ (fsH J) (fsH_J_mem hJ) := by
  rw [mem_complexSub_iff] at hZ
  have hZ' : (Z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L (Z : ℂ ⊗[ℝ] L) -
      Complex.I ⊗ₜ[ℝ] J (TauCeti.realPart L (Z : ℂ ⊗[ℝ] L)) := by
    conv_lhs => rw [← oneZeroVec_realPart hJ Z, coe_oneZeroVec]
  have him : TauCeti.imaginaryPart L (Z : ℂ ⊗[ℝ] L) =
      -J (TauCeti.realPart L (Z : ℂ ⊗[ℝ] L)) := by
    conv_lhs => rw [hZ']
    simp [TauCeti.imaginaryPart_tmul]
  rw [him] at hZ
  rw [mem_oneZeroSub_iff, mem_fsH_iff_J hJ]
  exact ⟨hZ.1, by simpa using (fsDeriv L).neg_mem hZ.2⟩

theorem two_mul_finrank_oneZeroSub [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (S : Submodule ℝ L) (hSJ : ∀ x ∈ S, J x ∈ S) :
    2 * Module.finrank ℂ (oneZeroSub hJ S hSJ) = Module.finrank ℝ S := by
  let e : S ≃ₗ[ℝ] oneZeroSub hJ S hSJ :=
    { toFun := fun x ↦ ⟨oneZeroVec hJ x.1, oneZeroVec_mem_oneZeroSub_iff.mpr x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (by
        change (oneZeroVec hJ (x.1 + y.1) : ℂ ⊗[ℝ] L) =
          (oneZeroVec hJ x.1 : ℂ ⊗[ℝ] L) + (oneZeroVec hJ y.1 : ℂ ⊗[ℝ] L)
        rw [map_add]; rfl))
      map_smul' := fun r x ↦ Subtype.ext (Subtype.ext (by
        change (oneZeroVec hJ (r • x.1) : ℂ ⊗[ℝ] L) =
          (r : ℝ) • (oneZeroVec hJ x.1 : ℂ ⊗[ℝ] L)
        rw [map_smul]; rfl))
      invFun := fun Z ↦ ⟨TauCeti.realPart L (Z.1 : ℂ ⊗[ℝ] L), mem_oneZeroSub_iff.mp Z.2⟩
      left_inv := fun x ↦ Subtype.ext (realPart_oneZeroVec hJ x.1)
      right_inv := fun Z ↦ Subtype.ext (oneZeroVec_realPart hJ Z.1) }
  rw [e.finrank_eq, ← Module.finrank_mul_finrank ℝ ℂ (oneZeroSub hJ S hSJ),
    Complex.finrank_real_complex]

end ComplexSubAndOneZeroSub

section AdmissibleFrameSection

/-- Index embedding for the `𝔥^{1,0}` block in `Fin r ⊕ Fin q ⊕ Fin m`. -/
abbrev fsIdxH {r q m : ℕ} (i : Fin r) : Fin r ⊕ Fin q ⊕ Fin m := Sum.inl i

/-- Index embedding for the middle `V` block in `Fin r ⊕ Fin q ⊕ Fin m`. -/
abbrev fsIdxV {r q m : ℕ} (α : Fin q) : Fin r ⊕ Fin q ⊕ Fin m := Sum.inr (Sum.inl α)

/-- Index embedding for the `W^{1,0}` block in `Fin r ⊕ Fin q ⊕ Fin m`. -/
abbrev fsIdxW {r q m : ℕ} (a : Fin m) : Fin r ⊕ Fin q ⊕ Fin m := Sum.inr (Sum.inr a)

/-- A Chen–Zheng admissible `(1,0)` frame on a Hermitian Lie algebra `(L, J, g)` adapted to
the Freibert–Swann decomposition `L = 𝔥 ⊕ (V ⊕ JV) ⊕ W`, consisting of unitary `(1,0)` bases
for `𝔥^{1,0}` and `W^{1,0}` and `e_α = (1/2)(v_α - i J v_α)` for a real basis `{v_α}` of `V`. -/
structure AdmissibleFrame {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) where
  /-- Complex dimension of `𝔥^{1,0}`. -/
  r : ℕ
  /-- Real dimension of `V = 𝔤' ∩ 𝔥^⊥`. -/
  q : ℕ
  /-- Complex dimension of `W^{1,0}`. -/
  m : ℕ
  /-- Combined `(1,0)` basis `{e_i} ∪ {e_α} ∪ {e_a}` of `oneZeroSpace h.isComplex`. -/
  basis : Module.Basis (Fin r ⊕ Fin q ⊕ Fin m) ℂ (oneZeroSpace h.isComplex)
  /-- Real basis `{v_α}` of `V = fsV J g`. -/
  vBasis : Module.Basis (Fin q) ℝ (fsV J g)
  /-- Each `𝔥^{1,0}` frame vector has real part in `𝔥`. -/
  h_mem : ∀ i : Fin r, TauCeti.realPart L (basis (fsIdxH i) : ℂ ⊗[ℝ] L) ∈ fsH J
  /-- The `𝔥^{1,0}` frame vectors span `oneZeroSub h.isComplex (fsH J) ...`. -/
  h_span : Submodule.span ℂ (Set.range fun i : Fin r ↦ basis (fsIdxH i)) =
    oneZeroSub h.isComplex (fsH J) (fsH_J_mem h.isComplex)
  /-- Orthonormality of the `𝔥^{1,0}` block with respect to `hermitianMetric`. -/
  h_unitary : ∀ i j : Fin r,
    hermitianMetric h.isComplex g (basis (fsIdxH i)) (basis (fsIdxH j)) =
      if i = j then 1 else 0
  /-- Each middle vector satisfies `e_α = (1/2)(v_α - i J v_α)`. -/
  v_eq : ∀ α : Fin q, basis (fsIdxV α) = halfOneZeroVec h.isComplex (vBasis α).1
  /-- Each `W^{1,0}` frame vector has real part in `W`. -/
  w_mem : ∀ a : Fin m, TauCeti.realPart L (basis (fsIdxW a) : ℂ ⊗[ℝ] L) ∈ fsW J g
  /-- The `W^{1,0}` frame vectors span `oneZeroSub h.isComplex (fsW J g) ...`. -/
  w_span : Submodule.span ℂ (Set.range fun a : Fin m ↦ basis (fsIdxW a)) =
    oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)
  /-- Orthonormality of the `W^{1,0}` block with respect to `hermitianMetric`. -/
  w_unitary : ∀ a b : Fin m,
    hermitianMetric h.isComplex g (basis (fsIdxW a)) (basis (fsIdxW b)) =
      if a = b then 1 else 0

end AdmissibleFrameSection

end Papers.arxiv_2610_34820
