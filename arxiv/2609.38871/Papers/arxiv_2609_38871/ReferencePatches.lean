module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2609_38871.CartesianMesh

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Matrix

/-!
# Explicit 2D and 3D Reference Interaction Regions and Local Matrices

Formalization of the explicit 2D and 3D Cartesian reference interaction-region constructions,
local compliance, divergence, and asymmetry matrices, Table 2.1 ranks and counts, spherical mode
and deviator kernel characterization, exact rotation Schur identity, and uniform scaling/coercivity
from Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly
Incompressible Elasticity* (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`).

## Main declarations

* **Reference patches, active subcells, DOFs, and Table 2.1 counts**: `SubcellSide`,
  `RefPatchType3D`, `RefPatchType2D`, `boxOfFinsets`, `Subcell`, `nonempty_subcell`, `StressDof`,
  `SkewPair`, `equivFin3SkewPair`, `subcellIndex3D`, `subcellIndex3DEquiv`, `interior3DDofCoord`,
  `stressDofInterior3DEquiv`, `card_subcell_eq_prod`, `card_stressDof_eq`,
  `card_subcell_refPatch3D`, `card_stressDof_refPatch3D`, `card_subcell_refPatch2D`,
  `card_stressDof_refPatch2D`.
* **Basis, evaluation, skew basis, and spherical DOFs**: `stressBasisMat`, `dofOfSubcell`,
  `evalStress`, `evalStress_apply`, `evalStress_injective`, `skewBasisMat`,
  `frobInner_skewBasisMat`, `frobInner_skewBasisMat_self_eq_two`, `skewDof`, `evalStress_skewDof`,
  `identityStressDof`, `evalStress_identityStressDof`.
* **Local reference matrices and full row rank**: `boxVol`, `boxML2`, `boxMDev`, `boxMSph`,
  `boxML2_posDef`, `boxMDev_posSemidef`, `boxMSph_posSemidef`, `boxML2_eq_boxMDev_add_boxMSph`,
  `boxB`, `boxB_transpose_mulVec_apply`, `boxB_transpose_mulVec_interior3D`, `boxC`, `boxC3D`,
  `boxMΓ`, `boxC_transpose_mulVec_injective`, `boxC_hasFullRowRank`,
  `boxC3D_transpose_mulVec_injective`, `rank_boxC`, `rank_boxC3D`, `rank_boxC2D`.
* **Spherical mode, kernel of the deviator, `M_Γ` identity, scaling, and coercivity**:
  `unitSphericalMode`, `unitSphericalMode_boxML2_norm`, `boxC_mulVec_unitSphericalMode`,
  `boxMDev_mulVec_unitSphericalMode`, `boxMSph_mulVec_unitSphericalMode`, `ker_boxMDev_iff`,
  `ker_boxC_inter_ker_boxMDev_iff`, `boxC_transpose_eq_boxML2_mulVec_skewDof`,
  `boxC_mul_inv_boxML2_mul_transpose`, `boxVol_h_scale`, `boxML2_h_scale`, `boxMDev_h_scale`,
  `boxMSph_h_scale`, `boxB_h_scale`, `boxC_h_scale`, `boxC3D_h_scale`, `boxMΓ_h_scale`,
  `unitSphericalMode_h_scale`, `box_deviatoric_coercivity`, `evalStress_dof_sq`.

## Source correspondence

`nearly-2g-arxiv.tex` (`arXiv:2609.38871`):

* Section 2.4 (`\label{sec:three-dimensional-local-construction}`, `\label{eq:subcell-index}`--
  `\label{eq:local-K}`, Table 2.1 `\label{tab:reference-ranks}`): `RefPatchType3D`, `Subcell`,
  `StressDof`, `equivFin3SkewPair`, `subcellIndex3D`, `interior3DDofCoord`,
  `stressDofInterior3DEquiv`, `stressBasisMat`, `boxML2`, `boxB`, `boxC`, `boxC3D`,
  `boxB_transpose_mulVec_interior3D`, `card_subcell_refPatch3D`, `card_stressDof_refPatch3D`,
  `rank_boxC3D`, `rank_boxC2D`.
* Section 4.1:
  `unitSphericalMode`, `ker_boxMDev_iff`, `ker_boxC_inter_ker_boxMDev_iff`,
  `box_deviatoric_coercivity`, `evalStress_dof_sq`.
* Section 4.1: `boxMΓ`,
  `boxC_transpose_eq_boxML2_mulVec_skewDof`, `boxC_mul_inv_boxML2_mul_transpose`.
-/

@[expose] public section

namespace Papers.arxiv_2609_38871

open Matrix

/-! ### 1. Reference Interaction Regions, Active Subcells, Stress DOFs, and Counts -/

section ReferenceGeometry

/-- Nonempty 1D side selection in `{0, 1}` for Cartesian reference interaction regions. -/
inductive SubcellSide : Type | neg | pos | both deriving DecidableEq

/-- Equivalence between `SubcellSide` and `Fin 3`. -/
def SubcellSide.equivFin3 : SubcellSide ≃ Fin 3 where
  toFun | .neg => 0 | .pos => 1 | .both => 2
  invFun i := if i = 0 then .neg else if i = 1 then .pos else .both
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Fintype instance for `SubcellSide`. -/
instance instFintypeSubcellSide : Fintype SubcellSide :=
  Fintype.ofEquiv (Fin 3) SubcellSide.equivFin3.symm

/-- Subcell coordinate subset of `Fin 2` represented by a `SubcellSide`. -/
def SubcellSide.toFinset : SubcellSide → Finset (Fin 2)
  | .neg => {0} | .pos => {1} | .both => Finset.univ

/-- Canonical `SubcellSide` matching any nonempty `Finset (Fin 2)`. -/
def SubcellSide.ofFinset (S : Finset (Fin 2)) : SubcellSide :=
  if (0 : Fin 2) ∈ S then (if (1 : Fin 2) ∈ S then .both else .neg) else .pos

/-- Number of coordinate positions (`1` or `2`) in a `SubcellSide`. -/
def SubcellSide.card : SubcellSide → ℕ | .neg => 1 | .pos => 1 | .both => 2

/-- Representative coordinate in `toFinset`. -/
def SubcellSide.pick : SubcellSide → Fin 2 | .neg => 0 | .pos => 1 | .both => 0

@[simp] theorem SubcellSide.card_eq_card_toFinset (s : SubcellSide) :
    s.card = s.toFinset.card := by cases s <;> decide
@[simp] theorem SubcellSide.pick_mem_toFinset (s : SubcellSide) :
    s.pick ∈ s.toFinset := by cases s <;> decide
/-- Every `SubcellSide` represents a nonempty coordinate subset. -/
theorem SubcellSide.toFinset_nonempty (s : SubcellSide) : s.toFinset.Nonempty :=
  ⟨s.pick, s.pick_mem_toFinset⟩
/-- Every `SubcellSide` has at least one active side coordinate. -/
theorem SubcellSide.one_le_card (s : SubcellSide) : 1 ≤ s.card := by cases s <;> decide
/-- Every `SubcellSide` has at most two active side coordinates. -/
theorem SubcellSide.card_le_two (s : SubcellSide) : s.card ≤ 2 := by cases s <;> decide
/-- Recovery of any nonempty subset of `Fin 2` via `ofFinset` and `toFinset`. -/
theorem SubcellSide.toFinset_ofFinset {S : Finset (Fin 2)} (hS : S.Nonempty) :
    (SubcellSide.ofFinset S).toFinset = S := by
  rcases hS with ⟨x, hx⟩; ext y
  fin_cases x <;> fin_cases y <;> by_cases h0 : (0 : Fin 2) ∈ S <;>
    by_cases h1 : (1 : Fin 2) ∈ S <;> simp_all [SubcellSide.ofFinset, SubcellSide.toFinset]

/-- The four 3D reference interaction-region vertex types. -/
inductive RefPatchType3D : Type | interior | face | edge | corner deriving DecidableEq
/-- The three 2D reference interaction-region vertex types. -/
inductive RefPatchType2D : Type | interior | edge | corner deriving DecidableEq

/-- Reference subcell box `Fin 3 → SubcellSide` for each 3D vertex type. -/
def RefPatchType3D.box : RefPatchType3D → (Fin 3 → SubcellSide)
  | .interior => ![.both, .both, .both] | .face => ![.pos, .both, .both]
  | .edge => ![.pos, .pos, .both] | .corner => ![.pos, .pos, .pos]

/-- Reference subcell box `Fin 2 → SubcellSide` for each 2D vertex type. -/
def RefPatchType2D.box : RefPatchType2D → (Fin 2 → SubcellSide)
  | .interior => ![.both, .both] | .edge => ![.pos, .both] | .corner => ![.pos, .pos]

/-- Every coordinate side of the 3D interior reference patch contains both `{0, 1}`. -/
theorem RefPatchType3D.interior_mem_box (k : Fin 3) (b : Fin 2) :
    b ∈ (RefPatchType3D.interior.box k).toFinset := by
  fin_cases k <;> simp [RefPatchType3D.box, SubcellSide.toFinset]

/-- Convert a family of `Finset (Fin 2)` subsets into a `SubcellSide` box. -/
def boxOfFinsets {d : ℕ} (S : Fin d → Finset (Fin 2)) : Fin d → SubcellSide :=
  fun k ↦ SubcellSide.ofFinset (S k)
/-- Definitional expansion of `boxOfFinsets`. -/
theorem boxOfFinsets_def {d : ℕ} (S : Fin d → Finset (Fin 2)) (k : Fin d) :
    boxOfFinsets S k = SubcellSide.ofFinset (S k) := rfl

/-- Active subcells of a `d`-dimensional interaction-region box `box : Fin d → SubcellSide`. -/
abbrev Subcell {d : ℕ} (box : Fin d → SubcellSide) : Type :=
  { q : Fin d → Fin 2 // ∀ k : Fin d, q k ∈ (box k).toFinset }

/-- Every reference box has at least one active subcell. -/
theorem nonempty_subcell {d : ℕ} (box : Fin d → SubcellSide) : Nonempty (Subcell box) :=
  ⟨⟨fun k ↦ (box k).pick, fun k ↦ (box k).pick_mem_toFinset⟩⟩

/-- Active local stress degrees of freedom `(k, t, i)` on `box`, consisting of normal direction
`k`, transverse face coordinate `t` with `t k = 0`, and traction component `i`. -/
abbrev StressDof {d : ℕ} (box : Fin d → SubcellSide) : Type :=
  { l : Fin d × (Fin d → Fin 2) × Fin d //
    l.2.1 l.1 = 0 ∧ ∀ j : Fin d, j ≠ l.1 → l.2.1 j ∈ (box j).toFinset }

/-- Subcell adjacent to primary subface `l` on side `b ∈ (box l.1.1).toFinset`. -/
def StressDof.adjSubcell {d : ℕ} {box : Fin d → SubcellSide} (l : StressDof box)
    (b : Fin 2) (hb : b ∈ (box l.1.1).toFinset) : Subcell box :=
  ⟨fun j ↦ if j = l.1.1 then b else l.1.2.1 j, fun j ↦ by
    by_cases hj : j = l.1.1
    · simpa only [hj, ↓reduceIte] using hb
    · simpa only [hj, ↓reduceIte] using l.2.2 j hj⟩
/-- Definitional expansion of `StressDof.adjSubcell`. -/
theorem StressDof.adjSubcell_def {d : ℕ} {box : Fin d → SubcellSide} (l : StressDof box)
    (b : Fin 2) (hb : b ∈ (box l.1.1).toFinset) (j : Fin d) :
    (l.adjSubcell b hb).1 j = if j = l.1.1 then b else l.1.2.1 j := rfl
@[simp] theorem StressDof.adjSubcell_self {d : ℕ} {box : Fin d → SubcellSide} (l : StressDof box)
    (b : Fin 2) (hb : b ∈ (box l.1.1).toFinset) : (l.adjSubcell b hb).1 l.1.1 = b := by
  simp [StressDof.adjSubcell_def]

/-- Skew-symmetric coordinate index pairs `{ p : Fin d × Fin d // p.1 < p.2 }`. -/
abbrev SkewPair (d : ℕ) : Type := { p : Fin d × Fin d // p.1 < p.2 }
/-- Cardinality of 3D skew-symmetric index pairs. -/
theorem card_skewPair_three : Fintype.card (SkewPair 3) = 3 := by decide
/-- Cardinality of 2D skew-symmetric index pairs. -/
theorem card_skewPair_two : Fintype.card (SkewPair 2) = 1 := by decide

/-- Equivalence `Fin 3 ≃ SkewPair 3` matching the cyclic 3D rotation coordinate ordering. -/
def equivFin3SkewPair : Fin 3 ≃ SkewPair 3 where
  toFun r := if r = 0 then ⟨(1, 2), by decide⟩
    else if r = 1 then ⟨(0, 2), by decide⟩ else ⟨(0, 1), by decide⟩
  invFun p := if p.1.1 = 0 then (if p.1.2 = 1 then 2 else 1) else 0
  left_inv r := by fin_cases r <;> decide
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl

@[simp] theorem equivFin3SkewPair_zero : equivFin3SkewPair 0 = ⟨(1, 2), by decide⟩ := rfl
@[simp] theorem equivFin3SkewPair_one : equivFin3SkewPair 1 = ⟨(0, 2), by decide⟩ := rfl
@[simp] theorem equivFin3SkewPair_two : equivFin3SkewPair 2 = ⟨(0, 1), by decide⟩ := rfl

/-- Canonical subcell numbering `α + 2β + 4γ` on an interior 3D patch. -/
def subcellIndex3D (q : Fin 3 → Fin 2) : Fin 8 :=
  ⟨(q 0).val + 2 * (q 1).val + 4 * (q 2).val, by omega⟩
/-- Definitional expansion of `subcellIndex3D`. -/
theorem subcellIndex3D_def (q : Fin 3 → Fin 2) :
    subcellIndex3D q = ⟨(q 0).val + 2 * (q 1).val + 4 * (q 2).val, by omega⟩ := rfl

/-- Equivalence `(Fin 3 → Fin 2) ≃ Fin 8` induced by `subcellIndex3D`. -/
def subcellIndex3DEquiv : (Fin 3 → Fin 2) ≃ Fin 8 where
  toFun := subcellIndex3D
  invFun n := ![⟨n.val % 2, by omega⟩, ⟨(n.val / 2) % 2, by omega⟩, ⟨n.val / 4, by omega⟩]
  left_inv q := by
    funext j; have h0 := (q 0).isLt; have h1 := (q 1).isLt; have h2 := (q 2).isLt
    fin_cases j <;> apply Fin.ext <;> dsimp [subcellIndex3D] <;> omega
  right_inv n := by apply Fin.ext; dsimp [subcellIndex3D]; omega

/-- Interior 3D stress DOF coordinate inverse map. -/
def interior3DDofCoord (r : Fin 36) : Fin 3 × (Fin 3 → Fin 2) × Fin 3 :=
  let rem := r.val % 12; let idx := rem / 3
  let c0 : Fin 2 := ⟨idx % 2, by omega⟩; let c1 : Fin 2 := ⟨idx / 2, by omega⟩
  let t : Fin 3 → Fin 2 :=
    if r.val / 12 = 0 then ![0, c0, c1] else if r.val / 12 = 1 then ![c0, 0, c1] else ![c0, c1, 0]
  (⟨r.val / 12, by omega⟩, t, ⟨rem % 3, by omega⟩)

/-- Interior 3D stress DOF equivalence to `Fin 36`. -/
def stressDofInterior3DEquiv : StressDof RefPatchType3D.interior.box ≃ Fin 36 where
  toFun l :=
    if l.1.1 = 0 then ⟨l.1.2.2.val + 3 * ((l.1.2.1 1).val + 2 * (l.1.2.1 2).val), by omega⟩
    else if l.1.1 = 1 then
      ⟨12 + l.1.2.2.val + 3 * ((l.1.2.1 0).val + 2 * (l.1.2.1 2).val), by omega⟩
    else ⟨24 + l.1.2.2.val + 3 * ((l.1.2.1 0).val + 2 * (l.1.2.1 1).val), by omega⟩
  invFun r := ⟨interior3DDofCoord r, by
    refine ⟨?_, fun j _ ↦ ?_⟩
    · dsimp only [interior3DDofCoord]
      rcases (by omega : r.val / 12 = 0 ∨ r.val / 12 = 1 ∨ r.val / 12 = 2) with hq | hq | hq <;>
        simp [hq]
    · fin_cases j <;> simp [RefPatchType3D.box, SubcellSide.toFinset]⟩
  left_inv l := by
    rcases l with ⟨⟨k, t, i⟩, ht0, _⟩; apply Subtype.ext
    have h0 := (t 0).isLt; have h1 := (t 1).isLt; have h2 := (t 2).isLt; have hi := i.isLt
    fin_cases k
    · have hq : (i.val + 3 * ((t 1).val + 2 * (t 2).val)) / 12 = 0 := by omega
      refine Prod.ext (Fin.ext (by dsimp [interior3DDofCoord]; omega)) (Prod.ext (funext fun j ↦ ?_)
        (Fin.ext (by dsimp [interior3DDofCoord]; omega)))
      fin_cases j
      · simpa [interior3DDofCoord, hq] using ht0.symm
      · exact Fin.ext (by dsimp [interior3DDofCoord]; rw [hq]; dsimp; omega)
      · exact Fin.ext (by dsimp [interior3DDofCoord]; rw [hq]; dsimp; omega)
    · have hq : (12 + i.val + 3 * ((t 0).val + 2 * (t 2).val)) / 12 = 1 := by omega
      refine Prod.ext (Fin.ext (by dsimp [interior3DDofCoord]; omega)) (Prod.ext (funext fun j ↦ ?_)
        (Fin.ext (by dsimp [interior3DDofCoord]; omega)))
      fin_cases j
      · exact Fin.ext (by dsimp [interior3DDofCoord]; rw [hq]; dsimp; omega)
      · simpa [interior3DDofCoord, hq] using ht0.symm
      · exact Fin.ext (by dsimp [interior3DDofCoord]; rw [hq]; dsimp; omega)
    · have hq : (24 + i.val + 3 * ((t 0).val + 2 * (t 1).val)) / 12 = 2 := by omega
      refine Prod.ext (Fin.ext (by dsimp [interior3DDofCoord]; omega)) (Prod.ext (funext fun j ↦ ?_)
        (Fin.ext (by dsimp [interior3DDofCoord]; omega)))
      fin_cases j
      · exact Fin.ext (by dsimp [interior3DDofCoord]; rw [hq]; dsimp; omega)
      · exact Fin.ext (by dsimp [interior3DDofCoord]; rw [hq]; dsimp; omega)
      · simpa [interior3DDofCoord, hq] using ht0.symm
  right_inv r := by
    apply Fin.ext; dsimp only [interior3DDofCoord]
    rcases (by omega : r.val / 12 = 0 ∨ r.val / 12 = 1 ∨ r.val / 12 = 2) with hq | hq | hq <;>
      simp [hq] <;> omega

/-- Active subcell count as a product of 1D side cardinalities. -/
theorem card_subcell_eq_prod {d : ℕ} (box : Fin d → SubcellSide) :
    Fintype.card (Subcell box) = ∏ k : Fin d, (box k).card := by
  let e : Subcell box ≃ ((k : Fin d) → { x : Fin 2 // x ∈ (box k).toFinset }) :=
    { toFun := fun q k ↦ ⟨q.1 k, q.2 k⟩, invFun := fun f ↦ ⟨fun k ↦ (f k).1, fun k ↦ (f k).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Fintype.card_coe, SubcellSide.card_eq_card_toFinset]

/-- Active stress DOF count formula for an arbitrary `d`-dimensional reference box. -/
theorem card_stressDof_eq {d : ℕ} (box : Fin d → SubcellSide) :
    Fintype.card (StressDof box) =
      d * ∑ k : Fin d, ∏ j ∈ Finset.univ.erase k, (box j).card := by
  let e : StressDof box ≃ (k : Fin d) ×
      ((j : { j : Fin d // j ≠ k }) → { x : Fin 2 // x ∈ (box j.1).toFinset }) × Fin d :=
    { toFun := fun l ↦ ⟨l.1.1, fun j ↦ ⟨l.1.2.1 j.1, l.2.2 j.1 j.2⟩, l.1.2.2⟩
      invFun := fun x ↦ ⟨(x.1, (fun j ↦ if hj : j = x.1 then 0 else (x.2.1 ⟨j, hj⟩).1), x.2.2),
        ⟨by simp, fun j hj ↦ by simp [hj]⟩⟩
      left_inv := fun ⟨⟨k, t, i⟩, ht0, _⟩ ↦ Subtype.ext <| Prod.ext rfl <|
        Prod.ext (funext fun j ↦ by by_cases hj : j = k <;> simp [hj, ht0.symm]) rfl
      right_inv := fun ⟨k, f, i⟩ ↦ Sigma.ext rfl <| by
        simp only [heq_eq_eq]; exact Prod.ext (funext fun ⟨j, hj⟩ ↦ by simp [hj]) rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, mul_comm]
  congr 1
  rw [show (∏ j : { j : Fin d // j ≠ k },
      Fintype.card { x : Fin 2 // x ∈ (box j.1).toFinset }) =
      ∏ j : { j : Fin d // j ≠ k }, (box j.1).card from
    Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.card_coe, SubcellSide.card_eq_card_toFinset]]
  exact (Finset.prod_subtype (Finset.univ.erase k) (fun j ↦ by simp) (fun j ↦ (box j).card)).symm

private lemma sum_prod_erase_fin3 (f : Fin 3 → ℕ) :
    ∑ k : Fin 3, ∏ j ∈ Finset.univ.erase k, f j = f 1 * f 2 + f 0 * f 2 + f 0 * f 1 := by
  rw [Fin.sum_univ_three, show Finset.univ.erase (0 : Fin 3) = {1, 2} from by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide]
  simp

private lemma sum_prod_erase_fin2 (f : Fin 2 → ℕ) :
    ∑ k : Fin 2, ∏ j ∈ Finset.univ.erase k, f j = f 1 + f 0 := by
  rw [Fin.sum_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} from by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} from by decide]; simp

/-- Active subcell counts `(8, 4, 2, 1)` for the four 3D reference interaction regions. -/
theorem card_subcell_refPatch3D (t : RefPatchType3D) :
    Fintype.card (Subcell t.box) = match t with
      | .interior => 8 | .face => 4 | .edge => 2 | .corner => 1 := by
  rw [card_subcell_eq_prod, Fin.prod_univ_three]
  cases t <;> simp [RefPatchType3D.box, SubcellSide.card]

/-- Active stress DOF counts `(36, 24, 15, 9)` for the four 3D reference interaction regions. -/
theorem card_stressDof_refPatch3D (t : RefPatchType3D) :
    Fintype.card (StressDof t.box) = match t with
      | .interior => 36 | .face => 24 | .edge => 15 | .corner => 9 := by
  rw [card_stressDof_eq, sum_prod_erase_fin3]
  cases t <;> simp [RefPatchType3D.box, SubcellSide.card]

/-- Active subcell counts `(4, 2, 1)` for the three 2D reference interaction regions. -/
theorem card_subcell_refPatch2D (t : RefPatchType2D) :
    Fintype.card (Subcell t.box) = match t with
      | .interior => 4 | .edge => 2 | .corner => 1 := by
  rw [card_subcell_eq_prod, Fin.prod_univ_two]
  cases t <;> simp [RefPatchType2D.box, SubcellSide.card]

/-- Active stress DOF counts `(8, 6, 4)` for the three 2D reference interaction regions. -/
theorem card_stressDof_refPatch2D (t : RefPatchType2D) :
    Fintype.card (StressDof t.box) = match t with
      | .interior => 8 | .edge => 6 | .corner => 4 := by
  rw [card_stressDof_eq, sum_prod_erase_fin2]
  cases t <;> simp [RefPatchType2D.box, SubcellSide.card]

end ReferenceGeometry

/-! ### 2. Local Stress Basis, Evaluation, Skew Basis, and Spherical DOFs -/

section BasisAndEvaluation

/-- Subcell value of the local stress basis function associated with `l : StressDof box` on
subcell `q : Subcell box`, having unit `(i, k)` entry when `l = (k, t, i)` matches `q` on all
transverse coordinates `j ≠ k`. -/
def stressBasisMat {d : ℕ} {box : Fin d → SubcellSide} (l : StressDof box)
    (q : Subcell box) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦
    if b = l.1.1 ∧ a = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then 1 else 0
/-- Definitional expansion of `stressBasisMat`. -/
theorem stressBasisMat_def {d : ℕ} {box : Fin d → SubcellSide} (l : StressDof box)
    (q : Subcell box) : stressBasisMat l q = Matrix.of fun a b ↦
      if b = l.1.1 ∧ a = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then 1 else 0 := rfl
@[simp] theorem stressBasisMat_apply {d : ℕ} {box : Fin d → SubcellSide} (l : StressDof box)
    (q : Subcell box) (a b : Fin d) : stressBasisMat l q a b =
      if b = l.1.1 ∧ a = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then 1 else 0 := rfl

/-- Unique local stress degree of freedom supporting the `(i, k)` stress component on subcell
`q : Subcell box`. -/
def dofOfSubcell {d : ℕ} {box : Fin d → SubcellSide} (q : Subcell box) (k i : Fin d) :
    StressDof box :=
  ⟨(k, (fun j ↦ if j = k then 0 else q.1 j), i), ⟨by simp, fun j hj ↦ by simpa [hj] using q.2 j⟩⟩
/-- Definitional expansion of `dofOfSubcell`. -/
theorem dofOfSubcell_def {d : ℕ} {box : Fin d → SubcellSide} (q : Subcell box) (k i : Fin d) :
    dofOfSubcell q k i = ⟨(k, (fun j ↦ if j = k then 0 else q.1 j), i),
      ⟨by simp, fun j hj ↦ by simpa [hj] using q.2 j⟩⟩ := rfl
@[simp] theorem dofOfSubcell_dir {d : ℕ} {box : Fin d → SubcellSide} (q : Subcell box)
    (k i : Fin d) : (dofOfSubcell q k i).1.1 = k := rfl
@[simp] theorem dofOfSubcell_comp {d : ℕ} {box : Fin d → SubcellSide} (q : Subcell box)
    (k i : Fin d) : (dofOfSubcell q k i).1.2.2 = i := rfl
@[simp] theorem dofOfSubcell_trans {d : ℕ} {box : Fin d → SubcellSide} (q : Subcell box)
    (k i j : Fin d) : (dofOfSubcell q k i).1.2.1 j = if j = k then 0 else q.1 j := rfl

/-- Indicator characterization of `stressBasisMat l q` in terms of `dofOfSubcell q k i`. -/
theorem stressBasisMat_eq_ite {d : ℕ} {box : Fin d → SubcellSide} (l : StressDof box)
    (q : Subcell box) (i k : Fin d) :
    stressBasisMat l q i k = if l = dofOfSubcell q k i then 1 else 0 := by
  rw [stressBasisMat_apply]
  have hiff : (k = l.1.1 ∧ i = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j) ↔
      l = dofOfSubcell q k i := by
    constructor
    · rintro ⟨hk, hi, hq⟩; apply Subtype.ext
      refine Prod.ext hk.symm (Prod.ext (funext fun j ↦ ?_) hi.symm)
      by_cases hjk : j = k
      · subst hjk; simpa [hk] using l.2.1
      · have hjl : j ≠ l.1.1 := fun h ↦ hjk (h.trans hk.symm); simpa [hjk] using (hq j hjl).symm
    · intro hl; subst hl; refine ⟨rfl, rfl, fun j hj ↦ ?_⟩
      simp only [dofOfSubcell_dir] at hj; simp [hj]
  by_cases h : k = l.1.1 ∧ i = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j
  · have hl := hiff.mp h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd hl hn)]
  · have hl : l ≠ dofOfSubcell q k i := fun h' ↦ h (hiff.mpr h')
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), ite_eq_right_iff.mpr (fun hp ↦ absurd hp hl)]

/-- Subcell Frobenius inner product between two stress basis matrices. -/
theorem frobInner_stressBasisMat {d : ℕ} {box : Fin d → SubcellSide} (l m : StressDof box)
    (q : Subcell box) :
    Matrix.frobInner (stressBasisMat l q) (stressBasisMat m q) =
      if l = m ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then 1 else 0 := by
  rw [Matrix.frobInner_eq_sum]; simp_rw [stressBasisMat_apply]
  by_cases hcond : l = m ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j
  · rcases hcond with ⟨rfl, hq⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, hq⟩ hn)]
    rw [Finset.sum_eq_single l.1.2.2]
    · rw [Finset.sum_eq_single l.1.1]
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl, hq⟩ hn), mul_one]
      · intro k _ hk; split_ifs with hk'
        · exact absurd hk'.1 hk
        · rw [zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi; refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hi'
      · exact absurd hi'.2.1 hi
      · rw [zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcond)]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : k = l.1.1 ∧ i = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j
    · have h2 : ¬(k = m.1.1 ∧ i = m.1.2.2 ∧ ∀ j : Fin d, j ≠ m.1.1 → q.1 j = m.1.2.1 j) := by
        intro h2'; apply hcond
        refine ⟨Subtype.ext (Prod.ext (h1.1.symm.trans h2'.1) (Prod.ext (funext fun j ↦ ?_)
          (h1.2.1.symm.trans h2'.2.1))), h1.2.2⟩
        by_cases hj : j = l.1.1
        · subst hj; simpa [h1.1.symm.trans h2'.1] using l.2.1.trans m.2.1.symm
        · have hj' : j ≠ m.1.1 := fun h ↦ hj (h.trans (h2'.1.symm.trans h1.1))
          exact (h1.2.2 j hj).symm.trans (h2'.2.2 j hj')
      by_cases hp : k = m.1.1 ∧ i = m.1.2.2 ∧ ∀ j : Fin d, j ≠ m.1.1 → q.1 j = m.1.2.1 j
      · exact absurd hp h2
      · rw [ite_eq_right_iff.mpr (fun p ↦ absurd p hp), mul_zero]
    · by_cases hp : k = l.1.1 ∧ i = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j
      · exact absurd hp h1
      · rw [ite_eq_right_iff.mpr (fun p ↦ absurd p hp), zero_mul]

/-- Evaluate a local stress coordinate vector `τ : StressDof box → ℝ` on subcell `q`. -/
def evalStress {d : ℕ} (box : Fin d → SubcellSide) (τ : StressDof box → ℝ)
    (q : Subcell box) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ l : StressDof box, τ l • stressBasisMat l q
/-- Definitional expansion of `evalStress`. -/
theorem evalStress_def {d : ℕ} (box : Fin d → SubcellSide) (τ : StressDof box → ℝ)
    (q : Subcell box) : evalStress box τ q = ∑ l : StressDof box, τ l • stressBasisMat l q := rfl
@[simp] theorem evalStress_zero {d : ℕ} (box : Fin d → SubcellSide) (q : Subcell box) :
    evalStress box 0 q = 0 := by simp [evalStress_def]
/-- Additivity of `evalStress` in the stress coordinate vector. -/
theorem evalStress_add {d : ℕ} (box : Fin d → SubcellSide) (τ₁ τ₂ : StressDof box → ℝ)
    (q : Subcell box) : evalStress box (τ₁ + τ₂) q = evalStress box τ₁ q + evalStress box τ₂ q := by
  simp only [evalStress_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
/-- Subtraction of `evalStress` in the stress coordinate vector. -/
theorem evalStress_sub {d : ℕ} (box : Fin d → SubcellSide) (τ₁ τ₂ : StressDof box → ℝ)
    (q : Subcell box) : evalStress box (τ₁ - τ₂) q = evalStress box τ₁ q - evalStress box τ₂ q := by
  simp only [evalStress_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `evalStress` in the stress coordinate vector. -/
theorem evalStress_smul {d : ℕ} (box : Fin d → SubcellSide) (c : ℝ) (τ : StressDof box → ℝ)
    (q : Subcell box) : evalStress box (c • τ) q = c • evalStress box τ q := by
  simp only [evalStress_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
/-- Finite-sum linearity of `evalStress`. -/
theorem evalStress_sum {d : ℕ} {ι : Type*} (box : Fin d → SubcellSide) (s : Finset ι)
    (f : ι → StressDof box → ℝ) (q : Subcell box) :
    evalStress box (∑ r ∈ s, f r) q = ∑ r ∈ s, evalStress box (f r) q := by
  simp only [evalStress_def, Finset.sum_apply, Finset.sum_smul]; rw [Finset.sum_comm]

@[simp] theorem evalStress_apply {d : ℕ} (box : Fin d → SubcellSide) (τ : StressDof box → ℝ)
    (q : Subcell box) (i k : Fin d) : evalStress box τ q i k = τ (dofOfSubcell q k i) := by
  simp only [evalStress_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    stressBasisMat_eq_ite]
  rw [Finset.sum_eq_single (dofOfSubcell q k i)]
  · simp
  · intro l _ hl; simp [hl]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Injectivity of subcell stress evaluation on any nonempty box. -/
theorem evalStress_injective {d : ℕ} (box : Fin d → SubcellSide) :
    Function.Injective (evalStress box) := by
  intro τ₁ τ₂ h; funext l
  let q : Subcell box :=
    ⟨fun j ↦ if j = l.1.1 then (box l.1.1).pick else l.1.2.1 j, fun j ↦ by
      by_cases hj : j = l.1.1
      · simpa only [hj, ↓reduceIte] using (box j).pick_mem_toFinset
      · simpa only [hj, ↓reduceIte] using l.2.2 j hj⟩
  have hdof : dofOfSubcell q l.1.1 l.1.2.2 = l := Subtype.ext <|
    Prod.ext rfl (Prod.ext (funext fun j ↦ by by_cases hj : j = l.1.1 <;> simp [q, hj, l.2.1]) rfl)
  simpa [evalStress_apply, hdof] using congrArg (fun M ↦ M q l.1.2.2 l.1.1) h

/-- Elementary `d × d` skew-symmetric basis matrix associated with `p : SkewPair d`. -/
def skewBasisMat {d : ℕ} (p : SkewPair d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦
    if a = p.1.2 ∧ b = p.1.1 then 1 else if a = p.1.1 ∧ b = p.1.2 then -1 else 0
/-- Definitional expansion of `skewBasisMat`. -/
theorem skewBasisMat_def {d : ℕ} (p : SkewPair d) :
    skewBasisMat p = Matrix.of fun a b ↦
      if a = p.1.2 ∧ b = p.1.1 then 1 else if a = p.1.1 ∧ b = p.1.2 then -1 else 0 := rfl
@[simp] theorem skewBasisMat_apply {d : ℕ} (p : SkewPair d) (a b : Fin d) :
    skewBasisMat p a b =
      if a = p.1.2 ∧ b = p.1.1 then 1 else if a = p.1.1 ∧ b = p.1.2 then -1 else 0 := rfl

/-- Skew-symmetry of `skewBasisMat`. -/
theorem skewBasisMat_transpose {d : ℕ} (p : SkewPair d) : (skewBasisMat p)ᵀ = -skewBasisMat p := by
  ext a b; have hne : p.1.1 ≠ p.1.2 := p.2.ne
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewBasisMat_apply]
  by_cases ha1 : a = p.1.1 <;> by_cases ha2 : a = p.1.2 <;>
    by_cases hb1 : b = p.1.1 <;> by_cases hb2 : b = p.1.2 <;> simp_all

/-- Frobenius pairing with `skewBasisMat p` extracts `τ p.1.2 p.1.1 - τ p.1.1 p.1.2`. -/
theorem frobInner_skewBasisMat {d : ℕ} (τ : Matrix (Fin d) (Fin d) ℝ) (p : SkewPair d) :
    Matrix.frobInner τ (skewBasisMat p) = τ p.1.2 p.1.1 - τ p.1.1 p.1.2 := by
  rw [Matrix.frobInner_eq_sum]; have hne : p.1.1 ≠ p.1.2 := p.2.ne
  have hrow : ∀ a : Fin d, ∑ b : Fin d, τ a b * skewBasisMat p a b =
      (if a = p.1.2 then τ p.1.2 p.1.1 else 0) -
        (if a = p.1.1 then τ p.1.1 p.1.2 else 0) := fun a ↦ by
    by_cases ha2 : a = p.1.2
    · subst ha2; rw [Finset.sum_eq_single p.1.1]
      · simp [hne.symm]
      · intro b _ hb; simp [hb, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · by_cases ha1 : a = p.1.1
      · subst ha1; rw [Finset.sum_eq_single p.1.2]
        · simp [ha2]
        · intro b _ hb; simp [ha2, hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ha1), sub_self]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha1, ha2]
  simp only [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Self Frobenius inner product of `skewBasisMat p` equals `2`. -/
theorem frobInner_skewBasisMat_self_eq_two {d : ℕ} (p : SkewPair d) :
    Matrix.frobInner (skewBasisMat p) (skewBasisMat p) = 2 := by
  rw [frobInner_skewBasisMat]; have hne : p.1.1 ≠ p.1.2 := p.2.ne; simp [hne]; norm_num

/-- Distinct skew-symmetric basis matrices are Frobenius-orthogonal. -/
theorem frobInner_skewBasisMat_of_ne {d : ℕ} {p₁ p₂ : SkewPair d} (hp : p₁ ≠ p₂) :
    Matrix.frobInner (skewBasisMat p₁) (skewBasisMat p₂) = 0 := by
  rw [frobInner_skewBasisMat, skewBasisMat_apply, skewBasisMat_apply]
  have hlt₁ := p₁.2; have hlt₂ := p₂.2; have hne : p₁.1 ≠ p₂.1 := fun h ↦ hp (Subtype.ext h)
  have h1 : ¬(p₂.1.2 = p₁.1.2 ∧ p₂.1.1 = p₁.1.1) := fun ⟨a, b⟩ ↦ hne (Prod.ext b.symm a.symm)
  have h2 : ¬(p₂.1.2 = p₁.1.1 ∧ p₂.1.1 = p₁.1.2) := fun ⟨a, b⟩ ↦ by omega
  have h3 : ¬(p₂.1.1 = p₁.1.2 ∧ p₂.1.2 = p₁.1.1) := fun ⟨a, b⟩ ↦ by omega
  have h4 : ¬(p₂.1.1 = p₁.1.1 ∧ p₂.1.2 = p₁.1.2) := fun ⟨a, b⟩ ↦ hne (Prod.ext a.symm b.symm)
  simp [h1, h2, h3, h4]

/-- Kronecker-delta formula for `Matrix.frobInner (skewBasisMat p₁) (skewBasisMat p₂)`. -/
theorem frobInner_skewBasisMat_eq_ite {d : ℕ} (p₁ p₂ : SkewPair d) :
    Matrix.frobInner (skewBasisMat p₁) (skewBasisMat p₂) = if p₁ = p₂ then 2 else 0 := by
  by_cases h : p₁ = p₂
  · subst h; simp [frobInner_skewBasisMat_self_eq_two]
  · simp [h, frobInner_skewBasisMat_of_ne h]

/-- Local stress coordinate vector representing the constant skew-symmetric field
`skewBasisMat p` in `StressDof box`. -/
def skewDof {d : ℕ} (box : Fin d → SubcellSide) (p : SkewPair d) : StressDof box → ℝ :=
  fun l ↦ skewBasisMat p l.1.2.2 l.1.1
/-- Definitional expansion of `skewDof`. -/
theorem skewDof_def {d : ℕ} (box : Fin d → SubcellSide) (p : SkewPair d) (l : StressDof box) :
    skewDof box p l = skewBasisMat p l.1.2.2 l.1.1 := rfl
@[simp] theorem evalStress_skewDof {d : ℕ} (box : Fin d → SubcellSide) (p : SkewPair d)
    (q : Subcell box) : evalStress box (skewDof box p) q = skewBasisMat p := by
  ext i k; simp [evalStress_apply, skewDof_def]

/-- Local stress coordinate vector representing the constant identity tensor `1` on `box`. -/
def identityStressDof {d : ℕ} (box : Fin d → SubcellSide) : StressDof box → ℝ :=
  fun l ↦ if l.1.1 = l.1.2.2 then 1 else 0
/-- Definitional expansion of `identityStressDof`. -/
theorem identityStressDof_def {d : ℕ} (box : Fin d → SubcellSide) (l : StressDof box) :
    identityStressDof box l = if l.1.1 = l.1.2.2 then 1 else 0 := rfl
@[simp] theorem evalStress_identityStressDof {d : ℕ} (box : Fin d → SubcellSide) (q : Subcell box) :
    evalStress box (identityStressDof box) q = 1 := by
  ext i k; simp [evalStress_apply, identityStressDof_def, Matrix.one_apply, eq_comm]

end BasisAndEvaluation

/-! ### 3. Local Compliance, Divergence, and Asymmetry Matrices -/

section LocalMatrices

private lemma frobInner_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) (ω : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (∑ r ∈ s, f r) ω = ∑ r ∈ s, Matrix.frobInner (f r) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Matrix.frobInner_add_left, ih]

private lemma frobInner_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (τ : Matrix (Fin d) (Fin d) ℝ) (g : ι → Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner τ (∑ r ∈ s, g r) = ∑ r ∈ s, Matrix.frobInner τ (g r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Matrix.frobInner_add_right, ih]

private lemma sphPart_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℝ) :
    Elasticity.applyMatrix Elasticity.sphericalProjector (∑ r ∈ s, f r) =
      ∑ r ∈ s, Elasticity.applyMatrix Elasticity.sphericalProjector (f r) := by
  ext i j
  simp only [Elasticity.applyMatrix_sphericalProjector, Matrix.trace_sum, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]

private lemma devPart_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℝ) :
    Elasticity.deviatoric (∑ r ∈ s, f r) = ∑ r ∈ s, Elasticity.deviatoric (f r) := by
  simp only [Elasticity.deviatoric_def, ← Elasticity.applyMatrix_sphericalProjector, sphPart_sum,
    Finset.sum_sub_distrib]

private lemma devPart_add_sphPart {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Elasticity.deviatoric A + Elasticity.applyMatrix Elasticity.sphericalProjector A = A := by
  rw [Elasticity.deviatoric_def, Elasticity.applyMatrix_sphericalProjector, sub_add_cancel]

private lemma frobInner_devPart_sphPart {d : ℕ} (hd : d ≠ 0) (τ ω : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (Elasticity.deviatoric τ)
      (Elasticity.applyMatrix Elasticity.sphericalProjector ω) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  rw [Elasticity.applyMatrix_sphericalProjector, Matrix.frobInner_smul_right,
    Matrix.frobInner_smul_right, Matrix.frobInner_def, Matrix.transpose_one, Matrix.mul_one,
    Elasticity.trace_deviatoric, mul_zero, mul_zero]

private noncomputable def subcellGram {d : ℕ} (box : Fin d → SubcellSide) (h : ℝ)
    (F : StressDof box → Subcell box → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (StressDof box) (StressDof box) ℝ :=
  Matrix.of fun l m ↦ ∑ q : Subcell box, (h / 2) ^ d * Matrix.frobInner (F l q) (F m q)
private lemma subcellGram_isSymm {d : ℕ} (box : Fin d → SubcellSide) (h : ℝ)
    (F : StressDof box → Subcell box → Matrix (Fin d) (Fin d) ℝ) :
    (subcellGram box h F).IsSymm := by
  ext l m; simp only [Matrix.transpose_apply, subcellGram, Matrix.of_apply]
  exact Finset.sum_congr rfl fun q _ ↦ congrArg _ (Matrix.frobInner_comm _ _)
private lemma subcellGram_mulVec_apply {d : ℕ} (box : Fin d → SubcellSide) (h : ℝ)
    (F : StressDof box → Subcell box → Matrix (Fin d) (Fin d) ℝ)
    (τ : StressDof box → ℝ) (l : StressDof box) :
    (subcellGram box h F *ᵥ τ) l = ∑ q : Subcell box,
      (h / 2) ^ d * Matrix.frobInner (F l q) (∑ m : StressDof box, τ m • F m q) := by
  simp only [mulVec, dotProduct, subcellGram, Matrix.of_apply, frobInner_sum_right,
    Matrix.frobInner_smul_right, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
private lemma dotProduct_subcellGram_mulVec {d : ℕ} (box : Fin d → SubcellSide) (h : ℝ)
    (F : StressDof box → Subcell box → Matrix (Fin d) (Fin d) ℝ)
    (τ₁ τ₂ : StressDof box → ℝ) :
    τ₁ ⬝ᵥ (subcellGram box h F *ᵥ τ₂) = ∑ q : Subcell box, (h / 2) ^ d *
      Matrix.frobInner (∑ l : StressDof box, τ₁ l • F l q)
        (∑ m : StressDof box, τ₂ m • F m q) := by
  simp_rw [dotProduct, subcellGram_mulVec_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp_rw [frobInner_sum_left, Matrix.frobInner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring
private lemma subcellGram_posSemidef {d : ℕ} (box : Fin d → SubcellSide) {h : ℝ} (hh : 0 ≤ h)
    (F : StressDof box → Subcell box → Matrix (Fin d) (Fin d) ℝ) :
    (subcellGram box h F).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (subcellGram_isSymm box h F)) fun τ ↦ ?_
  simp only [star_trivial, dotProduct_subcellGram_mulVec]
  exact Finset.sum_nonneg fun q _ ↦
    mul_nonneg (by positivity) (Matrix.frobInner_self_nonneg _)
private lemma evalStress_sum_skewDof {d : ℕ} (box : Fin d → SubcellSide)
    (η : SkewPair d → ℝ) (q : Subcell box) :
    evalStress box (∑ p : SkewPair d, η p • skewDof box p) q =
      ∑ p : SkewPair d, η p • skewBasisMat p := by
  rw [evalStress_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [evalStress_smul, evalStress_skewDof]
private lemma devPart_evalStress_eq {d : ℕ} (box : Fin d → SubcellSide)
    (τ : StressDof box → ℝ) (q : Subcell box) :
    (∑ l : StressDof box, τ l • Elasticity.deviatoric (stressBasisMat l q)) =
      Elasticity.deviatoric (evalStress box τ q) := by
  rw [evalStress_def, devPart_sum]
  exact Finset.sum_congr rfl fun l _ ↦ (Elasticity.deviatoric_smul _ _).symm
private lemma sphPart_evalStress_eq {d : ℕ} (box : Fin d → SubcellSide)
    (τ : StressDof box → ℝ) (q : Subcell box) :
    (∑ l : StressDof box,
        τ l • Elasticity.applyMatrix Elasticity.sphericalProjector (stressBasisMat l q)) =
      Elasticity.applyMatrix Elasticity.sphericalProjector (evalStress box τ q) := by
  rw [evalStress_def, sphPart_sum]
  exact Finset.sum_congr rfl fun l _ ↦ (Elasticity.applyMatrix_smul_right _ _ _).symm

/-- Volume `|D_a|` of a reference interaction region of mesh width `h`. -/
noncomputable def boxVol (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) : ℝ :=
  (Fintype.card (Subcell box) : ℝ) * (h / 2) ^ d
/-- Definitional expansion of `boxVol`. -/
theorem boxVol_def (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxVol d h box = (Fintype.card (Subcell box) : ℝ) * (h / 2) ^ d := rfl
/-- Strict positivity of `boxVol d h box` when `0 < h`. -/
theorem boxVol_pos {d : ℕ} {h : ℝ} (hh : 0 < h) (box : Fin d → SubcellSide) :
    0 < boxVol d h box := by
  rw [boxVol_def]
  have hcard : (0 : ℝ) < Fintype.card (Subcell box) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (nonempty_subcell box)
  exact mul_pos hcard (by positivity)

/-- Local stress `L²` mass matrix `M_{L²,a}` on a reference box of mesh width `h`. -/
noncomputable def boxML2 (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    Matrix (StressDof box) (StressDof box) ℝ :=
  Matrix.of fun l m ↦ ∑ q : Subcell box, (h / 2) ^ d *
    Matrix.frobInner (stressBasisMat l q) (stressBasisMat m q)
/-- Definitional expansion of `boxML2`. -/
theorem boxML2_def (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxML2 d h box = Matrix.of fun l m ↦ ∑ q : Subcell box, (h / 2) ^ d *
      Matrix.frobInner (stressBasisMat l q) (stressBasisMat m q) := rfl

/-- Diagonal entry formula for `boxML2`. -/
theorem boxML2_apply (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) (l m : StressDof box) :
    boxML2 d h box l m = if l = m then ((box l.1.1).card : ℝ) * (h / 2) ^ d else 0 := by
  rw [boxML2_def, Matrix.of_apply]; simp_rw [frobInner_stressBasisMat]
  by_cases hlm : l = m
  · subst hlm; simp only [↓reduceIte, true_and]
    let S : Finset (Subcell box) :=
      Finset.univ.filter fun q : Subcell box ↦ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j
    have hsum : (∑ q : Subcell box, (h / 2) ^ d *
        (if ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then 1 else 0)) =
        (S.card : ℝ) * (h / 2) ^ d := by
      have h1 : ∀ q : Subcell box, (h / 2) ^ d *
          (if ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then 1 else 0) =
          if ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then (h / 2) ^ d else 0 := fun q ↦ by
        split_ifs <;> ring
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    have hcard : S.card = (box l.1.1).card := by
      rw [SubcellSide.card_eq_card_toFinset]
      refine Finset.card_bij (fun q _ ↦ q.1 l.1.1) (fun q _ ↦ q.2 l.1.1) ?_ ?_
      · intro q₁ hq₁ q₂ hq₂ heq; apply Subtype.ext; funext j
        by_cases hj : j = l.1.1
        · subst hj; exact heq
        · exact ((Finset.mem_filter.mp hq₁).2 j hj).trans
            ((Finset.mem_filter.mp hq₂).2 j hj).symm
      · intro x hx
        refine ⟨l.adjSubcell x hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩,
          l.adjSubcell_self x hx⟩
        simp [StressDof.adjSubcell_def, hj]
    rw [hsum, hcard]
  · simp only [hlm, ↓reduceIte, false_and, mul_zero, Finset.sum_const_zero]

/-- Symmetry of `boxML2`. -/
theorem boxML2_isSymm (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) : (boxML2 d h box).IsSymm :=
  subcellGram_isSymm box h stressBasisMat
/-- Integral bilinear form representation of `boxML2`. -/
theorem dotProduct_boxML2_mulVec (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide)
    (τ₁ τ₂ : StressDof box → ℝ) : τ₁ ⬝ᵥ (boxML2 d h box *ᵥ τ₂) = ∑ q : Subcell box,
      (h / 2) ^ d * Matrix.frobInner (evalStress box τ₁ q) (evalStress box τ₂ q) :=
  dotProduct_subcellGram_mulVec box h stressBasisMat τ₁ τ₂

/-- Diagonal trace identity relating `boxML2` quadratic form to squared `StressDof` entries. -/
theorem evalStress_dof_sq {d : ℕ} (h : ℝ) (box : Fin d → SubcellSide) (τ : StressDof box → ℝ) :
    τ ⬝ᵥ (boxML2 d h box *ᵥ τ) =
      ∑ l : StressDof box, ((box l.1.1).card : ℝ) * (h / 2) ^ d * (τ l) ^ 2 := by
  simp only [dotProduct, mulVec]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single l]
  · rw [boxML2_apply]; simp; ring
  · intro m _ hm; rw [boxML2_apply]; simp [hm.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Lower comparison of `boxML2` quadratic form by `(h / 2)^d ∑_l τ_l^2`. -/
theorem sum_sq_stressDof_le_boxML2 {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (box : Fin d → SubcellSide)
    (τ : StressDof box → ℝ) :
    (h / 2) ^ d * ∑ l : StressDof box, (τ l) ^ 2 ≤ τ ⬝ᵥ (boxML2 d h box *ᵥ τ) := by
  rw [evalStress_dof_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
  have h1 : (1 : ℝ) ≤ (box l.1.1).card := by exact_mod_cast (box l.1.1).one_le_card
  nlinarith [mul_nonneg (show 0 ≤ (h / 2) ^ d by positivity) (sq_nonneg (τ l))]

/-- Upper comparison of `boxML2` quadratic form by `2 (h / 2)^d ∑_l τ_l^2`. -/
theorem boxML2_le_two_sum_sq_stressDof {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (box : Fin d → SubcellSide)
    (τ : StressDof box → ℝ) :
    τ ⬝ᵥ (boxML2 d h box *ᵥ τ) ≤ 2 * (h / 2) ^ d * ∑ l : StressDof box, (τ l) ^ 2 := by
  rw [evalStress_dof_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
  have h2 : ((box l.1.1).card : ℝ) ≤ 2 := by exact_mod_cast (box l.1.1).card_le_two
  nlinarith [mul_nonneg (show 0 ≤ (h / 2) ^ d by positivity) (sq_nonneg (τ l))]

/-- Positive definiteness of `boxML2` whenever `0 < h`. -/
theorem boxML2_posDef {d : ℕ} {h : ℝ} (hh : 0 < h) (box : Fin d → SubcellSide) :
    (boxML2 d h box).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (boxML2_isSymm d h box))
    fun τ hτ ↦ ?_
  simp only [star_trivial]
  have hne : ∃ l : StressDof box, τ l ≠ 0 := by
    by_contra hall; push Not at hall; exact hτ (funext hall)
  obtain ⟨l₀, hl₀⟩ := hne
  have hsum_pos : 0 < ∑ l : StressDof box, (τ l) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨l₀, Finset.mem_univ _, sq_pos_of_ne_zero hl₀⟩
  exact (mul_pos (by positivity) hsum_pos).trans_le (sum_sq_stressDof_le_boxML2 hh.le box τ)

/-- Local deviatoric compliance mass matrix `M_{dev,a}` on a reference box. -/
noncomputable def boxMDev (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    Matrix (StressDof box) (StressDof box) ℝ :=
  Matrix.of fun l m ↦ ∑ q : Subcell box, (h / 2) ^ d *
    Matrix.frobInner (Elasticity.deviatoric (stressBasisMat l q))
      (Elasticity.deviatoric (stressBasisMat m q))
/-- Definitional expansion of `boxMDev`. -/
theorem boxMDev_def (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxMDev d h box = Matrix.of fun l m ↦ ∑ q : Subcell box, (h / 2) ^ d *
      Matrix.frobInner (Elasticity.deviatoric (stressBasisMat l q))
        (Elasticity.deviatoric (stressBasisMat m q)) := rfl
/-- Symmetry of `boxMDev`. -/
theorem boxMDev_isSymm (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) : (boxMDev d h box).IsSymm :=
  subcellGram_isSymm box h (fun l q ↦ Elasticity.deviatoric (stressBasisMat l q))
/-- Integral bilinear form representation of `boxMDev`. -/
theorem dotProduct_boxMDev_mulVec (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide)
    (τ₁ τ₂ : StressDof box → ℝ) : τ₁ ⬝ᵥ (boxMDev d h box *ᵥ τ₂) = ∑ q : Subcell box,
      (h / 2) ^ d * Matrix.frobInner (Elasticity.deviatoric (evalStress box τ₁ q))
        (Elasticity.deviatoric (evalStress box τ₂ q)) := by
  change τ₁ ⬝ᵥ (subcellGram box h (fun l q ↦ Elasticity.deviatoric (stressBasisMat l q)) *ᵥ
    τ₂) = _
  rw [dotProduct_subcellGram_mulVec]
  simp_rw [devPart_evalStress_eq]
/-- Positive semidefiniteness of `boxMDev` for `0 ≤ h`. -/
theorem boxMDev_posSemidef {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (box : Fin d → SubcellSide) :
    (boxMDev d h box).PosSemidef :=
  subcellGram_posSemidef box hh (fun l q ↦ Elasticity.deviatoric (stressBasisMat l q))

/-- Local spherical compliance mass matrix `M_{sph,a}` on a reference box. -/
noncomputable def boxMSph (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    Matrix (StressDof box) (StressDof box) ℝ :=
  Matrix.of fun l m ↦ ∑ q : Subcell box, (h / 2) ^ d *
    Matrix.frobInner (Elasticity.applyMatrix Elasticity.sphericalProjector (stressBasisMat l q))
      (Elasticity.applyMatrix Elasticity.sphericalProjector (stressBasisMat m q))
/-- Definitional expansion of `boxMSph`. -/
theorem boxMSph_def (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxMSph d h box = Matrix.of fun l m ↦ ∑ q : Subcell box, (h / 2) ^ d *
      Matrix.frobInner (Elasticity.applyMatrix Elasticity.sphericalProjector (stressBasisMat l q))
        (Elasticity.applyMatrix Elasticity.sphericalProjector (stressBasisMat m q)) := rfl
/-- Symmetry of `boxMSph`. -/
theorem boxMSph_isSymm (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) : (boxMSph d h box).IsSymm :=
  subcellGram_isSymm box h
    (fun l q ↦ Elasticity.applyMatrix Elasticity.sphericalProjector (stressBasisMat l q))
/-- Integral bilinear form representation of `boxMSph`. -/
theorem dotProduct_boxMSph_mulVec (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide)
    (τ₁ τ₂ : StressDof box → ℝ) : τ₁ ⬝ᵥ (boxMSph d h box *ᵥ τ₂) = ∑ q : Subcell box,
      (h / 2) ^ d * Matrix.frobInner
        (Elasticity.applyMatrix Elasticity.sphericalProjector (evalStress box τ₁ q))
        (Elasticity.applyMatrix Elasticity.sphericalProjector (evalStress box τ₂ q)) := by
  change τ₁ ⬝ᵥ (subcellGram box h (fun l q ↦
    Elasticity.applyMatrix Elasticity.sphericalProjector (stressBasisMat l q)) *ᵥ τ₂) = _
  rw [dotProduct_subcellGram_mulVec]
  simp_rw [sphPart_evalStress_eq]
/-- Positive semidefiniteness of `boxMSph` for `0 ≤ h`. -/
theorem boxMSph_posSemidef {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (box : Fin d → SubcellSide) :
    (boxMSph d h box).PosSemidef :=
  subcellGram_posSemidef box hh
    (fun l q ↦ Elasticity.applyMatrix Elasticity.sphericalProjector (stressBasisMat l q))

/-- Orthogonal decomposition `boxML2 = boxMDev + boxMSph` for `d ≠ 0`. -/
theorem boxML2_eq_boxMDev_add_boxMSph {d : ℕ} (hd : d ≠ 0) (h : ℝ) (box : Fin d → SubcellSide) :
    boxML2 d h box = boxMDev d h box + boxMSph d h box := by
  ext l m
  simp only [boxML2_def, boxMDev_def, boxMSph_def, Matrix.add_apply, Matrix.of_apply,
    ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg ((h / 2) ^ d * ·) ?_
  nth_rw 1 [← devPart_add_sphPart (stressBasisMat l q), ← devPart_add_sphPart (stressBasisMat m q)]
  rw [Matrix.frobInner_add_left, Matrix.frobInner_add_right, Matrix.frobInner_add_right,
    frobInner_devPart_sphPart hd,
    Matrix.frobInner_comm (Elasticity.applyMatrix Elasticity.sphericalProjector _),
    frobInner_devPart_sphPart hd]; ring

/-- Local stress-displacement divergence coupling matrix `B_a` on a reference box. -/
noncomputable def boxB (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    Matrix (Subcell box × Fin d) (StressDof box) ℝ :=
  Matrix.of fun qi l ↦ (h / 2) ^ (d - 1) *
    (if qi.2 = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → qi.1.1 j = l.1.2.1 j then
      (if qi.1.1 l.1.1 = 0 then 1 else -1) else 0)
/-- Definitional expansion of `boxB`. -/
theorem boxB_def (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxB d h box = Matrix.of fun qi l ↦ (h / 2) ^ (d - 1) *
      (if qi.2 = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → qi.1.1 j = l.1.2.1 j then
        (if qi.1.1 l.1.1 = 0 then 1 else -1) else 0) := rfl

private lemma sum_subcell_at_side {d : ℕ} (box : Fin d → SubcellSide) (l : StressDof box)
    (b : Fin 2) (f : Subcell box → ℝ) :
    (∑ q : Subcell box,
      if (∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j) ∧ q.1 l.1.1 = b then f q else 0) =
      if hb : b ∈ (box l.1.1).toFinset then f (l.adjSubcell b hb) else 0 := by
  by_cases hb : b ∈ (box l.1.1).toFinset
  · simp only [hb, ↓reduceDIte]
    rw [Finset.sum_eq_single (l.adjSubcell b hb)]
    · have ha : (∀ j : Fin d, j ≠ l.1.1 → (l.adjSubcell b hb).1 j = l.1.2.1 j) ∧
          (l.adjSubcell b hb).1 l.1.1 = b :=
        ⟨fun j hj ↦ by simp [StressDof.adjSubcell_def, hj], l.adjSubcell_self b hb⟩
      exact ite_eq_left_iff.mpr (fun hn ↦ absurd ha hn)
    · intro q _ hq; split_ifs with hc
      · exfalso; apply hq; apply Subtype.ext; funext j
        by_cases hj : j = l.1.1
        · subst hj; exact hc.2.trans (l.adjSubcell_self b hb).symm
        · simp [StressDof.adjSubcell_def, hj, hc.1 j hj]
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hb, ↓reduceDIte]
    exact Finset.sum_eq_zero fun q _ ↦ by
      have hn : q.1 l.1.1 ≠ b := fun hqb ↦ hb (hqb ▸ q.2 l.1.1); simp [hn]

/-- Explicit entry formula for `B_aᵀ u_a` on an arbitrary reference box. -/
theorem boxB_transpose_mulVec_apply (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide)
    (u : Subcell box × Fin d → ℝ) (l : StressDof box) :
    ((boxB d h box)ᵀ *ᵥ u) l =
      (h / 2) ^ (d - 1) *
        ((if h0 : (0 : Fin 2) ∈ (box l.1.1).toFinset then
            u (l.adjSubcell 0 h0, l.1.2.2) else 0) -
         (if h1 : (1 : Fin 2) ∈ (box l.1.1).toFinset then
            u (l.adjSubcell 1 h1, l.1.2.2) else 0)) := by
  simp only [mulVec, dotProduct, Matrix.transpose_apply, boxB_def, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  have hcol : ∀ q : Subcell box, (∑ i' : Fin d, (h / 2) ^ (d - 1) *
      (if i' = l.1.2.2 ∧ ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then
        (if q.1 l.1.1 = 0 then 1 else -1) else 0) * u (q, i')) =
      (h / 2) ^ (d - 1) * (if ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then
        (if q.1 l.1.1 = 0 then u (q, l.1.2.2) else -u (q, l.1.2.2)) else 0) := fun q ↦ by
    rw [Finset.sum_eq_single l.1.2.2]
    · by_cases hq : ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j
      · by_cases hb : q.1 l.1.1 = 0 <;> simp [hb]
      · simp [hq]
    · intro i' _ hi'; simp [hi']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsplit : ∀ q : Subcell box,
      (if ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j then
        (if q.1 l.1.1 = 0 then u (q, l.1.2.2) else -u (q, l.1.2.2)) else 0) =
      (if (∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j) ∧ q.1 l.1.1 = 0 then
        u (q, l.1.2.2) else 0) -
      (if (∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j) ∧ q.1 l.1.1 = 1 then
        u (q, l.1.2.2) else 0) := fun q ↦ by
    by_cases hq : ∀ j : Fin d, j ≠ l.1.1 → q.1 j = l.1.2.1 j
    · by_cases hq0 : q.1 l.1.1 = 0
      · have hne1 : q.1 l.1.1 ≠ 1 := fun h ↦ absurd (hq0.symm.trans h) (by decide)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hq hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hq0 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hq, hq0⟩ hn),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp.2 hne1), sub_zero]
      · have hq1 : q.1 l.1.1 = 1 := Fin.ext (by
          have := (q.1 l.1.1).isLt; have := Fin.val_ne_of_ne hq0; omega)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hq hn),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hq0),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp.2 hq0),
          ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hq, hq1⟩ hn), zero_sub]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hq),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp.1 hq),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp.1 hq), sub_self]
  simp_rw [hcol, ← Finset.mul_sum, hsplit, Finset.sum_sub_distrib,
    sum_subcell_at_side box l 0 (fun q ↦ u (q, l.1.2.2)),
    sum_subcell_at_side box l 1 (fun q ↦ u (q, l.1.2.2))]

/-- Explicit `(h² / 4) (u(q_-, i) - u(q_+, i))` entry formula for `B_aᵀ u_a` on the 3D interior
interaction region across all coordinate directions. -/
theorem boxB_transpose_mulVec_interior3D (h : ℝ)
    (u : Subcell RefPatchType3D.interior.box × Fin 3 → ℝ)
    (l : StressDof RefPatchType3D.interior.box) :
    let qMinus : Subcell RefPatchType3D.interior.box :=
      l.adjSubcell 0 (RefPatchType3D.interior_mem_box l.1.1 0)
    let qPlus : Subcell RefPatchType3D.interior.box :=
      l.adjSubcell 1 (RefPatchType3D.interior_mem_box l.1.1 1)
    ((boxB 3 h RefPatchType3D.interior.box)ᵀ *ᵥ u) l =
      h ^ 2 / 4 * (u (qMinus, l.1.2.2) - u (qPlus, l.1.2.2)) := by
  intro qMinus qPlus; rw [boxB_transpose_mulVec_apply]
  simp only [RefPatchType3D.interior_mem_box, ↓reduceDIte, show (3 - 1 : ℕ) = 2 from rfl]
  rw [div_pow]; ring

/-- Local stress-rotation coupling matrix `C_a` indexed by `SkewPair d`. -/
noncomputable def boxC (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    Matrix (SkewPair d) (StressDof box) ℝ :=
  Matrix.of fun p l ↦ ∑ q : Subcell box, (h / 2) ^ d *
    Matrix.frobInner (stressBasisMat l q) (skewBasisMat p)
/-- Definitional expansion of `boxC`. -/
theorem boxC_def (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxC d h box = Matrix.of fun p l ↦ ∑ q : Subcell box, (h / 2) ^ d *
      Matrix.frobInner (stressBasisMat l q) (skewBasisMat p) := rfl

/-- Evaluation of `boxC d h box *ᵥ τ` via subcell skew pairings of `evalStress`. -/
theorem boxC_mulVec_apply (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide)
    (τ : StressDof box → ℝ) (p : SkewPair d) :
    (boxC d h box *ᵥ τ) p = ∑ q : Subcell box,
      (h / 2) ^ d * Matrix.frobInner (evalStress box τ q) (skewBasisMat p) := by
  simp only [mulVec, dotProduct, boxC_def, Matrix.of_apply, evalStress_def, frobInner_sum_left,
    Matrix.frobInner_smul_left, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Explicit 3D rotation coupling matrix `C_a` in the `as3` coordinates. -/
noncomputable def boxC3D (h : ℝ) (box : Fin 3 → SubcellSide) :
    Matrix (Fin 3) (StressDof box) ℝ :=
  Matrix.of fun r l ↦ ∑ q : Subcell box, (h / 2) ^ 3 * as3 (stressBasisMat l q) r
/-- Definitional expansion of `boxC3D`. -/
theorem boxC3D_def (h : ℝ) (box : Fin 3 → SubcellSide) :
    boxC3D h box = Matrix.of fun r l ↦ ∑ q : Subcell box, (h / 2) ^ 3 *
      as3 (stressBasisMat l q) r := rfl

/-- Exact signed row-permutation relation between `boxC3D` and `boxC 3`. -/
theorem boxC3D_eq_sign_boxC (h : ℝ) (box : Fin 3 → SubcellSide) (r : Fin 3) (l : StressDof box) :
    boxC3D h box r l = (if r = 1 then (-1 : ℝ) else 1) *
      boxC 3 h box (equivFin3SkewPair r) l := by
  rw [boxC3D_def, boxC_def, Matrix.of_apply, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [frobInner_skewBasisMat]; fin_cases r
  · simp
  · simp; ring
  · simp

/-- Local rotation `L²` mass matrix `M_{Γ,a}` on a reference box. -/
noncomputable def boxMΓ (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    Matrix (SkewPair d) (SkewPair d) ℝ :=
  Matrix.of fun p₁ p₂ ↦ ∑ _q : Subcell box, (h / 2) ^ d *
    Matrix.frobInner (skewBasisMat p₁) (skewBasisMat p₂)
/-- Definitional expansion of `boxMΓ`. -/
theorem boxMΓ_def (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxMΓ d h box = Matrix.of fun p₁ p₂ ↦ ∑ _q : Subcell box, (h / 2) ^ d *
      Matrix.frobInner (skewBasisMat p₁) (skewBasisMat p₂) := rfl

/-- Exact scalar-identity representation `boxMΓ = (2 * boxVol) • 1`. -/
theorem boxMΓ_eq_smul_one (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxMΓ d h box = (2 * boxVol d h box) • (1 : Matrix (SkewPair d) (SkewPair d) ℝ) := by
  ext p₁ p₂
  simp only [boxMΓ_def, Matrix.of_apply, frobInner_skewBasisMat_eq_ite, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, boxVol_def]
  by_cases hp : p₁ = p₂
  · simp [hp]; ring
  · simp [hp]

/-- Positive definiteness of `boxMΓ` whenever `0 < h`. -/
theorem boxMΓ_posDef {d : ℕ} {h : ℝ} (hh : 0 < h) (box : Fin d → SubcellSide) :
    (boxMΓ d h box).PosDef := by
  rw [boxMΓ_eq_smul_one]; exact PosDef.one.smul (mul_pos zero_lt_two (boxVol_pos hh box))

/-- Riesz representation identity `(boxC)ᵀ η = boxML2 (∑ p, η_p skewDof p)`. -/
theorem boxC_transpose_eq_boxML2_mulVec_skewDof (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide)
    (η : SkewPair d → ℝ) :
    (boxC d h box)ᵀ *ᵥ η = boxML2 d h box *ᵥ (∑ p : SkewPair d, η p • skewDof box p) := by
  ext l; change ((boxC d h box)ᵀ *ᵥ η) l = (subcellGram box h stressBasisMat *ᵥ _) l
  rw [subcellGram_mulVec_apply]
  simp_rw [← evalStress_def, evalStress_sum_skewDof, frobInner_sum_right,
    Matrix.frobInner_smul_right, Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [mulVec, dotProduct, Matrix.transpose_apply, boxC_def, Matrix.of_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Exact local rotation Schur identity `C_a M_{L²,a}⁻¹ C_aᵀ = M_{Γ,a}`. -/
theorem boxC_mul_inv_boxML2_mul_transpose {d : ℕ} {h : ℝ} (hh : 0 < h)
    (box : Fin d → SubcellSide) :
    boxC d h box * (boxML2 d h box)⁻¹ * (boxC d h box)ᵀ = boxMΓ d h box := by
  have hML2 := boxML2_posDef hh box
  have hinv : (boxML2 d h box)⁻¹ * boxML2 d h box = 1 :=
    Matrix.nonsing_inv_mul _ ((boxML2 d h box).isUnit_iff_isUnit_det.mp hML2.isUnit)
  have hvec : ∀ η : SkewPair d → ℝ,
      (boxC d h box * (boxML2 d h box)⁻¹ * (boxC d h box)ᵀ) *ᵥ η = boxMΓ d h box *ᵥ η := fun η ↦ by
    have h1 : (boxC d h box * (boxML2 d h box)⁻¹ * (boxC d h box)ᵀ) *ᵥ η =
        boxC d h box *ᵥ (∑ p : SkewPair d, η p • skewDof box p) := by
      rw [← Matrix.mulVec_mulVec η (boxC d h box * (boxML2 d h box)⁻¹) (boxC d h box)ᵀ,
        ← Matrix.mulVec_mulVec ((boxC d h box)ᵀ *ᵥ η) (boxC d h box) (boxML2 d h box)⁻¹,
        boxC_transpose_eq_boxML2_mulVec_skewDof,
        Matrix.mulVec_mulVec _ (boxML2 d h box)⁻¹ (boxML2 d h box), hinv, one_mulVec]
    rw [h1]
    ext p₁; rw [boxC_mulVec_apply]
    simp only [evalStress_sum_skewDof, frobInner_sum_left, Matrix.frobInner_smul_left]
    have hcomm : ∑ p : SkewPair d, η p * Matrix.frobInner (skewBasisMat p) (skewBasisMat p₁) =
        ∑ p : SkewPair d, η p * Matrix.frobInner (skewBasisMat p₁) (skewBasisMat p) :=
      Finset.sum_congr rfl fun p _ ↦ congrArg (η p * ·) (Matrix.frobInner_comm _ _)
    simp_rw [hcomm, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mulVec, dotProduct, boxMΓ_def, Matrix.of_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  ext p₁ p₂; simpa [Matrix.mulVec_single] using congrFun (hvec (Pi.single p₂ 1)) p₁

/-- Injectivity of `boxCᵀ *ᵥ ·` (full row rank of `boxC`) for all `d`, `0 < h`, and `box`. -/
theorem boxC_transpose_mulVec_injective {d : ℕ} {h : ℝ} (hh : 0 < h)
    (box : Fin d → SubcellSide) : Function.Injective (boxC d h box)ᵀ.mulVec := by
  intro η₁ η₂ hη
  have hsub : (boxC d h box)ᵀ *ᵥ (η₁ - η₂) = 0 := by rw [mulVec_sub, hη, sub_self]
  have hq : (η₁ - η₂) ⬝ᵥ (boxMΓ d h box *ᵥ (η₁ - η₂)) = 0 := by
    rw [← boxC_mul_inv_boxML2_mul_transpose hh box, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, hsub, mulVec_zero, mulVec_zero, dotProduct_zero]
  by_contra hne
  have hpos := (boxMΓ_posDef hh box).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  simp only [star_trivial] at hpos; linarith

/-- Full row rank of `boxC` (`Matrix.HasFullRowRank`) for all `d`, `0 < h`, and `box`. -/
theorem boxC_hasFullRowRank {d : ℕ} {h : ℝ} (hh : 0 < h) (box : Fin d → SubcellSide) :
    (boxC d h box).HasFullRowRank :=
  Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr
    (boxC_transpose_mulVec_injective hh box)

/-- Injectivity of `boxC3Dᵀ *ᵥ ·` (full row rank of `boxC3D`) for all `0 < h` and `box`. -/
theorem boxC3D_transpose_mulVec_injective {h : ℝ} (hh : 0 < h) (box : Fin 3 → SubcellSide) :
    Function.Injective (boxC3D h box)ᵀ.mulVec := by
  intro η₁ η₂ hη
  have hsub : (boxC3D h box)ᵀ *ᵥ (η₁ - η₂) = 0 := by rw [mulVec_sub, hη, sub_self]
  let η' : SkewPair 3 → ℝ := fun p ↦
    (if equivFin3SkewPair.symm p = 1 then (-1 : ℝ) else 1) *
      (η₁ - η₂) (equivFin3SkewPair.symm p)
  have hη' : (boxC 3 h box)ᵀ *ᵥ η' = 0 := by
    ext l; simp only [mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    rw [Fintype.sum_equiv equivFin3SkewPair.symm _ (fun r ↦ boxC3D h box r l * (η₁ - η₂) r)
      fun p ↦ by simp only [η', boxC3D_eq_sign_boxC, Equiv.apply_symm_apply]; ring]
    simpa [mulVec, dotProduct] using congrFun hsub l
  have hzero : η' = 0 := boxC_transpose_mulVec_injective hh box (hη'.trans (mulVec_zero _).symm)
  funext r; have hr := congrFun hzero (equivFin3SkewPair r)
  simp only [η', Equiv.symm_apply_apply, Pi.zero_apply, mul_eq_zero] at hr
  have hs : (if r = 1 then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  exact sub_eq_zero.mp (hr.resolve_left hs)

/-- Full row rank of `boxC` for all `d`, `0 < h`, and `box`. -/
theorem rank_boxC {d : ℕ} {h : ℝ} (hh : 0 < h) (box : Fin d → SubcellSide) :
    (boxC d h box).rank = Fintype.card (SkewPair d) := by
  rw [← Matrix.rank_transpose, Matrix.rank,
    LinearMap.finrank_range_of_inj (boxC_transpose_mulVec_injective hh box), Module.finrank_pi]
/-- Full row rank `3` of `boxC3D` across all four 3D reference patch types. -/
theorem rank_boxC3D (t : RefPatchType3D) {h : ℝ} (hh : 0 < h) : (boxC3D h t.box).rank = 3 := by
  rw [← Matrix.rank_transpose, Matrix.rank,
    LinearMap.finrank_range_of_inj (boxC3D_transpose_mulVec_injective hh t.box), Module.finrank_pi,
    Fintype.card_fin]
/-- Full row rank `1` of `boxC 2` across all three 2D reference patch types. -/
theorem rank_boxC2D (t : RefPatchType2D) {h : ℝ} (hh : 0 < h) : (boxC 2 h t.box).rank = 1 := by
  rw [rank_boxC hh t.box, card_skewPair_two]

end LocalMatrices

/-! ### 4. Spherical Mode, Deviator Kernel, Scaling, and Coercivity -/

section SphericalModeAndCoercivity

/-- Normalized spherical stress mode `J_a = (1 / √(d |D_a|)) I_a` on a reference box. -/
noncomputable def unitSphericalMode (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    StressDof box → ℝ :=
  (1 / Real.sqrt ((d : ℝ) * boxVol d h box)) • identityStressDof box
/-- Definitional expansion of `unitSphericalMode`. -/
theorem unitSphericalMode_def (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    unitSphericalMode d h box =
      (1 / Real.sqrt ((d : ℝ) * boxVol d h box)) • identityStressDof box := rfl

/-- Unit `boxML2`-norm property `J_a ⬝ᵥ (M_{L²,a} J_a) = 1` for `d ≠ 0` and `0 < h`. -/
theorem unitSphericalMode_boxML2_norm {d : ℕ} (hd : d ≠ 0) {h : ℝ} (hh : 0 < h)
    (box : Fin d → SubcellSide) :
    unitSphericalMode d h box ⬝ᵥ (boxML2 d h box *ᵥ unitSphericalMode d h box) = 1 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hden : 0 < (d : ℝ) * boxVol d h box := mul_pos hdpos (boxVol_pos hh box)
  have hid : identityStressDof box ⬝ᵥ (boxML2 d h box *ᵥ identityStressDof box) =
      (d : ℝ) * boxVol d h box := by
    rw [dotProduct_boxML2_mulVec]
    simp_rw [evalStress_identityStressDof, Matrix.frobInner_def, Matrix.transpose_one,
      Matrix.mul_one, Matrix.trace_one, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, boxVol_def]
    ring
  rw [unitSphericalMode_def, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, hid, one_div]; field_simp [hden.ne']; rw [Real.sq_sqrt hden.le]

/-- Weak symmetry of the spherical mode: `boxC *ᵥ unitSphericalMode = 0`. -/
theorem boxC_mulVec_unitSphericalMode (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxC d h box *ᵥ unitSphericalMode d h box = 0 := by
  ext p; rw [boxC_mulVec_apply, unitSphericalMode_def]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [evalStress_smul, evalStress_identityStressDof, Matrix.frobInner_smul_left,
    frobInner_skewBasisMat]
  have hne : p.1.1 ≠ p.1.2 := p.2.ne; simp [hne, hne.symm]

/-- Weak symmetry of the 3D spherical mode in `as3` coordinates: `boxC3D *ᵥ J = 0`. -/
theorem boxC3D_mulVec_unitSphericalMode (h : ℝ) (box : Fin 3 → SubcellSide) :
    boxC3D h box *ᵥ unitSphericalMode 3 h box = 0 := by
  ext r; simp only [mulVec, dotProduct, Pi.zero_apply]
  have hrow : ∀ l : StressDof box, boxC3D h box r l * unitSphericalMode 3 h box l =
      (if r = 1 then (-1 : ℝ) else 1) *
        (boxC 3 h box (equivFin3SkewPair r) l * unitSphericalMode 3 h box l) := fun l ↦ by
    rw [boxC3D_eq_sign_boxC]; ring
  simp_rw [hrow, ← Finset.mul_sum]
  have hz := congrFun (boxC_mulVec_unitSphericalMode 3 h box) (equivFin3SkewPair r)
  simp only [mulVec, dotProduct, Pi.zero_apply] at hz; rw [hz, mul_zero]

/-- Deviatoric annihilation of the spherical mode: `boxMDev *ᵥ J = 0` for `d ≠ 0`. -/
theorem boxMDev_mulVec_unitSphericalMode {d : ℕ} (hd : d ≠ 0) (h : ℝ)
    (box : Fin d → SubcellSide) : boxMDev d h box *ᵥ unitSphericalMode d h box = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  ext l
  change (subcellGram box h (fun l q ↦ Elasticity.deviatoric (stressBasisMat l q)) *ᵥ _) l = 0
  rw [subcellGram_mulVec_apply, unitSphericalMode_def]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [devPart_evalStress_eq, evalStress_smul, evalStress_identityStressDof,
    Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero, Matrix.frobInner_zero_right,
    mul_zero]

/-- Spherical eigen-relation `boxMSph *ᵥ J = boxML2 *ᵥ J` for `d ≠ 0`. -/
theorem boxMSph_mulVec_unitSphericalMode {d : ℕ} (hd : d ≠ 0) (h : ℝ)
    (box : Fin d → SubcellSide) :
    boxMSph d h box *ᵥ unitSphericalMode d h box =
      boxML2 d h box *ᵥ unitSphericalMode d h box := by
  rw [boxML2_eq_boxMDev_add_boxMSph hd, add_mulVec, boxMDev_mulVec_unitSphericalMode hd, zero_add]

/-- Kernel characterization of `boxMDev`: for `d ≠ 0` and `0 < h`, `boxMDev *ᵥ τ = 0` iff `τ` is
a scalar multiple of `unitSphericalMode`. -/
theorem ker_boxMDev_iff {d : ℕ} (hd : d ≠ 0) {h : ℝ} (hh : 0 < h)
    (box : Fin d → SubcellSide) (τ : StressDof box → ℝ) :
    boxMDev d h box *ᵥ τ = 0 ↔ ∃ α : ℝ, τ = α • unitSphericalMode d h box := by
  constructor
  · intro hτ
    have hq0 : τ ⬝ᵥ (boxMDev d h box *ᵥ τ) = 0 := by rw [hτ, dotProduct_zero]
    rw [dotProduct_boxMDev_mulVec] at hq0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
      mul_nonneg (by positivity) (Matrix.frobInner_self_nonneg _)).mp hq0
    have hdev : ∀ q : Subcell box, ∃ c : ℝ,
        evalStress box τ q = c • (1 : Matrix (Fin d) (Fin d) ℝ) := fun q ↦ by
      have hf := (mul_eq_zero.mp (hterm q (Finset.mem_univ q))).resolve_left (by positivity)
      have hdz : Elasticity.deviatoric (evalStress box τ q) = 0 :=
        Matrix.frobInner_self_eq_zero_iff.mp hf
      rw [Elasticity.deviatoric_def, sub_eq_zero, smul_smul] at hdz
      exact ⟨_, hdz⟩
    let k0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    let c : Subcell box → ℝ := fun q ↦ evalStress box τ q k0 k0
    have hev_c : ∀ q : Subcell box, evalStress box τ q = c q • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      fun q ↦ by
        obtain ⟨cq, hcq⟩ := hdev q
        have hc_eq : c q = cq := by
          simp only [c, hcq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        rwa [hc_eq]
    have hadj : ∀ (q₁ q₂ : Subcell box) (k : Fin d),
        (∀ j : Fin d, j ≠ k → q₁.1 j = q₂.1 j) → c q₁ = c q₂ := fun q₁ q₂ k hagree ↦ by
      have hdof : dofOfSubcell q₁ k k = dofOfSubcell q₂ k k := Subtype.ext <|
        Prod.ext rfl (Prod.ext (funext fun j ↦ by by_cases hj : j = k <;> simp [hj, hagree]) rfl)
      have h1 : c q₁ = evalStress box τ q₁ k k := by rw [hev_c q₁]; simp
      have h2 : c q₂ = evalStress box τ q₂ k k := by rw [hev_c q₂]; simp
      rw [h1, h2, evalStress_apply, evalStress_apply, hdof]
    obtain ⟨q₀⟩ := nonempty_subcell box
    have hconst : ∀ q : Subcell box, c q = c q₀ := fun q ↦ by
      let interp (m : ℕ) : Subcell box := ⟨fun j ↦ if j.val < m then q.1 j else q₀.1 j,
        fun j ↦ by by_cases hjm : j.val < m <;> simp [hjm, q.2 j, q₀.2 j]⟩
      have hind : ∀ m : ℕ, m ≤ d → c (interp m) = c q₀ := fun m ↦ by
        induction m with
        | zero => intro _; simp [interp]
        | succ m ih =>
          intro hm
          have hstep := hadj (interp m) (interp (m + 1)) ⟨m, hm⟩ fun j hj ↦ by
            have hjval : j.val ≠ m := fun heq ↦ hj (Fin.ext heq)
            have hlt : j.val < m + 1 ↔ j.val < m := by omega
            simp [interp, hlt]
          exact hstep.symm.trans (ih (Nat.le_of_lt hm))
      have hd_eq : interp d = q := Subtype.ext <| funext fun j ↦ by simp [interp, j.isLt]
      rw [← hd_eq]; exact hind d le_rfl
    have hτ_id : τ = c q₀ • identityStressDof box := by
      apply evalStress_injective box; funext q
      rw [hev_c q, hconst q, evalStress_smul, evalStress_identityStressDof]
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hsq : Real.sqrt ((d : ℝ) * boxVol d h box) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hdpos (boxVol_pos hh box))).ne'
    refine ⟨c q₀ * Real.sqrt ((d : ℝ) * boxVol d h box), ?_⟩
    rw [unitSphericalMode_def, smul_smul, one_div, mul_inv_cancel_right₀ hsq, hτ_id]
  · rintro ⟨α, rfl⟩; rw [mulVec_smul, boxMDev_mulVec_unitSphericalMode hd, smul_zero]

/-- Characterization of `ker(boxC) ∩ ker(boxMDev)` as `span { unitSphericalMode }`. -/
theorem ker_boxC_inter_ker_boxMDev_iff {d : ℕ} (hd : d ≠ 0) {h : ℝ} (hh : 0 < h)
    (box : Fin d → SubcellSide) (τ : StressDof box → ℝ) :
    (boxC d h box *ᵥ τ = 0 ∧ boxMDev d h box *ᵥ τ = 0) ↔
      ∃ α : ℝ, τ = α • unitSphericalMode d h box := by
  constructor
  · rintro ⟨_, hdev⟩; exact (ker_boxMDev_iff hd hh box τ).mp hdev
  · rintro ⟨α, rfl⟩
    exact ⟨by rw [mulVec_smul, boxC_mulVec_unitSphericalMode, smul_zero],
      by rw [mulVec_smul, boxMDev_mulVec_unitSphericalMode hd, smul_zero]⟩

private lemma of_sum_h_scale {α β : Type*} {d : ℕ} (box : Fin d → SubcellSide) (h : ℝ)
    (g : α → β → Subcell box → ℝ) :
    (Matrix.of fun a b ↦ ∑ q : Subcell box, (h / 2) ^ d * g a b q) =
      h ^ d • Matrix.of fun a b ↦ ∑ q : Subcell box, (1 / 2) ^ d * g a b q := by
  ext a b; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show (h / 2) ^ d = h ^ d * (1 / 2) ^ d by rw [← mul_pow]; ring]; ring

/-- Mesh-width scaling of `boxVol`. -/
theorem boxVol_h_scale (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxVol d h box = h ^ d * boxVol d 1 box := by
  rw [boxVol_def, boxVol_def, show (h / 2) ^ d = h ^ d * (1 / 2) ^ d by rw [← mul_pow]; ring]; ring
/-- Mesh-width scaling of `boxML2`. -/
theorem boxML2_h_scale (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxML2 d h box = h ^ d • boxML2 d 1 box := by
  simp only [boxML2_def]; exact of_sum_h_scale box h _
/-- Mesh-width scaling of `boxMDev`. -/
theorem boxMDev_h_scale (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxMDev d h box = h ^ d • boxMDev d 1 box := by
  simp only [boxMDev_def]; exact of_sum_h_scale box h _
/-- Mesh-width scaling of `boxMSph`. -/
theorem boxMSph_h_scale (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxMSph d h box = h ^ d • boxMSph d 1 box := by
  simp only [boxMSph_def]; exact of_sum_h_scale box h _
/-- Mesh-width scaling of `boxB`. -/
theorem boxB_h_scale (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxB d h box = h ^ (d - 1) • boxB d 1 box := by
  ext qi l
  rw [boxB_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, boxB_def, Matrix.of_apply]
  rw [show (h / 2) ^ (d - 1) = h ^ (d - 1) * (1 / 2) ^ (d - 1) by rw [← mul_pow]; ring]; ring
/-- Mesh-width scaling of `boxC`. -/
theorem boxC_h_scale (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxC d h box = h ^ d • boxC d 1 box := by
  simp only [boxC_def]; exact of_sum_h_scale box h _
/-- Mesh-width scaling of `boxC3D`. -/
theorem boxC3D_h_scale (h : ℝ) (box : Fin 3 → SubcellSide) :
    boxC3D h box = h ^ 3 • boxC3D 1 box := by
  simp only [boxC3D_def]; exact of_sum_h_scale box h _
/-- Mesh-width scaling of `boxMΓ`. -/
theorem boxMΓ_h_scale (d : ℕ) (h : ℝ) (box : Fin d → SubcellSide) :
    boxMΓ d h box = h ^ d • boxMΓ d 1 box := by
  simp only [boxMΓ_def]; exact of_sum_h_scale box h _
/-- Mesh-width scaling of `unitSphericalMode` for `0 < h`. -/
theorem unitSphericalMode_h_scale {d : ℕ} {h : ℝ} (hh : 0 < h) (box : Fin d → SubcellSide) :
    unitSphericalMode d h box = (1 / Real.sqrt (h ^ d)) • unitSphericalMode d 1 box := by
  rw [unitSphericalMode_def, unitSphericalMode_def, smul_smul, boxVol_h_scale]; congr 1
  rw [show (d : ℝ) * (h ^ d * boxVol d 1 box) = h ^ d * ((d : ℝ) * boxVol d 1 box) by ring,
    Real.sqrt_mul (by positivity), one_div_mul_one_div]

/-- Local `h = 1` deviatoric coercivity on a fixed reference box `box` via compactness. -/
theorem box_deviatoric_coercivity_one {d : ℕ} (hd : d ≠ 0) (box : Fin d → SubcellSide) :
    ∃ C_dev : ℝ, 1 ≤ C_dev ∧ ∀ τ : StressDof box → ℝ,
      τ ⬝ᵥ (boxML2 d 1 box *ᵥ unitSphericalMode d 1 box) = 0 →
      τ ⬝ᵥ (boxML2 d 1 box *ᵥ τ) ≤ C_dev * (τ ⬝ᵥ (boxMDev d 1 box *ᵥ τ)) := by
  let K : Set (StressDof box → ℝ) :=
    { τ | τ ⬝ᵥ (boxML2 d 1 box *ᵥ unitSphericalMode d 1 box) = 0 }
  by_cases hbot : ∀ τ ∈ K, τ = 0
  · exact ⟨1, le_rfl, fun τ hτ ↦ by rw [hbot τ hτ, zero_dotProduct, zero_dotProduct, mul_zero]⟩
  · push Not at hbot; obtain ⟨τ₀, hτ₀_mem, hτ₀_ne⟩ := hbot
    let S : Set (StressDof box → ℝ) := Metric.sphere (0 : StressDof box → ℝ) 1 ∩ K
    have hK_closed : IsClosed K :=
      isClosed_eq (continuous_id.dotProduct continuous_const) continuous_const
    have hS_compact : IsCompact S :=
      (isCompact_sphere (0 : StressDof box → ℝ) 1).inter_right hK_closed
    have hS_ne : S.Nonempty := ⟨‖τ₀‖⁻¹ • τ₀, by simp [norm_smul, norm_ne_zero_iff.mpr hτ₀_ne], by
      dsimp only [K, Set.mem_ofPred_eq] at hτ₀_mem ⊢
      rw [smul_dotProduct, smul_eq_mul, hτ₀_mem, mul_zero]⟩
    have hcont : ∀ M : Matrix (StressDof box) (StressDof box) ℝ,
        Continuous fun τ : StressDof box → ℝ ↦ τ ⬝ᵥ (M *ᵥ τ) :=
      fun M ↦ continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨τ_min, hτ_min_mem, hmin⟩ :=
      hS_compact.exists_isMinOn hS_ne (hcont (boxMDev d 1 box)).continuousOn
    obtain ⟨τ_max, _, hmax⟩ :=
      hS_compact.exists_isMaxOn hS_ne (hcont (boxML2 d 1 box)).continuousOn
    have hdev := boxMDev_posSemidef zero_le_one box
    have hm_pos : 0 < τ_min ⬝ᵥ (boxMDev d 1 box *ᵥ τ_min) := by
      have hτ_ne : τ_min ≠ 0 := fun h0 ↦ by simp [S, h0] at hτ_min_mem
      refine lt_of_le_of_ne (by simpa only [star_trivial] using hdev.dotProduct_mulVec_nonneg τ_min)
        fun heq ↦ hτ_ne ?_
      obtain ⟨α, hαeq⟩ := (ker_boxMDev_iff hd one_pos box τ_min).mp
        (hdev.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using heq.symm))
      have hα0 : α = 0 := by
        have hdot : (α • unitSphericalMode d 1 box) ⬝ᵥ
            (boxML2 d 1 box *ᵥ unitSphericalMode d 1 box) = 0 := by
          rw [← hαeq]; exact hτ_min_mem.2
        rwa [smul_dotProduct, smul_eq_mul,
          unitSphericalMode_boxML2_norm hd one_pos box, mul_one] at hdot
      rw [hαeq, hα0, zero_smul]
    set m := τ_min ⬝ᵥ (boxMDev d 1 box *ᵥ τ_min)
    set M := τ_max ⬝ᵥ (boxML2 d 1 box *ᵥ τ_max)
    have hM_nn : 0 ≤ M := by
      simpa only [star_trivial] using
        (boxML2_posDef one_pos box).posSemidef.dotProduct_mulVec_nonneg τ_max
    refine ⟨max 1 (M / m), le_max_left 1 (M / m), fun τ hτ ↦ ?_⟩
    by_cases h0 : τ = 0
    · rw [h0, zero_dotProduct, zero_dotProduct, mul_zero]
    · have hu_mem : ‖τ‖⁻¹ • τ ∈ S := ⟨by simp [norm_smul, norm_ne_zero_iff.mpr h0], by
        dsimp only [K, Set.mem_ofPred_eq]; rw [smul_dotProduct, smul_eq_mul, hτ, mul_zero]⟩
      have h3 : (‖τ‖⁻¹ • τ) ⬝ᵥ (boxML2 d 1 box *ᵥ (‖τ‖⁻¹ • τ)) ≤
          max 1 (M / m) * ((‖τ‖⁻¹ • τ) ⬝ᵥ (boxMDev d 1 box *ᵥ (‖τ‖⁻¹ • τ))) := calc
        (‖τ‖⁻¹ • τ) ⬝ᵥ (boxML2 d 1 box *ᵥ (‖τ‖⁻¹ • τ)) ≤ M := hmax hu_mem
        _ = (M / m) * m := (div_mul_cancel₀ M hm_pos.ne').symm
        _ ≤ max 1 (M / m) * ((‖τ‖⁻¹ • τ) ⬝ᵥ (boxMDev d 1 box *ᵥ (‖τ‖⁻¹ • τ))) :=
            mul_le_mul (le_max_right 1 (M / m)) (hmin hu_mem) hm_pos.le
              (le_trans (div_nonneg hM_nn hm_pos.le) (le_max_right 1 (M / m)))
      simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h3
      have h3' : ‖τ‖⁻¹ * (‖τ‖⁻¹ * (τ ⬝ᵥ (boxML2 d 1 box *ᵥ τ))) ≤
          ‖τ‖⁻¹ * (‖τ‖⁻¹ * (max 1 (M / m) * (τ ⬝ᵥ (boxMDev d 1 box *ᵥ τ)))) := by linarith
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h3' (inv_pos.mpr (norm_pos_iff.mpr h0)))
        (inv_pos.mpr (norm_pos_iff.mpr h0))

/-- Uniform scale-invariant deviatoric coercivity across all reference boxes of dimension `d ≠ 0`
and all mesh widths `0 < h`. -/
theorem box_deviatoric_coercivity {d : ℕ} (hd : d ≠ 0) :
    ∃ C_dev : ℝ, 1 ≤ C_dev ∧ ∀ (box : Fin d → SubcellSide) {h : ℝ}, 0 < h →
      ∀ τ : StressDof box → ℝ, τ ⬝ᵥ (boxML2 d h box *ᵥ unitSphericalMode d h box) = 0 →
        τ ⬝ᵥ (boxML2 d h box *ᵥ τ) ≤ C_dev * (τ ⬝ᵥ (boxMDev d h box *ᵥ τ)) := by
  classical
  let f : (Fin d → SubcellSide) → ℝ :=
    fun box ↦ Classical.choose (box_deviatoric_coercivity_one hd box)
  have hf_spec : ∀ box : Fin d → SubcellSide, 1 ≤ f box ∧
      ∀ τ : StressDof box → ℝ, τ ⬝ᵥ (boxML2 d 1 box *ᵥ unitSphericalMode d 1 box) = 0 →
        τ ⬝ᵥ (boxML2 d 1 box *ᵥ τ) ≤ f box * (τ ⬝ᵥ (boxMDev d 1 box *ᵥ τ)) :=
    fun box ↦ Classical.choose_spec (box_deviatoric_coercivity_one hd box)
  have hne : (Finset.univ : Finset (Fin d → SubcellSide)).Nonempty :=
    ⟨fun _ ↦ .both, Finset.mem_univ _⟩
  let C_dev : ℝ := Finset.univ.sup' hne f
  have hbox0 : Fin d → SubcellSide := fun _ ↦ .both
  have hC1 : 1 ≤ C_dev := (hf_spec hbox0).1.trans (Finset.le_sup' f (Finset.mem_univ hbox0))
  refine ⟨C_dev, hC1, fun box {h} hh τ hτ ↦ ?_⟩
  have hτ1 : τ ⬝ᵥ (boxML2 d 1 box *ᵥ unitSphericalMode d 1 box) = 0 := by
    rw [boxML2_h_scale, unitSphericalMode_h_scale hh, smul_mulVec, mulVec_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hτ
    have hcoeff : h ^ d * (1 / Real.sqrt (h ^ d)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hτ).resolve_left hcoeff
  have hdev_nn : 0 ≤ τ ⬝ᵥ (boxMDev d 1 box *ᵥ τ) := by
    simpa only [star_trivial] using
      (boxMDev_posSemidef zero_le_one box).dotProduct_mulVec_nonneg τ
  have h2 := ((hf_spec box).2 τ hτ1).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' f (Finset.mem_univ box)) hdev_nn)
  rw [boxML2_h_scale, boxMDev_h_scale, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  calc h ^ d * (τ ⬝ᵥ (boxML2 d 1 box *ᵥ τ))
      ≤ h ^ d * (C_dev * (τ ⬝ᵥ (boxMDev d 1 box *ᵥ τ))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C_dev * (h ^ d * (τ ⬝ᵥ (boxMDev d 1 box *ᵥ τ))) := by ring

end SphericalModeAndCoercivity

end Papers.arxiv_2609_38871
