module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# 4D Extended Stress Bivectors, Dual Polygon Areas, and Legendre Stress Lifting

This module develops the 4D exterior-algebraic geometry of dual stress loops for three-dimensional
rigid-jointed frames under standard Lean axioms. In the extended four-dimensional stress space
$\mathbb{R}^4$ with spatial coordinates $(\mathbf{i}, \mathbf{j}, \mathbf{k})$ and fourth
stress-function coordinate $\mathbf{h}$, the second exterior power $\bigwedge^2 \mathbb{R}^4$ has
dimension $\binom{4}{2} = 6$. Its six coordinate planes split into three spatial force planes
$(\mathbf{j} \wedge \mathbf{k}, \mathbf{k} \wedge \mathbf{i}, \mathbf{i} \wedge \mathbf{j})$ and
three stress-moment planes $(\mathbf{i} \wedge \mathbf{h}, \mathbf{j} \wedge \mathbf{h},
\mathbf{k} \wedge \mathbf{h})$, establishing a canonical linear equivalence with the space
$\mathbb{R}^3 \times \mathbb{R}^3$ of 3D force-moment wrenches $(F, M)$.

## Main declarations

* **4D extended stress space and canonical bivectors**:
  `Papers.arxiv_2603_12093.embed3D`, `Papers.arxiv_2603_12093.proj3D`,
  `Papers.arxiv_2603_12093.stressCoord`, `Papers.arxiv_2603_12093.bivectorWedge`,
  `Papers.arxiv_2603_12093.finrank_stressBivector`,
  `Papers.arxiv_2603_12093.stressBivectorBasis`, `Papers.arxiv_2603_12093.bivectorCoord`,
  `Papers.arxiv_2603_12093.forceProjection`, `Papers.arxiv_2603_12093.momentProjection`,
  `Papers.arxiv_2603_12093.wrenchBivectorEquiv`.
* **Polygonal dual loops in 4D stress space and pentagon completeness**:
  `Papers.arxiv_2603_12093.polygonBivectorArea`, `Papers.arxiv_2603_12093.polygonForce`,
  `Papers.arxiv_2603_12093.polygonTotalMoment`,
  `Papers.arxiv_2603_12093.polygonBivectorArea_three`,
  `Papers.arxiv_2603_12093.polygonBivectorArea_four`,
  `Papers.arxiv_2603_12093.polygonForce_map_embed3D_zero_three`,
  `Papers.arxiv_2603_12093.polygonForce_dot_polygonTotalMoment_of_le_four`,
  `Papers.arxiv_2603_12093.polygonBivectorArea_five_surjective`,
  `Papers.arxiv_2603_12093.polygonBivectorArea_surjective_iff`.
* **Purely 3D impossibility for axial-only bars missing the origin**:
  `Papers.arxiv_2603_12093.polygonTotalMoment_eq_zero_of_stressCoord_eq_zero`,
  `Papers.arxiv_2603_12093.cross_sub_eq_zero_iff_zero_mem_affineSpan`,
  `Papers.arxiv_2603_12093.polygonInternalMomentAt`,
  `Papers.arxiv_2603_12093.internalMoment_ne_zero_of_stressCoord_eq_zero_of_notMem_affineSpan`.
* **4D Legendre stress-lifting reciprocity**:
  `Papers.arxiv_2603_12093.legendreLift4D`,
  `Papers.arxiv_2603_12093.legendre_edge_dot_bar_eq_zero`,
  `Papers.arxiv_2603_12093.legendreLift4D_polygonForce_cross_bar_eq_zero`,
  `Papers.arxiv_2603_12093.legendreLift4D_exists_polygonForce_eq_smul`,
  `Papers.arxiv_2603_12093.legendreLift4D_polygonTotalMoment_eq_cross_left`,
  `Papers.arxiv_2603_12093.legendreLift4D_polygonTotalMoment_eq_cross_right`,
  `Papers.arxiv_2603_12093.legendreLift4D_internalMoment_eq_zero_of_mem_affineSpan`,
  `Papers.arxiv_2603_12093.legendreLift4D_reciprocity`.

## Source correspondence

* `main.tex`, Section 2.1 ("Dual loops", lines 110–145, Figure 2):
  4D extended stress space $(\mathbf{i}, \mathbf{j}, \mathbf{k}, \mathbf{h})$, the six coordinate
  bivector planes ($\mathbf{j} \wedge \mathbf{k}$, $\mathbf{k} \wedge \mathbf{i}$,
  $\mathbf{i} \wedge \mathbf{j}$ for force components; $\mathbf{i} \wedge \mathbf{h}$,
  $\mathbf{j} \wedge \mathbf{h}$, $\mathbf{k} \wedge \mathbf{h}$ for total moment about the
  origin), decomposition of total moment into internal moment plus origin lever-arm moment, and
  completeness of 4D dual loops for representing arbitrary 6D stress resultants.
* `main.tex`, Section 3.1 ("The frame with K5 graph", lines 216–244,
  Figure 6): triangular reciprocal force loops, right-hand Hodge normal conversion from a 3D
  triangle's bivector area to a 3D force vector normal to the triangle with magnitude equal to its
  area (`polygonForce_map_embed3D_zero_three`), and orthogonality to the dual triangle edges.
* `main.tex`, Section 3.2.1 ("The octahedral three-prism
  tensegrity", lines 294–327): Maxwell--Rankine Legendre transform between primal stress-lifted
  nodes $(\mathbf{x}, f)$ and dual stress-lifted nodes $(\mathbf{g}, \phi)$
  (`legendreLift4D_reciprocity`), unit-cylinder benchmark configuration (`f = 1/4` on $z = \pm 1/2$
  with nonzero $\phi$ at the origin dual node), and impossibility of realizing an axial-only state
  on a bar missing the origin by a purely 3D ($\mathbf{h} = 0$) dual loop
  (`internalMoment_ne_zero_of_stressCoord_eq_zero_of_notMem_affineSpan`).

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Affine

namespace Papers.arxiv_2603_12093

/-! ### 1. Extended 4D Stress Space and Canonical Bivectors -/

/-- Embeds a 3D vector `u` and fourth stress-function coordinate `h` into `Fin 4 → ℝ` with
coordinates `(u 0, u 1, u 2, h)` for $(\mathbf{i}, \mathbf{j}, \mathbf{k}, \mathbf{h})$. -/
def embed3D (u : Fin 3 → ℝ) (h : ℝ) : Fin 4 → ℝ :=
  Fin.snoc u h

/-- Definitional expansion of `embed3D`. -/
theorem embed3D_def (u : Fin 3 → ℝ) (h : ℝ) : embed3D u h = Fin.snoc u h := by rfl

/-- Spatial coordinates `0, 1, 2` of `embed3D u h` recover `u`. -/
@[simp, grind =]
theorem embed3D_castSucc (u : Fin 3 → ℝ) (h : ℝ) (i : Fin 3) :
    embed3D u h i.castSucc = u i := by
  rw [embed3D_def]
  exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) h u i

/-- Coordinate `3` of `embed3D u h` recovers `h`. -/
@[simp, grind =]
theorem embed3D_three (u : Fin 3 → ℝ) (h : ℝ) : embed3D u h 3 = h := by
  rw [embed3D_def]
  exact Fin.snoc_last (α := fun _ ↦ ℝ) h u

/-- Embedding zero spatial vector and zero stress coordinate yields `0`. -/
@[simp, grind =]
theorem embed3D_zero_zero : embed3D 0 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact embed3D_three 0 0
  · simp

/-- `embed3D` respects vector addition in both components. -/
theorem embed3D_add (u₁ u₂ : Fin 3 → ℝ) (h₁ h₂ : ℝ) :
    embed3D (u₁ + u₂) (h₁ + h₂) = embed3D u₁ h₁ + embed3D u₂ h₂ := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change embed3D (u₁ + u₂) (h₁ + h₂) 3 = embed3D u₁ h₁ 3 + embed3D u₂ h₂ 3
    simp
  · simp

/-- `embed3D` respects subtraction in both components. -/
theorem embed3D_sub (u₁ u₂ : Fin 3 → ℝ) (h₁ h₂ : ℝ) :
    embed3D (u₁ - u₂) (h₁ - h₂) = embed3D u₁ h₁ - embed3D u₂ h₂ := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change embed3D (u₁ - u₂) (h₁ - h₂) 3 = embed3D u₁ h₁ 3 - embed3D u₂ h₂ 3
    simp
  · simp

/-- `embed3D` respects negation. -/
theorem embed3D_neg (u : Fin 3 → ℝ) (h : ℝ) :
    embed3D (-u) (-h) = -embed3D u h := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change embed3D (-u) (-h) 3 = -embed3D u h 3
    simp
  · simp

/-- `embed3D` respects scalar multiplication. -/
theorem embed3D_smul (c : ℝ) (u : Fin 3 → ℝ) (h : ℝ) :
    embed3D (c • u) (c * h) = c • embed3D u h := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change embed3D (c • u) (c * h) 3 = c * embed3D u h 3
    simp
  · simp

/-- Projects a 4D stress-space point `p : Fin 4 → ℝ` onto its 3D spatial part `(p 0, p 1, p 2)`. -/
def proj3D (p : Fin 4 → ℝ) : Fin 3 → ℝ :=
  Fin.init p

/-- Definitional expansion of `proj3D`. -/
theorem proj3D_def (p : Fin 4 → ℝ) : proj3D p = Fin.init p := by rfl

/-- Coordinate evaluation of `proj3D`. -/
@[simp, grind =]
theorem proj3D_apply (p : Fin 4 → ℝ) (i : Fin 3) : proj3D p i = p i.castSucc := by rfl

/-- `proj3D` left-inverts `embed3D` in the spatial coordinates. -/
@[simp, grind =]
theorem proj3D_embed3D (u : Fin 3 → ℝ) (h : ℝ) : proj3D (embed3D u h) = u := by
  rw [proj3D_def, embed3D_def]
  exact Fin.init_snoc (α := fun _ ↦ ℝ) h u

/-- `proj3D` maps `0` to `0`. -/
@[simp, grind =]
theorem proj3D_zero : proj3D 0 = 0 := by rfl

/-- `proj3D` preserves addition. -/
@[simp, grind =]
theorem proj3D_add (p q : Fin 4 → ℝ) : proj3D (p + q) = proj3D p + proj3D q := by rfl

/-- `proj3D` preserves subtraction. -/
@[simp, grind =]
theorem proj3D_sub (p q : Fin 4 → ℝ) : proj3D (p - q) = proj3D p - proj3D q := by rfl

/-- `proj3D` preserves negation. -/
@[simp, grind =]
theorem proj3D_neg (p : Fin 4 → ℝ) : proj3D (-p) = -proj3D p := by rfl

/-- `proj3D` preserves scalar multiplication. -/
@[simp, grind =]
theorem proj3D_smul (c : ℝ) (p : Fin 4 → ℝ) : proj3D (c • p) = c • proj3D p := by rfl

/-- Extracts the fourth stress-function coordinate `p 3` ($\mathbf{h}$-component) in 4D space. -/
def stressCoord (p : Fin 4 → ℝ) : ℝ :=
  p 3

/-- Definitional expansion of `stressCoord`. -/
theorem stressCoord_def (p : Fin 4 → ℝ) : stressCoord p = p 3 := by rfl

/-- `stressCoord` recovers the fourth coordinate of `embed3D u h`. -/
@[simp, grind =]
theorem stressCoord_embed3D (u : Fin 3 → ℝ) (h : ℝ) : stressCoord (embed3D u h) = h := by
  rw [stressCoord_def]
  exact embed3D_three u h

/-- `stressCoord` maps `0` to `0`. -/
@[simp, grind =]
theorem stressCoord_zero : stressCoord 0 = 0 := by rfl

/-- `stressCoord` preserves addition. -/
@[simp, grind =]
theorem stressCoord_add (p q : Fin 4 → ℝ) :
    stressCoord (p + q) = stressCoord p + stressCoord q := by rfl

/-- `stressCoord` preserves subtraction. -/
@[simp, grind =]
theorem stressCoord_sub (p q : Fin 4 → ℝ) :
    stressCoord (p - q) = stressCoord p - stressCoord q := by rfl

/-- `stressCoord` preserves negation. -/
@[simp, grind =]
theorem stressCoord_neg (p : Fin 4 → ℝ) : stressCoord (-p) = -stressCoord p := by rfl

/-- `stressCoord` preserves scalar multiplication. -/
@[simp, grind =]
theorem stressCoord_smul (c : ℝ) (p : Fin 4 → ℝ) : stressCoord (c • p) = c * stressCoord p := by
  rfl

/-- Every `p : Fin 4 → ℝ` decomposes uniquely as `embed3D (proj3D p) (stressCoord p)`. -/
@[simp, grind =]
theorem embed3D_proj3D_stressCoord (p : Fin 4 → ℝ) :
    embed3D (proj3D p) (stressCoord p) = p := by
  exact Fin.snoc_init_self p

/-- Standard basis vector $e_a \in \mathbb{R}^4$ (`a = 0, 1, 2, 3` for $\mathbf{i}, \mathbf{j},
\mathbf{k}, \mathbf{h}$). -/
def basisVec4D (a : Fin 4) : Fin 4 → ℝ :=
  Pi.single a 1

/-- Definitional expansion of `basisVec4D`. -/
theorem basisVec4D_def (a : Fin 4) : basisVec4D a = Pi.single a 1 := by rfl

private theorem vec2_update_zero {α : Type*} [Zero α] (u v : α) :
    Function.update ![0, v] 0 u = ![u, v] := by
  ext i
  fin_cases i <;> rfl

private theorem vec2_update_one {α : Type*} [Zero α] (u v : α) :
    Function.update ![u, 0] 1 v = ![u, v] := by
  ext i
  fin_cases i <;> rfl

/-- Canonical alternating bilinear wedge product $(u, v) \mapsto u \wedge v$ on `Fin 4 → ℝ` valued
in the second exterior power `⋀[ℝ]^2 (Fin 4 → ℝ)`. -/
def bivectorWedge : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ⋀[ℝ]^2 (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ exteriorPower.ιMulti ℝ 2 ![u, v])
    (fun u₁ u₂ v ↦ by
      simpa only [vec2_update_zero] using
        (exteriorPower.ιMulti ℝ 2).map_update_add ![0, v] 0 u₁ u₂)
    (fun c u v ↦ by
      simpa only [vec2_update_zero] using
        (exteriorPower.ιMulti ℝ 2).map_update_smul ![0, v] 0 c u)
    (fun u v₁ v₂ ↦ by
      simpa only [vec2_update_one] using
        (exteriorPower.ιMulti ℝ 2).map_update_add ![u, 0] 1 v₁ v₂)
    (fun c u v ↦ by
      simpa only [vec2_update_one] using
        (exteriorPower.ιMulti ℝ 2).map_update_smul ![u, 0] 1 c v)

/-- Definitional evaluation of `bivectorWedge` via `exteriorPower.ιMulti`. -/
theorem bivectorWedge_apply (u v : Fin 4 → ℝ) :
    bivectorWedge u v = exteriorPower.ιMulti ℝ 2 ![u, v] := by rfl

/-- `bivectorWedge` is alternating: `u ∧ u = 0`. -/
@[simp, grind =]
theorem bivectorWedge_self (v : Fin 4 → ℝ) : bivectorWedge v v = 0 := by
  exact (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq ![v, v] (by rfl) (by decide : (0 : Fin 2) ≠ 1)

/-- `bivectorWedge` is skew-symmetric: `v ∧ u = -(u ∧ v)`. -/
theorem bivectorWedge_swap (u v : Fin 4 → ℝ) :
    bivectorWedge v u = -bivectorWedge u v :=
  (LinearMap.IsAlt.neg bivectorWedge_self u v).symm

/-- `u ∧ v + v ∧ u = 0` in `⋀[ℝ]^2 (Fin 4 → ℝ)`. -/
@[simp, grind =]
theorem bivectorWedge_add_swap (u v : Fin 4 → ℝ) :
    bivectorWedge u v + bivectorWedge v u = 0 := by
  rw [bivectorWedge_swap u v, add_neg_cancel]

/-- The space of 4D stress bivectors `⋀[ℝ]^2 (Fin 4 → ℝ)` has real dimension $\binom{4}{2} = 6$. -/
theorem finrank_stressBivector : Module.finrank ℝ (⋀[ℝ]^2 (Fin 4 → ℝ)) = 6 := by
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  decide

/-- The canonical six-element basis of `⋀[ℝ]^2 (Fin 4 → ℝ)` induced by `Pi.basisFun ℝ (Fin 4)`. -/
noncomputable def stressBivectorBasis :
    Module.Basis (Set.powersetCard (Fin 4) 2) ℝ (⋀[ℝ]^2 (Fin 4 → ℝ)) :=
  (Pi.basisFun ℝ (Fin 4)).exteriorPower 2

/-- Definitional expansion of `stressBivectorBasis`. -/
theorem stressBivectorBasis_def :
    stressBivectorBasis = (Pi.basisFun ℝ (Fin 4)).exteriorPower 2 := by rfl

private theorem ofFinEmbEquiv_symm_pair (a b : Fin 4) (hab : a < b) :
    (Set.powersetCard.ofFinEmbEquiv.symm ⟨{a, b}, Finset.card_pair hab.ne⟩ 0 = a) ∧
      (Set.powersetCard.ofFinEmbEquiv.symm ⟨{a, b}, Finset.card_pair hab.ne⟩ 1 = b) := by
  set s : Set.powersetCard (Fin 4) 2 := ⟨{a, b}, Finset.card_pair hab.ne⟩
  set e : Fin 2 ↪o Fin 4 := Set.powersetCard.ofFinEmbEquiv.symm s
  have hmem : ∀ j : Fin 2, e j = a ∨ e j = b := by
    intro j
    have hj : e j ∈ ({a, b} : Finset (Fin 4)) := by
      change (s.val.orderEmbOfFin s.prop) j ∈ ({a, b} : Finset (Fin 4))
      exact Finset.orderEmbOfFin_mem s.val s.prop j
    simpa using hj
  have hlt : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> omega

/-- On an ordered index pair `a < b`, `stressBivectorBasis` evaluates to `e_a ∧ e_b`. -/
theorem stressBivectorBasis_pair (a b : Fin 4) (hab : a < b) :
    stressBivectorBasis ⟨{a, b}, Finset.card_pair hab.ne⟩ =
      bivectorWedge (basisVec4D a) (basisVec4D b) := by
  rw [stressBivectorBasis_def, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    bivectorWedge_apply]
  obtain ⟨h0, h1⟩ := ofFinEmbEquiv_symm_pair a b hab
  congr 1
  ext j
  fin_cases j
  · simp [Function.comp_apply, h0, basisVec4D]
  · simp [Function.comp_apply, h1, basisVec4D]

/-- Coordinate linear form extracting the `(a, b)`-plane component (`a < b`) of a 4D bivector with
respect to `stressBivectorBasis`. -/
noncomputable def bivectorCoord (a b : Fin 4) (hab : a < b) :
    ⋀[ℝ]^2 (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  stressBivectorBasis.coord ⟨{a, b}, Finset.card_pair hab.ne⟩

/-- Definitional expansion of `bivectorCoord`. -/
theorem bivectorCoord_def (a b : Fin 4) (hab : a < b) :
    bivectorCoord a b hab = stressBivectorBasis.coord ⟨{a, b}, Finset.card_pair hab.ne⟩ := by rfl

/-- Evaluating `bivectorCoord a b hab` on a simple wedge `u ∧ v` yields the $2 \times 2$ minor
`u a * v b - u b * v a`. -/
@[simp, grind =]
theorem bivectorCoord_bivectorWedge (a b : Fin 4) (hab : a < b) (u v : Fin 4 → ℝ) :
    bivectorCoord a b hab (bivectorWedge u v) = u a * v b - u b * v a := by
  rw [bivectorCoord_def, stressBivectorBasis_def, exteriorPower.basis_coord, bivectorWedge_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_fin_two]
  obtain ⟨h0, h1⟩ := ofFinEmbEquiv_symm_pair a b hab
  simp [h0, h1]

/-! ### 2. Force Projections, Total-Moment Projections, and the 6D Wrench Equivalence -/

/-- Linear projection extracting the three 3D force components from a 4D stress bivector via its
projected areas on the $(\mathbf{j} \wedge \mathbf{k}, \mathbf{k} \wedge \mathbf{i},
\mathbf{i} \wedge \mathbf{j})$ coordinate planes. -/
noncomputable def forceProjection : ⋀[ℝ]^2 (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun B := ![bivectorCoord 1 2 (by decide) B,
    -bivectorCoord 0 2 (by decide) B,
    bivectorCoord 0 1 (by decide) B]
  map_add' B₁ B₂ := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' r B := by
    ext i
    fin_cases i <;> simp

/-- Coordinate expansion of `forceProjection`. -/
theorem forceProjection_def (B : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    forceProjection B =
      ![bivectorCoord 1 2 (by decide) B,
        -bivectorCoord 0 2 (by decide) B,
        bivectorCoord 0 1 (by decide) B] := by rfl

/-- On a simple wedge `u ∧ v`, `forceProjection` equals the 3D cross product
`proj3D u ⨯₃ proj3D v`. -/
@[simp, grind =]
theorem forceProjection_bivectorWedge (u v : Fin 4 → ℝ) :
    forceProjection (bivectorWedge u v) = proj3D u ⨯₃ proj3D v := by
  ext i
  fin_cases i <;> simp [forceProjection_def, cross_apply]

/-- Linear projection extracting the three total-moment components about the origin from a 4D
stress bivector via its projected areas on the $(\mathbf{i} \wedge \mathbf{h},
\mathbf{j} \wedge \mathbf{h}, \mathbf{k} \wedge \mathbf{h})$ coordinate planes. -/
noncomputable def momentProjection : ⋀[ℝ]^2 (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun B := ![bivectorCoord 0 3 (by decide) B,
    bivectorCoord 1 3 (by decide) B,
    bivectorCoord 2 3 (by decide) B]
  map_add' B₁ B₂ := by
    ext i
    fin_cases i <;> simp
  map_smul' r B := by
    ext i
    fin_cases i <;> simp

/-- Coordinate expansion of `momentProjection`. -/
theorem momentProjection_def (B : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    momentProjection B =
      ![bivectorCoord 0 3 (by decide) B,
        bivectorCoord 1 3 (by decide) B,
        bivectorCoord 2 3 (by decide) B] := by rfl

/-- On a simple wedge `u ∧ v`, `momentProjection` equals
`stressCoord v • proj3D u - stressCoord u • proj3D v`. -/
@[simp, grind =]
theorem momentProjection_bivectorWedge (u v : Fin 4 → ℝ) :
    momentProjection (bivectorWedge u v) =
      stressCoord v • proj3D u - stressCoord u • proj3D v := by
  ext i
  fin_cases i <;> simp [momentProjection_def, stressCoord] <;> ring

/-- Plücker orthogonality for simple 4D bivectors: the force and total-moment projections of any
decomposable wedge `u ∧ v` are orthogonal in $\mathbb{R}^3$. -/
theorem forceProjection_dot_momentProjection_bivectorWedge (u v : Fin 4 → ℝ) :
    forceProjection (bivectorWedge u v) ⬝ᵥ momentProjection (bivectorWedge u v) = 0 := by
  rw [forceProjection_bivectorWedge, momentProjection_bivectorWedge, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_comm _ (proj3D u), dot_self_cross,
    dotProduct_comm _ (proj3D v), dot_cross_self]
  simp

private theorem vec4_expand (u : Fin 4 → ℝ) :
    u = u 0 • basisVec4D 0 + u 1 • basisVec4D 1 + u 2 • basisVec4D 2 + u 3 • basisVec4D 3 := by
  ext i
  fin_cases i <;> simp [basisVec4D]

private noncomputable def wrenchToBivectorLinear :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] ⋀[ℝ]^2 (Fin 4 → ℝ) where
  toFun w :=
    w.1 0 • bivectorWedge (basisVec4D 1) (basisVec4D 2) -
      w.1 1 • bivectorWedge (basisVec4D 0) (basisVec4D 2) +
      w.1 2 • bivectorWedge (basisVec4D 0) (basisVec4D 1) +
      w.2 0 • bivectorWedge (basisVec4D 0) (basisVec4D 3) +
      w.2 1 • bivectorWedge (basisVec4D 1) (basisVec4D 3) +
      w.2 2 • bivectorWedge (basisVec4D 2) (basisVec4D 3)
  map_add' w₁ w₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]
    abel
  map_smul' c w := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, smul_add, smul_sub]

private theorem wrenchToBivector_comp_projections_wedge (u v : Fin 4 → ℝ) :
    wrenchToBivectorLinear (forceProjection (bivectorWedge u v),
      momentProjection (bivectorWedge u v)) = bivectorWedge u v := by
  have hu := vec4_expand u
  have hv := vec4_expand v
  have hc0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
  have hc1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
  have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  conv_rhs => rw [hu, hv]
  simp only [wrenchToBivectorLinear, forceProjection_bivectorWedge,
    momentProjection_bivectorWedge, cross_apply, proj3D_apply, hc0, hc1, hc2, stressCoord_def,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, bivectorWedge_self]
  rw [bivectorWedge_swap (basisVec4D 1) (basisVec4D 0),
    bivectorWedge_swap (basisVec4D 2) (basisVec4D 0),
    bivectorWedge_swap (basisVec4D 2) (basisVec4D 1),
    bivectorWedge_swap (basisVec4D 3) (basisVec4D 0),
    bivectorWedge_swap (basisVec4D 3) (basisVec4D 1),
    bivectorWedge_swap (basisVec4D 3) (basisVec4D 2)]
  module

/-- Canonical 6D linear equivalence between 4D stress bivectors `⋀[ℝ]^2 (Fin 4 → ℝ)` and 3D
force-moment wrenches `(F, M) : (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
noncomputable def wrenchBivectorEquiv :
    ⋀[ℝ]^2 (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  LinearEquiv.ofLinearMap
    (forceProjection.prod momentProjection)
    wrenchToBivectorLinear
    (LinearMap.ext fun ⟨F, M⟩ ↦ Prod.ext
      (funext fun i ↦ by fin_cases i <;> simp [wrenchToBivectorLinear, basisVec4D, cross_apply])
      (funext fun i ↦ by fin_cases i <;> simp [wrenchToBivectorLinear, basisVec4D, stressCoord]))
    (by
      apply exteriorPower.linearMap_ext
      ext m
      have hm : m = ![m 0, m 1] := by
        ext j
        fin_cases j <;> rfl
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.prod_apply,
        Function.prod_apply, LinearMap.id_apply]
      rw [hm, ← bivectorWedge_apply, wrenchToBivector_comp_projections_wedge])

/-- `wrenchBivectorEquiv` pairs `forceProjection` and `momentProjection`. -/
@[simp, grind =]
theorem wrenchBivectorEquiv_apply (B : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    wrenchBivectorEquiv B = (forceProjection B, momentProjection B) := by rfl

/-- Explicit expansion of `wrenchBivectorEquiv.symm (F, M)` in the six coordinate basis bivectors
of `⋀[ℝ]^2 (Fin 4 → ℝ)`. -/
@[simp, grind =]
theorem wrenchBivectorEquiv_symm_apply (F M : Fin 3 → ℝ) :
    wrenchBivectorEquiv.symm (F, M) =
      F 0 • bivectorWedge (basisVec4D 1) (basisVec4D 2) -
        F 1 • bivectorWedge (basisVec4D 0) (basisVec4D 2) +
        F 2 • bivectorWedge (basisVec4D 0) (basisVec4D 1) +
        M 0 • bivectorWedge (basisVec4D 0) (basisVec4D 3) +
        M 1 • bivectorWedge (basisVec4D 1) (basisVec4D 3) +
        M 2 • bivectorWedge (basisVec4D 2) (basisVec4D 3) := by rfl

/-- `forceProjection` recovers `F` from `wrenchBivectorEquiv.symm (F, M)`. -/
theorem forceProjection_wrenchBivectorEquiv_symm (F M : Fin 3 → ℝ) :
    forceProjection (wrenchBivectorEquiv.symm (F, M)) = F :=
  congrArg Prod.fst (wrenchBivectorEquiv.apply_symm_apply (F, M))

/-- `momentProjection` recovers `M` from `wrenchBivectorEquiv.symm (F, M)`. -/
theorem momentProjection_wrenchBivectorEquiv_symm (F M : Fin 3 → ℝ) :
    momentProjection (wrenchBivectorEquiv.symm (F, M)) = M :=
  congrArg Prod.snd (wrenchBivectorEquiv.apply_symm_apply (F, M))

/-! ### 3. Polygonal Dual Loops in 4D Stress Space and Pentagon Completeness -/

/-- Oriented bivector area $\frac{1}{2} \sum_i (p_i - p_0) \wedge (p_{i+1} - p_0)$ of a closed
polygonal loop `poly : Polygon (Fin 4 → ℝ) n` in 4D extended stress space. -/
noncomputable def polygonBivectorArea {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    ⋀[ℝ]^2 (Fin 4 → ℝ) :=
  (1 / 2 : ℝ) • poly.shoelace bivectorWedge

/-- Definitional expansion of `polygonBivectorArea`. -/
theorem polygonBivectorArea_def {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonBivectorArea poly = (1 / 2 : ℝ) • poly.shoelace bivectorWedge := by rfl

/-- Basepoint-independent anchored shoelace representation of `polygonBivectorArea`. -/
theorem polygonBivectorArea_eq_shoelaceAt {n : ℕ} (p₀ : Fin 4 → ℝ)
    (poly : Polygon (Fin 4 → ℝ) n) :
    polygonBivectorArea poly = (1 / 2 : ℝ) • poly.shoelaceAt bivectorWedge p₀ := by
  rw [polygonBivectorArea_def, poly.shoelace_eq_shoelaceAt bivectorWedge_self p₀]

/-- Origin-anchored shoelace formula $\frac{1}{2} \sum_i p_i \wedge p_{i+1}$ for a 4D polygon. -/
theorem polygonBivectorArea_eq_half_sum_wedge {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonBivectorArea poly =
      (1 / 2 : ℝ) • ∑ i : Fin n, bivectorWedge (poly i) (poly (finRotate n i)) := by
  rw [polygonBivectorArea_eq_shoelaceAt 0, Polygon.shoelaceAt_def]
  simp

/-- Force vector `F : Fin 3 → ℝ` represented by the 3D spatial projections of a 4D dual polygon. -/
noncomputable def polygonForce {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) : Fin 3 → ℝ :=
  forceProjection (polygonBivectorArea poly)

/-- Definitional expansion of `polygonForce`. -/
theorem polygonForce_def {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonForce poly = forceProjection (polygonBivectorArea poly) := by rfl

/-- Total moment vector `M : Fin 3 → ℝ` about the origin represented by the $(\mathbf{i}\mathbf{h},
\mathbf{j}\mathbf{h}, \mathbf{k}\mathbf{h})$ projections of a 4D dual polygon. -/
noncomputable def polygonTotalMoment {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) : Fin 3 → ℝ :=
  momentProjection (polygonBivectorArea poly)

/-- Definitional expansion of `polygonTotalMoment`. -/
theorem polygonTotalMoment_def {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonTotalMoment poly = momentProjection (polygonBivectorArea poly) := by rfl

/-- `wrenchBivectorEquiv` sends `polygonBivectorArea poly` to its force and total-moment pair. -/
theorem wrenchBivectorEquiv_polygonBivectorArea {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    wrenchBivectorEquiv (polygonBivectorArea poly) =
      (polygonForce poly, polygonTotalMoment poly) := by rfl

/-- Any polygon with at most two vertices has zero 4D bivector area. -/
theorem polygonBivectorArea_of_le_two {n : ℕ} (hn : n ≤ 2) (poly : Polygon (Fin 4 → ℝ) n) :
    polygonBivectorArea poly = 0 := by
  rw [polygonBivectorArea_def, poly.shoelace_of_le_two bivectorWedge_self hn, smul_zero]

/-- Any polygon with at most two vertices has zero `polygonForce`. -/
theorem polygonForce_of_le_two {n : ℕ} (hn : n ≤ 2) (poly : Polygon (Fin 4 → ℝ) n) :
    polygonForce poly = 0 := by
  rw [polygonForce_def, polygonBivectorArea_of_le_two hn, map_zero]

/-- Any polygon with at most two vertices has zero `polygonTotalMoment`. -/
theorem polygonTotalMoment_of_le_two {n : ℕ} (hn : n ≤ 2) (poly : Polygon (Fin 4 → ℝ) n) :
    polygonTotalMoment poly = 0 := by
  rw [polygonTotalMoment_def, polygonBivectorArea_of_le_two hn, map_zero]

/-- Cyclic vertex relabelling `Polygon.rotate` preserves `polygonBivectorArea`. -/
@[simp, grind =]
theorem polygonBivectorArea_rotate {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonBivectorArea poly.rotate = polygonBivectorArea poly := by
  simp [polygonBivectorArea_def]

/-- Cyclic vertex relabelling `Polygon.rotate` preserves `polygonForce`. -/
@[simp, grind =]
theorem polygonForce_rotate {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonForce poly.rotate = polygonForce poly := by
  simp [polygonForce_def]

/-- Cyclic vertex relabelling `Polygon.rotate` preserves `polygonTotalMoment`. -/
@[simp, grind =]
theorem polygonTotalMoment_rotate {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonTotalMoment poly.rotate = polygonTotalMoment poly := by
  simp [polygonTotalMoment_def]

/-- Reversing orientation via `Polygon.reverse` negates `polygonBivectorArea`. -/
@[simp, grind =]
theorem polygonBivectorArea_reverse {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonBivectorArea poly.reverse = -polygonBivectorArea poly := by
  rw [polygonBivectorArea_def, polygonBivectorArea_def,
    poly.shoelace_reverse bivectorWedge_self, smul_neg]

/-- Reversing orientation via `Polygon.reverse` negates `polygonForce`. -/
@[simp, grind =]
theorem polygonForce_reverse {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonForce poly.reverse = -polygonForce poly := by
  rw [polygonForce_def, polygonForce_def, polygonBivectorArea_reverse, map_neg]

/-- Reversing orientation via `Polygon.reverse` negates `polygonTotalMoment`. -/
@[simp, grind =]
theorem polygonTotalMoment_reverse {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) :
    polygonTotalMoment poly.reverse = -polygonTotalMoment poly := by
  rw [polygonTotalMoment_def, polygonTotalMoment_def, polygonBivectorArea_reverse, map_neg]

/-- Translating a 4D polygon by any vector `v : Fin 4 → ℝ` leaves `polygonBivectorArea`
invariant. -/
@[simp, grind =]
theorem polygonBivectorArea_map_add {n : ℕ} (v : Fin 4 → ℝ) (poly : Polygon (Fin 4 → ℝ) n) :
    polygonBivectorArea (poly.map (fun x ↦ v + x)) = polygonBivectorArea poly := by
  rw [polygonBivectorArea_def, polygonBivectorArea_def]
  simpa only [vadd_eq_add] using congrArg ((1 / 2 : ℝ) • ·)
    (poly.shoelace_map_vadd bivectorWedge_self v)

/-- Translating a 4D polygon by `v` leaves `polygonForce` invariant. -/
@[simp, grind =]
theorem polygonForce_map_add {n : ℕ} (v : Fin 4 → ℝ) (poly : Polygon (Fin 4 → ℝ) n) :
    polygonForce (poly.map (fun x ↦ v + x)) = polygonForce poly := by
  rw [polygonForce_def, polygonForce_def, polygonBivectorArea_map_add]

/-- Translating a 4D polygon by `v` leaves `polygonTotalMoment` invariant. -/
@[simp, grind =]
theorem polygonTotalMoment_map_add {n : ℕ} (v : Fin 4 → ℝ) (poly : Polygon (Fin 4 → ℝ) n) :
    polygonTotalMoment (poly.map (fun x ↦ v + x)) = polygonTotalMoment poly := by
  rw [polygonTotalMoment_def, polygonTotalMoment_def, polygonBivectorArea_map_add]

/-- Inserting a vertex `c` after vertex `i` adds the triangle bivector
$\frac{1}{2} (c - p_i) \wedge (p_{i+1} - p_i)$ to `polygonBivectorArea`. -/
theorem polygonBivectorArea_insertVertex {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n)
    (i : Fin n) (c : Fin 4 → ℝ) :
    polygonBivectorArea (poly.insertVertex i c) =
      polygonBivectorArea poly +
        (1 / 2 : ℝ) • bivectorWedge (c - poly i) (poly (finRotate n i) - poly i) := by
  rw [polygonBivectorArea_def, polygonBivectorArea_def,
    poly.shoelace_insertVertex bivectorWedge_self i c, smul_add]
  rfl

/-- Subdividing edge `i` at any collinear point `poly.edgePath ℝ i s` preserves
`polygonBivectorArea`. -/
theorem polygonBivectorArea_insertVertex_edgePath {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n)
    (i : Fin n) (s : ℝ) :
    polygonBivectorArea (poly.insertVertex i (poly.edgePath ℝ i s)) =
      polygonBivectorArea poly := by
  rw [polygonBivectorArea_def, polygonBivectorArea_def,
    poly.shoelace_insertVertex_edgePath bivectorWedge_self i s]

/-- Closed form of `polygonBivectorArea` for a 4D triangle (`n = 3`):
$\frac{1}{2} (p_1 - p_0) \wedge (p_2 - p_0)$. -/
theorem polygonBivectorArea_three (poly : Polygon (Fin 4 → ℝ) 3) :
    polygonBivectorArea poly =
      (1 / 2 : ℝ) • bivectorWedge (poly 1 - poly 0) (poly 2 - poly 0) := by
  rw [polygonBivectorArea_def, poly.shoelace_three bivectorWedge_self]
  rfl

/-- Closed form of `polygonForce` for a 4D triangle (`n = 3`). -/
theorem polygonForce_three (poly : Polygon (Fin 4 → ℝ) 3) :
    polygonForce poly =
      (1 / 2 : ℝ) • (proj3D (poly 1 - poly 0) ⨯₃ proj3D (poly 2 - poly 0)) := by
  rw [polygonForce_def, polygonBivectorArea_three, map_smul, forceProjection_bivectorWedge]

/-- Closed form of `polygonTotalMoment` for a 4D triangle (`n = 3`). -/
theorem polygonTotalMoment_three (poly : Polygon (Fin 4 → ℝ) 3) :
    polygonTotalMoment poly =
      (1 / 2 : ℝ) •
        ((stressCoord (poly 2) - stressCoord (poly 0)) • proj3D (poly 1 - poly 0) -
          (stressCoord (poly 1) - stressCoord (poly 0)) • proj3D (poly 2 - poly 0)) := by
  rw [polygonTotalMoment_def, polygonBivectorArea_three, map_smul,
    momentProjection_bivectorWedge, stressCoord_sub, stressCoord_sub]

/-- Varignon diagonal closed form of `polygonBivectorArea` for a 4D quadrilateral (`n = 4`):
$\frac{1}{2} (p_2 - p_0) \wedge (p_3 - p_1)$. -/
theorem polygonBivectorArea_four (poly : Polygon (Fin 4 → ℝ) 4) :
    polygonBivectorArea poly =
      (1 / 2 : ℝ) • bivectorWedge (poly 2 - poly 0) (poly 3 - poly 1) := by
  rw [polygonBivectorArea_def, poly.shoelace_four_eq_diag bivectorWedge_self]
  rfl

/-- Varignon diagonal closed form of `polygonForce` for a 4D quadrilateral (`n = 4`). -/
theorem polygonForce_four (poly : Polygon (Fin 4 → ℝ) 4) :
    polygonForce poly =
      (1 / 2 : ℝ) • (proj3D (poly 2 - poly 0) ⨯₃ proj3D (poly 3 - poly 1)) := by
  rw [polygonForce_def, polygonBivectorArea_four, map_smul, forceProjection_bivectorWedge]

/-- Varignon diagonal closed form of `polygonTotalMoment` for a 4D quadrilateral (`n = 4`). -/
theorem polygonTotalMoment_four (poly : Polygon (Fin 4 → ℝ) 4) :
    polygonTotalMoment poly =
      (1 / 2 : ℝ) •
        ((stressCoord (poly 3) - stressCoord (poly 1)) • proj3D (poly 2 - poly 0) -
          (stressCoord (poly 2) - stressCoord (poly 0)) • proj3D (poly 3 - poly 1)) := by
  rw [polygonTotalMoment_def, polygonBivectorArea_four, map_smul,
    momentProjection_bivectorWedge, stressCoord_sub, stressCoord_sub]

/-- **3D Hodge normal area formula**: for a triangle `tri : Polygon (Fin 3 → ℝ) 3` embedded in
the 3D spatial hyperplane `h = 0`, `polygonForce` equals the right-hand normal area vector
$\frac{1}{2} ((\mathrm{tri}_1 - \mathrm{tri}_0) \times (\mathrm{tri}_2 - \mathrm{tri}_0))$. -/
theorem polygonForce_map_embed3D_zero_three (tri : Polygon (Fin 3 → ℝ) 3) :
    polygonForce (tri.map (fun x ↦ embed3D x 0)) =
      (1 / 2 : ℝ) • ((tri 1 - tri 0) ⨯₃ (tri 2 - tri 0)) := by
  rw [polygonForce_three]
  simp

/-- The 3D Hodge normal force vector of a planar dual triangle is orthogonal to its first edge
`tri 1 - tri 0`. -/
theorem dot_edge_one_polygonForce_map_embed3D_zero_three (tri : Polygon (Fin 3 → ℝ) 3) :
    (tri 1 - tri 0) ⬝ᵥ polygonForce (tri.map (fun x ↦ embed3D x 0)) = 0 := by
  rw [polygonForce_map_embed3D_zero_three, dotProduct_smul, dot_self_cross, smul_zero]

/-- The 3D Hodge normal force vector of a planar dual triangle is orthogonal to its second edge
`tri 2 - tri 0`. -/
theorem dot_edge_two_polygonForce_map_embed3D_zero_three (tri : Polygon (Fin 3 → ℝ) 3) :
    (tri 2 - tri 0) ⬝ᵥ polygonForce (tri.map (fun x ↦ embed3D x 0)) = 0 := by
  rw [polygonForce_map_embed3D_zero_three, dotProduct_smul, dot_cross_self, smul_zero]

/-- **Plücker decomposability restriction for $n \le 4$**: every polygon in 4D stress space with
at most four vertices has decomposable bivector area, so its force and total moment satisfy
`polygonForce poly ⬝ᵥ polygonTotalMoment poly = 0` (zero-pitch wrenches only). -/
theorem polygonForce_dot_polygonTotalMoment_of_le_four {n : ℕ} (hn : n ≤ 4)
    (poly : Polygon (Fin 4 → ℝ) n) :
    polygonForce poly ⬝ᵥ polygonTotalMoment poly = 0 := by
  interval_cases n
  · rw [polygonForce_of_le_two (by decide) poly, zero_dotProduct]
  · rw [polygonForce_of_le_two (by decide) poly, zero_dotProduct]
  · rw [polygonForce_of_le_two (by decide) poly, zero_dotProduct]
  · rw [polygonForce_def, polygonTotalMoment_def, polygonBivectorArea_three, map_smul, map_smul,
      smul_dotProduct, dotProduct_smul, forceProjection_dot_momentProjection_bivectorWedge,
      smul_zero, smul_zero]
  · rw [polygonForce_def, polygonTotalMoment_def, polygonBivectorArea_four, map_smul, map_smul,
      smul_dotProduct, dotProduct_smul, forceProjection_dot_momentProjection_bivectorWedge,
      smul_zero, smul_zero]

/-- No polygonal class with $n \le 4$ vertices surjects onto `⋀[ℝ]^2 (Fin 4 → ℝ)`, because
non-zero-pitch wrenches such as `(F, M) = ((1, 0, 0), (1, 0, 0))` violate Plücker
orthogonality. -/
theorem not_surjective_polygonBivectorArea_of_le_four {n : ℕ} (hn : n ≤ 4) :
    ¬ Function.Surjective (polygonBivectorArea (n := n)) := by
  intro hsurj
  obtain ⟨poly, hpoly⟩ := hsurj (wrenchBivectorEquiv.symm (![1, 0, 0], ![1, 0, 0]))
  have hdot := polygonForce_dot_polygonTotalMoment_of_le_four hn poly
  rw [polygonForce_def, polygonTotalMoment_def, hpoly,
    forceProjection_wrenchBivectorEquiv_symm,
    momentProjection_wrenchBivectorEquiv_symm] at hdot
  norm_num [Matrix.vec3_dotProduct] at hdot

/-- Every 3D vector `F : Fin 3 → ℝ` arises as a single cross product `a ⨯₃ b`. -/
theorem exists_cross_eq (F : Fin 3 → ℝ) : ∃ a b : Fin 3 → ℝ, a ⨯₃ b = F := by
  by_cases hF : F 0 = 0 ∧ F 1 = 0
  · refine ⟨![1, 0, 0], ![0, F 2, 0], ?_⟩
    ext i
    fin_cases i <;> simp [cross_apply, hF.1, hF.2]
  · set d : ℝ := F 0 ^ 2 + F 1 ^ 2
    have hd : d ≠ 0 := by
      intro hd0
      apply hF
      constructor <;> nlinarith [sq_nonneg (F 0), sq_nonneg (F 1)]
    let a : Fin 3 → ℝ := ![-F 1, F 0, 0]
    have hcross : a ⨯₃ (F ⨯₃ a) = d • F := by
      ext i
      fin_cases i <;> simp [a, d, cross_apply] <;> ring
    refine ⟨a, d⁻¹ • (F ⨯₃ a), ?_⟩
    rw [map_smul, hcross, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Every 4D bivector `B : ⋀[ℝ]^2 (Fin 4 → ℝ)` is the sum of at most two simple wedges. -/
theorem exists_eq_add_bivectorWedge (B : ⋀[ℝ]^2 (Fin 4 → ℝ)) :
    ∃ u₁ u₂ v₁ v₂ : Fin 4 → ℝ, B = bivectorWedge u₁ u₂ + bivectorWedge v₁ v₂ := by
  obtain ⟨a, b, hab⟩ := exists_cross_eq (forceProjection B)
  refine ⟨embed3D a 0, embed3D b 0, embed3D (momentProjection B) 0, embed3D 0 1, ?_⟩
  apply wrenchBivectorEquiv.injective
  ext i <;> simp [hab]

/-- **Pentagon completeness in 4D stress space**: single closed pentagonal loops (`n = 5`) realize
every 6D stress-resultant bivector in `⋀[ℝ]^2 (Fin 4 → ℝ)`. -/
theorem polygonBivectorArea_five_surjective :
    Function.Surjective (polygonBivectorArea (n := 5)) := by
  intro B
  obtain ⟨u₁, u₂, v₁, v₂, rfl⟩ := exists_eq_add_bivectorWedge B
  let p₄ : Polygon (Fin 4 → ℝ) 4 := ⟨![0, v₁, (2 : ℝ) • u₁, v₁ + u₂]⟩
  refine ⟨p₄.insertVertex 0 (-(2 : ℝ) • v₂), ?_⟩
  rw [polygonBivectorArea_insertVertex, polygonBivectorArea_four]
  have hrot : finRotate 4 0 = 1 := by decide
  rw [hrot]
  have hp0 : p₄ 0 = 0 := rfl
  have hp1 : p₄ 1 = v₁ := rfl
  have hp2 : p₄ 2 = (2 : ℝ) • u₁ := rfl
  have hp3 : p₄ 3 = v₁ + u₂ := rfl
  simp only [hp0, hp1, hp2, hp3, sub_zero, add_sub_cancel_left, neg_smul, map_neg, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply]
  rw [bivectorWedge_swap v₂ v₁]
  module

/-- Every vertex count $n \ge 5$ realizes all 4D stress bivectors via single polygonal loops. -/
theorem polygonBivectorArea_surjective_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    Function.Surjective (polygonBivectorArea (n := n)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact polygonBivectorArea_five_surjective
  | succ k ih =>
      intro B
      obtain ⟨poly, rfl⟩ := ih B
      exact ⟨poly.insertVertex 0 (poly.edgePath ℝ 0 0),
        polygonBivectorArea_insertVertex_edgePath poly 0 0⟩

/-- Sharp vertex-count threshold: `polygonBivectorArea` on $n$-gons in $\mathbb{R}^4$ is surjective
onto `⋀[ℝ]^2 (Fin 4 → ℝ)` if and only if $5 \le n$. -/
theorem polygonBivectorArea_surjective_iff {n : ℕ} :
    Function.Surjective (polygonBivectorArea (n := n)) ↔ 5 ≤ n := by
  constructor
  · intro hsurj
    by_contra hlt
    exact not_surjective_polygonBivectorArea_of_le_four (by omega) hsurj
  · exact polygonBivectorArea_surjective_of_ge_five

/-! ### 4. Purely 3D (`h = 0`) Impossibility for Axial-Only Bars Missing the Origin -/

/-- Any dual polygon lying purely in the 3D spatial hyperplane `stressCoord = 0` ($\mathbf{h} = 0$)
has zero total moment about the origin. -/
theorem polygonTotalMoment_eq_zero_of_stressCoord_eq_zero {n : ℕ}
    {poly : Polygon (Fin 4 → ℝ) n} (h3D : ∀ i : Fin n, stressCoord (poly i) = 0) :
    polygonTotalMoment poly = 0 := by
  rw [polygonTotalMoment_def, polygonBivectorArea_eq_half_sum_wedge, map_smul, map_sum]
  suffices ∑ i : Fin n, momentProjection (bivectorWedge (poly i) (poly (finRotate n i))) = 0 by
    rw [this, smul_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [momentProjection_bivectorWedge, h3D]

/-- If the origin lies on the affine line spanned by `x_tail` and `x_head`, then the lever-arm
cross product `x_tail ⨯₃ (x_head - x_tail)` vanishes. -/
theorem cross_sub_eq_zero_of_zero_mem_affineSpan {x_tail x_head : Fin 3 → ℝ}
    (h0 : (0 : Fin 3 → ℝ) ∈ affineSpan ℝ ({x_tail, x_head} : Set (Fin 3 → ℝ))) :
    x_tail ⨯₃ (x_head - x_tail) = 0 := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h0
  rw [AffineMap.lineMap_apply_module'] at hr
  have htail : x_tail = (-r) • (x_head - x_tail) := by
    calc
      x_tail = x_tail + r • (x_head - x_tail) - r • (x_head - x_tail) :=
        (add_sub_cancel_right _ _).symm
      _ = 0 - r • (x_head - x_tail) := by rw [add_comm, hr]
      _ = (-r) • (x_head - x_tail) := by rw [zero_sub, neg_smul]
  nth_rw 1 [htail]
  rw [map_smul, LinearMap.smul_apply, cross_self, smul_zero]

/-- For a non-degenerate bar (`x_tail ≠ x_head`) in $\mathbb{R}^3$, the lever-arm cross product
`x_tail ⨯₃ (x_head - x_tail)` vanishes if and only if the bar's affine line passes through the
origin. -/
theorem cross_sub_eq_zero_iff_zero_mem_affineSpan {x_tail x_head : Fin 3 → ℝ}
    (hne : x_tail ≠ x_head) :
    x_tail ⨯₃ (x_head - x_tail) = 0 ↔
      (0 : Fin 3 → ℝ) ∈ affineSpan ℝ ({x_tail, x_head} : Set (Fin 3 → ℝ)) := by
  refine ⟨fun hcross ↦ ?_, cross_sub_eq_zero_of_zero_mem_affineSpan⟩
  have hd : x_head - x_tail ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdep : ¬ LinearIndependent ℝ ![x_head - x_tail, x_tail] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not, ← cross_anticomm, hcross, neg_zero]
  rw [LinearIndependent.pair_iff' hd, not_forall_not] at hdep
  obtain ⟨a, ha⟩ := hdep
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨-a, ?_⟩
  rw [AffineMap.lineMap_apply_module', neg_smul, ha, neg_add_cancel]

/-- Internal bending/torsional moment `M_total - x ⨯₃ F` at a cut point `x : Fin 3 → ℝ` recovered
by subtracting the origin lever-arm moment `x ⨯₃ polygonForce poly` from the total moment. -/
noncomputable def polygonInternalMomentAt {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  polygonTotalMoment poly - x ⨯₃ polygonForce poly

/-- Definitional expansion of `polygonInternalMomentAt`. -/
theorem polygonInternalMomentAt_def {n : ℕ} (poly : Polygon (Fin 4 → ℝ) n) (x : Fin 3 → ℝ) :
    polygonInternalMomentAt poly x = polygonTotalMoment poly - x ⨯₃ polygonForce poly := by rfl

/-- **Purely 3D impossibility for axial-only bars missing the origin**: if a non-degenerate bar
`x_tail → x_head` misses the origin and a purely 3D dual loop (`∀ i, stressCoord (poly i) = 0`)
carries a nonzero axial force `polygonForce poly = t • (x_head - x_tail)` (`t ≠ 0`), then the
internal moment `polygonTotalMoment poly - x_tail ⨯₃ polygonForce poly` at `x_tail` is strictly
nonzero. Consequently, an axial-only (zero-internal-moment) dual loop cannot lie purely in 3D. -/
theorem internalMoment_ne_zero_of_stressCoord_eq_zero_of_notMem_affineSpan {n : ℕ}
    {poly : Polygon (Fin 4 → ℝ) n} {x_tail x_head : Fin 3 → ℝ} {t : ℝ}
    (hne : x_tail ≠ x_head)
    (hspan : (0 : Fin 3 → ℝ) ∉ affineSpan ℝ ({x_tail, x_head} : Set (Fin 3 → ℝ)))
    (h3D : ∀ i : Fin n, stressCoord (poly i) = 0)
    (hF : polygonForce poly = t • (x_head - x_tail))
    (ht : t ≠ 0) :
    polygonTotalMoment poly - x_tail ⨯₃ polygonForce poly ≠ 0 := by
  rw [polygonTotalMoment_eq_zero_of_stressCoord_eq_zero h3D, zero_sub, hF,
    LinearMap.map_smul, neg_ne_zero, smul_ne_zero_iff]
  refine ⟨ht, ?_⟩
  intro hcross
  exact hspan ((cross_sub_eq_zero_iff_zero_mem_affineSpan hne).mp hcross)

/-- Reformulation of `internalMoment_ne_zero_of_stressCoord_eq_zero_of_notMem_affineSpan` in terms
of `polygonInternalMomentAt`. -/
theorem polygonInternalMomentAt_ne_zero_of_stressCoord_eq_zero {n : ℕ}
    {poly : Polygon (Fin 4 → ℝ) n} {x_tail x_head : Fin 3 → ℝ} {t : ℝ}
    (hne : x_tail ≠ x_head)
    (hspan : (0 : Fin 3 → ℝ) ∉ affineSpan ℝ ({x_tail, x_head} : Set (Fin 3 → ℝ)))
    (h3D : ∀ i : Fin n, stressCoord (poly i) = 0)
    (hF : polygonForce poly = t • (x_head - x_tail))
    (ht : t ≠ 0) :
    polygonInternalMomentAt poly x_tail ≠ 0 :=
  internalMoment_ne_zero_of_stressCoord_eq_zero_of_notMem_affineSpan hne hspan h3D hF ht

/-! ### 5. 4D Legendre Stress-Lifting Reciprocity and Unit-Cylinder Benchmark -/

/-- Lifts a 3D dual gradient node `g : Fin 3 → ℝ` and dual Legendre stress value `φ : ℝ` into 4D
extended stress space `(g 0, g 1, g 2, φ)`. -/
def legendreLift4D (g : Fin 3 → ℝ) (φ : ℝ) : Fin 4 → ℝ :=
  embed3D g φ

/-- Definitional expansion of `legendreLift4D`. -/
theorem legendreLift4D_def (g : Fin 3 → ℝ) (φ : ℝ) : legendreLift4D g φ = embed3D g φ := by rfl

/-- Spatial projection of `legendreLift4D g φ` is `g`. -/
@[simp, grind =]
theorem proj3D_legendreLift4D (g : Fin 3 → ℝ) (φ : ℝ) : proj3D (legendreLift4D g φ) = g :=
  proj3D_embed3D g φ

/-- Fourth stress coordinate of `legendreLift4D g φ` is `φ`. -/
@[simp, grind =]
theorem stressCoord_legendreLift4D (g : Fin 3 → ℝ) (φ : ℝ) :
    stressCoord (legendreLift4D g φ) = φ :=
  stressCoord_embed3D g φ

/-- Difference of Legendre-dual equations at an endpoint yields `(g k - g 0) ⬝ᵥ x = φ k - φ 0`. -/
theorem legendre_sub_dot_eq_sub_phi {g : Fin 3 → Fin 3 → ℝ} {φ : Fin 3 → ℝ}
    {x : Fin 3 → ℝ} {f : ℝ} (h : ∀ k : Fin 3, g k ⬝ᵥ x - φ k = f) (k : Fin 3) :
    (g k - g 0) ⬝ᵥ x = φ k - φ 0 := by
  have hk := h k
  have h0 := h 0
  rw [sub_dotProduct]
  linarith

/-- **Orthogonality of dual triangle edges to primal bar**: if three dual nodes `(g k, φ k)` satisfy
the Legendre incidence relation along a primal bar `(x_u, f_u) → (x_v, f_v)`, then every dual edge
`g k - g 0` in 3D is orthogonal to `x_v - x_u`. -/
theorem legendre_edge_dot_bar_eq_zero {g : Fin 3 → Fin 3 → ℝ} {φ : Fin 3 → ℝ}
    {x_u x_v : Fin 3 → ℝ} {f_u f_v : ℝ}
    (hinc : ∀ k : Fin 3, g k ⬝ᵥ x_u - φ k = f_u ∧ g k ⬝ᵥ x_v - φ k = f_v) (k : Fin 3) :
    (g k - g 0) ⬝ᵥ (x_v - x_u) = 0 := by
  have hu := legendre_sub_dot_eq_sub_phi (fun j ↦ (hinc j).1) k
  have hv := legendre_sub_dot_eq_sub_phi (fun j ↦ (hinc j).2) k
  rw [dotProduct_sub, hv, hu, sub_self]

/-- Under Legendre incidence along `(x_u, f_u) → (x_v, f_v)`, the force vector `polygonForce` of
the 4D dual triangle `⟨fun k ↦ legendreLift4D (g k) (φ k)⟩` has zero cross product with the primal
bar vector `x_v - x_u`. -/
theorem legendreLift4D_polygonForce_cross_bar_eq_zero {g : Fin 3 → Fin 3 → ℝ} {φ : Fin 3 → ℝ}
    {x_u x_v : Fin 3 → ℝ} {f_u f_v : ℝ}
    (hinc : ∀ k : Fin 3, g k ⬝ᵥ x_u - φ k = f_u ∧ g k ⬝ᵥ x_v - φ k = f_v) :
    polygonForce (⟨fun k ↦ legendreLift4D (g k) (φ k)⟩ : Polygon (Fin 4 → ℝ) 3) ⨯₃
      (x_v - x_u) = 0 := by
  have h1 := legendre_edge_dot_bar_eq_zero hinc 1
  have h2 := legendre_edge_dot_bar_eq_zero hinc 2
  rw [polygonForce_three]
  simp only [proj3D_sub, proj3D_legendreLift4D, LinearMap.map_smul, LinearMap.smul_apply]
  rw [cross_cross_eq_smul_sub_smul, h1, h2]
  simp

/-- When `x_u ≠ x_v`, Legendre incidence ensures that `polygonForce` of the 4D dual triangle is
purely axial (parallel to the primal bar `x_v - x_u`). -/
theorem legendreLift4D_exists_polygonForce_eq_smul {g : Fin 3 → Fin 3 → ℝ} {φ : Fin 3 → ℝ}
    {x_u x_v : Fin 3 → ℝ} {f_u f_v : ℝ}
    (hinc : ∀ k : Fin 3, g k ⬝ᵥ x_u - φ k = f_u ∧ g k ⬝ᵥ x_v - φ k = f_v)
    (hne : x_u ≠ x_v) :
    ∃ t : ℝ, polygonForce (⟨fun k ↦ legendreLift4D (g k) (φ k)⟩ : Polygon (Fin 4 → ℝ) 3) =
      t • (x_v - x_u) := by
  set F := polygonForce (⟨fun k ↦ legendreLift4D (g k) (φ k)⟩ : Polygon (Fin 4 → ℝ) 3)
  have hd : x_v - x_u ≠ 0 := sub_ne_zero.mpr hne.symm
  have hcross : (x_v - x_u) ⨯₃ F = 0 := by
    rw [← cross_anticomm, legendreLift4D_polygonForce_cross_bar_eq_zero hinc, neg_zero]
  have hdep : ¬ LinearIndependent ℝ ![x_v - x_u, F] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact hcross
  rw [LinearIndependent.pair_iff' hd, not_forall_not] at hdep
  obtain ⟨t, ht⟩ := hdep
  exact ⟨t, ht.symm⟩

/-- **Exact lever-arm total moment at `x_u`**: under Legendre incidence, the total moment of the
4D dual triangle equals `x_u ⨯₃ polygonForce tri`, so the internal bending and torsional moment at
`x_u` vanishes identically. -/
theorem legendreLift4D_polygonTotalMoment_eq_cross_left {g : Fin 3 → Fin 3 → ℝ} {φ : Fin 3 → ℝ}
    {x_u : Fin 3 → ℝ} {f_u : ℝ}
    (hu : ∀ k : Fin 3, g k ⬝ᵥ x_u - φ k = f_u) :
    polygonTotalMoment (⟨fun k ↦ legendreLift4D (g k) (φ k)⟩ : Polygon (Fin 4 → ℝ) 3) =
      x_u ⨯₃ polygonForce (⟨fun k ↦ legendreLift4D (g k) (φ k)⟩ : Polygon (Fin 4 → ℝ) 3) := by
  have h1 := legendre_sub_dot_eq_sub_phi hu 1
  have h2 := legendre_sub_dot_eq_sub_phi hu 2
  rw [polygonTotalMoment_three, polygonForce_three]
  simp only [proj3D_sub, proj3D_legendreLift4D, stressCoord_legendreLift4D, LinearMap.map_smul]
  rw [cross_cross_eq_smul_sub_smul', dotProduct_comm x_u (g 2 - g 0), h2, h1]

/-- **Exact lever-arm total moment at `x_v`**: under Legendre incidence along `(x_u, f_u) →
(x_v, f_v)`, the total moment of the 4D dual triangle also equals `x_v ⨯₃ polygonForce tri`. -/
theorem legendreLift4D_polygonTotalMoment_eq_cross_right {g : Fin 3 → Fin 3 → ℝ} {φ : Fin 3 → ℝ}
    {x_u x_v : Fin 3 → ℝ} {f_u f_v : ℝ}
    (hinc : ∀ k : Fin 3, g k ⬝ᵥ x_u - φ k = f_u ∧ g k ⬝ᵥ x_v - φ k = f_v) :
    polygonTotalMoment (⟨fun k ↦ legendreLift4D (g k) (φ k)⟩ : Polygon (Fin 4 → ℝ) 3) =
      x_v ⨯₃ polygonForce (⟨fun k ↦ legendreLift4D (g k) (φ k)⟩ : Polygon (Fin 4 → ℝ) 3) :=
  legendreLift4D_polygonTotalMoment_eq_cross_left (fun k ↦ (hinc k).2)

/-- Under Legendre incidence along `(x_u, f_u) → (x_v, f_v)`, the internal bending/torsional moment
`polygonInternalMomentAt` vanishes identically at every point `x` on the primal bar's affine line
`affineSpan ℝ {x_u, x_v}`. -/
theorem legendreLift4D_internalMoment_eq_zero_of_mem_affineSpan {g : Fin 3 → Fin 3 → ℝ}
    {φ : Fin 3 → ℝ} {x_u x_v x : Fin 3 → ℝ} {f_u f_v : ℝ}
    (hinc : ∀ k : Fin 3, g k ⬝ᵥ x_u - φ k = f_u ∧ g k ⬝ᵥ x_v - φ k = f_v)
    (hx : x ∈ affineSpan ℝ ({x_u, x_v} : Set (Fin 3 → ℝ))) :
    polygonInternalMomentAt
      (⟨fun k ↦ legendreLift4D (g k) (φ k)⟩ : Polygon (Fin 4 → ℝ) 3) x = 0 := by
  set tri : Polygon (Fin 4 → ℝ) 3 := ⟨fun k ↦ legendreLift4D (g k) (φ k)⟩
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [polygonInternalMomentAt_def, AffineMap.lineMap_apply_module', map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, ← cross_anticomm (polygonForce tri) (x_v - x_u),
    legendreLift4D_polygonForce_cross_bar_eq_zero hinc, neg_zero, smul_zero, zero_add,
    legendreLift4D_polygonTotalMoment_eq_cross_left (fun k ↦ (hinc k).1), sub_self]

/-- **4D Legendre stress-lifting reciprocity theorem**: if three dual nodes `(g k, φ k)` satisfy
the Legendre transform incidence relation along a primal bar `(x_u, f_u) → (x_v, f_v)`, then for
`tri := ⟨fun k ↦ legendreLift4D (g k) (φ k)⟩`:
1. Both dual triangle edges `g 1 - g 0` and `g 2 - g 0` are orthogonal to `x_v - x_u`, and
   `polygonForce tri ⨯₃ (x_v - x_u) = 0`.
2. `polygonTotalMoment tri = x_u ⨯₃ polygonForce tri` and
   `polygonTotalMoment tri = x_v ⨯₃ polygonForce tri` (zero internal moment at both ends). -/
theorem legendreLift4D_reciprocity {g : Fin 3 → Fin 3 → ℝ} {φ : Fin 3 → ℝ}
    {x_u x_v : Fin 3 → ℝ} {f_u f_v : ℝ}
    (hinc : ∀ k : Fin 3, g k ⬝ᵥ x_u - φ k = f_u ∧ g k ⬝ᵥ x_v - φ k = f_v) :
    let tri : Polygon (Fin 4 → ℝ) 3 := ⟨fun k ↦ legendreLift4D (g k) (φ k)⟩
    (g 1 - g 0) ⬝ᵥ (x_v - x_u) = 0 ∧
      (g 2 - g 0) ⬝ᵥ (x_v - x_u) = 0 ∧
      polygonForce tri ⨯₃ (x_v - x_u) = 0 ∧
      polygonTotalMoment tri = x_u ⨯₃ polygonForce tri ∧
      polygonTotalMoment tri = x_v ⨯₃ polygonForce tri :=
  ⟨legendre_edge_dot_bar_eq_zero hinc 1,
    legendre_edge_dot_bar_eq_zero hinc 2,
    legendreLift4D_polygonForce_cross_bar_eq_zero hinc,
    legendreLift4D_polygonTotalMoment_eq_cross_left (fun k ↦ (hinc k).1),
    legendreLift4D_polygonTotalMoment_eq_cross_right hinc⟩

/-- **Unit-cylinder benchmark witness**: on the upper rim $z = 1/2$ of the unit cylinder with
primal stress value $f = 1/4$, the bar from `x_u = (1, 0, 1/2)` to `x_v = (0, 1, 1/2)` misses the
origin, admits a Legendre-lifted 4D dual triangle carrying nonzero purely axial force and zero
internal moment, whereas projecting that same dual triangle to $\mathbf{h} = 0$ induces a strictly
nonzero internal moment. -/
theorem unitCylinderBar_legendre_and_3D_impossibility_witness :
    let x_u : Fin 3 → ℝ := ![1, 0, 1 / 2]
    let x_v : Fin 3 → ℝ := ![0, 1, 1 / 2]
    let g : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![1 / 4, 1 / 4, 0], ![0, 0, 1 / 2]]
    let φ : Fin 3 → ℝ := ![-1 / 4, 0, 0]
    let tri4D : Polygon (Fin 4 → ℝ) 3 := ⟨fun k ↦ legendreLift4D (g k) (φ k)⟩
    let tri3D : Polygon (Fin 4 → ℝ) 3 := ⟨fun k ↦ embed3D (g k) 0⟩
    x_u ≠ x_v ∧
      (0 : Fin 3 → ℝ) ∉ affineSpan ℝ ({x_u, x_v} : Set (Fin 3 → ℝ)) ∧
      (∀ k : Fin 3, g k ⬝ᵥ x_u - φ k = 1 / 4 ∧ g k ⬝ᵥ x_v - φ k = 1 / 4) ∧
      polygonForce tri4D = (-1 / 16 : ℝ) • (x_v - x_u) ∧
      polygonInternalMomentAt tri4D x_u = 0 ∧
      polygonForce tri3D = (-1 / 16 : ℝ) • (x_v - x_u) ∧
      polygonInternalMomentAt tri3D x_u ≠ 0 := by
  intro x_u x_v g φ tri4D tri3D
  have hne : x_u ≠ x_v := by
    intro h
    have h0 := congrFun h 0
    norm_num [x_u, x_v] at h0
  have hspan : (0 : Fin 3 → ℝ) ∉ affineSpan ℝ ({x_u, x_v} : Set (Fin 3 → ℝ)) := by
    intro h0
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h0
    have hz := congrFun hr 2
    norm_num [AffineMap.lineMap_apply_module', x_u, x_v] at hz
  have hinc : ∀ k : Fin 3, g k ⬝ᵥ x_u - φ k = 1 / 4 ∧ g k ⬝ᵥ x_v - φ k = 1 / 4 := by
    intro k
    fin_cases k <;> norm_num [g, φ, x_u, x_v, Matrix.vec3_dotProduct]
  have hF4 : polygonForce tri4D = (-1 / 16 : ℝ) • (x_v - x_u) := by
    rw [polygonForce_three]
    ext i
    fin_cases i <;> norm_num [tri4D, legendreLift4D, g, x_u, x_v, cross_apply]
  have hF3 : polygonForce tri3D = (-1 / 16 : ℝ) • (x_v - x_u) := by
    rw [polygonForce_three]
    ext i
    fin_cases i <;> norm_num [tri3D, g, x_u, x_v, cross_apply]
  refine ⟨hne, hspan, hinc, hF4, ?_, hF3, ?_⟩
  · exact legendreLift4D_internalMoment_eq_zero_of_mem_affineSpan hinc
      (left_mem_affineSpan_pair ℝ x_u x_v)
  · exact polygonInternalMomentAt_ne_zero_of_stressCoord_eq_zero hne hspan
      (fun i ↦ by simp [tri3D]) hF3 (by norm_num)

end Papers.arxiv_2603_12093
