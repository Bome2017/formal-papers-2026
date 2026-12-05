module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoto Morikawa, "A novel mathematical model
   of protein interactions (2): The mathematics behind the model", arXiv:2608.29086,
   https://arxiv.org/abs/2608.29086. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.FinCases

/-!
# Triangular Mesh Geometry on the Hyperplane $H_0 \subset \mathbb{R}^3$

Formalizes the equilateral triangular mesh $M_0 = H_0$ obtained by projecting the unit-cube
slant triangulation $\mathrm{Tri}(\mathbb{R}^3)$ onto the hyperplane
$H = \{(x, y, z) \in \mathbb{R}^3 \mid x + y + z = 0\}$, together with submeshes, edges,
boundaries, interiors, dual adjacency, geometric realizations, and the canonical hexagonal
tiling $A$.

## Main declarations

* `Space3`, `HyperplaneH`, `projH`: ambient $\mathbb{R}^3$, hyperplane $H$, and vertical
  projection $\pi : \mathbb{R}^3 \to H$.
* `FlatVertex`, `SlantTriangle`, `FlatTriangle`, `FlatEdge`: lattice vertices $\mathrm{Ver}(H_0)$,
  slant triangles $\mathrm{Tri}(\mathbb{R}^3)$, flat triangles $\mathrm{Tri}(H_0)$, and edges
  $\mathrm{Edge}(H_0)$.
* `Submesh`, `geomRegion`, `geomBd`, `geomInt`, `dualGraph`: submeshes, regions, boundaries,
  interiors, dual triangle adjacency graph, and injectivity of geometric realization
  (`geomRegion_injective`).
* `hexAround`, `tilingCenterAt`: $6$-triangle hexagons and the canonical hexagonal tiling $A$
  covering $\mathrm{Tri}(H_0)$.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`):
  * Section 2 (`def_mesh`, `def_submesh`, `$M_1 \cap M_2$`, `def_region`),
  * Section 3.1.1 (`$A$ and $|A|$`),
  * Section 3.2.2.2 (`$|M|$, $Bd(M)$, and $Int(M)$`),
  * Section 3.2.4.1 (`$Tri(\mathbf{R}^3)$`, `def_H0`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-- Ambient three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Constructs a point in `Space3` from three real coordinates. -/
def vec3 (x y z : ℝ) : Space3 :=
  WithLp.toLp 2 fun i => match i with
    | 0 => x
    | 1 => y
    | 2 => z

@[simp]
lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

@[simp]
lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

@[simp]
lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma space3_ext {p q : Space3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i <;> assumption

/-- Embeds an integer lattice point $(l, m, n) \in \mathbb{Z}^3$ into `Space3`. -/
def latticePt (v : ℤ × ℤ × ℤ) : Space3 :=
  vec3 v.1 v.2.1 v.2.2

@[simp]
lemma latticePt_zero (v : ℤ × ℤ × ℤ) : latticePt v 0 = (v.1 : ℝ) := rfl

@[simp]
lemma latticePt_one (v : ℤ × ℤ × ℤ) : latticePt v 1 = (v.2.1 : ℝ) := rfl

@[simp]
lemma latticePt_two (v : ℤ × ℤ × ℤ) : latticePt v 2 = (v.2.2 : ℝ) := rfl

/-- The hyperplane $H = \{(x, y, z) \in \mathbb{R}^3 \mid x + y + z = 0\}$. -/
def HyperplaneH : Set Space3 :=
  {p | p 0 + p 1 + p 2 = 0}

lemma mem_hyperplaneH_iff (p : Space3) : p ∈ HyperplaneH ↔ p 0 + p 1 + p 2 = 0 :=
  Iff.rfl

/-- Vertical projection $\pi : \mathbb{R}^3 \to H$ along the $(1, 1, 1)$ direction. -/
noncomputable def projH (p : Space3) : Space3 :=
  vec3 ((2 * p 0 - p 1 - p 2) / 3)
    ((-p 0 + 2 * p 1 - p 2) / 3)
    ((-p 0 - p 1 + 2 * p 2) / 3)

@[simp]
lemma projH_mem_hyperplaneH (p : Space3) : projH p ∈ HyperplaneH := by
  simp only [mem_hyperplaneH_iff, projH, vec3_zero, vec3_one, vec3_two]
  ring

@[simp]
lemma projH_idempotent (p : Space3) : projH (projH p) = projH p := by
  apply space3_ext <;> simp only [projH, vec3_zero, vec3_one, vec3_two] <;> ring

lemma projH_eq_iff (p q : Space3) :
    projH p = projH q ↔ ∃ t : ℝ, q = p + vec3 t t t := by
  constructor
  · intro h
    refine ⟨q 0 - p 0, ?_⟩
    have h0 := congrArg (fun x : Space3 => x 0) h
    have h1 := congrArg (fun x : Space3 => x 1) h
    have h2 := congrArg (fun x : Space3 => x 2) h
    simp only [projH, vec3_zero, vec3_one, vec3_two] at h0 h1 h2
    apply space3_ext <;> simp only [PiLp.add_apply, vec3_zero, vec3_one, vec3_two] <;> linarith
  · rintro ⟨t, rfl⟩
    apply space3_ext <;> simp only [projH, PiLp.add_apply, vec3_zero, vec3_one, vec3_two] <;> ring

lemma projH_latticePt_eq_iff (v w : ℤ × ℤ × ℤ) :
    projH (latticePt v) = projH (latticePt w) ↔
      ∃ k : ℤ, w = (v.1 + k, v.2.1 + k, v.2.2 + k) := by
  constructor
  · intro h
    have h0 := congrArg (fun x : Space3 => x 0) h
    have h1 := congrArg (fun x : Space3 => x 1) h
    have h2 := congrArg (fun x : Space3 => x 2) h
    simp only [projH, latticePt, vec3_zero, vec3_one, vec3_two] at h0 h1 h2
    refine ⟨w.1 - v.1, ?_⟩
    have e1 : (w.2.1 : ℝ) = (v.2.1 : ℝ) + ((w.1 : ℝ) - (v.1 : ℝ)) := by linarith
    have e2 : (w.2.2 : ℝ) = (v.2.2 : ℝ) + ((w.1 : ℝ) - (v.1 : ℝ)) := by linarith
    have e1z : w.2.1 = v.2.1 + (w.1 - v.1) := by exact_mod_cast e1
    have e2z : w.2.2 = v.2.2 + (w.1 - v.1) := by exact_mod_cast e2
    ext <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    apply space3_ext <;> simp only [projH, latticePt, vec3_zero, vec3_one, vec3_two] <;>
      push_cast <;> ring

/-- A vertex of the projected flat mesh $H_0$, canonically parameterized by $(l - n, m - n)$. -/
@[ext]
structure FlatVertex where
  /-- First lattice coordinate $l - n$. -/
  x : ℤ
  /-- Second lattice coordinate $m - n$. -/
  y : ℤ
  deriving DecidableEq, Repr

/-- Geometric realization of a `FlatVertex` in $H \subset \mathbb{R}^3$. -/
noncomputable def FlatVertex.toSpace3 (v : FlatVertex) : Space3 :=
  projH (latticePt (v.x, v.y, 0))

/-- Projects an integer point in $\mathbb{Z}^3$ to its `FlatVertex` in $H_0$. -/
def projFlatVertex (v : ℤ × ℤ × ℤ) : FlatVertex :=
  ⟨v.1 - v.2.2, v.2.1 - v.2.2⟩

@[simp]
lemma projFlatVertex_toSpace3 (v : ℤ × ℤ × ℤ) :
    (projFlatVertex v).toSpace3 = projH (latticePt v) := by
  rw [FlatVertex.toSpace3, projH_latticePt_eq_iff]
  refine ⟨v.2.2, ?_⟩
  simp [projFlatVertex]

lemma FlatVertex.toSpace3_mem_H (v : FlatVertex) : v.toSpace3 ∈ HyperplaneH :=
  projH_mem_hyperplaneH _

lemma FlatVertex.toSpace3_injective : Function.Injective FlatVertex.toSpace3 := by
  intro u v h
  rw [FlatVertex.toSpace3, FlatVertex.toSpace3, projH_latticePt_eq_iff] at h
  rcases h with ⟨k, hk⟩
  have hk0 : v.x = u.x + k := by simpa using congrArg Prod.fst hk
  have hk1 : v.y = u.y + k := by simpa using congrArg (fun p => p.2.1) hk
  have hk2 : (0 : ℤ) = 0 + k := by simpa using congrArg (fun p => p.2.2) hk
  have hk_zero : k = 0 := by omega
  subst hk_zero
  ext <;> omega

lemma range_flatVertex_toSpace3 :
    Set.range FlatVertex.toSpace3 = {p | ∃ v : ℤ × ℤ × ℤ, p = projH (latticePt v)} := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(v.x, v.y, 0), rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨projFlatVertex v, projFlatVertex_toSpace3 v⟩

/-- Linear coordinate map `Space3 →ₗ[ℝ] (ℝ × ℝ)` sending `p` to `(p 0 - p 2, p 1 - p 2)`. -/
def toGrid2 : Space3 →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p 0 - p 2, p 1 - p 2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

@[simp]
lemma toGrid2_toSpace3 (v : FlatVertex) : toGrid2 v.toSpace3 = ((v.x : ℝ), (v.y : ℝ)) := by
  simp only [toGrid2, LinearMap.coe_mk, AddHom.coe_mk, FlatVertex.toSpace3, projH, latticePt,
    vec3_zero, vec3_one, vec3_two]
  ext <;> simp <;> ring

@[simp]
lemma toGrid2_projH (p : Space3) : toGrid2 (projH p) = toGrid2 p := by
  simp only [toGrid2, LinearMap.coe_mk, AddHom.coe_mk, projH, vec3_zero, vec3_one, vec3_two]
  ext <;> simp <;> ring

/-- The six slant triangle types around a base lattice point $O = (l, m, n)$ in a unit cube. -/
inductive SlantKind where
  | oab
  | obc
  | ocd
  | ode
  | oef
  | ofa
  deriving DecidableEq, Repr

/-- A slant triangle in $\mathrm{Tri}(\mathbb{R}^3)$ based at `(l, m, n) ∈ ℤ³`. -/
@[ext]
structure SlantTriangle where
  /-- Base vertex $O = (l, m, n)$. -/
  base : ℤ × ℤ × ℤ
  /-- One of the six cyclic triangles $OAB, OBC, OCD, ODE, OEF, OFA$. -/
  kind : SlantKind
  deriving DecidableEq, Repr

/-- Ordered triple of integer vertices `(P, Q, R)` of a `SlantTriangle`. -/
def SlantTriangle.vertices (s : SlantTriangle) : Fin 3 → ℤ × ℤ × ℤ :=
  let (l, m, n) := s.base
  let O := (l, m, n)
  let A := (l + 1, m, n)
  let B := (l + 1, m + 1, n)
  let C := (l, m + 1, n)
  let D := (l, m + 1, n + 1)
  let E := (l, m, n + 1)
  let F := (l + 1, m, n + 1)
  match s.kind with
  | .oab => ![O, A, B]
  | .obc => ![O, B, C]
  | .ocd => ![O, C, D]
  | .ode => ![O, D, E]
  | .oef => ![O, E, F]
  | .ofa => ![O, F, A]

/-- Unordered 3-element vertex set of a `SlantTriangle`. -/
def SlantTriangle.vertexSet (s : SlantTriangle) : Finset (ℤ × ℤ × ℤ) :=
  {s.vertices 0, s.vertices 1, s.vertices 2}

/-- Shifts a `SlantTriangle` by $(k, k, k) \in \mathbb{Z}^3$. -/
def SlantTriangle.shift (k : ℤ) (s : SlantTriangle) : SlantTriangle :=
  ⟨(s.base.1 + k, s.base.2.1 + k, s.base.2.2 + k), s.kind⟩

/-- A flat triangle in $\mathrm{Tri}(H_0)$: either $T_+(x, y)$ (`up = true`) or
$T_-(x, y)$ (`up = false`). -/
@[ext]
structure FlatTriangle where
  /-- First coordinate of the lower-left vertex. -/
  x : ℤ
  /-- Second coordinate of the lower-left vertex. -/
  y : ℤ
  /-- `true` for $T_+(x, y) = \{(x,y), (x+1,y), (x+1,y+1)\}$, `false` for $T_-(x, y)$. -/
  up : Bool
  deriving DecidableEq, Repr

/-- Canonical ordered vertices of a `FlatTriangle` (counterclockwise in $(x, y)$-coordinates). -/
def FlatTriangle.vertices (t : FlatTriangle) : Fin 3 → FlatVertex :=
  if t.up then
    ![⟨t.x, t.y⟩, ⟨t.x + 1, t.y⟩, ⟨t.x + 1, t.y + 1⟩]
  else
    ![⟨t.x, t.y⟩, ⟨t.x + 1, t.y + 1⟩, ⟨t.x, t.y + 1⟩]

@[simp]
lemma FlatTriangle.vertices_zero (t : FlatTriangle) : t.vertices 0 = ⟨t.x, t.y⟩ := by
  cases h : t.up <;> simp [FlatTriangle.vertices, h]

@[simp]
lemma FlatTriangle.vertices_one (t : FlatTriangle) :
    t.vertices 1 = if t.up then ⟨t.x + 1, t.y⟩ else ⟨t.x + 1, t.y + 1⟩ := by
  cases h : t.up <;> simp [FlatTriangle.vertices, h]

@[simp]
lemma FlatTriangle.vertices_two (t : FlatTriangle) :
    t.vertices 2 = if t.up then ⟨t.x + 1, t.y + 1⟩ else ⟨t.x, t.y + 1⟩ := by
  cases h : t.up <;> simp [FlatTriangle.vertices, h]

/-- Unordered 3-element vertex `Finset` of a `FlatTriangle`. -/
def FlatTriangle.vertexSet (t : FlatTriangle) : Finset FlatVertex :=
  {t.vertices 0, t.vertices 1, t.vertices 2}

@[simp]
lemma FlatTriangle.mem_vertexSet_iff (t : FlatTriangle) (v : FlatVertex) :
    v ∈ t.vertexSet ↔
      if t.up then v = ⟨t.x, t.y⟩ ∨ v = ⟨t.x + 1, t.y⟩ ∨ v = ⟨t.x + 1, t.y + 1⟩
      else v = ⟨t.x, t.y⟩ ∨ v = ⟨t.x + 1, t.y + 1⟩ ∨ v = ⟨t.x, t.y + 1⟩ := by
  cases h : t.up <;> simp [FlatTriangle.vertexSet, h]

lemma FlatTriangle.mem_vertexSet_up {x y : ℤ} {v : FlatVertex} :
    v ∈ (⟨x, y, true⟩ : FlatTriangle).vertexSet ↔
      v = ⟨x, y⟩ ∨ v = ⟨x + 1, y⟩ ∨ v = ⟨x + 1, y + 1⟩ := by
  simp

lemma FlatTriangle.mem_vertexSet_down {x y : ℤ} {v : FlatVertex} :
    v ∈ (⟨x, y, false⟩ : FlatTriangle).vertexSet ↔
      v = ⟨x, y⟩ ∨ v = ⟨x + 1, y + 1⟩ ∨ v = ⟨x, y + 1⟩ := by
  simp

lemma FlatTriangle.card_vertexSet (t : FlatTriangle) : t.vertexSet.card = 3 := by
  cases h : t.up <;> simp [FlatTriangle.vertexSet, h]

lemma FlatTriangle.vertexSet_inj : Function.Injective FlatTriangle.vertexSet := by
  intro t₁ t₂ h
  have hmem : ∀ v, v ∈ t₁.vertexSet ↔ v ∈ t₂.vertexSet := fun v => by rw [h]
  rcases t₁ with ⟨x₁, y₁, u₁⟩
  rcases t₂ with ⟨x₂, y₂, u₂⟩
  cases u₁ <;> cases u₂
  · have ha := (hmem ⟨x₁, y₁⟩).mp (mem_vertexSet_down.mpr (Or.inl rfl))
    have hb := (hmem ⟨x₁ + 1, y₁ + 1⟩).mp (mem_vertexSet_down.mpr (Or.inr (Or.inl rfl)))
    have hc := (hmem ⟨x₁, y₁ + 1⟩).mp (mem_vertexSet_down.mpr (Or.inr (Or.inr rfl)))
    simp only [mem_vertexSet_down, FlatVertex.ext_iff] at ha hb hc
    ext <;> simp <;> omega
  · have ha := (hmem ⟨x₁, y₁⟩).mp (mem_vertexSet_down.mpr (Or.inl rfl))
    have hb := (hmem ⟨x₁ + 1, y₁ + 1⟩).mp (mem_vertexSet_down.mpr (Or.inr (Or.inl rfl)))
    have hc := (hmem ⟨x₁, y₁ + 1⟩).mp (mem_vertexSet_down.mpr (Or.inr (Or.inr rfl)))
    simp only [mem_vertexSet_up, FlatVertex.ext_iff] at ha hb hc
    exfalso; omega
  · have ha := (hmem ⟨x₁, y₁⟩).mp (mem_vertexSet_up.mpr (Or.inl rfl))
    have hb := (hmem ⟨x₁ + 1, y₁⟩).mp (mem_vertexSet_up.mpr (Or.inr (Or.inl rfl)))
    have hc := (hmem ⟨x₁ + 1, y₁ + 1⟩).mp (mem_vertexSet_up.mpr (Or.inr (Or.inr rfl)))
    simp only [mem_vertexSet_down, FlatVertex.ext_iff] at ha hb hc
    exfalso; omega
  · have ha := (hmem ⟨x₁, y₁⟩).mp (mem_vertexSet_up.mpr (Or.inl rfl))
    have hb := (hmem ⟨x₁ + 1, y₁⟩).mp (mem_vertexSet_up.mpr (Or.inr (Or.inl rfl)))
    have hc := (hmem ⟨x₁ + 1, y₁ + 1⟩).mp (mem_vertexSet_up.mpr (Or.inr (Or.inr rfl)))
    simp only [mem_vertexSet_up, FlatVertex.ext_iff] at ha hb hc
    ext <;> simp <;> omega

/-- Projects a `SlantTriangle` in $\mathrm{Tri}(\mathbb{R}^3)$ onto `FlatTriangle` in
$\mathrm{Tri}(H_0)$. -/
def FlatTriangle.proj (s : SlantTriangle) : FlatTriangle :=
  let x := s.base.1 - s.base.2.2
  let y := s.base.2.1 - s.base.2.2
  match s.kind with
  | .oab => ⟨x, y, true⟩
  | .obc => ⟨x, y, false⟩
  | .ocd => ⟨x - 1, y, true⟩
  | .ode => ⟨x - 1, y - 1, false⟩
  | .oef => ⟨x - 1, y - 1, true⟩
  | .ofa => ⟨x, y - 1, false⟩

lemma FlatTriangle.proj_vertexSet (s : SlantTriangle) :
    s.vertexSet.image projFlatVertex = (FlatTriangle.proj s).vertexSet := by
  rcases s with ⟨⟨l, m, n⟩, k⟩
  cases k <;>
  · ext v
    simp only [SlantTriangle.vertexSet, SlantTriangle.vertices, FlatTriangle.proj,
      FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte, Finset.image_insert,
      Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton, projFlatVertex,
      FlatVertex.ext_iff]
    dsimp
    omega

lemma FlatTriangle.proj_surjective : Function.Surjective FlatTriangle.proj := by
  rintro ⟨x, y, (_ | _)⟩
  · exact ⟨⟨(x, y, 0), .obc⟩, by simp [FlatTriangle.proj]⟩
  · exact ⟨⟨(x, y, 0), .oab⟩, by simp [FlatTriangle.proj]⟩

/-- Geometric closed triangle in $H \subset \mathbb{R}^3$ spanned by a `FlatTriangle`. -/
noncomputable def FlatTriangle.geom (t : FlatTriangle) : Set Space3 :=
  convexHull ℝ (FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex))

/-- Barycenter of a `FlatTriangle` in $H \subset \mathbb{R}^3$. -/
noncomputable def FlatTriangle.barycenter (t : FlatTriangle) : Space3 :=
  (1 / 3 : ℝ) • ((t.vertices 0).toSpace3 + (t.vertices 1).toSpace3 + (t.vertices 2).toSpace3)

lemma FlatTriangle.barycenter_mem_geom (t : FlatTriangle) : t.barycenter ∈ t.geom := by
  rw [FlatTriangle.geom]
  have hmem : ∀ i : Fin 3, (t.vertices i).toSpace3 ∈
      FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex) := fun i =>
    ⟨t.vertices i, by fin_cases i <;> simp [FlatTriangle.vertexSet], rfl⟩
  have h01 : (1 / 2 : ℝ) • (t.vertices 0).toSpace3 + (1 / 2 : ℝ) • (t.vertices 1).toSpace3 ∈
      convexHull ℝ (FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex)) :=
    (convex_convexHull _ _) (subset_convexHull _ _ (hmem 0))
      (subset_convexHull _ _ (hmem 1)) (by norm_num) (by norm_num) (by norm_num)
  have h012 : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (t.vertices 0).toSpace3 +
      (1 / 2 : ℝ) • (t.vertices 1).toSpace3) + (1 / 3 : ℝ) • (t.vertices 2).toSpace3 ∈
      convexHull ℝ (FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex)) :=
    (convex_convexHull _ _) h01 (subset_convexHull _ _ (hmem 2))
      (by norm_num) (by norm_num) (by norm_num)
  convert h012 using 1
  simp only [FlatTriangle.barycenter, smul_add, smul_smul]
  norm_num

lemma toGrid2_barycenter (t : FlatTriangle) :
    toGrid2 t.barycenter =
      if t.up then ((t.x : ℝ) + 2 / 3, (t.y : ℝ) + 1 / 3)
      else ((t.x : ℝ) + 1 / 3, (t.y : ℝ) + 2 / 3) := by
  cases h : t.up <;>
  · simp only [FlatTriangle.barycenter, FlatTriangle.vertices, h, Bool.false_eq_true, ↓reduceIte,
      map_smul, map_add, toGrid2_toSpace3, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    ext <;> push_cast <;> ring

lemma toGrid2_mem_geom_bounds {t : FlatTriangle} {p : Space3} (hp : p ∈ t.geom) :
    let u := (toGrid2 p).1
    let v := (toGrid2 p).2
    (t.x : ℝ) ≤ u ∧ u ≤ (t.x : ℝ) + 1 ∧ (t.y : ℝ) ≤ v ∧ v ≤ (t.y : ℝ) + 1 ∧
      (if t.up then v - (t.y : ℝ) ≤ u - (t.x : ℝ) else u - (t.x : ℝ) ≤ v - (t.y : ℝ)) := by
  have himg : toGrid2 p ∈ convexHull ℝ (toGrid2 '' (FlatVertex.toSpace3 ''
      (t.vertexSet : Set FlatVertex))) := by
    rw [← LinearMap.image_convexHull]
    exact Set.mem_image_of_mem _ hp
  set S : Set (ℝ × ℝ) := {q | (t.x : ℝ) ≤ q.1 ∧ q.1 ≤ (t.x : ℝ) + 1 ∧
    (t.y : ℝ) ≤ q.2 ∧ q.2 ≤ (t.y : ℝ) + 1 ∧
    (if t.up then q.2 - (t.y : ℝ) ≤ q.1 - (t.x : ℝ) else q.1 - (t.x : ℝ) ≤ q.2 - (t.y : ℝ))}
  have hconv : Convex ℝ S := by
    intro a ha b hb α β hα hβ hαβ
    rcases ha with ⟨ha1, ha2, ha3, ha4, ha5⟩
    rcases hb with ⟨hb1, hb2, hb3, hb4, hb5⟩
    simp only [S, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    have htx : α * (t.x : ℝ) + β * (t.x : ℝ) = (t.x : ℝ) := by
      calc α * (t.x : ℝ) + β * (t.x : ℝ) = (α + β) * (t.x : ℝ) := by ring
        _ = 1 * (t.x : ℝ) := by rw [hαβ]
        _ = (t.x : ℝ) := one_mul _
    have hty : α * (t.y : ℝ) + β * (t.y : ℝ) = (t.y : ℝ) := by
      calc α * (t.y : ℝ) + β * (t.y : ℝ) = (α + β) * (t.y : ℝ) := by ring
        _ = 1 * (t.y : ℝ) := by rw [hαβ]
        _ = (t.y : ℝ) := one_mul _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · cases hu : t.up <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at ha5 hb5 ⊢ <;> nlinarith
  have hsub : toGrid2 '' (FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex)) ⊆ S := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    cases hu : t.up
    · simp only [Finset.mem_coe, FlatTriangle.mem_vertexSet_iff, hu, Bool.false_eq_true,
        ↓reduceIte] at hw
      rcases hw with rfl | rfl | rfl <;>
      · simp only [S, Set.mem_ofPred_eq, toGrid2_toSpace3, hu, Bool.false_eq_true, ↓reduceIte]
        push_cast
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [Finset.mem_coe, FlatTriangle.mem_vertexSet_iff, hu, ↓reduceIte] at hw
      rcases hw with rfl | rfl | rfl <;>
      · simp only [S, Set.mem_ofPred_eq, toGrid2_toSpace3, hu, ↓reduceIte]
        push_cast
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  exact convexHull_min hsub hconv himg

lemma FlatTriangle.barycenter_mem_geom_iff (t₁ t₂ : FlatTriangle) :
    t₁.barycenter ∈ t₂.geom ↔ t₁ = t₂ := by
  constructor
  · intro h
    have hb := toGrid2_mem_geom_bounds h
    rw [toGrid2_barycenter] at hb
    cases h1 : t₁.up <;> cases h2 : t₂.up <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hb
    · rcases hb with ⟨hxa, hxb, hya, hyb, _⟩
      have hx1 : t₂.x ≤ t₁.x :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₂.x : ℝ) < (t₁.x : ℝ) + 1))
      have hx2 : t₁.x ≤ t₂.x :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₁.x : ℝ) < (t₂.x : ℝ) + 1))
      have hy1 : t₂.y ≤ t₁.y :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₂.y : ℝ) < (t₁.y : ℝ) + 1))
      have hy2 : t₁.y ≤ t₂.y :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₁.y : ℝ) < (t₂.y : ℝ) + 1))
      exact FlatTriangle.ext (by omega) (by omega) (by rw [h1, h2])
    · rcases hb with ⟨hxa, hxb, hya, hyb, huv⟩
      have hx1 : t₂.x ≤ t₁.x :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₂.x : ℝ) < (t₁.x : ℝ) + 1))
      have hx2 : t₁.x ≤ t₂.x :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₁.x : ℝ) < (t₂.x : ℝ) + 1))
      have hy1 : t₂.y ≤ t₁.y :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₂.y : ℝ) < (t₁.y : ℝ) + 1))
      have hy2 : t₁.y ≤ t₂.y :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₁.y : ℝ) < (t₂.y : ℝ) + 1))
      have hx : t₁.x = t₂.x := by omega
      have hy : t₁.y = t₂.y := by omega
      rw [hx, hy] at huv
      linarith
    · rcases hb with ⟨hxa, hxb, hya, hyb, huv⟩
      have hx1 : t₂.x ≤ t₁.x :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₂.x : ℝ) < (t₁.x : ℝ) + 1))
      have hx2 : t₁.x ≤ t₂.x :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₁.x : ℝ) < (t₂.x : ℝ) + 1))
      have hy1 : t₂.y ≤ t₁.y :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₂.y : ℝ) < (t₁.y : ℝ) + 1))
      have hy2 : t₁.y ≤ t₂.y :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₁.y : ℝ) < (t₂.y : ℝ) + 1))
      have hx : t₁.x = t₂.x := by omega
      have hy : t₁.y = t₂.y := by omega
      rw [hx, hy] at huv
      linarith
    · rcases hb with ⟨hxa, hxb, hya, hyb, _⟩
      have hx1 : t₂.x ≤ t₁.x :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₂.x : ℝ) < (t₁.x : ℝ) + 1))
      have hx2 : t₁.x ≤ t₂.x :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₁.x : ℝ) < (t₂.x : ℝ) + 1))
      have hy1 : t₂.y ≤ t₁.y :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₂.y : ℝ) < (t₁.y : ℝ) + 1))
      have hy2 : t₁.y ≤ t₂.y :=
        Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (t₁.y : ℝ) < (t₂.y : ℝ) + 1))
      exact FlatTriangle.ext (by omega) (by omega) (by rw [h1, h2])
  · rintro rfl
    exact t₁.barycenter_mem_geom

/-- Adjacency predicate for two vertices forming an edge of $\mathrm{Edge}(H_0)$. -/
def IsMeshEdge (u v : FlatVertex) : Prop :=
  (v.x - u.x, v.y - u.y) ∈
    ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ))

instance instDecidableIsMeshEdge (u v : FlatVertex) : Decidable (IsMeshEdge u v) :=
  inferInstanceAs (Decidable ((v.x - u.x, v.y - u.y) ∈
    ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ))))

lemma isMeshEdge_symm : Std.Symm IsMeshEdge := ⟨by
  intro u v h
  simp only [IsMeshEdge, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  omega⟩

lemma isMeshEdge_irrefl (u : FlatVertex) : ¬ IsMeshEdge u u := by
  simp [IsMeshEdge]

/-- An undirected edge in $\mathrm{Edge}(H_0)$. -/
@[ext]
structure FlatEdge where
  /-- Underlying unordered pair of adjacent `FlatVertex` endpoints. -/
  pair : Sym2 FlatVertex
  /-- Proof that the two endpoints are adjacent in the triangular mesh. -/
  isEdge : pair ∈ Sym2.fromRel isMeshEdge_symm
  deriving DecidableEq

/-- Constructs a `FlatEdge` from an unordered pair of adjacent `FlatVertex` elements. -/
def mkFlatEdge {u v : FlatVertex} (h : IsMeshEdge u v) : FlatEdge :=
  ⟨s(u, v), Sym2.fromRel_prop.mpr h⟩

/-- The two endpoints of a `FlatEdge` as a `Finset FlatVertex` of cardinality $2$. -/
def FlatEdge.vertexSet (e : FlatEdge) : Finset FlatVertex :=
  Sym2.toFinset e.pair

lemma FlatEdge.mem_vertexSet_iff {e : FlatEdge} {v : FlatVertex} :
    v ∈ e.vertexSet ↔ v ∈ e.pair := by
  simp [FlatEdge.vertexSet]

lemma FlatEdge.not_isDiag (e : FlatEdge) : ¬ e.pair.IsDiag := by
  rcases e with ⟨⟨u, v⟩, h⟩
  rw [Sym2.fromRel_prop] at h
  intro hd
  rw [Sym2.mk_isDiag_iff] at hd
  subst hd
  exact isMeshEdge_irrefl u h

lemma FlatEdge.card_vertexSet (e : FlatEdge) : e.vertexSet.card = 2 := by
  rcases e with ⟨⟨u, v⟩, h⟩
  rw [Sym2.fromRel_prop] at h
  have hne : u ≠ v := by
    intro h_eq
    subst h_eq
    exact isMeshEdge_irrefl u h
  simp [FlatEdge.vertexSet, Sym2.toFinset_mk_eq, Finset.card_pair hne]

lemma FlatEdge.ext_vertexSet {e₁ e₂ : FlatEdge} (h : e₁.vertexSet = e₂.vertexSet) : e₁ = e₂ := by
  apply FlatEdge.ext
  have h1 := e₁.not_isDiag
  have h2 := e₂.not_isDiag
  rcases e₁ with ⟨⟨u₁, v₁⟩, _⟩
  rcases e₂ with ⟨⟨u₂, v₂⟩, _⟩
  have hne1 : u₁ ≠ v₁ := fun h_eq => h1 (Sym2.mk_isDiag_iff.mpr h_eq)
  simp only [FlatEdge.vertexSet, Sym2.toFinset_mk_eq] at h
  have hu : u₁ ∈ ({u₂, v₂} : Finset FlatVertex) := h ▸ by simp
  have hv : v₁ ∈ ({u₂, v₂} : Finset FlatVertex) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl hne1
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne1

/-- Geometric line segment of a `FlatEdge` in $H \subset \mathbb{R}^3$. -/
noncomputable def FlatEdge.geom (e : FlatEdge) : Set Space3 :=
  convexHull ℝ (FlatVertex.toSpace3 '' (e.vertexSet : Set FlatVertex))

/-- The three edges of a `FlatTriangle`. -/
def FlatTriangle.edges (t : FlatTriangle) : Finset FlatEdge :=
  if t.up then
    { mkFlatEdge (u := ⟨t.x, t.y⟩) (v := ⟨t.x + 1, t.y⟩) (by simp [IsMeshEdge]),
      mkFlatEdge (u := ⟨t.x + 1, t.y⟩) (v := ⟨t.x + 1, t.y + 1⟩) (by simp [IsMeshEdge]),
      mkFlatEdge (u := ⟨t.x + 1, t.y + 1⟩) (v := ⟨t.x, t.y⟩) (by simp [IsMeshEdge]) }
  else
    { mkFlatEdge (u := ⟨t.x, t.y⟩) (v := ⟨t.x + 1, t.y + 1⟩) (by simp [IsMeshEdge]),
      mkFlatEdge (u := ⟨t.x + 1, t.y + 1⟩) (v := ⟨t.x, t.y + 1⟩) (by simp [IsMeshEdge]),
      mkFlatEdge (u := ⟨t.x, t.y + 1⟩) (v := ⟨t.x, t.y⟩) (by simp [IsMeshEdge]) }

lemma FlatTriangle.mem_edges_iff {t : FlatTriangle} {e : FlatEdge} :
    e ∈ t.edges ↔ e.vertexSet ⊆ t.vertexSet := by
  constructor
  · intro he
    cases hu : t.up <;>
    · simp only [FlatTriangle.edges, hu, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
      · intro w hw
        simp only [FlatEdge.vertexSet, mkFlatEdge, Sym2.toFinset_mk_eq, Finset.mem_insert,
          Finset.mem_singleton] at hw
        simp only [FlatTriangle.mem_vertexSet_iff, hu, Bool.false_eq_true, ↓reduceIte]
        rcases hw with rfl | rfl <;> simp
  · intro hsub
    rcases e with ⟨⟨u, v⟩, huv⟩
    rw [Sym2.fromRel_prop] at huv
    have hu_mem : u ∈ t.vertexSet := hsub (by simp [FlatEdge.vertexSet])
    have hv_mem : v ∈ t.vertexSet := hsub (by simp [FlatEdge.vertexSet])
    have hne : u ≠ v := fun h_eq => by subst h_eq; exact isMeshEdge_irrefl u huv
    cases ht : t.up <;>
    · simp only [FlatTriangle.mem_vertexSet_iff, ht, Bool.false_eq_true,
        ↓reduceIte] at hu_mem hv_mem
      simp only [FlatTriangle.edges, ht, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton]
      rcases hu_mem with rfl | rfl | rfl <;> rcases hv_mem with rfl | rfl | rfl
      · exact absurd rfl hne
      · left; apply FlatEdge.ext; exact rfl
      · right; right; apply FlatEdge.ext; exact Sym2.eq_swap
      · left; apply FlatEdge.ext; exact Sym2.eq_swap
      · exact absurd rfl hne
      · right; left; apply FlatEdge.ext; exact rfl
      · right; right; apply FlatEdge.ext; exact rfl
      · right; left; apply FlatEdge.ext; exact Sym2.eq_swap
      · exact absurd rfl hne

lemma FlatTriangle.card_edges (t : FlatTriangle) : t.edges.card = 3 := by
  cases h : t.up <;> simp only [FlatTriangle.edges, h, Bool.false_eq_true, ↓reduceIte]
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, FlatEdge.ext_iff, mkFlatEdge, Sym2.eq_iff,
        FlatVertex.ext_iff]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, FlatEdge.ext_iff, mkFlatEdge,
        Sym2.eq_iff, FlatVertex.ext_iff]
      omega
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, FlatEdge.ext_iff, mkFlatEdge, Sym2.eq_iff,
        FlatVertex.ext_iff]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, FlatEdge.ext_iff, mkFlatEdge,
        Sym2.eq_iff, FlatVertex.ext_iff]
      omega

lemma FlatEdge.geom_subset_tri {t : FlatTriangle} {e : FlatEdge} (he : e ∈ t.edges) :
    e.geom ⊆ t.geom := by
  apply convexHull_mono
  apply Set.image_mono
  exact Finset.coe_subset.mpr (FlatTriangle.mem_edges_iff.mp he)

/-- Returns the unique other `FlatTriangle` sharing `e` with `t`, if `e ∈ t.edges`. -/
def FlatEdge.otherTriangle (e : FlatEdge) (t : FlatTriangle) : FlatTriangle :=
  if e = mkFlatEdge (u := ⟨t.x, t.y⟩) (v := ⟨t.x + 1, t.y⟩) (by simp [IsMeshEdge]) then
    ⟨t.x, t.y - 1, false⟩
  else if e = mkFlatEdge (u := ⟨t.x + 1, t.y⟩) (v := ⟨t.x + 1, t.y + 1⟩) (by simp [IsMeshEdge]) then
    ⟨t.x + 1, t.y, false⟩
  else if e = mkFlatEdge (u := ⟨t.x, t.y⟩) (v := ⟨t.x + 1, t.y + 1⟩) (by simp [IsMeshEdge]) then
    ⟨t.x, t.y, !t.up⟩
  else if e = mkFlatEdge (u := ⟨t.x, t.y + 1⟩) (v := ⟨t.x + 1, t.y + 1⟩) (by simp [IsMeshEdge]) then
    ⟨t.x, t.y + 1, true⟩
  else
    ⟨t.x - 1, t.y, true⟩

lemma FlatEdge.otherTriangle_ne {t : FlatTriangle} {e : FlatEdge} (he : e ∈ t.edges) :
    e.otherTriangle t ≠ t := by
  rcases t with ⟨tx, ty, (_ | _)⟩ <;>
  · simp only [FlatTriangle.edges, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
    · simp only [FlatEdge.otherTriangle, Bool.not_true, Bool.not_false]
      repeat (split_ifs <;> simp_all [mkFlatEdge, FlatEdge.ext_iff, FlatVertex.ext_iff,
        FlatTriangle.ext_iff])

lemma FlatEdge.mem_otherTriangle_edges {t : FlatTriangle} {e : FlatEdge} (he : e ∈ t.edges) :
    e ∈ (e.otherTriangle t).edges := by
  rcases t with ⟨tx, ty, (_ | _)⟩ <;>
  · simp only [FlatTriangle.edges, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
    · rw [FlatTriangle.mem_edges_iff]
      intro w hw
      simp only [FlatEdge.vertexSet, mkFlatEdge, Sym2.toFinset_mk_eq, Finset.mem_insert,
        Finset.mem_singleton] at hw
      simp only [FlatEdge.otherTriangle, Bool.not_true, Bool.not_false]
      split_ifs <;>
      · simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
          FlatVertex.ext_iff]
        rcases hw with rfl | rfl <;> dsimp only <;>
          simp_all [mkFlatEdge, FlatEdge.ext_iff, FlatVertex.ext_iff]

lemma FlatEdge.mem_edges_unique_other {t₁ t₂ t₃ : FlatTriangle} {e : FlatEdge}
    (h1 : e ∈ t₁.edges) (h2 : e ∈ t₂.edges) (h3 : e ∈ t₃.edges) :
    t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
  rw [FlatTriangle.mem_edges_iff] at h1 h2 h3
  rcases e with ⟨⟨u, v⟩, huv⟩
  rw [Sym2.fromRel_prop] at huv
  have hu1 : u ∈ t₁.vertexSet := h1 (by simp [FlatEdge.vertexSet])
  have hv1 : v ∈ t₁.vertexSet := h1 (by simp [FlatEdge.vertexSet])
  have hu2 : u ∈ t₂.vertexSet := h2 (by simp [FlatEdge.vertexSet])
  have hv2 : v ∈ t₂.vertexSet := h2 (by simp [FlatEdge.vertexSet])
  have hu3 : u ∈ t₃.vertexSet := h3 (by simp [FlatEdge.vertexSet])
  have hv3 : v ∈ t₃.vertexSet := h3 (by simp [FlatEdge.vertexSet])
  simp only [IsMeshEdge, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
  have htwo : ∀ (dx dy : ℤ),
      (v.x - u.x = dx ∧ v.y - u.y = dy) →
      ∃ a b : FlatTriangle, ∀ t : FlatTriangle,
        u ∈ t.vertexSet → v ∈ t.vertexSet → t = a ∨ t = b := by
    intro dx dy ⟨hdx, hdy⟩
    by_cases h10 : dx = 1 ∧ dy = 0
    · refine ⟨⟨u.x, u.y, true⟩, ⟨u.x, u.y - 1, false⟩, fun t hu hv => ?_⟩
      rcases t with ⟨tx, ty, (_ | _)⟩
      · right; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
          FlatVertex.ext_iff] at hu hv
        exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
      · left; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte,
          FlatVertex.ext_iff] at hu hv
        exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
    · by_cases hm10 : dx = -1 ∧ dy = 0
      · refine ⟨⟨u.x - 1, u.y, true⟩, ⟨u.x - 1, u.y - 1, false⟩, fun t hu hv => ?_⟩
        rcases t with ⟨tx, ty, (_ | _)⟩
        · right; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
            FlatVertex.ext_iff] at hu hv
          exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
        · left; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte,
            FlatVertex.ext_iff] at hu hv
          exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
      · by_cases h01 : dx = 0 ∧ dy = 1
        · refine ⟨⟨u.x, u.y, false⟩, ⟨u.x - 1, u.y, true⟩, fun t hu hv => ?_⟩
          rcases t with ⟨tx, ty, (_ | _)⟩
          · left; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
              FlatVertex.ext_iff] at hu hv
            exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
          · right; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte,
              FlatVertex.ext_iff] at hu hv
            exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
        · by_cases h0m1 : dx = 0 ∧ dy = -1
          · refine ⟨⟨u.x, u.y - 1, false⟩, ⟨u.x - 1, u.y - 1, true⟩, fun t hu hv => ?_⟩
            rcases t with ⟨tx, ty, (_ | _)⟩
            · left; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
                FlatVertex.ext_iff] at hu hv
              exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
            · right; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte,
                FlatVertex.ext_iff] at hu hv
              exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
          · by_cases h11 : dx = 1 ∧ dy = 1
            · refine ⟨⟨u.x, u.y, true⟩, ⟨u.x, u.y, false⟩, fun t hu hv => ?_⟩
              rcases t with ⟨tx, ty, (_ | _)⟩
              · right; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
                  FlatVertex.ext_iff] at hu hv
                exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
              · left; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte,
                  FlatVertex.ext_iff] at hu hv
                exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
            · have hm11 : dx = -1 ∧ dy = -1 := by omega
              refine ⟨⟨u.x - 1, u.y - 1, true⟩, ⟨u.x - 1, u.y - 1, false⟩, fun t hu hv => ?_⟩
              rcases t with ⟨tx, ty, (_ | _)⟩
              · right; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
                  FlatVertex.ext_iff] at hu hv
                exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
              · left; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte,
                  FlatVertex.ext_iff] at hu hv
                exact FlatTriangle.ext (by dsimp; omega) (by dsimp; omega) rfl
  rcases htwo (v.x - u.x) (v.y - u.y) ⟨rfl, rfl⟩ with ⟨a, b, hab⟩
  rcases hab t₁ hu1 hv1 with rfl | rfl <;>
  rcases hab t₂ hu2 hv2 with h2' | h2' <;>
  rcases hab t₃ hu3 hv3 with h3' | h3' <;>
  simp [h2', h3']

lemma FlatEdge.eq_otherTriangle_of_mem_edges {t₁ t₂ : FlatTriangle} {e : FlatEdge}
    (h1 : e ∈ t₁.edges) (h2 : e ∈ t₂.edges) (hne : t₁ ≠ t₂) :
    t₂ = e.otherTriangle t₁ := by
  have h3 := FlatEdge.mem_otherTriangle_edges h1
  have hne' := FlatEdge.otherTriangle_ne h1
  rcases FlatEdge.mem_edges_unique_other h1 h2 h3 with rfl | h13 | h23
  · exact absurd rfl hne
  · exact absurd h13.symm hne'
  · exact h23

lemma FlatEdge.otherTriangle_otherTriangle {t : FlatTriangle} {e : FlatEdge}
    (he : e ∈ t.edges) : e.otherTriangle (e.otherTriangle t) = t := by
  symm
  exact FlatEdge.eq_otherTriangle_of_mem_edges (FlatEdge.mem_otherTriangle_edges he) he
    (FlatEdge.otherTriangle_ne he)

lemma FlatTriangle.barycenter_notMem_edge_geom (t : FlatTriangle) (e : FlatEdge) :
    t.barycenter ∉ e.geom := by
  intro h
  rcases e with ⟨⟨u, v⟩, huv⟩
  rw [Sym2.fromRel_prop] at huv
  have himg : toGrid2 t.barycenter ∈ convexHull ℝ (toGrid2 '' (FlatVertex.toSpace3 ''
      (mkFlatEdge huv).vertexSet)) := by
    rw [← LinearMap.image_convexHull]
    exact Set.mem_image_of_mem _ h
  have hsub : toGrid2 '' (FlatVertex.toSpace3 '' (mkFlatEdge huv).vertexSet) =
      {((u.x : ℝ), (u.y : ℝ)), ((v.x : ℝ), (v.y : ℝ))} := by
    ext q
    simp only [Set.mem_image, Finset.mem_coe, FlatEdge.vertexSet, mkFlatEdge,
      Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨w, rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl (toGrid2_toSpace3 w)
      · exact Or.inr (toGrid2_toSpace3 w)
    · rintro (hq | hq)
      · rw [hq]; exact ⟨u.toSpace3, ⟨u, Or.inl rfl, rfl⟩, toGrid2_toSpace3 u⟩
      · rw [hq]; exact ⟨v.toSpace3, ⟨v, Or.inr rfl, rfl⟩, toGrid2_toSpace3 v⟩
  rw [hsub, convexHull_pair] at himg
  rcases himg with ⟨a, b, ha, hb, hab, heq⟩
  rw [toGrid2_barycenter] at heq
  simp only [IsMeshEdge, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
  rcases t with ⟨tx, ty, (_ | _)⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
    have hline : ((tx : ℝ) + 1 / 3 - u.x) * ((v.y : ℝ) - u.y) =
        ((ty : ℝ) + 2 / 3 - u.y) * ((v.x : ℝ) - u.x) := by
      have ha' : a = 1 - b := by linarith
      rw [ha'] at hx hy
      have hx' : (tx : ℝ) + 1 / 3 - u.x = b * ((v.x : ℝ) - u.x) := by linarith
      have hy' : (ty : ℝ) + 2 / 3 - u.y = b * ((v.y : ℝ) - u.y) := by linarith
      rw [hx', hy']; ring
    have hint : (3 * tx + 1 - 3 * u.x) * (v.y - u.y) =
        (3 * ty + 2 - 3 * u.y) * (v.x - u.x) := by
      exact_mod_cast (by linarith :
        ((3 * (tx : ℝ) + 1 - 3 * u.x) * (v.y - u.y)) =
          (3 * (ty : ℝ) + 2 - 3 * u.y) * (v.x - u.x))
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] at hint <;> omega
  · simp only [↓reduceIte] at heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
    have hline : ((tx : ℝ) + 2 / 3 - u.x) * ((v.y : ℝ) - u.y) =
        ((ty : ℝ) + 1 / 3 - u.y) * ((v.x : ℝ) - u.x) := by
      have ha' : a = 1 - b := by linarith
      rw [ha'] at hx hy
      have hx' : (tx : ℝ) + 2 / 3 - u.x = b * ((v.x : ℝ) - u.x) := by linarith
      have hy' : (ty : ℝ) + 1 / 3 - u.y = b * ((v.y : ℝ) - u.y) := by linarith
      rw [hx', hy']; ring
    have hint : (3 * tx + 2 - 3 * u.x) * (v.y - u.y) =
        (3 * ty + 1 - 3 * u.y) * (v.x - u.x) := by
      exact_mod_cast (by linarith :
        ((3 * (tx : ℝ) + 2 - 3 * u.x) * (v.y - u.y)) =
          (3 * (ty : ℝ) + 1 - 3 * u.y) * (v.x - u.x))
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] at hint <;> omega

/-- Midpoint of a `FlatEdge` in $H \subset \mathbb{R}^3$. -/
noncomputable def FlatEdge.midpoint (e : FlatEdge) : Space3 :=
  Sym2.lift ⟨fun a b : FlatVertex => (1 / 2 : ℝ) • (a.toSpace3 + b.toSpace3),
    fun a b => by dsimp only; rw [add_comm]⟩ e.pair

@[simp]
lemma FlatEdge.midpoint_mk {u v : FlatVertex} (h : IsMeshEdge u v) :
    (mkFlatEdge h).midpoint = (1 / 2 : ℝ) • (u.toSpace3 + v.toSpace3) := rfl

lemma FlatEdge.midpoint_mem_geom (e : FlatEdge) : e.midpoint ∈ e.geom := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  rw [Sym2.fromRel_prop] at huv
  change (mkFlatEdge huv).midpoint ∈ (mkFlatEdge huv).geom
  rw [FlatEdge.midpoint_mk, FlatEdge.geom]
  have hu : u.toSpace3 ∈ FlatVertex.toSpace3 '' (mkFlatEdge huv).vertexSet :=
    ⟨u, by simp [FlatEdge.vertexSet, mkFlatEdge], rfl⟩
  have hv : v.toSpace3 ∈ FlatVertex.toSpace3 '' (mkFlatEdge huv).vertexSet :=
    ⟨v, by simp [FlatEdge.vertexSet, mkFlatEdge], rfl⟩
  have h := (convex_convexHull ℝ _) (subset_convexHull _ _ hu) (subset_convexHull _ _ hv)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  rw [smul_add]

lemma FlatEdge.midpoint_mem_tri_geom_iff {e : FlatEdge} {t : FlatTriangle} :
    e.midpoint ∈ t.geom ↔ e ∈ t.edges := by
  constructor
  · intro h
    rcases e with ⟨⟨u, v⟩, huv⟩
    rw [Sym2.fromRel_prop] at huv
    change (mkFlatEdge huv).midpoint ∈ t.geom at h
    change mkFlatEdge huv ∈ t.edges
    have hm : toGrid2 (mkFlatEdge huv).midpoint =
        (((u.x : ℝ) + v.x) / 2, ((u.y : ℝ) + v.y) / 2) := by
      rw [FlatEdge.midpoint_mk, map_smul, map_add, toGrid2_toSpace3, toGrid2_toSpace3]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
        ring
    have hb := toGrid2_mem_geom_bounds h
    rw [hm] at hb
    rw [FlatTriangle.mem_edges_iff]
    intro w hw
    simp only [FlatEdge.vertexSet, mkFlatEdge, Sym2.toFinset_mk_eq, Finset.mem_insert,
      Finset.mem_singleton] at hw
    simp only [IsMeshEdge, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
    rcases t with ⟨tx, ty, (_ | _)⟩ <;>
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      rcases hb with ⟨h1, h2, h3, h4, h5⟩
      have hux1 : 2 * tx ≤ u.x + v.x := by
        exact_mod_cast (show (2 * tx : ℝ) ≤ u.x + v.x by linarith)
      have hux2 : u.x + v.x ≤ 2 * tx + 2 := by
        exact_mod_cast (show (u.x : ℝ) + v.x ≤ 2 * tx + 2 by linarith)
      have huy1 : 2 * ty ≤ u.y + v.y := by
        exact_mod_cast (show (2 * ty : ℝ) ≤ u.y + v.y by linarith)
      have huy2 : u.y + v.y ≤ 2 * ty + 2 := by
        exact_mod_cast (show (u.y : ℝ) + v.y ≤ 2 * ty + 2 by linarith)
      simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
        FlatVertex.ext_iff]
      first
      | (have hdiag : (u.x + v.x) - 2 * tx ≤ (u.y + v.y) - 2 * ty := by
           exact_mod_cast (by linarith : ((u.x : ℝ) + v.x) - 2 * tx ≤ ((u.y : ℝ) + v.y) - 2 * ty)
         rcases hw with rfl | rfl <;> omega)
      | (have hdiag : (u.y + v.y) - 2 * ty ≤ (u.x + v.x) - 2 * tx := by
           exact_mod_cast (by linarith : ((u.y : ℝ) + v.y) - 2 * ty ≤ ((u.x : ℝ) + v.x) - 2 * tx)
         rcases hw with rfl | rfl <;> omega)
  · intro he
    exact FlatEdge.geom_subset_tri he e.midpoint_mem_geom

lemma FlatEdge.midpoint_mem_other_edge_geom_iff {e₁ e₂ : FlatEdge} :
    e₁.midpoint ∈ e₂.geom ↔ e₁ = e₂ := by
  constructor
  · intro h
    rcases e₁ with ⟨⟨u₁, v₁⟩, h1⟩
    rcases e₂ with ⟨⟨u₂, v₂⟩, h2⟩
    rw [Sym2.fromRel_prop] at h1 h2
    change (mkFlatEdge h1).midpoint ∈ (mkFlatEdge h2).geom at h
    change mkFlatEdge h1 = mkFlatEdge h2
    have himg : toGrid2 (mkFlatEdge h1).midpoint ∈
        convexHull ℝ (toGrid2 '' (FlatVertex.toSpace3 '' (mkFlatEdge h2).vertexSet)) := by
      rw [← LinearMap.image_convexHull]
      exact Set.mem_image_of_mem _ h
    have hsub : toGrid2 '' (FlatVertex.toSpace3 '' (mkFlatEdge h2).vertexSet) =
        {((u₂.x : ℝ), (u₂.y : ℝ)), ((v₂.x : ℝ), (v₂.y : ℝ))} := by
      ext q
      simp only [Set.mem_image, Finset.mem_coe, FlatEdge.vertexSet, mkFlatEdge,
        Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨w, rfl | rfl, rfl⟩, rfl⟩
        · exact Or.inl (toGrid2_toSpace3 w)
        · exact Or.inr (toGrid2_toSpace3 w)
      · rintro (hq | hq)
        · rw [hq]; exact ⟨u₂.toSpace3, ⟨u₂, Or.inl rfl, rfl⟩, toGrid2_toSpace3 u₂⟩
        · rw [hq]; exact ⟨v₂.toSpace3, ⟨v₂, Or.inr rfl, rfl⟩, toGrid2_toSpace3 v₂⟩
    rw [hsub, convexHull_pair] at himg
    rcases himg with ⟨a, b, ha, hb, hab, heq⟩
    have hm : toGrid2 (mkFlatEdge h1).midpoint =
        (((u₁.x : ℝ) + v₁.x) / 2, ((u₁.y : ℝ) + v₁.y) / 2) := by
      rw [FlatEdge.midpoint_mk, map_smul, map_add, toGrid2_toSpace3, toGrid2_toSpace3]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
        ring
    rw [hm] at heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
    simp only [IsMeshEdge, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    have ha_eq : a = 1 - b := by linarith
    have hx2 : (u₁.x : ℝ) + v₁.x = 2 * u₂.x + 2 * b * ((v₂.x : ℝ) - u₂.x) := by
      rw [ha_eq] at hx; linarith
    have hy2 : (u₁.y : ℝ) + v₁.y = 2 * u₂.y + 2 * b * ((v₂.y : ℝ) - u₂.y) := by
      rw [ha_eq] at hy; linarith
    have h2b_int : ∃ k : ℤ, (2 : ℝ) * b = k := by
      by_cases hdx0 : v₂.x = u₂.x
      · have hdy_ne : v₂.y - u₂.y = 1 ∨ v₂.y - u₂.y = -1 := by omega
        rcases hdy_ne with hdy | hdy
        · refine ⟨u₁.y + v₁.y - 2 * u₂.y, ?_⟩
          have : (v₂.y : ℝ) - u₂.y = 1 := by exact_mod_cast hdy
          rw [this] at hy2; push_cast; linarith
        · refine ⟨-(u₁.y + v₁.y - 2 * u₂.y), ?_⟩
          have : (v₂.y : ℝ) - u₂.y = -1 := by exact_mod_cast hdy
          rw [this] at hy2; push_cast; linarith
      · have hdx_ne : v₂.x - u₂.x = 1 ∨ v₂.x - u₂.x = -1 := by omega
        rcases hdx_ne with hdx | hdx
        · refine ⟨u₁.x + v₁.x - 2 * u₂.x, ?_⟩
          have : (v₂.x : ℝ) - u₂.x = 1 := by exact_mod_cast hdx
          rw [this] at hx2; push_cast; linarith
        · refine ⟨-(u₁.x + v₁.x - 2 * u₂.x), ?_⟩
          have : (v₂.x : ℝ) - u₂.x = -1 := by exact_mod_cast hdx
          rw [this] at hx2; push_cast; linarith
    rcases h2b_int with ⟨k, hk⟩
    have hk0 : 0 ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) ≤ k)
    have hk2 : k ≤ 2 := by exact_mod_cast (by linarith : (k : ℝ) ≤ 2)
    have hsumx : (u₁.x + v₁.x : ℤ) = 2 * u₂.x + k * (v₂.x - u₂.x) := by
      exact_mod_cast (by rw [← hk]; linarith :
        (u₁.x : ℝ) + v₁.x = 2 * u₂.x + (k : ℝ) * (v₂.x - u₂.x))
    have hsumy : (u₁.y + v₁.y : ℤ) = 2 * u₂.y + k * (v₂.y - u₂.y) := by
      exact_mod_cast (by rw [← hk]; linarith :
        (u₁.y : ℝ) + v₁.y = 2 * u₂.y + (k : ℝ) * (v₂.y - u₂.y))
    have hk1 : k = 1 := by
      rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
        rw [ha2] at hsumx <;> rw [hb2] at hsumy <;> omega
    rw [hk1, one_mul] at hsumx hsumy
    apply FlatEdge.ext
    simp only [mkFlatEdge, Sym2.eq_iff, FlatVertex.ext_iff]
    omega
  · rintro rfl
    exact e₁.midpoint_mem_geom

/-- A submesh $M \subset H_0$, determined by its set of flat triangles $\mathrm{Tri}(M)$. -/
abbrev Submesh : Type := Set FlatTriangle

/-- The full triangular mesh $H_0 = M_0$. -/
def fullMesh : Submesh := Set.univ

/-- Edges of a submesh $M$: edges belonging to at least one triangle in $M$. -/
def edgeSet (M : Submesh) : Set FlatEdge :=
  {e | ∃ t ∈ M, e ∈ t.edges}

/-- Vertices of a submesh $M$: vertices belonging to at least one triangle in $M$. -/
def vertexSet (M : Submesh) : Set FlatVertex :=
  {v | ∃ t ∈ M, v ∈ t.vertexSet}

lemma mem_edgeSet_iff {M : Submesh} {e : FlatEdge} :
    e ∈ edgeSet M ↔ ∃ t ∈ M, e ∈ t.edges := Iff.rfl

lemma mem_vertexSet_iff {M : Submesh} {v : FlatVertex} :
    v ∈ vertexSet M ↔ ∃ t ∈ M, v ∈ t.vertexSet := Iff.rfl

/-- Boundary edges $E(M)$ of a submesh $M$: edges of $M$ incident to a triangle outside $M$. -/
def boundaryEdges (M : Submesh) : Set FlatEdge :=
  {e ∈ edgeSet M | ∃ t ∉ M, e ∈ t.edges}

/-- Geometric region $|M| \subset H$ occupied by a submesh $M$. -/
noncomputable def geomRegion (M : Submesh) : Set Space3 :=
  ⋃ t ∈ M, t.geom

/-- Geometric boundary $\mathrm{Bd}(M) \subset H$ of a submesh $M$. -/
noncomputable def geomBd (M : Submesh) : Set Space3 :=
  ⋃ e ∈ boundaryEdges M, e.geom

/-- Geometric interior $\mathrm{Int}(M) = |M| \setminus \mathrm{Bd}(M)$. -/
noncomputable def geomInt (M : Submesh) : Set Space3 :=
  geomRegion M \ geomBd M

@[simp]
lemma geomRegion_empty : geomRegion ∅ = ∅ := by
  simp [geomRegion]

@[simp]
lemma geomRegion_union (M₁ M₂ : Submesh) :
    geomRegion (M₁ ∪ M₂) = geomRegion M₁ ∪ geomRegion M₂ := by
  ext p
  simp only [geomRegion, Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi | hi, hpi⟩
    · exact Or.inl ⟨i, hi, hpi⟩
    · exact Or.inr ⟨i, hi, hpi⟩
  · rintro (⟨i, hi, hpi⟩ | ⟨i, hi, hpi⟩)
    · exact ⟨i, Or.inl hi, hpi⟩
    · exact ⟨i, Or.inr hi, hpi⟩

lemma geomRegion_mono {M₁ M₂ : Submesh} (h : M₁ ⊆ M₂) :
    geomRegion M₁ ⊆ geomRegion M₂ := by
  intro p hp
  rcases Set.mem_iUnion₂.mp hp with ⟨t, ht, hpt⟩
  exact Set.mem_iUnion₂.mpr ⟨t, h ht, hpt⟩

lemma barycenter_mem_geomRegion_iff {t : FlatTriangle} {M : Submesh} :
    t.barycenter ∈ geomRegion M ↔ t ∈ M := by
  simp only [geomRegion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t', ht', hmem⟩
    rw [FlatTriangle.barycenter_mem_geom_iff] at hmem
    rwa [hmem]
  · intro ht
    exact ⟨t, ht, t.barycenter_mem_geom⟩

lemma geomRegion_injective : Function.Injective geomRegion := by
  intro M₁ M₂ h
  ext t
  rw [← barycenter_mem_geomRegion_iff, h, barycenter_mem_geomRegion_iff]

lemma geomRegion_eq_iff {M₁ M₂ : Submesh} : geomRegion M₁ = geomRegion M₂ ↔ M₁ = M₂ :=
  geomRegion_injective.eq_iff

lemma barycenter_mem_geomInt {t : FlatTriangle} {M : Submesh} (ht : t ∈ M) :
    t.barycenter ∈ geomInt M := by
  refine ⟨barycenter_mem_geomRegion_iff.mpr ht, ?_⟩
  intro hbd
  rcases Set.mem_iUnion₂.mp hbd with ⟨e, _, he⟩
  exact t.barycenter_notMem_edge_geom e he

lemma mem_of_barycenter_mem_geomInt {t : FlatTriangle} {M : Submesh}
    (h : t.barycenter ∈ geomInt M) : t ∈ M :=
  barycenter_mem_geomRegion_iff.mp h.1

lemma midpoint_mem_geomInt {e : FlatEdge} {M : Submesh} {t₁ t₂ : FlatTriangle}
    (hne : t₁ ≠ t₂) (ht₁ : t₁ ∈ M) (ht₂ : t₂ ∈ M) (he₁ : e ∈ t₁.edges) (he₂ : e ∈ t₂.edges) :
    e.midpoint ∈ geomInt M := by
  refine ⟨Set.mem_iUnion₂.mpr ⟨t₁, ht₁, FlatEdge.geom_subset_tri he₁ e.midpoint_mem_geom⟩, ?_⟩
  intro hbd
  rcases Set.mem_iUnion₂.mp hbd with ⟨e', ⟨_, t₃, ht₃, he₃⟩, hmem⟩
  have heq : e = e' := FlatEdge.midpoint_mem_other_edge_geom_iff.mp hmem
  subst heq
  rcases FlatEdge.mem_edges_unique_other he₁ he₂ he₃ with h12 | h13 | h23
  · exact hne h12
  · exact ht₃ (h13 ▸ ht₁)
  · exact ht₃ (h23 ▸ ht₂)

lemma both_mem_of_midpoint_mem_geomInt {e : FlatEdge} {M : Submesh} {t₁ t₂ : FlatTriangle}
    (hne : t₁ ≠ t₂) (he₁ : e ∈ t₁.edges) (he₂ : e ∈ t₂.edges) (hm : e.midpoint ∈ geomInt M) :
    t₁ ∈ M ∧ t₂ ∈ M := by
  rcases Set.mem_iUnion₂.mp hm.1 with ⟨t, htM, hmt⟩
  have het : e ∈ t.edges := FlatEdge.midpoint_mem_tri_geom_iff.mp hmt
  rcases FlatEdge.mem_edges_unique_other he₁ he₂ het with h12 | h1t | h2t
  · exact absurd h12 hne
  · refine ⟨h1t ▸ htM, ?_⟩
    by_contra ht₂
    exact hm.2 (Set.mem_iUnion₂.mpr ⟨e, ⟨⟨t, htM, het⟩, t₂, ht₂, he₂⟩, e.midpoint_mem_geom⟩)
  · refine ⟨?_, h2t ▸ htM⟩
    by_contra ht₁
    exact hm.2 (Set.mem_iUnion₂.mpr ⟨e, ⟨⟨t, htM, het⟩, t₁, ht₁, he₁⟩, e.midpoint_mem_geom⟩)

/-- The star of a vertex `v` inside a submesh `M`. -/
def vertexStar (M : Submesh) (v : FlatVertex) : Submesh :=
  {t ∈ M | v ∈ t.vertexSet}

/-- The $6$-triangle hexagon centered at a `FlatVertex` $v$. -/
def hexAround (v : FlatVertex) : Finset FlatTriangle :=
  { ⟨v.x, v.y, true⟩, ⟨v.x, v.y, false⟩,
    ⟨v.x - 1, v.y, true⟩, ⟨v.x - 1, v.y - 1, false⟩,
    ⟨v.x - 1, v.y - 1, true⟩, ⟨v.x, v.y - 1, false⟩ }

lemma mem_hexAround_iff {v : FlatVertex} {t : FlatTriangle} :
    t ∈ hexAround v ↔ v ∈ t.vertexSet := by
  rcases v with ⟨vx, vy⟩
  rcases t with ⟨tx, ty, (_ | _)⟩
  · simp only [hexAround, FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, FlatTriangle.mk.injEq, FlatVertex.mk.injEq,
      and_true, and_false, false_or]
    omega
  · simp only [hexAround, FlatTriangle.mem_vertexSet_iff, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, FlatTriangle.mk.injEq, FlatVertex.mk.injEq,
      Bool.true_eq_false, and_true, and_false, false_or, or_false]
    omega

lemma card_hexAround (v : FlatVertex) : (hexAround v).card = 6 := by
  rcases v with ⟨vx, vy⟩
  simp only [hexAround]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, FlatTriangle.mk.injEq,
      Bool.false_eq_true, and_false, and_true, false_or] at h
    omega
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, FlatTriangle.mk.injEq,
      Bool.true_eq_false, and_false, and_true, or_false, false_or] at h
    omega
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, FlatTriangle.mk.injEq,
      Bool.false_eq_true, and_false, and_true, false_or] at h
    omega
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, FlatTriangle.mk.injEq,
      Bool.true_eq_false, and_false, and_true, or_false, false_or] at h
    omega

/-- Dual adjacency on flat triangles: two distinct triangles share an edge in `Edge(H₀)`. -/
def dualAdj (t₁ t₂ : FlatTriangle) : Prop :=
  t₁ ≠ t₂ ∧ ∃ e : FlatEdge, e ∈ t₁.edges ∧ e ∈ t₂.edges

/-- The dual adjacency `SimpleGraph` on `FlatTriangle`. -/
def dualGraph : SimpleGraph FlatTriangle where
  Adj := dualAdj
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨e, h1, h2⟩ := h.2; ⟨e, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma dualAdj_iff {t₁ t₂ : FlatTriangle} :
    dualGraph.Adj t₁ t₂ ↔ t₁ ≠ t₂ ∧ ∃ e : FlatEdge, e ∈ t₁.edges ∧ e ∈ t₂.edges := Iff.rfl

lemma dualAdj_otherTriangle {t : FlatTriangle} {e : FlatEdge} (he : e ∈ t.edges) :
    dualGraph.Adj t (e.otherTriangle t) :=
  ⟨(FlatEdge.otherTriangle_ne he).symm, e, he, FlatEdge.mem_otherTriangle_edges he⟩

/-- Predicate characterizing centers of the canonical hexagonal tiling $A$ of $H_0$:
$x + y \equiv 0 \pmod 3$. -/
def IsTilingCenter (v : FlatVertex) : Prop :=
  (v.x + v.y) % 3 = 0

lemma existsUnique_tilingCenter (t : FlatTriangle) :
    ∃! v : FlatVertex, IsTilingCenter v ∧ t ∈ hexAround v := by
  rcases t with ⟨tx, ty, (_ | _)⟩
  · have hmod : (tx + ty) % 3 = 0 ∨ (tx + ty) % 3 = 1 ∨ (tx + ty) % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨⟨tx, ty⟩, ⟨by simp [IsTilingCenter, h0], mem_hexAround_iff.mpr (by
        simp [FlatTriangle.mem_vertexSet_iff])⟩, ?_⟩
      rintro ⟨wx, wy⟩ ⟨hwc, hwt⟩
      rw [mem_hexAround_iff] at hwt
      simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
        FlatVertex.mk.injEq] at hwt
      simp only [IsTilingCenter] at hwc
      exact FlatVertex.ext (by dsimp; omega) (by dsimp; omega)
    · refine ⟨⟨tx + 1, ty + 1⟩, ⟨by simp [IsTilingCenter]; omega, mem_hexAround_iff.mpr (by
        simp [FlatTriangle.mem_vertexSet_iff])⟩, ?_⟩
      rintro ⟨wx, wy⟩ ⟨hwc, hwt⟩
      rw [mem_hexAround_iff] at hwt
      simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
        FlatVertex.mk.injEq] at hwt
      simp only [IsTilingCenter] at hwc
      exact FlatVertex.ext (by dsimp; omega) (by dsimp; omega)
    · refine ⟨⟨tx, ty + 1⟩, ⟨by simp [IsTilingCenter]; omega, mem_hexAround_iff.mpr (by
        simp [FlatTriangle.mem_vertexSet_iff])⟩, ?_⟩
      rintro ⟨wx, wy⟩ ⟨hwc, hwt⟩
      rw [mem_hexAround_iff] at hwt
      simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
        FlatVertex.mk.injEq] at hwt
      simp only [IsTilingCenter] at hwc
      exact FlatVertex.ext (by dsimp; omega) (by dsimp; omega)
  · have hmod : (tx + ty) % 3 = 0 ∨ (tx + ty) % 3 = 1 ∨ (tx + ty) % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨⟨tx, ty⟩, ⟨by simp [IsTilingCenter, h0], mem_hexAround_iff.mpr (by
        simp [FlatTriangle.mem_vertexSet_iff])⟩, ?_⟩
      rintro ⟨wx, wy⟩ ⟨hwc, hwt⟩
      rw [mem_hexAround_iff] at hwt
      simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, FlatVertex.mk.injEq] at hwt
      simp only [IsTilingCenter] at hwc
      exact FlatVertex.ext (by dsimp; omega) (by dsimp; omega)
    · refine ⟨⟨tx + 1, ty + 1⟩, ⟨by simp [IsTilingCenter]; omega, mem_hexAround_iff.mpr (by
        simp [FlatTriangle.mem_vertexSet_iff])⟩, ?_⟩
      rintro ⟨wx, wy⟩ ⟨hwc, hwt⟩
      rw [mem_hexAround_iff] at hwt
      simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, FlatVertex.mk.injEq] at hwt
      simp only [IsTilingCenter] at hwc
      exact FlatVertex.ext (by dsimp; omega) (by dsimp; omega)
    · refine ⟨⟨tx + 1, ty⟩, ⟨by simp [IsTilingCenter]; omega, mem_hexAround_iff.mpr (by
        simp [FlatTriangle.mem_vertexSet_iff])⟩, ?_⟩
      rintro ⟨wx, wy⟩ ⟨hwc, hwt⟩
      rw [mem_hexAround_iff] at hwt
      simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, FlatVertex.mk.injEq] at hwt
      simp only [IsTilingCenter] at hwc
      exact FlatVertex.ext (by dsimp; omega) (by dsimp; omega)

/-- Canonical index map `ℤ × ℤ → FlatVertex` for the hexagonal tiling $A$. -/
def tilingCenterAt (a b : ℤ) : FlatVertex :=
  ⟨a, 3 * b - a⟩

lemma isTilingCenter_tilingCenterAt (a b : ℤ) : IsTilingCenter (tilingCenterAt a b) := by
  simp [IsTilingCenter, tilingCenterAt]

lemma tilingCenterAt_surjective (v : FlatVertex) (hv : IsTilingCenter v) :
    ∃ a b : ℤ, tilingCenterAt a b = v := by
  refine ⟨v.x, (v.x + v.y) / 3, ?_⟩
  simp only [IsTilingCenter] at hv
  ext <;> simp [tilingCenterAt] ; omega

lemma hexAround_disjoint_of_tilingCenter {u v : FlatVertex}
    (hu : IsTilingCenter u) (hv : IsTilingCenter v) (huv : u ≠ v) :
    Disjoint (hexAround u) (hexAround v) := by
  rw [Finset.disjoint_left]
  intro t htu htv
  have hu1 := (existsUnique_tilingCenter t).unique ⟨hu, htu⟩ ⟨hv, htv⟩
  exact huv hu1

/-! ### Definitional API Lemmas -/

lemma toGrid2_apply (p : Space3) : toGrid2 p = (p 0 - p 2, p 1 - p 2) := rfl

lemma FlatTriangle.vertexSet_def (t : FlatTriangle) :
    t.vertexSet = {t.vertices 0, t.vertices 1, t.vertices 2} := rfl

lemma isMeshEdge_iff {u v : FlatVertex} :
    IsMeshEdge u v ↔
      (v.x - u.x, v.y - u.y) ∈
        ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := Iff.rfl

lemma FlatEdge.vertexSet_def (e : FlatEdge) : e.vertexSet = e.pair.toFinset := rfl

lemma FlatEdge.vertexSet_mk {u v : FlatVertex} (h : IsMeshEdge u v) :
    (mkFlatEdge h).vertexSet = {u, v} := by
  simp [FlatEdge.vertexSet, mkFlatEdge, Sym2.toFinset_mk_eq]

lemma FlatEdge.mem_vertexSet_mk {u v w : FlatVertex} (h : IsMeshEdge u v) :
    w ∈ (mkFlatEdge h).vertexSet ↔ w = u ∨ w = v := by
  simp [FlatEdge.vertexSet_mk]

lemma mkFlatEdge_pair {u v : FlatVertex} (h : IsMeshEdge u v) :
    (mkFlatEdge h).pair = s(u, v) := rfl

lemma FlatTriangle.mem_edges_mk_iff {t : FlatTriangle} {u v : FlatVertex} (h : IsMeshEdge u v) :
    mkFlatEdge h ∈ t.edges ↔ u ∈ t.vertexSet ∧ v ∈ t.vertexSet := by
  rw [FlatTriangle.mem_edges_iff, FlatEdge.vertexSet_mk, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

lemma FlatTriangle.edges_up (x y : ℤ) :
    (⟨x, y, true⟩ : FlatTriangle).edges =
      {mkFlatEdge (u := ⟨x, y⟩) (v := ⟨x + 1, y⟩) (by simp [IsMeshEdge]),
       mkFlatEdge (u := ⟨x + 1, y⟩) (v := ⟨x + 1, y + 1⟩) (by simp [IsMeshEdge]),
       mkFlatEdge (u := ⟨x + 1, y + 1⟩) (v := ⟨x, y⟩) (by simp [IsMeshEdge])} := rfl

lemma FlatTriangle.edges_down (x y : ℤ) :
    (⟨x, y, false⟩ : FlatTriangle).edges =
      {mkFlatEdge (u := ⟨x, y⟩) (v := ⟨x + 1, y + 1⟩) (by simp [IsMeshEdge]),
       mkFlatEdge (u := ⟨x + 1, y + 1⟩) (v := ⟨x, y + 1⟩) (by simp [IsMeshEdge]),
       mkFlatEdge (u := ⟨x, y + 1⟩) (v := ⟨x, y⟩) (by simp [IsMeshEdge])} := rfl

lemma hexAround_def (v : FlatVertex) :
    hexAround v =
      {⟨v.x, v.y, true⟩, ⟨v.x, v.y, false⟩,
       ⟨v.x - 1, v.y, true⟩, ⟨v.x - 1, v.y - 1, false⟩,
       ⟨v.x - 1, v.y - 1, true⟩, ⟨v.x, v.y - 1, false⟩} := rfl

lemma projFlatVertex_def (v : ℤ × ℤ × ℤ) :
    projFlatVertex v = ⟨v.1 - v.2.2, v.2.1 - v.2.2⟩ := rfl

lemma SlantTriangle.vertexSet_def (s : SlantTriangle) :
    s.vertexSet = {s.vertices 0, s.vertices 1, s.vertices 2} := rfl

lemma SlantTriangle.shift_def (k : ℤ) (s : SlantTriangle) :
    s.shift k = ⟨(s.base.1 + k, s.base.2.1 + k, s.base.2.2 + k), s.kind⟩ := rfl

lemma SlantTriangle.vertices_oab (l m n : ℤ) :
    (SlantTriangle.mk (l, m, n) .oab).vertices =
      ![(l, m, n), (l + 1, m, n), (l + 1, m + 1, n)] := rfl

lemma SlantTriangle.vertices_obc (l m n : ℤ) :
    (SlantTriangle.mk (l, m, n) .obc).vertices =
      ![(l, m, n), (l + 1, m + 1, n), (l, m + 1, n)] := rfl

lemma SlantTriangle.vertices_ocd (l m n : ℤ) :
    (SlantTriangle.mk (l, m, n) .ocd).vertices =
      ![(l, m, n), (l, m + 1, n), (l, m + 1, n + 1)] := rfl

lemma SlantTriangle.vertices_ode (l m n : ℤ) :
    (SlantTriangle.mk (l, m, n) .ode).vertices =
      ![(l, m, n), (l, m + 1, n + 1), (l, m, n + 1)] := rfl

lemma SlantTriangle.vertices_oef (l m n : ℤ) :
    (SlantTriangle.mk (l, m, n) .oef).vertices =
      ![(l, m, n), (l, m, n + 1), (l + 1, m, n + 1)] := rfl

lemma SlantTriangle.vertices_ofa (l m n : ℤ) :
    (SlantTriangle.mk (l, m, n) .ofa).vertices =
      ![(l, m, n), (l + 1, m, n + 1), (l + 1, m, n)] := rfl

lemma FlatTriangle.proj_oab (l m n : ℤ) :
    FlatTriangle.proj ⟨(l, m, n), .oab⟩ = ⟨l - n, m - n, true⟩ := rfl

lemma FlatTriangle.proj_obc (l m n : ℤ) :
    FlatTriangle.proj ⟨(l, m, n), .obc⟩ = ⟨l - n, m - n, false⟩ := rfl

lemma FlatTriangle.proj_ocd (l m n : ℤ) :
    FlatTriangle.proj ⟨(l, m, n), .ocd⟩ = ⟨l - n - 1, m - n, true⟩ := rfl

lemma FlatTriangle.proj_ode (l m n : ℤ) :
    FlatTriangle.proj ⟨(l, m, n), .ode⟩ = ⟨l - n - 1, m - n - 1, false⟩ := rfl

lemma FlatTriangle.proj_oef (l m n : ℤ) :
    FlatTriangle.proj ⟨(l, m, n), .oef⟩ = ⟨l - n - 1, m - n - 1, true⟩ := rfl

lemma FlatTriangle.proj_ofa (l m n : ℤ) :
    FlatTriangle.proj ⟨(l, m, n), .ofa⟩ = ⟨l - n, m - n - 1, false⟩ := rfl

lemma fullMesh_eq_univ : fullMesh = Set.univ := rfl

lemma mem_boundaryEdges_iff {M : Submesh} {e : FlatEdge} :
    e ∈ boundaryEdges M ↔ e ∈ edgeSet M ∧ ∃ t ∉ M, e ∈ t.edges := Iff.rfl

lemma mem_vertexStar_iff {M : Submesh} {v : FlatVertex} {t : FlatTriangle} :
    t ∈ vertexStar M v ↔ t ∈ M ∧ v ∈ t.vertexSet := Iff.rfl

lemma isTilingCenter_iff {v : FlatVertex} :
    IsTilingCenter v ↔ (v.x + v.y) % 3 = 0 := Iff.rfl

lemma tilingCenterAt_def (a b : ℤ) : tilingCenterAt a b = ⟨a, 3 * b - a⟩ := rfl

lemma geomRegion_def (M : Submesh) : geomRegion M = ⋃ t ∈ M, t.geom := rfl

lemma geomBd_def (M : Submesh) : geomBd M = ⋃ e ∈ boundaryEdges M, e.geom := rfl

lemma geomInt_def (M : Submesh) : geomInt M = geomRegion M \ geomBd M := rfl

end Papers.arxiv_2608_29086
