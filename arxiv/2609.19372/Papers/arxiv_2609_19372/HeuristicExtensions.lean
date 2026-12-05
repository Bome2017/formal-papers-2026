module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franklin Ashworth, Oliver Clarke, Jeffrey
   Giansiracusa, Jackson Jones, Julio Quijas-Aceves, Yue Ren, "The phylogenetic rank of a
   graph", arXiv:2609.19372v1, https://arxiv.org/abs/2609.19372. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19372.HeuristicTreeGeometry

/-!
# Partial Tree Maps, Extension Feasibility Systems, and Concrete Examples

Formalizes Definition 4.1, Algorithms 4.2 and 4.4–4.6 (`extension_type_1`–`extension_type_4`), and
Example 4.3 (`houseGardenGraph`) from Section 4 of `arXiv:2609.19372v1` (`heuristicAlgorithm.tex`),
including the verified $P_4$ counterexample to the printed Eq. (1) typo (`Type1PrintedLiteral` /
`not_type1PrintedLiteral_path4`), under standard Lean axioms.

## Formalization Notes
- Algs. 4.2 & 4.4 (L41, L330) print `x_a + x_c = d_Γ(a,b)` instead of `x_a + x_b = d_Γ(a,b)`;
  `Type1PrintedLiteral` + `not_type1PrintedLiteral_path4` witness this, and `Type1Feasible`/
  `Type2Feasible` repair it. Alg. 4.4 (L331) omits `d = 0`; Alg. 4.6 omits orientation `rev : Bool`.
- Ex. 4.3 (L201–209) prints `1 + x_a + x_c ≤ 1` (`d_G(1,2)`) instead of `1 + x_a + x_c ≤ 2`
  (`d_G(4,2)`) and swaps `x_a, x_b`; orienting `{ι(3), ι(5)}` as `(ι(3), ι(5))` restores `[1/2, 1]`.
-/

public section

namespace Papers.arxiv_2609_19372

/-! ### 1. Partial Maps, Extension Constraint Systems, and Soundness -/

section PartialMapsAndExtensions

/-- Definition 4.1: partial $1$-Lipschitz map `dom → tree.Point`. -/
structure PartialTreeMap {V : Type*} (G : SimpleGraph V) where
  /-- Domain of vertices mapped into `tree`. -/ dom : Finset V
  /-- Target finite metric tree. -/ tree : FinMetricTree
  /-- Partial map on `dom`. -/ toFun : ∀ v ∈ dom, tree.Point
  /-- $1$-Lipschitz condition with respect to `G.dist`. -/
  lipschitz : ∀ u (hu : u ∈ dom) w (hw : w ∈ dom), dist (toFun u hu) (toFun w hw) ≤ (G.dist u w : ℝ)

/-- Vertex-valued partial $1$-Lipschitz tree map into `Fin tree.numVerts`. -/
structure VertexPartialTreeMap {V : Type*} (G : SimpleGraph V) where
  /-- Domain of vertices mapped to vertices of `tree`. -/ dom : Finset V
  /-- Target finite metric tree. -/ tree : FinMetricTree
  /-- Vertex-valued map on `dom`. -/ toVert : ∀ v ∈ dom, Fin tree.numVerts
  /-- $1$-Lipschitz condition on tree vertices with respect to `G.dist`. -/
  lipschitz : ∀ u (hu : u ∈ dom) w (hw : w ∈ dom),
    dist (.vertex (toVert u hu) : tree.Point) (.vertex (toVert w hw)) ≤ (G.dist u w : ℝ)

/-- Point in `ι.tree.Point` associated to `v ∈ ι.dom`. -/
abbrev VertexPartialTreeMap.toPt {V : Type*} {G : SimpleGraph V}
    (ι : VertexPartialTreeMap G) (v : V) (hv : v ∈ ι.dom) : ι.tree.Point := .vertex (ι.toVert v hv)

/-- Defining equation of `VertexPartialTreeMap.toPt`. -/
theorem VertexPartialTreeMap.toPt_def {V : Type*} {G : SimpleGraph V}
    (ι : VertexPartialTreeMap G) (v : V) (hv : v ∈ ι.dom) :
    ι.toPt v hv = .vertex (ι.toVert v hv) := rfl

/-- Coerce a `VertexPartialTreeMap` to a `PartialTreeMap`. -/
@[expose] def VertexPartialTreeMap.toPartialTreeMap {V : Type*} {G : SimpleGraph V}
    (ι : VertexPartialTreeMap G) : PartialTreeMap G :=
  ⟨ι.dom, ι.tree, ι.toPt, ι.lipschitz⟩

/-- Def. 4.1: `ι'` extends `ι` and realizes `G.dist v_i v_j`. -/
@[expose] def IsExtensionRealizingDist {V : Type*} {G : SimpleGraph V}
    (ι ι' : PartialTreeMap G) (v_i v_j : V) : Prop :=
  ∃ (hsub : ι.dom ⊆ ι'.dom) (emb : ι.tree.Point → ι'.tree.Point), Isometry emb ∧
    (∀ v (hv : v ∈ ι.dom), ι'.toFun v (hsub hv) = emb (ι.toFun v hv)) ∧
    ∃ (hi : v_i ∈ ι'.dom) (hj : v_j ∈ ι'.dom),
      dist (ι'.toFun v_i hi) (ι'.toFun v_j hj) = (G.dist v_i v_j : ℝ)

/-- Variables `(x_a, x_b, x_c)` for Algorithm 4.2 (`extension_type_1`). -/
structure Type1FeasibleSol where
  /-- `x_a`. -/ x_a : ℝ
  /-- `x_b`. -/ x_b : ℝ
  /-- `x_c`. -/ x_c : ℝ

/-- Variables `(x_a, x_b, x_c)` for the literal printed system in Eq. (1) (L41). -/
structure Type1PrintedLiteralSol where
  /-- `x_a`. -/ x_a : ℝ
  /-- `x_b`. -/ x_b : ℝ
  /-- `x_c`. -/ x_c : ℝ

/-- Variables `(x_{a,1}, x_{b,1}, x_{c,1}, x_{a,2}, x_{b,2}, x_{c,2})` for Algorithm 4.4. -/
structure Type2FeasibleSol where
  /-- `x_{a,1}`. -/ x_a1 : ℝ
  /-- `x_{b,1}`. -/ x_b1 : ℝ
  /-- `x_{c,1}`. -/ x_c1 : ℝ
  /-- `x_{a,2}`. -/ x_a2 : ℝ
  /-- `x_{b,2}`. -/ x_b2 : ℝ
  /-- `x_{c,2}`. -/ x_c2 : ℝ

/-- Variables `(x_a, x_b, x_o, x_{c,1}, x_{c,2})` for Algorithm 4.5 (`extension_type_3`). -/
structure Type3FeasibleSol where
  /-- `x_a`. -/ x_a : ℝ
  /-- `x_b`. -/ x_b : ℝ
  /-- `x_o`. -/ x_o : ℝ
  /-- `x_{c,1}`. -/ x_c1 : ℝ
  /-- `x_{c,2}`. -/ x_c2 : ℝ

/-- Variables `(x_a, x_b, x_o, x_{c,1}, x_{c,2})` for Algorithm 4.6 (`extension_type_4`). -/
structure Type4FeasibleSol where
  /-- `x_a`. -/ x_a : ℝ
  /-- `x_b`. -/ x_b : ℝ
  /-- `x_o`. -/ x_o : ℝ
  /-- `x_{c,1}`. -/ x_c1 : ℝ
  /-- `x_{c,2}`. -/ x_c2 : ℝ

/-- Repaired linear feasibility system for Algorithm 4.2 (`extension_type_1`). -/
@[expose] def Type1Feasible {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (hj : v_j ∈ ι.dom) (e : Fin ι.tree.numEdges) (rev : Bool)
    (s : Type1FeasibleSol) : Prop :=
  let a := (edgeEndpoints ι.tree e rev).1; let b := (edgeEndpoints ι.tree e rev).2
  let da v hv := dist (ι.toPt v hv) (.vertex a); let db v hv := dist (ι.toPt v hv) (.vertex b)
  0 ≤ s.x_a ∧ 0 ≤ s.x_b ∧ 0 ≤ s.x_c ∧ s.x_a + s.x_b = ι.tree.graph.edgeLen e ∧
    (da v_j hj < db v_j hj → da v_j hj + s.x_a + s.x_c = (G.dist v_i v_j : ℝ)) ∧
    (db v_j hj < da v_j hj → db v_j hj + s.x_b + s.x_c = (G.dist v_i v_j : ℝ)) ∧
    ∀ v (hv : v ∈ ι.dom), (da v hv < db v hv → da v hv + s.x_a + s.x_c ≤ (G.dist v_i v : ℝ)) ∧
      (db v hv < da v hv → db v hv + s.x_b + s.x_c ≤ (G.dist v_i v : ℝ))

/-- Literal printed system of Algorithm 4.2 (Eq. (1), L41) with typo `x_a + x_c = d_Γ(a, b)`. -/
def Type1PrintedLiteral {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (hj : v_j ∈ ι.dom) (e : Fin ι.tree.numEdges) (rev : Bool)
    (s : Type1PrintedLiteralSol) : Prop :=
  let a := (edgeEndpoints ι.tree e rev).1; let b := (edgeEndpoints ι.tree e rev).2
  let da v hv := dist (ι.toPt v hv) (.vertex a); let db v hv := dist (ι.toPt v hv) (.vertex b)
  0 ≤ s.x_a ∧ 0 ≤ s.x_b ∧ 0 ≤ s.x_c ∧ s.x_a + s.x_c = dist (.vertex a : ι.tree.Point) (.vertex b) ∧
    (da v_j hj < db v_j hj → da v_j hj + s.x_a + s.x_c = (G.dist v_i v_j : ℝ)) ∧
    (db v_j hj < da v_j hj → db v_j hj + s.x_b + s.x_c = (G.dist v_i v_j : ℝ)) ∧
    ∀ v (hv : v ∈ ι.dom), (da v hv < db v hv → da v hv + s.x_a + s.x_c ≤ (G.dist v_i v : ℝ)) ∧
      (db v hv < da v hv → db v hv + s.x_b + s.x_c ≤ (G.dist v_i v : ℝ))

/-- Repaired linear feasibility system for Algorithm 4.4 (`extension_type_2`), including `d = 0`. -/
@[expose] def Type2Feasible {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (e₁ e₂ : Fin ι.tree.numEdges) (rev₁ rev₂ : Bool)
    (s : Type2FeasibleSol) : Prop :=
  let a₁ := (edgeEndpoints ι.tree e₁ rev₁).1; let b₁ := (edgeEndpoints ι.tree e₁ rev₁).2
  let a₂ := (edgeEndpoints ι.tree e₂ rev₂).1; let b₂ := (edgeEndpoints ι.tree e₂ rev₂).2
  let d12 := dist (.vertex b₁ : ι.tree.Point) (.vertex a₂)
  e₁ ≠ e₂ ∧ d12 ≤ dist (.vertex a₁ : ι.tree.Point) (.vertex a₂) ∧
    d12 ≤ dist (.vertex b₁ : ι.tree.Point) (.vertex b₂) ∧
    0 ≤ s.x_a1 ∧ 0 ≤ s.x_b1 ∧ 0 ≤ s.x_c1 ∧ s.x_a1 + s.x_b1 = ι.tree.graph.edgeLen e₁ ∧
    0 ≤ s.x_a2 ∧ 0 ≤ s.x_b2 ∧ 0 ≤ s.x_c2 ∧ s.x_a2 + s.x_b2 = ι.tree.graph.edgeLen e₂ ∧
    d12 + s.x_b1 + s.x_a2 + s.x_c1 + s.x_c2 = (G.dist v_i v_j : ℝ) ∧
    ∀ v (hv : v ∈ ι.dom),
      (dist (ι.toPt v hv) (.vertex a₁) < dist (ι.toPt v hv) (.vertex b₁) →
        dist (ι.toPt v hv) (.vertex a₁) + s.x_a1 + s.x_c1 ≤ (G.dist v_i v : ℝ)) ∧
      (dist (ι.toPt v hv) (.vertex b₁) < dist (ι.toPt v hv) (.vertex a₁) →
        dist (ι.toPt v hv) (.vertex b₁) + s.x_b1 + s.x_c1 ≤ (G.dist v_i v : ℝ)) ∧
      (dist (ι.toPt v hv) (.vertex a₂) < dist (ι.toPt v hv) (.vertex b₂) →
        dist (ι.toPt v hv) (.vertex a₂) + s.x_a2 + s.x_c2 ≤ (G.dist v_j v : ℝ)) ∧
      (dist (ι.toPt v hv) (.vertex b₂) < dist (ι.toPt v hv) (.vertex a₂) →
        dist (ι.toPt v hv) (.vertex b₂) + s.x_b2 + s.x_c2 ≤ (G.dist v_j v : ℝ))

/-- Linear feasibility system for Algorithm 4.5 (`extension_type_3`, Eq. (3)). -/
@[expose] def Type3Feasible {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (e : Fin ι.tree.numEdges) (rev : Bool) (s : Type3FeasibleSol) : Prop :=
  let a := (edgeEndpoints ι.tree e rev).1; let b := (edgeEndpoints ι.tree e rev).2
  let da v hv := dist (ι.toPt v hv) (.vertex a); let db v hv := dist (ι.toPt v hv) (.vertex b)
  0 ≤ s.x_a ∧ 0 ≤ s.x_b ∧ 0 ≤ s.x_o ∧ 0 ≤ s.x_c1 ∧ 0 ≤ s.x_c2 ∧
    s.x_a + s.x_b = ι.tree.graph.edgeLen e ∧ s.x_c1 + s.x_c2 = (G.dist v_i v_j : ℝ) ∧
    ∀ v (hv : v ∈ ι.dom),
      (da v hv < db v hv → da v hv + s.x_a + s.x_o + s.x_c1 = (G.dist v v_i : ℝ) ∧
        da v hv + s.x_a + s.x_o + s.x_c2 = (G.dist v v_j : ℝ)) ∧
      (db v hv < da v hv → db v hv + s.x_b + s.x_o + s.x_c1 = (G.dist v v_i : ℝ) ∧
        db v hv + s.x_b + s.x_o + s.x_c2 = (G.dist v v_j : ℝ))

/-- Oriented linear feasibility system for Algorithm 4.6 (`extension_type_4`, Eq. (4)). -/
@[expose] def Type4Feasible {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (e : Fin ι.tree.numEdges) (rev : Bool) (s : Type4FeasibleSol) : Prop :=
  let a := (edgeEndpoints ι.tree e rev).1; let b := (edgeEndpoints ι.tree e rev).2
  let da v hv := dist (ι.toPt v hv) (.vertex a); let db v hv := dist (ι.toPt v hv) (.vertex b)
  0 ≤ s.x_a ∧ 0 ≤ s.x_b ∧ 0 ≤ s.x_o ∧ 0 ≤ s.x_c1 ∧ 0 ≤ s.x_c2 ∧
    s.x_a + s.x_o + s.x_b = ι.tree.graph.edgeLen e ∧
    s.x_c1 + s.x_o + s.x_c2 = (G.dist v_i v_j : ℝ) ∧
    ∀ v (hv : v ∈ ι.dom),
      (da v hv < db v hv → da v hv + s.x_a + s.x_c1 = (G.dist v v_i : ℝ) ∧
        da v hv + s.x_a + s.x_o + s.x_c2 = (G.dist v v_j : ℝ)) ∧
      (db v hv < da v hv → db v hv + s.x_b + s.x_o + s.x_c1 = (G.dist v v_i : ℝ) ∧
        db v hv + s.x_b + s.x_c2 = (G.dist v v_j : ℝ))

private lemma split_edge_apply {V : Type*} {G : SimpleGraph V} {ι : VertexPartialTreeMap G}
    {e : Fin ι.tree.numEdges} {rev : Bool} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hts : t + s = ι.tree.graph.edgeLen e) {P : ℝ → Prop} (v : V) (hv : v ∈ ι.dom)
    (h1 : dist (ι.toPt v hv) (.vertex (edgeEndpoints ι.tree e rev).1) <
        dist (ι.toPt v hv) (.vertex (edgeEndpoints ι.tree e rev).2) →
      P (dist (ι.toPt v hv) (.vertex (edgeEndpoints ι.tree e rev).1) + t))
    (h2 : dist (ι.toPt v hv) (.vertex (edgeEndpoints ι.tree e rev).2) <
        dist (ι.toPt v hv) (.vertex (edgeEndpoints ι.tree e rev).1) →
      P (dist (ι.toPt v hv) (.vertex (edgeEndpoints ι.tree e rev).2) + s)) :
    P (dist (ι.toPt v hv) (edgePoint ι.tree e rev t)) := by
  rw [dist_vert_edgePt_split ι.tree e rev ht hs hts]
  split_ifs with hlt
  · exact h1 hlt
  · exact h2 (lt_of_le_of_ne (not_lt.mp hlt) (vertex_dist_edgeEndpoints_ne ι.tree e rev _).symm)

/-- Result of a single-vertex tree extension (`extension_type_1`). -/
structure ExtOneRes {V : Type*} (G : SimpleGraph V) (ι : VertexPartialTreeMap G)
    (v_i : V) (o : ι.tree.Point) (ℓ : ℝ) where
  /-- Extended vertex-valued partial tree map on `{v_i} ∪ ι.dom`. -/ ext : VertexPartialTreeMap G
  /-- Exact membership characterization for `ext.dom`. -/
  mem_dom : ∀ v, v ∈ ext.dom ↔ v = v_i ∨ v ∈ ι.dom
  /-- Membership of `v_i` in `ext.dom`. -/ mem_new : v_i ∈ ext.dom
  /-- Inclusion `ι.dom ⊆ ext.dom`. -/ mem_of_mem : ∀ {v}, v ∈ ι.dom → v ∈ ext.dom
  /-- Isometric embedding `ι.tree.Point → ext.tree.Point`. -/ emb : ι.tree.Point → ext.tree.Point
  /-- Proof that `emb` is an isometry. -/ isometry_emb : Isometry emb
  /-- Compatibility with `ι` on `ι.dom`. -/
  extends_on_dom : ∀ v (hv : v ∈ ι.dom), ext.toPt v (mem_of_mem hv) = emb (ι.toPt v hv)
  /-- Distance formula from new vertex to `emb x`. -/
  dist_new_emb : ∀ x : ι.tree.Point, dist (ext.toPt v_i mem_new) (emb x) = dist x o + ℓ

private noncomputable def extendOneAt {V : Type*} {G : SimpleGraph V}
    (ι : VertexPartialTreeMap G) (v_i : V) (hv_i : v_i ∉ ι.dom) (o : ι.tree.Point) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hlip : ∀ v (hv : v ∈ ι.dom), dist (ι.toPt v hv) o + ℓ ≤ (G.dist v_i v : ℝ)) :
    ExtOneRes G ι v_i o ℓ := by
  classical
  let pa := attachPoint ι.tree o hℓ; let dom' := insert v_i ι.dom
  let toV : ∀ v ∈ dom', Fin pa.tree.numVerts := fun v hv ↦
    if h : v = v_i then pa.ptVert
    else pa.embVert (ι.toVert v ((Finset.mem_insert.mp hv).resolve_left h))
  have hmem_old : ∀ {v : V} (hv : v ∈ dom') (hne : v ≠ v_i),
      (.vertex (toV v hv) : pa.tree.Point) =
        pa.emb (ι.toPt v ((Finset.mem_insert.mp hv).resolve_left hne)) :=
    fun hv hne ↦ by simp only [toV, dite_eq_right (fun h ↦ absurd h hne), ← pa.emb_vertex]
  have hdist : ∀ u (hu : u ∈ dom') w (hw : w ∈ dom'),
      dist (.vertex (toV u hu) : pa.tree.Point) (.vertex (toV w hw)) ≤ (G.dist u w : ℝ) := by
    intro u hu w hw; by_cases hu' : u = v_i <;> by_cases hw' : w = v_i
    · subst hu' hw'; simp
    · subst hu'; simp only [toV, ↓reduceDIte]
      rw [hmem_old hw hw', dist_comm, pa.dist_emb_pt]; exact hlip w _
    · subst hw'; simp only [toV, ↓reduceDIte]
      rw [hmem_old hu hu', pa.dist_emb_pt, G.dist_comm]; exact hlip u _
    · rw [hmem_old hu hu', hmem_old hw hw', pa.isometry_emb.dist_eq]; exact ι.lipschitz _ _ _ _
  let ext : VertexPartialTreeMap G := ⟨dom', pa.tree, toV, hdist⟩
  have hnew : ext.toPt v_i (Finset.mem_insert_self v_i ι.dom) = .vertex pa.ptVert := by
    simp [ext, VertexPartialTreeMap.toPt, toV]
  exact ⟨ext, fun _ ↦ Finset.mem_insert, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem,
    pa.emb, pa.isometry_emb,
    fun v hv ↦ hmem_old (Finset.mem_insert_of_mem hv) (fun h ↦ hv_i (h ▸ hv)),
    fun x ↦ by rw [hnew, dist_comm, pa.dist_emb_pt]⟩

/-- Result of a two-vertex tree extension (`extension_type_2`/`3`/`4`). -/
structure ExtTwoRes {V : Type*} (G : SimpleGraph V) (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (o₁ o₂ : ι.tree.Point) (ℓ₁ ℓ₂ : ℝ) where
  /-- Extended vertex-valued partial tree map on `{v_i, v_j} ∪ ι.dom`. -/
  ext : VertexPartialTreeMap G
  /-- Exact membership characterization for `ext.dom`. -/
  mem_dom : ∀ v, v ∈ ext.dom ↔ v = v_i ∨ v = v_j ∨ v ∈ ι.dom
  /-- Membership of `v_i` in `ext.dom`. -/ mem_left : v_i ∈ ext.dom
  /-- Membership of `v_j` in `ext.dom`. -/ mem_right : v_j ∈ ext.dom
  /-- Inclusion `ι.dom ⊆ ext.dom`. -/ mem_of_mem : ∀ {v}, v ∈ ι.dom → v ∈ ext.dom
  /-- Isometric embedding `ι.tree.Point → ext.tree.Point`. -/ emb : ι.tree.Point → ext.tree.Point
  /-- Proof that `emb` is an isometry. -/ isometry_emb : Isometry emb
  /-- Compatibility with `ι` on `ι.dom`. -/
  extends_on_dom : ∀ v (hv : v ∈ ι.dom), ext.toPt v (mem_of_mem hv) = emb (ι.toPt v hv)
  /-- Distance from `v_i` to `emb x`. -/
  dist_left_emb : ∀ x : ι.tree.Point, dist (ext.toPt v_i mem_left) (emb x) = dist x o₁ + ℓ₁
  /-- Distance from `v_j` to `emb x`. -/
  dist_right_emb : ∀ x : ι.tree.Point, dist (ext.toPt v_j mem_right) (emb x) = dist x o₂ + ℓ₂
  /-- Realization of `G.dist v_i v_j`. -/
  dist_left_right : dist (ext.toPt v_i mem_left) (ext.toPt v_j mem_right) = (G.dist v_i v_j : ℝ)

/-- Every `ExtTwoRes` witnesses `IsExtensionRealizingDist`. -/
theorem ExtTwoRes.realizes {V : Type*} {G : SimpleGraph V} {ι : VertexPartialTreeMap G}
    {v_i v_j : V} {o₁ o₂ : ι.tree.Point} {ℓ₁ ℓ₂ : ℝ} (r : ExtTwoRes G ι v_i v_j o₁ o₂ ℓ₁ ℓ₂) :
    IsExtensionRealizingDist ι.toPartialTreeMap r.ext.toPartialTreeMap v_i v_j :=
  ⟨fun _ hv ↦ r.mem_of_mem hv, r.emb, r.isometry_emb, r.extends_on_dom,
    r.mem_left, r.mem_right, r.dist_left_right⟩

private noncomputable def extendTwoAt {V : Type*} {G : SimpleGraph V}
    (ι : VertexPartialTreeMap G) (v_i v_j : V) (hv_i : v_i ∉ ι.dom) (hv_j : v_j ∉ ι.dom)
    (hij : v_i ≠ v_j) (o₁ o₂ : ι.tree.Point) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 ≤ ℓ₁) (hℓ₂ : 0 ≤ ℓ₂)
    (hlip1 : ∀ v (hv : v ∈ ι.dom), dist (ι.toPt v hv) o₁ + ℓ₁ ≤ (G.dist v_i v : ℝ))
    (hlip2 : ∀ v (hv : v ∈ ι.dom), dist (ι.toPt v hv) o₂ + ℓ₂ ≤ (G.dist v_j v : ℝ))
    (h12 : dist o₁ o₂ + ℓ₁ + ℓ₂ = (G.dist v_i v_j : ℝ)) : ExtTwoRes G ι v_i v_j o₁ o₂ ℓ₁ ℓ₂ := by
  let r1 := extendOneAt ι v_i hv_i o₁ hℓ₁ hlip1
  have hvj1 : v_j ∉ r1.ext.dom := by
    rw [r1.mem_dom]; rintro (rfl | hj0); exacts [hij rfl, hv_j hj0]
  have hlip2' : ∀ v (hv : v ∈ r1.ext.dom),
      dist (r1.ext.toPt v hv) (r1.emb o₂) + ℓ₂ ≤ (G.dist v_j v : ℝ) := fun v hv ↦ by
    rcases (r1.mem_dom v).mp hv with hv_eq | hv0
    · subst hv_eq
      rw [show r1.ext.toPt v hv = r1.ext.toPt v r1.mem_new from rfl,
        r1.dist_new_emb o₂, dist_comm o₂ o₁, G.dist_comm (u := v_j)]; linarith
    · rw [show r1.ext.toPt v hv = r1.emb (ι.toPt v hv0) from r1.extends_on_dom v hv0,
        r1.isometry_emb.dist_eq]; exact hlip2 v hv0
  let r2 := extendOneAt r1.ext v_j hvj1 (r1.emb o₂) hℓ₂ hlip2'
  have h12' : dist (r2.ext.toPt v_i (r2.mem_of_mem r1.mem_new)) (r2.ext.toPt v_j r2.mem_new) =
      (G.dist v_i v_j : ℝ) := by
    rw [dist_comm, r2.extends_on_dom v_i r1.mem_new, r2.dist_new_emb,
      r1.dist_new_emb o₂, dist_comm o₂ o₁]; exact h12
  refine ⟨r2.ext, fun v ↦ ?_, r2.mem_of_mem r1.mem_new, r2.mem_new,
    fun hv ↦ r2.mem_of_mem (r1.mem_of_mem hv), r2.emb ∘ r1.emb,
    r2.isometry_emb.comp r1.isometry_emb,
    fun v hv ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, h12'⟩
  · simp only [r2.mem_dom, r1.mem_dom]; tauto
  · rw [Function.comp_apply, ← r1.extends_on_dom v hv]; exact r2.extends_on_dom v (r1.mem_of_mem hv)
  · rw [r2.extends_on_dom _ r1.mem_new, Function.comp_apply, r2.isometry_emb.dist_eq,
      r1.dist_new_emb x]
  · rw [Function.comp_apply, r2.dist_new_emb (r1.emb x), r1.isometry_emb.dist_eq]

/-- Constructive soundness of Algorithm 4.2 (`extension_type_1`). -/
noncomputable def extendType1 {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (hi : v_i ∉ ι.dom) (hj : v_j ∈ ι.dom) (e : Fin ι.tree.numEdges) (rev : Bool)
    (s : Type1FeasibleSol) (hs : Type1Feasible ι v_i v_j hj e rev s) :
    ExtOneRes G ι v_i (edgePoint ι.tree e rev s.x_a) s.x_c :=
  extendOneAt ι v_i hi (edgePoint ι.tree e rev s.x_a) hs.2.2.1 fun v hv ↦
    split_edge_apply (P := fun d ↦ d + s.x_c ≤ (G.dist v_i v : ℝ))
      hs.1 hs.2.1 hs.2.2.2.1 v hv (hs.2.2.2.2.2.2 v hv).1 (hs.2.2.2.2.2.2 v hv).2

/-- Every `extendType1` witnesses `IsExtensionRealizingDist` for `d_G(v_i, v_j)`. -/
theorem extendType1_realizes {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (hi : v_i ∉ ι.dom) (hj : v_j ∈ ι.dom) (e : Fin ι.tree.numEdges) (rev : Bool)
    (s : Type1FeasibleSol) (hs : Type1Feasible ι v_i v_j hj e rev s) :
    IsExtensionRealizingDist ι.toPartialTreeMap
      (extendType1 ι v_i v_j hi hj e rev s hs).ext.toPartialTreeMap v_i v_j := by
  let r := extendType1 ι v_i v_j hi hj e rev s hs
  refine ⟨fun _ hv ↦ r.mem_of_mem hv, r.emb, r.isometry_emb, r.extends_on_dom,
    r.mem_new, r.mem_of_mem hj, ?_⟩
  change dist (r.ext.toPt v_i r.mem_new) (r.ext.toPt v_j (r.mem_of_mem hj)) = (G.dist v_i v_j : ℝ)
  rw [r.extends_on_dom v_j hj, r.dist_new_emb (ι.toPt v_j hj)]
  exact split_edge_apply (P := fun d ↦ d + s.x_c = (G.dist v_i v_j : ℝ))
    hs.1 hs.2.1 hs.2.2.2.1 v_j hj hs.2.2.2.2.1 hs.2.2.2.2.2.1

/-- Constructive soundness of Algorithm 4.4 (`extension_type_2`). -/
noncomputable def extendType2 {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (hi : v_i ∉ ι.dom) (hj : v_j ∉ ι.dom) (hij : v_i ≠ v_j)
    (e₁ e₂ : Fin ι.tree.numEdges) (rev₁ rev₂ : Bool) (s : Type2FeasibleSol)
    (hs : Type2Feasible ι v_i v_j e₁ e₂ rev₁ rev₂ s) :
    ExtTwoRes G ι v_i v_j (edgePoint ι.tree e₁ rev₁ s.x_a1)
      (edgePoint ι.tree e₂ rev₂ s.x_a2) s.x_c1 s.x_c2 := by
  rcases hs with ⟨hne, hm1, hm2, ha1, hb1, hc1, hL1, ha2, hb2, hc2, hL2, h12, hdom⟩
  exact extendTwoAt ι v_i v_j hi hj hij _ _ hc1 hc2
    (fun v hv ↦ split_edge_apply (P := fun d ↦ d + s.x_c1 ≤ (G.dist v_i v : ℝ))
      ha1 hb1 hL1 v hv (hdom v hv).1 (hdom v hv).2.1)
    (fun v hv ↦ split_edge_apply (P := fun d ↦ d + s.x_c2 ≤ (G.dist v_j v : ℝ))
      ha2 hb2 hL2 v hv (hdom v hv).2.2.1 (hdom v hv).2.2.2)
    (by
      rw [dist_edgePoint_edgePoint_distinct ι.tree hne rev₁ rev₂ hm1 hm2 ha1 (by linarith) ha2
        (by linarith), show ι.tree.graph.edgeLen e₁ - s.x_a1 = s.x_b1 by linarith]; linarith)

/-- Constructive soundness of Algorithm 4.5 (`extension_type_3`). -/
noncomputable def extendType3 {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (hi : v_i ∉ ι.dom) (hj : v_j ∉ ι.dom) (hij : v_i ≠ v_j)
    (e : Fin ι.tree.numEdges) (rev : Bool) (s : Type3FeasibleSol)
    (hs : Type3Feasible ι v_i v_j e rev s) :
    ExtTwoRes G ι v_i v_j (edgePoint ι.tree e rev s.x_a)
      (edgePoint ι.tree e rev s.x_a) (s.x_o + s.x_c1) (s.x_o + s.x_c2) := by
  rcases hs with ⟨ha, hb, ho, hc1, hc2, hL, hij_eq, hdom⟩
  let o := edgePoint ι.tree e rev s.x_a; let pa0 := attachPoint ι.tree o ho
  let ι0 : VertexPartialTreeMap G :=
    ⟨ι.dom, pa0.tree, fun v hv ↦ pa0.embVert (ι.toVert v hv), fun u hu w hw ↦ by
      rw [← pa0.emb_vertex, ← pa0.emb_vertex, pa0.isometry_emb.dist_eq]
      exact ι.lipschitz u hu w hw⟩
  have hbd : ∀ v (hv : v ∈ ι0.dom),
      dist (ι0.toPt v hv) (.vertex pa0.ptVert) = dist (ι.toPt v hv) o + s.x_o := fun v hv ↦ by
    change dist (.vertex (pa0.embVert (ι.toVert v hv)) : pa0.tree.Point) (.vertex pa0.ptVert) = _
    rw [← pa0.emb_vertex, pa0.dist_emb_pt]
  have heq : ∀ v (hv : v ∈ ι.dom),
      (dist (ι.toPt v hv) o + s.x_o + s.x_c1 = (G.dist v_i v : ℝ)) ∧
      (dist (ι.toPt v hv) o + s.x_o + s.x_c2 = (G.dist v_j v : ℝ)) := fun v hv ↦ by
    rw [G.dist_comm (u := v_i), G.dist_comm (u := v_j)]
    exact split_edge_apply
      (P := fun d ↦ d + s.x_o + s.x_c1 = (G.dist v v_i : ℝ) ∧
        d + s.x_o + s.x_c2 = (G.dist v v_j : ℝ))
      ha hb hL v hv (hdom v hv).1 (hdom v hv).2
  let r := extendTwoAt ι0 v_i v_j hi hj hij (.vertex pa0.ptVert) (.vertex pa0.ptVert) hc1 hc2
    (fun v hv ↦ by rw [hbd v hv]; exact (heq v hv).1.le)
    (fun v hv ↦ by rw [hbd v hv]; exact (heq v hv).2.le)
    (by rw [dist_self, zero_add]; exact hij_eq)
  refine ⟨r.ext, r.mem_dom, r.mem_left, r.mem_right, r.mem_of_mem, r.emb ∘ pa0.emb,
    r.isometry_emb.comp pa0.isometry_emb, fun v hv ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, r.dist_left_right⟩
  · rw [Function.comp_apply, pa0.emb_vertex]; exact r.extends_on_dom v hv
  · rw [Function.comp_apply, r.dist_left_emb (pa0.emb x), pa0.dist_emb_pt]; ring
  · rw [Function.comp_apply, r.dist_right_emb (pa0.emb x), pa0.dist_emb_pt]; ring

/-- Constructive soundness of Algorithm 4.6 (`extension_type_4`). -/
noncomputable def extendType4 {V : Type*} {G : SimpleGraph V} (ι : VertexPartialTreeMap G)
    (v_i v_j : V) (hi : v_i ∉ ι.dom) (hj : v_j ∉ ι.dom) (hij : v_i ≠ v_j)
    (e : Fin ι.tree.numEdges) (rev : Bool) (s : Type4FeasibleSol)
    (hs : Type4Feasible ι v_i v_j e rev s) :
    ExtTwoRes G ι v_i v_j (edgePoint ι.tree e rev s.x_a)
      (edgePoint ι.tree e rev (s.x_a + s.x_o)) s.x_c1 s.x_c2 := by
  rcases hs with ⟨ha, hb, ho, hc1, hc2, hL, hij_eq, hdom⟩
  exact extendTwoAt ι v_i v_j hi hj hij _ _ hc1 hc2
    (fun v hv ↦ split_edge_apply (P := fun d ↦ d + s.x_c1 ≤ (G.dist v_i v : ℝ))
      ha (s := s.x_o + s.x_b) (by linarith) (by linarith) v hv
      (fun h ↦ by rw [G.dist_comm]; exact (hdom v hv).1 h |>.1.le)
      (fun h ↦ by rw [G.dist_comm]; linarith [(hdom v hv).2 h |>.1]))
    (fun v hv ↦ split_edge_apply (P := fun d ↦ d + s.x_c2 ≤ (G.dist v_j v : ℝ))
      (t := s.x_a + s.x_o) (by linarith) hb (by linarith) v hv
      (fun h ↦ by rw [G.dist_comm]; linarith [(hdom v hv).1 h |>.2])
      (fun h ↦ by rw [G.dist_comm]; exact (hdom v hv).2 h |>.2.le))
    (by
      rw [dist_edgePoint_edgePoint_same ι.tree e rev ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩,
        show s.x_a + s.x_o - s.x_a = s.x_o by ring, abs_of_nonneg ho]; linarith)

end PartialMapsAndExtensions

/-! ### 2. Concrete Examples: $P_4$ Typo Counterexample and House-with-Garden (Example 4.3) -/

section ConcreteExamples

private lemma path4_dist_eq (u v : Fin 4) :
    (SimpleGraph.pathGraph 4).dist u v = if u.1 ≤ v.1 then v.1 - u.1 else u.1 - v.1 := by
  have hP4 : (SimpleGraph.pathGraph 4).Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hwalk : ∀ (d : ℕ) (a b : Fin 4), a.1 ≤ b.1 → b.1 - a.1 = d →
      (SimpleGraph.pathGraph 4).dist a b ≤ d := by
    intro d; induction d with
    | zero => intro a b _ hd; obtain rfl : a = b := Fin.ext (by omega); simp
    | succ d ih =>
      intro a b hab hd; let m : Fin 4 := ⟨a.1 + 1, by omega⟩
      have hm : m.1 = a.1 + 1 := rfl
      have hadj : (SimpleGraph.pathGraph 4).Adj a m := by simp [SimpleGraph.pathGraph_adj, m]
      exact (hP4.dist_triangle (u := a) (v := m) (w := b)).trans (by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
        have := ih m b (by omega) (by omega); omega)
  have hlow : |((u.1 : ℕ) : ℝ) - ((v.1 : ℕ) : ℝ)| ≤ ((SimpleGraph.pathGraph 4).dist u v : ℝ) := by
    simpa only [Real.dist_eq] using dist_le_graph_dist_of_adj hP4 (f := fun k : Fin 4 ↦ (k.1 : ℝ))
      (fun x y hxy ↦ by
        rw [SimpleGraph.pathGraph_adj] at hxy; rw [Real.dist_eq, abs_le]
        rcases hxy with h | h
        · have h' : (x.1 : ℝ) + 1 = (y.1 : ℝ) := by exact_mod_cast h
          constructor <;> linarith
        · have h' : (y.1 : ℝ) + 1 = (x.1 : ℝ) := by exact_mod_cast h
          constructor <;> linarith) u v
  split_ifs with huv
  · refine le_antisymm (hwalk (v.1 - u.1) u v huv rfl) ?_
    have hcast : ((v.1 - u.1 : ℕ) : ℝ) = (v.1 : ℝ) - (u.1 : ℝ) := Nat.cast_sub huv
    have h1 := (abs_le.mp hlow).1
    exact_mod_cast (by linarith : ((v.1 - u.1 : ℕ) : ℝ) ≤ ((SimpleGraph.pathGraph 4).dist u v : ℝ))
  · have hvu : v.1 ≤ u.1 := by omega
    rw [@SimpleGraph.dist_comm _ (SimpleGraph.pathGraph 4)]
    refine le_antisymm (hwalk (u.1 - v.1) v u hvu rfl) ?_
    have hcast : ((u.1 - v.1 : ℕ) : ℝ) = (u.1 : ℝ) - (v.1 : ℝ) := Nat.cast_sub hvu
    have h2 := (abs_le.mp hlow).2
    rw [@SimpleGraph.dist_comm _ (SimpleGraph.pathGraph 4)] at h2
    exact_mod_cast (by linarith : ((u.1 - v.1 : ℕ) : ℝ) ≤ ((SimpleGraph.pathGraph 4).dist v u : ℝ))

private noncomputable def path4Tree : FinMetricTree :=
  pathTree 1 (fun _ ↦ 2) (fun _ ↦ by norm_num)

private lemma dist_path4Tree_vertex (u v : Fin path4Tree.numVerts) :
    dist (.vertex u : path4Tree.Point) (.vertex v) =
      |pathPref 1 (fun _ ↦ 2) v.1 - pathPref 1 (fun _ ↦ 2) u.1| :=
  dist_pathTree_vertex' 1 (fun _ ↦ 2) (fun _ ↦ by norm_num) u v

/-- Partial map on `P_4` sending `{0, 2}` onto a length-`2` segment tree. -/
noncomputable def path4PartialMap : VertexPartialTreeMap (SimpleGraph.pathGraph 4) where
  dom := {0, 2}
  tree := path4Tree
  toVert v _ := if v = 0 then ⟨0, by simp [path4Tree]⟩ else ⟨1, by simp [path4Tree]⟩
  lipschitz u hu w hw := by
    rw [dist_path4Tree_vertex, path4_dist_eq]
    fin_cases u <;> fin_cases w <;> simp_all [pathPref_def]

@[simp] private lemma path4PartialMap_dom : path4PartialMap.dom = {0, 2} := rfl

@[simp] private lemma path4PartialMap_numEdges : path4PartialMap.tree.numEdges = 1 := rfl

private lemma dist_path4_vertex (u v : Fin path4PartialMap.tree.numVerts) :
    dist (.vertex u : path4PartialMap.tree.Point) (.vertex v) =
      |pathPref 1 (fun _ ↦ 2) v.1 - pathPref 1 (fun _ ↦ 2) u.1| :=
  dist_path4Tree_vertex u v

private lemma path4_src_val (e : Fin path4PartialMap.tree.numEdges) :
    (path4PartialMap.tree.graph.src e).1 = e.1 := rfl

private lemma path4_tgt_val (e : Fin path4PartialMap.tree.numEdges) :
    (path4PartialMap.tree.graph.tgt e).1 = e.1 + 1 := rfl

private lemma path4_edgeLen (e : Fin path4PartialMap.tree.numEdges) :
    path4PartialMap.tree.graph.edgeLen e = 2 := rfl

private lemma path4PartialMap_toPt_val (v : Fin 4) (hv : v ∈ path4PartialMap.dom) :
    (path4PartialMap.toVert v hv).1 = if v = 0 then 0 else 1 := by
  change (if v = 0 then (⟨0, by simp [path4Tree]⟩ : Fin path4Tree.numVerts)
    else ⟨1, by simp [path4Tree]⟩).1 = _
  split_ifs <;> rfl

/-- Counterexample witnessing Eq. (1)'s typo (`x_a + x_c = d_Γ(a,b)`): `Type1PrintedLiteral`
has no solution when embedding `3` (realizing `d(3,0)=3`) from `{0,2}` on `P_4`. -/
theorem not_type1PrintedLiteral_path4 (e : Fin path4PartialMap.tree.numEdges) (rev : Bool)
    (sol : Type1PrintedLiteralSol) :
    ¬ Type1PrintedLiteral path4PartialMap 3 0 (by simp) e rev sol := by
  intro h
  have he0 : e = ⟨0, by simp⟩ := Fin.ext (by have := e.isLt; simp at this; omega)
  subst he0
  have h2mem : (2 : Fin 4) ∈ path4PartialMap.dom := by simp
  have h1 := h.2.2.2.1; have h2 := h.2.2.2.2.1; have h3 := (h.2.2.2.2.2.2 2 h2mem).1
  cases rev <;> simp only [VertexPartialTreeMap.toPt_def, edgeEndpoints_def, Bool.false_eq_true,
    ↓reduceIte, dist_path4_vertex, path4_src_val, path4_tgt_val, path4PartialMap_toPt_val,
    pathPref_def, path4_dist_eq] at h1 h2 h3
  · simp at h1 h2; linarith
  · simp at h1 h3; linarith

/-- The repaired `Type1Feasible` succeeds on `path4PartialMap` with
`(x_a, x_b, x_c) = (2, 0, 1)`. -/
theorem exists_type1Feasible_path4 :
    ∃ (e : Fin path4PartialMap.tree.numEdges) (rev : Bool) (sol : Type1FeasibleSol),
      Type1Feasible path4PartialMap 3 0 (by simp) e rev sol := by
  refine ⟨⟨0, by simp⟩, false, ⟨2, 0, 1⟩, by norm_num, by norm_num, by norm_num,
    by rw [path4_edgeLen]; norm_num, ?_, ?_, fun v hv ↦ ?_⟩ <;>
    simp only [VertexPartialTreeMap.toPt_def, edgeEndpoints_def, Bool.false_eq_true, ↓reduceIte,
      dist_path4_vertex, path4_src_val, path4_tgt_val, path4PartialMap_toPt_val, pathPref_def,
      path4_dist_eq]
  · intro _; simp; norm_num
  · intro h; exfalso; simp at h; norm_num at h
  · rw [path4PartialMap_dom] at hv
    fin_cases v <;> simp_all; norm_num

/-- Boolean adjacency of the 6-vertex house-with-garden graph (0-indexed from `1..6`). -/
@[expose] def houseGardenAdjBool (u v : Fin 6) : Bool :=
  decide ((u.1, v.1) ∈ ([(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3),
    (4, 5), (5, 4), (2, 4), (4, 2), (1, 5), (5, 1)] : List (ℕ × ℕ)))

/-- The 6-vertex house-with-garden graph (`Example 4.3`). -/
@[expose] def houseGardenGraph : SimpleGraph (Fin 6) where
  Adj u v := houseGardenAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Decidable adjacency for `houseGardenGraph`. -/
instance instDecidableRelHouseGardenAdj : DecidableRel houseGardenGraph.Adj :=
  fun u v ↦ by change Decidable (houseGardenAdjBool u v = true); infer_instance

private def hgDist (u v : Fin 6) : ℕ :=
  if u = v then 0 else if houseGardenAdjBool u v then 1
  else if (Finset.univ.filter fun m : Fin 6 ↦
      houseGardenAdjBool u m && houseGardenAdjBool m v).Nonempty
  then 2 else 3

private lemma houseGarden_walk_le (u v : Fin 6) :
    ∃ p : houseGardenGraph.Walk u v, p.length ≤ hgDist u v := by
  by_cases h0 : u = v; · subst h0; exact ⟨.nil, by simp [hgDist]⟩
  by_cases h1 : houseGardenAdjBool u v
  · exact ⟨.cons h1 .nil, by change 1 ≤ hgDist u v; simp [hgDist, h0, h1]⟩
  by_cases h2 : (Finset.univ.filter fun m : Fin 6 ↦
      houseGardenAdjBool u m && houseGardenAdjBool m v).Nonempty
  · obtain ⟨m, hm⟩ := h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hm
    refine ⟨.cons hm.1 (.cons hm.2 .nil), ?_⟩
    change 2 ≤ hgDist u v
    simp only [hgDist, ite_eq_right (fun h ↦ absurd h h0), ite_eq_right (fun h ↦ absurd h h1)]
    split_ifs <;> omega
  have h3 : ∀ a b : Fin 6, a ≠ b → houseGardenAdjBool a b = false →
      ¬ (Finset.univ.filter fun m : Fin 6 ↦
          houseGardenAdjBool a m && houseGardenAdjBool m b).Nonempty
      → ∃ m₁ m₂ : Fin 6, houseGardenAdjBool a m₁ = true ∧ houseGardenAdjBool m₁ m₂ = true ∧
        houseGardenAdjBool m₂ b = true := by decide
  obtain ⟨m₁, m₂, ha, hb, hc⟩ := h3 u v h0 (Bool.eq_false_iff.mpr h1) h2
  refine ⟨.cons ha (.cons hb (.cons hc .nil)), ?_⟩
  change 3 ≤ hgDist u v
  simp only [hgDist, ite_eq_right (fun h ↦ absurd h h0), ite_eq_right (fun h ↦ absurd h h1),
    ite_eq_right (fun h ↦ absurd h h2)]
  exact le_rfl

/-- `houseGardenGraph` is connected. -/
theorem houseGardenGraph_connected : houseGardenGraph.Connected :=
  ⟨fun u v ↦ let ⟨p, _⟩ := houseGarden_walk_le u v; ⟨p⟩⟩

private lemma houseGarden_dist_eq (u v : Fin 6) : houseGardenGraph.dist u v = hgDist u v := by
  have hstep : ∀ a x y : Fin 6, houseGardenAdjBool x y = true →
      hgDist a x ≤ hgDist a y + 1 := by decide
  have hsym : ∀ x y : Fin 6, hgDist x y = hgDist y x := by decide
  have hwalk_le : ∀ {a b : Fin 6} (p : houseGardenGraph.Walk a b), hgDist a b ≤ p.length := by
    intro a b p; induction p with
    | nil => simp [hgDist]
    | @cons u v w hadj _ ih =>
      have h1 := hstep w u v hadj
      rw [hsym w u, hsym w v] at h1
      simp only [SimpleGraph.Walk.length_cons]; omega
  obtain ⟨p, hp⟩ := houseGarden_walk_le u v
  exact le_antisymm ((SimpleGraph.dist_le p).trans hp)
    (by simpa [houseGardenGraph_connected.geodesicWalk_length] using
      hwalk_le (houseGardenGraph_connected.geodesicWalk u v))

private noncomputable def hgTree : FinMetricTree :=
  pathTree 3 (fun _ ↦ 1) (fun _ ↦ zero_lt_one)

private lemma dist_hgTree_vertex (u v : Fin hgTree.numVerts) :
    dist (.vertex u : hgTree.Point) (.vertex v) =
      |pathPref 3 (fun _ ↦ 1) v.1 - pathPref 3 (fun _ ↦ 1) u.1| :=
  dist_pathTree_vertex' 3 (fun _ ↦ 1) (fun _ ↦ zero_lt_one) u v

private def hgVertVal (v : Fin 6) : ℕ :=
  if v = 0 then 0 else if v = 1 then 1 else if v = 4 then 3 else 2

private lemma hgVertVal_lt (v : Fin 6) : hgVertVal v < hgTree.numVerts := by
  change hgVertVal v < 4
  fin_cases v <;> decide

private lemma pathPref_three_ones (k : ℕ) (hk : k < 4) :
    pathPref 3 (fun _ ↦ (1 : ℝ)) k = (k : ℝ) := by
  simp only [pathPref_def, Fin.sum_univ_three]
  interval_cases k <;> norm_num

/-- Partial map $\iota$ of Example 4.3 (`0↦0, 1↦1, 2↦2, 5↦2, 4↦3`) on `houseGardenGraph`. -/
noncomputable def houseGardenPartialMap : VertexPartialTreeMap houseGardenGraph where
  dom := {0, 1, 2, 4, 5}
  tree := hgTree
  toVert v _ := ⟨hgVertVal v, hgVertVal_lt v⟩
  lipschitz u hu w hw := by
    rw [dist_hgTree_vertex, houseGarden_dist_eq]
    have hchk : ∀ a b : Fin 6, a ∈ ({0, 1, 2, 4, 5} : Finset (Fin 6)) →
        b ∈ ({0, 1, 2, 4, 5} : Finset (Fin 6)) →
        hgVertVal a ≤ hgVertVal b + hgDist a b ∧ hgVertVal b ≤ hgVertVal a + hgDist a b := by decide
    have ⟨h1, h2⟩ := hchk u w hu hw
    have hu' : pathPref 3 (fun _ ↦ (1 : ℝ)) (hgVertVal u) = (hgVertVal u : ℝ) :=
      pathPref_three_ones (hgVertVal u) (hgVertVal_lt u)
    have hw' : pathPref 3 (fun _ ↦ (1 : ℝ)) (hgVertVal w) = (hgVertVal w : ℝ) :=
      pathPref_three_ones (hgVertVal w) (hgVertVal_lt w)
    change |pathPref 3 (fun _ ↦ (1 : ℝ)) (hgVertVal w) -
      pathPref 3 (fun _ ↦ (1 : ℝ)) (hgVertVal u)| ≤ (hgDist u w : ℝ)
    rw [hu', hw', abs_le]; constructor <;>
      [linarith [show (hgVertVal u : ℝ) ≤ hgVertVal w + (hgDist u w : ℝ) by exact_mod_cast h1];
       linarith [show (hgVertVal w : ℝ) ≤ hgVertVal u + (hgDist u w : ℝ) by exact_mod_cast h2]]

@[simp] private lemma houseGardenPartialMap_dom :
    houseGardenPartialMap.dom = {0, 1, 2, 4, 5} := rfl

@[simp] private lemma houseGardenPartialMap_numEdges :
    houseGardenPartialMap.tree.numEdges = 3 := rfl

private lemma dist_hg_vertex (u v : Fin houseGardenPartialMap.tree.numVerts) :
    dist (.vertex u : houseGardenPartialMap.tree.Point) (.vertex v) =
      |pathPref 3 (fun _ ↦ 1) v.1 - pathPref 3 (fun _ ↦ 1) u.1| :=
  dist_hgTree_vertex u v

private lemma hg_src_val (e : Fin houseGardenPartialMap.tree.numEdges) :
    (houseGardenPartialMap.tree.graph.src e).1 = e.1 := rfl

private lemma hg_tgt_val (e : Fin houseGardenPartialMap.tree.numEdges) :
    (houseGardenPartialMap.tree.graph.tgt e).1 = e.1 + 1 := rfl

private lemma hg_edgeLen (e : Fin houseGardenPartialMap.tree.numEdges) :
    houseGardenPartialMap.tree.graph.edgeLen e = 1 := rfl

private lemma houseGardenPartialMap_toVert_val (v : Fin 6) (hv : v ∈ houseGardenPartialMap.dom) :
    (houseGardenPartialMap.toVert v hv).1 = hgVertVal v := rfl

/-- Example 4.3: `(t, 1 - t, 1 - t)` solves `Type1Feasible` iff
`t ∈ [1/2, 1]`. -/
theorem houseGarden_type1Feasible_iff (t : ℝ) :
    Type1Feasible houseGardenPartialMap 3 0 (by simp) ⟨2, by simp⟩ false ⟨t, 1 - t, 1 - t⟩ ↔
      t ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hd3 : hgDist 3 0 = 3 ∧ hgDist 3 1 = 2 ∧ hgDist 3 2 = 1 ∧
      hgDist 3 4 = 1 ∧ hgDist 3 5 = 2 := by decide
  simp only [Type1Feasible, VertexPartialTreeMap.toPt_def, edgeEndpoints_def, Bool.false_eq_true,
    ↓reduceIte, dist_hg_vertex, hg_src_val, hg_tgt_val, hg_edgeLen,
    houseGardenPartialMap_toVert_val, houseGarden_dist_eq]
  have h4mem : (4 : Fin 6) ∈ houseGardenPartialMap.dom := by simp
  constructor
  · rintro ⟨_, h1t, _, _, _, _, hdom⟩
    have h4 := (hdom 4 h4mem).2 (by simp [pathPref_three_ones, hgVertVal]; norm_num)
    simp [pathPref_three_ones, hgVertVal, hd3.2.2.2.1] at h4
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨htl, htu⟩
    refine ⟨by linarith, by linarith, by linarith, by ring,
      fun _ ↦ by simp [pathPref_three_ones, hgVertVal, hd3.1]; ring,
      fun h ↦ absurd h (by simp [pathPref_three_ones, hgVertVal]; norm_num), fun v hv ↦ ?_⟩
    rw [houseGardenPartialMap_dom] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hp0 := pathPref_three_ones 0 (by decide)
    have hp1 := pathPref_three_ones 1 (by decide)
    have hp2 := pathPref_three_ones 2 (by decide)
    have hp3 := pathPref_three_ones 3 (by decide)
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      simp only [hgVertVal, hd3, Nat.reduceAdd, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hp0, hp1, hp2, hp3] <;>
      norm_num; linarith

/-- Example 4.3: `(1/2, 1/2, 1/2)` additionally realizes `d_G(3, 1)`,
`d_G(3, 2)`, and `d_G(3, 4)`. -/
theorem houseGarden_half_realizes_extra :
    let hfeas : Type1Feasible houseGardenPartialMap 3 0 (by simp) ⟨2, by simp⟩ false
        ⟨1 / 2, 1 / 2, 1 / 2⟩ := by
      have h := (houseGarden_type1Feasible_iff (1 / 2)).mpr ⟨le_rfl, by norm_num⟩
      have heq : (⟨1 / 2, 1 - 1 / 2, 1 - 1 / 2⟩ : Type1FeasibleSol) = ⟨1 / 2, 1 / 2, 1 / 2⟩ := by
        congr 1 <;> norm_num
      rwa [heq] at h
    let r := extendType1 houseGardenPartialMap 3 0 (by simp) (by simp) ⟨2, by simp⟩ false
      ⟨1 / 2, 1 / 2, 1 / 2⟩ hfeas
    ∀ v ∈ ({1, 2, 4} : Finset (Fin 6)), ∃ hv : v ∈ r.ext.dom,
      dist (r.ext.toPt 3 r.mem_new) (r.ext.toPt v hv) = (houseGardenGraph.dist 3 v : ℝ) := by
  intro hfeas r v hv
  have hv0 : v ∈ houseGardenPartialMap.dom := by
    rw [houseGardenPartialMap_dom]; fin_cases v <;> simp at hv ⊢
  refine ⟨r.mem_of_mem hv0, ?_⟩
  rw [r.extends_on_dom v hv0, r.dist_new_emb (houseGardenPartialMap.toPt v hv0)]
  change dist (houseGardenPartialMap.toPt v hv0)
    (edgePoint houseGardenPartialMap.tree ⟨2, by simp⟩ false (1 / 2)) + 1 / 2 = _
  rw [dist_vert_edgePt_split houseGardenPartialMap.tree ⟨2, by simp⟩ false (s := 1 / 2)
    (by norm_num) (by norm_num) (by rw [hg_edgeLen]; norm_num)]
  have hd3 : hgDist 3 1 = 2 ∧ hgDist 3 2 = 1 ∧ hgDist 3 4 = 1 := by decide
  simp only [edgeEndpoints_def, Bool.false_eq_true, ↓reduceIte,
    dist_hg_vertex, hg_src_val, hg_tgt_val, houseGardenPartialMap_toVert_val, houseGarden_dist_eq]
  fin_cases v <;> simp [pathPref_three_ones, hgVertVal, hd3] at hv ⊢ <;> norm_num

end ConcreteExamples

end Papers.arxiv_2609_19372
