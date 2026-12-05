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

public import Papers.arxiv_2608_29086.DifferentialStructure
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cochain Complex $C^\ast(M)$, First Cohomology $H^1(M)$, and Discrete Green's Theorem

Formalizes the cochain complex $C^0(M) \xrightarrow{d^0} C^1(M) \xrightarrow{d^1} C^2(M)$ on a
submesh $M \subset H_0$, exactness and closedness of $1$-cochains, Lemma `lem_b_closed`
($d^1 \beta_\sigma = 0$ for every edge-continuous section $\sigma \in \Gamma(M)$), the first
cohomology module $H^1(M) = \mathrm{Ker}_M(d^1) / \mathrm{Image}_M(d^0)$, discrete Green's
theorem via signed eastward ray-crossing winding numbers, and $H^1(K) = 0$ for every hole-free
submesh $K \subset H_0$ (in particular $H^1(H_0) = 0$).

## Main declarations

* `d0`, `d1`, `d1_comp_d0`, `d0_restrict`, `d1_restrict_eq_zero`, `example_cochain_326`:
  coboundary operators of $C^\ast(M)$, $d^1 \circ d^0 = 0$, restriction, and the Section 3.2.6
  example.
* `IsExact`, `IsClosed`, `IsExact.isClosed`, `betaOfSection_isClosed`, `kerD1`, `imageD0InKerD1`,
  `H1`, `cohomologyClass`, `cohomologyClass_eq_zero_iff`, `H1_subsingleton_iff`: exactness,
  closedness, Lemma `lem_b_closed`, and first cohomology $H^1(M)$.
* `MeshWalk`, `walkSum`, `walkConcat`, `walkReverse`, `d0_eq_zero_iff_const_on_connected`,
  `rayCross`, `walkWinding`, `walkEdgeCount`, `walkSum_eq_sum_winding_mul_d1`,
  `walkSum_closed_eq_zero_of_isHoleFree`, `isExact_of_isClosed_of_isHoleFree`,
  `H1_eq_zero_of_isHoleFree`, `H1_fullMesh_eq_zero`: walks, east-ray winding numbers, discrete
  Green's theorem, and $H^1(K) = 0$ for all hole-free submeshes.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`), Section 3.2.6.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Cochain Complex `C*(M)`: Coboundaries `d0` and `d1` -/

lemma OrientedEdge.u_mem_vertexSet {M : Submesh} (e : OrientedEdge M) : e.u ∈ vertexSet M :=
  let ⟨t, ht, hte⟩ := e.mem; ⟨t, ht, ((FlatTriangle.mem_edges_mk_iff e.isEdge).mp hte).1⟩

lemma OrientedEdge.v_mem_vertexSet {M : Submesh} (e : OrientedEdge M) : e.v ∈ vertexSet M :=
  let ⟨t, ht, hte⟩ := e.mem; ⟨t, ht, ((FlatTriangle.mem_edges_mk_iff e.isEdge).mp hte).2⟩

private lemma cochain0_eval_add {M : Submesh} (α₁ α₂ : Cochain0 M) (v : FlatVertex)
    (hv : v ∈ vertexSet M) : (α₁ + α₂).eval v hv = α₁.eval v hv + α₂.eval v hv := rfl
private lemma cochain0_eval_smul {M : Submesh} (c : ℤ) (α : Cochain0 M) (v : FlatVertex)
    (hv : v ∈ vertexSet M) : (c • α).eval v hv = c * α.eval v hv := rfl
private lemma cochain1_eval_add {M : Submesh} (β₁ β₂ : Cochain1 M) (e : OrientedEdge M) :
    (β₁ + β₂).eval e = β₁.eval e + β₂.eval e := rfl
private lemma cochain1_eval_smul {M : Submesh} (c : ℤ) (β : Cochain1 M) (e : OrientedEdge M) :
    (c • β).eval e = c * β.eval e := rfl

/-- Coboundary $d^0 : C^0(M) \to C^1(M)$ defined by $(d^0 \alpha)(uv) := \alpha(v) - \alpha(u)$. -/
noncomputable def d0 (M : Submesh) : Cochain0 M →ₗ[ℤ] Cochain1 M where
  toFun α := Cochain1.ofAlternating
    (fun e => α.eval e.v e.v_mem_vertexSet - α.eval e.u e.u_mem_vertexSet)
    (fun e => by
      change α.eval e.u e.u_mem_vertexSet - α.eval e.v e.v_mem_vertexSet =
        -(α.eval e.v e.v_mem_vertexSet - α.eval e.u e.u_mem_vertexSet)
      omega)
  map_add' _ _ := Cochain1.ext_eval fun e => by
    rw [cochain1_eval_add, Cochain1.ofAlternating_eval, Cochain1.ofAlternating_eval,
      Cochain1.ofAlternating_eval, cochain0_eval_add, cochain0_eval_add]; omega
  map_smul' _ _ := Cochain1.ext_eval fun e => by
    rw [cochain1_eval_smul, Cochain1.ofAlternating_eval, Cochain1.ofAlternating_eval,
      cochain0_eval_smul, cochain0_eval_smul, RingHom.id_apply]; ring

@[simp]
lemma d0_eval (M : Submesh) (α : Cochain0 M) (e : OrientedEdge M) :
    (d0 M α).eval e = α.eval e.v e.v_mem_vertexSet - α.eval e.u e.u_mem_vertexSet := by simp [d0]

/-- First counterclockwise oriented edge `t.vertices 0 → t.vertices 1` of `t ∈ M`. -/
def triEdge01 {M : Submesh} (t : FlatTriangle) (ht : t ∈ M) : OrientedEdge M :=
  ⟨t.vertices 0, t.vertices 1, by cases h : t.up <;> simp [h, isMeshEdge_iff],
   ⟨t, ht, (FlatTriangle.mem_edges_mk_iff _).mpr
     ⟨by simp [FlatTriangle.vertexSet_def], by simp [FlatTriangle.vertexSet_def]⟩⟩⟩

/-- Second counterclockwise oriented edge `t.vertices 1 → t.vertices 2` of `t ∈ M`. -/
def triEdge12 {M : Submesh} (t : FlatTriangle) (ht : t ∈ M) : OrientedEdge M :=
  ⟨t.vertices 1, t.vertices 2, by cases h : t.up <;> simp [h, isMeshEdge_iff],
   ⟨t, ht, (FlatTriangle.mem_edges_mk_iff _).mpr
     ⟨by simp [FlatTriangle.vertexSet_def], by simp [FlatTriangle.vertexSet_def]⟩⟩⟩

/-- Third counterclockwise oriented edge `t.vertices 2 → t.vertices 0` of `t ∈ M`. -/
def triEdge20 {M : Submesh} (t : FlatTriangle) (ht : t ∈ M) : OrientedEdge M :=
  ⟨t.vertices 2, t.vertices 0, by cases h : t.up <;> simp [h, isMeshEdge_iff],
   ⟨t, ht, (FlatTriangle.mem_edges_mk_iff _).mpr
     ⟨by simp [FlatTriangle.vertexSet_def], by simp [FlatTriangle.vertexSet_def]⟩⟩⟩

/-- Coboundary $d^1 : C^1(M) \to C^2(M)$,
$(d^1 \beta)(v_0 v_1 v_2) := \beta(v_0 v_1) + \beta(v_1 v_2) + \beta(v_2 v_0)$. -/
noncomputable def d1 (M : Submesh) : Cochain1 M →ₗ[ℤ] Cochain2 M where
  toFun β := Cochain2.ofFun fun t =>
    β.eval (triEdge01 t.1 t.2) + β.eval (triEdge12 t.1 t.2) + β.eval (triEdge20 t.1 t.2)
  map_add' _ _ := Cochain2.ext_eval fun t ht => by
    change (Cochain2.ofFun _).eval t ht =
      (Cochain2.ofFun _).eval t ht + (Cochain2.ofFun _).eval t ht
    rw [Cochain2.ofFun_eval, Cochain2.ofFun_eval, Cochain2.ofFun_eval,
      cochain1_eval_add, cochain1_eval_add, cochain1_eval_add]; omega
  map_smul' c _ := Cochain2.ext_eval fun t ht => by
    change (Cochain2.ofFun _).eval t ht = c * (Cochain2.ofFun _).eval t ht
    rw [Cochain2.ofFun_eval, Cochain2.ofFun_eval,
      cochain1_eval_smul, cochain1_eval_smul, cochain1_eval_smul]; ring

@[simp]
lemma d1_eval (M : Submesh) (β : Cochain1 M) (t : FlatTriangle) (ht : t ∈ M) :
    (d1 M β).eval t ht =
      β.eval (triEdge01 t ht) + β.eval (triEdge12 t ht) + β.eval (triEdge20 t ht) := by
  simp [d1]

/-- Remark (Section 3.2.6): $d^1(d^0 \alpha) = 0$ for every $\alpha \in C^0(M)$. -/
lemma d1_comp_d0 (M : Submesh) (α : Cochain0 M) : d1 M (d0 M α) = 0 :=
  Cochain2.ext_eval fun t ht => by
    rw [d1_eval, d0_eval, d0_eval, d0_eval]
    change (α.eval (t.vertices 1) _ - α.eval (t.vertices 0) _) +
      (α.eval (t.vertices 2) _ - α.eval (t.vertices 1) _) +
      (α.eval (t.vertices 0) _ - α.eval (t.vertices 2) _) = 0
    omega

lemma d0_restrict {M S : Submesh} (hSM : S ⊆ M) (α : Cochain0 M) :
    Cochain1.restrict hSM (d0 M α) = d0 S (Cochain0.restrict hSM α) :=
  Cochain1.ext_eval fun _ => by
    rw [Cochain1.restrict_eval, d0_eval, d0_eval, Cochain0.restrict_eval, Cochain0.restrict_eval]

lemma d1_restrict_eval {M S : Submesh} (hSM : S ⊆ M) (β : Cochain1 M)
    (t : FlatTriangle) (ht : t ∈ S) :
    (d1 S (Cochain1.restrict hSM β)).eval t ht = (d1 M β).eval t (hSM ht) := by
  rw [d1_eval, d1_eval, Cochain1.restrict_eval, Cochain1.restrict_eval, Cochain1.restrict_eval]; rfl

lemma d1_restrict_eq_zero {M S : Submesh} (hSM : S ⊆ M) {β : Cochain1 M}
    (hβ : d1 M β = 0) : d1 S (Cochain1.restrict hSM β) = 0 :=
  Cochain2.ext_eval fun t ht => by rw [d1_restrict_eval, hβ]; rfl

/-- Example (Section 3.2.6): On `t = ⟨0, 0, true⟩`, `α(a)=0, α(b)=1, α(c)=2` yields
`d0 α (ab) = 1`, `d0 α (bc) = 1`, `d0 α (ca) = -2`, and `d1 (d0 α) (abc) = 0`. -/
lemma example_cochain_326 :
    let t : FlatTriangle := ⟨0, 0, true⟩
    let M : Submesh := {t}
    let ht : t ∈ M := Set.mem_singleton t
    let α : Cochain0 M := Cochain0.ofFun fun v =>
      if v.1 = ⟨0, 0⟩ then 0 else if v.1 = ⟨1, 0⟩ then 1 else 2
    (d0 M α).eval (triEdge01 t ht) = 1 ∧ (d0 M α).eval (triEdge12 t ht) = 1 ∧
      (d0 M α).eval (triEdge20 t ht) = -2 ∧ (d1 M (d0 M α)).eval t ht = 0 := by
  dsimp only
  refine ⟨by simp [d0_eval, triEdge01], by simp [d0_eval, triEdge12],
    by simp [d0_eval, triEdge20], by rw [d1_comp_d0]; rfl⟩

/-! ### Exactness, Closedness, Lemma `lem_b_closed`, and First Cohomology `H1 M` -/

/-- A $1$-cochain $\beta \in C^1(M)$ is exact if $\beta = d^0 \alpha$ for some
$\alpha \in C^0(M)$. -/
def IsExact {M : Submesh} (β : Cochain1 M) : Prop := ∃ α : Cochain0 M, d0 M α = β

/-- A $1$-cochain $\beta \in C^1(M)$ is closed if $d^1 \beta = 0$. -/
def IsClosed {M : Submesh} (β : Cochain1 M) : Prop := d1 M β = 0

/-- Remark (Section 3.2.6): Every exact $1$-cochain is closed. -/
lemma IsExact.isClosed {M : Submesh} {β : Cochain1 M} (h : IsExact β) : IsClosed β :=
  let ⟨α, hα⟩ := h; hα ▸ d1_comp_d0 M α

/-- Lemma `lem_b_closed` (Section 3.2.6): For every edge-continuous section $\sigma \in \Gamma(M)$,
the induced vector field $\beta_\sigma \in C^1(M)$ is closed ($d^1 \beta_\sigma = 0$). -/
lemma betaOfSection_isClosed {M : Submesh} (σ : Section M) (hσ : IsEdgeContinuous σ) :
    IsClosed (betaOfSection σ hσ) :=
  Cochain2.ext_eval fun t ht => by
    rw [d1_eval]
    have h0 : (0 : Cochain2 M).eval t ht = 0 := rfl
    have hm : ∀ i : Fin 3, t.vertices i ∈ t.vertexSet := fun i => by
      fin_cases i <;> simp [FlatTriangle.vertexSet_def]
    have he01 : (triEdge01 t ht).toFlatEdge ∈ t.edges :=
      (FlatTriangle.mem_edges_mk_iff _).mpr ⟨hm 0, hm 1⟩
    have he12 : (triEdge12 t ht).toFlatEdge ∈ t.edges :=
      (FlatTriangle.mem_edges_mk_iff _).mpr ⟨hm 1, hm 2⟩
    have he20 : (triEdge20 t ht).toFlatEdge ∈ t.edges :=
      (FlatTriangle.mem_edges_mk_iff _).mpr ⟨hm 2, hm 0⟩
    rw [h0, betaOfSection_eval σ hσ _ ht he01, betaOfSection_eval σ hσ _ ht he12,
      betaOfSection_eval σ hσ _ ht he20]
    exact coordSum_edgeVec_cycle_sum (σ ⟨t, ht⟩) (hm 0) (hm 1) (hm 2)

/-- The submodule $\mathrm{Ker}_M(d^1) \subset C^1(M)$ of closed $1$-cochains. -/
noncomputable def kerD1 (M : Submesh) : Submodule ℤ (Cochain1 M) := LinearMap.ker (d1 M)

/-- Remark (Section 3.2.6): $\mathrm{Image}_M(d^0) \subset \mathrm{Ker}_M(d^1)$. -/
lemma range_d0_le_kerD1 (M : Submesh) : LinearMap.range (d0 M) ≤ kerD1 M := by
  rintro _ ⟨α, rfl⟩; exact d1_comp_d0 M α

/-- The submodule of $\mathrm{Ker}_M(d^1)$ consisting of exact $1$-cochains. -/
noncomputable def imageD0InKerD1 (M : Submesh) : Submodule ℤ (kerD1 M) :=
  (LinearMap.range (d0 M)).comap (kerD1 M).subtype

/-- The first cohomology module $H^1(M) := \mathrm{Ker}_M(d^1) / \mathrm{Image}_M(d^0)$. -/
abbrev H1 (M : Submesh) : Type := kerD1 M ⧸ imageD0InKerD1 M

/-- The cohomology class $[\beta] \in H^1(M)$ of a closed $1$-cochain $\beta \in C^1(M)$. -/
noncomputable def cohomologyClass {M : Submesh} (β : Cochain1 M) (hβ : IsClosed β) : H1 M :=
  Submodule.Quotient.mk ⟨β, hβ⟩

lemma cohomologyClass_eq_zero_iff {M : Submesh} {β : Cochain1 M} (hβ : IsClosed β) :
    cohomologyClass β hβ = 0 ↔ IsExact β := by
  rw [cohomologyClass, Submodule.Quotient.mk_eq_zero]; rfl

lemma H1_subsingleton_iff (M : Submesh) :
    Subsingleton (H1 M) ↔ ∀ β : Cochain1 M, IsClosed β → IsExact β :=
  ⟨fun _ _ hβ => (cohomologyClass_eq_zero_iff hβ).mp (Subsingleton.elim _ _), fun h =>
    ⟨fun x y => Quotient.inductionOn₂ x y fun a b =>
      ((cohomologyClass_eq_zero_iff a.2).mpr (h a.1 a.2)).trans
        ((cohomologyClass_eq_zero_iff b.2).mpr (h b.1 b.2)).symm⟩⟩

lemma H1_subsingleton_iff_range_eq_ker (M : Submesh) :
    Subsingleton (H1 M) ↔ LinearMap.range (d0 M) = kerD1 M := by
  rw [H1_subsingleton_iff]
  exact ⟨fun h => le_antisymm (range_d0_le_kerD1 M) fun β hβ => h β hβ,
    fun h β hβ => show β ∈ LinearMap.range (d0 M) from h.symm ▸ hβ⟩

/-! ### Directed Mesh Walks and Discrete Path Integrals -/

/-- A directed walk of oriented edges in a submesh `M` from vertex `u` to vertex `v`. -/
inductive MeshWalk (M : Submesh) : FlatVertex → FlatVertex → Type where
  /-- Empty walk at a vertex `v ∈ vertexSet M`. -/
  | nil (v : FlatVertex) (hv : v ∈ vertexSet M) : MeshWalk M v v
  /-- Prepends an oriented edge `e` to a walk starting at `e.v`. -/
  | cons {z : FlatVertex} (e : OrientedEdge M) (w : MeshWalk M e.v z) : MeshWalk M e.u z

/-- Single-edge walk consisting of one oriented edge `e : OrientedEdge M`. -/
def MeshWalk.single {M : Submesh} (e : OrientedEdge M) : MeshWalk M e.u e.v :=
  .cons e (.nil e.v e.v_mem_vertexSet)

lemma MeshWalk.start_mem {M : Submesh} {u v : FlatVertex} : MeshWalk M u v → u ∈ vertexSet M
  | .nil _ hv => hv
  | .cons e _ => e.u_mem_vertexSet

lemma MeshWalk.end_mem {M : Submesh} {u v : FlatVertex} : MeshWalk M u v → v ∈ vertexSet M
  | .nil _ hv => hv
  | .cons _ w => w.end_mem

/-- Concatenation of two mesh walks `u → v` and `v → z`. -/
def walkConcat {M : Submesh} {u v z : FlatVertex} :
    MeshWalk M u v → MeshWalk M v z → MeshWalk M u z
  | .nil _ _, w₂ => w₂
  | .cons e w₁, w₂ => .cons e (walkConcat w₁ w₂)

/-- Reversal of a mesh walk `u → v` into a walk `v → u`. -/
def walkReverse {M : Submesh} {u v : FlatVertex} : MeshWalk M u v → MeshWalk M v u
  | .nil v hv => .nil v hv
  | .cons e w => walkConcat (walkReverse w) (MeshWalk.single e.reverse)

/-- Discrete line integral $\int_w \beta$ of a $1$-cochain `β` along a walk `w`. -/
noncomputable def walkSum {M : Submesh} (β : Cochain1 M) {u v : FlatVertex} : MeshWalk M u v → ℤ
  | .nil _ _ => 0
  | .cons e w => β.eval e + walkSum β w

lemma walkSum_concat {M : Submesh} (β : Cochain1 M) {u v z : FlatVertex}
    (w₁ : MeshWalk M u v) (w₂ : MeshWalk M v z) :
    walkSum β (walkConcat w₁ w₂) = walkSum β w₁ + walkSum β w₂ := by
  induction w₁ with
  | nil _ _ => simp [walkConcat, walkSum]
  | cons _ _ ih => simp [walkConcat, walkSum, ih, add_assoc]

lemma walkSum_reverse {M : Submesh} (β : Cochain1 M) {u v : FlatVertex}
    (w : MeshWalk M u v) : walkSum β (walkReverse w) = -walkSum β w := by
  induction w with
  | nil _ _ => simp [walkReverse, walkSum]
  | cons e w ih =>
    have h1 : walkSum β (walkReverse (.cons e w)) =
        walkSum β (walkReverse w) + walkSum β (MeshWalk.single e.reverse) :=
      walkSum_concat β (walkReverse w) (MeshWalk.single e.reverse)
    have h2 : walkSum β (MeshWalk.single e.reverse) = -β.eval e := by
      simp [MeshWalk.single, walkSum, Cochain1.eval_reverse]
    rw [h1, ih, h2, walkSum]; omega

lemma walkSum_d0 {M : Submesh} (α : Cochain0 M) {u v : FlatVertex} (w : MeshWalk M u v) :
    walkSum (d0 M α) w = α.eval v w.end_mem - α.eval u w.start_mem := by
  induction w with
  | nil _ _ => simp [walkSum]
  | cons _ _ ih => rw [walkSum, d0_eval, ih]; omega

lemma eval_eq_of_d0_eq_zero_of_walk {M : Submesh} {α : Cochain0 M} (hα : d0 M α = 0)
    {u v : FlatVertex} (w : MeshWalk M u v) : α.eval u w.start_mem = α.eval v w.end_mem := by
  have hsum := walkSum_d0 α w
  have hzero : ∀ {a b : FlatVertex} (w' : MeshWalk M a b), walkSum (0 : Cochain1 M) w' = 0 := by
    intro a b w'
    induction w' with
    | nil _ _ => rfl
    | cons e _ ih => have he : (0 : Cochain1 M).eval e = 0 := rfl; simp [walkSum, he, ih]
  rw [hα, hzero w] at hsum; omega

/-- A $0$-cochain $\alpha \in C^0(M)$ on a vertex-connected submesh $M$ satisfies $d^0 \alpha = 0$
if and only if $\alpha$ is constant on `vertexSet M`. -/
lemma d0_eq_zero_iff_const_on_connected {M : Submesh}
    (hconn : ∀ u ∈ vertexSet M, ∀ v ∈ vertexSet M, Nonempty (MeshWalk M u v))
    (α : Cochain0 M) :
    d0 M α = 0 ↔ ∃ c : ℤ, ∀ (v : FlatVertex) (hv : v ∈ vertexSet M), α.eval v hv = c := by
  constructor
  · intro hα
    by_cases hne : (vertexSet M).Nonempty
    · rcases hne with ⟨v₀, hv₀⟩
      exact ⟨α.eval v₀ hv₀, fun v hv =>
        let ⟨w⟩ := hconn v hv v₀ hv₀; eval_eq_of_d0_eq_zero_of_walk hα w⟩
    · exact ⟨0, fun v hv => absurd ⟨v, hv⟩ hne⟩
  · rintro ⟨c, hc⟩
    refine Cochain1.ext_eval fun e => ?_
    have h0 : (0 : Cochain1 M).eval e = 0 := rfl
    rw [d0_eval, hc e.v e.v_mem_vertexSet, hc e.u e.u_mem_vertexSet, h0, sub_self]

/-! ### East-Ray Winding Numbers and Jump Formulas -/

/-- Signed crossing number of an oriented step `u → v` across the open eastward ray from the
barycenter of `t`. -/
def rayCross (t : FlatTriangle) (u v : FlatVertex) : ℤ :=
  (if u.x = v.x ∧ v.y = u.y + 1 ∧ u.y = t.y ∧ t.x + 1 ≤ u.x then 1 else 0) -
  (if u.x = v.x ∧ u.y = v.y + 1 ∧ v.y = t.y ∧ t.x + 1 ≤ u.x then 1 else 0) +
  (if v.x = u.x + 1 ∧ v.y = u.y + 1 ∧ u.y = t.y ∧
      (if t.up then t.x + 1 ≤ u.x else t.x ≤ u.x) then 1 else 0) -
  (if u.x = v.x + 1 ∧ u.y = v.y + 1 ∧ v.y = t.y ∧
      (if t.up then t.x + 1 ≤ v.x else t.x ≤ v.x) then 1 else 0)

/-- Signed edge-indicator comparing an oriented step `(u, v)` with a reference edge `(a, b)`. -/
def edgeIndicator (a b u v : FlatVertex) : ℤ :=
  if u = a ∧ v = b then 1 else if u = b ∧ v = a then -1 else 0

/-- East-ray signed winding number of a walk `w` around a flat triangle `t`. -/
def walkWinding {M : Submesh} {u v : FlatVertex} : MeshWalk M u v → FlatTriangle → ℤ
  | .nil _ _, _ => 0
  | .cons e w, t => rayCross t e.u e.v + walkWinding w t

/-- Signed multiplicity with which a walk `w` traverses the oriented edge `a → b`. -/
def walkEdgeCount {M : Submesh} {u v : FlatVertex} :
    MeshWalk M u v → FlatVertex → FlatVertex → ℤ
  | .nil _ _, _, _ => 0
  | .cons e w, a, b => edgeIndicator a b e.u e.v + walkEdgeCount w a b

/-- Maximum coordinate magnitude `max |z.x| |z.y|` over all vertices visited by `w`. -/
def walkMaxCoord {M : Submesh} {u v : FlatVertex} : MeshWalk M u v → ℤ
  | .nil v _ => max |v.x| |v.y|
  | .cons e w => max (max |e.u.x| |e.u.y|) (walkMaxCoord w)

private lemma walkMaxCoord_nonneg {M : Submesh} {u v : FlatVertex} (w : MeshWalk M u v) :
    0 ≤ walkMaxCoord w := by
  induction w with
  | nil _ _ => exact le_max_of_le_left (abs_nonneg _)
  | cons _ _ ih => exact le_max_of_le_right ih

private lemma walkMaxCoord_ge_start {M : Submesh} {u v : FlatVertex} (w : MeshWalk M u v) :
    |u.x| ≤ walkMaxCoord w ∧ |u.y| ≤ walkMaxCoord w := by
  cases w with
  | nil _ _ => exact ⟨le_max_left _ _, le_max_right _ _⟩
  | cons _ _ =>
    exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩

private lemma rayCross_horiz (t : FlatTriangle) {u v : FlatVertex}
    (h : (v.x - u.x = 1 ∨ v.x - u.x = -1) ∧ v.y - u.y = 0) : rayCross t u v = 0 := by
  unfold rayCross; split_ifs <;> omega

private lemma rayCross_vert_pos (t : FlatTriangle) {u v : FlatVertex}
    (hx : v.x - u.x = 0) (hy : v.y - u.y = 1) :
    rayCross t u v = if u.y = t.y ∧ t.x + 1 ≤ u.x then 1 else 0 := by
  unfold rayCross; split_ifs <;> omega

private lemma rayCross_vert_neg (t : FlatTriangle) {u v : FlatVertex}
    (hx : v.x - u.x = 0) (hy : v.y - u.y = -1) :
    rayCross t u v = if v.y = t.y ∧ t.x + 1 ≤ u.x then -1 else 0 := by
  unfold rayCross; split_ifs <;> omega

private lemma rayCross_diag_pos (t : FlatTriangle) {u v : FlatVertex}
    (hx : v.x - u.x = 1) (hy : v.y - u.y = 1) :
    rayCross t u v =
      if u.y = t.y ∧ (if t.up then t.x + 1 ≤ u.x else t.x ≤ u.x) then 1 else 0 := by
  unfold rayCross; split_ifs <;> omega

private lemma rayCross_diag_neg (t : FlatTriangle) {u v : FlatVertex}
    (hx : v.x - u.x = -1) (hy : v.y - u.y = -1) :
    rayCross t u v =
      if v.y = t.y ∧ (if t.up then t.x + 1 ≤ v.x else t.x ≤ v.x) then -1 else 0 := by
  unfold rayCross; split_ifs <;> omega

private lemma rayCross_jump_diag (x y : ℤ) (u v : FlatVertex) :
    rayCross ⟨x, y, false⟩ u v - rayCross ⟨x, y, true⟩ u v =
      edgeIndicator ⟨x, y⟩ ⟨x + 1, y + 1⟩ u v := by
  unfold rayCross edgeIndicator; simp only [Bool.false_eq_true, ↓reduceIte, FlatVertex.ext_iff]
  ring_nf; split_ifs <;> omega

private lemma rayCross_jump_vert (x y : ℤ) (u v : FlatVertex) :
    rayCross ⟨x, y, true⟩ u v - rayCross ⟨x + 1, y, false⟩ u v =
      edgeIndicator ⟨x + 1, y⟩ ⟨x + 1, y + 1⟩ u v := by
  unfold rayCross edgeIndicator; simp only [Bool.false_eq_true, ↓reduceIte, FlatVertex.ext_iff]
  ring_nf; split_ifs <;> omega

private lemma rayCross_jump_horiz (x y : ℤ) {u v : FlatVertex} (huv : IsMeshEdge u v) :
    rayCross ⟨x, y, true⟩ u v - rayCross ⟨x, y - 1, false⟩ u v +
        ((if v.y = y ∧ x + 1 ≤ v.x then (1 : ℤ) else 0) -
          (if u.y = y ∧ x + 1 ≤ u.x then 1 else 0)) =
      edgeIndicator ⟨x, y⟩ ⟨x + 1, y⟩ u v := by
  simp only [isMeshEdge_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
  rcases huv with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
  · first
      | rw [rayCross_horiz _ ⟨Or.inl hx, hy⟩, rayCross_horiz _ ⟨Or.inl hx, hy⟩]
      | rw [rayCross_horiz _ ⟨Or.inr hx, hy⟩, rayCross_horiz _ ⟨Or.inr hx, hy⟩]
      | rw [rayCross_vert_pos _ hx hy, rayCross_vert_pos _ hx hy]
      | rw [rayCross_vert_neg _ hx hy, rayCross_vert_neg _ hx hy]
      | rw [rayCross_diag_pos _ hx hy, rayCross_diag_pos _ hx hy]
      | rw [rayCross_diag_neg _ hx hy, rayCross_diag_neg _ hx hy]
    unfold edgeIndicator; simp only [FlatVertex.ext_iff, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega

/-- Diagonal jump formula for `walkWinding`. -/
lemma walkWinding_jump_diag {M : Submesh} {u v : FlatVertex} (w : MeshWalk M u v) (x y : ℤ) :
    walkWinding w ⟨x, y, false⟩ - walkWinding w ⟨x, y, true⟩ =
      walkEdgeCount w ⟨x, y⟩ ⟨x + 1, y + 1⟩ := by
  induction w with
  | nil _ _ => rfl
  | cons e _ ih =>
    simp only [walkWinding, walkEdgeCount]; have := rayCross_jump_diag x y e.u e.v; omega

/-- Vertical jump formula for `walkWinding`. -/
lemma walkWinding_jump_vert {M : Submesh} {u v : FlatVertex} (w : MeshWalk M u v) (x y : ℤ) :
    walkWinding w ⟨x, y, true⟩ - walkWinding w ⟨x + 1, y, false⟩ =
      walkEdgeCount w ⟨x + 1, y⟩ ⟨x + 1, y + 1⟩ := by
  induction w with
  | nil _ _ => rfl
  | cons e _ ih =>
    simp only [walkWinding, walkEdgeCount]; have := rayCross_jump_vert x y e.u e.v; omega

private lemma walkWinding_jump_horiz_aux {M : Submesh} {u v : FlatVertex}
    (w : MeshWalk M u v) (x y : ℤ) :
    walkWinding w ⟨x, y, true⟩ - walkWinding w ⟨x, y - 1, false⟩ +
        ((if v.y = y ∧ x + 1 ≤ v.x then (1 : ℤ) else 0) -
          (if u.y = y ∧ x + 1 ≤ u.x then 1 else 0)) =
      walkEdgeCount w ⟨x, y⟩ ⟨x + 1, y⟩ := by
  induction w with
  | nil _ _ => simp [walkWinding, walkEdgeCount]
  | cons e _ ih =>
    simp only [walkWinding, walkEdgeCount]; have := rayCross_jump_horiz x y e.isEdge; omega

/-- Horizontal jump formula for `walkWinding` on a closed walk. -/
lemma walkWinding_jump_horiz {M : Submesh} {v₀ : FlatVertex}
    (w : MeshWalk M v₀ v₀) (x y : ℤ) :
    walkWinding w ⟨x, y, true⟩ - walkWinding w ⟨x, y - 1, false⟩ =
      walkEdgeCount w ⟨x, y⟩ ⟨x + 1, y⟩ := by
  have := walkWinding_jump_horiz_aux w x y; omega

private lemma walkWinding_eq_zero_of_outside_ry {M : Submesh} {u v : FlatVertex}
    (w : MeshWalk M u v) {R : ℤ} (hR : walkMaxCoord w ≤ R)
    {t : FlatTriangle} (ht : R + 2 ≤ t.x ∨ R + 2 ≤ t.y ∨ t.y ≤ -(R + 2)) :
    walkWinding w t = 0 := by
  induction w with
  | nil _ _ => rfl
  | cons e w ih =>
    simp only [walkMaxCoord, max_le_iff] at hR
    have hv := walkMaxCoord_ge_start w
    have hux := abs_le.mp hR.1.1; have huy := abs_le.mp hR.1.2
    have hvx := abs_le.mp (le_trans hv.1 hR.2); have hvy := abs_le.mp (le_trans hv.2 hR.2)
    have hstep : rayCross t e.u e.v = 0 := by
      unfold rayCross; cases t.up <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> omega
    rw [walkWinding, hstep, ih hR.2, zero_add]

private lemma walkWinding_eq_diff_of_far_left {M : Submesh} {u v : FlatVertex}
    (w : MeshWalk M u v) {R : ℤ} (hR : walkMaxCoord w ≤ R)
    {t : FlatTriangle} (ht : t.x ≤ -(R + 2)) :
    walkWinding w t = (if t.y < v.y then 1 else 0) - (if t.y < u.y then 1 else 0) := by
  induction w with
  | nil _ _ => simp [walkWinding]
  | cons e w ih =>
    simp only [walkMaxCoord, max_le_iff] at hR
    have hux := (abs_le.mp hR.1.1).1
    have hvx := (abs_le.mp (le_trans (walkMaxCoord_ge_start w).1 hR.2)).1
    have huv := e.isEdge
    simp only [isMeshEdge_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
    have hstep : rayCross t e.u e.v =
        (if t.y < e.v.y then 1 else 0) - (if t.y < e.u.y then 1 else 0) := by
      rcases huv with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      · first | rw [rayCross_horiz _ ⟨Or.inl hx, hy⟩] | rw [rayCross_horiz _ ⟨Or.inr hx, hy⟩]
              | rw [rayCross_vert_pos _ hx hy] | rw [rayCross_vert_neg _ hx hy]
              | rw [rayCross_diag_pos _ hx hy] | rw [rayCross_diag_neg _ hx hy]
        cases t.up <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> split_ifs <;> omega
    rw [walkWinding, hstep, ih hR.2]; omega

/-- `walkWinding w t = 0` outside the box `[-B, B] × [-B, B]` for `B = walkMaxCoord w + 2`. -/
lemma walkWinding_eq_zero_of_outside {M : Submesh} {v₀ : FlatVertex}
    (w : MeshWalk M v₀ v₀) {t : FlatTriangle}
    (ht : walkMaxCoord w + 2 ≤ |t.x| ∨ walkMaxCoord w + 2 ≤ |t.y|) :
    walkWinding w t = 0 := by
  rcases ht with hx | hy
  · rcases le_abs.mp hx with hx1 | hx2
    · exact walkWinding_eq_zero_of_outside_ry w le_rfl (Or.inl hx1)
    · have := walkWinding_eq_diff_of_far_left w le_rfl (t := t) (by omega); omega
  · rcases le_abs.mp hy with hy1 | hy2
    · exact walkWinding_eq_zero_of_outside_ry w le_rfl (Or.inr (Or.inl hy1))
    · exact walkWinding_eq_zero_of_outside_ry w le_rfl (Or.inr (Or.inr (by omega)))

/-- Finite support of `walkWinding w` for any closed walk `w`. -/
lemma walkWinding_finite_support {M : Submesh} {v₀ : FlatVertex} (w : MeshWalk M v₀ v₀) :
    ∃ B : ℤ, ∀ t : FlatTriangle, (B < |t.x| ∨ B < |t.y|) → walkWinding w t = 0 :=
  ⟨walkMaxCoord w + 2, fun _ ht => walkWinding_eq_zero_of_outside w (ht.imp le_of_lt le_of_lt)⟩

/-- Bounding-box `Finset` of all flat triangles with `-B ≤ t.x ≤ B` and `-B ≤ t.y ≤ B`. -/
def triangleBox (B : ℤ) : Finset FlatTriangle :=
  ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B) ×ˢ ({false, true} : Finset Bool)).image
    fun p => ⟨p.1.1, p.1.2, p.2⟩

private lemma walkEdgeCount_eq_zero_of_notMem {M : Submesh} {u v : FlatVertex}
    (w : MeshWalk M u v) {a b : FlatVertex} (hab : IsMeshEdge a b)
    (hnot : mkFlatEdge hab ∉ edgeSet M) : walkEdgeCount w a b = 0 := by
  induction w with
  | nil _ _ => rfl
  | cons e _ ih =>
    rw [walkEdgeCount, ih, add_zero]; unfold edgeIndicator
    split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩; exact absurd e.mem hnot
    · rcases h2 with ⟨rfl, rfl⟩
      have heq : mkFlatEdge hab = mkFlatEdge e.isEdge :=
        FlatEdge.ext (by rw [mkFlatEdge_pair, mkFlatEdge_pair, Sym2.eq_swap])
      exact absurd (heq ▸ e.mem) hnot
    · rfl

private lemma winding_eq_of_edge_jump {K : Submesh} {v₀ : FlatVertex} {w : MeshWalk K v₀ v₀}
    {t₁ t₂ : FlatTriangle} (t' : FlatTriangle) {e : FlatEdge}
    (hne : t₁ ≠ t₂) (h1 : e ∈ t₁.edges) (h2 : e ∈ t₂.edges) (ht' : e ∈ t'.edges)
    (hne' : t₁ ≠ t') {a b : FlatVertex} (hab : IsMeshEdge a b) (heq : e = mkFlatEdge hab)
    (henot : e ∉ edgeSet K)
    (hj : walkWinding w t₁ - walkWinding w t' = walkEdgeCount w a b ∨
      walkWinding w t' - walkWinding w t₁ = walkEdgeCount w a b) :
    walkWinding w t₁ = walkWinding w t₂ := by
  have ht2 : t₂ = t' := by
    rcases FlatEdge.mem_edges_unique_other h1 h2 ht' with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne'
    · rfl
  subst ht2
  have h0 := walkEdgeCount_eq_zero_of_notMem w hab (heq ▸ henot)
  omega

private lemma walkWinding_eq_of_dualAdj_notMem {K : Submesh} {v₀ : FlatVertex}
    (w : MeshWalk K v₀ v₀) {t₁ t₂ : FlatTriangle}
    (h1 : t₁ ∉ K) (h2 : t₂ ∉ K) (hadj : dualGraph.Adj t₁ t₂) :
    walkWinding w t₁ = walkWinding w t₂ := by
  rcases hadj with ⟨hne, e, he1, he2⟩
  have henot : e ∉ edgeSet K := fun ⟨t₃, ht₃, he3⟩ => by
    rcases FlatEdge.mem_edges_unique_other he1 he2 he3 with h12 | h13 | h23
    · exact hne h12
    · exact h1 (h13 ▸ ht₃)
    · exact h2 (h23 ▸ ht₃)
  rcases t₁ with ⟨x, y, (_ | _)⟩
  · simp only [FlatTriangle.edges_down, Finset.mem_insert, Finset.mem_singleton] at he1
    rcases he1 with rfl | rfl | rfl
    · exact winding_eq_of_edge_jump ⟨x, y, true⟩ hne (by simp [FlatTriangle.edges_down]) he2
        (by rw [FlatTriangle.mem_edges_mk_iff]; simp) (by simp) _ rfl henot
        (Or.inl (walkWinding_jump_diag w x y))
    · exact winding_eq_of_edge_jump ⟨x, y + 1, true⟩ hne (by simp [FlatTriangle.edges_down]) he2
        (by rw [FlatTriangle.mem_edges_mk_iff]; simp) (by simp) (by simp [isMeshEdge_iff])
        (FlatEdge.ext Sym2.eq_swap) henot
        (Or.inr (by simpa [add_sub_cancel_right] using walkWinding_jump_horiz w x (y + 1)))
    · exact winding_eq_of_edge_jump ⟨x - 1, y, true⟩ hne (by simp [FlatTriangle.edges_down]) he2
        (by rw [FlatTriangle.mem_edges_mk_iff]; simp) (by simp) (by simp [isMeshEdge_iff])
        (FlatEdge.ext Sym2.eq_swap) henot
        (Or.inr (by simpa [sub_add_cancel] using walkWinding_jump_vert w (x - 1) y))
  · simp only [FlatTriangle.edges_up, Finset.mem_insert, Finset.mem_singleton] at he1
    rcases he1 with rfl | rfl | rfl
    · exact winding_eq_of_edge_jump ⟨x, y - 1, false⟩ hne (by simp [FlatTriangle.edges_up]) he2
        (by rw [FlatTriangle.mem_edges_mk_iff]; simp) (by simp) _ rfl henot
        (Or.inl (walkWinding_jump_horiz w x y))
    · exact winding_eq_of_edge_jump ⟨x + 1, y, false⟩ hne (by simp [FlatTriangle.edges_up]) he2
        (by rw [FlatTriangle.mem_edges_mk_iff]; simp) (by simp) _ rfl henot
        (Or.inl (walkWinding_jump_vert w x y))
    · exact winding_eq_of_edge_jump ⟨x, y, false⟩ hne (by simp [FlatTriangle.edges_up]) he2
        (by rw [FlatTriangle.mem_edges_mk_iff]; simp) (by simp) (by simp [isMeshEdge_iff])
        (FlatEdge.ext Sym2.eq_swap) henot (Or.inr (walkWinding_jump_diag w x y))

/-- On a hole-free submesh `K`, every closed walk `w` has zero winding number outside `K`. -/
lemma walkWinding_eq_zero_of_notMem {K : Submesh} (hK : IsHoleFree K) {v₀ : FlatVertex}
    (w : MeshWalk K v₀ v₀) {t : FlatTriangle} (ht : t ∉ K) : walkWinding w t = 0 := by
  have hconst : ∀ t', dualReachableIn Kᶜ t t' → walkWinding w t' = walkWinding w t := by
    intro t' hr
    induction hr with
    | refl => rfl
    | tail _ hab ih =>
      exact (walkWinding_eq_of_dualAdj_notMem w hab.1 hab.2.1 hab.2.2).symm.trans ih
  by_contra hne
  set B : ℤ := walkMaxCoord w + 2
  have hsub : dualCompIn Kᶜ t ⊆ (triangleBox B : Set FlatTriangle) := by
    intro t' ht'
    have hne' : walkWinding w t' ≠ 0 := by rwa [hconst t' ht'.2]
    have hlt : |t'.x| < B ∧ |t'.y| < B := by
      by_contra hnot; exact hne' (walkWinding_eq_zero_of_outside w (by omega))
    simp only [triangleBox, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨((t'.x, t'.y), t'.up),
      ⟨⟨abs_le.mp (le_of_lt hlt.1), abs_le.mp (le_of_lt hlt.2)⟩, by cases t'.up <;> simp⟩,
      by cases t'; rfl⟩
  exact isHoleFree_iff.mp hK t ht ((triangleBox B).finite_toSet.subset hsub)

/-! ### Discrete Green's Theorem and `H1 K = 0` for Hole-Free Submeshes -/

/-- Zero-extension of `d1 K β` from `K` to all flat triangles in `H₀`. -/
noncomputable def d1ZeroExt {K : Submesh} (β : Cochain1 K) (t : FlatTriangle) : ℤ := by
  classical
  exact if ht : t ∈ K then (d1 K β).eval t ht else 0

@[simp]
lemma d1ZeroExt_of_mem {K : Submesh} (β : Cochain1 K) {t : FlatTriangle} (ht : t ∈ K) :
    d1ZeroExt β t = (d1 K β).eval t ht := by
  classical
  simp [d1ZeroExt, ht]

@[simp]
lemma d1ZeroExt_of_notMem {K : Submesh} (β : Cochain1 K) {t : FlatTriangle} (ht : t ∉ K) :
    d1ZeroExt β t = 0 := by
  classical
  simp [d1ZeroExt, ht]

private noncomputable def betaExt {K : Submesh} (β : Cochain1 K) (u v : FlatVertex) : ℤ := by
  classical
  exact if h : ∃ huv : IsMeshEdge u v, mkFlatEdge huv ∈ edgeSet K then
    β.eval ⟨u, v, h.1, h.2⟩
  else 0

private lemma betaExt_eval {K : Submesh} (β : Cochain1 K) (e : OrientedEdge K) :
    betaExt β e.u e.v = β.eval e := by
  classical
  have h : ∃ huv : IsMeshEdge e.u e.v, mkFlatEdge huv ∈ edgeSet K := ⟨e.isEdge, e.mem⟩
  simp only [betaExt, h, ↓reduceDIte]

private lemma betaExt_swap {K : Submesh} (β : Cochain1 K) (u v : FlatVertex) :
    betaExt β v u = -betaExt β u v := by
  classical
  by_cases h : ∃ huv : IsMeshEdge u v, mkFlatEdge huv ∈ edgeSet K
  · rcases h with ⟨huv, hm⟩
    let e : OrientedEdge K := ⟨u, v, huv, hm⟩
    have h1 : ∃ huv' : IsMeshEdge u v, mkFlatEdge huv' ∈ edgeSet K := ⟨huv, hm⟩
    have h2 : ∃ hvu : IsMeshEdge v u, mkFlatEdge hvu ∈ edgeSet K :=
      ⟨e.reverse.isEdge, e.reverse.mem⟩
    simp only [betaExt, h1, h2, ↓reduceDIte]; exact Cochain1.eval_reverse β e
  · have h2 : ¬ ∃ hvu : IsMeshEdge v u, mkFlatEdge hvu ∈ edgeSet K := fun ⟨hvu, hm⟩ =>
      let e : OrientedEdge K := ⟨v, u, hvu, hm⟩; h ⟨e.reverse.isEdge, e.reverse.mem⟩
    simp only [betaExt, h, h2, ↓reduceDIte, neg_zero]

private lemma sum2_add (S : Finset ℤ) (f g : ℤ → ℤ → ℤ) :
    ∑ x ∈ S, ∑ y ∈ S, (f x y + g x y) =
      (∑ x ∈ S, ∑ y ∈ S, f x y) + (∑ x ∈ S, ∑ y ∈ S, g x y) := by simp_rw [Finset.sum_add_distrib]

private lemma sum2_sub (S : Finset ℤ) (f g : ℤ → ℤ → ℤ) :
    ∑ x ∈ S, ∑ y ∈ S, (f x y - g x y) =
      (∑ x ∈ S, ∑ y ∈ S, f x y) - (∑ x ∈ S, ∑ y ∈ S, g x y) := by simp_rw [Finset.sum_sub_distrib]

private lemma sum_Icc_shift_sub_one {B : ℤ} (hB : 0 ≤ B) (f : ℤ → ℤ)
    (hlo : f (-B - 1) = 0) (hhi : f B = 0) :
    ∑ x ∈ Finset.Icc (-B) B, f x = ∑ x ∈ Finset.Icc (-B) B, f (x - 1) := by
  have hBmem : B ∈ Finset.Icc (-B) B := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hmBmem : -B ∈ Finset.Icc (-B) B := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.add_sum_erase _ _ hBmem, hhi, zero_add,
    ← Finset.add_sum_erase _ _ hmBmem, hlo, zero_add]
  refine Finset.sum_bij (fun x _ => x + 1)
    (fun x hx => by simp only [Finset.mem_erase, Finset.mem_Icc] at hx ⊢; omega)
    (fun _ _ _ _ h => by omega)
    (fun y hy => by simp only [Finset.mem_erase, Finset.mem_Icc] at hy
                    exact ⟨y - 1, by simp only [Finset.mem_erase, Finset.mem_Icc]; omega, by omega⟩)
    (fun x _ => by rw [add_sub_cancel_right])

private lemma sum_Icc_pair_ite {B x₀ y₀ : ℤ}
    (hx₀ : x₀ ∈ Finset.Icc (-B) B) (hy₀ : y₀ ∈ Finset.Icc (-B) B)
    (g : ℤ → ℤ → ℤ) (hzero : ∀ x y, (x ≠ x₀ ∨ y ≠ y₀) → g x y = 0) :
    ∑ x ∈ Finset.Icc (-B) B, ∑ y ∈ Finset.Icc (-B) B, g x y = g x₀ y₀ := by
  rw [Finset.sum_eq_single x₀ (fun x _ hx => Finset.sum_eq_zero fun y _ => hzero x y (Or.inl hx))
    (fun h => absurd hx₀ h),
    Finset.sum_eq_single y₀ (fun y _ hy => hzero x₀ y (Or.inr hy)) (fun h => absurd hy₀ h)]

private lemma sum2_edgeIndicator_betaExt {K : Submesh} (β : Cochain1 K) {B dx dy : ℤ}
    (e : OrientedEdge K)
    (hu : e.u.x ∈ Finset.Icc (-B) B ∧ e.u.y ∈ Finset.Icc (-B) B)
    (hv : e.v.x ∈ Finset.Icc (-B) B ∧ e.v.y ∈ Finset.Icc (-B) B) :
    ∑ x ∈ Finset.Icc (-B) B, ∑ y ∈ Finset.Icc (-B) B,
      edgeIndicator ⟨x, y⟩ ⟨x + dx, y + dy⟩ e.u e.v * betaExt β ⟨x, y⟩ ⟨x + dx, y + dy⟩ =
      if (e.v.x - e.u.x = dx ∧ e.v.y - e.u.y = dy) ∨
        (e.u.x - e.v.x = dx ∧ e.u.y - e.v.y = dy) then β.eval e else 0 := by
  by_cases h1 : e.v.x - e.u.x = dx ∧ e.v.y - e.u.y = dy
  · rw [ite_eq_left (Or.inl h1), sum_Icc_pair_ite hu.1 hu.2]
    · have hind : edgeIndicator ⟨e.u.x, e.u.y⟩ ⟨e.u.x + dx, e.u.y + dy⟩ e.u e.v = 1 := by
        simp only [edgeIndicator, FlatVertex.ext_iff, true_and]; split_ifs <;> omega
      have hveq : (⟨e.u.x + dx, e.u.y + dy⟩ : FlatVertex) = e.v :=
        FlatVertex.ext (by dsimp; omega) (by dsimp; omega)
      rw [hind, one_mul, hveq, betaExt_eval]
    · intro x y hne
      have hind : edgeIndicator ⟨x, y⟩ ⟨x + dx, y + dy⟩ e.u e.v = 0 := by
        simp only [edgeIndicator, FlatVertex.ext_iff]; split_ifs <;> omega
      rw [hind, zero_mul]
  · by_cases h2 : e.u.x - e.v.x = dx ∧ e.u.y - e.v.y = dy
    · rw [ite_eq_left (Or.inr h2), sum_Icc_pair_ite hv.1 hv.2]
      · have hind : edgeIndicator ⟨e.v.x, e.v.y⟩ ⟨e.v.x + dx, e.v.y + dy⟩ e.u e.v = -1 := by
          simp only [edgeIndicator, FlatVertex.ext_iff, and_true]; split_ifs <;> omega
        have hueq : (⟨e.v.x + dx, e.v.y + dy⟩ : FlatVertex) = e.u :=
          FlatVertex.ext (by dsimp; omega) (by dsimp; omega)
        rw [hind, neg_one_mul, hueq, betaExt_swap, neg_neg, betaExt_eval]
      · intro x y hne
        have hind : edgeIndicator ⟨x, y⟩ ⟨x + dx, y + dy⟩ e.u e.v = 0 := by
          simp only [edgeIndicator, FlatVertex.ext_iff]; split_ifs <;> omega
        rw [hind, zero_mul]
    · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have hind : edgeIndicator ⟨x, y⟩ ⟨x + dx, y + dy⟩ e.u e.v = 0 := by
        simp only [edgeIndicator, FlatVertex.ext_iff]; split_ifs <;> omega
      rw [hind, zero_mul]

private lemma sum_box_walkEdgeCount_betaExt {K : Submesh} (β : Cochain1 K) {u v : FlatVertex}
    (w : MeshWalk K u v) {B : ℤ} (hB : walkMaxCoord w ≤ B) :
    (∑ x ∈ Finset.Icc (-B) B, ∑ y ∈ Finset.Icc (-B) B,
        walkEdgeCount w ⟨x, y⟩ ⟨x + 1, y⟩ * betaExt β ⟨x, y⟩ ⟨x + 1, y⟩) +
      (∑ x ∈ Finset.Icc (-B) B, ∑ y ∈ Finset.Icc (-B) B,
        walkEdgeCount w ⟨x, y⟩ ⟨x, y + 1⟩ * betaExt β ⟨x, y⟩ ⟨x, y + 1⟩) +
      (∑ x ∈ Finset.Icc (-B) B, ∑ y ∈ Finset.Icc (-B) B,
        walkEdgeCount w ⟨x, y⟩ ⟨x + 1, y + 1⟩ * betaExt β ⟨x, y⟩ ⟨x + 1, y + 1⟩) =
      walkSum β w := by
  induction w with
  | nil _ _ => simp [walkEdgeCount, walkSum]
  | cons e w ih =>
    simp only [walkMaxCoord, max_le_iff] at hB
    have hv := walkMaxCoord_ge_start w
    have hu_in : e.u.x ∈ Finset.Icc (-B) B ∧ e.u.y ∈ Finset.Icc (-B) B :=
      ⟨Finset.mem_Icc.mpr (abs_le.mp hB.1.1), Finset.mem_Icc.mpr (abs_le.mp hB.1.2)⟩
    have hv_in : e.v.x ∈ Finset.Icc (-B) B ∧ e.v.y ∈ Finset.Icc (-B) B :=
      ⟨Finset.mem_Icc.mpr (abs_le.mp (le_trans hv.1 hB.2)),
       Finset.mem_Icc.mpr (abs_le.mp (le_trans hv.2 hB.2))⟩
    have hH := sum2_edgeIndicator_betaExt β (dx := 1) (dy := 0) e hu_in hv_in
    have hV := sum2_edgeIndicator_betaExt β (dx := 0) (dy := 1) e hu_in hv_in
    have hD := sum2_edgeIndicator_betaExt β (dx := 1) (dy := 1) e hu_in hv_in
    simp only [add_zero] at hH hV
    have hstep :
        (∑ x ∈ Finset.Icc (-B) B, ∑ y ∈ Finset.Icc (-B) B,
            edgeIndicator ⟨x, y⟩ ⟨x + 1, y⟩ e.u e.v * betaExt β ⟨x, y⟩ ⟨x + 1, y⟩) +
          (∑ x ∈ Finset.Icc (-B) B, ∑ y ∈ Finset.Icc (-B) B,
            edgeIndicator ⟨x, y⟩ ⟨x, y + 1⟩ e.u e.v * betaExt β ⟨x, y⟩ ⟨x, y + 1⟩) +
          (∑ x ∈ Finset.Icc (-B) B, ∑ y ∈ Finset.Icc (-B) B,
            edgeIndicator ⟨x, y⟩ ⟨x + 1, y + 1⟩ e.u e.v * betaExt β ⟨x, y⟩ ⟨x + 1, y + 1⟩) =
          β.eval e := by
      rw [hH, hV, hD]
      have he := e.isEdge
      simp only [isMeshEdge_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
      rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    simp only [walkEdgeCount, add_mul, sum2_add, walkSum]
    linarith [ih hB.2]

private lemma sum_triangleBox (B : ℤ) (f : FlatTriangle → ℤ) :
    ∑ t ∈ triangleBox B, f t =
      ∑ x ∈ Finset.Icc (-B) B, ∑ y ∈ Finset.Icc (-B) B,
        (f ⟨x, y, true⟩ + f ⟨x, y, false⟩) := by
  unfold triangleBox
  rw [Finset.sum_image]
  · rw [Finset.sum_product, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [add_comm]
  · rintro ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ hpq
    simp only [FlatTriangle.mk.injEq] at hpq; rcases hpq with ⟨rfl, rfl, rfl⟩; rfl

private lemma winding_mul_d1ZeroExt_pair {K : Submesh} (hK : IsHoleFree K) (β : Cochain1 K)
    {v₀ : FlatVertex} (w : MeshWalk K v₀ v₀) (x y : ℤ) :
    walkWinding w ⟨x, y, true⟩ * d1ZeroExt β ⟨x, y, true⟩ +
      walkWinding w ⟨x, y, false⟩ * d1ZeroExt β ⟨x, y, false⟩ =
      ((walkWinding w ⟨x, y, true⟩ * betaExt β ⟨x, y⟩ ⟨x + 1, y⟩ -
          walkWinding w ⟨x, y, false⟩ * betaExt β ⟨x, y + 1⟩ ⟨x + 1, y + 1⟩) +
        (walkWinding w ⟨x, y, true⟩ * betaExt β ⟨x + 1, y⟩ ⟨x + 1, y + 1⟩ -
          walkWinding w ⟨x, y, false⟩ * betaExt β ⟨x, y⟩ ⟨x, y + 1⟩)) +
        (walkWinding w ⟨x, y, false⟩ - walkWinding w ⟨x, y, true⟩) *
          betaExt β ⟨x, y⟩ ⟨x + 1, y + 1⟩ := by
  have hup : walkWinding w ⟨x, y, true⟩ * d1ZeroExt β ⟨x, y, true⟩ =
      walkWinding w ⟨x, y, true⟩ *
        (betaExt β ⟨x, y⟩ ⟨x + 1, y⟩ + betaExt β ⟨x + 1, y⟩ ⟨x + 1, y + 1⟩ -
          betaExt β ⟨x, y⟩ ⟨x + 1, y + 1⟩) := by
    by_cases ht : (⟨x, y, true⟩ : FlatTriangle) ∈ K
    · rw [d1ZeroExt_of_mem β ht, d1_eval, ← betaExt_eval, ← betaExt_eval, ← betaExt_eval]
      change _ * (betaExt β ⟨x, y⟩ ⟨x + 1, y⟩ + betaExt β ⟨x + 1, y⟩ ⟨x + 1, y + 1⟩ +
        betaExt β ⟨x + 1, y + 1⟩ ⟨x, y⟩) = _
      rw [betaExt_swap β ⟨x + 1, y + 1⟩ ⟨x, y⟩]; ring
    · rw [walkWinding_eq_zero_of_notMem hK w ht, zero_mul, zero_mul]
  have hdn : walkWinding w ⟨x, y, false⟩ * d1ZeroExt β ⟨x, y, false⟩ =
      walkWinding w ⟨x, y, false⟩ *
        (betaExt β ⟨x, y⟩ ⟨x + 1, y + 1⟩ - betaExt β ⟨x, y + 1⟩ ⟨x + 1, y + 1⟩ -
          betaExt β ⟨x, y⟩ ⟨x, y + 1⟩) := by
    by_cases ht : (⟨x, y, false⟩ : FlatTriangle) ∈ K
    · rw [d1ZeroExt_of_mem β ht, d1_eval, ← betaExt_eval, ← betaExt_eval, ← betaExt_eval]
      change _ * (betaExt β ⟨x, y⟩ ⟨x + 1, y + 1⟩ + betaExt β ⟨x + 1, y + 1⟩ ⟨x, y + 1⟩ +
        betaExt β ⟨x, y + 1⟩ ⟨x, y⟩) = _
      rw [betaExt_swap β ⟨x + 1, y + 1⟩ ⟨x, y + 1⟩, betaExt_swap β ⟨x, y + 1⟩ ⟨x, y⟩]; ring
    · rw [walkWinding_eq_zero_of_notMem hK w ht, zero_mul, zero_mul]
  rw [hup, hdn]; ring

/-- Discrete Green's / Stokes' theorem on a hole-free submesh `K`: the line integral of any
`1`-cochain `β ∈ C^1(K)` around a closed walk `w` equals the winding-weighted sum of `d^1 β`. -/
lemma walkSum_eq_sum_winding_mul_d1 {K : Submesh} (hK : IsHoleFree K) (β : Cochain1 K)
    {v₀ : FlatVertex} (w : MeshWalk K v₀ v₀) :
    walkSum β w =
      ∑ t ∈ triangleBox (walkMaxCoord w + 2), walkWinding w t * d1ZeroExt β t := by
  symm
  set B : ℤ := walkMaxCoord w + 2
  set S : Finset ℤ := Finset.Icc (-B) B
  have hB0 : 0 ≤ B := by have := walkMaxCoord_nonneg w; omega
  have hB_abs : B ≤ |B| := le_abs_self B
  have hBm1_abs : B ≤ |-B - 1| := le_trans (by omega : B ≤ -(-B - 1)) (neg_le_abs _)
  have hsumH : ∑ x ∈ S, ∑ y ∈ S,
        walkWinding w ⟨x, y, false⟩ * betaExt β ⟨x, y + 1⟩ ⟨x + 1, y + 1⟩ =
      ∑ x ∈ S, ∑ y ∈ S, walkWinding w ⟨x, y - 1, false⟩ * betaExt β ⟨x, y⟩ ⟨x + 1, y⟩ :=
    Finset.sum_congr rfl fun x _ => by
      simpa [sub_add_cancel] using sum_Icc_shift_sub_one hB0
        (fun y => walkWinding w ⟨x, y, false⟩ * betaExt β ⟨x, y + 1⟩ ⟨x + 1, y + 1⟩)
        (by rw [walkWinding_eq_zero_of_outside w (Or.inr hBm1_abs), zero_mul])
        (by rw [walkWinding_eq_zero_of_outside w (Or.inr hB_abs), zero_mul])
  have hsumV : ∑ x ∈ S, ∑ y ∈ S,
        walkWinding w ⟨x, y, true⟩ * betaExt β ⟨x + 1, y⟩ ⟨x + 1, y + 1⟩ =
      ∑ x ∈ S, ∑ y ∈ S, walkWinding w ⟨x - 1, y, true⟩ * betaExt β ⟨x, y⟩ ⟨x, y + 1⟩ := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun y _ => ?_).trans Finset.sum_comm
    simpa [sub_add_cancel] using sum_Icc_shift_sub_one hB0
      (fun x => walkWinding w ⟨x, y, true⟩ * betaExt β ⟨x + 1, y⟩ ⟨x + 1, y + 1⟩)
      (by rw [walkWinding_eq_zero_of_outside w (Or.inl hBm1_abs), zero_mul])
      (by rw [walkWinding_eq_zero_of_outside w (Or.inl hB_abs), zero_mul])
  rw [sum_triangleBox]; simp_rw [winding_mul_d1ZeroExt_pair hK β w]
  rw [sum2_add, sum2_add, sum2_sub, sum2_sub, hsumH, hsumV, ← sum2_sub, ← sum2_sub,
    ← sum_box_walkEdgeCount_betaExt β w (B := B) (by omega)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← sub_mul, walkWinding_jump_horiz w x y]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hj := walkWinding_jump_vert w (x - 1) y; rw [sub_add_cancel] at hj; rw [← sub_mul, hj]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [walkWinding_jump_diag w x y]

/-- Every closed `1`-cochain on a hole-free submesh integrates to `0` around every closed walk. -/
lemma walkSum_closed_eq_zero_of_isHoleFree {K : Submesh} (hK : IsHoleFree K) {β : Cochain1 K}
    (hβ : IsClosed β) (v₀ : FlatVertex) (w : MeshWalk K v₀ v₀) : walkSum β w = 0 := by
  rw [walkSum_eq_sum_winding_mul_d1 hK β w]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t ∈ K
  · rw [d1ZeroExt_of_mem β ht, hβ]; exact mul_zero _
  · rw [d1ZeroExt_of_notMem β ht, mul_zero]

private def meshWalkSetoid (K : Submesh) : Setoid (VertexOf K) where
  r u v := Nonempty (MeshWalk K u.1 v.1)
  iseqv :=
    ⟨fun u => ⟨.nil u.1 u.2⟩, fun ⟨w⟩ => ⟨walkReverse w⟩, fun ⟨w₁⟩ ⟨w₂⟩ => ⟨walkConcat w₁ w₂⟩⟩

private lemma exists_walk_congr_start {K : Submesh} (β : Cochain1 K) {a b v : FlatVertex}
    (hab : a = b) (w : MeshWalk K b v) : ∃ w' : MeshWalk K a v, walkSum β w' = walkSum β w := by
  subst hab; exact ⟨w, rfl⟩

/-- Every closed `1`-cochain on a hole-free submesh `K` is exact. -/
lemma isExact_of_isClosed_of_isHoleFree {K : Submesh} (hK : IsHoleFree K) {β : Cochain1 K}
    (hβ : IsClosed β) : IsExact β := by
  let base : VertexOf K → VertexOf K := fun v => Quotient.out (Quotient.mk (meshWalkSetoid K) v)
  have hreach : ∀ v : VertexOf K, Nonempty (MeshWalk K (base v).1 v.1) := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (meshWalkSetoid K) v))
  refine ⟨Cochain0.ofFun fun v => walkSum β (Classical.choice (hreach v)),
    Cochain1.ext_eval fun e => ?_⟩
  rw [d0_eval, Cochain0.ofFun_eval, Cochain0.ofFun_eval]
  let u : VertexOf K := ⟨e.u, e.u_mem_vertexSet⟩
  let v : VertexOf K := ⟨e.v, e.v_mem_vertexSet⟩
  have hbase : (base u).1 = (base v).1 :=
    congrArg (fun x : VertexOf K => x.1)
      (congrArg Quotient.out (Quotient.sound (s := meshWalkSetoid K) ⟨MeshWalk.single e⟩))
  rcases exists_walk_congr_start β hbase (Classical.choice (hreach v)) with ⟨wv, hwv⟩
  have hzero := walkSum_closed_eq_zero_of_isHoleFree hK hβ (base u).1
    (walkConcat (walkConcat (Classical.choice (hreach u)) (MeshWalk.single e)) (walkReverse wv))
  rw [walkSum_concat, walkSum_concat, walkSum_reverse, hwv] at hzero
  have hs : walkSum β (MeshWalk.single e) = β.eval e := by simp [MeshWalk.single, walkSum]
  rw [hs] at hzero; omega

/-- Every hole-free submesh `K ⊆ H₀` has trivial first cohomology `H^1(K) = 0`. -/
lemma H1_eq_zero_of_isHoleFree {K : Submesh} (hK : IsHoleFree K) : Subsingleton (H1 K) :=
  (H1_subsingleton_iff K).mpr fun _ hβ => isExact_of_isClosed_of_isHoleFree hK hβ

/-- Proposition (Section 3.2.6): The first cohomology of the full triangular mesh $H_0$ vanishes,
$H^1(H_0) = 0$. -/
lemma H1_fullMesh_eq_zero : Subsingleton (H1 fullMesh) :=
  H1_eq_zero_of_isHoleFree isHoleFree_fullMesh

end Papers.arxiv_2608_29086
