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

public import Papers.arxiv_2608_29086.Mesh

/-!
# Dual-Graph Connectivity, Holes, and Hole Filling

Formalizes dual-graph reachability and connected components inside submeshes of `H₀`, bounded
holes `HOLE(S)`, hole-freeness `IsHoleFree`, hole filling `fillHoles`, cardinal escape rays
in the dual graph, finiteness of hole fillings of finite submeshes, and hole-freeness of every
submesh contained in a $6$-triangle vertex hexagon `hexAround v`.

## Main declarations

* `dualReachableIn`, `dualCompIn`: dual-graph reachability and connected components inside a
  submesh.
* `holesOf`, `IsHoleFree`, `fillHoles`: bounded holes (finite dual-graph connected components of
  the complement), hole-freeness, and the filled submesh.
* `eastRay`, `westRay`, `northRay`, `southRay`: cardinal dual-graph rays certifying unbounded
  complementary components.
* `finite_fillHoles_of_finite`: the hole-filling of any finite submesh is finite.
* `isHoleFree_of_subset_hexAround`, `isHoleFree_hexAround`, `isHoleFree_vertexStar`: every
  submesh of a $6$-triangle hexagon (in particular every vertex star) is hole-free.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`):
  * Section 2 (`def_hole`, extended regions `|ψ|`),
  * Section 3.2.2 (`def_covering`: hole-free patches).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Dual-Graph Connected Components and Holes -/

/-- Dual-graph reachability inside a submesh `S`: two triangles are connected by a finite
sequence of edge-adjacent triangles staying in `S`. -/
def dualReachableIn (S : Submesh) (t₁ t₂ : FlatTriangle) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ dualGraph.Adj a b) t₁ t₂

lemma dualReachableIn_refl (S : Submesh) (t : FlatTriangle) : dualReachableIn S t t :=
  Relation.ReflTransGen.refl

lemma dualReachableIn_trans {S : Submesh} {t₁ t₂ t₃ : FlatTriangle}
    (h12 : dualReachableIn S t₁ t₂) (h23 : dualReachableIn S t₂ t₃) :
    dualReachableIn S t₁ t₃ :=
  Relation.ReflTransGen.trans h12 h23

lemma dualReachableIn_symm {S : Submesh} {t₁ t₂ : FlatTriangle}
    (h : dualReachableIn S t₁ t₂) : dualReachableIn S t₂ t₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact Relation.ReflTransGen.head ⟨hab.2.1, hab.1, hab.2.2.symm⟩ ih

lemma dualReachableIn_mono {S₁ S₂ : Submesh} (hS : S₁ ⊆ S₂) {t₁ t₂ : FlatTriangle}
    (h : dualReachableIn S₁ t₁ t₂) : dualReachableIn S₂ t₁ t₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact Relation.ReflTransGen.tail ih ⟨hS hab.1, hS hab.2.1, hab.2.2⟩

/-- The dual-graph connected component of `t` inside `S`. -/
def dualCompIn (S : Submesh) (t : FlatTriangle) : Submesh :=
  {t' ∈ S | dualReachableIn S t t'}

lemma dualCompIn_subset (S : Submesh) (t : FlatTriangle) : dualCompIn S t ⊆ S :=
  fun _ h => h.1

lemma mem_dualCompIn_self {S : Submesh} {t : FlatTriangle} (ht : t ∈ S) :
    t ∈ dualCompIn S t :=
  ⟨ht, dualReachableIn_refl S t⟩

lemma dualCompIn_eq_of_mem {S : Submesh} {t₁ t₂ : FlatTriangle} (h : t₂ ∈ dualCompIn S t₁) :
    dualCompIn S t₂ = dualCompIn S t₁ := by
  ext x
  exact ⟨fun hx => ⟨hx.1, dualReachableIn_trans h.2 hx.2⟩,
    fun hx => ⟨hx.1, dualReachableIn_trans (dualReachableIn_symm h.2) hx.2⟩⟩

lemma dualCompIn_step {S : Submesh} {t₁ t₂ : FlatTriangle}
    (h1 : t₁ ∈ S) (h2 : t₂ ∈ S) (hadj : dualGraph.Adj t₁ t₂) :
    t₂ ∈ dualCompIn S t₁ :=
  ⟨h2, Relation.ReflTransGen.single ⟨h1, h2, hadj⟩⟩

/-- The collection `HOLE(S)` of bounded holes within a submesh `S`: finite dual-graph
connected components of the complement `Sᶜ`. -/
def holesOf (S : Submesh) : Set Submesh :=
  {U : Submesh | U.Finite ∧ ∃ t ∈ Sᶜ, U = dualCompIn Sᶜ t}

/-- A submesh `S` has no holes inside when `holesOf S = ∅`. -/
def IsHoleFree (S : Submesh) : Prop :=
  holesOf S = ∅

lemma isHoleFree_iff {S : Submesh} :
    IsHoleFree S ↔ ∀ t ∉ S, (dualCompIn Sᶜ t).Infinite := by
  constructor
  · intro h t ht hfin
    have hmem : dualCompIn Sᶜ t ∈ holesOf S := ⟨hfin, t, ht, rfl⟩
    rw [IsHoleFree] at h
    rw [h] at hmem
    exact hmem
  · intro h
    rw [IsHoleFree, Set.eq_empty_iff_forall_notMem]
    rintro U ⟨hfin, t, ht, rfl⟩
    exact h t ht hfin

lemma isHoleFree_fullMesh : IsHoleFree fullMesh := by
  rw [isHoleFree_iff]
  intro t ht
  exact absurd (Set.mem_univ t) ht

lemma hole_subset_compl {S U : Submesh} (hU : U ∈ holesOf S) : U ⊆ Sᶜ := by
  rcases hU with ⟨_, t, _, rfl⟩
  exact dualCompIn_subset Sᶜ t

lemma hole_nonempty {S U : Submesh} (hU : U ∈ holesOf S) : U.Nonempty := by
  rcases hU with ⟨_, t, ht, rfl⟩
  exact ⟨t, mem_dualCompIn_self ht⟩

lemma hole_otherTriangle_mem_of_notMem {S U : Submesh} (hU : U ∈ holesOf S)
    {t : FlatTriangle} (ht : t ∈ U) {e : FlatEdge} (he : e ∈ t.edges)
    (hnot : e.otherTriangle t ∉ U) : e.otherTriangle t ∈ S := by
  rcases hU with ⟨_, t₀, _, rfl⟩
  by_contra hnotS
  have hstep : dualReachableIn Sᶜ t (e.otherTriangle t) :=
    Relation.ReflTransGen.single ⟨ht.1, hnotS, dualAdj_otherTriangle he⟩
  exact hnot ⟨hnotS, dualReachableIn_trans ht.2 hstep⟩

lemma holesOf_disjoint {S U₁ U₂ : Submesh} (h1 : U₁ ∈ holesOf S) (h2 : U₂ ∈ holesOf S)
    (hne : U₁ ≠ U₂) : Disjoint U₁ U₂ := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  rcases h1 with ⟨_, a, _, rfl⟩
  rcases h2 with ⟨_, b, _, rfl⟩
  exact hne ((dualCompIn_eq_of_mem ht1).symm.trans (dualCompIn_eq_of_mem ht2))

/-- Fills all holes of a submesh `S`: `S ∪ ⋃ U ∈ holesOf S, U`. -/
def fillHoles (S : Submesh) : Submesh :=
  S ∪ ⋃ U ∈ holesOf S, U

lemma subset_fillHoles (S : Submesh) : S ⊆ fillHoles S :=
  Set.subset_union_left

lemma fillHoles_eq_self_of_isHoleFree {S : Submesh} (h : IsHoleFree S) : fillHoles S = S := by
  simp [fillHoles, show holesOf S = ∅ from h]

lemma isHoleFree_fillHoles (S : Submesh) : IsHoleFree (fillHoles S) := by
  rw [isHoleFree_iff]
  intro t ht
  have htS : t ∉ S := fun h => ht (Set.mem_union_left _ h)
  have hinf : (dualCompIn Sᶜ t).Infinite := by
    intro hfin
    exact ht (Set.mem_union_right _ (Set.mem_biUnion ⟨hfin, t, htS, rfl⟩
      (mem_dualCompIn_self htS)))
  have hsub : dualCompIn Sᶜ t ⊆ (fillHoles S)ᶜ := by
    intro x hx hxf
    rcases hxf with hxS | hxU
    · exact hx.1 hxS
    · rcases Set.mem_iUnion₂.mp hxU with ⟨U, hU, hxU'⟩
      have heq : U = dualCompIn Sᶜ t := by
        rcases hU with ⟨_, u, _, rfl⟩
        exact (dualCompIn_eq_of_mem hxU').symm.trans (dualCompIn_eq_of_mem hx)
      exact hinf (heq ▸ hU.1)
  have hcomp : dualCompIn Sᶜ t ⊆ dualCompIn (fillHoles S)ᶜ t := by
    intro x hx
    refine ⟨hsub hx, ?_⟩
    have hrec : ∀ y, dualReachableIn Sᶜ t y → dualReachableIn (fillHoles S)ᶜ t y := by
      intro y hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c htb hbc ih =>
        have hb : b ∈ dualCompIn Sᶜ t := ⟨hbc.1, htb⟩
        have hc : c ∈ dualCompIn Sᶜ t := ⟨hbc.2.1, Relation.ReflTransGen.tail htb hbc⟩
        exact Relation.ReflTransGen.tail ih ⟨hsub hb, hsub hc, hbc.2.2⟩
    exact hrec x hx.2
  exact hinf.mono hcomp

/-! ### Cardinal Dual-Graph Adjacency and Escape Rays -/

/-- Helper: an injective dual-adjacent ray inside `Sᶜ` certifies that `dualCompIn Sᶜ (f 0)`
is infinite. -/
lemma infinite_dualComp_of_ray {S : Submesh} (f : ℕ → FlatTriangle)
    (hfS : ∀ n, f n ∉ S) (hadj : ∀ n, dualGraph.Adj (f n) (f (n + 1)))
    (hinj : Function.Injective f) : (dualCompIn Sᶜ (f 0)).Infinite := by
  have hmem : ∀ n, f n ∈ dualCompIn Sᶜ (f 0) := by
    intro n
    induction n with
    | zero => exact mem_dualCompIn_self (hfS 0)
    | succ k ih =>
      exact ⟨hfS (k + 1), Relation.ReflTransGen.tail ih.2 ⟨hfS k, hfS (k + 1), hadj k⟩⟩
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨n, rfl⟩; exact hmem n)

/-- Rightward dual-graph adjacency across the vertical edge `(x + 1, y) -- (x + 1, y + 1)`. -/
lemma dualAdj_up_right (x y : ℤ) :
    dualGraph.Adj ⟨x, y, true⟩ ⟨x + 1, y, false⟩ :=
  ⟨by simp, mkFlatEdge (u := ⟨x + 1, y⟩) (v := ⟨x + 1, y + 1⟩) (by simp [isMeshEdge_iff]),
    (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [FlatTriangle.mem_vertexSet_iff],
      by simp [FlatTriangle.mem_vertexSet_iff]⟩,
    (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [FlatTriangle.mem_vertexSet_iff],
      by simp [FlatTriangle.mem_vertexSet_iff]⟩⟩

/-- Diagonal dual-graph adjacency between the two triangles of the unit cell `(x, y)`. -/
lemma dualAdj_same_cell (x y : ℤ) :
    dualGraph.Adj ⟨x, y, false⟩ ⟨x, y, true⟩ :=
  ⟨by simp, mkFlatEdge (u := ⟨x, y⟩) (v := ⟨x + 1, y + 1⟩) (by simp [isMeshEdge_iff]),
    (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [FlatTriangle.mem_vertexSet_iff],
      by simp [FlatTriangle.mem_vertexSet_iff]⟩,
    (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [FlatTriangle.mem_vertexSet_iff],
      by simp [FlatTriangle.mem_vertexSet_iff]⟩⟩

/-- Upward dual-graph adjacency across the horizontal edge `(x, y + 1) -- (x + 1, y + 1)`. -/
lemma dualAdj_down_up (x y : ℤ) :
    dualGraph.Adj ⟨x, y, false⟩ ⟨x, y + 1, true⟩ :=
  ⟨by simp, mkFlatEdge (u := ⟨x, y + 1⟩) (v := ⟨x + 1, y + 1⟩) (by simp [isMeshEdge_iff]),
    (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [FlatTriangle.mem_vertexSet_iff],
      by simp [FlatTriangle.mem_vertexSet_iff]⟩,
    (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [FlatTriangle.mem_vertexSet_iff],
      by simp [FlatTriangle.mem_vertexSet_iff]⟩⟩

/-- Eastward dual-graph ray from `t` maintaining `x ≥ t.x` and `y = t.y`. -/
def eastRay (t : FlatTriangle) : ℕ → FlatTriangle :=
  if t.up then
    fun n => if n % 2 = 0 then ⟨t.x + (n / 2 : ℕ), t.y, true⟩
      else ⟨t.x + (n / 2 : ℕ) + 1, t.y, false⟩
  else
    fun n => if n % 2 = 0 then ⟨t.x + (n / 2 : ℕ), t.y, false⟩
      else ⟨t.x + (n / 2 : ℕ), t.y, true⟩

/-- Westward dual-graph ray from `t` maintaining `x ≤ t.x` and `y = t.y`. -/
def westRay (t : FlatTriangle) : ℕ → FlatTriangle :=
  if t.up then
    fun n => if n % 2 = 0 then ⟨t.x - (n / 2 : ℕ), t.y, true⟩
      else ⟨t.x - (n / 2 : ℕ), t.y, false⟩
  else
    fun n => if n % 2 = 0 then ⟨t.x - (n / 2 : ℕ), t.y, false⟩
      else ⟨t.x - (n / 2 : ℕ) - 1, t.y, true⟩

/-- Northward dual-graph ray from `t` maintaining `x = t.x` and `y ≥ t.y`. -/
def northRay (t : FlatTriangle) : ℕ → FlatTriangle :=
  if t.up then
    fun n => if n % 2 = 0 then ⟨t.x, t.y + (n / 2 : ℕ), true⟩
      else ⟨t.x, t.y + (n / 2 : ℕ), false⟩
  else
    fun n => if n % 2 = 0 then ⟨t.x, t.y + (n / 2 : ℕ), false⟩
      else ⟨t.x, t.y + (n / 2 : ℕ) + 1, true⟩

/-- Southward dual-graph ray from `t` maintaining `x = t.x` and `y ≤ t.y`. -/
def southRay (t : FlatTriangle) : ℕ → FlatTriangle :=
  if t.up then
    fun n => if n % 2 = 0 then ⟨t.x, t.y - (n / 2 : ℕ), true⟩
      else ⟨t.x, t.y - (n / 2 : ℕ) - 1, false⟩
  else
    fun n => if n % 2 = 0 then ⟨t.x, t.y - (n / 2 : ℕ), false⟩
      else ⟨t.x, t.y - (n / 2 : ℕ), true⟩

lemma eastRay_zero (t : FlatTriangle) : eastRay t 0 = t := by
  rcases t with ⟨x, y, (_ | _)⟩ <;> simp [eastRay]

lemma westRay_zero (t : FlatTriangle) : westRay t 0 = t := by
  rcases t with ⟨x, y, (_ | _)⟩ <;> simp [westRay]

lemma northRay_zero (t : FlatTriangle) : northRay t 0 = t := by
  rcases t with ⟨x, y, (_ | _)⟩ <;> simp [northRay]

lemma southRay_zero (t : FlatTriangle) : southRay t 0 = t := by
  rcases t with ⟨x, y, (_ | _)⟩ <;> simp [southRay]

lemma eastRay_adj (t : FlatTriangle) (n : ℕ) :
    dualGraph.Adj (eastRay t n) (eastRay t (n + 1)) := by
  rcases t with ⟨x, y, (_ | _)⟩
  · by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp only [eastRay, Bool.false_eq_true, ↓reduceIte, h, h1, h2]
      exact dualAdj_same_cell _ _
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [eastRay, Bool.false_eq_true, ↓reduceIte, h, h1, h2]
      push_cast; rw [← add_assoc]
      exact dualAdj_up_right _ _
  · by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp only [eastRay, ↓reduceIte, h, h1, h2]
      exact dualAdj_up_right _ _
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [eastRay, ↓reduceIte, h, h1, h2]
      push_cast; rw [← add_assoc]
      exact dualAdj_same_cell _ _

lemma westRay_adj (t : FlatTriangle) (n : ℕ) :
    dualGraph.Adj (westRay t n) (westRay t (n + 1)) := by
  rcases t with ⟨x, y, (_ | _)⟩
  · by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp only [westRay, Bool.false_eq_true, ↓reduceIte, h, h1, h2]
      have := (dualAdj_up_right (x - (n / 2 : ℕ) - 1) y).symm
      simpa [sub_add_cancel] using this
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [westRay, Bool.false_eq_true, ↓reduceIte, h, h1, h2]
      have heq : x - ((n / 2 + 1 : ℕ) : ℤ) = x - (n / 2 : ℕ) - 1 := by push_cast; ring
      rw [heq]
      exact (dualAdj_same_cell _ _).symm
  · by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp only [westRay, ↓reduceIte, h, h1, h2]
      exact (dualAdj_same_cell _ _).symm
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [westRay, ↓reduceIte, h, h1, h2]
      have heq : x - ((n / 2 + 1 : ℕ) : ℤ) = x - (n / 2 : ℕ) - 1 := by push_cast; ring
      rw [heq]
      have := (dualAdj_up_right (x - (n / 2 : ℕ) - 1) y).symm
      simpa [sub_add_cancel] using this

lemma northRay_adj (t : FlatTriangle) (n : ℕ) :
    dualGraph.Adj (northRay t n) (northRay t (n + 1)) := by
  rcases t with ⟨x, y, (_ | _)⟩
  · by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp only [northRay, Bool.false_eq_true, ↓reduceIte, h, h1, h2]
      exact dualAdj_down_up _ _
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [northRay, Bool.false_eq_true, ↓reduceIte, h, h1, h2]
      push_cast; rw [← add_assoc]
      exact (dualAdj_same_cell _ _).symm
  · by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp only [northRay, ↓reduceIte, h, h1, h2]
      exact (dualAdj_same_cell _ _).symm
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [northRay, ↓reduceIte, h, h1, h2]
      push_cast; rw [← add_assoc]
      exact dualAdj_down_up _ _

lemma southRay_adj (t : FlatTriangle) (n : ℕ) :
    dualGraph.Adj (southRay t n) (southRay t (n + 1)) := by
  rcases t with ⟨x, y, (_ | _)⟩
  · by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp only [southRay, Bool.false_eq_true, ↓reduceIte, h, h1, h2]
      exact dualAdj_same_cell _ _
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [southRay, Bool.false_eq_true, ↓reduceIte, h, h1, h2]
      have heq : y - ((n / 2 + 1 : ℕ) : ℤ) = y - (n / 2 : ℕ) - 1 := by push_cast; ring
      rw [heq]
      have := (dualAdj_down_up x (y - (n / 2 : ℕ) - 1)).symm
      simpa [sub_add_cancel] using this
  · by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp only [southRay, ↓reduceIte, h, h1, h2]
      have := (dualAdj_down_up x (y - (n / 2 : ℕ) - 1)).symm
      simpa [sub_add_cancel] using this
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [southRay, ↓reduceIte, h, h1, h2]
      have heq : y - ((n / 2 + 1 : ℕ) : ℤ) = y - (n / 2 : ℕ) - 1 := by push_cast; ring
      rw [heq]
      exact dualAdj_same_cell _ _

lemma eastRay_injective (t : FlatTriangle) : Function.Injective (eastRay t) := by
  intro a b h
  rcases t with ⟨x, y, (_ | _)⟩ <;>
  · simp only [eastRay, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha hb hb <;>
      simp only [FlatTriangle.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false] at h
    all_goals omega

lemma westRay_injective (t : FlatTriangle) : Function.Injective (westRay t) := by
  intro a b h
  rcases t with ⟨x, y, (_ | _)⟩ <;>
  · simp only [westRay, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha hb hb <;>
      simp only [FlatTriangle.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false] at h
    all_goals omega

lemma northRay_injective (t : FlatTriangle) : Function.Injective (northRay t) := by
  intro a b h
  rcases t with ⟨x, y, (_ | _)⟩ <;>
  · simp only [northRay, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha hb hb <;>
      simp only [FlatTriangle.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false] at h
    all_goals omega

lemma southRay_injective (t : FlatTriangle) : Function.Injective (southRay t) := by
  intro a b h
  rcases t with ⟨x, y, (_ | _)⟩ <;>
  · simp only [southRay, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha hb hb <;>
      simp only [FlatTriangle.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false] at h
    all_goals omega

lemma infinite_dualComp_of_outside_box {S : Submesh} {R : ℤ}
    (hR : ∀ t ∈ S, -R ≤ t.x ∧ t.x ≤ R ∧ -R ≤ t.y ∧ t.y ≤ R)
    {t : FlatTriangle} (ht : t.x > R ∨ t.x < -R ∨ t.y > R ∨ t.y < -R) :
    (dualCompIn Sᶜ t).Infinite := by
  rcases t with ⟨tx, ty, up⟩
  dsimp only at ht
  rcases ht with hxR | hxmR | hyR | hymR
  · rw [← eastRay_zero ⟨tx, ty, up⟩]
    refine infinite_dualComp_of_ray (eastRay ⟨tx, ty, up⟩) (fun n hmem => ?_) (eastRay_adj _)
      (eastRay_injective _)
    have hb := hR _ hmem
    cases up <;> simp only [eastRay, Bool.false_eq_true, ↓reduceIte] at hb <;>
      split_ifs at hb <;> dsimp only at hb <;> omega
  · rw [← westRay_zero ⟨tx, ty, up⟩]
    refine infinite_dualComp_of_ray (westRay ⟨tx, ty, up⟩) (fun n hmem => ?_) (westRay_adj _)
      (westRay_injective _)
    have hb := hR _ hmem
    cases up <;> simp only [westRay, Bool.false_eq_true, ↓reduceIte] at hb <;>
      split_ifs at hb <;> dsimp only at hb <;> omega
  · rw [← northRay_zero ⟨tx, ty, up⟩]
    refine infinite_dualComp_of_ray (northRay ⟨tx, ty, up⟩) (fun n hmem => ?_) (northRay_adj _)
      (northRay_injective _)
    have hb := hR _ hmem
    cases up <;> simp only [northRay, Bool.false_eq_true, ↓reduceIte] at hb <;>
      split_ifs at hb <;> dsimp only at hb <;> omega
  · rw [← southRay_zero ⟨tx, ty, up⟩]
    refine infinite_dualComp_of_ray (southRay ⟨tx, ty, up⟩) (fun n hmem => ?_) (southRay_adj _)
      (southRay_injective _)
    have hb := hR _ hmem
    cases up <;> simp only [southRay, Bool.false_eq_true, ↓reduceIte] at hb <;>
      split_ifs at hb <;> dsimp only at hb <;> omega

lemma finite_fillHoles_of_finite {S : Submesh} (hfin : S.Finite) : (fillHoles S).Finite := by
  classical
  let fs := hfin.toFinset
  let R : ℤ := (fs.sup fun t => max t.x.natAbs t.y.natAbs : ℕ) + 1
  have hR : ∀ t ∈ S, -R ≤ t.x ∧ t.x ≤ R ∧ -R ≤ t.y ∧ t.y ≤ R := by
    intro t ht
    have hmem : t ∈ fs := hfin.mem_toFinset.mpr ht
    have hle : max t.x.natAbs t.y.natAbs ≤
        fs.sup (fun t : FlatTriangle => max t.x.natAbs t.y.natAbs) :=
      Finset.le_sup (f := fun t : FlatTriangle => max t.x.natAbs t.y.natAbs) hmem
    have hx : (t.x.natAbs : ℤ) ≤ R := by omega
    have hy : (t.y.natAbs : ℤ) ≤ R := by omega
    omega
  let box : Finset FlatTriangle :=
    ((Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R) ×ˢ ({false, true} : Finset Bool)).image
      fun p => ⟨p.1.1, p.1.2, p.2⟩
  refine (box.finite_toSet).subset fun t ht => ?_
  have hbox : -R ≤ t.x ∧ t.x ≤ R ∧ -R ≤ t.y ∧ t.y ≤ R := by
    rcases ht with htS | htU
    · exact hR t htS
    · rcases Set.mem_iUnion₂.mp htU with ⟨U, hU, htU'⟩
      by_contra hnot
      have hinf := infinite_dualComp_of_outside_box hR (t := t) (by omega)
      rcases hU with ⟨hUfin, u, _, rfl⟩
      rw [← dualCompIn_eq_of_mem htU'] at hUfin
      exact hinf hUfin
  simp only [box, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨((t.x, t.y), t.up),
    ⟨⟨⟨hbox.1, hbox.2.1⟩, ⟨hbox.2.2.1, hbox.2.2.2⟩⟩, by cases t.up <;> simp⟩,
    by cases t; rfl⟩

/-- Every submesh contained in a $6$-triangle hexagon `hexAround v` is hole-free. -/
lemma isHoleFree_of_subset_hexAround {S : Submesh} {v : FlatVertex}
    (hS : S ⊆ (hexAround v : Submesh)) : IsHoleFree S := by
  rw [isHoleFree_iff]
  have escape_outside : ∀ t : FlatTriangle, t ∉ hexAround v → (dualCompIn Sᶜ t).Infinite := by
    rintro ⟨tx, ty, up⟩ ht
    have hnot : ∀ u ∈ S, u ∈ hexAround v := fun u hu => hS hu
    by_cases hx1 : tx ≥ v.x + 1
    · rw [← eastRay_zero ⟨tx, ty, up⟩]
      refine infinite_dualComp_of_ray (eastRay ⟨tx, ty, up⟩) (fun n hmem => ?_) (eastRay_adj _)
        (eastRay_injective _)
      have hv := mem_hexAround_iff.mp (hnot _ hmem)
      cases up <;> simp only [eastRay, Bool.false_eq_true, ↓reduceIte] at hv <;>
        split_ifs at hv <;>
        simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
          FlatVertex.ext_iff] at hv <;> omega
    · by_cases hx2 : tx ≤ v.x - 2
      · rw [← westRay_zero ⟨tx, ty, up⟩]
        refine infinite_dualComp_of_ray (westRay ⟨tx, ty, up⟩) (fun n hmem => ?_) (westRay_adj _)
          (westRay_injective _)
        have hv := mem_hexAround_iff.mp (hnot _ hmem)
        cases up <;> simp only [westRay, Bool.false_eq_true, ↓reduceIte] at hv <;>
          split_ifs at hv <;>
          simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
            FlatVertex.ext_iff] at hv <;> omega
      · by_cases hy1 : ty ≥ v.y + 1
        · rw [← northRay_zero ⟨tx, ty, up⟩]
          refine infinite_dualComp_of_ray (northRay ⟨tx, ty, up⟩) (fun n hmem => ?_)
            (northRay_adj _) (northRay_injective _)
          have hv := mem_hexAround_iff.mp (hnot _ hmem)
          cases up <;> simp only [northRay, Bool.false_eq_true, ↓reduceIte] at hv <;>
            split_ifs at hv <;>
            simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
              FlatVertex.ext_iff] at hv <;> omega
        · by_cases hy2 : ty ≤ v.y - 2
          · rw [← southRay_zero ⟨tx, ty, up⟩]
            refine infinite_dualComp_of_ray (southRay ⟨tx, ty, up⟩) (fun n hmem => ?_)
              (southRay_adj _) (southRay_injective _)
            have hv := mem_hexAround_iff.mp (hnot _ hmem)
            cases up <;> simp only [southRay, Bool.false_eq_true, ↓reduceIte] at hv <;>
              split_ifs at hv <;>
              simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
                FlatVertex.ext_iff] at hv <;> omega
          · cases up
            · have hcase : (tx = v.x ∧ ty = v.y - 1) ∨ (tx = v.x ∧ ty = v.y) ∨
                  (tx = v.x - 1 ∧ ty = v.y - 1) ∨ (tx = v.x - 1 ∧ ty = v.y) := by omega
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd (by simp [hexAround_def]) ht
              · exact absurd (by simp [hexAround_def]) ht
              · exact absurd (by simp [hexAround_def]) ht
              · rw [← westRay_zero ⟨v.x - 1, v.y, false⟩]
                refine infinite_dualComp_of_ray (westRay _) (fun n hmem => ?_) (westRay_adj _)
                  (westRay_injective _)
                have hv := mem_hexAround_iff.mp (hnot _ hmem)
                simp only [westRay, Bool.false_eq_true, ↓reduceIte] at hv
                split_ifs at hv <;>
                  simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
                    FlatVertex.ext_iff] at hv <;> omega
            · have hcase : (tx = v.x ∧ ty = v.y) ∨ (tx = v.x - 1 ∧ ty = v.y) ∨
                  (tx = v.x - 1 ∧ ty = v.y - 1) ∨ (tx = v.x ∧ ty = v.y - 1) := by omega
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd (by simp [hexAround_def]) ht
              · exact absurd (by simp [hexAround_def]) ht
              · exact absurd (by simp [hexAround_def]) ht
              · rw [← eastRay_zero ⟨v.x, v.y - 1, true⟩]
                refine infinite_dualComp_of_ray (eastRay _) (fun n hmem => ?_) (eastRay_adj _)
                  (eastRay_injective _)
                have hv := mem_hexAround_iff.mp (hnot _ hmem)
                simp only [eastRay, ↓reduceIte] at hv
                split_ifs at hv <;>
                  simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
                    FlatVertex.ext_iff] at hv <;> omega
  intro t htS
  by_cases hhex : t ∈ hexAround v
  · have hstep : ∃ t', t' ∉ hexAround v ∧ dualGraph.Adj t t' := by
      simp only [hexAround_def, Finset.mem_insert, Finset.mem_singleton] at hhex
      rcases hhex with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨v.x + 1, v.y, false⟩, by simp [hexAround_def, FlatTriangle.mk.injEq]; omega,
          dualAdj_up_right v.x v.y⟩
      · exact ⟨⟨v.x, v.y + 1, true⟩, by simp [hexAround_def, FlatTriangle.mk.injEq]; omega,
          dualAdj_down_up v.x v.y⟩
      · exact ⟨⟨v.x - 1, v.y, false⟩, by simp [hexAround_def, FlatTriangle.mk.injEq]; omega,
          (dualAdj_same_cell (v.x - 1) v.y).symm⟩
      · exact ⟨⟨v.x - 2, v.y - 1, true⟩, by simp [hexAround_def, FlatTriangle.mk.injEq],
          by simpa [show v.x - 2 + 1 = v.x - 1 by omega] using
            (dualAdj_up_right (v.x - 2) (v.y - 1)).symm⟩
      · exact ⟨⟨v.x - 1, v.y - 2, false⟩, by simp [hexAround_def, FlatTriangle.mk.injEq],
          by simpa [show v.y - 2 + 1 = v.y - 1 by omega] using
            (dualAdj_down_up (v.x - 1) (v.y - 2)).symm⟩
      · exact ⟨⟨v.x, v.y - 1, true⟩, by simp [hexAround_def, FlatTriangle.mk.injEq]; omega,
          dualAdj_same_cell v.x (v.y - 1)⟩
    rcases hstep with ⟨t', ht'not, hadj⟩
    have ht'S : t' ∉ S := fun h => ht'not (hS h)
    have heq : dualCompIn Sᶜ t' = dualCompIn Sᶜ t :=
      dualCompIn_eq_of_mem (dualCompIn_step htS ht'S hadj)
    rw [← heq]
    exact escape_outside t' ht'not
  · exact escape_outside t hhex

lemma isHoleFree_hexAround (v : FlatVertex) : IsHoleFree (hexAround v : Submesh) :=
  isHoleFree_of_subset_hexAround Set.Subset.rfl

lemma isHoleFree_vertexStar (M : Submesh) (v : FlatVertex) : IsHoleFree (vertexStar M v) :=
  isHoleFree_of_subset_hexAround fun _ ht => mem_hexAround_iff.mpr ht.2

end Papers.arxiv_2608_29086
