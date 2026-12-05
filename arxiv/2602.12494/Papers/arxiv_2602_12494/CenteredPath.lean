module
/- Source paper attribution (adapted work):
   Adapted from: Mario DeFranco, "On recurrence relations arising from NRS(2)
   applied to a cubic polynomial", arXiv:2602.12494 (v1),
   https://arxiv.org/abs/2602.12494. Copyright (c) 2026 Mario DeFranco,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization; no endorsement by the original author is implied.
-/

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Centered Paths and Bivariate Complete Homogeneous Polynomials

This module formalizes centered paths, the radius function `ρ`, the `k`-th product path
`π(P₁, P₂, k)`, the structural partition and index identities on product paths, and the resulting
product expansion for bivariate complete homogeneous symmetric polynomials `h_k(u₁, u₂)` from
Section 3 (Part 1) of Mario DeFranco, *On recurrence relations arising from NRS(2) applied to a
cubic polynomial* (`arXiv:2602.12494v1`).

## Main declarations

* `Papers.arxiv_2602_12494.CenteredPath`: a centered path of nonnegative integer radius `rad` with
  `rad + 1` distinct vertices indexed by `-rad, -rad + 2, ..., rad`.
* `Papers.arxiv_2602_12494.CenteredPath.indexSet`: the centered integer index set
  `{-r, -r + 2, ..., r}` of cardinality `r + 1`.
* `Papers.arxiv_2602_12494.CenteredPath.vertexSet`: the finite vertex set `V(P)` of a centered
  path, constructed without requiring decidable equality on the ambient vertex type.
* `Papers.arxiv_2602_12494.CenteredPath.hasVertexAt`: the relation `P(j) = v` associating centered
  integer index `j` to vertex `v`.
* `Papers.arxiv_2602_12494.CenteredPath.edgeRel`: the directed edge relation
  `P(-r + 2i) → P(-r + 2i + 2)` for `0 ≤ i < r`.
* `Papers.arxiv_2602_12494.CenteredPath.centralVertex`: the central vertex `P(0)` of an
  even-radius centered path.
* `Papers.arxiv_2602_12494.CenteredPath.singleton`,
  `Papers.arxiv_2602_12494.CenteredPath.ofCenteredFn`,
  `Papers.arxiv_2602_12494.CenteredPath.map`: constructors and embedding transport for centered
  paths.
* `Papers.arxiv_2602_12494.CenteredPath.rho`: the integer radius function `ρ(r₁, r₂, x, y)`.
* `Papers.arxiv_2602_12494.CenteredPath.prod`: the `k`-th product path `π(P₁, P₂, k)` on `α × β`
  for `k ≤ min P₁.rad P₂.rad`, with directed-edge characterization
  `Papers.arxiv_2602_12494.CenteredPath.prod_edgeRel_iff`.
* `Papers.arxiv_2602_12494.CenteredPath.prod_rad`,
  `Papers.arxiv_2602_12494.CenteredPath.prod_rad_eq_rho`,
  `Papers.arxiv_2602_12494.CenteredPath.disjiUnion_prod_vertexSet`,
  `Papers.arxiv_2602_12494.CenteredPath.biUnion_prod_vertexSet`,
  `Papers.arxiv_2602_12494.CenteredPath.pairwiseDisjoint_prod_vertexSet`,
  `Papers.arxiv_2602_12494.CenteredPath.prod_hasVertexAt_eq_add`: the radius, `ρ`-evaluation,
  disjoint vertex-set partition, and additive index properties of product paths.
* `Papers.arxiv_2602_12494.hsymm_fin_two_eq_sum`,
  `Papers.arxiv_2602_12494.hsymm_fin_two_mul_min`,
  `Papers.arxiv_2602_12494.hsymm_fin_two_mul`: explicit monomial sum and centered-path product
  expansion for bivariate complete homogeneous symmetric polynomials `h_k(u₁, u₂)`.

## Source correspondence

* Section 3, Definition 1 (`arXiv:2602.12494v1`, lines 237–269):
  `Papers.arxiv_2602_12494.CenteredPath`,
  `Papers.arxiv_2602_12494.CenteredPath.indexSet`,
  `Papers.arxiv_2602_12494.CenteredPath.vertexSet`,
  `Papers.arxiv_2602_12494.CenteredPath.hasVertexAt`,
  `Papers.arxiv_2602_12494.CenteredPath.edgeRel`,
  `Papers.arxiv_2602_12494.CenteredPath.centralVertex`,
  `Papers.arxiv_2602_12494.CenteredPath.rho`,
  `Papers.arxiv_2602_12494.CenteredPath.prod`,
  `Papers.arxiv_2602_12494.CenteredPath.prod_edgeRel_iff`.
* Lemma 3 (`\label{l cp facts}`, `arXiv:2602.12494v1`, lines 271–308):
  * (i) `Papers.arxiv_2602_12494.CenteredPath.prod_rad`;
  * (ii) `Papers.arxiv_2602_12494.CenteredPath.prod_rad_eq_rho`;
  * (iii) `Papers.arxiv_2602_12494.CenteredPath.disjiUnion_prod_vertexSet`,
    `Papers.arxiv_2602_12494.CenteredPath.biUnion_prod_vertexSet`, and
    `Papers.arxiv_2602_12494.CenteredPath.pairwiseDisjoint_prod_vertexSet`;
  * (iv) `Papers.arxiv_2602_12494.CenteredPath.prod_hasVertexAt_eq_add`.
* Bivariate complete homogeneous polynomials and product identity (`arXiv:2602.12494v1`,
  lines 231–234 and 314–317): `Papers.arxiv_2602_12494.hsymm_fin_two_eq_sum`,
  `Papers.arxiv_2602_12494.hsymm_fin_two_mul_min`,
  `Papers.arxiv_2602_12494.hsymm_fin_two_mul`.

## Formalization Notes

* Section 3, Definition 1 (`arXiv:2602.12494v1`, line 256): the horizontal directed-edge index
  range for `π(P₁, P₂, k)` is printed as `1 ≤ j ≤ r₁ - k - 1` rather than `0 ≤ j ≤ r₁ - k - 1`.
  With `1 ≤ j`, the initial horizontal edge
  `(P₁(-r₁ + 2k), P₂(r₂ - 2k)) → (P₁(-r₁ + 2k + 2), P₂(r₂ - 2k))` is omitted whenever
  `r₁ - k ≥ 1`; in particular, for `r₁ = 1`, `r₂ = 0`, and `k = 0`, both the vertical range
  `0 ≤ j ≤ -1` and the literal horizontal range `1 ≤ j ≤ 0` are empty, yielding `0` directed
  edges instead of the single directed edge `(-1, 0) → (1, 0)` of the radius-`1` product path
  (`Papers.arxiv_2602_12494.CenteredPath.exists_counterexample_literal_horizontal_edge_bound`).
  Replacing the lower bound by `0 ≤ j ≤ r₁ - k - 1`
  (`0 ≤ j < r₁ - k` in `Papers.arxiv_2602_12494.CenteredPath.prod_edgeRel_iff`) yields a connected
  path of radius `r₁ + r₂ - 2k` satisfying all parts of Lemma 3.
-/

@[expose] public section

namespace Papers.arxiv_2602_12494

/-- A centered path of nonnegative integer radius `rad` with vertices in `α`, consisting of
`rad + 1` distinct vertices indexed by `0, ..., rad` corresponding to centered integer coordinates
`-rad, -rad + 2, ..., rad` and directed edges `vertex i.castSucc → vertex i.succ`. -/
@[ext]
structure CenteredPath (α : Type*) where
  /-- The nonnegative integer radius `r` of the centered path, which has `r + 1` vertices. -/
  rad : ℕ
  /-- Injective indexing of the `rad + 1` vertices `P(-rad), P(-rad + 2), ..., P(rad)`. -/
  vertex : Fin (rad + 1) ↪ α

namespace CenteredPath

section Basic

variable {α β : Type*}

/-- The centered integer index set `{-r, -r + 2, ..., r - 2, r}` of a centered path of radius
`r`. -/
def indexSet (r : ℕ) : Finset ℤ :=
  (Finset.range (r + 1)).image fun i : ℕ ↦ -(r : ℤ) + 2 * (i : ℤ)

/-- Unfolding identity for `CenteredPath.indexSet`. -/
theorem indexSet_def (r : ℕ) :
    indexSet r = (Finset.range (r + 1)).image fun i : ℕ ↦ -(r : ℤ) + 2 * (i : ℤ) := rfl

/-- An integer `j` belongs to `indexSet r` if and only if `-r ≤ j ≤ r` and `j + r` is even. -/
@[simp, grind =]
theorem mem_indexSet_iff {r : ℕ} {j : ℤ} :
    j ∈ indexSet r ↔ -(r : ℤ) ≤ j ∧ j ≤ (r : ℤ) ∧ Even (j + (r : ℤ)) := by
  rw [indexSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    exact ⟨by omega, by omega, ⟨(i : ℤ), by omega⟩⟩
  · rintro ⟨hlo, hhi, ⟨m, hm⟩⟩
    refine ⟨m.toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega

/-- The centered index set of radius `r` has cardinality `r + 1`. -/
@[simp]
theorem card_indexSet (r : ℕ) : (indexSet r).card = r + 1 := by
  rw [indexSet, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

/-- The centered index set of radius `r` is symmetric under negation. -/
theorem neg_mem_indexSet_iff {r : ℕ} {j : ℤ} : -j ∈ indexSet r ↔ j ∈ indexSet r := by
  simp only [mem_indexSet_iff]
  constructor <;>
    · rintro ⟨h₁, h₂, ⟨m, hm⟩⟩
      exact ⟨by omega, by omega, ⟨(r : ℤ) - m, by omega⟩⟩

/-- Zero belongs to `CenteredPath.indexSet r` if and only if `r` is even. -/
theorem zero_mem_indexSet_iff {r : ℕ} : (0 : ℤ) ∈ indexSet r ↔ Even r := by
  simp [mem_indexSet_iff]

/-- The finite vertex set `V(P)` of a centered path `P`, defined via `Finset.map` without requiring
decidable equality on `α`. -/
def vertexSet (P : CenteredPath α) : Finset α := Finset.univ.map P.vertex

/-- Unfolding identity for `CenteredPath.vertexSet`. -/
theorem vertexSet_def (P : CenteredPath α) : P.vertexSet = Finset.univ.map P.vertex := rfl

/-- A centered path of radius `P.rad` has `P.rad + 1` vertices. -/
@[simp]
theorem card_vertexSet (P : CenteredPath α) : P.vertexSet.card = P.rad + 1 := by simp [vertexSet]

@[simp, grind =]
theorem mem_vertexSet_iff {P : CenteredPath α} {v : α} :
    v ∈ P.vertexSet ↔ ∃ i : Fin (P.rad + 1), P.vertex i = v := by simp [vertexSet]

/-- Every indexed vertex `P.vertex i` belongs to `P.vertexSet`. -/
theorem vertex_mem_vertexSet (P : CenteredPath α) (i : Fin (P.rad + 1)) :
    P.vertex i ∈ P.vertexSet :=
  mem_vertexSet_iff.mpr ⟨i, rfl⟩

/-- The relation `P(j) = v`, stating that `v` is the vertex of `P` at centered integer coordinate
`j = -P.rad + 2 * i`. -/
def hasVertexAt (P : CenteredPath α) (j : ℤ) (v : α) : Prop :=
  ∃ i : Fin (P.rad + 1), -(P.rad : ℤ) + 2 * (i : ℤ) = j ∧ P.vertex i = v

/-- Unfolding equivalence for `CenteredPath.hasVertexAt`. -/
theorem hasVertexAt_def (P : CenteredPath α) (j : ℤ) (v : α) :
    P.hasVertexAt j v ↔
      ∃ i : Fin (P.rad + 1), -(P.rad : ℤ) + 2 * (i : ℤ) = j ∧ P.vertex i = v :=
  Iff.rfl

@[simp]
theorem hasVertexAt_vertex (P : CenteredPath α) (i : Fin (P.rad + 1)) :
    P.hasVertexAt (-(P.rad : ℤ) + 2 * (i : ℤ)) (P.vertex i) :=
  ⟨i, rfl, rfl⟩

/-- At most one vertex of `P` lies at a given centered integer index `j`. -/
theorem hasVertexAt_unique_val {P : CenteredPath α} {j : ℤ} {v₁ v₂ : α}
    (h₁ : P.hasVertexAt j v₁) (h₂ : P.hasVertexAt j v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨i₁, hj₁, rfl⟩
  rcases h₂ with ⟨i₂, hj₂, rfl⟩
  have hi : i₁ = i₂ := Fin.ext (by omega)
  rw [hi]

/-- Each vertex of `P` occurs at a unique centered integer index. -/
theorem hasVertexAt_unique_index {P : CenteredPath α} {j₁ j₂ : ℤ} {v : α}
    (h₁ : P.hasVertexAt j₁ v) (h₂ : P.hasVertexAt j₂ v) : j₁ = j₂ := by
  rcases h₁ with ⟨i₁, rfl, hv₁⟩
  rcases h₂ with ⟨i₂, rfl, hv₂⟩
  have hi : i₁ = i₂ := P.vertex.injective (hv₁.trans hv₂.symm)
  rw [hi]

/-- Every vertex occurring at a centered index belongs to `P.vertexSet`. -/
theorem hasVertexAt_imp_mem_vertexSet {P : CenteredPath α} {j : ℤ} {v : α}
    (h : P.hasVertexAt j v) : v ∈ P.vertexSet := by
  rcases h with ⟨i, -, rfl⟩
  exact P.vertex_mem_vertexSet i

/-- Membership in `P.vertexSet` is equivalent to occurring at some centered integer coordinate. -/
theorem mem_vertexSet_iff_exists_hasVertexAt {P : CenteredPath α} {v : α} :
    v ∈ P.vertexSet ↔ ∃ j : ℤ, P.hasVertexAt j v := by
  rw [mem_vertexSet_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨-(P.rad : ℤ) + 2 * (i : ℤ), P.hasVertexAt_vertex i⟩
  · rintro ⟨_, i, -, rfl⟩
    exact ⟨i, rfl⟩

/-- Any centered coordinate at which `P` has a vertex belongs to `indexSet P.rad`. -/
theorem hasVertexAt_imp_mem_indexSet {P : CenteredPath α} {j : ℤ} {v : α}
    (h : P.hasVertexAt j v) : j ∈ indexSet P.rad := by
  rcases h with ⟨i, rfl, -⟩
  rw [indexSet, Finset.mem_image]
  exact ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩

/-- Every coordinate in `indexSet P.rad` is occupied by a vertex of `P`. -/
theorem exists_hasVertexAt_of_mem_indexSet {P : CenteredPath α} {j : ℤ}
    (hj : j ∈ indexSet P.rad) : ∃ v : α, P.hasVertexAt j v := by
  rw [indexSet, Finset.mem_image] at hj
  rcases hj with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi
  exact ⟨P.vertex ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl, rfl⟩⟩

/-- The directed edge relation `u → v` on a centered path `P`, linking consecutive vertices
`P(-r + 2i) → P(-r + 2i + 2)` for `0 ≤ i < r`. -/
def edgeRel (P : CenteredPath α) (u v : α) : Prop :=
  ∃ i : Fin P.rad, u = P.vertex i.castSucc ∧ v = P.vertex i.succ

/-- Unfolding equivalence for `CenteredPath.edgeRel`. -/
theorem edgeRel_def (P : CenteredPath α) (u v : α) :
    P.edgeRel u v ↔ ∃ i : Fin P.rad, u = P.vertex i.castSucc ∧ v = P.vertex i.succ :=
  Iff.rfl

/-- Characterization of directed edges `u → v` of `P` in terms of `P.hasVertexAt` at consecutive
centered coordinates `-r + 2i` and `-r + 2i + 2` for `0 ≤ i < r`. -/
theorem edgeRel_iff_exists_hasVertexAt {P : CenteredPath α} {u v : α} :
    P.edgeRel u v ↔
      ∃ i < P.rad,
        P.hasVertexAt (-(P.rad : ℤ) + 2 * (i : ℤ)) u ∧
          P.hasVertexAt (-(P.rad : ℤ) + 2 * (i : ℤ) + 2) v := by
  constructor
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i.1, i.2, ⟨i.castSucc, by simp, rfl⟩, ⟨i.succ, ?_, rfl⟩⟩
    simp only [Fin.val_succ]
    omega
  · rintro ⟨i, hi, hu, hv⟩
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · exact P.hasVertexAt_unique_val hu ⟨⟨i, by omega⟩, rfl, rfl⟩
    · exact P.hasVertexAt_unique_val hv ⟨(⟨i, hi⟩ : Fin P.rad).succ, by
        simp only [Fin.val_succ]
        omega, rfl⟩

/-- The central vertex `P(0)` of an even-radius centered path `P`. -/
def centralVertex (P : CenteredPath α) (h : Even P.rad) : α :=
  P.vertex ⟨P.rad / 2, by have h2 := Nat.two_mul_div_two_of_even h; omega⟩

/-- Unfolding identity for `CenteredPath.centralVertex`. -/
theorem centralVertex_def (P : CenteredPath α) (h : Even P.rad) :
    P.centralVertex h =
      P.vertex ⟨P.rad / 2, by have h2 := Nat.two_mul_div_two_of_even h; omega⟩ :=
  rfl

/-- For an even-radius centered path `P`, `P.centralVertex h` is the vertex at index `0`. -/
theorem hasVertexAt_zero_centralVertex (P : CenteredPath α) (h : Even P.rad) :
    P.hasVertexAt 0 (P.centralVertex h) := by
  have h2 := Nat.two_mul_div_two_of_even h
  refine ⟨⟨P.rad / 2, by omega⟩, ?_, rfl⟩
  dsimp only
  omega

/-- The central vertex of an even-radius centered path belongs to its vertex set. -/
theorem centralVertex_mem_vertexSet (P : CenteredPath α) (h : Even P.rad) :
    P.centralVertex h ∈ P.vertexSet :=
  P.vertex_mem_vertexSet _

/-- The radius-`0` centered path consisting of a single vertex `a` at index `0`. -/
def singleton (a : α) : CenteredPath α where
  rad := 0
  vertex := ⟨fun _ ↦ a, fun i j _ ↦ Fin.ext (by omega)⟩

/-- Unfolding identity for `CenteredPath.singleton`. -/
theorem singleton_def (a : α) :
    singleton a = ⟨0, ⟨fun _ ↦ a, fun i j _ ↦ Fin.ext (by omega)⟩⟩ := rfl

@[simp] theorem singleton_rad (a : α) : (singleton a).rad = 0 := rfl

/-- Evaluation of `(CenteredPath.singleton a).vertex` at its unique index. -/
theorem singleton_vertex (a : α) (i : Fin ((singleton a).rad + 1)) :
    (singleton a).vertex i = a := rfl

@[simp]
theorem singleton_vertexSet (a : α) : (singleton a).vertexSet = {a} := by
  ext x
  simp only [mem_vertexSet_iff, singleton_vertex, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

@[simp, grind =]
theorem singleton_hasVertexAt_iff {a v : α} {j : ℤ} :
    (singleton a).hasVertexAt j v ↔ j = 0 ∧ v = a := by
  have hrad : (singleton a).rad = 0 := rfl
  simp only [hasVertexAt, singleton_vertex]
  constructor
  · rintro ⟨i, hj, rfl⟩
    have hi : (i : ℕ) = 0 := by omega
    exact ⟨by omega, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by simp, rfl⟩

@[simp]
theorem not_singleton_edgeRel (a u v : α) : ¬(singleton a).edgeRel u v := fun ⟨i, _⟩ ↦ Fin.elim0 i

@[simp]
theorem singleton_centralVertex (a : α) : (singleton a).centralVertex Even.zero = a := rfl

/-- Constructs a centered path of radius `r` from a function `f : ℤ → α` that is injective on
`indexSet r`, placing `f (-r + 2i)` at vertex position `i`. -/
def ofCenteredFn (r : ℕ) (f : ℤ → α) (hf : Set.InjOn f (indexSet r : Set ℤ)) : CenteredPath α where
  rad := r
  vertex :=
    { toFun := fun i : Fin (r + 1) ↦ f (-(r : ℤ) + 2 * (i : ℤ))
      inj' := fun i₁ i₂ h ↦ by
        have h₁ : -(r : ℤ) + 2 * (i₁ : ℤ) ∈ (indexSet r : Set ℤ) := by
          rw [Finset.mem_coe, indexSet, Finset.mem_image]
          exact ⟨i₁.1, Finset.mem_range.mpr i₁.2, rfl⟩
        have h₂ : -(r : ℤ) + 2 * (i₂ : ℤ) ∈ (indexSet r : Set ℤ) := by
          rw [Finset.mem_coe, indexSet, Finset.mem_image]
          exact ⟨i₂.1, Finset.mem_range.mpr i₂.2, rfl⟩
        have heq := hf h₁ h₂ h
        exact Fin.ext (by omega) }

/-- Unfolding identity for `CenteredPath.ofCenteredFn`. -/
theorem ofCenteredFn_def (r : ℕ) (f : ℤ → α) (hf : Set.InjOn f (indexSet r : Set ℤ)) :
    (ofCenteredFn r f hf).rad = r ∧
      ∀ i : Fin ((ofCenteredFn r f hf).rad + 1),
        (ofCenteredFn r f hf).vertex i = f (-(r : ℤ) + 2 * (i : ℤ)) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem ofCenteredFn_rad (r : ℕ) (f : ℤ → α) (hf : Set.InjOn f (indexSet r : Set ℤ)) :
    (ofCenteredFn r f hf).rad = r := rfl

/-- Vertex formula for `CenteredPath.ofCenteredFn` at position `i`. -/
theorem ofCenteredFn_vertex (r : ℕ) (f : ℤ → α) (hf : Set.InjOn f (indexSet r : Set ℤ))
    (i : Fin ((ofCenteredFn r f hf).rad + 1)) :
    (ofCenteredFn r f hf).vertex i = f (-(r : ℤ) + 2 * (i : ℤ)) := rfl

@[simp, grind =]
theorem ofCenteredFn_hasVertexAt {r : ℕ} {f : ℤ → α} {hf : Set.InjOn f (indexSet r : Set ℤ)}
    {j : ℤ} {v : α} :
    (ofCenteredFn r f hf).hasVertexAt j v ↔ j ∈ indexSet r ∧ f j = v := by
  constructor
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨?_, rfl⟩
    rw [indexSet, Finset.mem_image]
    exact ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩
  · rintro ⟨hj, rfl⟩
    rw [indexSet, Finset.mem_image] at hj
    rcases hj with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    exact ⟨⟨i, hi⟩, rfl, rfl⟩

/-- Membership characterization for `(CenteredPath.ofCenteredFn r f hf).vertexSet`. -/
@[grind =]
theorem mem_ofCenteredFn_vertexSet_iff {r : ℕ} {f : ℤ → α}
    {hf : Set.InjOn f (indexSet r : Set ℤ)} {v : α} :
    v ∈ (ofCenteredFn r f hf).vertexSet ↔ ∃ j ∈ indexSet r, f j = v := by
  rw [mem_vertexSet_iff_exists_hasVertexAt]
  simp only [ofCenteredFn_hasVertexAt]

/-- Transports a centered path along an embedding `e : α ↪ β`. -/
def map (P : CenteredPath α) (e : α ↪ β) : CenteredPath β where
  rad := P.rad
  vertex := P.vertex.trans e

/-- Unfolding identity for `CenteredPath.map`. -/
theorem map_def (P : CenteredPath α) (e : α ↪ β) : P.map e = ⟨P.rad, P.vertex.trans e⟩ := rfl

@[simp] theorem map_rad (P : CenteredPath α) (e : α ↪ β) : (P.map e).rad = P.rad := rfl

/-- Vertex formula for `CenteredPath.map` at position `i`. -/
theorem map_vertex (P : CenteredPath α) (e : α ↪ β) (i : Fin ((P.map e).rad + 1)) :
    (P.map e).vertex i = e (P.vertex i) := rfl

@[simp]
theorem map_vertexSet (P : CenteredPath α) (e : α ↪ β) :
    (P.map e).vertexSet = P.vertexSet.map e := by
  simp only [vertexSet, Finset.map_map]; rfl

@[simp, grind =]
theorem map_hasVertexAt {P : CenteredPath α} {e : α ↪ β} {j : ℤ} {w : β} :
    (P.map e).hasVertexAt j w ↔ ∃ v : α, P.hasVertexAt j v ∧ e v = w := by
  constructor
  · rintro ⟨i, hj, rfl⟩
    exact ⟨P.vertex i, ⟨i, hj, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨i, hj, rfl⟩, rfl⟩
    exact ⟨i, hj, rfl⟩

/-- An embedding preserves `hasVertexAt` at mapped vertices. -/
theorem map_hasVertexAt_apply {P : CenteredPath α} (e : α ↪ β) {j : ℤ} {v : α} :
    (P.map e).hasVertexAt j (e v) ↔ P.hasVertexAt j v := by simp

@[simp, grind =]
theorem map_edgeRel_iff {P : CenteredPath α} {e : α ↪ β} {u w : β} :
    (P.map e).edgeRel u w ↔ ∃ u₀ w₀ : α, P.edgeRel u₀ w₀ ∧ e u₀ = u ∧ e w₀ = w := by
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨P.vertex i.castSucc, P.vertex i.succ, ⟨i, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨u₀, w₀, ⟨i, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨i, rfl, rfl⟩

@[simp]
theorem map_centralVertex (P : CenteredPath α) (e : α ↪ β) (h : Even P.rad) :
    (P.map e).centralVertex h = e (P.centralVertex h) := rfl

end Basic

section Product

variable {α β : Type*}

/-- The piecewise linear radius function `ρ(r₁, r₂, x, y)` giving `r₁ + y` on the upper-right
half-plane `y ≥ -x + r₂ - r₁` and `r₂ - x` on the strict lower-left half-plane
`y < -x + r₂ - r₁`. -/
def rho (r₁ r₂ x y : ℤ) : ℤ :=
  if y ≥ -x + r₂ - r₁ then r₁ + y else r₂ - x

/-- Unfolding identity for `CenteredPath.rho`. -/
theorem rho_def (r₁ r₂ x y : ℤ) :
    rho r₁ r₂ x y = if y ≥ -x + r₂ - r₁ then r₁ + y else r₂ - x :=
  rfl

/-- Equivalent `max` formulation `rho r₁ r₂ x y = max (r₁ + y) (r₂ - x)`. -/
theorem rho_eq_max (r₁ r₂ x y : ℤ) : rho r₁ r₂ x y = max (r₁ + y) (r₂ - x) := by
  rw [rho_def]; split_ifs <;> omega

/-- On `y ≥ -x + r₂ - r₁`, `rho r₁ r₂ x y` evaluates to `r₁ + y`. -/
theorem rho_of_ge {r₁ r₂ x y : ℤ} (h : y ≥ -x + r₂ - r₁) : rho r₁ r₂ x y = r₁ + y := by
  rw [rho_eq_max]; omega

/-- On `y < -x + r₂ - r₁`, `rho r₁ r₂ x y` evaluates to `r₂ - x`. -/
theorem rho_of_lt {r₁ r₂ x y : ℤ} (h : y < -x + r₂ - r₁) : rho r₁ r₂ x y = r₂ - x := by
  rw [rho_eq_max]; omega

/-- Whenever `x ≤ r₁` and `-r₂ ≤ y`, `rho r₁ r₂ x y` is nonnegative. -/
theorem rho_nonneg {r₁ r₂ x y : ℤ} (hx : x ≤ r₁) (hy : -r₂ ≤ y) : 0 ≤ rho r₁ r₂ x y := by
  rw [rho_eq_max]; omega

/-- The `k`-th product centered path `π(P₁, P₂, k)` of two centered paths `P₁` and `P₂` for
`k ≤ min P₁.rad P₂.rad`, of radius `P₁.rad + P₂.rad - 2 * k`. It traverses the vertical segment
`(P₁(-r₁ + 2k), P₂(-r₂ + 2m))` for `0 ≤ m ≤ r₂ - k` followed by the horizontal segment
`(P₁(-r₁ + 2k + 2t), P₂(r₂ - 2k))` for `1 ≤ t ≤ r₁ - k`. -/
def prod (P₁ : CenteredPath α) (P₂ : CenteredPath β) (k : ℕ)
    (hk : k ≤ min P₁.rad P₂.rad) : CenteredPath (α × β) where
  rad := P₁.rad + P₂.rad - 2 * k
  vertex :=
    { toFun := fun m ↦
        if hm : m.1 ≤ P₂.rad - k then
          (P₁.vertex ⟨k, by omega⟩, P₂.vertex ⟨m.1, by omega⟩)
        else
          (P₁.vertex ⟨k + (m.1 - (P₂.rad - k)), by omega⟩, P₂.vertex ⟨P₂.rad - k, by omega⟩)
      inj' := fun m₁ m₂ h ↦ by
        dsimp only at h
        split_ifs at h with hm₁ hm₂ hm₂
        · rcases Prod.mk.inj h with ⟨_, h₂⟩
          have heq := Fin.mk.inj (P₂.vertex.injective h₂)
          exact Fin.ext heq
        · rcases Prod.mk.inj h with ⟨h₁, _⟩
          have heq := Fin.mk.inj (P₁.vertex.injective h₁)
          omega
        · rcases Prod.mk.inj h with ⟨h₁, _⟩
          have heq := Fin.mk.inj (P₁.vertex.injective h₁)
          omega
        · rcases Prod.mk.inj h with ⟨h₁, _⟩
          have heq := Fin.mk.inj (P₁.vertex.injective h₁)
          exact Fin.ext (by omega) }

/-- The radius of the `k`-th product path `π(P₁, P₂, k)` is `P₁.rad + P₂.rad - 2 * k`. -/
@[simp]
theorem prod_rad (P₁ : CenteredPath α) (P₂ : CenteredPath β) (k : ℕ)
    (hk : k ≤ min P₁.rad P₂.rad) :
    (P₁.prod P₂ k hk).rad = P₁.rad + P₂.rad - 2 * k :=
  rfl

/-- Unfolding identity for vertices of `CenteredPath.prod`. -/
theorem prod_vertex_def (P₁ : CenteredPath α) (P₂ : CenteredPath β) (k : ℕ)
    (hk : k ≤ min P₁.rad P₂.rad) (m : Fin ((P₁.prod P₂ k hk).rad + 1)) :
    (P₁.prod P₂ k hk).vertex m =
      if hm : m.1 ≤ P₂.rad - k then
        (P₁.vertex ⟨k, by omega⟩, P₂.vertex ⟨m.1, by omega⟩)
      else
        (P₁.vertex ⟨k + (m.1 - (P₂.rad - k)),
            by have := m.2; have hrad := prod_rad P₁ P₂ k hk; omega⟩,
          P₂.vertex ⟨P₂.rad - k, by omega⟩) :=
  rfl

/-- If both `P₁` and `P₂` have even radius, then `P₁.prod P₂ k hk` has even radius. -/
theorem prod_rad_even {P₁ : CenteredPath α} {P₂ : CenteredPath β} {k : ℕ}
    (hk : k ≤ min P₁.rad P₂.rad) (h₁ : Even P₁.rad) (h₂ : Even P₂.rad) :
    Even (P₁.prod P₂ k hk).rad := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  exact ⟨a + b - k, by rw [prod_rad]; omega⟩

/-- Evaluation of `(P₁.prod P₂ k hk).vertex m` along the vertical segment `m.1 ≤ P₂.rad - k`. -/
theorem prod_vertex_of_le (P₁ : CenteredPath α) (P₂ : CenteredPath β) (k : ℕ)
    (hk : k ≤ min P₁.rad P₂.rad) {m : Fin ((P₁.prod P₂ k hk).rad + 1)}
    (hm : m.1 ≤ P₂.rad - k) :
    (P₁.prod P₂ k hk).vertex m = (P₁.vertex ⟨k, by omega⟩, P₂.vertex ⟨m.1, by omega⟩) := by
  rw [prod_vertex_def, dite_eq_left_of_eq_true (eq_true hm)]

/-- Evaluation of `(P₁.prod P₂ k hk).vertex m` strictly along the horizontal segment
`P₂.rad - k < m.1`. -/
theorem prod_vertex_of_gt (P₁ : CenteredPath α) (P₂ : CenteredPath β) (k : ℕ)
    (hk : k ≤ min P₁.rad P₂.rad) {m : Fin ((P₁.prod P₂ k hk).rad + 1)}
    (hm : P₂.rad - k < m.1) :
    (P₁.prod P₂ k hk).vertex m =
      (P₁.vertex ⟨k + (m.1 - (P₂.rad - k)),
          by have := m.2; have hrad := prod_rad P₁ P₂ k hk; omega⟩,
        P₂.vertex ⟨P₂.rad - k, by omega⟩) := by
  rw [prod_vertex_def, dite_eq_right_of_eq_false (eq_false (not_le.mpr hm))]

/-- Evaluation of `(P₁.prod P₂ k hk).vertex m` for `P₂.rad - k ≤ m.1`, including the corner
`m.1 = P₂.rad - k` where vertical and horizontal segments meet. -/
theorem prod_vertex_of_ge (P₁ : CenteredPath α) (P₂ : CenteredPath β) (k : ℕ)
    (hk : k ≤ min P₁.rad P₂.rad) {m : Fin ((P₁.prod P₂ k hk).rad + 1)}
    (hm : P₂.rad - k ≤ m.1) :
    (P₁.prod P₂ k hk).vertex m =
      (P₁.vertex ⟨k + (m.1 - (P₂.rad - k)),
          by have := m.2; have hrad := prod_rad P₁ P₂ k hk; omega⟩,
        P₂.vertex ⟨P₂.rad - k, by omega⟩) := by
  rcases eq_or_lt_of_le hm with hcorner | hgt
  · rw [prod_vertex_of_le P₁ P₂ k hk hcorner.symm.le]
    congr 2 <;> exact Fin.ext (by dsimp only; omega)
  · exact prod_vertex_of_gt P₁ P₂ k hk hgt

/-- Characterization of the directed edges of `P₁.prod P₂ k hk` as the vertical edges
`(P₁(-r₁ + 2k), P₂(-r₂ + 2j)) → (P₁(-r₁ + 2k), P₂(-r₂ + 2j + 2))` for `0 ≤ j < r₂ - k` together
with the horizontal edges
`(P₁(-r₁ + 2k + 2j), P₂(r₂ - 2k)) → (P₁(-r₁ + 2k + 2j + 2), P₂(r₂ - 2k))` for
`0 ≤ j < r₁ - k`. -/
theorem prod_edgeRel_iff {P₁ : CenteredPath α} {P₂ : CenteredPath β}
    {k : ℕ} {hk : k ≤ min P₁.rad P₂.rad} {u w : α × β} :
    (P₁.prod P₂ k hk).edgeRel u w ↔
      (∃ j < P₂.rad - k,
        P₁.hasVertexAt (-(P₁.rad : ℤ) + 2 * (k : ℤ)) u.1 ∧
          P₂.hasVertexAt (-(P₂.rad : ℤ) + 2 * (j : ℤ)) u.2 ∧
          P₁.hasVertexAt (-(P₁.rad : ℤ) + 2 * (k : ℤ)) w.1 ∧
          P₂.hasVertexAt (-(P₂.rad : ℤ) + 2 * (j : ℤ) + 2) w.2) ∨
        (∃ j < P₁.rad - k,
          P₁.hasVertexAt (-(P₁.rad : ℤ) + 2 * (k : ℤ) + 2 * (j : ℤ)) u.1 ∧
            P₂.hasVertexAt ((P₂.rad : ℤ) - 2 * (k : ℤ)) u.2 ∧
            P₁.hasVertexAt (-(P₁.rad : ℤ) + 2 * (k : ℤ) + 2 * (j : ℤ) + 2) w.1 ∧
            P₂.hasVertexAt ((P₂.rad : ℤ) - 2 * (k : ℤ)) w.2) := by
  have hrad : (P₁.prod P₂ k hk).rad = P₁.rad + P₂.rad - 2 * k := rfl
  constructor
  · rintro ⟨i, rfl, rfl⟩
    have hi_lt : i.1 < P₁.rad + P₂.rad - 2 * k := hrad ▸ i.2
    by_cases hi : i.1 < P₂.rad - k
    · left
      have hcast : (P₁.prod P₂ k hk).vertex i.castSucc =
          (P₁.vertex ⟨k, by omega⟩, P₂.vertex ⟨i.1, by omega⟩) :=
        prod_vertex_of_le P₁ P₂ k hk (by dsimp only [Fin.val_castSucc]; omega)
      have hsucc : (P₁.prod P₂ k hk).vertex i.succ =
          (P₁.vertex ⟨k, by omega⟩, P₂.vertex ⟨i.1 + 1, by omega⟩) :=
        prod_vertex_of_le P₁ P₂ k hk (by simp only [Fin.val_succ]; omega)
      rw [hcast, hsucc]
      exact ⟨i.1, hi, ⟨⟨k, by omega⟩, rfl, rfl⟩, ⟨⟨i.1, by omega⟩, rfl, rfl⟩,
        ⟨⟨k, by omega⟩, rfl, rfl⟩, ⟨⟨i.1 + 1, by omega⟩, by dsimp only; omega, rfl⟩⟩
    · right
      have hge : P₂.rad - k ≤ i.1 := Nat.not_lt.mp hi
      have hcast : (P₁.prod P₂ k hk).vertex i.castSucc =
          (P₁.vertex ⟨k + (i.1 - (P₂.rad - k)), by omega⟩, P₂.vertex ⟨P₂.rad - k, by omega⟩) :=
        prod_vertex_of_ge P₁ P₂ k hk (by dsimp only [Fin.val_castSucc]; exact hge)
      have hsucc : (P₁.prod P₂ k hk).vertex i.succ =
          (P₁.vertex ⟨k + (i.1 + 1 - (P₂.rad - k)), by omega⟩,
            P₂.vertex ⟨P₂.rad - k, by omega⟩) :=
        prod_vertex_of_ge P₁ P₂ k hk (by simp only [Fin.val_succ]; omega)
      rw [hcast, hsucc]
      refine ⟨i.1 - (P₂.rad - k), by omega,
        ⟨⟨k + (i.1 - (P₂.rad - k)), by omega⟩, by dsimp only; omega, rfl⟩,
        ⟨⟨P₂.rad - k, by omega⟩, by dsimp only; omega, rfl⟩,
        ⟨⟨k + (i.1 + 1 - (P₂.rad - k)), by omega⟩, by dsimp only; omega, rfl⟩,
        ⟨⟨P₂.rad - k, by omega⟩, by dsimp only; omega, rfl⟩⟩
  · rintro (⟨j, hj, hu₁, hu₂, hw₁, hw₂⟩ | ⟨j, hj, hu₁, hu₂, hw₁, hw₂⟩)
    · refine ⟨⟨j, by omega⟩, ?_, ?_⟩
      · have hcast :
            (P₁.prod P₂ k hk).vertex (⟨j, by omega⟩ : Fin (P₁.prod P₂ k hk).rad).castSucc =
              (P₁.vertex ⟨k, by omega⟩, P₂.vertex ⟨j, by omega⟩) :=
          prod_vertex_of_le P₁ P₂ k hk (by dsimp only [Fin.val_castSucc]; omega)
        rw [hcast]
        exact Prod.ext
          (P₁.hasVertexAt_unique_val hu₁ ⟨⟨k, by omega⟩, rfl, rfl⟩)
          (P₂.hasVertexAt_unique_val hu₂ ⟨⟨j, by omega⟩, rfl, rfl⟩)
      · have hsucc :
            (P₁.prod P₂ k hk).vertex (⟨j, by omega⟩ : Fin (P₁.prod P₂ k hk).rad).succ =
              (P₁.vertex ⟨k, by omega⟩, P₂.vertex ⟨j + 1, by omega⟩) :=
          prod_vertex_of_le P₁ P₂ k hk (by simp only [Fin.val_succ]; omega)
        rw [hsucc]
        exact Prod.ext
          (P₁.hasVertexAt_unique_val hw₁ ⟨⟨k, by omega⟩, rfl, rfl⟩)
          (P₂.hasVertexAt_unique_val hw₂ ⟨⟨j + 1, by omega⟩, by dsimp only; omega, rfl⟩)
    · refine ⟨⟨P₂.rad - k + j, by omega⟩, ?_, ?_⟩
      · have hcast :
            (P₁.prod P₂ k hk).vertex
                (⟨P₂.rad - k + j, by omega⟩ : Fin (P₁.prod P₂ k hk).rad).castSucc =
              (P₁.vertex ⟨k + (P₂.rad - k + j - (P₂.rad - k)), by omega⟩,
                P₂.vertex ⟨P₂.rad - k, by omega⟩) :=
          prod_vertex_of_ge P₁ P₂ k hk (by dsimp only [Fin.val_castSucc]; omega)
        rw [hcast]
        exact Prod.ext
          (P₁.hasVertexAt_unique_val hu₁
            ⟨⟨k + (P₂.rad - k + j - (P₂.rad - k)), by omega⟩, by dsimp only; omega, rfl⟩)
          (P₂.hasVertexAt_unique_val hu₂ ⟨⟨P₂.rad - k, by omega⟩, by dsimp only; omega, rfl⟩)
      · have hsucc :
            (P₁.prod P₂ k hk).vertex
                (⟨P₂.rad - k + j, by omega⟩ : Fin (P₁.prod P₂ k hk).rad).succ =
              (P₁.vertex ⟨k + (P₂.rad - k + j + 1 - (P₂.rad - k)), by omega⟩,
                P₂.vertex ⟨P₂.rad - k, by omega⟩) :=
          prod_vertex_of_ge P₁ P₂ k hk (by simp only [Fin.val_succ]; omega)
        rw [hsucc]
        exact Prod.ext
          (P₁.hasVertexAt_unique_val hw₁
            ⟨⟨k + (P₂.rad - k + j + 1 - (P₂.rad - k)), by omega⟩, by dsimp only; omega, rfl⟩)
          (P₂.hasVertexAt_unique_val hw₂ ⟨⟨P₂.rad - k, by omega⟩, by dsimp only; omega, rfl⟩)

/-- Concrete witness for the horizontal edge-index lower-bound discrepancy: for `P₁` of radius `1`
with vertices `P₁(-1) = -1` and `P₁(1) = 1`, `P₂` of radius `0` with vertex `P₂(0) = 0`, and
`k = 0`, the product path `P₁.prod P₂ 0 hk` has radius `1` and directed edge `(-1, 0) → (1, 0)`,
whereas both the vertical index range `0 ≤ j ≤ r₂ - k - 1` (`0 ≤ j ≤ -1`) and the literal
horizontal index range `1 ≤ j ≤ r₁ - k - 1` (`1 ≤ j ≤ 0`) are empty in `ℤ`. -/
theorem exists_counterexample_literal_horizontal_edge_bound :
    ∃ (P₁ P₂ : CenteredPath ℤ) (hk : 0 ≤ min P₁.rad P₂.rad),
      P₁.rad = 1 ∧ P₁.hasVertexAt (-1) (-1) ∧ P₁.hasVertexAt 1 1 ∧ P₁.edgeRel (-1) 1 ∧
      P₂.rad = 0 ∧ P₂.hasVertexAt 0 0 ∧
      (P₁.prod P₂ 0 hk).rad = 1 ∧
      (P₁.prod P₂ 0 hk).edgeRel (-1, 0) (1, 0) ∧
      ∀ u w : ℤ × ℤ,
        ¬((∃ j : ℤ, 0 ≤ j ∧ j ≤ (P₂.rad : ℤ) - (0 : ℕ) - 1 ∧
              P₁.hasVertexAt (-(P₁.rad : ℤ) + 2 * (0 : ℤ)) u.1 ∧
              P₂.hasVertexAt (-(P₂.rad : ℤ) + 2 * j) u.2 ∧
              P₁.hasVertexAt (-(P₁.rad : ℤ) + 2 * (0 : ℤ)) w.1 ∧
              P₂.hasVertexAt (-(P₂.rad : ℤ) + 2 * j + 2) w.2) ∨
            (∃ j : ℤ, 1 ≤ j ∧ j ≤ (P₁.rad : ℤ) - (0 : ℕ) - 1 ∧
              P₁.hasVertexAt (-(P₁.rad : ℤ) + 2 * (0 : ℤ) + 2 * j) u.1 ∧
              P₂.hasVertexAt ((P₂.rad : ℤ) - 2 * (0 : ℤ)) u.2 ∧
              P₁.hasVertexAt (-(P₁.rad : ℤ) + 2 * (0 : ℤ) + 2 * j + 2) w.1 ∧
              P₂.hasVertexAt ((P₂.rad : ℤ) - 2 * (0 : ℤ)) w.2)) := by
  let P₁ : CenteredPath ℤ := ofCenteredFn 1 id Function.injective_id.injOn
  let P₂ : CenteredPath ℤ := singleton 0
  have hk : 0 ≤ min P₁.rad P₂.rad := Nat.zero_le _
  have hP₁m1 : P₁.hasVertexAt (-1) (-1) :=
    (ofCenteredFn_hasVertexAt (r := 1) (f := id) (hf := Function.injective_id.injOn)).mpr
      ⟨mem_indexSet_iff.mpr ⟨by omega, by omega, ⟨0, by omega⟩⟩, rfl⟩
  have hP₁1 : P₁.hasVertexAt 1 1 :=
    (ofCenteredFn_hasVertexAt (r := 1) (f := id) (hf := Function.injective_id.injOn)).mpr
      ⟨mem_indexSet_iff.mpr ⟨by omega, by omega, ⟨1, by omega⟩⟩, rfl⟩
  have hP₂0 : P₂.hasVertexAt 0 0 := by simp [P₂]
  refine ⟨P₁, P₂, hk, rfl, hP₁m1, hP₁1, ?_, rfl, hP₂0, rfl, ?_, ?_⟩
  · rw [edgeRel_iff_exists_hasVertexAt]
    exact ⟨0, Nat.zero_lt_one, hP₁m1, hP₁1⟩
  · rw [prod_edgeRel_iff]
    right
    exact ⟨0, Nat.zero_lt_one, hP₁m1, hP₂0, hP₁1, hP₂0⟩
  · intro u w hlit
    have hr₁ : P₁.rad = 1 := rfl
    have hr₂ : P₂.rad = 0 := rfl
    rw [hr₁, hr₂] at hlit
    rcases hlit with (⟨j, hj₀, hj₁, -⟩ | ⟨j, hj₀, hj₁, -⟩) <;> omega

/-- If `P₁(x) = v₁`, `P₂(y) = v₂`, and `(v₁, v₂)` belongs to the vertex set of `P₁.prod P₂ k hk`,
then the radius of `P₁.prod P₂ k hk` equals `rho P₁.rad P₂.rad x y`. -/
theorem prod_rad_eq_rho {P₁ : CenteredPath α} {P₂ : CenteredPath β}
    {k : ℕ} {hk : k ≤ min P₁.rad P₂.rad} {x y : ℤ} {v₁ : α} {v₂ : β}
    (hx : P₁.hasVertexAt x v₁) (hy : P₂.hasVertexAt y v₂)
    (hmem : (v₁, v₂) ∈ (P₁.prod P₂ k hk).vertexSet) :
    ((P₁.prod P₂ k hk).rad : ℤ) = rho P₁.rad P₂.rad x y := by
  have hrad : (P₁.prod P₂ k hk).rad = P₁.rad + P₂.rad - 2 * k := rfl
  rcases hx with ⟨i₁, rfl, rfl⟩
  rcases hy with ⟨i₂, rfl, rfl⟩
  rw [mem_vertexSet_iff] at hmem
  rcases hmem with ⟨m, hm_eq⟩
  have hm_lt : m.1 < P₁.rad + P₂.rad - 2 * k + 1 := hrad ▸ m.2
  rw [prod_vertex_def] at hm_eq
  rw [hrad, rho_def]
  split_ifs at hm_eq with hm
  · rcases Prod.mk.inj hm_eq with ⟨h₁, h₂⟩
    have hi₁ : (i₁ : ℕ) = k := (Fin.mk.inj (P₁.vertex.injective h₁)).symm
    have hi₂ : (i₂ : ℕ) = m.1 := (Fin.mk.inj (P₂.vertex.injective h₂)).symm
    split_ifs <;> omega
  · rcases Prod.mk.inj hm_eq with ⟨h₁, h₂⟩
    have hi₁ : (i₁ : ℕ) = k + (m.1 - (P₂.rad - k)) :=
      (Fin.mk.inj (P₁.vertex.injective h₁)).symm
    have hi₂ : (i₂ : ℕ) = P₂.rad - k := (Fin.mk.inj (P₂.vertex.injective h₂)).symm
    split_ifs <;> omega

/-- Every vertex of `P₁.prod P₂ k hk` belongs to `P₁.vertexSet ×ˢ P₂.vertexSet`. -/
theorem prod_vertexSet_subset_product (P₁ : CenteredPath α) (P₂ : CenteredPath β) (k : ℕ)
    (hk : k ≤ min P₁.rad P₂.rad) :
    (P₁.prod P₂ k hk).vertexSet ⊆ P₁.vertexSet ×ˢ P₂.vertexSet := by
  intro p hp
  rw [mem_vertexSet_iff] at hp
  rcases hp with ⟨m, rfl⟩
  rw [prod_vertex_def]
  split_ifs with hm
  · exact Finset.mk_mem_product (P₁.vertex_mem_vertexSet _) (P₂.vertex_mem_vertexSet _)
  · exact Finset.mk_mem_product (P₁.vertex_mem_vertexSet _) (P₂.vertex_mem_vertexSet _)

/-- Every pair in `P₁.vertexSet ×ˢ P₂.vertexSet` belongs to `(P₁.prod P₂ k hk).vertexSet` for some
`k ≤ min P₁.rad P₂.rad`. -/
theorem exists_mem_prod_vertexSet_of_mem_product {P₁ : CenteredPath α} {P₂ : CenteredPath β}
    {p : α × β} (hp : p ∈ P₁.vertexSet ×ˢ P₂.vertexSet) :
    ∃ (k : ℕ) (hk : k ≤ min P₁.rad P₂.rad), p ∈ (P₁.prod P₂ k hk).vertexSet := by
  rcases p with ⟨v₁, v₂⟩
  rw [Finset.mem_product, mem_vertexSet_iff, mem_vertexSet_iff] at hp
  rcases hp with ⟨⟨i₁, rfl⟩, ⟨i₂, rfl⟩⟩
  by_cases hsum : i₁.1 + i₂.1 ≤ P₂.rad
  · have hk : i₁.1 ≤ min P₁.rad P₂.rad := by omega
    have hrad : (P₁.prod P₂ i₁.1 hk).rad = P₁.rad + P₂.rad - 2 * i₁.1 := rfl
    let m : Fin ((P₁.prod P₂ i₁.1 hk).rad + 1) := ⟨i₂.1, by omega⟩
    refine ⟨i₁.1, hk, mem_vertexSet_iff.mpr ⟨m, ?_⟩⟩
    rw [prod_vertex_of_le P₁ P₂ i₁.1 hk (show m.1 ≤ P₂.rad - i₁.1 by change i₂.1 ≤ _; omega)]
  · have hk : P₂.rad - i₂.1 ≤ min P₁.rad P₂.rad := by omega
    have hrad : (P₁.prod P₂ (P₂.rad - i₂.1) hk).rad =
        P₁.rad + P₂.rad - 2 * (P₂.rad - i₂.1) := rfl
    let m : Fin ((P₁.prod P₂ (P₂.rad - i₂.1) hk).rad + 1) :=
      ⟨i₂.1 + (i₁.1 - (P₂.rad - i₂.1)), by omega⟩
    have hm_val : m.1 = i₂.1 + (i₁.1 - (P₂.rad - i₂.1)) := rfl
    refine ⟨P₂.rad - i₂.1, hk, mem_vertexSet_iff.mpr ⟨m, ?_⟩⟩
    rw [prod_vertex_of_gt P₁ P₂ (P₂.rad - i₂.1) hk (by rw [hm_val]; omega)]
    exact Prod.ext
      (congrArg P₁.vertex (Fin.ext (by dsimp only; rw [hm_val]; omega)))
      (congrArg P₂.vertex (Fin.ext (by dsimp only; omega)))

/-- Distinct product indices `k₁ ≠ k₂` produce disjoint vertex sets
`(P₁.prod P₂ k₁ hk₁).vertexSet` and `(P₁.prod P₂ k₂ hk₂).vertexSet`. -/
theorem pairwiseDisjoint_prod_vertexSet (P₁ : CenteredPath α) (P₂ : CenteredPath β)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ min P₁.rad P₂.rad) (hk₂ : k₂ ≤ min P₁.rad P₂.rad)
    (hne : k₁ ≠ k₂) :
    Disjoint (P₁.prod P₂ k₁ hk₁).vertexSet (P₁.prod P₂ k₂ hk₂).vertexSet := by
  rw [Finset.disjoint_left]
  rintro ⟨v₁, v₂⟩ hmem₁ hmem₂
  have hprod := P₁.prod_vertexSet_subset_product P₂ k₁ hk₁ hmem₁
  rw [Finset.mem_product, mem_vertexSet_iff_exists_hasVertexAt,
    mem_vertexSet_iff_exists_hasVertexAt] at hprod
  rcases hprod with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hrad₁ := prod_rad_eq_rho hx hy hmem₁
  have hrad₂ := prod_rad_eq_rho hx hy hmem₂
  rw [prod_rad] at hrad₁ hrad₂
  exact hne (by omega)

/-- Pairwise disjointness of the product vertex sets across
`(Finset.range (min P₁.rad P₂.rad + 1)).attach`. -/
theorem setPairwiseDisjoint_prod_vertexSet (P₁ : CenteredPath α) (P₂ : CenteredPath β) :
    ((Finset.range (min P₁.rad P₂.rad + 1)).attach :
        Set {x // x ∈ Finset.range (min P₁.rad P₂.rad + 1)}).PairwiseDisjoint
      fun k ↦ (P₁.prod P₂ k.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))).vertexSet := by
  intro k₁ _ k₂ _ hne
  exact P₁.pairwiseDisjoint_prod_vertexSet P₂ _ _ fun hval ↦ hne (Subtype.ext hval)

/-- Disjoint finite-set union decomposition of `P₁.vertexSet ×ˢ P₂.vertexSet` into the vertex sets
of `P₁.prod P₂ k hk` for `0 ≤ k ≤ min P₁.rad P₂.rad`, requiring no decidable equality on `α` or
`β`. -/
theorem disjiUnion_prod_vertexSet (P₁ : CenteredPath α) (P₂ : CenteredPath β) :
    (Finset.range (min P₁.rad P₂.rad + 1)).attach.disjiUnion
        (fun k ↦ (P₁.prod P₂ k.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))).vertexSet)
        (P₁.setPairwiseDisjoint_prod_vertexSet P₂) =
      P₁.vertexSet ×ˢ P₂.vertexSet := by
  ext p
  rw [Finset.mem_disjiUnion]
  constructor
  · rintro ⟨k, -, hp⟩
    exact P₁.prod_vertexSet_subset_product P₂ k.1 _ hp
  · intro hp
    rcases exists_mem_prod_vertexSet_of_mem_product hp with ⟨k, hk, hmem⟩
    exact ⟨⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, Finset.mem_attach _ _, hmem⟩

/-- Indexed `biUnion` decomposition of `P₁.vertexSet ×ˢ P₂.vertexSet` into the vertex sets of
`P₁.prod P₂ k hk` for `0 ≤ k ≤ min P₁.rad P₂.rad`. -/
theorem biUnion_prod_vertexSet [DecidableEq α] [DecidableEq β]
    (P₁ : CenteredPath α) (P₂ : CenteredPath β) :
    (Finset.range (min P₁.rad P₂.rad + 1)).attach.biUnion
        (fun k ↦ (P₁.prod P₂ k.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))).vertexSet) =
      P₁.vertexSet ×ˢ P₂.vertexSet := by
  rw [← P₁.disjiUnion_prod_vertexSet P₂]
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_disjiUnion]

/-- If `P₁(x) = v₁`, `P₂(y) = v₂`, and `(P₁.prod P₂ k hk)(j) = (v₁, v₂)`, then `j = x + y`. -/
theorem prod_hasVertexAt_eq_add {P₁ : CenteredPath α} {P₂ : CenteredPath β}
    {k : ℕ} {hk : k ≤ min P₁.rad P₂.rad} {x y j : ℤ} {v₁ : α} {v₂ : β}
    (hx : P₁.hasVertexAt x v₁) (hy : P₂.hasVertexAt y v₂)
    (hj : (P₁.prod P₂ k hk).hasVertexAt j (v₁, v₂)) :
    j = x + y := by
  have hrad : (P₁.prod P₂ k hk).rad = P₁.rad + P₂.rad - 2 * k := rfl
  rcases hx with ⟨i₁, rfl, rfl⟩
  rcases hy with ⟨i₂, rfl, rfl⟩
  rcases hj with ⟨m, rfl, hm_eq⟩
  have hm_lt : m.1 < P₁.rad + P₂.rad - 2 * k + 1 := hrad ▸ m.2
  rw [prod_vertex_def] at hm_eq
  split_ifs at hm_eq with hm
  · rcases Prod.mk.inj hm_eq with ⟨h₁, h₂⟩
    have hi₁ : (i₁ : ℕ) = k := (Fin.mk.inj (P₁.vertex.injective h₁)).symm
    have hi₂ : (i₂ : ℕ) = m.1 := (Fin.mk.inj (P₂.vertex.injective h₂)).symm
    omega
  · rcases Prod.mk.inj hm_eq with ⟨h₁, h₂⟩
    have hi₁ : (i₁ : ℕ) = k + (m.1 - (P₂.rad - k)) :=
      (Fin.mk.inj (P₁.vertex.injective h₁)).symm
    have hi₂ : (i₂ : ℕ) = P₂.rad - k := (Fin.mk.inj (P₂.vertex.injective h₂)).symm
    omega

/-- Any vertex `p` at centered coordinate `j` in `P₁.prod P₂ k hk` decomposes into coordinates
`x` in `P₁` and `y` in `P₂` with `j = x + y`. -/
theorem exists_hasVertexAt_of_prod_hasVertexAt {P₁ : CenteredPath α} {P₂ : CenteredPath β}
    {k : ℕ} {hk : k ≤ min P₁.rad P₂.rad} {j : ℤ} {p : α × β}
    (hj : (P₁.prod P₂ k hk).hasVertexAt j p) :
    ∃ x y : ℤ, P₁.hasVertexAt x p.1 ∧ P₂.hasVertexAt y p.2 ∧ j = x + y := by
  rcases p with ⟨v₁, v₂⟩
  have hsub := P₁.prod_vertexSet_subset_product P₂ k hk (hasVertexAt_imp_mem_vertexSet hj)
  rw [Finset.mem_product, mem_vertexSet_iff_exists_hasVertexAt,
    mem_vertexSet_iff_exists_hasVertexAt] at hsub
  rcases hsub with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  exact ⟨x, y, hx, hy, prod_hasVertexAt_eq_add hx hy hj⟩

/-- If `P₁(x) = v₁`, `P₂(y) = v₂`, and `(v₁, v₂)` belongs to `(P₁.prod P₂ k hk).vertexSet`, then
`(v₁, v₂)` lies at coordinate `x + y` in `P₁.prod P₂ k hk`. -/
theorem prod_hasVertexAt_add_of_mem_vertexSet {P₁ : CenteredPath α} {P₂ : CenteredPath β}
    {k : ℕ} {hk : k ≤ min P₁.rad P₂.rad} {x y : ℤ} {v₁ : α} {v₂ : β}
    (hx : P₁.hasVertexAt x v₁) (hy : P₂.hasVertexAt y v₂)
    (hmem : (v₁, v₂) ∈ (P₁.prod P₂ k hk).vertexSet) :
    (P₁.prod P₂ k hk).hasVertexAt (x + y) (v₁, v₂) := by
  rw [mem_vertexSet_iff_exists_hasVertexAt] at hmem
  rcases hmem with ⟨j, hj⟩
  rwa [← prod_hasVertexAt_eq_add hx hy hj]

end Product

end CenteredPath

section CompleteHomogeneousFinTwo

open MvPolynomial

variable {R : Type*} [CommSemiring R]

private lemma multiset_fin_two_count_zero_add_count_one (m : Multiset (Fin 2)) :
    Multiset.count 0 m + Multiset.count 1 m = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    match a with
    | ⟨0, _⟩ =>
      change Multiset.count 0 (0 ::ₘ m) + Multiset.count 1 (0 ::ₘ m) = (0 ::ₘ m).card
      simp only [Multiset.count_cons_self, Multiset.card_cons]
      rw [Multiset.count_cons_of_ne (by decide)]
      omega
    | ⟨1, _⟩ =>
      change Multiset.count 0 (1 ::ₘ m) + Multiset.count 1 (1 ::ₘ m) = (1 ::ₘ m).card
      simp only [Multiset.count_cons_self, Multiset.card_cons]
      rw [Multiset.count_cons_of_ne (by decide)]
      omega

private def finSuccEquivSymFinTwo (k : ℕ) : Fin (k + 1) ≃ Sym (Fin 2) k where
  toFun i :=
    Sym.mk (Multiset.replicate (k - i.1) 0 + Multiset.replicate i.1 1) (by
      rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]; omega)
  invFun s :=
    ⟨Multiset.count 1 (s : Multiset (Fin 2)), by
      have hc := multiset_fin_two_count_zero_add_count_one (s : Multiset (Fin 2))
      have hcard : (s : Multiset (Fin 2)).card = k := s.2
      omega⟩
  left_inv i := by
    ext
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    change Multiset.count (1 : Fin 2)
      (Multiset.replicate (k - i.1) (0 : Fin 2) + Multiset.replicate i.1 1) = i.1
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  right_inv s := by
    refine Sym.ext (Multiset.ext.mpr fun a ↦ ?_)
    have hc := multiset_fin_two_count_zero_add_count_one (s : Multiset (Fin 2))
    have hcard : (s : Multiset (Fin 2)).card = k := s.2
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    let c₁ := Multiset.count 1 (s : Multiset (Fin 2))
    change Multiset.count a (Multiset.replicate (k - c₁) 0 + Multiset.replicate c₁ 1) =
      Multiset.count a (s : Multiset (Fin 2))
    match a with
    | ⟨0, _⟩ =>
      change Multiset.count 0 (Multiset.replicate (k - c₁) 0 + Multiset.replicate c₁ 1) =
        Multiset.count 0 (s : Multiset (Fin 2))
      simp only [Multiset.count_add, Multiset.count_replicate]
      split_ifs <;> omega
    | ⟨1, _⟩ =>
      change Multiset.count 1 (Multiset.replicate (k - c₁) 0 + Multiset.replicate c₁ 1) = c₁
      simp only [Multiset.count_add, Multiset.count_replicate]
      split_ifs <;> omega

private def natCenteredPath (r : ℕ) : CenteredPath ℕ where
  rad := r
  vertex := ⟨fun i : Fin (r + 1) ↦ i.1, fun _ _ h ↦ Fin.ext h⟩

private lemma natCenteredPath_vertexSet (r : ℕ) :
    (natCenteredPath r).vertexSet = Finset.range (r + 1) := by
  ext m
  simp only [CenteredPath.mem_vertexSet_iff, natCenteredPath, Finset.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hm ↦ ⟨⟨m, hm⟩, rfl⟩⟩

private lemma monomial_pair_along_prod_vertex {i j k : ℕ}
    (hk : k ≤ min (natCenteredPath i).rad (natCenteredPath j).rad)
    (m : Fin (((natCenteredPath i).prod (natCenteredPath j) k hk).rad + 1)) :
    let p := ((natCenteredPath i).prod (natCenteredPath j) k hk).vertex m
    (X (0 : Fin 2) ^ (i - p.1) * X 1 ^ p.1 : MvPolynomial (Fin 2) R) *
        (X 0 ^ (j - p.2) * X 1 ^ p.2) =
      (X 0 * X 1) ^ k * (X 0 ^ (i + j - 2 * k - m.1) * X 1 ^ m.1) := by
  intro p
  have hk' : k ≤ min i j := hk
  have hm_lt : m.1 < i + j - 2 * k + 1 := m.2
  have hp_def : p = ((natCenteredPath i).prod (natCenteredPath j) k hk).vertex m := rfl
  rw [CenteredPath.prod_vertex_def] at hp_def
  have hmul_rearrange (a₁ b₁ a₂ b₂ : ℕ) :
      (X (0 : Fin 2) ^ a₁ * X 1 ^ b₁ : MvPolynomial (Fin 2) R) * (X 0 ^ a₂ * X 1 ^ b₂) =
        X 0 ^ (a₁ + a₂) * X 1 ^ (b₁ + b₂) := by
    rw [mul_assoc, ← mul_assoc (X 1 ^ b₁), mul_comm (X 1 ^ b₁), mul_assoc, ← pow_add,
      ← mul_assoc, ← pow_add]
  have hmul_rhs (a b : ℕ) :
      (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) R) ^ k * (X 0 ^ a * X 1 ^ b) =
        X 0 ^ (k + a) * X 1 ^ (k + b) := by
    rw [mul_pow]; exact hmul_rearrange k k a b
  rw [hmul_rearrange, hmul_rhs]
  split_ifs at hp_def with hm
  · have hm' : m.1 ≤ j - k := hm
    have hp₁ : p.1 = k := congrArg Prod.fst hp_def
    have hp₂ : p.2 = m.1 := congrArg Prod.snd hp_def
    have he₀ : i - p.1 + (j - p.2) = k + (i + j - 2 * k - m.1) := by omega
    have he₁ : p.1 + p.2 = k + m.1 := by omega
    rw [he₀, he₁]
  · have hm' : ¬m.1 ≤ j - k := hm
    have hp₁ : p.1 = k + (m.1 - (j - k)) := congrArg Prod.fst hp_def
    have hp₂ : p.2 = j - k := congrArg Prod.snd hp_def
    have he₀ : i - p.1 + (j - p.2) = k + (i + j - 2 * k - m.1) := by omega
    have he₁ : p.1 + p.2 = k + m.1 := by omega
    rw [he₀, he₁]

/-- Explicit monomial expansion of the `k`-th bivariate complete homogeneous symmetric polynomial:
`h_k(X₀, X₁) = ∑_{i=0}^k X₀^{k - i} X₁^i`. -/
theorem hsymm_fin_two_eq_sum (k : ℕ) :
    MvPolynomial.hsymm (Fin 2) R k =
      ∑ i ∈ Finset.range (k + 1), X 0 ^ (k - i) * X 1 ^ i := by
  rw [MvPolynomial.hsymm, ← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_equiv (finSuccEquivSymFinTwo k) _ _ fun i ↦ ?_
  change X 0 ^ (k - i.1) * X 1 ^ i.1 =
    (Multiset.map X (Multiset.replicate (k - i.1) (0 : Fin 2) + Multiset.replicate i.1 1)).prod
  simp

/-- Centered-path product identity for bivariate complete homogeneous symmetric polynomials in
`min i j` form:
`h_i(X₀, X₁) h_j(X₀, X₁) = ∑_{k=0}^{min(i, j)} (X₀ X₁)^k h_{i + j - 2k}(X₀, X₁)`. -/
theorem hsymm_fin_two_mul_min (i j : ℕ) :
    MvPolynomial.hsymm (Fin 2) R i * MvPolynomial.hsymm (Fin 2) R j =
      ∑ k ∈ Finset.range (min i j + 1),
        (X 0 * X 1) ^ k * MvPolynomial.hsymm (Fin 2) R (i + j - 2 * k) := by
  rw [hsymm_fin_two_eq_sum i, hsymm_fin_two_eq_sum j, ← natCenteredPath_vertexSet i,
    ← natCenteredPath_vertexSet j, Finset.sum_mul_sum, ← Finset.sum_product',
    ← (natCenteredPath i).disjiUnion_prod_vertexSet (natCenteredPath j), Finset.sum_disjiUnion,
    ← Finset.sum_attach (Finset.range (min i j + 1)) fun k ↦
      (X 0 * X 1) ^ k * MvPolynomial.hsymm (Fin 2) R (i + j - 2 * k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 ≤ min (natCenteredPath i).rad (natCenteredPath j).rad :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)
  rw [CenteredPath.vertexSet_def, Finset.sum_map, hsymm_fin_two_eq_sum (i + j - 2 * k.1),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ monomial_pair_along_prod_vertex hk m

/-- Centered-path product identity for bivariate complete homogeneous symmetric polynomials in
`|j - i|` form:
`h_i h_j = ∑_{k=0}^{(j + i - |j - i|) / 2} (X₀ X₁)^{(j + i - |j - i| - 2k) / 2} h_{|j - i| + 2k}`.
-/
theorem hsymm_fin_two_mul (i j : ℕ) :
    MvPolynomial.hsymm (Fin 2) R i * MvPolynomial.hsymm (Fin 2) R j =
      ∑ k ∈ Finset.range (((j + i) - Int.natAbs ((j : ℤ) - (i : ℤ))) / 2 + 1),
        (X 0 * X 1) ^ (((j + i) - Int.natAbs ((j : ℤ) - (i : ℤ)) - 2 * k) / 2) *
          MvPolynomial.hsymm (Fin 2) R (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k) := by
  have hmin : ((j + i) - Int.natAbs ((j : ℤ) - (i : ℤ))) / 2 = min i j := by omega
  rw [hsymm_fin_two_mul_min i j, hmin]
  refine Finset.sum_nbij' (fun k ↦ min i j - k) (fun k ↦ min i j - k)
    (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; omega) fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hexp : k = ((j + i) - Int.natAbs ((j : ℤ) - (i : ℤ)) - 2 * (min i j - k)) / 2 := by omega
  have hdeg : i + j - 2 * k = Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * (min i j - k) := by omega
  rw [← hexp, ← hdeg]

end CompleteHomogeneousFinTwo

end Papers.arxiv_2602_12494

end
