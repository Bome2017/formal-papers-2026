module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hanxin Liu and Yisheng Song,
"New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks",
arXiv:2609.07227 (v1, 2026-09-07), https://arxiv.org/abs/2609.07227.
Original paper copyright (c) 2026 Hanxin Liu and Yisheng Song, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensor is implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteIncidence
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import PaperLib.Optimization.SumOfSquares.BiquadraticRank

/-!
# Augmented Bipartite Graphs, Simplicity, and Generalized $C_4$-Cycles

This module formalizes the core combinatorial definitions of Hanxin Liu and Yisheng Song,
*New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks*
(`arXiv:2609.07227v1`, Section 2) in Lean with standard Lean axioms:

1. **Two-edges and their three types**: non-diagonal unordered cell pairs
   `Papers.arxiv_2609_07227.TwoEdge S T` with `TwoEdge.mkOfNe`, `TwoEdge.map`, and the mutually
   exclusive, jointly exhaustive types `TwoEdge.IsNondegenerate`, `TwoEdge.IsRowDegenerate`, and
   `TwoEdge.IsColDegenerate`.
2. **Augmented bipartite graphs and generalized $C_4$-cycles**: pure data carrier
   `Papers.arxiv_2609_07227.AugmentedBipartiteGraph S T`, `totalEdges`, `IsSimple`, `IsOccupied`,
   generalized $C_4$-cycle conditions `HasCond1`, `HasCond2`, `HasCond3`, `HasGenC4` (and
   `HasWeakCond2`, `HasWeakGenC4`), admissibility predicates `IsLimited` and `IsAdmissibleLimited`,
   and functoriality under `AugmentedBipartiteGraph.map`.

## Main declarations

- `Papers.arxiv_2609_07227.TwoEdge`, `Papers.arxiv_2609_07227.TwoEdge.mkOfNe`,
  `Papers.arxiv_2609_07227.TwoEdge.map`, `Papers.arxiv_2609_07227.TwoEdge.IsNondegenerate`,
  `Papers.arxiv_2609_07227.TwoEdge.IsRowDegenerate`,
  `Papers.arxiv_2609_07227.TwoEdge.IsColDegenerate`,
  `Papers.arxiv_2609_07227.TwoEdge.isNondegenerate_or_isRowDegenerate_or_isColDegenerate`
- `Papers.arxiv_2609_07227.AugmentedBipartiteGraph`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.map`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.totalEdges`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.IsSimple`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.IsOccupied`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.HasCond1`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.HasCond2`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.HasCond3`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.HasGenC4`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.HasWeakCond2`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.HasWeakGenC4`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.IsLimited`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.IsAdmissibleLimited`

## Source correspondence

All references below correspond to `arXiv:2609.07227v1`
(`New_Bounds_for_Limited_Zarankiewicz_Numbers_from_K__5t__Blocks.tex`
):

- Section `\label{2}` (lines 158–161): `TwoEdge`, `TwoEdge.IsNondegenerate`,
  `TwoEdge.IsRowDegenerate`, `TwoEdge.IsColDegenerate`, `AugmentedBipartiteGraph`, `IsSimple`.
- Definition `\label{D1}` (lines 174–192) and Remark (lines 194–200): `IsOccupied`, `HasCond1`,
  `HasCond2`, `HasCond3`, `HasGenC4`, `HasWeakCond2`, `HasWeakGenC4`, `IsLimited`,
  `IsAdmissibleLimited`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07227

open SimpleGraph Finset

/-! ### 1. Two-Edges and Their Three Types -/

section TwoEdge

/-- A $2$-edge on vertex parts `S` and `T` is a non-diagonal unordered pair of distinct cells in
`S × T`. -/
abbrev TwoEdge (S T : Type*) : Type _ := {e : Sym2 (S × T) // ¬ e.IsDiag}

variable {S T S' T' : Type*}

/-- Construct a $2$-edge from two distinct cells `c₁ ≠ c₂` in `S × T`. -/
def TwoEdge.mkOfNe {c₁ c₂ : S × T} (h : c₁ ≠ c₂) : TwoEdge S T := ⟨s(c₁, c₂), by simp [h]⟩

/-- Definitional unfolding of `TwoEdge.mkOfNe`. -/
theorem TwoEdge.mkOfNe_def {c₁ c₂ : S × T} (h : c₁ ≠ c₂) :
    TwoEdge.mkOfNe h = ⟨s(c₁, c₂), by simp [h]⟩ := rfl

/-- Symmetry of `TwoEdge.mkOfNe` in its two endpoint cells. -/
theorem TwoEdge.mkOfNe_comm {c₁ c₂ : S × T} (h : c₁ ≠ c₂) :
    TwoEdge.mkOfNe h = TwoEdge.mkOfNe h.symm := Subtype.ext Sym2.eq_swap

@[simp, grind =] theorem TwoEdge.mem_mkOfNe_iff {c c₁ c₂ : S × T} (h : c₁ ≠ c₂) :
    c ∈ (TwoEdge.mkOfNe h).1 ↔ c = c₁ ∨ c = c₂ := Sym2.mem_iff

@[simp, grind =] theorem TwoEdge.mkOfNe_eq_iff {c₁ c₂ d₁ d₂ : S × T} (hc : c₁ ≠ c₂) (hd : d₁ ≠ d₂) :
    TwoEdge.mkOfNe hc = TwoEdge.mkOfNe hd ↔ (c₁ = d₁ ∧ c₂ = d₂) ∨ (c₁ = d₂ ∧ c₂ = d₁) := by
  simp [TwoEdge.mkOfNe, Subtype.ext_iff]

/-- Every $2$-edge arises as `TwoEdge.mkOfNe h` for two distinct cells `c₁ ≠ c₂`. -/
theorem TwoEdge.exists_mkOfNe (e : TwoEdge S T) :
    ∃ (c₁ c₂ : S × T) (h : c₁ ≠ c₂), e = TwoEdge.mkOfNe h := by
  obtain ⟨⟨c₁, c₂⟩, hrep⟩ := Quot.exists_rep e.1
  exact ⟨c₁, c₂, fun h ↦ e.2 (hrep ▸ Sym2.mk_isDiag_iff.mpr h), Subtype.ext hrep.symm⟩

/-- Equivalence on $2$-edges induced by equivalences `eS : S ≃ S'` and `eT : T ≃ T'`. -/
def TwoEdge.map {S T S' T' : Type*} (eS : S ≃ S') (eT : T ≃ T') : TwoEdge S T ≃ TwoEdge S' T' where
  toFun e := ⟨e.1.map (Equiv.prodCongr eS eT),
    (Sym2.isDiag_map (Equiv.prodCongr eS eT).injective).not.mpr e.2⟩
  invFun e := ⟨e.1.map (Equiv.prodCongr eS.symm eT.symm),
    (Sym2.isDiag_map (Equiv.prodCongr eS.symm eT.symm).injective).not.mpr e.2⟩
  left_inv e := Subtype.ext <| by
    have h : (Equiv.prodCongr eS.symm eT.symm : S' × T' → S × T) ∘
        Equiv.prodCongr eS eT = fun x ↦ x := funext fun ⟨_, _⟩ ↦ by simp
    dsimp only; rw [Sym2.map_map, h]; exact congrFun Sym2.map_id' e.1
  right_inv e := Subtype.ext <| by
    have h : (Equiv.prodCongr eS eT : S × T → S' × T') ∘
        Equiv.prodCongr eS.symm eT.symm = fun x ↦ x := funext fun ⟨_, _⟩ ↦ by simp
    dsimp only; rw [Sym2.map_map, h]; exact congrFun Sym2.map_id' e.1

@[simp, grind =] theorem TwoEdge.coe_map_apply {S T S' T' : Type*} (eS : S ≃ S') (eT : T ≃ T')
    (e : TwoEdge S T) : (TwoEdge.map eS eT e).1 = e.1.map (Equiv.prodCongr eS eT) := rfl

@[simp, grind =] theorem TwoEdge.coe_map_symm_apply {S T S' T' : Type*} (eS : S ≃ S') (eT : T ≃ T')
    (e : TwoEdge S' T') :
    ((TwoEdge.map eS eT).symm e).1 = e.1.map (Equiv.prodCongr eS.symm eT.symm) := rfl

/-- Inverse of `TwoEdge.map eS eT` equals `TwoEdge.map eS.symm eT.symm`. -/
theorem TwoEdge.map_symm {S T S' T' : Type*} (eS : S ≃ S') (eT : T ≃ T') :
    (TwoEdge.map eS eT).symm = TwoEdge.map eS.symm eT.symm := rfl

@[simp, grind =] theorem TwoEdge.map_mkOfNe {S T S' T' : Type*} (eS : S ≃ S') (eT : T ≃ T')
    {c₁ c₂ : S × T} (h : c₁ ≠ c₂) :
    TwoEdge.map eS eT (TwoEdge.mkOfNe h) =
      TwoEdge.mkOfNe ((Equiv.prodCongr eS eT).injective.ne h) := rfl

/-- A $2$-edge `e` is *nondegenerate* if its two cells differ in both row and column. -/
def TwoEdge.IsNondegenerate (e : TwoEdge S T) : Prop :=
  ∃ c₁ c₂ : S × T, e.1 = s(c₁, c₂) ∧ c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2

/-- Definitional unfolding of `TwoEdge.IsNondegenerate`. -/
theorem TwoEdge.isNondegenerate_def (e : TwoEdge S T) :
    e.IsNondegenerate = (∃ c₁ c₂ : S × T, e.1 = s(c₁, c₂) ∧ c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2) := rfl

/-- A $2$-edge `e` is *row-degenerate* if its two cells share a row and have distinct columns. -/
def TwoEdge.IsRowDegenerate (e : TwoEdge S T) : Prop :=
  ∃ c₁ c₂ : S × T, e.1 = s(c₁, c₂) ∧ c₁.1 = c₂.1 ∧ c₁.2 ≠ c₂.2

/-- Definitional unfolding of `TwoEdge.IsRowDegenerate`. -/
theorem TwoEdge.isRowDegenerate_def (e : TwoEdge S T) :
    e.IsRowDegenerate = (∃ c₁ c₂ : S × T, e.1 = s(c₁, c₂) ∧ c₁.1 = c₂.1 ∧ c₁.2 ≠ c₂.2) := rfl

/-- A $2$-edge `e` is *column-degenerate* if its two cells have distinct rows and share a column. -/
def TwoEdge.IsColDegenerate (e : TwoEdge S T) : Prop :=
  ∃ c₁ c₂ : S × T, e.1 = s(c₁, c₂) ∧ c₁.1 ≠ c₂.1 ∧ c₁.2 = c₂.2

/-- Definitional unfolding of `TwoEdge.IsColDegenerate`. -/
theorem TwoEdge.isColDegenerate_def (e : TwoEdge S T) :
    e.IsColDegenerate = (∃ c₁ c₂ : S × T, e.1 = s(c₁, c₂) ∧ c₁.1 ≠ c₂.1 ∧ c₁.2 = c₂.2) := rfl

@[simp, grind =] theorem TwoEdge.isNondegenerate_mkOfNe {c₁ c₂ : S × T} (h : c₁ ≠ c₂) :
    (TwoEdge.mkOfNe h).IsNondegenerate ↔ c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 := by
  refine ⟨fun ⟨d₁, d₂, heq, h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨c₁, c₂, rfl, h1, h2⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1.symm, h2.symm⟩

@[simp, grind =] theorem TwoEdge.isRowDegenerate_mkOfNe {c₁ c₂ : S × T} (h : c₁ ≠ c₂) :
    (TwoEdge.mkOfNe h).IsRowDegenerate ↔ c₁.1 = c₂.1 ∧ c₁.2 ≠ c₂.2 := by
  refine ⟨fun ⟨d₁, d₂, heq, h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨c₁, c₂, rfl, h1, h2⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1.symm, h2.symm⟩

@[simp, grind =] theorem TwoEdge.isColDegenerate_mkOfNe {c₁ c₂ : S × T} (h : c₁ ≠ c₂) :
    (TwoEdge.mkOfNe h).IsColDegenerate ↔ c₁.1 ≠ c₂.1 ∧ c₁.2 = c₂.2 := by
  refine ⟨fun ⟨d₁, d₂, heq, h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨c₁, c₂, rfl, h1, h2⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1.symm, h2.symm⟩

@[simp, grind =] theorem TwoEdge.isNondegenerate_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (e : TwoEdge S T) :
    (TwoEdge.map eS eT e).IsNondegenerate ↔ e.IsNondegenerate := by
  obtain ⟨c₁, c₂, h, rfl⟩ := TwoEdge.exists_mkOfNe e; simp

@[simp, grind =] theorem TwoEdge.isRowDegenerate_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (e : TwoEdge S T) :
    (TwoEdge.map eS eT e).IsRowDegenerate ↔ e.IsRowDegenerate := by
  obtain ⟨c₁, c₂, h, rfl⟩ := TwoEdge.exists_mkOfNe e; simp

@[simp, grind =] theorem TwoEdge.isColDegenerate_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (e : TwoEdge S T) :
    (TwoEdge.map eS eT e).IsColDegenerate ↔ e.IsColDegenerate := by
  obtain ⟨c₁, c₂, h, rfl⟩ := TwoEdge.exists_mkOfNe e; simp

/-- A nondegenerate $2$-edge is not row-degenerate. -/
theorem TwoEdge.IsNondegenerate.not_isRowDegenerate {e : TwoEdge S T} (h : e.IsNondegenerate) :
    ¬ e.IsRowDegenerate := by
  obtain ⟨c₁, c₂, hne, rfl⟩ := TwoEdge.exists_mkOfNe e; simp_all

/-- A nondegenerate $2$-edge is not column-degenerate. -/
theorem TwoEdge.IsNondegenerate.not_isColDegenerate {e : TwoEdge S T} (h : e.IsNondegenerate) :
    ¬ e.IsColDegenerate := by
  obtain ⟨c₁, c₂, hne, rfl⟩ := TwoEdge.exists_mkOfNe e; simp_all

/-- A row-degenerate $2$-edge is not nondegenerate. -/
theorem TwoEdge.IsRowDegenerate.not_isNondegenerate {e : TwoEdge S T} (h : e.IsRowDegenerate) :
    ¬ e.IsNondegenerate := fun hn ↦ hn.not_isRowDegenerate h

/-- A row-degenerate $2$-edge is not column-degenerate. -/
theorem TwoEdge.IsRowDegenerate.not_isColDegenerate {e : TwoEdge S T} (h : e.IsRowDegenerate) :
    ¬ e.IsColDegenerate := by
  obtain ⟨c₁, c₂, hne, rfl⟩ := TwoEdge.exists_mkOfNe e; simp_all

/-- A column-degenerate $2$-edge is not nondegenerate. -/
theorem TwoEdge.IsColDegenerate.not_isNondegenerate {e : TwoEdge S T} (h : e.IsColDegenerate) :
    ¬ e.IsNondegenerate := fun hn ↦ hn.not_isColDegenerate h

/-- A column-degenerate $2$-edge is not row-degenerate. -/
theorem TwoEdge.IsColDegenerate.not_isRowDegenerate {e : TwoEdge S T} (h : e.IsColDegenerate) :
    ¬ e.IsRowDegenerate := fun hr ↦ hr.not_isColDegenerate h

/-- Trichotomy of $2$-edges: every $2$-edge is nondegenerate, row-degenerate, or
column-degenerate. -/
theorem TwoEdge.isNondegenerate_or_isRowDegenerate_or_isColDegenerate (e : TwoEdge S T) :
    e.IsNondegenerate ∨ e.IsRowDegenerate ∨ e.IsColDegenerate := by
  classical
  obtain ⟨c₁, c₂, hne, rfl⟩ := TwoEdge.exists_mkOfNe e
  simp only [TwoEdge.isNondegenerate_mkOfNe, TwoEdge.isRowDegenerate_mkOfNe,
    TwoEdge.isColDegenerate_mkOfNe]
  by_cases h1 : c₁.1 = c₂.1 <;> by_cases h2 : c₁.2 = c₂.2
  · exact absurd (Prod.ext h1 h2) hne
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h2⟩

end TwoEdge

/-! ### 2. Augmented Bipartite Graphs, Simplicity, Occupancy, and Generalized $C_4$-Cycles -/

section AugmentedBipartiteGraph

/-- An augmented bipartite graph on vertex parts `S` and `T`, equipped with a finite set `edges1`
of $1$-edges in `S × T` and a finite set `edges2` of $2$-edges in `TwoEdge S T`. -/
@[ext]
structure AugmentedBipartiteGraph (S T : Type*) where
  /-- Set of $1$-edges `(i, j) ∈ S × T`. -/
  edges1 : Finset (S × T)
  /-- Set of $2$-edges `{(i, j), (k, l)}`. -/
  edges2 : Finset (TwoEdge S T)

/-- Canonical equivalence between `AugmentedBipartiteGraph S T` and the product of its $1$-edge
and $2$-edge finite sets. -/
def AugmentedBipartiteGraph.equivProd (S T : Type*) :
    AugmentedBipartiteGraph S T ≃ Finset (S × T) × Finset (TwoEdge S T) where
  toFun G := (G.edges1, G.edges2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem AugmentedBipartiteGraph.equivProd_apply {S T : Type*}
    (G : AugmentedBipartiteGraph S T) :
    AugmentedBipartiteGraph.equivProd S T G = (G.edges1, G.edges2) := rfl

@[simp, grind =] theorem AugmentedBipartiteGraph.equivProd_symm_apply {S T : Type*}
    (p : Finset (S × T) × Finset (TwoEdge S T)) :
    (AugmentedBipartiteGraph.equivProd S T).symm p = ⟨p.1, p.2⟩ := rfl

/-- Decidable equality on `AugmentedBipartiteGraph S T` when `S` and `T` have decidable equality. -/
instance instDecidableEqAugmentedBipartiteGraph (S T : Type*) [DecidableEq S] [DecidableEq T] :
    DecidableEq (AugmentedBipartiteGraph S T) :=
  (AugmentedBipartiteGraph.equivProd S T).decidableEq

/-- Finite-type instance on `AugmentedBipartiteGraph S T` when `S` and `T` are finite with
decidable equality. -/
instance instFintypeAugmentedBipartiteGraph (S T : Type*) [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] : Fintype (AugmentedBipartiteGraph S T) :=
  Fintype.ofEquiv _ (AugmentedBipartiteGraph.equivProd S T).symm

variable {S T S' T' : Type*}

/-- Functorial equivalence on `AugmentedBipartiteGraph` induced by part equivalences. -/
def AugmentedBipartiteGraph.map {S T S' T' : Type*} (eS : S ≃ S') (eT : T ≃ T') :
    AugmentedBipartiteGraph S T ≃ AugmentedBipartiteGraph S' T' where
  toFun G := ⟨G.edges1.map (Equiv.prodCongr eS eT).toEmbedding,
    G.edges2.map (TwoEdge.map eS eT).toEmbedding⟩
  invFun G := ⟨G.edges1.map (Equiv.prodCongr eS.symm eT.symm).toEmbedding,
    G.edges2.map (TwoEdge.map eS.symm eT.symm).toEmbedding⟩
  left_inv G := by
    ext x
    · rcases x with ⟨s, t⟩; simp
    · dsimp only
      rw [Finset.mem_map_equiv, Finset.mem_map_equiv, TwoEdge.map_symm, Equiv.apply_symm_apply]
  right_inv G := by
    ext x
    · rcases x with ⟨s, t⟩; simp
    · dsimp only
      rw [Finset.mem_map_equiv, Finset.mem_map_equiv, ← TwoEdge.map_symm eS eT]; simp

@[simp, grind =] theorem AugmentedBipartiteGraph.edges1_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).edges1 =
      G.edges1.map (Equiv.prodCongr eS eT).toEmbedding := rfl

@[simp, grind =] theorem AugmentedBipartiteGraph.edges2_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).edges2 =
      G.edges2.map (TwoEdge.map eS eT).toEmbedding := rfl

/-- Inverse of `AugmentedBipartiteGraph.map eS eT` equals `map eS.symm eT.symm`. -/
theorem AugmentedBipartiteGraph.map_symm {S T S' T' : Type*} (eS : S ≃ S') (eT : T ≃ T') :
    (AugmentedBipartiteGraph.map eS eT).symm = AugmentedBipartiteGraph.map eS.symm eT.symm := rfl

/-- Total number of edges `#G.edges1 + #G.edges2` of an augmented bipartite graph `G`. -/
def AugmentedBipartiteGraph.totalEdges (G : AugmentedBipartiteGraph S T) : ℕ :=
  #G.edges1 + #G.edges2

/-- Definitional unfolding of `AugmentedBipartiteGraph.totalEdges`. -/
theorem AugmentedBipartiteGraph.totalEdges_def (G : AugmentedBipartiteGraph S T) :
    G.totalEdges = #G.edges1 + #G.edges2 := rfl

@[simp, grind =] theorem AugmentedBipartiteGraph.totalEdges_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).totalEdges = G.totalEdges := by
  simp [AugmentedBipartiteGraph.totalEdges]

/-- Simplicity condition (S): no $2$-edge of `G` shares a cell with any $1$-edge or with another
distinct $2$-edge. -/
def AugmentedBipartiteGraph.IsSimple (G : AugmentedBipartiteGraph S T) : Prop :=
  (∀ e ∈ G.edges2, ∀ c : S × T, c ∈ e.1 → c ∉ G.edges1) ∧
    (∀ e₁ ∈ G.edges2, ∀ e₂ ∈ G.edges2, e₁ ≠ e₂ → ∀ c : S × T, c ∈ e₁.1 → c ∉ e₂.1)

/-- Definitional unfolding of `AugmentedBipartiteGraph.IsSimple`. -/
theorem AugmentedBipartiteGraph.isSimple_def (G : AugmentedBipartiteGraph S T) :
    G.IsSimple =
      ((∀ e ∈ G.edges2, ∀ c : S × T, c ∈ e.1 → c ∉ G.edges1) ∧
        (∀ e₁ ∈ G.edges2, ∀ e₂ ∈ G.edges2, e₁ ≠ e₂ → ∀ c : S × T, c ∈ e₁.1 → c ∉ e₂.1)) := rfl

/-- Logical characterization of `AugmentedBipartiteGraph.IsSimple`. -/
@[grind =] theorem AugmentedBipartiteGraph.isSimple_iff {G : AugmentedBipartiteGraph S T} :
    G.IsSimple ↔
      (∀ e ∈ G.edges2, ∀ c : S × T, c ∈ e.1 → c ∉ G.edges1) ∧
        (∀ e₁ ∈ G.edges2, ∀ e₂ ∈ G.edges2, e₁ ≠ e₂ → ∀ c : S × T, c ∈ e₁.1 → c ∉ e₂.1) := Iff.rfl

/-- Decidable instance for `AugmentedBipartiteGraph.IsSimple` under decidable equality. -/
instance AugmentedBipartiteGraph.instDecidablePredIsSimple [DecidableEq S] [DecidableEq T] :
    DecidablePred (AugmentedBipartiteGraph.IsSimple (S := S) (T := T)) := fun G ↦
  decidable_of_iff
    ((∀ e ∈ G.edges2, ∀ c ∈ e.1.toFinset, c ∉ G.edges1) ∧
      (∀ e₁ ∈ G.edges2, ∀ e₂ ∈ G.edges2, e₁ ≠ e₂ → ∀ c ∈ e₁.1.toFinset, c ∉ e₂.1))
    (by simp [AugmentedBipartiteGraph.IsSimple, Sym2.mem_toFinset])

private lemma isSimple_map_imp (eS : S ≃ S') (eT : T ≃ T')
    {G : AugmentedBipartiteGraph S T} (hG : G.IsSimple) :
    (AugmentedBipartiteGraph.map eS eT G).IsSimple := by
  refine ⟨fun e' he' c' hc' hm1 ↦ ?_, fun e₁' he₁' e₂' he₂' hne c' hc₁' hc₂' ↦ ?_⟩
  · rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
    rcases Finset.mem_map.mp hm1 with ⟨c, hc1, rfl⟩
    rcases Sym2.mem_map.mp hc' with ⟨d, hd, heq⟩
    exact hG.1 e he d hd ((Equiv.prodCongr eS eT).injective heq ▸ hc1)
  · rcases Finset.mem_map.mp he₁' with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_map.mp he₂' with ⟨e₂, he₂, rfl⟩
    rcases Sym2.mem_map.mp hc₁' with ⟨d₁, hd₁, rfl⟩
    rcases Sym2.mem_map.mp hc₂' with ⟨d₂, hd₂, heq⟩
    exact hG.2 e₁ he₁ e₂ he₂ (fun h ↦ hne (congrArg _ h)) d₁ hd₁
      ((Equiv.prodCongr eS eT).injective heq ▸ hd₂)

@[simp, grind =] theorem AugmentedBipartiteGraph.isSimple_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).IsSimple ↔ G.IsSimple :=
  ⟨fun h ↦ by
    have h' := isSimple_map_imp eS.symm eT.symm h
    rwa [← AugmentedBipartiteGraph.map_symm, Equiv.symm_apply_apply] at h', isSimple_map_imp eS eT⟩

/-- A cell `c : S × T` is *occupied* in `G` if `c ∈ G.edges1` or `c` belongs to some $2$-edge. -/
def AugmentedBipartiteGraph.IsOccupied (G : AugmentedBipartiteGraph S T) (c : S × T) : Prop :=
  c ∈ G.edges1 ∨ ∃ e ∈ G.edges2, c ∈ e.1

/-- Definitional unfolding of `AugmentedBipartiteGraph.IsOccupied`. -/
theorem AugmentedBipartiteGraph.isOccupied_def (G : AugmentedBipartiteGraph S T) (c : S × T) :
    G.IsOccupied c = (c ∈ G.edges1 ∨ ∃ e ∈ G.edges2, c ∈ e.1) := rfl

/-- Logical characterization of `AugmentedBipartiteGraph.IsOccupied`. -/
@[grind =] theorem AugmentedBipartiteGraph.isOccupied_iff {G : AugmentedBipartiteGraph S T}
    {c : S × T} : G.IsOccupied c ↔ c ∈ G.edges1 ∨ ∃ e ∈ G.edges2, c ∈ e.1 := Iff.rfl

/-- Decidable cell occupancy when `S` and `T` have decidable equality. -/
instance AugmentedBipartiteGraph.instDecidablePredIsOccupied [DecidableEq S] [DecidableEq T]
    (G : AugmentedBipartiteGraph S T) : DecidablePred G.IsOccupied := fun c ↦
  inferInstanceAs (Decidable (c ∈ G.edges1 ∨ ∃ e ∈ G.edges2, c ∈ e.1))

@[simp, grind =] theorem AugmentedBipartiteGraph.isOccupied_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) (c : S × T) :
    (AugmentedBipartiteGraph.map eS eT G).IsOccupied (Prod.map eS eT c) ↔ G.IsOccupied c := by
  change (AugmentedBipartiteGraph.map eS eT G).IsOccupied (Equiv.prodCongr eS eT c) ↔ G.IsOccupied c
  rw [AugmentedBipartiteGraph.IsOccupied, AugmentedBipartiteGraph.IsOccupied,
    AugmentedBipartiteGraph.edges1_map, AugmentedBipartiteGraph.edges2_map,
    Finset.mem_map_equiv, Equiv.symm_apply_apply]
  refine or_congr Iff.rfl ⟨fun ⟨e', he', hc⟩ ↦ ?_, fun ⟨e, he, hc⟩ ↦ ?_⟩
  · rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
    rcases Sym2.mem_map.mp hc with ⟨d, hd, heq⟩
    exact ⟨e, he, (Equiv.prodCongr eS eT).injective heq ▸ hd⟩
  · exact ⟨TwoEdge.map eS eT e, Finset.mem_map.mpr ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨c, hc, rfl⟩⟩

@[simp, grind =] theorem AugmentedBipartiteGraph.isOccupied_map_mk {S T S' T' : Type*}
    (eS : S ≃ S') (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) (i : S) (j : T) :
    (AugmentedBipartiteGraph.map eS eT G).IsOccupied (eS i, eT j) ↔ G.IsOccupied (i, j) :=
  G.isOccupied_map eS eT (i, j)

/-- Condition 1 for a generalized $C_4$-cycle: `G.edges1` is not rectangle-free. -/
def AugmentedBipartiteGraph.HasCond1 (G : AugmentedBipartiteGraph S T) : Prop :=
  ¬ G.edges1.IsRectFree

/-- Definitional unfolding of `AugmentedBipartiteGraph.HasCond1`. -/
theorem AugmentedBipartiteGraph.hasCond1_def (G : AugmentedBipartiteGraph S T) :
    G.HasCond1 = ¬ G.edges1.IsRectFree := rfl

/-- Explicit rectangle witness characterization of `HasCond1`. -/
theorem AugmentedBipartiteGraph.hasCond1_iff_exists (G : AugmentedBipartiteGraph S T) :
    G.HasCond1 ↔ ∃ (i₁ i₂ : S) (j₁ j₂ : T), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      (i₁, j₁) ∈ G.edges1 ∧ (i₁, j₂) ∈ G.edges1 ∧ (i₂, j₁) ∈ G.edges1 ∧ (i₂, j₂) ∈ G.edges1 := by
  simp only [AugmentedBipartiteGraph.HasCond1, Finset.isRectFree_iff]; push Not; rfl

/-- On finite parts, `G.HasCond1` holds iff `G.edges1.bipartiteGraph Finset.univ Finset.univ` is
not $K_{2, 2}$-free. -/
theorem AugmentedBipartiteGraph.hasCond1_iff_not_free_completeBipartiteGraph_two_two
    [Fintype S] [Fintype T] (G : AugmentedBipartiteGraph S T) :
    G.HasCond1 ↔ ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).Free
      (G.edges1.bipartiteGraph Finset.univ Finset.univ) := by
  have hsub : G.edges1 ⊆ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset T) :=
    fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  rw [AugmentedBipartiteGraph.HasCond1,
    ← Finset.free_completeBipartiteGraph_two_two_bipartiteGraph_iff hsub]

private def k22IsoCycleGraphFour : completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4 where
  toFun | .inl 0 => 0 | .inl 1 => 2 | .inr 0 => 1 | .inr 1 => 3
  invFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  left_inv | .inl 0 => rfl | .inl 1 => rfl | .inr 0 => rfl | .inr 1 => rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;> rw [completeBipartiteGraph_adj, cycleGraph_adj] <;> decide

/-- On finite parts, `G.HasCond1` holds iff `G.edges1.bipartiteGraph Finset.univ Finset.univ` is
not $C_4$-free. -/
theorem AugmentedBipartiteGraph.hasCond1_iff_not_free_cycleGraph_four
    [Fintype S] [Fintype T] (G : AugmentedBipartiteGraph S T) :
    G.HasCond1 ↔ ¬ (cycleGraph 4).Free (G.edges1.bipartiteGraph Finset.univ Finset.univ) := by
  rw [G.hasCond1_iff_not_free_completeBipartiteGraph_two_two,
    free_congr k22IsoCycleGraphFour Iso.refl]

/-- Condition 2 for a generalized $C_4$-cycle: there exists a nondegenerate $2$-edge
`s((i, j), (k, l))` in `G.edges2` whose opposite cells `(i, l)` and `(k, j)` are both occupied. -/
def AugmentedBipartiteGraph.HasCond2 (G : AugmentedBipartiteGraph S T) : Prop :=
  ∃ e ∈ G.edges2, ∃ (i k : S) (j l : T),
    e.1 = s((i, j), (k, l)) ∧ i ≠ k ∧ j ≠ l ∧ G.IsOccupied (i, l) ∧ G.IsOccupied (k, j)

/-- Definitional unfolding of `AugmentedBipartiteGraph.HasCond2`. -/
theorem AugmentedBipartiteGraph.hasCond2_def (G : AugmentedBipartiteGraph S T) :
    G.HasCond2 = (∃ e ∈ G.edges2, ∃ (i k : S) (j l : T),
      e.1 = s((i, j), (k, l)) ∧ i ≠ k ∧ j ≠ l ∧ G.IsOccupied (i, l) ∧ G.IsOccupied (k, j)) := rfl

/-- Condition 3 for a generalized $C_4$-cycle: there exist `s((i, j), (p, q)) ∈ G.edges2` and
`(k, l)` with `k ∉ {i, p}` and `l ∉ {j, q}` such that all five cells `(k, l), (k, j), (k, q),
(i, l), (p, l)` are occupied (and pairwise distinct when the $2$-edge is nondegenerate). -/
def AugmentedBipartiteGraph.HasCond3 (G : AugmentedBipartiteGraph S T) : Prop :=
  ∃ e ∈ G.edges2, ∃ (i p k : S) (j q l : T),
    e.1 = s((i, j), (p, q)) ∧ k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
      G.IsOccupied (k, l) ∧ G.IsOccupied (k, j) ∧ G.IsOccupied (k, q) ∧
      G.IsOccupied (i, l) ∧ G.IsOccupied (p, l) ∧
      (i ≠ p ∧ j ≠ q → [(k, l), (k, j), (k, q), (i, l), (p, l)].Nodup)

/-- Definitional unfolding of `AugmentedBipartiteGraph.HasCond3`. -/
theorem AugmentedBipartiteGraph.hasCond3_def (G : AugmentedBipartiteGraph S T) :
    G.HasCond3 = (∃ e ∈ G.edges2, ∃ (i p k : S) (j q l : T),
      e.1 = s((i, j), (p, q)) ∧ k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
        G.IsOccupied (k, l) ∧ G.IsOccupied (k, j) ∧ G.IsOccupied (k, q) ∧
        G.IsOccupied (i, l) ∧ G.IsOccupied (p, l) ∧
        (i ≠ p ∧ j ≠ q → [(k, l), (k, j), (k, q), (i, l), (p, l)].Nodup)) := rfl

/-- Characterization of `HasCond3` dropping the redundant `Nodup` clause. -/
theorem AugmentedBipartiteGraph.hasCond3_iff (G : AugmentedBipartiteGraph S T) :
    G.HasCond3 ↔ ∃ e ∈ G.edges2, ∃ (i p k : S) (j q l : T),
      e.1 = s((i, j), (p, q)) ∧ k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
        G.IsOccupied (k, l) ∧ G.IsOccupied (k, j) ∧ G.IsOccupied (k, q) ∧
        G.IsOccupied (i, l) ∧ G.IsOccupied (p, l) :=
  ⟨fun ⟨e, he, i, p, k, j, q, l, h1, h2, h3, h4, h5, o1, o2, o3, o4, o5, _⟩ ↦
      ⟨e, he, i, p, k, j, q, l, h1, h2, h3, h4, h5, o1, o2, o3, o4, o5⟩,
    fun ⟨e, he, i, p, k, j, q, l, h1, h2, h3, h4, h5, o1, o2, o3, o4, o5⟩ ↦
      ⟨e, he, i, p, k, j, q, l, h1, h2, h3, h4, h5, o1, o2, o3, o4, o5,
        fun ⟨hip, hjq⟩ ↦ by simp [List.nodup_cons, h2, h3, h4, h5, hip, hjq]⟩⟩

/-- `G` contains a *generalized $C_4$-cycle* if `HasCond1`, `HasCond2`, or `HasCond3` holds. -/
def AugmentedBipartiteGraph.HasGenC4 (G : AugmentedBipartiteGraph S T) : Prop :=
  G.HasCond1 ∨ G.HasCond2 ∨ G.HasCond3

/-- Definitional unfolding of `AugmentedBipartiteGraph.HasGenC4`. -/
theorem AugmentedBipartiteGraph.hasGenC4_def (G : AugmentedBipartiteGraph S T) :
    G.HasGenC4 = (G.HasCond1 ∨ G.HasCond2 ∨ G.HasCond3) := rfl

/-- Logical characterization of `AugmentedBipartiteGraph.HasGenC4`. -/
@[grind =] theorem AugmentedBipartiteGraph.hasGenC4_iff {G : AugmentedBipartiteGraph S T} :
    G.HasGenC4 ↔ G.HasCond1 ∨ G.HasCond2 ∨ G.HasCond3 := Iff.rfl

private lemma hasCond1_map_imp (eS : S ≃ S') (eT : T ≃ T')
    {G : AugmentedBipartiteGraph S T} (h : G.HasCond1) :
    (AugmentedBipartiteGraph.map eS eT G).HasCond1 := by
  rw [AugmentedBipartiteGraph.hasCond1_iff_exists] at h ⊢
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩ := h
  refine ⟨eS i₁, eS i₂, eT j₁, eT j₂, eS.injective.ne hi, eT.injective.ne hj, ?_, ?_, ?_, ?_⟩
  all_goals simpa [Finset.mem_map_equiv]

@[simp, grind =] theorem AugmentedBipartiteGraph.hasCond1_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).HasCond1 ↔ G.HasCond1 :=
  ⟨fun h ↦ by
    have h' := hasCond1_map_imp eS.symm eT.symm h
    rwa [← AugmentedBipartiteGraph.map_symm, Equiv.symm_apply_apply] at h', hasCond1_map_imp eS eT⟩

private lemma hasCond2_map_imp (eS : S ≃ S') (eT : T ≃ T')
    {G : AugmentedBipartiteGraph S T} (h : G.HasCond2) :
    (AugmentedBipartiteGraph.map eS eT G).HasCond2 := by
  obtain ⟨e, he, i, k, j, l, heq, hik, hjl, ho1, ho2⟩ := h
  refine ⟨TwoEdge.map eS eT e, Finset.mem_map.mpr ⟨e, he, rfl⟩, eS i, eS k, eT j, eT l,
    by rw [TwoEdge.coe_map_apply, heq]; rfl, eS.injective.ne hik, eT.injective.ne hjl,
    (G.isOccupied_map eS eT (i, l)).mpr ho1, (G.isOccupied_map eS eT (k, j)).mpr ho2⟩

@[simp, grind =] theorem AugmentedBipartiteGraph.hasCond2_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).HasCond2 ↔ G.HasCond2 :=
  ⟨fun h ↦ by
    have h' := hasCond2_map_imp eS.symm eT.symm h
    rwa [← AugmentedBipartiteGraph.map_symm, Equiv.symm_apply_apply] at h', hasCond2_map_imp eS eT⟩

private lemma hasCond3_map_imp (eS : S ≃ S') (eT : T ≃ T')
    {G : AugmentedBipartiteGraph S T} (h : G.HasCond3) :
    (AugmentedBipartiteGraph.map eS eT G).HasCond3 := by
  rw [AugmentedBipartiteGraph.hasCond3_iff] at h ⊢
  obtain ⟨e, he, i, p, k, j, q, l, heq, hki, hkp, hlj, hlq, o1, o2, o3, o4, o5⟩ := h
  exact ⟨TwoEdge.map eS eT e, Finset.mem_map.mpr ⟨e, he, rfl⟩,
    eS i, eS p, eS k, eT j, eT q, eT l, by rw [TwoEdge.coe_map_apply, heq]; rfl,
    eS.injective.ne hki, eS.injective.ne hkp, eT.injective.ne hlj, eT.injective.ne hlq,
    (G.isOccupied_map eS eT (k, l)).mpr o1, (G.isOccupied_map eS eT (k, j)).mpr o2,
    (G.isOccupied_map eS eT (k, q)).mpr o3, (G.isOccupied_map eS eT (i, l)).mpr o4,
    (G.isOccupied_map eS eT (p, l)).mpr o5⟩

@[simp, grind =] theorem AugmentedBipartiteGraph.hasCond3_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).HasCond3 ↔ G.HasCond3 :=
  ⟨fun h ↦ by
    have h' := hasCond3_map_imp eS.symm eT.symm h
    rwa [← AugmentedBipartiteGraph.map_symm, Equiv.symm_apply_apply] at h', hasCond3_map_imp eS eT⟩

@[simp, grind =] theorem AugmentedBipartiteGraph.hasGenC4_map {S T S' T' : Type*} (eS : S ≃ S')
    (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).HasGenC4 ↔ G.HasGenC4 := by
  simp [AugmentedBipartiteGraph.HasGenC4]

/-- Weaker Condition 2: there exists a nondegenerate $2$-edge `s((i, j), (k, l))` in `G.edges2`
whose complementary $2$-edge `s((i, l), (k, j))` also belongs to `G.edges2`. -/
def AugmentedBipartiteGraph.HasWeakCond2 (G : AugmentedBipartiteGraph S T) : Prop :=
  ∃ e ∈ G.edges2, ∃ (i k : S) (j l : T),
    e.1 = s((i, j), (k, l)) ∧ i ≠ k ∧ j ≠ l ∧ ∃ e' ∈ G.edges2, e'.1 = s((i, l), (k, j))

/-- Definitional unfolding of `AugmentedBipartiteGraph.HasWeakCond2`. -/
theorem AugmentedBipartiteGraph.hasWeakCond2_def (G : AugmentedBipartiteGraph S T) :
    G.HasWeakCond2 = (∃ e ∈ G.edges2, ∃ (i k : S) (j l : T),
      e.1 = s((i, j), (k, l)) ∧ i ≠ k ∧ j ≠ l ∧
        ∃ e' ∈ G.edges2, e'.1 = s((i, l), (k, j))) := rfl

/-- Generalized $C_4$-cycle condition with `HasCond2` replaced by `HasWeakCond2`. -/
def AugmentedBipartiteGraph.HasWeakGenC4 (G : AugmentedBipartiteGraph S T) : Prop :=
  G.HasCond1 ∨ G.HasWeakCond2 ∨ G.HasCond3

/-- Definitional unfolding of `AugmentedBipartiteGraph.HasWeakGenC4`. -/
theorem AugmentedBipartiteGraph.hasWeakGenC4_def (G : AugmentedBipartiteGraph S T) :
    G.HasWeakGenC4 = (G.HasCond1 ∨ G.HasWeakCond2 ∨ G.HasCond3) := rfl

/-- `HasWeakCond2` implies `HasCond2`, since the complementary $2$-edge occupies both opposite
cells. -/
theorem AugmentedBipartiteGraph.HasWeakCond2.hasCond2 {G : AugmentedBipartiteGraph S T}
    (h : G.HasWeakCond2) : G.HasCond2 := by
  obtain ⟨e, he, i, k, j, l, heq, hik, hjl, e', he', heq'⟩ := h
  exact ⟨e, he, i, k, j, l, heq, hik, hjl,
    Or.inr ⟨e', he', heq' ▸ Sym2.mem_mk_left _ _⟩, Or.inr ⟨e', he', heq' ▸ Sym2.mem_mk_right _ _⟩⟩

/-- `HasWeakGenC4` implies `HasGenC4`. -/
theorem AugmentedBipartiteGraph.HasWeakGenC4.hasGenC4 {G : AugmentedBipartiteGraph S T}
    (h : G.HasWeakGenC4) : G.HasGenC4 :=
  h.imp id (fun h' ↦ h'.imp AugmentedBipartiteGraph.HasWeakCond2.hasCond2 id)

/-- An augmented bipartite graph `G` on finite parts `S` and `T` is *limited* if `G.edges1` is
rectangle-free of cardinality `zarankiewicz (Fintype.card S) (Fintype.card T) 2 2` and `G` is
simple. -/
def AugmentedBipartiteGraph.IsLimited [Fintype S] [Fintype T]
    (G : AugmentedBipartiteGraph S T) : Prop :=
  G.edges1.IsRectFree ∧
    #G.edges1 = zarankiewicz (Fintype.card S) (Fintype.card T) 2 2 ∧ G.IsSimple

/-- Definitional unfolding of `AugmentedBipartiteGraph.IsLimited`. -/
theorem AugmentedBipartiteGraph.isLimited_def [Fintype S] [Fintype T]
    (G : AugmentedBipartiteGraph S T) :
    G.IsLimited = (G.edges1.IsRectFree ∧
      #G.edges1 = zarankiewicz (Fintype.card S) (Fintype.card T) 2 2 ∧ G.IsSimple) := rfl

/-- An augmented bipartite graph `G` is *admissible limited* if it is limited and contains no
generalized $C_4$-cycle. -/
def AugmentedBipartiteGraph.IsAdmissibleLimited [Fintype S] [Fintype T]
    (G : AugmentedBipartiteGraph S T) : Prop := G.IsLimited ∧ ¬ G.HasGenC4

/-- Definitional unfolding of `AugmentedBipartiteGraph.IsAdmissibleLimited`. -/
theorem AugmentedBipartiteGraph.isAdmissibleLimited_def [Fintype S] [Fintype T]
    (G : AugmentedBipartiteGraph S T) :
    G.IsAdmissibleLimited = (G.IsLimited ∧ ¬ G.HasGenC4) := rfl

@[simp, grind =] theorem AugmentedBipartiteGraph.isLimited_map {S T S' T' : Type*}
    [Fintype S] [Fintype T] [Fintype S'] [Fintype T']
    (eS : S ≃ S') (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).IsLimited ↔ G.IsLimited := by
  have hrect : (AugmentedBipartiteGraph.map eS eT G).edges1.IsRectFree ↔ G.edges1.IsRectFree :=
    not_iff_not.mp (G.hasCond1_map eS eT)
  rw [AugmentedBipartiteGraph.isLimited_def, AugmentedBipartiteGraph.isLimited_def, hrect]
  simp [Fintype.card_congr eS, Fintype.card_congr eT]

@[simp, grind =] theorem AugmentedBipartiteGraph.isAdmissibleLimited_map {S T S' T' : Type*}
    [Fintype S] [Fintype T] [Fintype S'] [Fintype T']
    (eS : S ≃ S') (eT : T ≃ T') (G : AugmentedBipartiteGraph S T) :
    (AugmentedBipartiteGraph.map eS eT G).IsAdmissibleLimited ↔ G.IsAdmissibleLimited := by
  simp [AugmentedBipartiteGraph.IsAdmissibleLimited]

end AugmentedBipartiteGraph

end Papers.arxiv_2609_07227
