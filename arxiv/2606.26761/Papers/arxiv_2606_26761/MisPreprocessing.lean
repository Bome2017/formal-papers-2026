module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "Maximum Forest Number of
   General Bipartite Graphs: Structural and Complexity Results", arXiv:2606.26761 (v1),
   https://arxiv.org/abs/2606.26761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Preprocessing for Maximum Independent Set

Formalizes the uniform polynomial-time preprocessing transformation
`Papers.arxiv_2606_26761.normalizeIndependentSet` on `Computability.IndependentSetInstance`
used in the $\mathrm{NP}$-hardness reduction of Daniel Iľkovič, *Maximum Forest Number of General
Bipartite Graphs: Structural and Complexity Results* (`arXiv:2606.26761v1`), proving under standard
Lean axioms that every Independent Set instance `(⟨v₀, G₀⟩, K₀)` can be mapped in polynomial
time to an equivalent instance `(⟨v', G'⟩, K')` having no isolated vertices
(`G'.HasNoIsolatedVertices`), `3 ≤ v'`, `1 ≤ e'`, and `3 ≤ K'`.

Given `I = (⟨v₀, G₀⟩, K₀)`, the preprocessed graph `G'` on `Fin (3 * v₀ + 6)` retains `G₀` on
`0 .. v₀ - 1`, attaches a gadget edge `{v₀ + 2 * u, v₀ + 2 * u + 1}` for each `u < v₀` (promoted
to a triangle `{u, v₀ + 2 * u, v₀ + 2 * u + 1}` whenever `u` is isolated in `G₀`), and appends
three disjoint padding edges `{3 * v₀ + 2 * t, 3 * v₀ + 2 * t + 1}` (`t ∈ {0, 1, 2}`), shifting
the target to `K' = K₀ + nonIsoCount I.1 + 3`.

## Main declarations

- **Non-isolated vertex count**: `Papers.arxiv_2606_26761.nonIsoCount`,
  `Papers.arxiv_2606_26761.nonIsoCount_def`,
  `Papers.arxiv_2606_26761.nonIsoCount_le_numVertices`.
- **Preprocessing construction & structural regularity**:
  `Papers.arxiv_2606_26761.normalizeIndependentSet`,
  `Papers.arxiv_2606_26761.normalizeIndependentSet_def`,
  `Papers.arxiv_2606_26761.normalizeIndependentSet_numVertices`,
  `Papers.arxiv_2606_26761.normalizeIndependentSet_target`,
  `Papers.arxiv_2606_26761.normalizeIndependentSet_adj_iff`,
  `Papers.arxiv_2606_26761.hasNoIsolatedVertices_normalizeIndependentSet`,
  `Papers.arxiv_2606_26761.three_le_numVertices_normalizeIndependentSet`,
  `Papers.arxiv_2606_26761.card_upperTriangularEdges_normalizeIndependentSet`,
  `Papers.arxiv_2606_26761.one_le_card_upperTriangularEdges_normalizeIndependentSet`,
  `Papers.arxiv_2606_26761.one_le_card_edgeFinset_normalizeIndependentSet`,
  `Papers.arxiv_2606_26761.three_le_target_normalizeIndependentSet`.
- **Language equivalence & polynomial-time computability**:
  `Papers.arxiv_2606_26761.normalizeIndependentSet_mem_iff`,
  `Papers.arxiv_2606_26761.computableInPolyTime_nonIsoCount`,
  `Papers.arxiv_2606_26761.computableInPolyTime_normalizeIndependentSet`,
  `Papers.arxiv_2606_26761.polyTimeManyOneReducible_normalizeIndependentSet`,
  `Papers.arxiv_2606_26761.normalizeIndependentSet_yesWitness_mem`,
  `Papers.arxiv_2606_26761.normalizeIndependentSet_noWitness_not_mem`.

## Source correspondence

- `main2.tex`, Section 3, second theorem proof (lines 195–196,
  opening paragraph of the $\mathrm{NP}$-hardness reduction from Maximum Independent Set: without
  loss of generality `G` has no isolated vertices, `|V| ≥ 3`, `|E| ≥ 1`, and `K ≥ 3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_26761

open Computability

/-! ### Section 1: Non-Isolated Vertex Count and Upper-Triangular Ordered Edge Count -/

/-- Number of non-isolated vertices of `G : SimpleGraph.FinGraph`, i.e., vertices `u : Fin G.1`
having at least one neighbor in `G.2`. -/
noncomputable def nonIsoCount (G : SimpleGraph.FinGraph) : ℕ :=
  let _ := Classical.decPred fun u : Fin G.1 ↦ ∃ w : Fin G.1, G.2.Adj u w
  ((Finset.univ : Finset (Fin G.1)).filter fun u ↦ ∃ w, G.2.Adj u w).card

lemma nonIsoCount_def (G : SimpleGraph.FinGraph) :
    nonIsoCount G =
      (let _ := Classical.decPred fun u : Fin G.1 ↦ ∃ w : Fin G.1, G.2.Adj u w
       ((Finset.univ : Finset (Fin G.1)).filter fun u ↦ ∃ w, G.2.Adj u w).card) :=
  rfl

/-- `nonIsoCount G` never exceeds the total vertex count `G.1`. -/
theorem nonIsoCount_le_numVertices (G : SimpleGraph.FinGraph) : nonIsoCount G ≤ G.1 := by
  rw [nonIsoCount_def]
  let _ := Classical.decPred fun u : Fin G.1 ↦ ∃ w : Fin G.1, G.2.Adj u w
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

private lemma card_upperTriangularEdges_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2).card =
      G.edgeFinset.card := by
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2.1
    have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2.1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)).elim
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩

/-! ### Section 2: Preprocessing Construction and Structural Regularity -/

/-- Uniform preprocessing transformation mapping any `I = (⟨v₀, G₀⟩, K₀) : IndependentSetInstance`
to an equivalent instance `(⟨3 * v₀ + 6, G'⟩, K₀ + nonIsoCount I.1 + 3)` satisfying
`G'.HasNoIsolatedVertices`, `3 ≤ v'`, `1 ≤ e'`, and `3 ≤ K'`. -/
noncomputable def normalizeIndependentSet (I : IndependentSetInstance) : IndependentSetInstance :=
  let v₀ := I.1.1
  let G₀ := I.1.2
  (⟨3 * v₀ + 6,
    { Adj := fun x y ↦
        x ≠ y ∧
        ((∃ (hx : x.1 < v₀) (hy : y.1 < v₀), G₀.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
         (v₀ ≤ x.1 ∧ x.1 < 3 * v₀ ∧ v₀ ≤ y.1 ∧ y.1 < 3 * v₀ ∧
           (x.1 - v₀) / 2 = (y.1 - v₀) / 2) ∨
         (∃ hx : x.1 < v₀, (¬ ∃ w : Fin v₀, G₀.Adj ⟨x.1, hx⟩ w) ∧
           v₀ ≤ y.1 ∧ y.1 < 3 * v₀ ∧ (y.1 - v₀) / 2 = x.1) ∨
         (∃ hy : y.1 < v₀, (¬ ∃ w : Fin v₀, G₀.Adj ⟨y.1, hy⟩ w) ∧
           v₀ ≤ x.1 ∧ x.1 < 3 * v₀ ∧ (x.1 - v₀) / 2 = y.1) ∨
         (3 * v₀ ≤ x.1 ∧ 3 * v₀ ≤ y.1 ∧ (x.1 - 3 * v₀) / 2 = (y.1 - 3 * v₀) / 2))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
        rcases h with ⟨hx, hy, hadj⟩ | ⟨hx1, hx2, hy1, hy2, hdiv⟩ | hxy | hyx | ⟨hx3, hy3, hdiv3⟩
        · exact Or.inl ⟨hy, hx, hadj.symm⟩
        · exact Or.inr (Or.inl ⟨hy1, hy2, hx1, hx2, hdiv.symm⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hxy)))
        · exact Or.inr (Or.inr (Or.inl hyx))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hy3, hx3, hdiv3.symm⟩)))⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩,
   I.2 + nonIsoCount I.1 + 3)

lemma normalizeIndependentSet_def (I : IndependentSetInstance) :
    normalizeIndependentSet I =
      (let v₀ := I.1.1
       let G₀ := I.1.2
       (⟨3 * v₀ + 6,
         { Adj := fun x y ↦
             x ≠ y ∧
             ((∃ (hx : x.1 < v₀) (hy : y.1 < v₀), G₀.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
              (v₀ ≤ x.1 ∧ x.1 < 3 * v₀ ∧ v₀ ≤ y.1 ∧ y.1 < 3 * v₀ ∧
                (x.1 - v₀) / 2 = (y.1 - v₀) / 2) ∨
              (∃ hx : x.1 < v₀, (¬ ∃ w : Fin v₀, G₀.Adj ⟨x.1, hx⟩ w) ∧
                v₀ ≤ y.1 ∧ y.1 < 3 * v₀ ∧ (y.1 - v₀) / 2 = x.1) ∨
              (∃ hy : y.1 < v₀, (¬ ∃ w : Fin v₀, G₀.Adj ⟨y.1, hy⟩ w) ∧
                v₀ ≤ x.1 ∧ x.1 < 3 * v₀ ∧ (x.1 - v₀) / 2 = y.1) ∨
              (3 * v₀ ≤ x.1 ∧ 3 * v₀ ≤ y.1 ∧ (x.1 - 3 * v₀) / 2 = (y.1 - 3 * v₀) / 2))
           symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
             rcases h with ⟨hx, hy, hadj⟩ | ⟨hx1, hx2, hy1, hy2, hdiv⟩ | hxy | hyx |
               ⟨hx3, hy3, hdiv3⟩
             · exact Or.inl ⟨hy, hx, hadj.symm⟩
             · exact Or.inr (Or.inl ⟨hy1, hy2, hx1, hx2, hdiv.symm⟩)
             · exact Or.inr (Or.inr (Or.inr (Or.inl hxy)))
             · exact Or.inr (Or.inr (Or.inl hyx))
             · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hy3, hx3, hdiv3.symm⟩)))⟩⟩
           loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩,
        I.2 + nonIsoCount I.1 + 3)) :=
  rfl

@[simp, grind =]
lemma normalizeIndependentSet_numVertices (I : IndependentSetInstance) :
    (normalizeIndependentSet I).1.1 = 3 * I.1.1 + 6 :=
  rfl

@[simp, grind =]
lemma normalizeIndependentSet_target (I : IndependentSetInstance) :
    (normalizeIndependentSet I).2 = I.2 + nonIsoCount I.1 + 3 :=
  rfl

@[simp, grind =]
lemma normalizeIndependentSet_adj_iff (I : IndependentSetInstance)
    (x y : Fin (normalizeIndependentSet I).1.1) :
    (normalizeIndependentSet I).1.2.Adj x y ↔
      x ≠ y ∧
      ((∃ (hx : x.1 < I.1.1) (hy : y.1 < I.1.1), I.1.2.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
       (I.1.1 ≤ x.1 ∧ x.1 < 3 * I.1.1 ∧ I.1.1 ≤ y.1 ∧ y.1 < 3 * I.1.1 ∧
         (x.1 - I.1.1) / 2 = (y.1 - I.1.1) / 2) ∨
       (∃ hx : x.1 < I.1.1, (¬ ∃ w : Fin I.1.1, I.1.2.Adj ⟨x.1, hx⟩ w) ∧
         I.1.1 ≤ y.1 ∧ y.1 < 3 * I.1.1 ∧ (y.1 - I.1.1) / 2 = x.1) ∨
       (∃ hy : y.1 < I.1.1, (¬ ∃ w : Fin I.1.1, I.1.2.Adj ⟨y.1, hy⟩ w) ∧
         I.1.1 ≤ x.1 ∧ x.1 < 3 * I.1.1 ∧ (x.1 - I.1.1) / 2 = y.1) ∨
       (3 * I.1.1 ≤ x.1 ∧ 3 * I.1.1 ≤ y.1 ∧ (x.1 - 3 * I.1.1) / 2 = (y.1 - 3 * I.1.1) / 2)) :=
  Iff.rfl

/-- Every vertex in `(normalizeIndependentSet I).1.2` has at least one neighbor. -/
theorem hasNoIsolatedVertices_normalizeIndependentSet (I : IndependentSetInstance) :
    (normalizeIndependentSet I).1.2.HasNoIsolatedVertices := by
  rw [SimpleGraph.hasNoIsolatedVertices_iff]
  have hN : (normalizeIndependentSet I).1.1 = 3 * I.1.1 + 6 := rfl
  intro x
  have hx_bound : x.1 < 3 * I.1.1 + 6 := hN ▸ x.2
  by_cases hx0 : x.1 < I.1.1
  · by_cases hnbr : ∃ w : Fin I.1.1, I.1.2.Adj ⟨x.1, hx0⟩ w
    · obtain ⟨w, hadj⟩ := hnbr
      have hw_lt : w.1 < I.1.1 := w.2
      have hne_val : x.1 ≠ w.1 := fun h ↦ I.1.2.ne_of_adj hadj (Fin.ext h)
      refine ⟨⟨w.1, by omega⟩, (normalizeIndependentSet_adj_iff I _ _).mpr ⟨?_, ?_⟩⟩
      · exact fun h ↦ hne_val (congrArg Fin.val h)
      · exact Or.inl ⟨hx0, w.2, hadj⟩
    · refine ⟨⟨I.1.1 + 2 * x.1, by omega⟩,
        (normalizeIndependentSet_adj_iff I _ _).mpr ⟨?_, ?_⟩⟩
      · intro h
        have hv : x.1 = I.1.1 + 2 * x.1 := congrArg Fin.val h
        omega
      · exact Or.inr (Or.inr (Or.inl
          ⟨hx0, hnbr, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩))
  · by_cases hx1 : x.1 < 3 * I.1.1
    · let u := (x.1 - I.1.1) / 2
      let yval := if (x.1 - I.1.1) % 2 = 0 then I.1.1 + 2 * u + 1 else I.1.1 + 2 * u
      have hy_lt : yval < (normalizeIndependentSet I).1.1 := by
        rw [hN]; dsimp only [yval, u]; split_ifs <;> omega
      refine ⟨⟨yval, hy_lt⟩, (normalizeIndependentSet_adj_iff I _ _).mpr ⟨?_, ?_⟩⟩
      · intro h
        have hv := congrArg Fin.val h
        dsimp only [yval, u] at hv
        split_ifs at hv <;> omega
      · refine Or.inr (Or.inl ⟨by omega, hx1, ?_, ?_, ?_⟩)
        · dsimp only [yval, u]; split_ifs <;> omega
        · dsimp only [yval, u]; split_ifs <;> omega
        · dsimp only [yval, u]; split_ifs <;> omega
    · let t := (x.1 - 3 * I.1.1) / 2
      let yval := if (x.1 - 3 * I.1.1) % 2 = 0 then 3 * I.1.1 + 2 * t + 1 else 3 * I.1.1 + 2 * t
      have hy_lt : yval < (normalizeIndependentSet I).1.1 := by
        rw [hN]; dsimp only [yval, t]; split_ifs <;> omega
      refine ⟨⟨yval, hy_lt⟩, (normalizeIndependentSet_adj_iff I _ _).mpr ⟨?_, ?_⟩⟩
      · intro h
        have hv := congrArg Fin.val h
        dsimp only [yval, t] at hv
        split_ifs at hv <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_, ?_⟩)))
        · dsimp only [yval, t]; split_ifs <;> omega
        · dsimp only [yval, t]; split_ifs <;> omega

/-- The preprocessed graph `(normalizeIndependentSet I).1` has at least `3` vertices. -/
theorem three_le_numVertices_normalizeIndependentSet (I : IndependentSetInstance) :
    3 ≤ (normalizeIndependentSet I).1.1 := by
  rw [normalizeIndependentSet_numVertices]
  omega

/-- Equality between the strictly upper-triangular ordered edge count and `edgeFinset.card` on
`(normalizeIndependentSet I).1.2`. -/
theorem card_upperTriangularEdges_normalizeIndependentSet (I : IndependentSetInstance) :
    (let _ := Classical.decRel (normalizeIndependentSet I).1.2.Adj
     ((Finset.univ : Finset (Fin (normalizeIndependentSet I).1.1 ×
         Fin (normalizeIndependentSet I).1.1)).filter
       fun p ↦ p.1 < p.2 ∧ (normalizeIndependentSet I).1.2.Adj p.1 p.2).card) =
      (let _ := Classical.decRel (normalizeIndependentSet I).1.2.Adj
       (normalizeIndependentSet I).1.2.edgeFinset.card) := by
  let _ := Classical.decRel (normalizeIndependentSet I).1.2.Adj
  exact card_upperTriangularEdges_eq_card_edgeFinset (normalizeIndependentSet I).1.2

/-- The preprocessed graph `(normalizeIndependentSet I).1.2` contains at least one strictly
upper-triangular ordered edge `(u, v)` (`u < v`). -/
theorem one_le_card_upperTriangularEdges_normalizeIndependentSet (I : IndependentSetInstance) :
    1 ≤ (let _ := Classical.decRel (normalizeIndependentSet I).1.2.Adj
         ((Finset.univ : Finset (Fin (normalizeIndependentSet I).1.1 ×
             Fin (normalizeIndependentSet I).1.1)).filter
           fun p ↦ p.1 < p.2 ∧ (normalizeIndependentSet I).1.2.Adj p.1 p.2).card) := by
  let _ := Classical.decRel (normalizeIndependentSet I).1.2.Adj
  let u : Fin (normalizeIndependentSet I).1.1 :=
    ⟨3 * I.1.1, by rw [normalizeIndependentSet_numVertices]; omega⟩
  let v : Fin (normalizeIndependentSet I).1.1 :=
    ⟨3 * I.1.1 + 1, by rw [normalizeIndependentSet_numVertices]; omega⟩
  have huv_lt : u < v := by change 3 * I.1.1 < 3 * I.1.1 + 1; omega
  have huv_adj : (normalizeIndependentSet I).1.2.Adj u v := by
    rw [normalizeIndependentSet_adj_iff]
    refine ⟨ne_of_lt huv_lt, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    dsimp only [u, v]
    exact ⟨by omega, by omega, by omega⟩
  exact Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_lt, huv_adj⟩⟩

/-- The preprocessed graph `(normalizeIndependentSet I).1.2` contains at least one edge. -/
theorem one_le_card_edgeFinset_normalizeIndependentSet (I : IndependentSetInstance) :
    1 ≤ (let _ := Classical.decRel (normalizeIndependentSet I).1.2.Adj
         (normalizeIndependentSet I).1.2.edgeFinset.card) := by
  rw [← card_upperTriangularEdges_normalizeIndependentSet]
  exact one_le_card_upperTriangularEdges_normalizeIndependentSet I

/-- The preprocessed target `(normalizeIndependentSet I).2` is at least `3`. -/
theorem three_le_target_normalizeIndependentSet (I : IndependentSetInstance) :
    3 ≤ (normalizeIndependentSet I).2 := by
  rw [normalizeIndependentSet_target]
  omega

/-! ### Section 3: Exact Language Equivalence -/

private abbrev normOrigV (I : IndependentSetInstance) (u : Fin I.1.1) :
    Fin (normalizeIndependentSet I).1.1 :=
  ⟨u.1, by rw [normalizeIndependentSet_numVertices]; omega⟩

private abbrev normGadA (I : IndependentSetInstance) (u : Fin I.1.1) :
    Fin (normalizeIndependentSet I).1.1 :=
  ⟨I.1.1 + 2 * u.1, by rw [normalizeIndependentSet_numVertices]; omega⟩

private abbrev normGadB (I : IndependentSetInstance) (u : Fin I.1.1) :
    Fin (normalizeIndependentSet I).1.1 :=
  ⟨I.1.1 + 2 * u.1 + 1, by rw [normalizeIndependentSet_numVertices]; omega⟩

private abbrev normPadA (I : IndependentSetInstance) (t : Fin 3) :
    Fin (normalizeIndependentSet I).1.1 :=
  ⟨3 * I.1.1 + 2 * t.1, by rw [normalizeIndependentSet_numVertices]; omega⟩

private abbrev normPadB (I : IndependentSetInstance) (t : Fin 3) :
    Fin (normalizeIndependentSet I).1.1 :=
  ⟨3 * I.1.1 + 2 * t.1 + 1, by rw [normalizeIndependentSet_numVertices]; omega⟩

private lemma val_normOrigV (I : IndependentSetInstance) (u : Fin I.1.1) :
    (normOrigV I u).1 = u.1 := rfl

private lemma val_normGadA (I : IndependentSetInstance) (u : Fin I.1.1) :
    (normGadA I u).1 = I.1.1 + 2 * u.1 := rfl

private lemma val_normPadA (I : IndependentSetInstance) (t : Fin 3) :
    (normPadA I t).1 = 3 * I.1.1 + 2 * t.1 := rfl

private lemma val_normPadB (I : IndependentSetInstance) (t : Fin 3) :
    (normPadB I t).1 = 3 * I.1.1 + 2 * t.1 + 1 := rfl

private noncomputable def normNonIsoFinset (I : IndependentSetInstance) : Finset (Fin I.1.1) :=
  let _ := Classical.decPred fun u : Fin I.1.1 ↦ ∃ w, I.1.2.Adj u w
  Finset.univ.filter fun u ↦ ∃ w, I.1.2.Adj u w

private lemma card_normNonIsoFinset (I : IndependentSetInstance) :
    (normNonIsoFinset I).card = nonIsoCount I.1 := by
  rw [normNonIsoFinset, nonIsoCount_def]

private lemma normBlock_card_le (I : IndependentSetInstance)
    {S' : Finset (Fin (normalizeIndependentSet I).1.1)}
    (hS'_indep : (normalizeIndependentSet I).1.2.IsIndepSet
      (S' : Set (Fin (normalizeIndependentSet I).1.1)))
    (u : Fin I.1.1) :
    let _ := Classical.decPred fun u : Fin I.1.1 ↦ ∃ w, I.1.2.Adj u w
    (S' ∩ {normOrigV I u, normGadA I u, normGadB I u}).card ≤
      (if (if ∃ w, I.1.2.Adj u w then normOrigV I u ∈ S'
           else normOrigV I u ∈ S' ∨ normGadA I u ∈ S' ∨ normGadB I u ∈ S') then 1 else 0) +
        (if u ∈ normNonIsoFinset I then 1 else 0) := by
  classical
  have hu_lt : u.1 < I.1.1 := u.2
  have hgad_adj : (normalizeIndependentSet I).1.2.Adj (normGadA I u) (normGadB I u) := by
    rw [normalizeIndependentSet_adj_iff]
    refine ⟨fun h ↦ ?_, Or.inr (Or.inl ?_)⟩
    · have hv : (normGadA I u).1 = (normGadB I u).1 := congrArg Fin.val h
      dsimp only [normGadA, normGadB] at hv; omega
    · dsimp only [normGadA, normGadB]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  by_cases hnbr : ∃ w, I.1.2.Adj u w
  · have hu_nonIso : u ∈ normNonIsoFinset I := by
      simp [normNonIsoFinset, hnbr]
    have hpair_le : (S' ∩ {normGadA I u, normGadB I u}).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      by_contra hab
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · exact hab rfl
      · exact hS'_indep ha.1 hb.1 hab hgad_adj
      · exact hS'_indep ha.1 hb.1 hab hgad_adj.symm
      · exact hab rfl
    simp only [hnbr, ↓reduceIte, hu_nonIso]
    by_cases horig : normOrigV I u ∈ S'
    · simp only [horig, ↓reduceIte]
      have hsub : S' ∩ {normOrigV I u, normGadA I u, normGadB I u} ⊆
          insert (normOrigV I u) (S' ∩ {normGadA I u, normGadB I u}) := by
        intro z hz
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with ⟨hzS, rfl | hga | hgb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzS, Or.inl hga⟩
        · exact Or.inr ⟨hzS, Or.inr hgb⟩
      have hle_ins := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    · simp only [horig, ↓reduceIte, zero_add]
      have hsub : S' ∩ {normOrigV I u, normGadA I u, normGadB I u} ⊆
          S' ∩ {normGadA I u, normGadB I u} := by
        intro z hz
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with ⟨hzS, rfl | hga | hgb⟩
        · exact (horig hzS).elim
        · exact ⟨hzS, Or.inl hga⟩
        · exact ⟨hzS, Or.inr hgb⟩
      exact (Finset.card_le_card hsub).trans hpair_le
  · have hu_not_nonIso : u ∉ normNonIsoFinset I := by
      simp [normNonIsoFinset, hnbr]
    simp only [hnbr, ↓reduceIte, hu_not_nonIso, add_zero]
    have hoa : (normalizeIndependentSet I).1.2.Adj (normOrigV I u) (normGadA I u) := by
      rw [normalizeIndependentSet_adj_iff]
      refine ⟨fun h ↦ ?_, Or.inr (Or.inr (Or.inl ⟨u.2, hnbr, ?_, ?_, ?_⟩))⟩
      · have hv := congrArg Fin.val h; dsimp only [normOrigV, normGadA] at hv; omega
      · dsimp only [normGadA]; omega
      · dsimp only [normGadA]; omega
      · dsimp only [normOrigV, normGadA]; omega
    have hob : (normalizeIndependentSet I).1.2.Adj (normOrigV I u) (normGadB I u) := by
      rw [normalizeIndependentSet_adj_iff]
      refine ⟨fun h ↦ ?_, Or.inr (Or.inr (Or.inl ⟨u.2, hnbr, ?_, ?_, ?_⟩))⟩
      · have hv := congrArg Fin.val h; dsimp only [normOrigV, normGadB] at hv; omega
      · dsimp only [normGadB]; omega
      · dsimp only [normGadB]; omega
      · dsimp only [normOrigV, normGadB]; omega
    have htri_le : (S' ∩ {normOrigV I u, normGadA I u, normGadB I u}).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      by_contra hab
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl | rfl <;> rcases hb.2 with rfl | rfl | rfl
      · exact hab rfl
      · exact hS'_indep ha.1 hb.1 hab hoa
      · exact hS'_indep ha.1 hb.1 hab hob
      · exact hS'_indep ha.1 hb.1 hab hoa.symm
      · exact hab rfl
      · exact hS'_indep ha.1 hb.1 hab hgad_adj
      · exact hS'_indep ha.1 hb.1 hab hob.symm
      · exact hS'_indep ha.1 hb.1 hab hgad_adj.symm
      · exact hab rfl
    by_cases hmem : normOrigV I u ∈ S' ∨ normGadA I u ∈ S' ∨ normGadB I u ∈ S'
    · simp only [hmem, ↓reduceIte]; exact htri_le
    · simp only [hmem, ↓reduceIte]
      have hempty : S' ∩ {normOrigV I u, normGadA I u, normGadB I u} = ∅ := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro hz (rfl | rfl | rfl)
        · exact hmem (Or.inl hz)
        · exact hmem (Or.inr (Or.inl hz))
        · exact hmem (Or.inr (Or.inr hz))
      rw [hempty, Finset.card_empty]

private lemma mem_independentSetLanguage_of_normalize (I : IndependentSetInstance)
    (h : normalizeIndependentSet I ∈ independentSetLanguage) :
    I ∈ independentSetLanguage := by
  classical
  rw [mem_independentSetLanguage_iff_exists_isIndepSet_le] at h ⊢
  rcases h with ⟨S', hS'_indep, hS'_card⟩
  rw [normalizeIndependentSet_target] at hS'_card
  let S₀ : Finset (Fin I.1.1) := Finset.univ.filter fun u ↦
    if ∃ w, I.1.2.Adj u w then normOrigV I u ∈ S'
    else normOrigV I u ∈ S' ∨ normGadA I u ∈ S' ∨ normGadB I u ∈ S'
  have hS₀_indep : I.1.2.IsIndepSet (S₀ : Set (Fin I.1.1)) := by
    intro u hu v hv hne hadj
    have hu_nbr : ∃ w, I.1.2.Adj u w := ⟨v, hadj⟩
    have hv_nbr : ∃ w, I.1.2.Adj v w := ⟨u, hadj.symm⟩
    simp only [Finset.mem_coe, S₀, Finset.mem_filter, Finset.mem_univ, true_and, hu_nbr, hv_nbr,
      ↓reduceIte] at hu hv
    have horig_ne : normOrigV I u ≠ normOrigV I v := fun h ↦ by
      have hv_eq : (normOrigV I u).1 = (normOrigV I v).1 := congrArg Fin.val h
      exact hne (Fin.ext hv_eq)
    have horig_adj : (normalizeIndependentSet I).1.2.Adj (normOrigV I u) (normOrigV I v) :=
      (normalizeIndependentSet_adj_iff I _ _).mpr ⟨horig_ne, Or.inl ⟨u.2, v.2, hadj⟩⟩
    exact hS'_indep hu hv horig_ne horig_adj
  let block (u : Fin I.1.1) : Finset (Fin (normalizeIndependentSet I).1.1) :=
    {normOrigV I u, normGadA I u, normGadB I u}
  let padBlock (t : Fin 3) : Finset (Fin (normalizeIndependentSet I).1.1) :=
    {normPadA I t, normPadB I t}
  have hpad_le : ∀ t : Fin 3, (S' ∩ padBlock t).card ≤ 1 := fun t ↦ by
    have hadj_t : (normalizeIndependentSet I).1.2.Adj (normPadA I t) (normPadB I t) := by
      rw [normalizeIndependentSet_adj_iff]
      refine ⟨fun h ↦ ?_, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
      · have hv := congrArg Fin.val h; dsimp only [normPadA, normPadB] at hv; omega
      · dsimp only [normPadA, normPadB]; exact ⟨by omega, by omega, by omega⟩
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hab
    simp only [Finset.mem_inter, padBlock, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
    · exact hab rfl
    · exact hS'_indep ha.1 hb.1 hab hadj_t
    · exact hS'_indep ha.1 hb.1 hab hadj_t.symm
    · exact hab rfl
  let S_main := S'.filter fun x ↦ x.1 < 3 * I.1.1
  let S_pad := S'.filter fun x ↦ ¬ x.1 < 3 * I.1.1
  have hS'_split : S'.card = S_main.card + S_pad.card :=
    (Finset.card_filter_add_card_filter_not (fun x ↦ x.1 < 3 * I.1.1) (s := S')).symm
  have hmain_eq : S_main = Finset.univ.biUnion (fun u : Fin I.1.1 ↦ S' ∩ block u) := by
    ext x
    simp only [S_main, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_inter, block, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxS, hxlt⟩
      by_cases hx0 : x.1 < I.1.1
      · exact ⟨⟨x.1, hx0⟩, hxS, Or.inl (Fin.ext rfl)⟩
      · let u : Fin I.1.1 := ⟨(x.1 - I.1.1) / 2, by omega⟩
        by_cases hmod : (x.1 - I.1.1) % 2 = 0
        · exact ⟨u, hxS, Or.inr (Or.inl (Fin.ext (by dsimp only [normGadA, u] at *; omega)))⟩
        · exact ⟨u, hxS, Or.inr (Or.inr (Fin.ext (by dsimp only [normGadB, u] at *; omega)))⟩
    · rintro ⟨u, hxS, rfl | rfl | rfl⟩ <;>
        exact ⟨hxS, by have := u.2; dsimp only [normOrigV, normGadA, normGadB] at *; omega⟩
  have hmain_disj :
      ((Finset.univ : Finset (Fin I.1.1)) : Set (Fin I.1.1)).PairwiseDisjoint
        (fun u : Fin I.1.1 ↦ S' ∩ block u) := by
    intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have := u₁.2; have := u₂.2
    simp only [Finset.mem_inter, block, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁.2 with rfl | rfl | rfl <;> rcases hx₂.2 with heq | heq | heq <;>
      (have hv := congrArg Fin.val heq;
       dsimp only [normOrigV, normGadA, normGadB] at hv ⊢;
       exact Fin.ext (by omega))
  have hpad_eq : S_pad = Finset.univ.biUnion (fun t : Fin 3 ↦ S' ∩ padBlock t) := by
    ext x
    simp only [S_pad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_inter, padBlock, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxS, hxge⟩
      have hx_top : x.1 < 3 * I.1.1 + 6 := x.2
      let t : Fin 3 := ⟨(x.1 - 3 * I.1.1) / 2, by omega⟩
      by_cases hmod : (x.1 - 3 * I.1.1) % 2 = 0
      · exact ⟨t, hxS, Or.inl (Fin.ext (by dsimp only [normPadA, t] at *; omega))⟩
      · exact ⟨t, hxS, Or.inr (Fin.ext (by dsimp only [normPadB, t] at *; omega))⟩
    · rintro ⟨t, hxS, rfl | rfl⟩ <;>
        exact ⟨hxS, by dsimp only [normPadA, normPadB]; omega⟩
  have hpad_disj :
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        (fun t : Fin 3 ↦ S' ∩ padBlock t) := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    simp only [Finset.mem_inter, padBlock, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁.2 with rfl | rfl <;> rcases hx₂.2 with heq | heq <;>
      (have hv := congrArg Fin.val heq;
       dsimp only [normPadA, normPadB] at hv;
       exact Fin.ext (by omega))
  have hmain_card : S_main.card ≤ S₀.card + nonIsoCount I.1 := by
    rw [hmain_eq, Finset.card_biUnion hmain_disj, ← card_normNonIsoFinset I]
    calc ∑ u : Fin I.1.1, (S' ∩ block u).card
        ≤ ∑ u : Fin I.1.1, ((if u ∈ S₀ then 1 else 0) +
            (if u ∈ normNonIsoFinset I then 1 else 0)) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hb := normBlock_card_le I hS'_indep u
          dsimp only at hb
          refine hb.trans_eq ?_
          congr 2
          simp [S₀]
      _ = (∑ u : Fin I.1.1, if u ∈ S₀ then 1 else 0) +
            (∑ u : Fin I.1.1, if u ∈ normNonIsoFinset I then 1 else 0) :=
          Finset.sum_add_distrib
      _ = S₀.card + (normNonIsoFinset I).card := by simp
  have hpad_card : S_pad.card ≤ 3 := by
    rw [hpad_eq, Finset.card_biUnion hpad_disj]
    calc ∑ t : Fin 3, (S' ∩ padBlock t).card ≤ ∑ _t : Fin 3, 1 :=
          Finset.sum_le_sum fun t _ ↦ hpad_le t
      _ = 3 := by simp
  exact ⟨S₀, hS₀_indep, by omega⟩

private lemma normalize_mem_independentSetLanguage_of_mem (I : IndependentSetInstance)
    (h : I ∈ independentSetLanguage) :
    normalizeIndependentSet I ∈ independentSetLanguage := by
  classical
  rw [mem_independentSetLanguage_iff_exists_isIndepSet_le] at h ⊢
  rcases h with ⟨s₀, hs₀_indep, hs₀_card⟩
  let origEmb : Fin I.1.1 ↪ Fin (normalizeIndependentSet I).1.1 :=
    ⟨normOrigV I, fun u₁ u₂ h ↦ by
      have hv : (normOrigV I u₁).1 = (normOrigV I u₂).1 := congrArg Fin.val h
      exact Fin.ext hv⟩
  let gadEmb : Fin I.1.1 ↪ Fin (normalizeIndependentSet I).1.1 :=
    ⟨normGadA I, fun u₁ u₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only [normGadA] at hv; exact Fin.ext (by omega)⟩
  let padEmb : Fin 3 ↪ Fin (normalizeIndependentSet I).1.1 :=
    ⟨normPadA I, fun t₁ t₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only [normPadA] at hv; exact Fin.ext (by omega)⟩
  let origPart := s₀.map origEmb
  let gadPart := (normNonIsoFinset I).map gadEmb
  let padPart := (Finset.univ : Finset (Fin 3)).map padEmb
  have hdisj_og : Disjoint origPart gadPart := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨u₂, _, heq⟩ := Finset.mem_map.mp hx₂
    have hv := congrArg Fin.val heq; have hu₁ := u₁.2
    change I.1.1 + 2 * u₂.1 = u₁.1 at hv; omega
  have hdisj_op : Disjoint origPart padPart := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨t₂, _, heq⟩ := Finset.mem_map.mp hx₂
    have hv := congrArg Fin.val heq; have hu₁ := u₁.2
    change 3 * I.1.1 + 2 * t₂.1 = u₁.1 at hv; omega
  have hdisj_gp : Disjoint gadPart padPart := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨t₂, _, heq⟩ := Finset.mem_map.mp hx₂
    have hv := congrArg Fin.val heq; have hu₁ := u₁.2
    change 3 * I.1.1 + 2 * t₂.1 = I.1.1 + 2 * u₁.1 at hv; omega
  let S' := (origPart ∪ gadPart) ∪ padPart
  have hS'_card : (normalizeIndependentSet I).2 ≤ S'.card := by
    rw [normalizeIndependentSet_target]
    have hcard_eq : S'.card = s₀.card + nonIsoCount I.1 + 3 := by
      dsimp only [S', origPart, gadPart, padPart]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_op, hdisj_gp⟩),
        Finset.card_union_of_disjoint hdisj_og, Finset.card_map, Finset.card_map, Finset.card_map,
        card_normNonIsoFinset, Finset.card_univ, Fintype.card_fin]
    omega
  have hmem_range : ∀ x ∈ S',
      (∃ u ∈ s₀, x = normOrigV I u) ∨ (∃ u ∈ normNonIsoFinset I, x = normGadA I u) ∨
        (∃ t : Fin 3, x = normPadA I t) := by
    intro x hx
    simp only [S', origPart, gadPart, padPart, Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, true_and] at hx
    rcases hx with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨t, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
    · exact Or.inr (Or.inr ⟨t, rfl⟩)
  have hno_cross : ∀ x y : Fin (normalizeIndependentSet I).1.1,
      x ∈ S' → y ∈ S' → x ≠ y → (normalizeIndependentSet I).1.2.Adj x y →
        x.1 < I.1.1 ∧ y.1 < I.1.1 := by
    intro x y hx hy hne hadj
    rw [normalizeIndependentSet_adj_iff] at hadj
    rcases hmem_range x hx with ⟨u₁, _, rfl⟩ | ⟨u₁, hu₁, rfl⟩ | ⟨t₁, rfl⟩ <;>
      rcases hmem_range y hy with ⟨u₂, _, rfl⟩ | ⟨u₂, hu₂, rfl⟩ | ⟨t₂, rfl⟩
    · exact ⟨u₁.2, u₂.2⟩
    · have := u₁.2; have := u₂.2
      rcases hadj.2 with ⟨_, hy0, _⟩ | ⟨hx1, _⟩ | ⟨hx0, hiso, _, _, hdiv⟩ | ⟨hy0, _⟩ | ⟨hx3, _⟩
      · rw [val_normGadA] at hy0; omega
      · rw [val_normOrigV] at hx1; omega
      · rw [val_normOrigV, val_normGadA] at hdiv
        have hu_eq : (⟨(normOrigV I u₁).1, hx0⟩ : Fin I.1.1) = u₂ :=
          Fin.ext (by change u₁.1 = u₂.1; omega)
        rw [hu_eq] at hiso
        have hn : ∃ w, I.1.2.Adj u₂ w := by simpa [normNonIsoFinset] using hu₂
        exact (hiso hn).elim
      · rw [val_normGadA] at hy0; omega
      · rw [val_normOrigV] at hx3; omega
    · have := u₁.2
      rcases hadj.2 with ⟨_, hy0, _⟩ | ⟨hx1, _⟩ | ⟨_, _, _, hy2, _⟩ | ⟨hy0, _⟩ | ⟨hx3, _⟩
      · rw [val_normPadA] at hy0; omega
      · rw [val_normOrigV] at hx1; omega
      · rw [val_normPadA] at hy2; omega
      · rw [val_normPadA] at hy0; omega
      · rw [val_normOrigV] at hx3; omega
    · have := u₁.2; have := u₂.2
      rcases hadj.2 with ⟨hx0, _⟩ | ⟨_, _, hy1, _⟩ | ⟨hx0, _⟩ | ⟨hy0, hiso, _, _, hdiv⟩ | ⟨hx3, _⟩
      · rw [val_normGadA] at hx0; omega
      · rw [val_normOrigV] at hy1; omega
      · rw [val_normGadA] at hx0; omega
      · rw [val_normOrigV, val_normGadA] at hdiv
        have hu_eq : (⟨(normOrigV I u₂).1, hy0⟩ : Fin I.1.1) = u₁ :=
          Fin.ext (by change u₂.1 = u₁.1; omega)
        rw [hu_eq] at hiso
        have hn : ∃ w, I.1.2.Adj u₁ w := by simpa [normNonIsoFinset] using hu₁
        exact (hiso hn).elim
      · rw [val_normGadA] at hx3; omega
    · have := u₁.2; have := u₂.2
      rcases hadj.2 with ⟨hx0, _⟩ | ⟨_, _, _, _, hdiv⟩ | ⟨hx0, _⟩ | ⟨hy0, _⟩ | ⟨hx3, _⟩
      · rw [val_normGadA] at hx0; omega
      · rw [val_normGadA, val_normGadA] at hdiv
        exact (hne (congrArg (normGadA I) (Fin.ext (by omega)))).elim
      · rw [val_normGadA] at hx0; omega
      · rw [val_normGadA] at hy0; omega
      · rw [val_normGadA] at hx3; omega
    · have := u₁.2
      rcases hadj.2 with ⟨hx0, _⟩ | ⟨_, _, _, hy2, _⟩ | ⟨hx0, _⟩ | ⟨hy0, _⟩ | ⟨hx3, _⟩
      · rw [val_normGadA] at hx0; omega
      · rw [val_normPadA] at hy2; omega
      · rw [val_normGadA] at hx0; omega
      · rw [val_normPadA] at hy0; omega
      · rw [val_normGadA] at hx3; omega
    · have := u₂.2
      rcases hadj.2 with ⟨hx0, _⟩ | ⟨_, hx2, _⟩ | ⟨hx0, _⟩ | ⟨_, _, _, hx2, _⟩ | ⟨_, hy3, _⟩
      · rw [val_normPadA] at hx0; omega
      · rw [val_normPadA] at hx2; omega
      · rw [val_normPadA] at hx0; omega
      · rw [val_normPadA] at hx2; omega
      · rw [val_normOrigV] at hy3; omega
    · have := u₂.2
      rcases hadj.2 with ⟨hx0, _⟩ | ⟨_, hx2, _⟩ | ⟨hx0, _⟩ | ⟨hy0, _⟩ | ⟨_, hy3, _⟩
      · rw [val_normPadA] at hx0; omega
      · rw [val_normPadA] at hx2; omega
      · rw [val_normPadA] at hx0; omega
      · rw [val_normGadA] at hy0; omega
      · rw [val_normGadA] at hy3; omega
    · have := t₁.2; have := t₂.2
      rcases hadj.2 with ⟨hx0, _⟩ | ⟨_, hx2, _⟩ | ⟨hx0, _⟩ | ⟨hy0, _⟩ | ⟨_, _, hdiv⟩
      · rw [val_normPadA] at hx0; omega
      · rw [val_normPadA] at hx2; omega
      · rw [val_normPadA] at hx0; omega
      · rw [val_normPadA] at hy0; omega
      · rw [val_normPadA, val_normPadA] at hdiv
        exact (hne (congrArg (normPadA I) (Fin.ext (by omega)))).elim
  refine ⟨S', fun x hx y hy hne hadj ↦ ?_, hS'_card⟩
  have ⟨hxlt, hylt⟩ := hno_cross x y (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy) hne hadj
  rcases hmem_range x (Finset.mem_coe.mp hx) with ⟨u₁, hu₁, rfl⟩ | ⟨u₁, _, rfl⟩ | ⟨t₁, rfl⟩
  · rcases hmem_range y (Finset.mem_coe.mp hy) with ⟨u₂, hu₂, rfl⟩ | ⟨u₂, _, rfl⟩ | ⟨t₂, rfl⟩
    · rw [normalizeIndependentSet_adj_iff] at hadj
      rcases hadj.2 with ⟨_, _, hadj0⟩ | ⟨hx1, _⟩ | ⟨_, _, hy1, _⟩ | ⟨_, _, hx1, _⟩ | ⟨hx3, _⟩
      · exact hs₀_indep hu₁ hu₂ (fun h ↦ hne (congrArg (normOrigV I) h)) hadj0
      · dsimp only [normOrigV] at hx1; have := u₁.2; omega
      · dsimp only [normOrigV] at hy1; have := u₂.2; omega
      · dsimp only [normOrigV] at hx1; have := u₁.2; omega
      · dsimp only [normOrigV] at hx3; have := u₁.2; omega
    · dsimp only [normGadA] at hylt; omega
    · dsimp only [normPadA] at hylt; omega
  · dsimp only [normGadA] at hxlt; omega
  · dsimp only [normPadA] at hxlt; omega

/-- `normalizeIndependentSet` preserves and reflects membership in `independentSetLanguage`. -/
theorem normalizeIndependentSet_mem_iff (I : IndependentSetInstance) :
    normalizeIndependentSet I ∈ independentSetLanguage ↔ I ∈ independentSetLanguage :=
  ⟨mem_independentSetLanguage_of_normalize I, normalize_mem_independentSetLanguage_of_mem I⟩

/-! ### Section 4: Polynomial-Time Computability and Many-One Self-Reduction -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private noncomputable def hasNeighborBit (G : SimpleGraph.FinGraph) (u : ℕ) : Bool :=
  (List.range G.1).any fun w ↦ (SimpleGraph.encodeFinGraph G).getD (u * G.1 + w) false

private lemma hasNeighborBit_eq_true_iff (G : SimpleGraph.FinGraph) {u : ℕ} (hu : u < G.1) :
    hasNeighborBit G u = true ↔ ∃ w : Fin G.1, G.2.Adj ⟨u, hu⟩ w := by
  simp only [hasNeighborBit, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨w, hw, hbit⟩
    have hent := encodeFinGraph_getD_entry G ⟨u, hu⟩ ⟨w, hw⟩
    change (SimpleGraph.encodeFinGraph G).getD (u * G.1 + w) false = _ at hent
    rw [hent] at hbit
    let _ := Classical.decRel G.2.Adj
    exact ⟨⟨w, hw⟩, of_decide_eq_true hbit⟩
  · rintro ⟨w, hadj⟩
    refine ⟨w.1, w.2, ?_⟩
    have hent := encodeFinGraph_getD_entry G ⟨u, hu⟩ w
    change (SimpleGraph.encodeFinGraph G).getD (u * G.1 + w.1) false = _ at hent
    rw [hent]
    let _ := Classical.decRel G.2.Adj
    exact decide_eq_true hadj

private lemma computableInPolyTime_hasNeighborBit :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) encodeBool
      (fun p ↦ hasNeighborBit p.1 p.2) := by
  let encU := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encUW := encodeProdList encU unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hbitsUW : ComputableInPolyTime encUW (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1) :=
    (pfst.comp pfst).comp hbits0
  have hnUW : ComputableInPolyTime encUW unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp hn0
  have huUW : ComputableInPolyTime encUW unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hwUW : ComputableInPolyTime encUW unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.2) := psnd
  have hadjUW := pgetD hbitsUW (padd (pmul huUW hnUW) hwUW)
  exact (pfst.comp hn0).exists_lt hadjUW

/-- Counting the non-isolated vertices `nonIsoCount G` (in unary) from `SimpleGraph.encodeFinGraph`
is computable in polynomial time. -/
theorem computableInPolyTime_nonIsoCount :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit nonIsoCount := by
  have hn0 : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  refine (hn0.count_lt computableInPolyTime_hasNeighborBit).of_eq fun G ↦ ?_
  have hflt : (List.range G.1).filter (fun u ↦ hasNeighborBit G u) =
      (List.range G.1).filter
        (fun u ↦ if h : u < G.1 then hasNeighborBit G (⟨u, h⟩ : Fin G.1).1 else false) := by
    refine List.filter_congr fun u hu ↦ ?_
    simp [List.mem_range.mp hu]
  rw [hflt, count_range_finset_filter G.1 (fun u ↦ hasNeighborBit G u.1), nonIsoCount_def]
  congr 1
  ext u
  simp [hasNeighborBit_eq_true_iff G u.2]

private noncomputable def normEdgeBit (I : IndependentSetInstance) (x y : ℕ) : Bool :=
  let v₀ := I.1.1
  decide (x ≠ y) &&
    ((decide (x < v₀) && decide (y < v₀) &&
        (SimpleGraph.encodeFinGraph I.1).getD (x * v₀ + y) false) ||
     (decide (v₀ ≤ x) && decide (x < 3 * v₀) && decide (v₀ ≤ y) && decide (y < 3 * v₀) &&
        decide ((x - v₀) / 2 = (y - v₀) / 2)) ||
     (decide (x < v₀) && !(hasNeighborBit I.1 x) && decide (v₀ ≤ y) && decide (y < 3 * v₀) &&
        decide ((y - v₀) / 2 = x)) ||
     (decide (y < v₀) && !(hasNeighborBit I.1 y) && decide (v₀ ≤ x) && decide (x < 3 * v₀) &&
        decide ((x - v₀) / 2 = y)) ||
     (decide (3 * v₀ ≤ x) && decide (3 * v₀ ≤ y) &&
        decide ((x - 3 * v₀) / 2 = (y - 3 * v₀) / 2)))

private lemma normEdgeBit_eq (I : IndependentSetInstance)
    (x y : Fin (normalizeIndependentSet I).1.1) :
    (let _ := Classical.decRel (normalizeIndependentSet I).1.2.Adj
     decide ((normalizeIndependentSet I).1.2.Adj x y)) = normEdgeBit I x.1 y.1 := by
  let _ := Classical.decRel (normalizeIndependentSet I).1.2.Adj
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, normalizeIndependentSet_adj_iff]
  simp only [normEdgeBit, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, decide_eq_true_eq, Fin.ext_iff]
  constructor
  · rintro ⟨hne, ⟨hx, hy, hadj⟩ | ⟨hx1, hx2, hy1, hy2, hdiv⟩ | ⟨hx, hiso, hy1, hy2, hdiv⟩ |
      ⟨hy, hiso, hx1, hx2, hdiv⟩ | ⟨hx3, hy3, hdiv3⟩⟩
    · refine ⟨hne, Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hx, hy⟩, ?_⟩)))⟩
      have hent := encodeFinGraph_getD_entry I.1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      change (SimpleGraph.encodeFinGraph I.1).getD (x.1 * I.1.1 + y.1) false = _ at hent
      rw [hent]
      let _ := Classical.decRel I.1.2.Adj
      exact decide_eq_true hadj
    · exact ⟨hne, Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩, hdiv⟩)))⟩
    · refine ⟨hne, Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨hx, ?_⟩, hy1⟩, hy2⟩, hdiv⟩))⟩
      exact mt (hasNeighborBit_eq_true_iff I.1 hx).mp hiso
    · refine ⟨hne, Or.inl (Or.inr ⟨⟨⟨⟨hy, ?_⟩, hx1⟩, hx2⟩, hdiv⟩)⟩
      exact mt (hasNeighborBit_eq_true_iff I.1 hy).mp hiso
    · exact ⟨hne, Or.inr ⟨⟨hx3, hy3⟩, hdiv3⟩⟩
  · rintro ⟨hne, ((((⟨⟨hx, hy⟩, hbit⟩ | ⟨⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩, hdiv⟩) |
        ⟨⟨⟨⟨hx, hiso⟩, hy1⟩, hy2⟩, hdiv⟩) | ⟨⟨⟨⟨hy, hiso⟩, hx1⟩, hx2⟩, hdiv⟩) |
      ⟨⟨hx3, hy3⟩, hdiv3⟩)⟩
    · refine ⟨hne, Or.inl ⟨hx, hy, ?_⟩⟩
      have hent := encodeFinGraph_getD_entry I.1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      change (SimpleGraph.encodeFinGraph I.1).getD (x.1 * I.1.1 + y.1) false = _ at hent
      rw [hent] at hbit
      let _ := Classical.decRel I.1.2.Adj
      exact of_decide_eq_true hbit
    · exact ⟨hne, Or.inr (Or.inl ⟨hx1, hx2, hy1, hy2, hdiv⟩)⟩
    · refine ⟨hne, Or.inr (Or.inr (Or.inl ⟨hx, ?_, hy1, hy2, hdiv⟩))⟩
      exact mt (hasNeighborBit_eq_true_iff I.1 hx).mpr hiso
    · refine ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, ?_, hx1, hx2, hdiv⟩)))⟩
      exact mt (hasNeighborBit_eq_true_iff I.1 hy).mpr hiso
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr ⟨hx3, hy3, hdiv3⟩)))⟩

/-- `normalizeIndependentSet` is computable in polynomial time under `encodeIndependentSet`. -/
theorem computableInPolyTime_normalizeIndependentSet :
    ComputableInPolyTime encodeIndependentSet encodeIndependentSet normalizeIndependentSet := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hI : ComputableInPolyTime enc2 encodeIndependentSet
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hG : ComputableInPolyTime enc2 SimpleGraph.encodeFinGraph
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1) :=
    hI.comp computableInPolyTime_graph_independentSet
  have hGbits : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    hG.comp hbits0
  have hv0 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1) :=
    hI.comp computableInPolyTime_numVertices_independentSet
  have hx : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hy : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have h3v0 := pmul (pconst 3) hv0
  have hne := (peq hx hy).not
  have hc1 := ((plt hx hv0).and (plt hy hv0)).and (pgetD hGbits (padd (pmul hx hv0) hy))
  have hc2 := ((((ple hv0 hx).and (plt hx h3v0)).and (ple hv0 hy)).and (plt hy h3v0)).and
    (peq (pdiv (psub hx hv0) (pconst 2)) (pdiv (psub hy hv0) (pconst 2)))
  have hisoX := ((hG.prodMk hx).comp computableInPolyTime_hasNeighborBit).not
  have hisoY := ((hG.prodMk hy).comp computableInPolyTime_hasNeighborBit).not
  have hc3 := ((((plt hx hv0).and hisoX).and (ple hv0 hy)).and (plt hy h3v0)).and
    (peq (pdiv (psub hy hv0) (pconst 2)) hx)
  have hc4 := ((((plt hy hv0).and hisoY).and (ple hv0 hx)).and (plt hx h3v0)).and
    (peq (pdiv (psub hx hv0) (pconst 2)) hy)
  have hc5 := ((ple h3v0 hx).and (ple h3v0 hy)).and
    (peq (pdiv (psub hx h3v0) (pconst 2)) (pdiv (psub hy h3v0) (pconst 2)))
  have hedge : ComputableInPolyTime enc2 encodeBool
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ normEdgeBit q.1.1 q.1.2 q.2) :=
    hne.and ((((hc1.or hc2).or hc3).or hc4).or hc5)
  have hbound1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : IndependentSetInstance × ℕ ↦ 3 * p.1.1.1 + 6) :=
    padd (pmul (pconst 3) (pfst.comp computableInPolyTime_numVertices_independentSet)) (pconst 6)
  have hrow := hbound1.build_bool_list hedge
  have hbound0 : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ 3 * I.1.1 + 6) :=
    padd (pmul (pconst 3) computableInPolyTime_numVertices_independentSet) (pconst 6)
  have hbits := hbound0.build_flatMap_bool hrow
  have htarget : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.2 + nonIsoCount I.1 + 3) :=
    padd (padd computableInPolyTime_target_independentSet
      (computableInPolyTime_graph_independentSet.comp computableInPolyTime_nonIsoCount)) (pconst 3)
  have hg : ComputableInPolyTime encodeIndependentSet
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun I ↦
        ((List.range (3 * I.1.1 + 6)).flatMap fun x ↦
          (List.range (3 * I.1.1 + 6)).map fun y ↦ normEdgeBit I x y).map Sum.inl ++
          (unaryUnit (I.2 + nonIsoCount I.1 + 3)).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp (hbits.prodMk htarget) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun I ↦ by
           simpa [encodeProdList_apply] using M.outputsFun I }⟩
  refine hg.of_encode_eq fun I ↦ ?_
  have hpair : normalizeIndependentSet I =
      ((normalizeIndependentSet I).1, (normalizeIndependentSet I).2) := rfl
  rw [hpair, encodeIndependentSet_apply, normalizeIndependentSet_target]
  congr 2
  rw [SimpleGraph.encodeFinGraph_def]
  refine flatMap_finRange_eq_range (normalizeIndependentSet I).1.1 _ _ fun x ↦ ?_
  refine map_finRange_eq_range (normalizeIndependentSet I).1.1 _ _ fun y ↦ ?_
  exact normEdgeBit_eq I x y

/-- `normalizeIndependentSet` defines a polynomial-time many-one self-reduction of
`independentSetLanguage` onto normalized instances. -/
theorem polyTimeManyOneReducible_normalizeIndependentSet :
    PolyTimeManyOneReducible encodeIndependentSet encodeIndependentSet
      independentSetLanguage independentSetLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨normalizeIndependentSet, computableInPolyTime_normalizeIndependentSet,
      fun I ↦ (normalizeIndependentSet_mem_iff I).symm⟩

/-- Concrete yes-instance witness under preprocessing:
`normalizeIndependentSet yesWitnessIndependentSet ∈ independentSetLanguage`. -/
theorem normalizeIndependentSet_yesWitness_mem :
    normalizeIndependentSet yesWitnessIndependentSet ∈ independentSetLanguage :=
  (normalizeIndependentSet_mem_iff yesWitnessIndependentSet).mpr yesWitnessIndependentSet_mem

/-- Concrete no-instance witness under preprocessing:
`normalizeIndependentSet noWitnessIndependentSet ∉ independentSetLanguage`. -/
theorem normalizeIndependentSet_noWitness_not_mem :
    normalizeIndependentSet noWitnessIndependentSet ∉ independentSetLanguage :=
  fun h ↦
    noWitnessIndependentSet_not_mem ((normalizeIndependentSet_mem_iff noWitnessIndependentSet).mp h)

end Papers.arxiv_2606_26761
