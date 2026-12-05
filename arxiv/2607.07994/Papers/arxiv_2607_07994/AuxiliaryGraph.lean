module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason Shurman, Scott Albert Sibley, "An
   Upper Bound on the Hat Guessing Number of Graphs", arXiv:2607.07994,
   https://arxiv.org/abs/2607.07994. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HatGuessing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Auxiliary Graph and Double-Counting Bounds for Hat Guessing

Formalization under standard Lean axioms of Sections 1.1, 2, and 3 of Mason Shurman and Scott
Albert Sibley, *"An Upper Bound on the Hat Guessing Number of Graphs"* (`arXiv:2607.07994`).

Given a finite graph `G : SimpleGraph V` and a deterministic `k`-color hat-guessing strategy
`S : G.HatStrategy (Fin k)`, this module establishes the exact expectation of the correct-guess
count $R_{\mathcal{S}}(c)$, constructs the bipartite auxiliary graph $H$ on the space of colorings
`V → Fin k` separating single-correct colorings $X_1$ from multi-correct colorings, partitions the
coloring space into active level sets $X_1, \dots, X_n$ together with the isolated remainder $Y$,
and proves the double-counting inequalities culminating in the piecewise lower bound on $|V| / k$.

## Main declarations

- **Correct-guess count & uniform expectation**: `correctGuesses`, `correctGuesses_def`,
  `correctGuesses_le_card`, `one_le_correctGuesses_of_isWinning`, `sum_correctGuesses_eq`,
  `avg_correctGuesses_eq_div`, `expect_correctGuesses_eq_div`.
- **Auxiliary graph $H$ & level-set partition**: `singleCorrectFinset`, `singleCorrectFinset_def`,
  `mem_singleCorrectFinset_iff`, `AuxStep`, `auxStep_def`, `auxStep_iff`, `auxGraph`,
  `auxGraph_adj`, `auxGraph_adj_of_mem_singleCorrect`, `instDecidableRelAuxGraphAdj`,
  `instFintypeColoringFun`, `instFintypeAuxGraphNeighborSet`, `instFintypeAuxGraphEdgeSet`,
  `levelFinset`, `levelFinset_def`, `levelFinset_one`, `mem_levelFinset_of_two_le`,
  `excludedFinset`, `excludedFinset_def`, `mem_excludedFinset_iff`,
  `mem_excludedFinset_iff_of_isWinning`, `sum_card_levelFinset_add_excludedFinset`.
- **Expectation truncation bound**: `pos_card_singleCorrectFinset_of_div_lt_two`,
  `pos_sum_card_levelFinset_of_div_lt_two`, `weighted_sum_div_sum_le_card_div`.
- **Bipartite double counting & rational bounds on $|V| / k$**:
  `card_edgeFinset_auxGraph_eq_sum_degree_singleCorrect`,
  `card_edgeFinset_auxGraph_eq_sum_degree_compl`, `sub_one_sub_maxDegree_le_degree_auxGraph`,
  `degree_auxGraph_le_mul_sub_one`, `double_counting_edgeFinset_auxGraph`,
  `mul_div_sub_one_le_weighted_tail_sum`, `sum_card_levelFinset_add_half_le_weighted_sum`,
  `sum_card_levelFinset_le_card_singleCorrect_div`, `min_two_one_add_le_card_div`,
  `min_two_one_add_le_card_div_of_hasWinningStrategy`.

## Source correspondence

Corresponds to `draft.tex` (`arXiv:2607.07994`):
- Section 1.1, Observation 1.2: `correctGuesses`, `sum_correctGuesses_eq`,
  `avg_correctGuesses_eq_div`, `expect_correctGuesses_eq_div`.
- Section 2, Definition 2.1 and level-set partition: `singleCorrectFinset`, `AuxStep`, `auxGraph`,
  `auxGraph_adj_of_mem_singleCorrect`, `levelFinset`, `excludedFinset`,
  `mem_excludedFinset_iff_of_isWinning`, `sum_card_levelFinset_add_excludedFinset`.
- Section 2, Lemma 2.2:
  `pos_card_singleCorrectFinset_of_div_lt_two`, `pos_sum_card_levelFinset_of_div_lt_two`,
  `weighted_sum_div_sum_le_card_div`.
- Section 3, Observation 3.1:
  `card_edgeFinset_auxGraph_eq_sum_degree_singleCorrect`,
  `card_edgeFinset_auxGraph_eq_sum_degree_compl`.
- Section 3, Claim 3.3, Claim 3.4, and Lemma 3.2: `sub_one_sub_maxDegree_le_degree_auxGraph`,
  `degree_auxGraph_le_mul_sub_one`, `double_counting_edgeFinset_auxGraph`.
- Section 3, Equation (1) and Lemma 3.5:
  `mul_div_sub_one_le_weighted_tail_sum`, `sum_card_levelFinset_add_half_le_weighted_sum`.
- Section 3, Lemma 3.6: `sum_card_levelFinset_le_card_singleCorrect_div`.
- Section 3, Lemma 3.7: `min_two_one_add_le_card_div`,
  `min_two_one_add_le_card_div_of_hasWinningStrategy`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_07994

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Correct-Guess Count and Uniform Expectation -/

section CorrectGuesses

/-- Number of vertices $R_{\mathcal{S}}(c)$ that guess their own hat color correctly under strategy
`S` on hat assignment `c`. -/
def correctGuesses {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) (c : V → Fin k) : ℕ :=
  #(Finset.univ.filter fun u : V ↦ S.eval c u = c u)

/-- Definitional expansion of `correctGuesses`. -/
theorem correctGuesses_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) (c : V → Fin k) :
    correctGuesses S c = #(Finset.univ.filter fun u : V ↦ S.eval c u = c u) := rfl

/-- The number of correct guesses on any coloring is at most the number of vertices `|V|`. -/
@[simp]
theorem correctGuesses_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) (c : V → Fin k) :
    correctGuesses S c ≤ Fintype.card V := by
  simpa [correctGuesses_def] using Finset.card_filter_le (Finset.univ : Finset V) _

/-- Under a winning strategy `S`, every hat assignment yields at least one correct guess. -/
theorem one_le_correctGuesses_of_isWinning {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} (hS : S.IsWinning) (c : V → Fin k) :
    1 ≤ correctGuesses S c := by
  obtain ⟨u, hu⟩ := SimpleGraph.HatStrategy.isWinning_iff.mp hS c
  rw [correctGuesses_def]
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

private lemma card_filter_eval_eq {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (S : G.HatStrategy (Fin k)) (u : V) :
    #(Finset.univ.filter fun c : V → Fin k ↦ S.eval c u = c u) = k ^ (Fintype.card V - 1) := by
  let V' := {w : V // w ≠ u}
  let e : {c : V → Fin k // S.eval c u = c u} ≃ (V' → Fin k) :=
    { toFun := fun c w ↦ c.1 w.1
      invFun := fun g ↦
        ⟨fun v ↦ if hv : v = u then S.guess u (fun x ↦ g ⟨x.1, (G.ne_of_adj x.2).symm⟩)
          else g ⟨v, hv⟩, by
          have hne : ∀ x : G.neighborSet u, x.1 ≠ u := fun x ↦ (G.ne_of_adj x.2).symm
          simp [SimpleGraph.HatStrategy.eval_def, hne]⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        ext1
        funext v
        by_cases hv : v = u
        · subst hv
          rw [SimpleGraph.HatStrategy.eval_def] at hc
          simpa using hc
        · simp [hv]
      right_inv := fun g ↦ by ext ⟨w, hw⟩; simp [hw] }
  have hcard : Fintype.card {c : V → Fin k // S.eval c u = c u} =
      #(Finset.univ.filter fun c : V → Fin k ↦ S.eval c u = c u) :=
    Fintype.card_subtype _
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hsplit := Fintype.card_congr (Equiv.funSplitAt u (Fin k))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hsplit
  have hpow : k ^ Fintype.card V = k * k ^ (Fintype.card V - 1) := by
    conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega, pow_succ']
  have hV'_card : Fintype.card (V' → Fin k) = k ^ (Fintype.card V - 1) :=
    Nat.eq_of_mul_eq_mul_left hk (hsplit.symm.trans hpow)
  rw [← hcard, Fintype.card_congr e, hV'_card]

/-- Summing `correctGuesses S c` across all `k`-colorings `c : V → Fin k` on a nonempty finite
graph with `0 < k` gives `|V| * k ^ (|V| - 1)`. -/
theorem sum_correctGuesses_eq {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (S : G.HatStrategy (Fin k)) :
    ∑ c : V → Fin k, correctGuesses S c = Fintype.card V * k ^ (Fintype.card V - 1) := by
  have hswap : (∑ c : V → Fin k, correctGuesses S c) =
      ∑ u : V, #(Finset.univ.filter fun c : V → Fin k ↦ S.eval c u = c u) := by
    simp only [correctGuesses_def, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ u : V, #(Finset.univ.filter fun c : V → Fin k ↦ S.eval c u = c u)
      = ∑ _u : V, k ^ (Fintype.card V - 1) :=
        Finset.sum_congr rfl fun u _ ↦ card_filter_eval_eq hk S u
    _ = Fintype.card V * k ^ (Fintype.card V - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- For `0 < k`, the arithmetic mean of `correctGuesses S` over all `k`-colorings `c : V → Fin k`
equals `|V| / k`. -/
theorem avg_correctGuesses_eq_div {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (S : G.HatStrategy (Fin k)) :
    (∑ c : V → Fin k, (correctGuesses S c : ℝ)) / (Fintype.card (V → Fin k) : ℝ) =
      (Fintype.card V : ℝ) / (k : ℝ) := by
  by_cases hV : Nonempty V
  · have hn : 1 ≤ Fintype.card V := Fintype.card_pos
    have hsum : (∑ c : V → Fin k, (correctGuesses S c : ℝ)) =
        (Fintype.card V : ℝ) * (k : ℝ) ^ (Fintype.card V - 1) := by
      exact_mod_cast sum_correctGuesses_eq hk S
    have hcard_nat : Fintype.card (V → Fin k) = k * k ^ (Fintype.card V - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega, pow_succ']
    have hcard : (Fintype.card (V → Fin k) : ℝ) = (k : ℝ) * (k : ℝ) ^ (Fintype.card V - 1) := by
      exact_mod_cast hcard_nat
    have hpow_ne : ((k : ℝ) ^ (Fintype.card V - 1)) ≠ 0 := by positivity
    rw [hsum, hcard, mul_div_mul_right _ _ hpow_ne]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hzero : ∀ c : V → Fin k, correctGuesses S c = 0 := fun c ↦ by
      simp [correctGuesses_def]
    simp [hzero]

/-- Under the uniform probability distribution on `V → Fin k` (`0 < k`), the expected number of
correct guesses equals `|V| / k`. -/
theorem expect_correctGuesses_eq_div {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (S : G.HatStrategy (Fin k)) :
    ∫ c : V → Fin k, (correctGuesses S c : ℝ) ∂(ProbabilityTheory.uniformOn Set.univ) =
      (Fintype.card V : ℝ) / (k : ℝ) := by
  have hunif : (ProbabilityTheory.uniformOn (Set.univ : Set (V → Fin k))) =
      ((Fintype.card (V → Fin k) : ℝ≥0∞)⁻¹) • Measure.count := by
    ext s _
    simp [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
      Measure.count_univ, Fintype.card_fin]
  rw [hunif, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_mul_eq_div]
  exact avg_correctGuesses_eq_div hk S

end CorrectGuesses

/-! ### 2. Auxiliary Graph $H$, Level Sets $X_i$, and Truncation Bound -/

section AuxiliaryGraph

/-- Set $X_1$ of hat assignments under which exactly one vertex guesses its own color correctly. -/
noncomputable def singleCorrectFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) : Finset (V → Fin k) :=
  Finset.univ.filter fun c ↦ correctGuesses S c = 1

/-- Definitional expansion of `singleCorrectFinset`. -/
theorem singleCorrectFinset_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) :
    singleCorrectFinset S = Finset.univ.filter fun c ↦ correctGuesses S c = 1 := rfl

@[simp, grind =]
theorem mem_singleCorrectFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} {c : V → Fin k} :
    c ∈ singleCorrectFinset S ↔ correctGuesses S c = 1 := by
  simp [singleCorrectFinset_def]

private lemma exists_unique_of_mem_singleCorrect {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {S : G.HatStrategy (Fin k)} {c : V → Fin k} (hc : c ∈ singleCorrectFinset S) :
    ∃ v : V, ∀ x : V, S.eval c x = c x ↔ x = v := by
  rw [mem_singleCorrectFinset_iff, correctGuesses_def, Finset.card_eq_one] at hc
  obtain ⟨v, hv⟩ := hc
  refine ⟨v, fun x ↦ ?_⟩
  have hmem := Finset.ext_iff.mp hv x
  simpa using hmem

/-- Directed adjacency step from `c ∈ singleCorrectFinset S` to `c' ∉ singleCorrectFinset S` along
a single vertex `u` that is distinct from and non-adjacent to every vertex guessing correctly in
`c`, agrees with `c` outside `u`, and guesses correctly in `c'`. -/
def AuxStep {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) (c c' : V → Fin k) : Prop :=
  c ∈ singleCorrectFinset S ∧ c' ∉ singleCorrectFinset S ∧
    ∃ u : V, (∀ v : V, S.eval c v = c v → u ≠ v ∧ ¬ G.Adj u v) ∧
      (∀ w : V, w ≠ u → c w = c' w) ∧ S.eval c' u = c' u

/-- Definitional expansion of `AuxStep`. -/
theorem auxStep_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) (c c' : V → Fin k) :
    AuxStep S c c' = (c ∈ singleCorrectFinset S ∧ c' ∉ singleCorrectFinset S ∧
      ∃ u : V, (∀ v : V, S.eval c v = c v → u ≠ v ∧ ¬ G.Adj u v) ∧
        (∀ w : V, w ≠ u → c w = c' w) ∧ S.eval c' u = c' u) := rfl

@[simp, grind =]
theorem auxStep_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} {c c' : V → Fin k} :
    AuxStep S c c' ↔ c ∈ singleCorrectFinset S ∧ c' ∉ singleCorrectFinset S ∧
      ∃ u : V, (∀ v : V, S.eval c v = c v → u ≠ v ∧ ¬ G.Adj u v) ∧
        (∀ w : V, w ≠ u → c w = c' w) ∧ S.eval c' u = c' u := Iff.rfl

/-- Bipartite auxiliary simple graph $H$ on `V → Fin k` whose edges connect `c ∈ X_1` and
`c' ∉ X_1` whenever `AuxStep S c c'` holds. -/
def auxGraph {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) : SimpleGraph (V → Fin k) where
  Adj c₁ c₂ := AuxStep S c₁ c₂ ∨ AuxStep S c₂ c₁
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> exact h.2.1 h.1⟩

/-- Adjacency in `auxGraph S` is the symmetrization of `AuxStep S`. -/
theorem auxGraph_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) (c₁ c₂ : V → Fin k) :
    (auxGraph S).Adj c₁ c₂ ↔ AuxStep S c₁ c₂ ∨ AuxStep S c₂ c₁ := Iff.rfl

/-- Explicit three-condition characterization of adjacency in `auxGraph S` between a coloring
`c ∈ singleCorrectFinset S` with unique correct vertex `v` and a coloring
`c' ∉ singleCorrectFinset S`. -/
theorem auxGraph_adj_of_mem_singleCorrect {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} {c c' : V → Fin k} {v : V}
    (hc : c ∈ singleCorrectFinset S) (hv : S.eval c v = c v) (hc' : c' ∉ singleCorrectFinset S) :
    (auxGraph S).Adj c c' ↔
      ∃ u : V, (u ≠ v ∧ ¬ G.Adj u v) ∧ (∀ w : V, w ≠ u → c w = c' w) ∧ S.eval c' u = c' u := by
  obtain ⟨v₀, hv₀⟩ := exists_unique_of_mem_singleCorrect hc
  have hvv₀ : v = v₀ := (hv₀ v).mp hv
  subst hvv₀
  rw [auxGraph_adj]
  refine ⟨fun h ↦ ?_, fun ⟨u, huv, hw, hu⟩ ↦ Or.inl ?_⟩
  · rcases h with h | h
    · obtain ⟨_, _, u, hu1, hw, hu3⟩ := auxStep_iff.mp h
      exact ⟨u, hu1 v ((hv₀ v).mpr rfl), hw, hu3⟩
    · exact False.elim (hc' (auxStep_iff.mp h).1)
  · exact auxStep_iff.mpr ⟨hc, hc', u, fun x hx ↦ (hv₀ x).mp hx ▸ huv, hw, hu⟩

/-- Classical decidability of adjacency in `auxGraph S`. -/
noncomputable instance instDecidableRelAuxGraphAdj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (S : G.HatStrategy (Fin k)) : DecidableRel (auxGraph S).Adj :=
  Classical.decRel _

/-- Scoped fallback `Fintype` instance on `V → Fin k` for a finite vertex type `V` without
requiring `[DecidableEq V]`. -/
noncomputable scoped instance (priority := low) instFintypeColoringFun {V : Type*} [Fintype V]
    (k : ℕ) : Fintype (V → Fin k) :=
  @Pi.instFintype V (fun _ ↦ Fin k) (Classical.decEq V) ‹Fintype V› _

/-- Finite neighbor sets in `auxGraph S`. -/
noncomputable instance instFintypeAuxGraphNeighborSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (S : G.HatStrategy (Fin k)) (c : V → Fin k) :
    Fintype ((auxGraph S).neighborSet c) :=
  @Subtype.fintype (V → Fin k) _ (fun w ↦ instDecidableRelAuxGraphAdj S c w)
    (instFintypeColoringFun k)

/-- Finite edge set of `auxGraph S`. -/
noncomputable instance instFintypeAuxGraphEdgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (S : G.HatStrategy (Fin k)) :
    Fintype (auxGraph S).edgeSet :=
  Fintype.ofFinite _

/-- Level set $X_i$ of colorings: `singleCorrectFinset S` when `i = 1`, the set of colorings with
`correctGuesses S c = i` and nonzero degree in `auxGraph S` when `2 ≤ i ≤ Fintype.card V`, and `∅`
otherwise. -/
noncomputable def levelFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) (i : ℕ) : Finset (V → Fin k) :=
  if i = 1 then singleCorrectFinset S
  else if 2 ≤ i ∧ i ≤ Fintype.card V then
    Finset.univ.filter fun c ↦ correctGuesses S c = i ∧ (auxGraph S).degree c ≠ 0
  else ∅

/-- Definitional expansion of `levelFinset`. -/
theorem levelFinset_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) (i : ℕ) :
    levelFinset S i =
      if i = 1 then singleCorrectFinset S
      else if 2 ≤ i ∧ i ≤ Fintype.card V then
        Finset.univ.filter fun c ↦ correctGuesses S c = i ∧ (auxGraph S).degree c ≠ 0
      else ∅ := rfl

@[simp]
theorem levelFinset_one {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) :
    levelFinset S 1 = singleCorrectFinset S := by
  simp [levelFinset_def]

/-- Characterization of membership in `levelFinset S i` for `2 ≤ i ≤ Fintype.card V`. -/
theorem mem_levelFinset_of_two_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} {i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ Fintype.card V)
    {c : V → Fin k} :
    c ∈ levelFinset S i ↔ correctGuesses S c = i ∧ (auxGraph S).degree c ≠ 0 := by
  have hne : i ≠ 1 := by omega
  simp [levelFinset_def, hne, hi2, hin]

private lemma correctGuesses_eq_of_mem_levelFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {S : G.HatStrategy (Fin k)} {i : ℕ} {c : V → Fin k} (hc : c ∈ levelFinset S i) :
    correctGuesses S c = i := by
  rw [levelFinset_def] at hc
  split_ifs at hc with h1 h2
  · subst h1
    exact mem_singleCorrectFinset_iff.mp hc
  · exact (Finset.mem_filter.mp hc).2.1
  · exact False.elim (Finset.notMem_empty c hc)

private lemma pairwiseDisjoint_levelFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) (I : Set ℕ) :
    I.PairwiseDisjoint (levelFinset S) := by
  intro i _ j _ hne
  change Disjoint (levelFinset S i) (levelFinset S j)
  rw [Finset.disjoint_left]
  intro c hci hcj
  exact hne ((correctGuesses_eq_of_mem_levelFinset hci).symm.trans
    (correctGuesses_eq_of_mem_levelFinset hcj))

/-- Set $Y = \mathcal{C} \setminus \bigcup_{i=1}^{n} X_i$ of colorings excluded from all active
level sets `levelFinset S i` (`1 ≤ i ≤ Fintype.card V`). -/
noncomputable def excludedFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) : Finset (V → Fin k) :=
  Finset.univ \ (Finset.Icc 1 (Fintype.card V)).biUnion (levelFinset S)

/-- Definitional expansion of `excludedFinset`. -/
theorem excludedFinset_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (S : G.HatStrategy (Fin k)) :
    excludedFinset S = Finset.univ \ (Finset.Icc 1 (Fintype.card V)).biUnion (levelFinset S) := rfl

@[simp, grind =]
theorem mem_excludedFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} {c : V → Fin k} :
    c ∈ excludedFinset S ↔ ∀ i ∈ Finset.Icc 1 (Fintype.card V), c ∉ levelFinset S i := by
  simp [excludedFinset_def]

/-- Under a winning strategy `S`, a coloring lies in `excludedFinset S` if and only if at least two
vertices guess correctly in `c` and `c` has degree `0` in `auxGraph S`. -/
theorem mem_excludedFinset_iff_of_isWinning {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} (hS : S.IsWinning) {c : V → Fin k} :
    c ∈ excludedFinset S ↔ 2 ≤ correctGuesses S c ∧ (auxGraph S).degree c = 0 := by
  have hge1 : 1 ≤ correctGuesses S c := one_le_correctGuesses_of_isWinning hS c
  have hlen : correctGuesses S c ≤ Fintype.card V := correctGuesses_le_card S c
  rw [mem_excludedFinset_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hge2, hdeg⟩ i hi ↦ ?_⟩
  · have h1mem : 1 ∈ Finset.Icc 1 (Fintype.card V) :=
      Finset.mem_Icc.mpr ⟨le_rfl, hge1.trans hlen⟩
    have hnot1 : correctGuesses S c ≠ 1 := by
      simpa using h 1 h1mem
    have hge2 : 2 ≤ correctGuesses S c := by omega
    have hrmem : correctGuesses S c ∈ Finset.Icc 1 (Fintype.card V) :=
      Finset.mem_Icc.mpr ⟨hge1, hlen⟩
    have hnotr := h (correctGuesses S c) hrmem
    rw [mem_levelFinset_of_two_le hge2 hlen] at hnotr
    push Not at hnotr
    exact ⟨hge2, hnotr rfl⟩
  · obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    by_cases h1 : i = 1
    · subst h1
      simp only [levelFinset_one, mem_singleCorrectFinset_iff]
      omega
    · have hi2 : 2 ≤ i := by omega
      rw [mem_levelFinset_of_two_le hi2 hin]
      rintro ⟨_, hne⟩
      exact hne hdeg

/-- Partition identity $\sum_{i=1}^{n} |X_i| + |Y| = k^n$ across the level sets `levelFinset S i`
and `excludedFinset S`. -/
theorem sum_card_levelFinset_add_excludedFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (S : G.HatStrategy (Fin k)) :
    (∑ i ∈ Finset.Icc 1 (Fintype.card V), #(levelFinset S i)) + #(excludedFinset S) =
      k ^ Fintype.card V := by
  let U := (Finset.Icc 1 (Fintype.card V)).biUnion (levelFinset S)
  have hU : #U = ∑ i ∈ Finset.Icc 1 (Fintype.card V), #(levelFinset S i) :=
    Finset.card_biUnion fun i hi j hj hne ↦ pairwiseDisjoint_levelFinset S _ hi hj hne
  rw [← hU, excludedFinset_def, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- If `0 < k`, `S` is winning, and `|V| / k < 2`, then at least one coloring has exactly one
correct guess (`0 < #(singleCorrectFinset S)`). -/
theorem pos_card_singleCorrectFinset_of_div_lt_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 0 < k) {S : G.HatStrategy (Fin k)} (hS : S.IsWinning)
    (hlt : (Fintype.card V : ℝ) / (k : ℝ) < 2) :
    0 < #(singleCorrectFinset S) := by
  by_contra hnot
  have hemp : singleCorrectFinset S = ∅ := Finset.card_eq_zero.mp (by omega)
  have hge2 : ∀ c : V → Fin k, (2 : ℝ) ≤ (correctGuesses S c : ℝ) := fun c ↦ by
    have h1 : 1 ≤ correctGuesses S c := one_le_correctGuesses_of_isWinning hS c
    have hne1 : correctGuesses S c ≠ 1 := by
      intro heq
      have hmem : c ∈ singleCorrectFinset S := mem_singleCorrectFinset_iff.mpr heq
      rw [hemp] at hmem
      exact Finset.notMem_empty c hmem
    exact_mod_cast (by omega : 2 ≤ correctGuesses S c)
  have hneC : Nonempty (V → Fin k) := ⟨fun _ ↦ ⟨0, hk⟩⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum_ge : 2 * (Fintype.card (V → Fin k) : ℝ) ≤
      ∑ c : V → Fin k, (correctGuesses S c : ℝ) := by
    calc 2 * (Fintype.card (V → Fin k) : ℝ)
        = ∑ _c : V → Fin k, (2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c : V → Fin k, (correctGuesses S c : ℝ) :=
          Finset.sum_le_sum fun c _ ↦ hge2 c
  have hdiv : (2 : ℝ) ≤
      (∑ c : V → Fin k, (correctGuesses S c : ℝ)) / (Fintype.card (V → Fin k) : ℝ) :=
    (le_div_iff₀ hcard_pos).mpr hsum_ge
  rw [avg_correctGuesses_eq_div hk S] at hdiv
  linarith

/-- If `0 < k`, `S` is winning, and `|V| / k < 2`, then the total cardinality of the active level
sets $\sum_{i=1}^{n} |X_i|$ is strictly positive. -/
theorem pos_sum_card_levelFinset_of_div_lt_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 0 < k) {S : G.HatStrategy (Fin k)} (hS : S.IsWinning)
    (hlt : (Fintype.card V : ℝ) / (k : ℝ) < 2) :
    0 < ∑ i ∈ Finset.Icc 1 (Fintype.card V), #(levelFinset S i) := by
  have hneV : Nonempty V := hS.nonempty ⟨0, hk⟩
  have h1mem : 1 ∈ Finset.Icc 1 (Fintype.card V) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩
  have hX1 : 0 < #(levelFinset S 1) := by
    simpa using pos_card_singleCorrectFinset_of_div_lt_two hk hS hlt
  exact lt_of_lt_of_le hX1
    (Finset.single_le_sum (f := fun i ↦ #(levelFinset S i)) (fun _ _ ↦ Nat.zero_le _) h1mem)

/-- Whenever `0 < k`, `S` is winning, and `|V| / k < 2`, the weighted average of `i` over the
active level sets `levelFinset S i` (`1 ≤ i ≤ |V|`) is at most `|V| / k`. -/
theorem weighted_sum_div_sum_le_card_div {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) {S : G.HatStrategy (Fin k)} (hS : S.IsWinning)
    (hlt : (Fintype.card V : ℝ) / (k : ℝ) < 2) :
    (∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ)) /
        (∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(levelFinset S i) : ℝ)) ≤
      (Fintype.card V : ℝ) / (k : ℝ) := by
  let U := (Finset.Icc 1 (Fintype.card V)).biUnion (levelFinset S)
  have hsplit : (∑ c : V → Fin k, (correctGuesses S c : ℝ)) =
      (∑ c ∈ U, (correctGuesses S c : ℝ)) +
        (∑ c ∈ excludedFinset S, (correctGuesses S c : ℝ)) := by
    rw [excludedFinset_def, add_comm, Finset.sum_sdiff_eq_sub (Finset.subset_univ U),
      sub_add_cancel]
  have hU_sum : (∑ c ∈ U, (correctGuesses S c : ℝ)) =
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ) := by
    rw [Finset.sum_biUnion fun i hi j hj hne ↦ pairwiseDisjoint_levelFinset S _ hi hj hne]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ c ∈ levelFinset S i, (correctGuesses S c : ℝ)
        = ∑ _c ∈ levelFinset S i, (i : ℝ) :=
          Finset.sum_congr rfl fun c hc ↦ by
            exact_mod_cast correctGuesses_eq_of_mem_levelFinset hc
      _ = (i : ℝ) * (#(levelFinset S i) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hexcl_lb : 2 * (#(excludedFinset S) : ℝ) ≤
      ∑ c ∈ excludedFinset S, (correctGuesses S c : ℝ) := by
    calc 2 * (#(excludedFinset S) : ℝ)
        = ∑ _c ∈ excludedFinset S, (2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ excludedFinset S, (correctGuesses S c : ℝ) :=
          Finset.sum_le_sum fun c hc ↦ by
            exact_mod_cast ((mem_excludedFinset_iff_of_isWinning hS).mp hc).1
  set W : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ)
  set D : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(levelFinset S i) : ℝ)
  set Y : ℝ := (#(excludedFinset S) : ℝ)
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact_mod_cast pos_sum_card_levelFinset_of_div_lt_two hk hS hlt
  have hY_nonneg : 0 ≤ Y := Nat.cast_nonneg _
  have hpart : D + Y = (Fintype.card (V → Fin k) : ℝ) := by
    have hp := congrArg (Nat.cast (R := ℝ)) (sum_card_levelFinset_add_excludedFinset S)
    rw [Fintype.card_fun, Fintype.card_fin]
    simpa [D, Y] using hp
  have hC_pos : 0 < (Fintype.card (V → Fin k) : ℝ) := by linarith
  have htot : (∑ c : V → Fin k, (correctGuesses S c : ℝ)) =
      ((Fintype.card V : ℝ) / (k : ℝ)) * (D + Y) := by
    have havg := (div_eq_iff hC_pos.ne').mp (avg_correctGuesses_eq_div hk S)
    rwa [← hpart] at havg
  have hWY : W + 2 * Y ≤ ((Fintype.card V : ℝ) / (k : ℝ)) * (D + Y) := by
    linarith [hsplit, hU_sum, hexcl_lb, htot]
  have hYr : ((Fintype.card V : ℝ) / (k : ℝ)) * Y ≤ 2 * Y :=
    mul_le_mul_of_nonneg_right hlt.le hY_nonneg
  rw [div_le_iff₀ hD_pos]
  linarith

end AuxiliaryGraph

/-! ### 3. Double Counting on $H$ and Lower Bound on $|V| / k$ -/

section DoubleCounting

private lemma card_edgeFinset_eq_sum_degree_of_bipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (S : G.HatStrategy (Fin k)) (A : Finset (V → Fin k))
    (hbip : ∀ x y : V → Fin k, (auxGraph S).Adj x y → (x ∈ A ↔ y ∉ A)) :
    #(auxGraph S).edgeFinset = ∑ c ∈ A, (auxGraph S).degree c := by
  have hbij : #(A.sigma fun c ↦ (auxGraph S).neighborFinset c) = #(auxGraph S).edgeFinset := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun e he ↦ ?_)
    · obtain ⟨_, hp2⟩ := Finset.mem_sigma.mp hp
      exact (auxGraph S).mem_edgeFinset.mpr ((auxGraph S).mem_neighborFinset _ _ |>.mp hp2)
    · obtain ⟨hp₁A, hp₁N⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨hp₂A, _⟩ := Finset.mem_sigma.mp hp₂
      have hadj₁ : (auxGraph S).Adj p₁.1 p₁.2 :=
        ((auxGraph S).mem_neighborFinset _ _).mp hp₁N
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · have hp₂_not : p₁.2 ∉ A := (hbip p₁.1 p₁.2 hadj₁).mp hp₁A
        exact False.elim (hp₂_not (h2 ▸ hp₂A))
    · refine Sym2.ind (fun x y he' ↦ ?_) e he
      have hadj : (auxGraph S).Adj x y := (auxGraph S).mem_edgeFinset.mp he'
      by_cases hx : x ∈ A
      · exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨hx,
          ((auxGraph S).mem_neighborFinset x y).mpr hadj⟩, rfl⟩
      · have hy : y ∈ A := by
          by_contra hy
          exact hx ((hbip x y hadj).mpr hy)
        exact ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨hy,
          ((auxGraph S).mem_neighborFinset y x).mpr hadj.symm⟩, Sym2.eq_swap⟩
  rw [← hbij, Finset.card_sigma]
  exact Finset.sum_congr rfl fun c _ ↦ (auxGraph S).card_neighborFinset_eq_degree c

/-- The number of edges of `auxGraph S` equals the sum of degrees over `singleCorrectFinset S`. -/
theorem card_edgeFinset_auxGraph_eq_sum_degree_singleCorrect {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (S : G.HatStrategy (Fin k)) :
    #(auxGraph S).edgeFinset = ∑ c ∈ singleCorrectFinset S, (auxGraph S).degree c := by
  refine card_edgeFinset_eq_sum_degree_of_bipartite S (singleCorrectFinset S) fun x y hadj ↦ ?_
  rcases (auxGraph_adj S x y).mp hadj with h | h
  · exact ⟨fun _ ↦ (auxStep_iff.mp h).2.1, fun _ ↦ (auxStep_iff.mp h).1⟩
  · exact ⟨fun hx ↦ False.elim ((auxStep_iff.mp h).2.1 hx),
      fun hy ↦ False.elim (hy (auxStep_iff.mp h).1)⟩

/-- The number of edges of `auxGraph S` equals the sum of degrees over the complement
`Finset.univ \ singleCorrectFinset S`. -/
theorem card_edgeFinset_auxGraph_eq_sum_degree_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (S : G.HatStrategy (Fin k)) :
    #(auxGraph S).edgeFinset =
      ∑ c' ∈ Finset.univ \ singleCorrectFinset S, (auxGraph S).degree c' := by
  refine card_edgeFinset_eq_sum_degree_of_bipartite S (Finset.univ \ singleCorrectFinset S)
    fun x y hadj ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  rcases (auxGraph_adj S x y).mp hadj with h | h
  · exact ⟨fun hx ↦ False.elim (hx (auxStep_iff.mp h).1),
      fun hy ↦ False.elim (hy (auxStep_iff.mp h).2.1)⟩
  · exact ⟨fun _ ↦ not_not.mpr (auxStep_iff.mp h).1, fun _ ↦ (auxStep_iff.mp h).2.1⟩

/-- Every coloring `c ∈ singleCorrectFinset S` has degree at least `|V| - 1 - G.maxDegree` in
`auxGraph S`. -/
theorem sub_one_sub_maxDegree_le_degree_auxGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {S : G.HatStrategy (Fin k)} {c : V → Fin k}
    (hc : c ∈ singleCorrectFinset S) :
    Fintype.card V - 1 - G.maxDegree ≤ (auxGraph S).degree c := by
  obtain ⟨v, hv_iff⟩ := exists_unique_of_mem_singleCorrect hc
  have hv : S.eval c v = c v := (hv_iff v).mpr rfl
  let N : Finset V := Finset.univ.filter fun u : V ↦ u ≠ v ∧ ¬ G.Adj u v
  have hN_card : Fintype.card V - 1 - G.maxDegree ≤ #N := by
    let closedN : Finset V := insert v (G.neighborFinset v)
    have hN_eq : N = Finset.univ \ closedN := by
      ext u
      simp [N, closedN, G.adj_comm]
    have hclosed_card : #closedN = 1 + G.degree v := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        G.card_neighborFinset_eq_degree v, add_comm]
    have hsdiff : #(Finset.univ \ closedN) = Fintype.card V - #closedN := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ closedN), Finset.card_univ]
    have hdeg_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    rw [hN_eq, hsdiff, hclosed_card]
    omega
  let cu : V → (V → Fin k) := fun u x ↦ if x = u then S.eval c u else c x
  have hcu_mem : ∀ u ∈ N, cu u ∈ (auxGraph S).neighborFinset c := by
    intro u hu
    obtain ⟨hu_ne, hu_nadj⟩ := (Finset.mem_filter.mp hu).2
    have hv_cu : S.eval (cu u) v = cu u v := by
      have heval_v : S.eval (cu u) v = S.eval c v :=
        S.eval_eq_of_eqOn_neighborSet fun w hadj ↦ by
          have hwu : w ≠ u := fun h ↦ hu_nadj (h ▸ hadj.symm)
          simp [cu, hwu]
      rw [heval_v, hv]
      simp [cu, hu_ne.symm]
    have hu_cu : S.eval (cu u) u = cu u u := by
      have heval_u : S.eval (cu u) u = S.eval c u :=
        S.eval_eq_of_eqOn_neighborSet fun w hadj ↦ by
          have hwu : w ≠ u := (G.ne_of_adj hadj).symm
          simp [cu, hwu]
      rw [heval_u]
      simp [cu]
    have hcu_notMem : cu u ∉ singleCorrectFinset S := by
      rw [mem_singleCorrectFinset_iff, correctGuesses_def]
      have hgt : 1 < #(Finset.univ.filter fun x : V ↦ S.eval (cu u) x = cu u x) :=
        Finset.one_lt_card_iff.mpr ⟨u, v,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_cu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_cu⟩, hu_ne⟩
      omega
    have hadj : (auxGraph S).Adj c (cu u) :=
      (auxGraph_adj_of_mem_singleCorrect hc hv hcu_notMem).mpr
        ⟨u, ⟨hu_ne, hu_nadj⟩, fun w hw ↦ by simp [cu, hw], hu_cu⟩
    exact ((auxGraph S).mem_neighborFinset c (cu u)).mpr hadj
  have hcu_inj : Set.InjOn cu (N : Set V) := by
    intro u₁ hu₁ u₂ _ heq
    by_contra hne
    have hval := congrFun heq u₁
    simp only [cu, ↓reduceIte, hne] at hval
    have hu₁_v : u₁ = v := (hv_iff u₁).mp hval
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2.1 hu₁_v
  have hle_deg : #N ≤ (auxGraph S).degree c := by
    rw [← (auxGraph S).card_neighborFinset_eq_degree c]
    exact Finset.card_le_card_of_injOn cu hcu_mem hcu_inj
  exact hN_card.trans hle_deg

/-- Every coloring `c' ∈ levelFinset S i` with `i ≠ 1` has degree at most `i * (k - 1)` in
`auxGraph S`. -/
theorem degree_auxGraph_le_mul_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : G.HatStrategy (Fin k)} {i : ℕ} (hi : i ≠ 1) {c' : V → Fin k}
    (hc' : c' ∈ levelFinset S i) :
    (auxGraph S).degree c' ≤ i * (k - 1) := by
  have hcorr : correctGuesses S c' = i := correctGuesses_eq_of_mem_levelFinset hc'
  have hc'_not : c' ∉ singleCorrectFinset S := by
    rw [mem_singleCorrectFinset_iff, hcorr]
    exact hi
  let R' : Finset V := Finset.univ.filter fun u : V ↦ S.eval c' u = c' u
  have hR'_card : #R' = i := by
    simpa [R', correctGuesses_def] using hcorr
  let P : Finset (Σ _u : V, Fin k) := R'.sigma fun u ↦ (Finset.univ : Finset (Fin k)).erase (c' u)
  let upd : (Σ _u : V, Fin k) → (V → Fin k) := fun p w ↦ if w = p.1 then p.2 else c' w
  have hsub : (auxGraph S).neighborFinset c' ⊆ P.image upd := by
    intro c hc
    have hadj : (auxGraph S).Adj c' c := ((auxGraph S).mem_neighborFinset c' c).mp hc
    have hstep : AuxStep S c c' := by
      rcases (auxGraph_adj S c' c).mp hadj with h | h
      · exact False.elim (hc'_not (auxStep_iff.mp h).1)
      · exact h
    obtain ⟨hc_mem, _, u, _, hw_eq, hu_corr⟩ := auxStep_iff.mp hstep
    have hcu_ne : c u ≠ c' u := by
      intro heq
      have hcc' : c = c' := funext fun w ↦ by
        by_cases hw : w = u
        · exact hw ▸ heq
        · exact hw_eq w hw
      exact hc'_not (hcc' ▸ hc_mem)
    have hp_mem : (⟨u, c u⟩ : Σ _v : V, Fin k) ∈ P :=
      Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_corr⟩,
        Finset.mem_erase.mpr ⟨hcu_ne, Finset.mem_univ (c u)⟩⟩
    refine Finset.mem_image.mpr ⟨⟨u, c u⟩, hp_mem, funext fun w ↦ ?_⟩
    by_cases hw : w = u
    · simp [upd, hw]
    · simp [upd, hw, hw_eq w hw]
  have hP_card : #P = i * (k - 1) := by
    rw [Finset.card_sigma]
    calc ∑ u ∈ R', #((Finset.univ : Finset (Fin k)).erase (c' u))
        = ∑ _u ∈ R', (k - 1) :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      _ = i * (k - 1) := by
          rw [Finset.sum_const, hR'_card, smul_eq_mul]
  calc (auxGraph S).degree c'
      = #((auxGraph S).neighborFinset c') := ((auxGraph S).card_neighborFinset_eq_degree c').symm
    _ ≤ #(P.image upd) := Finset.card_le_card hsub
    _ ≤ #P := Finset.card_image_le
    _ = i * (k - 1) := hP_card

/-- Double-counting lower and upper bounds on `#(auxGraph S).edgeFinset` for any winning strategy
`S`. -/
theorem double_counting_edgeFinset_auxGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {S : G.HatStrategy (Fin k)} (hS : S.IsWinning) :
    (Fintype.card V - 1 - G.maxDegree) * #(singleCorrectFinset S) ≤ #(auxGraph S).edgeFinset ∧
      #(auxGraph S).edgeFinset ≤
        ∑ i ∈ Finset.Icc 2 (Fintype.card V), i * (k - 1) * #(levelFinset S i) := by
  refine ⟨?_, ?_⟩
  · rw [card_edgeFinset_auxGraph_eq_sum_degree_singleCorrect S]
    calc (Fintype.card V - 1 - G.maxDegree) * #(singleCorrectFinset S)
        = ∑ _c ∈ singleCorrectFinset S, (Fintype.card V - 1 - G.maxDegree) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ singleCorrectFinset S, (auxGraph S).degree c :=
          Finset.sum_le_sum fun c hc ↦ sub_one_sub_maxDegree_le_degree_auxGraph hc
  · rw [card_edgeFinset_auxGraph_eq_sum_degree_compl S]
    let B := (Finset.Icc 2 (Fintype.card V)).biUnion (levelFinset S)
    have hB_sub : B ⊆ Finset.univ \ singleCorrectFinset S := by
      intro c' hc'
      obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.mp hc'
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hcorr : correctGuesses S c' = i := correctGuesses_eq_of_mem_levelFinset hci
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ c', ?_⟩
      rw [mem_singleCorrectFinset_iff, hcorr]
      omega
    have hzero : ∀ c' ∈ Finset.univ \ singleCorrectFinset S, c' ∉ B →
        (auxGraph S).degree c' = 0 := by
      intro c' hc' hnotB
      by_contra hdeg
      have h1 : 1 ≤ correctGuesses S c' := one_le_correctGuesses_of_isWinning hS c'
      have hne1 : correctGuesses S c' ≠ 1 := by
        simpa using (Finset.mem_sdiff.mp hc').2
      have h2 : 2 ≤ correctGuesses S c' := by omega
      have hn : correctGuesses S c' ≤ Fintype.card V := correctGuesses_le_card S c'
      have hmem : c' ∈ B := Finset.mem_biUnion.mpr
        ⟨correctGuesses S c', Finset.mem_Icc.mpr ⟨h2, hn⟩,
          (mem_levelFinset_of_two_le h2 hn).mpr ⟨rfl, hdeg⟩⟩
      exact hnotB hmem
    rw [← Finset.sum_subset hB_sub hzero,
      Finset.sum_biUnion fun i hi j hj hne ↦ pairwiseDisjoint_levelFinset S _ hi hj hne]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_ne1 : i ≠ 1 := by
      have hi2 := (Finset.mem_Icc.mp hi).1
      omega
    calc ∑ c' ∈ levelFinset S i, (auxGraph S).degree c'
        ≤ ∑ _c' ∈ levelFinset S i, i * (k - 1) :=
          Finset.sum_le_sum fun c' hc' ↦ degree_auxGraph_le_mul_sub_one hi_ne1 hc'
      _ = i * (k - 1) * #(levelFinset S i) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma cast_sub_one_sub_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Fintype.card V - 1 - G.maxDegree : ℕ) : ℝ) =
      (Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hmax : G.maxDegree ≤ Fintype.card V - 1 :=
    G.maxDegree_le_of_forall_degree_le (Fintype.card V - 1) fun v ↦
      Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  rw [Nat.cast_sub hmax, Nat.cast_sub hn, Nat.cast_one]

private lemma Icc_one_eq_insert_Icc_two {n : ℕ} (hn : 1 ≤ n) :
    Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- For `1 < k` and a winning strategy `S`, dividing the double-counting bound by `k - 1` yields
`|X_1| * ((|V| - 1 - Δ) / (k - 1)) ≤ ∑_{i=2}^{|V|} i * |X_i|`. -/
theorem mul_div_sub_one_le_weighted_tail_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 < k) {S : G.HatStrategy (Fin k)} (hS : S.IsWinning) :
    (#(singleCorrectFinset S) : ℝ) *
        (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 1)) ≤
      ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ) := by
  have hneV : Nonempty V := hS.nonempty ⟨0, by omega⟩
  obtain ⟨hlb, hub⟩ := double_counting_edgeFinset_auxGraph hS
  have hnat : (Fintype.card V - 1 - G.maxDegree) * #(singleCorrectFinset S) ≤
      ∑ i ∈ Finset.Icc 2 (Fintype.card V), i * (k - 1) * #(levelFinset S i) := hlb.trans hub
  have hreal : (((Fintype.card V - 1 - G.maxDegree : ℕ) : ℝ)) * (#(singleCorrectFinset S) : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) *
        ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ) := by
    have hcast : ((∑ i ∈ Finset.Icc 2 (Fintype.card V), i * (k - 1) * #(levelFinset S i) : ℕ) : ℝ) =
        ((k - 1 : ℕ) : ℝ) *
          ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [← hcast]
    exact_mod_cast hnat
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [cast_sub_one_sub_maxDegree G, hk1] at hreal
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hk_pos]
  linarith

/-- Lower bound on the weighted level-set sum $\sum_{i=1}^{n} i |X_i|$ in terms of
$\sum_{i=1}^{n} |X_i|$ and $\frac{1}{2} |X_1| \frac{n - 1 - \Delta}{k - 1}$ for `1 < k`. -/
theorem sum_card_levelFinset_add_half_le_weighted_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 < k) {S : G.HatStrategy (Fin k)} (hS : S.IsWinning) :
    (∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(levelFinset S i) : ℝ)) +
        (1 / 2 : ℝ) * (#(singleCorrectFinset S) : ℝ) *
          (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 1)) ≤
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ) := by
  have hneV : Nonempty V := hS.nonempty ⟨0, by omega⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 (Fintype.card V) := by simp
  have htail := mul_div_sub_one_le_weighted_tail_sum hk hS
  have hdiff : (∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ)) -
      (∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(levelFinset S i) : ℝ)) =
      ∑ i ∈ Finset.Icc 2 (Fintype.card V), ((i : ℝ) - 1) * (#(levelFinset S i) : ℝ) := by
    rw [← Finset.sum_sub_distrib, Icc_one_eq_insert_Icc_two hn, Finset.sum_insert h1not,
      Nat.cast_one, one_mul, sub_self, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hhalf : (1 / 2 : ℝ) *
        (∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ)) ≤
      ∑ i ∈ Finset.Icc 2 (Fintype.card V), ((i : ℝ) - 1) * (#(levelFinset S i) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hc_nn : (0 : ℝ) ≤ (#(levelFinset S i) : ℝ) := Nat.cast_nonneg _
    have hcoef : (1 / 2 : ℝ) * (i : ℝ) ≤ (i : ℝ) - 1 := by linarith
    calc (1 / 2 : ℝ) * ((i : ℝ) * (#(levelFinset S i) : ℝ))
        = ((1 / 2 : ℝ) * (i : ℝ)) * (#(levelFinset S i) : ℝ) := by ring
      _ ≤ ((i : ℝ) - 1) * (#(levelFinset S i) : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef hc_nn
  linarith

/-- Whenever `0 < k`, `S` is winning, and `|V| / k < 2`, the total cardinality of the active level
sets $\sum_{i=1}^{n} |X_i|$ is bounded above by $|X_1| / (2 - |V| / k)$. -/
theorem sum_card_levelFinset_le_card_singleCorrect_div {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 0 < k) {S : G.HatStrategy (Fin k)} (hS : S.IsWinning)
    (hlt : (Fintype.card V : ℝ) / (k : ℝ) < 2) :
    ∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(levelFinset S i) : ℝ) ≤
      (#(singleCorrectFinset S) : ℝ) / (2 - (Fintype.card V : ℝ) / (k : ℝ)) := by
  have hneV : Nonempty V := hS.nonempty ⟨0, hk⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 (Fintype.card V) := by simp
  set S₁ : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(levelFinset S i) : ℝ)
  set T : ℝ := ∑ i ∈ Finset.Icc 2 (Fintype.card V), (#(levelFinset S i) : ℝ)
  set W : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ)
  set X₁ : ℝ := (#(singleCorrectFinset S) : ℝ)
  have hS₁_split : S₁ = X₁ + T := by
    simp only [S₁, T, X₁, Icc_one_eq_insert_Icc_two hn, Finset.sum_insert h1not, levelFinset_one]
  have hW_lb : X₁ + 2 * T ≤ W := by
    simp only [W, X₁, Icc_one_eq_insert_Icc_two hn, Finset.sum_insert h1not, levelFinset_one,
      Nat.cast_one, one_mul]
    have h2T : 2 * T ≤ ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ) := by
      simp only [T, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      exact mul_le_mul_of_nonneg_right hi2 (Nat.cast_nonneg _)
    linarith
  have hS₁_pos : 0 < S₁ := by
    dsimp only [S₁]
    exact_mod_cast pos_sum_card_levelFinset_of_div_lt_two hk hS hlt
  have hW_ub : W ≤ ((Fintype.card V : ℝ) / (k : ℝ)) * S₁ :=
    (div_le_iff₀ hS₁_pos).mp (weighted_sum_div_sum_le_card_div hk hS hlt)
  have hden_pos : 0 < 2 - (Fintype.card V : ℝ) / (k : ℝ) := by linarith
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Piecewise lower bound on `|V| / k` for any graph `G` admitting a winning `k`-color strategy `S`
with `1 < k`. -/
theorem min_two_one_add_le_card_div {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 < k) {S : G.HatStrategy (Fin k)} (hS : S.IsWinning) :
    min 2 (1 + (2 - (Fintype.card V : ℝ) / (k : ℝ)) *
        ((1 / 2 : ℝ) * (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 1)))) ≤
      (Fintype.card V : ℝ) / (k : ℝ) := by
  by_cases hlt : (Fintype.card V : ℝ) / (k : ℝ) < 2
  · refine (min_le_right 2 _).trans ?_
    have hk0 : 0 < k := by omega
    have hneV : Nonempty V := hS.nonempty ⟨0, hk0⟩
    have hnum_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ) := by
      rw [← cast_sub_one_sub_maxDegree G]
      exact Nat.cast_nonneg _
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      linarith
    set α : ℝ := (1 / 2 : ℝ) * (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 1))
    have hα_nn : 0 ≤ α := by positivity
    set S₁ : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(levelFinset S i) : ℝ)
    set W : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(levelFinset S i) : ℝ)
    set X₁ : ℝ := (#(singleCorrectFinset S) : ℝ)
    set r : ℝ := (Fintype.card V : ℝ) / (k : ℝ)
    have hS₁_pos : 0 < S₁ := by
      dsimp only [S₁]
      exact_mod_cast pos_sum_card_levelFinset_of_div_lt_two hk0 hS hlt
    have hden_pos : 0 < 2 - r := by linarith
    have h36 : S₁ * (2 - r) ≤ X₁ :=
      (le_div_iff₀ hden_pos).mp (sum_card_levelFinset_le_card_singleCorrect_div hk0 hS hlt)
    have hmul : (S₁ * (2 - r)) * α ≤ X₁ * α := mul_le_mul_of_nonneg_right h36 hα_nn
    have h35 : S₁ + X₁ * α ≤ W := by
      have h := sum_card_levelFinset_add_half_le_weighted_sum hk hS
      linarith [show (1 / 2 : ℝ) * X₁ *
          (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 1)) = X₁ * α by ring]
    have h22 : W ≤ r * S₁ :=
      (div_le_iff₀ hS₁_pos).mp (weighted_sum_div_sum_le_card_div hk0 hS hlt)
    have hprod : S₁ * (1 + (2 - r) * α) ≤ S₁ * r := by
      calc S₁ * (1 + (2 - r) * α)
          = S₁ + (S₁ * (2 - r)) * α := by ring
        _ ≤ S₁ + X₁ * α := by linarith
        _ ≤ W := h35
        _ ≤ r * S₁ := h22
        _ = S₁ * r := mul_comm r S₁
    exact le_of_mul_le_mul_left hprod hS₁_pos
  · exact (min_le_left 2 _).trans (not_lt.mp hlt)

/-- Piecewise lower bound on `|V| / k` whenever `G.HasWinningStrategy k` holds with `1 < k`. -/
theorem min_two_one_add_le_card_div_of_hasWinningStrategy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 < k)
    (hwin : G.HasWinningStrategy k) :
    min 2 (1 + (2 - (Fintype.card V : ℝ) / (k : ℝ)) *
        ((1 / 2 : ℝ) * (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 1)))) ≤
      (Fintype.card V : ℝ) / (k : ℝ) := by
  obtain ⟨_, S, hS⟩ := SimpleGraph.hasWinningStrategy_iff.mp hwin
  exact min_two_one_add_le_card_div hk hS

end DoubleCounting

end Papers.arxiv_2607_07994
