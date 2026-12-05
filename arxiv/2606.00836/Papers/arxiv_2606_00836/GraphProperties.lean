module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Nguyen, Tung T. Nguyen, "On gcd-graphs
   over matrix rings", arXiv:2606.00836, https://arxiv.org/abs/2606.00836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2606_00836.DistanceAndDiameter

import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian

/-!
# Bipartiteness and Hamiltonicity of Matrix Gcd-Graphs

Formalization of Section 3.4 of Dung Nguyen and
Tung T. Nguyen, *On gcd-graphs over matrix rings*
(`involve-final.tex`), establishing:

* Constructive triangle (`3`-clique) and `3`-cycle witnesses in `Matrix.gcdGraph n F I` via the
  rank normal form `A = Matrix.rankNormalForm F n n k` decomposed as `A = B + C` with
  `rank(A) = rank(B) = rank(C) = k`, yielding the triangle `{A, B, 0}`.
* Non-bipartiteness of every nonempty matrix gcd-graph on `n × n` matrices over any field `F` for
  `2 ≤ n`, formulated for a single rank membership, a `Finset ℕ` of ranks, a strictly increasing
  tuple `k : Fin r → ℕ`, an abstract `Ring.IsGcdGraph` generating set, and `IsBipartiteWith`.
* Hamiltonicity of every nonempty matrix gcd-graph on `n × n` matrices over any finite field `F`
  for `2 ≤ n`, combining `16 ≤ Fintype.card (Matrix (Fin n) (Fin n) F)`, connectedness, and
  Marušič's theorem for finite abelian Cayley graphs.
* Sharpness counterexamples (`I = ∅` and `(n, |F|, I) = (1, 2, {1})`) together with joint
  positive verification in $M_3(\mathbb{Z}/2\mathbb{Z})$ with $I = \{1, 2\}$ and
  $M_2(\mathbb{Z}/2\mathbb{Z})$ with $I = \{1\}$.

## Main declarations

* **Constructive triangle and `3`-cycle witnesses**:
  `Matrix.exists_rankNormalForm_triangle_adj_gcdGraph`, `Matrix.exists_triangle_gcdGraph`,
  `Matrix.exists_three_cycle_gcdGraph`.
* **Non-bipartiteness**: `Matrix.not_isBipartite_gcdGraph_of_mem`,
  `Matrix.not_isBipartite_gcdGraph`, `Matrix.not_isBipartite_gcdGraph_strictMono`,
  `Matrix.not_isBipartite_addCayley_of_isGcdGraph`, `Matrix.not_isBipartiteWith_gcdGraph`.
* **Hamiltonicity**: `Matrix.sixteen_le_card_matrix`, `Matrix.isHamiltonian_gcdGraph`,
  `Matrix.isHamiltonian_gcdGraph_strictMono`, `Matrix.isHamiltonian_addCayley_of_isGcdGraph`.
* **Sharpness counterexamples and joint positive witnesses**:
  `Matrix.isBipartite_gcdGraph_empty`, `Matrix.connected_gcdGraph_fin_one_zmod_two_singleton_one`,
  `Matrix.isBipartite_gcdGraph_fin_one_zmod_two_singleton_one`,
  `Matrix.not_isHamiltonian_gcdGraph_empty`,
  `Matrix.not_isHamiltonian_gcdGraph_fin_one_zmod_two_singleton_one`,
  `Matrix.gcdGraph_fin_three_zmod_two_one_two_witness`,
  `Matrix.gcdGraph_fin_two_zmod_two_singleton_one_witness`.

## Source correspondence

* `involve-final.tex`:
  - Section 3.4:
  - Theorem 3.15:
    `Matrix.exists_rankNormalForm_triangle_adj_gcdGraph`, `Matrix.exists_triangle_gcdGraph`,
    `Matrix.exists_three_cycle_gcdGraph`, `Matrix.not_isBipartite_gcdGraph_of_mem`,
    `Matrix.not_isBipartite_gcdGraph`, `Matrix.not_isBipartite_gcdGraph_strictMono`,
    `Matrix.not_isBipartite_addCayley_of_isGcdGraph`, `Matrix.not_isBipartiteWith_gcdGraph`.
  - Theorem 3.16:
    `Matrix.sixteen_le_card_matrix`, `Matrix.isHamiltonian_gcdGraph`,
    `Matrix.isHamiltonian_gcdGraph_strictMono`, `Matrix.isHamiltonian_addCayley_of_isGcdGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00836

namespace Matrix

open _root_.Matrix

/-! ### Section 1: Triangle and Three-Cycle Witnesses -/

section TriangleWitnesses

/-- Constructive triangle-adjacency witness in `Matrix.gcdGraph n F I`: when `2 ≤ n`, `k ∈ I`,
and `1 ≤ k ≤ n`, setting `A = Matrix.rankNormalForm F n n k` yields a matrix `B` such that
`A`, `B`, and `0` are pairwise adjacent in `Matrix.gcdGraph n F I`. -/
theorem exists_rankNormalForm_triangle_adj_gcdGraph {n k : ℕ} {F : Type*} [Field F]
    {I : Set ℕ} (hn : 2 ≤ n) (hkI : k ∈ I) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ B : Matrix (Fin n) (Fin n) F,
      let A : Matrix (Fin n) (Fin n) F := rankNormalForm F n n k
      (gcdGraph n F I).Adj A B ∧ (gcdGraph n F I).Adj A 0 ∧ (gcdGraph n F I).Adj B 0 := by
  let A : Matrix (Fin n) (Fin n) F := rankNormalForm F n n k
  have hA : A.rank = k := rankNormalForm_rank (le_min hkn hkn)
  obtain ⟨f, hf, hsum⟩ := exists_sum_rank_eq_of_le hn hkn (le_refl 2) A (by rw [hA]; omega)
  let B : Matrix (Fin n) (Fin n) F := f 0
  let C : Matrix (Fin n) (Fin n) F := f 1
  have hB : B.rank = k := hf 0
  have hC : C.rank = k := hf 1
  have hAB_sub : A - B = C := by
    have hBC : B + C = A := by simpa [B, C, Fin.sum_univ_two] using hsum
    rw [← hBC, add_sub_cancel_left]
  have hAneB : A ≠ B := by
    intro hEq
    rw [hEq, sub_self] at hAB_sub
    rw [← hAB_sub, Matrix.rank_zero] at hC
    omega
  have hAne0 : A ≠ 0 := by
    intro hEq
    rw [hEq, Matrix.rank_zero] at hA
    omega
  have hBne0 : B ≠ 0 := by
    intro hEq
    rw [hEq, Matrix.rank_zero] at hB
    omega
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [gcdGraph_adj, hAB_sub, hC]
    exact ⟨hAneB, hkI⟩
  · rw [gcdGraph_adj, sub_zero, hA]
    exact ⟨hAne0, hkI⟩
  · rw [gcdGraph_adj, sub_zero, hB]
    exact ⟨hBne0, hkI⟩

/-- Every matrix gcd-graph `Matrix.gcdGraph n F I` with `2 ≤ n` and some `k ∈ I` satisfying
`1 ≤ k ≤ n` contains a `3`-clique (`{A, B, 0}` with `A = Matrix.rankNormalForm F n n k`). -/
theorem exists_triangle_gcdGraph {n k : ℕ} {F : Type*} [Field F] {I : Set ℕ}
    (hn : 2 ≤ n) (hkI : k ∈ I) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ s : Finset (Matrix (Fin n) (Fin n) F), (gcdGraph n F I).IsNClique 3 s := by
  classical
  obtain ⟨B, hAB, hA0, hB0⟩ := exists_rankNormalForm_triangle_adj_gcdGraph (F := F) hn hkI hk1 hkn
  exact ⟨{rankNormalForm F n n k, B, 0}, SimpleGraph.is3Clique_triple_iff.mpr ⟨hAB, hA0, hB0⟩⟩

/-- Constructive `3`-cycle witness in `Matrix.gcdGraph n F I`: when `2 ≤ n`, `k ∈ I`, and
`1 ≤ k ≤ n`, there exists a cycle `w` of length `3` based at `0` passing through
`Matrix.rankNormalForm F n n k` and `B`. -/
theorem exists_three_cycle_gcdGraph {n k : ℕ} {F : Type*} [Field F] {I : Set ℕ}
    (hn : 2 ≤ n) (hkI : k ∈ I) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ w : (gcdGraph n F I).Walk (0 : Matrix (Fin n) (Fin n) F) 0,
      w.IsCycle ∧ w.length = 3 := by
  obtain ⟨B, hAB, hA0, hB0⟩ := exists_rankNormalForm_triangle_adj_gcdGraph (F := F) hn hkI hk1 hkn
  let A : Matrix (Fin n) (Fin n) F := rankNormalForm F n n k
  have hAB_ne : A ≠ B := hAB.ne
  have hA0_ne : A ≠ 0 := hA0.ne
  let p : (gcdGraph n F I).Walk A 0 :=
    SimpleGraph.Walk.cons hAB (SimpleGraph.Walk.cons hB0 SimpleGraph.Walk.nil)
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hAB_ne, hA0_ne⟩, hB0.ne⟩
  have hedge : s((0 : Matrix (Fin n) (Fin n) F), A) ∉ p.edges := by
    simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, not_or]
    refine ⟨?_, ?_⟩
    · exact ⟨fun ⟨h1, _⟩ ↦ hA0.ne h1.symm, fun ⟨h1, _⟩ ↦ hB0.ne h1.symm⟩
    · exact ⟨fun ⟨h1, _⟩ ↦ hB0.ne h1.symm, fun ⟨_, h2⟩ ↦ hAB.ne h2⟩
  refine ⟨SimpleGraph.Walk.cons hA0.symm p, ?_, rfl⟩
  exact (SimpleGraph.Walk.cons_isCycle_iff p hA0.symm).mpr ⟨hp, hedge⟩

end TriangleWitnesses

/-! ### Section 2: Non-Bipartiteness of Matrix Gcd-Graphs -/

section NonBipartite

/-- If `2 ≤ n` and `I : Set ℕ` contains some `k` with `1 ≤ k ≤ n`, then
`Matrix.gcdGraph n F I` is not bipartite. -/
theorem not_isBipartite_gcdGraph_of_mem {n k : ℕ} {F : Type*} [Field F] {I : Set ℕ}
    (hn : 2 ≤ n) (hkI : k ∈ I) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ¬ (gcdGraph n F I).IsBipartite := by
  intro hbip
  obtain ⟨s, hs⟩ := exists_triangle_gcdGraph (F := F) hn hkI hk1 hkn
  exact (hbip.cliqueFree (by omega : 2 < 3)) s hs

/-- For `2 ≤ n`, any nonempty finset `I : Finset ℕ` with `∀ k ∈ I, 1 ≤ k ∧ k ≤ n` defines a
non-bipartite matrix gcd-graph `Matrix.gcdGraph n F (I : Set ℕ)`. -/
theorem not_isBipartite_gcdGraph {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hIne : I.Nonempty) (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n) :
    ¬ (gcdGraph n F (I : Set ℕ)).IsBipartite := by
  obtain ⟨k, hk⟩ := hIne
  exact not_isBipartite_gcdGraph_of_mem hn (Finset.mem_coe.mpr hk) (hI k hk).1 (hI k hk).2

/-- Strictly increasing tuple form of non-bipartiteness for `Matrix.gcdGraph n F (Set.range k)`:
for `2 ≤ n`, `1 ≤ r`, `StrictMono k`, and `∀ i, 1 ≤ k i ∧ k i ≤ n`, the graph is not bipartite.
-/
theorem not_isBipartite_gcdGraph_strictMono {n r : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hr : 1 ≤ r) (k : Fin r → ℕ) (hk_mono : StrictMono k)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ n) :
    ¬ (gcdGraph n F (Set.range k)).IsBipartite := by
  classical
  let I : Finset ℕ := Finset.univ.image k
  have hcoe : (I : Set ℕ) = Set.range k := by simp [I]
  have hcard : I.card = r := by
    rw [Finset.card_image_of_injective _ hk_mono.injective, Finset.card_univ, Fintype.card_fin]
  have hIne : I.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hr)
  have hI : ∀ m ∈ I, 1 ≤ m ∧ m ≤ n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
    exact hk i
  rw [← hcoe]
  exact not_isBipartite_gcdGraph hn I hIne hI

/-- Abstract `Ring.IsGcdGraph` form of non-bipartiteness: for `2 ≤ n`, every nonempty generating
set `S ⊆ Matrix (Fin n) (Fin n) F` satisfying `Ring.IsGcdGraph S` yields a non-bipartite Cayley
graph `SimpleGraph.addCayley S`. -/
theorem not_isBipartite_addCayley_of_isGcdGraph {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) {S : Set (Matrix (Fin n) (Fin n) F)}
    (hS : Ring.IsGcdGraph S) (hSne : S.Nonempty) :
    ¬ (SimpleGraph.addCayley S).IsBipartite := by
  obtain ⟨I, hI, rfl⟩ := (isGcdGraph_iff_exists_finset_Icc S).mp hS
  obtain ⟨A, hA⟩ := hSne
  rw [mem_gcdGenSet] at hA
  rw [← gcdGraph_def]
  exact not_isBipartite_gcdGraph hn I ⟨A.rank, hA⟩ hI

/-- Explicit vertex-bipartition form of non-bipartiteness: for `2 ≤ n`, nonempty `I : Finset ℕ`,
and `∀ k ∈ I, 1 ≤ k ∧ k ≤ n`, `Matrix.gcdGraph n F (I : Set ℕ)` admits no bipartition
`IsBipartiteWith s t`. -/
theorem not_isBipartiteWith_gcdGraph {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hIne : I.Nonempty) (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n) :
    ¬ ∃ s t : Set (Matrix (Fin n) (Fin n) F), (gcdGraph n F (I : Set ℕ)).IsBipartiteWith s t := by
  rw [← SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
  exact not_isBipartite_gcdGraph hn I hIne hI

end NonBipartite

/-! ### Section 3: Hamiltonicity of Matrix Gcd-Graphs -/

section Hamiltonian

/-- Over any finite field `F` and for `2 ≤ n`, the matrix ring `Matrix (Fin n) (Fin n) F` has at
least `16` elements. -/
theorem sixteen_le_card_matrix {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) :
    16 ≤ Fintype.card (Matrix (Fin n) (Fin n) F) := by
  rw [← Nat.card_eq_fintype_card, card_matrix, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnn : 4 ≤ n * n := Nat.mul_le_mul hn hn
  calc
    16 = 2 ^ 4 := by norm_num
    _ ≤ Fintype.card F ^ 4 := Nat.pow_le_pow_left hF 4
    _ ≤ Fintype.card F ^ (n * n) := Nat.pow_le_pow_right Fintype.card_pos hnn

/-- Over any finite field `F`, for `2 ≤ n`, nonempty `I : Finset ℕ`, and
`∀ k ∈ I, 1 ≤ k ∧ k ≤ n`, the matrix gcd-graph `Matrix.gcdGraph n F (I : Set ℕ)` is Hamiltonian.
-/
theorem isHamiltonian_gcdGraph {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hIne : I.Nonempty) (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n) :
    (gcdGraph n F (I : Set ℕ)).IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card (Matrix (Fin n) (Fin n) F) :=
    (by omega : 3 ≤ 16).trans (sixteen_le_card_matrix hn)
  have hconn : (SimpleGraph.addCayley (gcdGenSet n F (I : Set ℕ))).Connected := by
    rw [← gcdGraph_def]
    exact connected_gcdGraph hn I hIne hI
  rw [gcdGraph_def]
  exact SimpleGraph.addCayley_isHamiltonian_of_connected hcard hconn

/-- Strictly increasing tuple form of Hamiltonicity for `Matrix.gcdGraph n F (Set.range k)`:
over any finite field `F`, for `2 ≤ n`, `1 ≤ r`, `StrictMono k`, and `∀ i, 1 ≤ k i ∧ k i ≤ n`,
the matrix gcd-graph is Hamiltonian. -/
theorem isHamiltonian_gcdGraph_strictMono {n r : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hn : 2 ≤ n) (hr : 1 ≤ r) (k : Fin r → ℕ) (hk_mono : StrictMono k)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ n) :
    (gcdGraph n F (Set.range k)).IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card (Matrix (Fin n) (Fin n) F) :=
    (by omega : 3 ≤ 16).trans (sixteen_le_card_matrix hn)
  have hconn : (SimpleGraph.addCayley (gcdGenSet n F (Set.range k))).Connected := by
    rw [← gcdGraph_def]
    exact connected_gcdGraph_strictMono hn hr k hk_mono hk
  rw [gcdGraph_def]
  exact SimpleGraph.addCayley_isHamiltonian_of_connected hcard hconn

/-- Abstract `Ring.IsGcdGraph` form of Hamiltonicity: over any finite field `F`, for `2 ≤ n`,
every nonempty generating set `S ⊆ Matrix (Fin n) (Fin n) F` satisfying `Ring.IsGcdGraph S`
yields a Hamiltonian Cayley graph `SimpleGraph.addCayley S`. -/
theorem isHamiltonian_addCayley_of_isGcdGraph {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hn : 2 ≤ n) {S : Set (Matrix (Fin n) (Fin n) F)}
    (hS : Ring.IsGcdGraph S) (hSne : S.Nonempty) :
    (SimpleGraph.addCayley S).IsHamiltonian := by
  obtain ⟨I, hI, rfl⟩ := (isGcdGraph_iff_exists_finset_Icc S).mp hS
  obtain ⟨A, hA⟩ := hSne
  rw [mem_gcdGenSet] at hA
  rw [← gcdGraph_def]
  exact isHamiltonian_gcdGraph hn I ⟨A.rank, hA⟩ hI

end Hamiltonian

/-! ### Section 4: Sharpness Counterexamples and Joint Positive Witnesses -/

section Witnesses

private lemma gcdGenSet_empty_eq_empty (n : ℕ) (F : Type*) [Field F] :
    gcdGenSet n F ∅ = ∅ := by
  ext A
  simp

private lemma card_matrix_fin_one_zmod_two :
    Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2)) = 2 := by
  rw [← Nat.card_eq_fintype_card, card_matrix, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, ZMod.card]
  norm_num

/-- Sharpness counterexample for nonemptiness: for any `n : ℕ` and field `F`, the empty-rank-set
matrix gcd-graph `Matrix.gcdGraph n F ∅` is the bottom graph and hence bipartite. -/
theorem isBipartite_gcdGraph_empty (n : ℕ) (F : Type*) [Field F] :
    (gcdGraph n F ∅).IsBipartite := by
  rw [gcdGraph_def, gcdGenSet_empty_eq_empty, SimpleGraph.addCayley_empty]
  exact SimpleGraph.IsBipartite.bot _

/-- In `M_1(ZMod 2)`, `Matrix.gcdGraph 1 (ZMod 2) {1}` is connected (isomorphic to `K_2`), showing
that connectedness holds even when `2 ≤ n` fails. -/
theorem connected_gcdGraph_fin_one_zmod_two_singleton_one :
    (gcdGraph 1 (ZMod 2) {1}).Connected := by
  refine ⟨fun A B ↦ ?_⟩
  by_cases hAB : A = B
  · subst hAB
    exact SimpleGraph.Reachable.refl A
  · refine SimpleGraph.Adj.reachable ?_
    rw [gcdGraph_adj]
    refine ⟨hAB, ?_⟩
    have hne0 : (A - B) 0 0 ≠ 0 := by
      intro h0
      apply hAB
      exact sub_eq_zero.mp (Matrix.ext fun i j ↦ by
        fin_cases i
        fin_cases j
        exact h0)
    have h1 : A - B = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      have hz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact hz _ hne0
    rw [h1, Matrix.rank_one, Fintype.card_fin]
    rfl

/-- Sharpness counterexample for `2 ≤ n`: `Matrix.gcdGraph 1 (ZMod 2) {1}` has `2` vertices and
is therefore bipartite despite having a nonempty gcd-graph generating set. -/
theorem isBipartite_gcdGraph_fin_one_zmod_two_singleton_one :
    (gcdGraph 1 (ZMod 2) {1}).IsBipartite := by
  have h := (gcdGraph 1 (ZMod 2) {1}).colorable_of_fintype
  rwa [card_matrix_fin_one_zmod_two] at h

/-- Sharpness counterexample for nonemptiness in Hamiltonicity: over any finite field `F` with
`1 ≤ n`, `Matrix.gcdGraph n F ∅` is the empty graph on at least `2` vertices and is not
Hamiltonian. -/
theorem not_isHamiltonian_gcdGraph_empty {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hn : 1 ≤ n) :
    ¬ (gcdGraph n F ∅).IsHamiltonian := by
  rw [gcdGraph_def, gcdGenSet_empty_eq_empty, SimpleGraph.addCayley_empty]
  refine SimpleGraph.not_isHamiltonian_bot_of_card_ne_one ?_
  rw [← Nat.card_eq_fintype_card, card_matrix, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnn : 1 ≤ n * n := Nat.mul_le_mul hn hn
  have hpow : 2 ≤ Fintype.card F ^ (n * n) := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ Fintype.card F ^ 1 := Nat.pow_le_pow_left hF 1
      _ ≤ Fintype.card F ^ (n * n) := Nat.pow_le_pow_right Fintype.card_pos hnn
  omega

/-- Sharpness counterexample for `2 ≤ n` in Hamiltonicity: `Matrix.gcdGraph 1 (ZMod 2) {1}` has
`2` vertices and is therefore not Hamiltonian despite being connected. -/
theorem not_isHamiltonian_gcdGraph_fin_one_zmod_two_singleton_one :
    ¬ (gcdGraph 1 (ZMod 2) {1}).IsHamiltonian :=
  SimpleGraph.not_isHamiltonian_of_card_eq_two card_matrix_fin_one_zmod_two

/-- Joint positive witness in `M_3(ZMod 2)` with `I = {1, 2}` (satisfying `2 < 3` and
`1 ≤ I.card ≤ 3 - 1`): `Matrix.gcdGenSet 3 (ZMod 2) {1, 2}` is a nonempty gcd-graph generating
set, and `Matrix.gcdGraph 3 (ZMod 2) {1, 2}` is `343`-regular, connected, of diameter `2`, not
bipartite, and Hamiltonian. -/
theorem gcdGraph_fin_three_zmod_two_one_two_witness :
    Ring.IsGcdGraph (gcdGenSet 3 (ZMod 2) ({1, 2} : Set ℕ)) ∧
      (gcdGenSet 3 (ZMod 2) ({1, 2} : Set ℕ)).Nonempty ∧
      (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).IsRegularOfDegree 343 ∧
      (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).Connected ∧
      (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).diam = 2 ∧
      ¬ (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).IsBipartite ∧
      (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).IsHamiltonian := by
  let I : Finset ℕ := {1, 2}
  have hcoe : (I : Set ℕ) = ({1, 2} : Set ℕ) := by simp [I]
  have hIne : I.Nonempty := ⟨1, by simp [I]⟩
  have hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ 3 := fun k hk ↦ by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  have hI_pos : 1 ≤ I.card := by decide
  have hI_lt : I.card ≤ 3 - 1 := by decide
  have hgcd : Ring.IsGcdGraph (gcdGenSet 3 (ZMod 2) ({1, 2} : Set ℕ)) :=
    gcdGenSet_isGcdGraph fun k hk ↦ by rw [← hcoe] at hk; exact (hI k (Finset.mem_coe.mp hk)).1
  have hne : (gcdGenSet 3 (ZMod 2) ({1, 2} : Set ℕ)).Nonempty :=
    ⟨rankNormalForm (ZMod 2) 3 3 1, by
      rw [mem_gcdGenSet, rankNormalForm_rank (by decide)]
      simp⟩
  have hdeg_rat :
      ((∑ k ∈ I, (rankFinset (Fin 3) (Fin 3) (ZMod 2) k).card : ℕ) : ℚ) = ((343 : ℕ) : ℚ) := by
    rw [card_gcdGenFinset_eq_sum_prod_rat, Finset.sum_pair (by decide), ZMod.card]
    norm_num [Finset.prod_range_succ]
  have hdeg_nat : ∑ k ∈ I, (rankFinset (Fin 3) (Fin 3) (ZMod 2) k).card = 343 :=
    Nat.cast_injective hdeg_rat
  have hreg : (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).IsRegularOfDegree 343 := by
    rw [← hcoe, ← hdeg_nat]
    exact isRegularOfDegree_gcdGraph I fun k hk ↦ (hI k hk).1
  have hconn : (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).Connected := by
    rw [← hcoe]
    exact connected_gcdGraph (by omega) I hIne hI
  have hdiam : (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).diam = 2 := by
    rw [← hcoe, diam_gcdGraph_eq (by omega) I hI_pos hI_lt hI]
    have hmax : I.max' (Finset.card_pos.mp hI_pos) = 2 := by simp [I]
    rw [hmax]
    norm_num
  have hnbip : ¬ (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).IsBipartite := by
    rw [← hcoe]
    exact not_isBipartite_gcdGraph (by omega) I hIne hI
  have hham : (gcdGraph 3 (ZMod 2) ({1, 2} : Set ℕ)).IsHamiltonian := by
    rw [← hcoe]
    exact isHamiltonian_gcdGraph (by omega) I hIne hI
  exact ⟨hgcd, hne, hreg, hconn, hdiam, hnbip, hham⟩

/-- Concrete positive witness in `M_2(ZMod 2)` with `I = {1}` (boundary dimension `n = 2`,
`I.card = 1 = 2 - 1`): `Matrix.gcdGenSet 2 (ZMod 2) {1}` is a nonempty gcd-graph generating set,
and `Matrix.gcdGraph 2 (ZMod 2) {1}` is `9`-regular, connected, of diameter `2`, not bipartite,
and Hamiltonian. -/
theorem gcdGraph_fin_two_zmod_two_singleton_one_witness :
    Ring.IsGcdGraph (gcdGenSet 2 (ZMod 2) ({1} : Set ℕ)) ∧
      (gcdGenSet 2 (ZMod 2) ({1} : Set ℕ)).Nonempty ∧
      (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).IsRegularOfDegree 9 ∧
      (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).Connected ∧
      (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).diam = 2 ∧
      ¬ (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).IsBipartite ∧
      (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).IsHamiltonian := by
  let I : Finset ℕ := {1}
  have hcoe : (I : Set ℕ) = ({1} : Set ℕ) := by simp [I]
  have hIne : I.Nonempty := ⟨1, by simp [I]⟩
  have hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ 2 := fun k hk ↦ by
    simp only [I, Finset.mem_singleton] at hk
    omega
  have hI_pos : 1 ≤ I.card := by decide
  have hI_lt : I.card ≤ 2 - 1 := by decide
  have hgcd : Ring.IsGcdGraph (gcdGenSet 2 (ZMod 2) ({1} : Set ℕ)) :=
    gcdGenSet_isGcdGraph fun k hk ↦ by rw [← hcoe] at hk; exact (hI k (Finset.mem_coe.mp hk)).1
  have hne : (gcdGenSet 2 (ZMod 2) ({1} : Set ℕ)).Nonempty :=
    ⟨rankNormalForm (ZMod 2) 2 2 1, by
      rw [mem_gcdGenSet, rankNormalForm_rank (by decide)]
      simp⟩
  have hreg : (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).IsRegularOfDegree 9 := by
    have hsum : ∑ k ∈ I, (rankFinset (Fin 2) (Fin 2) (ZMod 2) k).card = 9 := by
      simp [I, card_rankFinset_fin_two_zmod_two_one]
    rw [← hcoe, ← hsum]
    exact isRegularOfDegree_gcdGraph I fun k hk ↦ (hI k hk).1
  have hconn : (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).Connected := by
    rw [← hcoe]
    exact connected_gcdGraph (by omega) I hIne hI
  have hdiam : (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).diam = 2 := by
    rw [← hcoe, diam_gcdGraph_eq (by omega) I hI_pos hI_lt hI, Finset.max'_singleton]
    norm_num
  have hnbip : ¬ (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).IsBipartite := by
    rw [← hcoe]
    exact not_isBipartite_gcdGraph (by omega) I hIne hI
  have hham : (gcdGraph 2 (ZMod 2) ({1} : Set ℕ)).IsHamiltonian := by
    rw [← hcoe]
    exact isHamiltonian_gcdGraph (by omega) I hIne hI
  exact ⟨hgcd, hne, hreg, hconn, hdiam, hnbip, hham⟩

end Witnesses

end Matrix

end Papers.arxiv_2606_00836
