module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.Hypergraph.Basic

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

/-!
# Preliminaries on Strongly Regular Graphs, Seidel Switching, and Two-Graphs

Formalizes Section 2 (Preliminaries) of Koichi Inoue, "An alternative construction of the
$G_2(2)$-graph" (`arXiv:2601.12235`, `G2_2_graph_Construction.tex`, lines 66–114) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers from
Mathlib, TauCeti, and PaperLib:

1. **Proper strongly regular graphs (`IsProperSRGWith`)**: `G.IsSRGWith n k ℓ μ` together with
   `G ≠ ⊤` and `G ≠ ⊥`, with isomorphism invariance (`IsProperSRGWith.iso_iff`).
2. **Lemma 2.1 (`IsProperSRGWith.compl` and `IsProperSRGWith.compl_param_int_eq`)**:
   complementation on proper strongly regular graphs and exact `ℤ`-cast bounds guarding `ℕ`
   subtraction underflow.
3. **Adjacency matrix equations `(*)` & `(**)` (`IsProperSRGWith.adjMatrix_sq_eq`,
   `IsProperSRGWith.adjMatrix_mul_allOnes`, `IsProperSRGWith.allOnes_mul_adjMatrix`)** and the
   full converse equivalence (`isProperSRGWith_of_adjMatrix_eq`,
   `isProperSRGWith_iff_adjMatrix_eq`).
4. **Seidel matrices, switching, and Lemma 2.2 (`switchingDiag`,
   `seidelMatrix_seidelSwitch_paper`, `IsRegularOfDegree.seidelMatrix_mul_allOnes`,
   `IsRegularOfDegree.allOnes_mul_seidelMatrix`)**.
5. **Regular two-graphs (`IsRegularTwoGraph`), Lemma 2.3
   (`toTwoGraph_eq_iff_isSeidelSwitchingEquiv_paper`), and
   `isRegularTwoGraph_of_isProperSRGWith`**.
6. **Non-vacuity witnesses** on `cycleGraph 5` and a disjoint pair of triangles on `Fin 6`.
-/

public section

namespace Papers.arxiv_2601_12235

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Proper Strongly Regular Graphs and Lemma 2.1 -/

section ProperSRG

/-- A graph `G` is a **proper strongly regular graph** with parameters `(n, k, ℓ, μ)` if it is
strongly regular (`G.IsSRGWith n k ℓ μ`) and is neither complete (`G ≠ ⊤`) nor null (`G ≠ ⊥`). -/
def IsProperSRGWith {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k ℓ μ : ℕ) : Prop :=
  G.IsSRGWith n k ℓ μ ∧ G ≠ ⊤ ∧ G ≠ ⊥

/-- Definitional unfolding of `IsProperSRGWith`. -/
theorem isProperSRGWith_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k ℓ μ : ℕ) :
    IsProperSRGWith G n k ℓ μ = (G.IsSRGWith n k ℓ μ ∧ G ≠ ⊤ ∧ G ≠ ⊥) := by
  rfl

/-- Equivalence characterization of `IsProperSRGWith`. -/
@[simp, grind =]
theorem isProperSRGWith_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} :
    IsProperSRGWith G n k ℓ μ ↔ G.IsSRGWith n k ℓ μ ∧ G ≠ ⊤ ∧ G ≠ ⊥ := by
  rw [isProperSRGWith_def]

/-- Underlying `SimpleGraph.IsSRGWith` proof from `IsProperSRGWith`. -/
theorem IsProperSRGWith.isSRGWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : IsProperSRGWith G n k ℓ μ) :
    G.IsSRGWith n k ℓ μ := hG.1

/-- A proper strongly regular graph is not complete. -/
theorem IsProperSRGWith.ne_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : IsProperSRGWith G n k ℓ μ) : G ≠ ⊤ := hG.2.1

/-- A proper strongly regular graph is not null. -/
theorem IsProperSRGWith.ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : IsProperSRGWith G n k ℓ μ) : G ≠ ⊥ := hG.2.2

private lemma exists_adj_of_ne_bot {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊥) :
    ∃ u v : V, G.Adj u v := by
  by_contra h
  push Not at h
  exact hne (by ext u v; simp [h u v])

private lemma exists_ne_not_adj_of_ne_top {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h
  push Not at h
  exact hne (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

private lemma iso_ne_top_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G ≠ ⊤ ↔ H ≠ ⊤ := by
  constructor
  · intro hne htop
    apply hne
    ext u v
    simp only [top_adj]
    refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
    have h1 : (⊤ : SimpleGraph W).Adj (φ u) (φ v) := (top_adj _ _).mpr (φ.injective.ne huv)
    rw [← htop] at h1
    exact φ.map_adj_iff.mp h1
  · intro hne htop
    apply hne
    ext u v
    simp only [top_adj]
    refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
    have h1 : (⊤ : SimpleGraph V).Adj (φ.symm u) (φ.symm v) :=
      (top_adj _ _).mpr (φ.symm.injective.ne huv)
    rw [← htop] at h1
    simpa using φ.symm.map_adj_iff.mp h1

private lemma iso_ne_bot_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G ≠ ⊥ ↔ H ≠ ⊥ := by
  constructor
  · intro hne hbot
    apply hne
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    have h1 : H.Adj (φ u) (φ v) := φ.map_adj_iff.mpr hadj
    have h2 : ¬ (⊥ : SimpleGraph W).Adj (φ u) (φ v) := by simp
    exact h2 (hbot ▸ h1)
  · intro hne hbot
    apply hne
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    have h1 : G.Adj (φ.symm u) (φ.symm v) := φ.symm.map_adj_iff.mpr hadj
    have h2 : ¬ (⊥ : SimpleGraph V).Adj (φ.symm u) (φ.symm v) := by simp
    exact h2 (hbot ▸ h1)

/-- Graph isomorphisms preserve and reflect `IsProperSRGWith`. -/
theorem IsProperSRGWith.iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) {n k ℓ μ : ℕ} :
    IsProperSRGWith G n k ℓ μ ↔ IsProperSRGWith H n k ℓ μ := by
  simp only [isProperSRGWith_iff, φ.isSRGWith_iff, iso_ne_top_iff φ, iso_ne_bot_iff φ]

/-- The complement of a proper strongly regular graph with parameters `(n, k, ℓ, μ)` is a
proper strongly regular graph with parameters
`(n, n - k - 1, n - (2 * k - μ) - 2, n - (2 * k - ℓ))`. -/
theorem IsProperSRGWith.compl {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : IsProperSRGWith G n k ℓ μ) :
    IsProperSRGWith Gᶜ n (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) := by
  refine ⟨hG.isSRGWith.compl, ?_, ?_⟩
  · intro htop
    apply hG.ne_bot
    calc G = Gᶜᶜ := (compl_compl G).symm
      _ = ⊤ᶜ := by rw [htop]
      _ = ⊥ := compl_top
  · intro hbot
    apply hG.ne_top
    calc G = Gᶜᶜ := (compl_compl G).symm
      _ = ⊥ᶜ := by rw [hbot]
      _ = ⊤ := compl_bot

/-- Parameter inequalities and exact `ℤ`-cast identities for strongly regular graph complements,
guarding natural-number subtraction underflow in
`(n - k - 1, n - (2 * k - μ) - 2, n - (2 * k - ℓ))`. -/
theorem IsProperSRGWith.compl_param_int_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : IsProperSRGWith G n k ℓ μ) :
    2 ≤ n ∧ k + 1 ≤ n ∧ μ ≤ k ∧ 2 * k - μ + 2 ≤ n ∧ ℓ ≤ k ∧ 2 * k - ℓ ≤ n ∧
      ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - k - 1 ∧
      ((n - (2 * k - μ) - 2 : ℕ) : ℤ) = (n : ℤ) - 2 * k + μ - 2 ∧
      ((n - (2 * k - ℓ) : ℕ) : ℤ) = (n : ℤ) - 2 * k + ℓ := by
  classical
  obtain ⟨u₀, v₀, hne₀, hnadj₀⟩ := exists_ne_not_adj_of_ne_top hG.ne_top
  obtain ⟨u₁, v₁, hadj₁⟩ := exists_adj_of_ne_bot hG.ne_bot
  have h2n : 2 ≤ n := by
    have hsub : ({u₀, v₀} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hcard_pair : (#({u₀, v₀} : Finset V)) = 2 := Finset.card_pair hne₀
    have hle := Finset.card_le_card hsub
    rw [hcard_pair, Finset.card_univ, hG.isSRGWith.card] at hle
    exact hle
  have hk1n : k + 1 ≤ n := by
    have hsub : G.neighborFinset u₀ ⊆ Finset.univ \ {u₀, v₀} := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ w, ?_⟩
      rw [SimpleGraph.mem_neighborFinset] at hw
      rintro (rfl | rfl)
      · exact G.loopless.irrefl w hw
      · exact hnadj₀ hw
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hG.isSRGWith.regular u₀,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hG.isSRGWith.card,
      Finset.card_pair hne₀] at hle
    omega
  have hμk : μ ≤ k := by
    rw [← hG.isSRGWith.of_not_adj hne₀ hnadj₀, ← hG.isSRGWith.regular u₀]
    exact G.card_commonNeighbors_le_degree_left u₀ v₀
  have h2kμn : 2 * k - μ + 2 ≤ n := by
    have hsub : G.neighborFinset u₀ ∪ G.neighborFinset v₀ ⊆ Finset.univ \ {u₀, v₀} := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ w, ?_⟩
      rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      rintro (rfl | rfl)
      · rcases hw with h | h
        · exact G.loopless.irrefl w h
        · exact hnadj₀ h.symm
      · rcases hw with h | h
        · exact hnadj₀ h
        · exact G.loopless.irrefl w h
    have hle := Finset.card_le_card hsub
    rw [hG.isSRGWith.card_neighborFinset_union_of_not_adj hne₀ hnadj₀,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hG.isSRGWith.card,
      Finset.card_pair hne₀] at hle
    omega
  have hℓk : ℓ ≤ k := by
    rw [← hG.isSRGWith.of_adj u₁ v₁ hadj₁, ← hG.isSRGWith.regular u₁]
    exact G.card_commonNeighbors_le_degree_left u₁ v₁
  have h2kℓn : 2 * k - ℓ ≤ n := by
    have hle := Finset.card_le_univ (G.neighborFinset u₁ ∪ G.neighborFinset v₁)
    rw [hG.isSRGWith.card_neighborFinset_union_of_adj hadj₁, hG.isSRGWith.card] at hle
    exact hle
  refine ⟨h2n, hk1n, hμk, h2kμn, hℓk, h2kℓn, ?_, ?_, ?_⟩ <;> omega

end ProperSRG

/-! ### 2. Adjacency Matrix Equations `(*)` & `(**)` and Converse -/

section AdjMatrixEq

private lemma compl_adjMatrix_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    Gᶜ.adjMatrix R = AssociationScheme.allOnes V R - 1 - G.adjMatrix R := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [adjMatrix_apply]
  · by_cases hadj : G.Adj u v <;>
      simp [adjMatrix_apply, compl_adj, Matrix.one_apply_ne huv, huv, hadj]

/-- Equation `(*)` for a proper strongly regular graph:
`A ^ 2 = k • 1 + ℓ • A + μ • (J - 1 - A)`. -/
theorem IsProperSRGWith.adjMatrix_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (R : Type*) [Ring R]
    (hG : IsProperSRGWith G n k ℓ μ) :
    G.adjMatrix R ^ 2 =
      (k : R) • 1 + (ℓ : R) • G.adjMatrix R +
        (μ : R) • (AssociationScheme.allOnes V R - 1 - G.adjMatrix R) := by
  have hsq := hG.isSRGWith.matrix_eq (α := R)
  rw [compl_adjMatrix_eq G R, ← Nat.cast_smul_eq_nsmul R k, ← Nat.cast_smul_eq_nsmul R ℓ,
    ← Nat.cast_smul_eq_nsmul R μ] at hsq
  exact hsq

/-- Left regularity equation from `(**)` for a `k`-regular graph: `A * J = k • J`. -/
theorem IsRegularOfDegree.adjMatrix_mul_allOnes {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (R : Type*) [Semiring R] (hG : G.IsRegularOfDegree k) :
    G.adjMatrix R * AssociationScheme.allOnes V R = (k : R) • AssociationScheme.allOnes V R := by
  ext u v
  rw [Matrix.mul_apply, Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul, mul_one]
  have hterm : ∀ w : V, G.adjMatrix R u w * AssociationScheme.allOnes V R w v =
      if G.Adj u w then (1 : R) else 0 := fun w ↦ by
    by_cases hw : G.Adj u w <;> simp [adjMatrix_apply, hw]
  simp_rw [hterm, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun w ↦ G.Adj u w).card = k := by
    simpa [← G.card_neighborFinset_eq_degree, neighborFinset_def] using hG u
  rw [hcard]

/-- Right regularity equation from `(**)` for a `k`-regular graph: `J * A = k • J`. -/
theorem IsRegularOfDegree.allOnes_mul_adjMatrix {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (R : Type*) [Semiring R] (hG : G.IsRegularOfDegree k) :
    AssociationScheme.allOnes V R * G.adjMatrix R = (k : R) • AssociationScheme.allOnes V R := by
  ext u v
  rw [Matrix.mul_apply, Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul, mul_one]
  have hterm : ∀ w : V, AssociationScheme.allOnes V R u w * G.adjMatrix R w v =
      if G.Adj v w then (1 : R) else 0 := fun w ↦ by
    by_cases hw : G.Adj v w <;> simp [adjMatrix_apply, adj_comm, hw]
  simp_rw [hterm, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun w ↦ G.Adj v w).card = k := by
    simpa [← G.card_neighborFinset_eq_degree, neighborFinset_def] using hG v
  rw [hcard]

/-- Equation `(**)`, first half: `A * J = k • J`. -/
theorem IsProperSRGWith.adjMatrix_mul_allOnes {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (R : Type*) [Semiring R]
    (hG : IsProperSRGWith G n k ℓ μ) :
    G.adjMatrix R * AssociationScheme.allOnes V R = (k : R) • AssociationScheme.allOnes V R := by
  simpa [AssociationScheme.allOnes_def] using hG.isSRGWith.adjMatrix_mul_allOnes R

/-- Equation `(**)`, second half: `J * A = k • J`. -/
theorem IsProperSRGWith.allOnes_mul_adjMatrix {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (R : Type*) [Semiring R]
    (hG : IsProperSRGWith G n k ℓ μ) :
    AssociationScheme.allOnes V R * G.adjMatrix R = (k : R) • AssociationScheme.allOnes V R := by
  simpa [AssociationScheme.allOnes_def] using hG.isSRGWith.allOnes_mul_adjMatrix R

private lemma adjMatrix_sq_apply_eq_card_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Semiring R] (u v : V) :
    (G.adjMatrix R ^ 2) u v = (Fintype.card (G.commonNeighbors u v) : R) := by
  rw [adjMatrix_pow_apply_eq_card_walk]
  exact congrArg (Nat.cast : ℕ → R) (@Fintype.card_congr _ _ (G.fintypeSetWalkLength u v 2) _
    (G.walkLengthTwoEquivCommonNeighbors u v))

/-- Converse of the matrix characterization: a non-complete, non-null graph on `n` vertices whose
adjacency matrix over a characteristic-zero ring satisfies `(*)` and `(**)` is a proper strongly
regular graph with parameters `(n, k, ℓ, μ)`. -/
theorem isProperSRGWith_of_adjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*} [Ring R] [CharZero R]
    {n k ℓ μ : ℕ} (hne_top : G ≠ ⊤) (hne_bot : G ≠ ⊥) (hcard : Fintype.card V = n)
    (hsq : G.adjMatrix R ^ 2 =
      (k : R) • 1 + (ℓ : R) • G.adjMatrix R +
        (μ : R) • (AssociationScheme.allOnes V R - 1 - G.adjMatrix R))
    (hmul : G.adjMatrix R * AssociationScheme.allOnes V R =
        (k : R) • AssociationScheme.allOnes V R ∧
      AssociationScheme.allOnes V R * G.adjMatrix R =
        (k : R) • AssociationScheme.allOnes V R) :
    IsProperSRGWith G n k ℓ μ := by
  refine ⟨⟨hcard, ?_, ?_, ?_⟩, hne_top, hne_bot⟩
  · intro u
    have hmul_uv := congrArg (fun M : Matrix V V R ↦ M u u) hmul.1
    rw [Matrix.mul_apply, Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul,
      mul_one] at hmul_uv
    have hterm : ∀ w : V, G.adjMatrix R u w * AssociationScheme.allOnes V R w u =
        if G.Adj u w then (1 : R) else 0 := fun w ↦ by
      by_cases hw : G.Adj u w <;> simp [adjMatrix_apply, hw]
    simp_rw [hterm, Finset.sum_boole] at hmul_uv
    have hdeg_cast : (G.degree u : R) = (k : R) := by
      simpa [← G.card_neighborFinset_eq_degree, neighborFinset_def] using hmul_uv
    exact Nat.cast_injective hdeg_cast
  · intro u v huv
    have hne : u ≠ v := huv.ne
    have hsq_uv := congrArg (fun M : Matrix V V R ↦ M u v) hsq
    rw [adjMatrix_sq_apply_eq_card_commonNeighbors] at hsq_uv
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      AssociationScheme.allOnes_apply, Matrix.one_apply_ne hne, adjMatrix_apply, huv, ↓reduceIte,
      smul_eq_mul, mul_zero, zero_add, mul_one, sub_zero, sub_self, add_zero] at hsq_uv
    exact Nat.cast_injective hsq_uv
  · intro u v hne hnadj
    have hsq_uv := congrArg (fun M : Matrix V V R ↦ M u v) hsq
    rw [adjMatrix_sq_apply_eq_card_commonNeighbors] at hsq_uv
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      AssociationScheme.allOnes_apply, Matrix.one_apply_ne hne, adjMatrix_apply, hnadj,
      ↓reduceIte, smul_eq_mul, mul_zero, zero_add, sub_zero, mul_one] at hsq_uv
    exact Nat.cast_injective hsq_uv

/-- Full matrix equivalence characterizing proper strongly regular graphs via non-completeness,
non-nullness, vertex count `n`, `(*)`, and `(**)` over any characteristic-zero ring `R`. -/
theorem isProperSRGWith_iff_adjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [Ring R] [CharZero R]
    {n k ℓ μ : ℕ} :
    IsProperSRGWith G n k ℓ μ ↔
      G ≠ ⊤ ∧ G ≠ ⊥ ∧ Fintype.card V = n ∧
      G.adjMatrix R ^ 2 =
        (k : R) • 1 + (ℓ : R) • G.adjMatrix R +
          (μ : R) • (AssociationScheme.allOnes V R - 1 - G.adjMatrix R) ∧
      G.adjMatrix R * AssociationScheme.allOnes V R =
        (k : R) • AssociationScheme.allOnes V R ∧
      AssociationScheme.allOnes V R * G.adjMatrix R =
        (k : R) • AssociationScheme.allOnes V R := by
  refine ⟨fun hG ↦ ⟨hG.ne_top, hG.ne_bot, hG.isSRGWith.card, hG.adjMatrix_sq_eq R,
    hG.adjMatrix_mul_allOnes R, hG.allOnes_mul_adjMatrix R⟩, ?_⟩
  rintro ⟨hne_top, hne_bot, hcard, hsq, hmul₁, hmul₂⟩
  exact isProperSRGWith_of_adjMatrix_eq hne_top hne_bot hcard hsq ⟨hmul₁, hmul₂⟩

end AdjMatrixEq

/-! ### 3. Seidel Matrix, Switching, and Lemma 2.2 -/

section SeidelSwitching

variable {V : Type*}

/-- Diagonal switching matrix `D` with `(x, x)`-entry `-1` for `x ∈ Y` and `+1` for `x ∉ Y`. -/
def switchingDiag (Y : Set V) [DecidablePred (· ∈ Y)] (R : Type*) [Ring R] [DecidableEq V] :
    Matrix V V R :=
  Matrix.diagonal (fun x ↦ if x ∈ Y then (-1 : R) else 1)

/-- Definitional unfolding of `switchingDiag`. -/
theorem switchingDiag_def (Y : Set V) [DecidablePred (· ∈ Y)] (R : Type*) [Ring R]
    [DecidableEq V] :
    switchingDiag Y R = Matrix.diagonal (fun x ↦ if x ∈ Y then (-1 : R) else 1) := by
  rfl

/-- Entrywise formula for `switchingDiag`. -/
@[simp, grind =]
theorem switchingDiag_apply (Y : Set V) [DecidablePred (· ∈ Y)] (R : Type*) [Ring R]
    [DecidableEq V] (x y : V) :
    switchingDiag Y R x y = if x = y then (if x ∈ Y then (-1 : R) else 1) else 0 := by
  simp [switchingDiag_def, Matrix.diagonal_apply]

/-- Diagonal entries of `switchingDiag`. -/
theorem switchingDiag_apply_self (Y : Set V) [DecidablePred (· ∈ Y)] (R : Type*) [Ring R]
    [DecidableEq V] (x : V) :
    switchingDiag Y R x x = if x ∈ Y then (-1 : R) else 1 := by
  simp

/-- `switchingDiag` is an involution (`D * D = 1`). -/
@[simp]
theorem switchingDiag_mul_self [Fintype V] (Y : Set V) [DecidablePred (· ∈ Y)] (R : Type*)
    [Ring R] [DecidableEq V] :
    switchingDiag Y R * switchingDiag Y R = 1 := by
  rw [switchingDiag_def, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ Y <;> simp [hx]
  · simp [hxy]

/-- `switchingDiag` is symmetric. -/
@[simp]
theorem switchingDiag_transpose (Y : Set V) [DecidablePred (· ∈ Y)] (R : Type*) [Ring R]
    [DecidableEq V] :
    (switchingDiag Y R)ᵀ = switchingDiag Y R := by
  rw [switchingDiag_def, Matrix.diagonal_transpose]

/-- Complementing the switching subset negates `switchingDiag`. -/
theorem switchingDiag_compl (Y : Set V) [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Yᶜ)]
    (R : Type*) [Ring R] [DecidableEq V] :
    switchingDiag Yᶜ R = -switchingDiag Y R := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ Y <;> simp [hx]
  · simp [hxy]

/-- Switching a graph `G` with respect to `Y` conjugates its Seidel matrix `S` by the diagonal
`±1` matrix `D = switchingDiag Y R` (`-1` on `Y`, `+1` outside `Y`):
`S(G.seidelSwitch Y) = D * S(G) * D`. -/
theorem seidelMatrix_seidelSwitch_paper [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Set V) [DecidablePred (· ∈ Y)]
    (R : Type*) [Ring R] :
    (G.seidelSwitch Y).seidelMatrix R =
      switchingDiag Y R * G.seidelMatrix R * switchingDiag Y R := by
  rw [SimpleGraph.seidelMatrix_seidelSwitch]
  have hdiag : Matrix.diagonal (fun x ↦ if x ∈ Y then (1 : R) else -1) = -switchingDiag Y R := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x ∈ Y <;> simp [hx]
    · simp [hxy]
  rw [hdiag, neg_mul, mul_neg, neg_mul, neg_neg]

/-- Seidel matrix expressed as the difference `A(Gᶜ) - A(G)`. -/
theorem seidelMatrix_eq_sub [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Ring R] :
    G.seidelMatrix R = Gᶜ.adjMatrix R - G.adjMatrix R := by
  rw [seidelMatrix_def, compl_adjMatrix_eq, two_smul]
  abel

/-- Recovering `2 • A(G)` from the Seidel matrix: `2 • A(G) = J - 1 - S(G)`. -/
theorem two_smul_adjMatrix_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Ring R] :
    (2 : R) • G.adjMatrix R = AssociationScheme.allOnes V R - 1 - G.seidelMatrix R := by
  rw [seidelMatrix_def]
  abel

/-- Square of the all-ones matrix: `J * J = |V| • J`. -/
theorem allOnes_mul_allOnes [Fintype V] (R : Type*) [Semiring R] :
    AssociationScheme.allOnes V R * AssociationScheme.allOnes V R =
      (Fintype.card V : R) • AssociationScheme.allOnes V R := by
  ext u v
  simp [Matrix.mul_apply]

/-- For a `k`-regular graph `G`, `S(G) * J = (|V| - 1 - 2 * k) • J`. -/
theorem IsRegularOfDegree.seidelMatrix_mul_allOnes [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (R : Type*) [Ring R]
    (hG : G.IsRegularOfDegree k) :
    G.seidelMatrix R * AssociationScheme.allOnes V R =
      ((Fintype.card V : R) - 1 - 2 * (k : R)) • AssociationScheme.allOnes V R := by
  rw [seidelMatrix_def, sub_mul, sub_mul, one_mul, allOnes_mul_allOnes,
    two_smul R (G.adjMatrix R), add_mul, IsRegularOfDegree.adjMatrix_mul_allOnes R hG,
    ← add_smul, ← two_mul, sub_smul, sub_smul, one_smul]

/-- For a `k`-regular graph `G`, `J * S(G) = (|V| - 1 - 2 * k) • J`. -/
theorem IsRegularOfDegree.allOnes_mul_seidelMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (R : Type*) [Ring R]
    (hG : G.IsRegularOfDegree k) :
    AssociationScheme.allOnes V R * G.seidelMatrix R =
      ((Fintype.card V : R) - 1 - 2 * (k : R)) • AssociationScheme.allOnes V R := by
  rw [seidelMatrix_def, mul_sub, mul_sub, mul_one, allOnes_mul_allOnes,
    two_smul R (G.adjMatrix R), mul_add, IsRegularOfDegree.allOnes_mul_adjMatrix R hG,
    ← add_smul, ← two_mul, sub_smul, sub_smul, one_smul]

/-- For a proper strongly regular graph `G` with parameters `(n, k, ℓ, μ)`,
`S(G) * J = (n - 1 - 2 * k) • J`. -/
theorem IsProperSRGWith.seidelMatrix_mul_allOnes [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (R : Type*) [Ring R]
    (hG : IsProperSRGWith G n k ℓ μ) :
    G.seidelMatrix R * AssociationScheme.allOnes V R =
      ((n : R) - 1 - 2 * (k : R)) • AssociationScheme.allOnes V R := by
  rw [← hG.isSRGWith.card]
  exact IsRegularOfDegree.seidelMatrix_mul_allOnes R hG.isSRGWith.regular

/-- For a proper strongly regular graph `G` with parameters `(n, k, ℓ, μ)`,
`J * S(G) = (n - 1 - 2 * k) • J`. -/
theorem IsProperSRGWith.allOnes_mul_seidelMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (R : Type*) [Ring R]
    (hG : IsProperSRGWith G n k ℓ μ) :
    AssociationScheme.allOnes V R * G.seidelMatrix R =
      ((n : R) - 1 - 2 * (k : R)) • AssociationScheme.allOnes V R := by
  rw [← hG.isSRGWith.card]
  exact IsRegularOfDegree.allOnes_mul_seidelMatrix R hG.isSRGWith.regular

end SeidelSwitching

/-! ### 4. Regular Two-Graphs and Lemma 2.3 -/

section TwoGraphs

/-- A `3`-uniform hypergraph `H` is a **regular two-graph** if it is a two-graph (`H.IsTwoGraph`)
and its block set `H.edges` forms a `2-(|V|, 3, λ)` BIBD for some `λ`. -/
def IsRegularTwoGraph {V : Type*} [Fintype V] (H : TauCeti.UniformHypergraph 3 V) : Prop :=
  H.IsTwoGraph ∧ ∃ lam : ℕ, H.edges.IsBIBD (Fintype.card V) 3 lam

/-- Definitional unfolding of `IsRegularTwoGraph`. -/
theorem isRegularTwoGraph_def {V : Type*} [Fintype V] (H : TauCeti.UniformHypergraph 3 V) :
    IsRegularTwoGraph H = (H.IsTwoGraph ∧ ∃ lam : ℕ, H.edges.IsBIBD (Fintype.card V) 3 lam) := by
  rfl

/-- Equivalence characterization of `IsRegularTwoGraph`. -/
@[simp, grind =]
theorem isRegularTwoGraph_iff {V : Type*} [Fintype V] {H : TauCeti.UniformHypergraph 3 V} :
    IsRegularTwoGraph H ↔ H.IsTwoGraph ∧ ∃ lam : ℕ, H.edges.IsBIBD (Fintype.card V) 3 lam := by
  rw [isRegularTwoGraph_def]

/-- Underlying `IsTwoGraph` property of a regular two-graph. -/
theorem IsRegularTwoGraph.isTwoGraph {V : Type*} [Fintype V] {H : TauCeti.UniformHypergraph 3 V}
    (hH : IsRegularTwoGraph H) : H.IsTwoGraph := hH.1

/-- Underlying `2-(|V|, 3, λ)` BIBD witness of a regular two-graph. -/
theorem IsRegularTwoGraph.exists_isBIBD {V : Type*} [Fintype V]
    {H : TauCeti.UniformHypergraph 3 V} (hH : IsRegularTwoGraph H) :
    ∃ lam : ℕ, H.edges.IsBIBD (Fintype.card V) 3 lam := hH.2

/-- Two graphs `G₁` and `G₂` on `V` have the same associated two-graph if and only if they are
Seidel switching equivalent. -/
theorem toTwoGraph_eq_iff_isSeidelSwitchingEquiv_paper {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) :
    G₁.toTwoGraph = G₂.toTwoGraph ↔ G₁.IsSeidelSwitchingEquiv G₂ :=
  SimpleGraph.toTwoGraph_eq_iff_isSeidelSwitchingEquiv

private lemma card_toTwoGraph_edges_filter_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    #(G.toTwoGraph.edges.filter ({x, y} ⊆ ·)) =
      #((Finset.univ \ {x, y}).filter fun z ↦ ({x, y, z} : Finset V) ∈ G.toTwoGraph.edges) := by
  refine (Finset.card_bij (fun z _ ↦ ({x, y, z} : Finset V)) ?_ ?_ ?_).symm
  · intro z hz
    rw [Finset.mem_filter, Finset.mem_sdiff] at hz
    rw [Finset.mem_filter]
    refine ⟨hz.2, ?_⟩
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    tauto
  · intro z₁ hz₁ z₂ hz₂ hEq
    rw [Finset.mem_filter, Finset.mem_sdiff] at hz₁ hz₂
    have hmem : z₁ ∈ ({x, y, z₂} : Finset V) := by
      rw [← hEq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd (by simp) hz₁.1.2
    · exact absurd (by simp) hz₁.1.2
    · rfl
  · intro β hβ
    rw [Finset.mem_filter] at hβ
    have hcardβ : #β = 3 := G.toTwoGraph.edge_card β hβ.1
    have hcard_diff : #(β \ {x, y}) = 1 := by
      rw [Finset.card_sdiff_of_subset hβ.2, hcardβ, Finset.card_pair hxy]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_diff
    have hz_mem : z ∈ β ∧ z ∉ ({x, y} : Finset V) := by
      have : z ∈ β \ {x, y} := by rw [hz]; exact Finset.mem_singleton_self z
      exact Finset.mem_sdiff.mp this
    have hβ_eq : ({x, y, z} : Finset V) = β := by
      ext w
      constructor
      · intro hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hβ.2 (by simp)
        · exact hβ.2 (by simp)
        · exact hz_mem.1
      · intro hw
        by_cases hwx : w = x
        · subst hwx; simp
        · by_cases hwy : w = y
          · subst hwy; simp
          · have hw_diff : w ∈ β \ {x, y} :=
              Finset.mem_sdiff.mpr ⟨hw, by simp [hwx, hwy]⟩
            rw [hz, Finset.mem_singleton] at hw_diff
            subst hw_diff; simp
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_mem.2⟩,
      hβ_eq ▸ hβ.1⟩, hβ_eq⟩

/-- A proper strongly regular graph with parameters `(n, k, ℓ, μ)` satisfying `n + 2 * ℓ + 2 * μ
= 4 * k` and `0 < 2 * (k - μ)` has a regular associated two-graph (`2-(n, 3, 2 * (k - μ))`). -/
theorem isRegularTwoGraph_of_isProperSRGWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (hG : IsProperSRGWith G n k ℓ μ) (hlam : 0 < 2 * (k - μ))
    (hbal : n + 2 * ℓ + 2 * μ = 4 * k) :
    IsRegularTwoGraph G.toTwoGraph := by
  classical
  rw [isRegularTwoGraph_iff]
  refine ⟨G.isTwoGraph_toTwoGraph, 2 * (k - μ), Finset.isBIBD_iff.mpr ⟨rfl, hlam, ?_, ?_⟩⟩
  · intro β hβ
    exact G.toTwoGraph.edge_card β hβ
  · intro T hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
    rw [card_toTwoGraph_edges_filter_pair G hxy]
    have hbounds := hG.compl_param_int_eq
    have hμk : μ ≤ k := hbounds.2.2.1
    have h2kℓn : 2 * k - ℓ ≤ n := hbounds.2.2.2.2.2.1
    by_cases hadj : G.Adj x y
    · let A := G.neighborFinset x ∩ G.neighborFinset y
      let B := (G.neighborFinset x ∪ G.neighborFinset y)ᶜ
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        rw [Finset.mem_compl, Finset.mem_union] at hzB
        rw [Finset.mem_inter] at hzA
        exact hzB (Or.inl hzA.1)
      have hset : ((Finset.univ \ {x, y}).filter fun z ↦
          ({x, y, z} : Finset V) ∈ G.toTwoGraph.edges) = A ∪ B := by
        ext z
        dsimp only [A, B]
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_union, Finset.mem_inter,
          Finset.mem_compl, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hzx, hzy⟩, hmem⟩
          rw [SimpleGraph.mem_toTwoGraph_edges_triple_iff hxy (Ne.symm hzx) (Ne.symm hzy)] at hmem
          tauto
        · rintro (⟨hxz, hyz⟩ | ⟨hnx, hny⟩)
          · have hzx : z ≠ x := (G.ne_of_adj hxz).symm
            have hzy : z ≠ y := (G.ne_of_adj hyz).symm
            refine ⟨⟨hzx, hzy⟩, ?_⟩
            rw [SimpleGraph.mem_toTwoGraph_edges_triple_iff hxy hzx.symm hzy.symm]
            exact Or.inl ⟨hadj, hxz, hyz⟩
          · have hzx : z ≠ x := fun h ↦ by subst h; exact hny hadj.symm
            have hzy : z ≠ y := fun h ↦ by subst h; exact hnx hadj
            refine ⟨⟨hzx, hzy⟩, ?_⟩
            rw [SimpleGraph.mem_toTwoGraph_edges_triple_iff hxy hzx.symm hzy.symm]
            exact Or.inr (Or.inl ⟨hadj, hnx, hny⟩)
      have hcardA : #A = ℓ := by
        rw [show #A = Fintype.card (G.commonNeighbors x y) from
          G.card_neighborFinset_inter_eq_card_commonNeighbors x y]
        exact hG.isSRGWith.of_adj x y hadj
      have hcardB : #B = n - (2 * k - ℓ) := by
        dsimp only [B]
        rw [Finset.card_compl, hG.isSRGWith.card_neighborFinset_union_of_adj hadj,
          hG.isSRGWith.card]
      rw [hset, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
      omega
    · let A := G.neighborFinset x \ G.neighborFinset y
      let B := G.neighborFinset y \ G.neighborFinset x
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        rw [Finset.mem_sdiff] at hzA hzB
        exact hzB.2 hzA.1
      have hset : ((Finset.univ \ {x, y}).filter fun z ↦
          ({x, y, z} : Finset V) ∈ G.toTwoGraph.edges) = A ∪ B := by
        ext z
        dsimp only [A, B]
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_union,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hzx, hzy⟩, hmem⟩
          rw [SimpleGraph.mem_toTwoGraph_edges_triple_iff hxy (Ne.symm hzx) (Ne.symm hzy)] at hmem
          tauto
        · rintro (⟨hxz, hny⟩ | ⟨hyz, hnx⟩)
          · have hzx : z ≠ x := (G.ne_of_adj hxz).symm
            have hzy : z ≠ y := fun h ↦ by subst h; exact hadj hxz
            refine ⟨⟨hzx, hzy⟩, ?_⟩
            rw [SimpleGraph.mem_toTwoGraph_edges_triple_iff hxy hzx.symm hzy.symm]
            exact Or.inr (Or.inr (Or.inl ⟨hadj, hxz, hny⟩))
          · have hzy : z ≠ y := (G.ne_of_adj hyz).symm
            have hzx : z ≠ x := fun h ↦ by subst h; exact hadj hyz.symm
            refine ⟨⟨hzx, hzy⟩, ?_⟩
            rw [SimpleGraph.mem_toTwoGraph_edges_triple_iff hxy hzx.symm hzy.symm]
            exact Or.inr (Or.inr (Or.inr ⟨hadj, hnx, hyz⟩))
      have hinter : #(G.neighborFinset x ∩ G.neighborFinset y) = μ := by
        rw [G.card_neighborFinset_inter_eq_card_commonNeighbors x y]
        exact hG.isSRGWith.of_not_adj hxy hadj
      have hcardA : #A = k - μ := by
        have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
        rw [G.card_neighborFinset_eq_degree, hG.isSRGWith.regular x, hinter] at hsum
        dsimp only [A]
        omega
      have hcardB : #B = k - μ := by
        have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset y) (G.neighborFinset x)
        rw [G.card_neighborFinset_eq_degree, hG.isSRGWith.regular y, Finset.inter_comm,
          hinter] at hsum
        dsimp only [B]
        omega
      rw [hset, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
      omega

end TwoGraphs

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- The `5`-cycle `cycleGraph 5` is a proper strongly regular graph with parameters
`(5, 2, 0, 1)`, witnessing `IsProperSRGWith` on `Fin 5`. -/
theorem isProperSRGWith_cycleGraph_five : IsProperSRGWith (cycleGraph 5) 5 2 0 1 := by
  refine ⟨isSRGWith_cycleGraph_five, ?_, ?_⟩
  · intro htop
    have hadj : (cycleGraph 5).Adj 0 2 := by rw [htop]; decide
    revert hadj; decide
  · intro hbot
    have hadj : (cycleGraph 5).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj

private def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ i.val / 3 = j.val / 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelTwoTrianglesAdj : DecidableRel twoTrianglesGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ i.val / 3 = j.val / 3))

/-- Existence of a proper `srg(6, 2, 1, 0)` on `Fin 6` whose associated two-graph is a regular
`2-(6, 3, 4)` two-graph, witnessing `isRegularTwoGraph_of_isProperSRGWith`. -/
theorem exists_isRegularTwoGraph_fin_six :
    ∃ G : SimpleGraph (Fin 6), G ≠ ⊤ ∧ G ≠ ⊥ ∧ IsRegularTwoGraph G.toTwoGraph := by
  have hSRG : IsProperSRGWith twoTrianglesGraph 6 2 1 0 := by
    refine ⟨⟨Fintype.card_fin 6, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v
      rw [← twoTrianglesGraph.card_neighborFinset_eq_degree]
      revert v; decide
    · intro u v huv
      rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
      revert u v huv; decide
    · intro u v hne hnadj
      rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
      revert u v hne hnadj; decide
    · intro htop
      have hadj : twoTrianglesGraph.Adj 0 3 := by rw [htop]; decide
      revert hadj; decide
    · intro hbot
      have hadj : twoTrianglesGraph.Adj 0 1 := by decide
      rw [hbot] at hadj
      exact hadj
  exact ⟨twoTrianglesGraph, hSRG.ne_top, hSRG.ne_bot,
    isRegularTwoGraph_of_isProperSRGWith hSRG (by decide) (by decide)⟩

end Witnesses

end Papers.arxiv_2601_12235
