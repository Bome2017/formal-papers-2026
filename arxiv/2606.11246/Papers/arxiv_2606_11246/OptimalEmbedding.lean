module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Nineteen to the Dozen:
   Embedding the Neo-Riemannian Tonnetz into a Cyclic 19_3 Symmetric Configuration",
   arXiv:2606.11246 (v1), https://arxiv.org/abs/2606.11246v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11246.OptimalEmbeddingSearchData
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Embeddings of the 12-TET Tonnetz ($D_{222}$) into Cyclic $19_3$

This module formalizes Sections 3 and 4 of Paweł Nurowski's `arXiv:2606.11246v1` (*"Nineteen to the
Dozen: Embedding the Neo-Riemannian Tonnetz into a Cyclic $19_3$ Symmetric Configuration"*):

- **Section 3 (Just Intonation & Wolf Chords)**: the 12-pitch 5-limit Just Intonation subset
  $S_{JI} \subset \mathbb{Z}_{19}$, the pitch map $\phi : \mathbb{Z}_{12} \to \mathbb{Z}_{19}$,
  the partition of the 24 classical triads into 16 rigid anchor chords (8 Major, 8 minor) and
  8 distorted wolf chords, and preservation of all 20 anchor-anchor voice-leading edges.
- **Section 4.2 (MCES / MILP Matrix Formulation, Eqs. (1)–(2))**: binary assignment matrices
  $X \in \{0,1\}^{24 \times 38}$ with row sums $= 1$, column sums $\le 1$, and anchor locking,
  their bijection with anchor-compatible vertex embeddings $f : \mathbb{Z}_{12} \oplus
  \mathbb{Z}_{12} \hookrightarrow \mathbb{Z}_{19} \oplus \mathbb{Z}_{19}$, and the
  preserved-edge trace identity $\mathrm{edges}(f) = \frac{1}{2}\mathrm{Tr}(X^T A X B)$.
- **Theorem 1 & Tables 1–2**: the strict global upper bound $\frac{1}{2}\mathrm{Tr}(X^T A X B)
  \le 32$ and the exhaustive classification showing that exactly 5 anchor-compatible embeddings
  (`solution1` through `solution5`) achieve 32 preserved edges.
- **Figures 2 & 3**: uniqueness of `solution1` as the sole optimal realization whose 14 unmapped
  vertices form the centered contiguous interval (`18..31` mod 38) along `hamiltonian19`, its 4
  broken edges (the enharmonic diesis scars $\{M_4, m_4\}$, $\{M_6, m_6\}$, $\{M_9, m_1\}$,
  $\{M_{11}, m_{11}\}$), and the 24-vertex Hamiltonian unraveling `unraveled24` exhibiting the
  Möbius–Kantor $i \leftrightarrow i \pm 7$ chordal topology.
-/

@[expose] public section

namespace Papers.arxiv_2606_11246

open SimpleGraph Matrix

/-! ### Section 4.2: MCES / MILP Matrix Formulation (Eqs. (1)–(2)) -/

/-- Rational adjacency matrix $A \in \{0,1\}^{24 \times 24}$ of `tonnetz12`. -/
noncomputable def adjMatrix12 : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 12 ⊕ ZMod 12) ℚ :=
  tonnetz12.adjMatrix ℚ

/-- Rational adjacency matrix $B \in \{0,1\}^{38 \times 38}$ of `tonnetz19`. -/
noncomputable def adjMatrix19 : Matrix (ZMod 19 ⊕ ZMod 19) (ZMod 19 ⊕ ZMod 19) ℚ :=
  tonnetz19.adjMatrix ℚ

/-- Admissibility conditions (Section 4.2, Eqs. (1)–(2)) for a binary assignment matrix
$X \in \{0,1\}^{24 \times 38}$: binary entries, row sums equal to $1$, column sums at most $1$,
and rigid locking of the $16$ anchor chords. -/
def IsAdmissibleAssignment (X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ) : Prop :=
  (∀ i v, X i v = 0 ∨ X i v = 1) ∧
  (∀ i, ∑ v, X i v = 1) ∧
  (∀ v, ∑ i, X i v ≤ 1) ∧
  (∀ i v, anchorChord19 i = some v → X i v = 1)

/-- Matrix objective function $\frac{1}{2}\mathrm{Tr}(X^T A X B)$ counting preserved
edges of `tonnetz12` in `tonnetz19`. -/
noncomputable def preservedEdgesMatrix
    (X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ) : ℚ :=
  (1 / 2 : ℚ) * Matrix.trace (Xᵀ * adjMatrix12 * X * adjMatrix19)

/-- Binary assignment matrix $X_{i,v} = \mathbf{1}_{f(i) = v}$ associated to an embedding `f`. -/
def assignmentMatrixOfEmbed (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)) :
    Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ :=
  fun i v => if f i = v then 1 else 0

/-- Every anchor-compatible embedding induces an admissible assignment matrix. -/
theorem assignmentMatrixOfEmbed_admissible
    {f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)} (hf : IsAnchorCompatibleEmbed f) :
    IsAdmissibleAssignment (assignmentMatrixOfEmbed f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i v
    by_cases h : f i = v
    · exact Or.inr (by simp [assignmentMatrixOfEmbed, h])
    · exact Or.inl (by simp [assignmentMatrixOfEmbed, h])
  · intro i
    simp [assignmentMatrixOfEmbed]
  · intro v
    simp only [assignmentMatrixOfEmbed, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun i => f i = v)).card ≤ 1 :=
      Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact f.injective (hi₁.trans hi₂.symm)
    exact_mod_cast hcard
  · intro i v hanc
    simp [assignmentMatrixOfEmbed, hf i v hanc]

theorem admissible_nonneg
    {X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ}
    (hX : IsAdmissibleAssignment X) (i : ZMod 12 ⊕ ZMod 12) (v : ZMod 19 ⊕ ZMod 19) :
    0 ≤ X i v := by
  rcases hX.1 i v with h0 | h1
  · rw [h0]
  · rw [h1]; norm_num

theorem admissible_exists_one
    {X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ}
    (hX : IsAdmissibleAssignment X) (i : ZMod 12 ⊕ ZMod 12) :
    ∃ v, X i v = 1 := by
  by_contra hall
  push Not at hall
  have hzero : ∀ v, X i v = 0 := fun v => (hX.1 i v).resolve_right (hall v)
  have hsum : ∑ v, X i v = 0 := Finset.sum_eq_zero (fun v _ => hzero v)
  linarith [hX.2.1 i]

theorem admissible_unique_one
    {X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ}
    (hX : IsAdmissibleAssignment X) {i : ZMod 12 ⊕ ZMod 12}
    {v₁ v₂ : ZMod 19 ⊕ ZMod 19} (h₁ : X i v₁ = 1) (h₂ : X i v₂ = 1) :
    v₁ = v₂ := by
  by_contra hne
  have hle : ∑ v ∈ ({v₁, v₂} : Finset _), X i v ≤ ∑ v, X i v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => admissible_nonneg hX i v)
  rw [Finset.sum_pair hne, h₁, h₂, hX.2.1 i] at hle
  norm_num at hle

/-- Canonical vertex embedding extracted from an admissible assignment matrix `X`. -/
noncomputable def embedOfAdmissibleAssignment
    {X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ}
    (hX : IsAdmissibleAssignment X) : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19) where
  toFun i := Classical.choose (admissible_exists_one hX i)
  inj' i₁ i₂ heq := by
    by_contra hne
    set v := Classical.choose (admissible_exists_one hX i₁)
    have hv₁ : X i₁ v = 1 := Classical.choose_spec (admissible_exists_one hX i₁)
    have hv₂ : X i₂ v = 1 := by
      have hspec := Classical.choose_spec (admissible_exists_one hX i₂)
      simpa [v, heq] using hspec
    have hle : ∑ i ∈ ({i₁, i₂} : Finset _), X i v ≤ ∑ i, X i v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => admissible_nonneg hX i v)
    rw [Finset.sum_pair hne, hv₁, hv₂] at hle
    linarith [hX.2.2.1 v]

/-- The embedding extracted from an admissible assignment matrix is anchor-compatible. -/
theorem embedOfAdmissibleAssignment_compatible
    {X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ}
    (hX : IsAdmissibleAssignment X) :
    IsAnchorCompatibleEmbed (embedOfAdmissibleAssignment hX) := by
  intro i v hanc
  exact admissible_unique_one hX
    (Classical.choose_spec (admissible_exists_one hX i)) (hX.2.2.2 i v hanc)

/-- Bijection between admissible assignment matrices and anchor-compatible embeddings. -/
noncomputable def admissibleAssignmentEquivEmbed :
    {X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ // IsAdmissibleAssignment X} ≃
      {f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19) // IsAnchorCompatibleEmbed f} where
  toFun X := ⟨embedOfAdmissibleAssignment X.2, embedOfAdmissibleAssignment_compatible X.2⟩
  invFun f := ⟨assignmentMatrixOfEmbed f.1, assignmentMatrixOfEmbed_admissible f.2⟩
  left_inv X := by
    ext i v
    change (if Classical.choose (admissible_exists_one X.2 i) = v then (1 : ℚ) else 0) = X.1 i v
    by_cases h : Classical.choose (admissible_exists_one X.2 i) = v
    · simp only [h, ↓reduceIte]
      rw [← h]
      exact (Classical.choose_spec (admissible_exists_one X.2 i)).symm
    · simp only [h, ↓reduceIte]
      have hne1 : X.1 i v ≠ 1 := fun h1 =>
        h (admissible_unique_one X.2 (Classical.choose_spec (admissible_exists_one X.2 i)) h1)
      exact ((X.2.1 i v).resolve_right hne1).symm
  right_inv f := by
    ext i
    exact admissible_unique_one (assignmentMatrixOfEmbed_admissible f.2)
      (Classical.choose_spec (admissible_exists_one (assignmentMatrixOfEmbed_admissible f.2) i))
      (by simp [assignmentMatrixOfEmbed])

/-- Algebraic identity equating the combinatorial preserved-edge count `preservedEdgesEmbed f`
with the MILP trace objective $\frac{1}{2}\mathrm{Tr}(X^T A X B)$ for
$X = \mathrm{assignmentMatrixOfEmbed}(f)$. -/
theorem preservedEdgesEmbed_eq_matrix (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)) :
    (preservedEdgesEmbed f : ℚ) = preservedEdgesMatrix (assignmentMatrixOfEmbed f) := by
  let ind : (ZMod 12 ⊕ ZMod 12) → (ZMod 19 ⊕ ZMod 19) → ℚ := fun i v => if f i = v then 1 else 0
  have hind : ∀ i v, assignmentMatrixOfEmbed f i v = ind i v := fun _ _ => rfl
  have htr_term : ∀ v w : ZMod 19 ⊕ ZMod 19,
      (∑ j : ZMod 12 ⊕ ZMod 12,
        (∑ i : ZMod 12 ⊕ ZMod 12, ind i v * adjMatrix12 i j) * ind j w) * adjMatrix19 w v =
      ∑ i : ZMod 12 ⊕ ZMod 12, ∑ j : ZMod 12 ⊕ ZMod 12,
        ind i v * (ind j w * (adjMatrix12 i j * adjMatrix19 w v)) := by
    intro v w
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hswap3 : ∀ (f3 : (ZMod 19 ⊕ ZMod 19) → (ZMod 19 ⊕ ZMod 19) →
      (ZMod 12 ⊕ ZMod 12) → ℚ),
      (∑ v, ∑ w, ∑ i, f3 v w i) = ∑ i, ∑ v, ∑ w, f3 v w i := by
    intro f3
    calc (∑ v, ∑ w, ∑ i, f3 v w i)
        = ∑ v, ∑ i, ∑ w, f3 v w i := Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ i, ∑ v, ∑ w, f3 v w i := Finset.sum_comm
  have hswap_all :
      (∑ v : ZMod 19 ⊕ ZMod 19, ∑ w : ZMod 19 ⊕ ZMod 19,
        ∑ i : ZMod 12 ⊕ ZMod 12, ∑ j : ZMod 12 ⊕ ZMod 12,
          ind i v * (ind j w * (adjMatrix12 i j * adjMatrix19 w v))) =
      ∑ i : ZMod 12 ⊕ ZMod 12, ∑ j : ZMod 12 ⊕ ZMod 12,
        ∑ v : ZMod 19 ⊕ ZMod 19, ∑ w : ZMod 19 ⊕ ZMod 19,
          ind i v * (ind j w * (adjMatrix12 i j * adjMatrix19 w v)) := by
    rw [hswap3]
    refine Finset.sum_congr rfl fun i _ => hswap3 _
  have htr : Matrix.trace
      ((assignmentMatrixOfEmbed f)ᵀ * adjMatrix12 * assignmentMatrixOfEmbed f * adjMatrix19) =
      ∑ i : ZMod 12 ⊕ ZMod 12, ∑ j : ZMod 12 ⊕ ZMod 12,
        adjMatrix12 i j * adjMatrix19 (f i) (f j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, hind, htr_term]
    rw [hswap_all]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsymm : adjMatrix19 (f j) (f i) = adjMatrix19 (f i) (f j) := by
      simp [adjMatrix19, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
    simp [ind, hsymm]
  let G' : SimpleGraph (ZMod 12 ⊕ ZMod 12) := tonnetz12 ⊓ tonnetz19.comap f
  have hadjG' : ∀ i j, G'.Adj i j ↔ tonnetz12.Adj i j ∧ tonnetz19.Adj (f i) (f j) :=
    fun _ _ => Iff.rfl
  have hedgeG' : G'.edgeFinset = tonnetz12.edgeFinset.filter (fun e =>
      sym2Pred (fun u v => tonnetz19.Adj (f u) (f v))
        (fun _ _ => SimpleGraph.adj_comm _ _ _) e = true) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp [G']
  have hsumG' : ∑ i : ZMod 12 ⊕ ZMod 12, ∑ j : ZMod 12 ⊕ ZMod 12,
      adjMatrix12 i j * adjMatrix19 (f i) (f j) = ∑ i, (G'.degree i : ℚ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcard_eq :
        (G'.neighborFinset i).card = (Finset.univ.filter (fun j => G'.Adj i j)).card := by
      congr 1
      ext j
      simp
    have hsum_eq : ∑ j : ZMod 12 ⊕ ZMod 12, adjMatrix12 i j * adjMatrix19 (f i) (f j) =
        ∑ j : ZMod 12 ⊕ ZMod 12, if G'.Adj i j then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : tonnetz12.Adj i j <;> by_cases h2 : tonnetz19.Adj (f i) (f j) <;>
        simp [adjMatrix12, adjMatrix19, SimpleGraph.adjMatrix_apply, hadjG', h1, h2]
    rw [hsum_eq, Finset.sum_boole, ← hcard_eq, G'.card_neighborFinset_eq_degree]
  have hdeg : ∑ i, G'.degree i = 2 * G'.edgeFinset.card := by
    convert G'.sum_degrees_eq_twice_card_edges
  have hedgeCard : G'.edgeFinset.card = preservedEdgesEmbed f := congrArg Finset.card hedgeG'
  have hdegQ : ∑ i, (G'.degree i : ℚ) = 2 * (preservedEdgesEmbed f : ℚ) := by
    exact_mod_cast (hdeg.trans (congrArg (2 * ·) hedgeCard))
  unfold preservedEdgesMatrix
  rw [htr, hsumG', hdegQ]
  ring

/-! ### Theorem 1: Global Upper Bound and Exact 5-Fold Multiplicity -/

/-- Every anchor-compatible embedding of `tonnetz12` into `tonnetz19` preserves at most $32$
edges. -/
theorem preservedEdgesEmbed_le_32
    {f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)} (hf : IsAnchorCompatibleEmbed f) :
    preservedEdgesEmbed f ≤ 32 := by
  by_contra hgt
  push Not at hgt
  rcases anchor_compatible_classify hf (Nat.le_of_lt hgt) with rfl | rfl | rfl | rfl | rfl
  · rw [solution1_preservedEdges] at hgt; omega
  · rw [solution2_preservedEdges] at hgt; omega
  · rw [solution3_preservedEdges] at hgt; omega
  · rw [solution4_preservedEdges] at hgt; omega
  · rw [solution5_preservedEdges] at hgt; omega

/-- **Theorem 1 (Upper Bound, Matrix Form)**: for every admissible assignment matrix
$X \in \{0,1\}^{24 \times 38}$, $\frac{1}{2}\mathrm{Tr}(X^T A X B) \le 32$. -/
theorem preservedEdgesMatrix_le_32
    {X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ}
    (hX : IsAdmissibleAssignment X) :
    preservedEdgesMatrix X ≤ 32 := by
  let f := embedOfAdmissibleAssignment hX
  have hXeq : X = assignmentMatrixOfEmbed f :=
    congrArg Subtype.val (admissibleAssignmentEquivEmbed.left_inv ⟨X, hX⟩).symm
  rw [hXeq, ← preservedEdgesEmbed_eq_matrix f]
  exact_mod_cast preservedEdgesEmbed_le_32 (embedOfAdmissibleAssignment_compatible hX)

/-- **Theorem 1 (Exact 5-Fold Multiplicity, Embedding Form)**: an anchor-compatible embedding
$f : \mathbb{Z}_{12} \oplus \mathbb{Z}_{12} \hookrightarrow \mathbb{Z}_{19} \oplus \mathbb{Z}_{19}$
preserves $32$ edges of `tonnetz12` if and only if `f` is one of the five explicit realizations
`solution1` through `solution5`. -/
theorem optimal_embeddings_exact_five
    (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)) :
    IsAnchorCompatibleEmbed f ∧ preservedEdgesEmbed f = 32 ↔
      f = solution1 ∨ f = solution2 ∨ f = solution3 ∨ f = solution4 ∨ f = solution5 := by
  constructor
  · rintro ⟨hf, h32⟩
    exact anchor_compatible_classify hf (Nat.le_of_eq h32.symm)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨solution1_compatible, solution1_preservedEdges⟩
    · exact ⟨solution2_compatible, solution2_preservedEdges⟩
    · exact ⟨solution3_compatible, solution3_preservedEdges⟩
    · exact ⟨solution4_compatible, solution4_preservedEdges⟩
    · exact ⟨solution5_compatible, solution5_preservedEdges⟩

/-- **Theorem 1 (Exact 5-Fold Multiplicity, Matrix Form)**: an admissible assignment matrix
$X \in \{0,1\}^{24 \times 38}$ achieves $\frac{1}{2}\mathrm{Tr}(X^T A X B) = 32$ if and only
if $X$ is the assignment matrix of one of `solution1` through `solution5`. -/
theorem optimal_assignments_exact_five
    (X : Matrix (ZMod 12 ⊕ ZMod 12) (ZMod 19 ⊕ ZMod 19) ℚ) :
    IsAdmissibleAssignment X ∧ preservedEdgesMatrix X = 32 ↔
      X = assignmentMatrixOfEmbed solution1 ∨
      X = assignmentMatrixOfEmbed solution2 ∨
      X = assignmentMatrixOfEmbed solution3 ∨
      X = assignmentMatrixOfEmbed solution4 ∨
      X = assignmentMatrixOfEmbed solution5 := by
  constructor
  · rintro ⟨hX, h32⟩
    let f := embedOfAdmissibleAssignment hX
    have hXeq : X = assignmentMatrixOfEmbed f :=
      congrArg Subtype.val (admissibleAssignmentEquivEmbed.left_inv ⟨X, hX⟩).symm
    have hf32 : preservedEdgesEmbed f = 32 := by
      have hq : (preservedEdgesEmbed f : ℚ) = 32 := by
        rw [preservedEdgesEmbed_eq_matrix f, ← hXeq, h32]
      exact_mod_cast hq
    have hf_mem := (optimal_embeddings_exact_five f).mp
      ⟨embedOfAdmissibleAssignment_compatible hX, hf32⟩
    rcases hf_mem with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (by rw [hXeq, h1])
    · exact Or.inr (Or.inl (by rw [hXeq, h2]))
    · exact Or.inr (Or.inr (Or.inl (by rw [hXeq, h3])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hXeq, h4]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [hXeq, h5]))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨assignmentMatrixOfEmbed_admissible solution1_compatible,
        by rw [← preservedEdgesEmbed_eq_matrix, solution1_preservedEdges]; norm_num⟩
    · exact ⟨assignmentMatrixOfEmbed_admissible solution2_compatible,
        by rw [← preservedEdgesEmbed_eq_matrix, solution2_preservedEdges]; norm_num⟩
    · exact ⟨assignmentMatrixOfEmbed_admissible solution3_compatible,
        by rw [← preservedEdgesEmbed_eq_matrix, solution3_preservedEdges]; norm_num⟩
    · exact ⟨assignmentMatrixOfEmbed_admissible solution4_compatible,
        by rw [← preservedEdgesEmbed_eq_matrix, solution4_preservedEdges]; norm_num⟩
    · exact ⟨assignmentMatrixOfEmbed_admissible solution5_compatible,
        by rw [← preservedEdgesEmbed_eq_matrix, solution5_preservedEdges]; norm_num⟩

/-! ### Figures 2 & 3: Contiguous Geometric Void, Four Scars, and Hamiltonian Unraveling -/

/-- Set of indices $t \in \mathbb{Z}_{38}$ along `hamiltonian19` whose vertices are left unmapped
("excised") by an embedding `f`. -/
def unmappedCycleIndices (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)) : Finset (ZMod 38) :=
  Finset.univ.filter (fun t : ZMod 38 => hamiltonian19 t ∉ Finset.univ.image f)

/-- Every embedding of the 24-vertex Tonnetz leaves $38 - 24 = 14$ vertices unmapped along
`hamiltonian19`. -/
theorem unmappedCycleIndices_card (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)) :
    (unmappedCycleIndices f).card = 14 := by
  have himg : (Finset.univ.image f).card = 24 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, tonnetz12_vertex_card]
  have hbij : (unmappedCycleIndices f).card =
      (Finset.univ.filter (fun v : ZMod 19 ⊕ ZMod 19 => v ∉ Finset.univ.image f)).card := by
    refine Finset.card_bij (fun t _ => hamiltonian19 t) ?_ ?_ ?_
    · intro t ht
      simp only [unmappedCycleIndices, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    · intro t₁ _ t₂ _ heq
      exact hamiltonian19.injective heq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨hamiltonian19.symm v, ?_, by simp⟩
      simp only [unmappedCycleIndices, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply]
      exact hv
  have hfilt_eq : Finset.univ.filter (fun v : ZMod 19 ⊕ ZMod 19 => v ∈ Finset.univ.image f) =
      Finset.univ.image f := by
    ext v
    simp
  rw [hbij, Finset.filter_not, Finset.card_sdiff, hfilt_eq, Finset.inter_univ, Finset.card_univ,
    tonnetz19_vertex_card, himg]

/-- The centered 14-element cyclic interval $\{18, 19, \dots, 31\} \subset \mathbb{Z}_{38}$ along
`hamiltonian19` (symmetrically flanked by 4 wolf chord replacements on each side inside the
22-vertex non-anchor region $\{14, \dots, 35\}$). -/
def centeredVoidInterval38 : Finset (ZMod 38) :=
  (Finset.range 14).image (fun k : ℕ => (18 : ZMod 38) + (k : ZMod 38))

/-- In `solution1` (Figure 2), the 14 unmapped vertices along `hamiltonian19` occupy the exact
centered contiguous block $\{18, 19, \dots, 31\} \subset \mathbb{Z}_{38}$. -/
theorem solution1_unmapped_interval :
    unmappedCycleIndices solution1 = centeredVoidInterval38 := by
  decide

/-- **Unique Centered Contiguous Void (Figure 2)**: among the 5 optimal embeddings achieving $32$
preserved edges, `solution1` is the unique realization whose 14 unmapped vertices form the
centered contiguous interval $\{18, \dots, 31\} \subset \mathbb{Z}_{38}$ along `hamiltonian19`
(whereas `solution2`..`solution5` shift this 14-vertex void to starting indices `20`, `14`,
`22`, and `16`, respectively). -/
theorem solution1_unique_contiguous_void
    (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19))
    (hf : IsAnchorCompatibleEmbed f ∧ preservedEdgesEmbed f = 32) :
    unmappedCycleIndices f = centeredVoidInterval38 ↔ f = solution1 := by
  constructor
  · intro hcont
    rcases (optimal_embeddings_exact_five f).mp hf with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; revert hcont; decide
    · exfalso; revert hcont; decide
    · exfalso; revert hcont; decide
    · exfalso; revert hcont; decide
  · rintro rfl
    exact solution1_unmapped_interval

/-- Finite set of edges of `tonnetz12` broken ("scars") by an embedding `f`. -/
def brokenEdgesEmbed (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)) :
    Finset (Sym2 (ZMod 12 ⊕ ZMod 12)) :=
  tonnetz12.edgeFinset.filter (fun e =>
    ¬ sym2Pred (fun u v => tonnetz19.Adj (f u) (f v))
      (fun _ _ => SimpleGraph.adj_comm _ _ _) e = true)

/-- `solution1` breaks precisely the $4$ enharmonic diesis edges
$\{M^{12}_4, m^{12}_4\}$, $\{M^{12}_6, m^{12}_6\}$, $\{M^{12}_9, m^{12}_1\}$, and
$\{M^{12}_{11}, m^{12}_{11}\}$. -/
theorem solution1_four_scars :
    brokenEdgesEmbed solution1 =
      {s(Sum.inl 4, Sum.inr 4), s(Sum.inl 6, Sum.inr 6),
       s(Sum.inl 9, Sum.inr 1), s(Sum.inl 11, Sum.inr 11)} ∧
      (brokenEdgesEmbed solution1).card = 4 := by
  decide

/-- Forward map of the 24-node structural Hamiltonian unraveling (Figure 3, right):
even indices $2m$ map to $M^{12}_{5m}$ and odd indices $2m+1$ map to $m^{12}_{5m+9}$. -/
def unraveled24Fun (i : ZMod 24) : ZMod 12 ⊕ ZMod 12 :=
  let m : ZMod 12 := (i.val / 2 : ℕ)
  if Even i.val then Sum.inl (5 * m) else Sum.inr (5 * m + 9)

/-- Inverse of `unraveled24Fun`. -/
def unraveled24Inv : ZMod 12 ⊕ ZMod 12 → ZMod 24
  | Sum.inl k => ((2 * (5 * k).val : ℕ) : ZMod 24)
  | Sum.inr k => ((2 * (5 * (k - 9)).val + 1 : ℕ) : ZMod 24)

/-- The 24-node Hamiltonian cycle equivalence $\mathbb{Z}_{24} \simeq \mathbb{Z}_{12} \oplus
\mathbb{Z}_{12}$ on `tonnetz12` (Figure 3, right). -/
def unraveled24 : ZMod 24 ≃ ZMod 12 ⊕ ZMod 12 where
  toFun := unraveled24Fun
  invFun := unraveled24Inv
  left_inv i := by revert i; decide
  right_inv x := by revert x; decide

/-- **Möbius–Kantor Chordal Topology (Figure 3, right)**: along `unraveled24`, every vertex
$i \in \mathbb{Z}_{24}$ is adjacent in `tonnetz12` to its perimeter neighbors $i - 1$, $i + 1$,
and its symmetric diagonal chord $i + 7$ (for even $i$) or $i - 7$ (for odd $i$). -/
theorem unraveled24_mobius_kantor (i j : ZMod 24) :
    tonnetz12.Adj (unraveled24 i) (unraveled24 j) ↔
      j = i - 1 ∨ j = i + 1 ∨ (Even i.val ∧ j = i + 7) ∨ (Odd i.val ∧ j = i - 7) := by
  revert i j
  decide

end Papers.arxiv_2606_11246
