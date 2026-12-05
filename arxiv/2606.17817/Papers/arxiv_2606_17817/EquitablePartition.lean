module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Shib Sankar Saha,
   "Characterizing uniform hypergraphs via Seidel matrix and Seidel energy", arXiv:2606.17817 (v1),
   https://arxiv.org/abs/2606.17817v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_17817/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2606_17817.FrobeniusNorm

/-!
# Complete Uniform Hypergraph Seidel Energy and Seidel-Equitable Vertex Partitions

This module formalizes the first part of Section 4 (`DM.tex` lines 510–650) of *Characterizing
uniform hypergraphs via Seidel matrix and Seidel energy* by Alexander Guterman and Shib Sankar Saha
(`arXiv:2606.17817v1`, `DM.tex`) under standard Lean axioms.

## Main declarations

- **Haemers' conjecture, the hypergraph question, and complete uniform hypergraph Seidel energy**:
  `HasCompleteMinGraphSeidelEnergy` (`hasCompleteMinGraphSeidelEnergy_def`,
  `hasCompleteMinGraphSeidelEnergy_iff`), `HasCompleteMinSeidelEnergy`
  (`hasCompleteMinSeidelEnergy_def`, `hasCompleteMinSeidelEnergy_iff`,
  `hasCompleteMinSeidelEnergy_two_iff`, `le_seidelEnergy_of_hasCompleteMinSeidelEnergy`),
  `seidelEnergy_complete_congr`, `seidelEnergy_complete`,
  `six_mul_card_sub_one_le_seidelEnergy_complete`.
- **Characteristic vectors, characteristic matrices, and equitable quotient matrices**:
  `setCharVec` (`setCharVec_def`, `setCharVec_apply`, `setCharVec_apply_of_mem`,
  `setCharVec_apply_of_notMem`), `finsetCharVec` (`finsetCharVec_def`, `finsetCharVec_apply`,
  `coe_finsetCharVec`), `partitionCharMatrix` (`partitionCharMatrix_def`,
  `partitionCharMatrix_apply`, `col_partitionCharMatrix`, `partitionCharMatrix_mulVec`,
  `injective_mulVec_partitionCharMatrix`, `isEquitablePartition_iff_mul_partitionCharMatrix`),
  `equitableQuotient` (`equitableQuotient_def`, `equitableQuotient_apply`,
  `equitableQuotient_eq_of_isEquitablePartition`, `isEquitablePartition_equitableQuotient_iff`,
  `charpoly_equitableQuotient_dvd`, `roots_charpoly_equitableQuotient_le`,
  `card_roots_charpoly_of_isSymm`), `isEquitablePartition_reindex_blockEquitableMatrix`,
  `charpoly_reindex_blockEquitableMatrix`, `charpoly_blockDiagonal_eq_prod`,
  `charpoly_eq_of_intBasis_intertwine`, `charpoly_fin_two_eq`,
  `X_sq_add_C_mul_X_add_C_eq_mul`, `roots_X_sq_add_C_mul_X_add_C`.
- **Seidel-equitable vertex partitions and Seidel quotient spectrum containment**:
  `IsHypergraphSeidelEquitable`, `hypergraphSeidelQuotientMatrix`,
  `hypergraphSeidelQuotientMatrix_eq_of_equitable`, `charpoly_dvd_of_isHypergraphSeidelEquitable`,
  `roots_le_hypergraphSeidelSpec_of_equitable`, `splits_charpoly_of_isHypergraphSeidelEquitable`,
  `card_roots_eq_of_isHypergraphSeidelEquitable`, `hypergraphSeidelQuotientMatrix_roots_le_spec`,
  `IsSeidelEquitable`, `seidelQuotientMatrix`, `seidelQuotientMatrix_eq_equitableQuotient`,
  `seidelQuotientMatrix_eq_of_isSeidelEquitable`, `charpoly_dvd_of_isSeidelEquitable`,
  `roots_le_seidelSpec_of_isSeidelEquitable`, `splits_charpoly_of_isSeidelEquitable`,
  `card_roots_eq_of_isSeidelEquitable`, `seidelQuotientMatrix_roots_le_seidelSpec`,
  `seidelEnergy_eq_of_reindex_blockEquitableMatrix`.

## Source correspondence

- Conjecture 4.1 (`\label{CCcc}`, `DM.tex` lines 518–520), Question 4.2 (`\label{Queee}`,
  lines 541–547) & Theorem 4.3 (`\label{HY2}`, lines 554–575):
  `HasCompleteMinGraphSeidelEnergy`, `HasCompleteMinSeidelEnergy`,
  `hasCompleteMinSeidelEnergy_two_iff`, `le_seidelEnergy_of_hasCompleteMinSeidelEnergy`,
  `seidelEnergy_complete`.
- Definitions 4.4–4.5 (`\label{d1}`, `DM.tex` lines 579–603) & Lemma 4.6 (`\label{u1}`,
  lines 607–609):
  `setCharVec`, `finsetCharVec`, `partitionCharMatrix`, `col_partitionCharMatrix`,
  `isEquitablePartition_iff_mul_partitionCharMatrix`, `equitableQuotient`,
  `equitableQuotient_eq_of_isEquitablePartition`, `isEquitablePartition_equitableQuotient_iff`,
  `charpoly_equitableQuotient_dvd`, `roots_charpoly_equitableQuotient_le`,
  `card_roots_charpoly_of_isSymm`.
- Definitions 4.7–4.8 (`DM.tex` lines 631–641) & Lemma 4.9 (`\label{P1}`, lines 646–648):
  `IsHypergraphSeidelEquitable`, `hypergraphSeidelQuotientMatrix`,
  `roots_le_hypergraphSeidelSpec_of_equitable`, `hypergraphSeidelQuotientMatrix_roots_le_spec`,
  `IsSeidelEquitable`, `seidelQuotientMatrix`, `roots_le_seidelSpec_of_isSeidelEquitable`,
  `seidelQuotientMatrix_roots_le_seidelSpec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_17817

open Finset TauCeti
open scoped Matrix Polynomial Hypergraph

/-! ### 1. Haemers' Conjecture and Complete Hypergraph Seidel Energy -/

section CompleteSeidelEnergy

/-- Predicate asserting that the complete graph `⊤` on `Fin n` minimizes Seidel energy among all
simple graphs on `Fin n`: $\mathcal{E}(S(K_n)) \le \mathcal{E}(S(G))$ for every `G` on `Fin n`. -/
def HasCompleteMinGraphSeidelEnergy (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    graphSeidelEnergy (⊤ : SimpleGraph (Fin n)) ≤ graphSeidelEnergy G

theorem hasCompleteMinGraphSeidelEnergy_def (n : ℕ) :
    HasCompleteMinGraphSeidelEnergy n ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        graphSeidelEnergy (⊤ : SimpleGraph (Fin n)) ≤ graphSeidelEnergy G := by rfl

@[simp, grind =]
theorem hasCompleteMinGraphSeidelEnergy_iff {n : ℕ} :
    HasCompleteMinGraphSeidelEnergy n ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        graphSeidelEnergy (⊤ : SimpleGraph (Fin n)) ≤ graphSeidelEnergy G := by rfl

/-- Predicate asserting that the complete `k`-uniform hypergraph `UniformHypergraph.complete k` on
`Fin n` minimizes Seidel energy among all `k`-uniform hypergraphs on `Fin n`. -/
def HasCompleteMinSeidelEnergy (k n : ℕ) : Prop :=
  ∀ H : UniformHypergraph k (Fin n),
    seidelEnergy (UniformHypergraph.complete k (Fin n)) ≤ seidelEnergy H

theorem hasCompleteMinSeidelEnergy_def (k n : ℕ) :
    HasCompleteMinSeidelEnergy k n ↔
      ∀ H : UniformHypergraph k (Fin n),
        seidelEnergy (UniformHypergraph.complete k (Fin n)) ≤ seidelEnergy H := by rfl

@[simp, grind =]
theorem hasCompleteMinSeidelEnergy_iff {k n : ℕ} :
    HasCompleteMinSeidelEnergy k n ↔
      ∀ H : UniformHypergraph k (Fin n),
        seidelEnergy (UniformHypergraph.complete k (Fin n)) ≤ seidelEnergy H := by rfl

private lemma top_toUniformHypergraph_eq_complete (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).toUniformHypergraph = UniformHypergraph.complete 2 (Fin n) := by
  apply UniformHypergraph.ext
  ext e
  rw [UniformHypergraph.mem_edges_complete]
  constructor
  · intro he
    exact (⊤ : SimpleGraph (Fin n)).toUniformHypergraph.edge_card e he
  · intro hcard
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    exact (⊤ : SimpleGraph (Fin n)).insert_mem_toUniformHypergraph_edges.mpr huv

/-- At uniformity `k = 2`, the hypergraph minimal-Seidel-energy property `HasCompleteMinSeidelEnergy
2 n` is equivalent to `HasCompleteMinGraphSeidelEnergy n` on simple graphs. -/
theorem hasCompleteMinSeidelEnergy_two_iff (n : ℕ) :
    HasCompleteMinSeidelEnergy 2 n ↔ HasCompleteMinGraphSeidelEnergy n := by
  rw [hasCompleteMinSeidelEnergy_iff, hasCompleteMinGraphSeidelEnergy_iff]
  have htop : graphSeidelEnergy (⊤ : SimpleGraph (Fin n)) =
      seidelEnergy (UniformHypergraph.complete 2 (Fin n)) := by
    rw [graphSeidelEnergy_def, top_toUniformHypergraph_eq_complete]
  constructor
  · intro h G _
    rw [htop, graphSeidelEnergy_def]
    exact h G.toUniformHypergraph
  · intro h H
    let G : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ ({u, v} : Finset (Fin n)) ∈ H.edges
        symm := ⟨fun u v huv ↦ by rwa [Finset.pair_comm] at huv⟩
        loopless := ⟨fun u huu ↦ by
          have hc := H.edge_card {u, u} huu
          simp at hc⟩ }
    let _ : DecidableRel G.Adj := fun u v ↦
      inferInstanceAs (Decidable (({u, v} : Finset (Fin n)) ∈ H.edges))
    have hGH : G.toUniformHypergraph = H := by
      apply UniformHypergraph.ext
      ext e
      constructor
      · intro he
        obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card e he)
        exact G.insert_mem_toUniformHypergraph_edges.mp he
      · intro he
        obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
        exact G.insert_mem_toUniformHypergraph_edges.mpr he
    rw [← htop, ← hGH, seidelEnergy_toUniformHypergraph]
    exact h G

private def isoCompleteOfEquiv {k : ℕ} {U V : Type*} [Fintype U] [Fintype V] (e : U ≃ V) :
    (UniformHypergraph.complete k U).Iso (UniformHypergraph.complete k V) :=
  ⟨e, fun _ hf ↦ by simp [UniformHypergraph.mem_edges_complete, hf]⟩

/-- Equinumerous finite vertex types have equal complete-hypergraph Seidel energy. -/
theorem seidelEnergy_complete_congr {k : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (e : U ≃ V) :
    seidelEnergy (UniformHypergraph.complete k U) =
      seidelEnergy (UniformHypergraph.complete k V) :=
  seidelEnergy_eq_of_iso (isoCompleteOfEquiv e)

/-- Transfer of `HasCompleteMinSeidelEnergy` from `Fin (Fintype.card V)` to any finite vertex type
`V`. -/
theorem le_seidelEnergy_of_hasCompleteMinSeidelEnergy {k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hmin : HasCompleteMinSeidelEnergy k (Fintype.card V))
    (H : UniformHypergraph k V) :
    seidelEnergy (UniformHypergraph.complete k V) ≤ seidelEnergy H := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [seidelEnergy_complete_congr e, seidelEnergy_eq_of_iso (H.isoMapEquiv e)]
  exact hmin (H.mapEquiv e)

/-- **Seidel energy of the complete `k`-uniform hypergraph**: for `2 ≤ k` and
`k ≤ Fintype.card V`,
$\mathcal{E}(\mathcal{S}(\mathcal{C}_n^k)) = 2(n - 1)(2\binom{n-2}{k-2} - 1)$. -/
theorem seidelEnergy_complete {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    seidelEnergy (UniformHypergraph.complete k V) =
      2 * ((Fintype.card V : ℝ) - 1) *
        (2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) := by
  let c : ℝ := 1 - 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hn1 : 1 ≤ Fintype.card V := by omega
  have hre : Matrix.reindex e e (c • Matrix.onesSubOne V ℝ) =
      c • Matrix.onesSubOne (Fin (Fintype.card V)) ℝ := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.onesSubOne_apply]
  have hc_pos : 0 < (Fintype.card V - 2).choose (k - 2) := Nat.choose_pos (by omega)
  have ha_nonneg : 0 ≤ 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((Fintype.card V - 2).choose (k - 2) : ℝ) := by exact_mod_cast hc_pos
    linarith
  have habs : |c| = 2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1 := by
    have hc_eq : c = -(2 * ((Fintype.card V - 2).choose (k - 2) : ℝ) - 1) := by
      dsimp only [c]; ring
    rw [hc_eq, abs_neg, abs_of_nonneg ha_nonneg]
  rw [seidelEnergy_eq_charpolyEnergy, seidelMatrix_complete_eq_smul_onesSubOne hk ℝ,
    ← Matrix.charpolyEnergy_reindex e, hre, Matrix.charpolyEnergy_smul_onesSubOne hn1,
    Nat.cast_sub hn1, Nat.cast_one, habs]

private lemma two_pow_le_choose_of_two_mul_le : ∀ {b a : ℕ}, 2 * b ≤ a → 2 ^ b ≤ a.choose b
  | 0, _, _ => by simp
  | b + 1, a, hab => by
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos b)
    calc 2 ^ (b + 1) * (b + 1) = (2 * (b + 1)) * 2 ^ b := by ring
      _ ≤ (m + 1) * m.choose b := Nat.mul_le_mul hab (two_pow_le_choose_of_two_mul_le (by omega))
      _ = (m + 1).choose (b + 1) * (b + 1) := Nat.add_one_mul_choose_eq m b

/-- Lower bound `6 * (|V| - 1) ≤ seidelEnergy (UniformHypergraph.complete k V)` whenever `3 ≤ k`
and `3 * k - 3 ≤ Fintype.card V`. -/
theorem six_mul_card_sub_one_le_seidelEnergy_complete {k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hk : 3 ≤ k) (hV : 3 * k - 3 ≤ Fintype.card V) :
    6 * ((Fintype.card V : ℝ) - 1) ≤ seidelEnergy (UniformHypergraph.complete k V) := by
  have hchoose : (2 : ℝ) ≤ ((Fintype.card V - 2).choose (k - 2) : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k - 2)).trans
      (two_pow_le_choose_of_two_mul_le (by omega))
  have hn1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    linarith
  rw [seidelEnergy_complete (by omega) (by omega)]
  nlinarith

end CompleteSeidelEnergy

/-! ### 2. Characteristic Vectors, Characteristic Matrices, and Equitable Quotients -/

section EquitableQuotient

/-- The `{0, 1}`-valued *characteristic vector* $\chi_U : X \to \mathbb{R}$ of a subset
`U : Set X`. -/
noncomputable def setCharVec {X : Type*} (U : Set X) : X → ℝ :=
  Set.indicator U 1

theorem setCharVec_def {X : Type*} (U : Set X) :
    setCharVec U = Set.indicator U 1 := by rfl

/-- Pointwise `if`-`then`-`else` evaluation of `setCharVec` when membership in `U` is decidable. -/
theorem setCharVec_apply {X : Type*} (U : Set X) [DecidablePred (· ∈ U)] (x : X) :
    setCharVec U x = if x ∈ U then 1 else 0 := by
  simp [setCharVec_def, Set.indicator_apply]

@[simp, grind =]
theorem setCharVec_apply_of_mem {X : Type*} {U : Set X} {x : X} (hx : x ∈ U) :
    setCharVec U x = 1 := by
  simp [setCharVec_def, hx]

@[simp, grind =]
theorem setCharVec_apply_of_notMem {X : Type*} {U : Set X} {x : X} (hx : x ∉ U) :
    setCharVec U x = 0 := by
  simp [setCharVec_def, hx]

/-- The computable `{0, 1}`-valued *characteristic vector* $\chi_U : X \to \mathbb{R}$ of a finite
subset `U : Finset X`. -/
def finsetCharVec {X : Type*} [DecidableEq X] (U : Finset X) : X → ℝ :=
  fun x ↦ if x ∈ U then 1 else 0

theorem finsetCharVec_def {X : Type*} [DecidableEq X] (U : Finset X) :
    finsetCharVec U = fun x ↦ if x ∈ U then 1 else 0 := by rfl

@[simp, grind =]
theorem finsetCharVec_apply {X : Type*} [DecidableEq X] (U : Finset X) (x : X) :
    finsetCharVec U x = if x ∈ U then 1 else 0 := by rfl

@[simp]
theorem coe_finsetCharVec {X : Type*} [DecidableEq X] (U : Finset X) :
    setCharVec (U : Set X) = finsetCharVec U := by
  ext x
  by_cases hx : x ∈ U <;> simp [hx]

/-- The *characteristic matrix* $C \in M_{X \times \iota}(\mathbb{R})$ of a cell map `π : X → ι`,
whose `(x, r)`-entry is `1` if `π x = r` and `0` otherwise. -/
def partitionCharMatrix {X ι : Type*} [DecidableEq ι] (π : X → ι) : Matrix X ι ℝ :=
  Matrix.of fun x r ↦ if π x = r then 1 else 0

theorem partitionCharMatrix_def {X ι : Type*} [DecidableEq ι] (π : X → ι) :
    partitionCharMatrix π = Matrix.of fun x r ↦ if π x = r then 1 else 0 := by rfl

@[simp, grind =]
theorem partitionCharMatrix_apply {X ι : Type*} [DecidableEq ι] (π : X → ι) (x : X) (r : ι) :
    partitionCharMatrix π x r = if π x = r then 1 else 0 := by rfl

/-- The `r`-th column of `partitionCharMatrix π` is the characteristic vector of the fiber
`{x : X | π x = r}`. -/
theorem col_partitionCharMatrix {X ι : Type*} [DecidableEq ι] (π : X → ι) (r : ι) :
    (fun x ↦ partitionCharMatrix π x r) = setCharVec {x : X | π x = r} := by
  ext x
  by_cases hx : π x = r <;> simp [hx]

@[simp]
theorem partitionCharMatrix_mulVec {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : X → ι) (v : ι → ℝ) :
    partitionCharMatrix π *ᵥ v = v ∘ π := by
  ext x
  simp [Matrix.mulVec, dotProduct]

/-- When `π : X → ι` is surjective, multiplication by `partitionCharMatrix π` on `ι → ℝ` is
injective. -/
theorem injective_mulVec_partitionCharMatrix {X ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : X → ι} (hπ : Function.Surjective π) :
    Function.Injective (partitionCharMatrix π).mulVec := by
  intro v₁ v₂ hv
  rw [partitionCharMatrix_mulVec, partitionCharMatrix_mulVec] at hv
  exact funext fun r ↦ let ⟨x, hx⟩ := hπ r; hx ▸ congrFun hv x

/-- A partition `π : X → ι` is equitable for `M` with quotient `Q` if and only if the
characteristic matrix intertwines `M` and `Q`: `M * C = C * Q`. -/
theorem isEquitablePartition_iff_mul_partitionCharMatrix {X ι : Type*}
    [Fintype X] [Fintype ι] [DecidableEq ι] (π : X → ι) (Q : Matrix ι ι ℝ) (M : Matrix X X ℝ) :
    Matrix.IsEquitablePartition π Q M ↔
      M * partitionCharMatrix π = partitionCharMatrix π * Q := by
  have hL : ∀ (x : X) (s : ι), (M * partitionCharMatrix π) x s =
      ∑ y ∈ Finset.univ.filter (fun y ↦ π y = s), M x y := fun x s ↦ by
    simp [Matrix.mul_apply, ← Finset.sum_filter]
  have hR : ∀ (x : X) (s : ι), (partitionCharMatrix π * Q) x s = Q (π x) s := fun x s ↦ by
    simp [Matrix.mul_apply]
  rw [Matrix.isEquitablePartition_iff, ← Matrix.ext_iff]
  simp_rw [hL, hR]

/-- The *quotient matrix* $Q^M$ of a real square matrix `M : Matrix X X ℝ` with respect to a
partition map `π : X → ι`, evaluating the block row sum $\sum_{\pi(y) = s} M_{xy}$ at a
representative of $\pi^{-1}(r)$ (and `0` if $\pi^{-1}(r)$ is empty). -/
noncomputable def equitableQuotient {X ι : Type*} [Fintype X] [DecidableEq ι]
    (π : X → ι) (M : Matrix X X ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun r s ↦
    if h : ∃ x : X, π x = r then ∑ y ∈ Finset.univ.filter (fun y ↦ π y = s), M h.choose y else 0

theorem equitableQuotient_def {X ι : Type*} [Fintype X] [DecidableEq ι]
    (π : X → ι) (M : Matrix X X ℝ) :
    equitableQuotient π M =
      Matrix.of fun r s ↦
        if h : ∃ x : X, π x = r then ∑ y ∈ Finset.univ.filter (fun y ↦ π y = s), M h.choose y
        else 0 := by rfl

@[simp, grind =]
theorem equitableQuotient_apply {X ι : Type*} [Fintype X] [DecidableEq ι]
    (π : X → ι) (M : Matrix X X ℝ) (r s : ι) :
    equitableQuotient π M r s =
      if h : ∃ x : X, π x = r then ∑ y ∈ Finset.univ.filter (fun y ↦ π y = s), M h.choose y
      else 0 := by rfl

/-- When `π` is surjective and `Matrix.IsEquitablePartition π Q M` holds, `equitableQuotient π M`
equals `Q`. -/
theorem equitableQuotient_eq_of_isEquitablePartition {X ι : Type*} [Fintype X] [DecidableEq ι]
    {π : X → ι} (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} {M : Matrix X X ℝ}
    (hEq : Matrix.IsEquitablePartition π Q M) :
    equitableQuotient π M = Q := by
  ext r s
  have hex : ∃ x : X, π x = r := hπ r
  simp only [equitableQuotient_apply, hex, ↓reduceDIte]
  rw [(Matrix.isEquitablePartition_iff π Q M).mp hEq hex.choose s, hex.choose_spec]

/-- `π` forms an equitable partition of `M` (with quotient `equitableQuotient π M`) if and only if
every block $M_{rs}$ has constant row sums across `x₁, x₂` in the same cell. -/
theorem isEquitablePartition_equitableQuotient_iff {X ι : Type*} [Fintype X] [DecidableEq ι]
    (π : X → ι) (M : Matrix X X ℝ) :
    Matrix.IsEquitablePartition π (equitableQuotient π M) M ↔
      ∀ (x₁ x₂ : X) (s : ι), π x₁ = π x₂ →
        ∑ y ∈ Finset.univ.filter (fun y ↦ π y = s), M x₁ y =
          ∑ y ∈ Finset.univ.filter (fun y ↦ π y = s), M x₂ y := by
  rw [Matrix.isEquitablePartition_iff]
  refine ⟨fun h x₁ x₂ s hx ↦ by rw [h x₁ s, h x₂ s, hx], fun h x s ↦ ?_⟩
  have hex : ∃ z : X, π z = π x := ⟨x, rfl⟩
  simp only [equitableQuotient_apply, hex, ↓reduceDIte]
  exact h x hex.choose s hex.choose_spec.symm

/-- For a surjective equitable partition `π` of `M`, `(equitableQuotient π M).charpoly` divides
`M.charpoly`. -/
theorem charpoly_equitableQuotient_dvd {X ι : Type*}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {π : X → ι} (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} {M : Matrix X X ℝ}
    (hEq : Matrix.IsEquitablePartition π Q M) :
    (equitableQuotient π M).charpoly ∣ M.charpoly := by
  rw [equitableQuotient_eq_of_isEquitablePartition hπ hEq]
  exact hEq.charpoly_dvd hπ

/-- **Spectrum containment for equitable quotient matrices**: for any surjective equitable partition
`π` of a square matrix `M`, `(equitableQuotient π M).charpoly.roots ≤ M.charpoly.roots`. -/
theorem roots_charpoly_equitableQuotient_le {X ι : Type*}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {π : X → ι} (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} {M : Matrix X X ℝ}
    (hEq : Matrix.IsEquitablePartition π Q M) :
    (equitableQuotient π M).charpoly.roots ≤ M.charpoly.roots := by
  rw [equitableQuotient_eq_of_isEquitablePartition hπ hEq]
  exact hEq.roots_charpoly_le hπ

/-- When `M` is real symmetric and `π` is a surjective equitable partition of `M` with quotient `Q`,
`Q.charpoly` splits completely over `ℝ` so `Q.charpoly.roots.card = Fintype.card ι`. -/
theorem card_roots_charpoly_of_isSymm {X ι : Type*}
    [Fintype X] [Fintype ι] [DecidableEq ι]
    {π : X → ι} (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} {M : Matrix X X ℝ}
    (hEq : Matrix.IsEquitablePartition π Q M) (hM : M.IsSymm) :
    Q.charpoly.roots.card = Fintype.card ι := by
  have hsplits : Q.charpoly.Splits := hEq.splits_charpoly hπ (Matrix.isHermitian_iff_isSymm.mpr hM)
  rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

/-- Reindexing `Matrix.blockEquitableMatrix p c b` along an equivalence `e : (Σ r, Fin (p r)) ≃ X`
whose inverse projects onto `π : X → ι` yields an equitable partition with quotient
`Matrix.blockEquitableQuotient p c b`. -/
theorem isEquitablePartition_reindex_blockEquitableMatrix {X ι : Type*} [Fintype X]
    [Finite ι] [DecidableEq ι] {p : ι → ℕ} (c : ι → ℝ) (b : Matrix ι ι ℝ)
    (e : (Σ r : ι, Fin (p r)) ≃ X) {π : X → ι} (hπ : ∀ x, (e.symm x).1 = π x) :
    Matrix.IsEquitablePartition π (Matrix.blockEquitableQuotient p c b)
      (Matrix.reindex e e (Matrix.blockEquitableMatrix p c b)) := by
  cases nonempty_fintype ι
  rw [Matrix.isEquitablePartition_iff]
  have hEqSigma := (Matrix.isEquitablePartition_iff _ _ _).mp
    (Matrix.isEquitablePartition_shiftedBlockEquitableMatrix p 0 c b)
  rw [Matrix.shiftedBlockEquitableMatrix_eq_diagonal_add_blockEquitableMatrix,
    Matrix.shiftedBlockEquitableQuotient_def] at hEqSigma
  have hdiag0 : Matrix.diagonal (0 : ι → ℝ) = 0 := Matrix.diagonal_zero
  simp only [Pi.zero_apply, hdiag0, Matrix.diagonal_zero, zero_add] at hEqSigma
  intro x s
  have hbij : ∑ y ∈ Finset.univ.filter (fun y ↦ π y = s),
      (Matrix.reindex e e (Matrix.blockEquitableMatrix p c b)) x y =
      ∑ u ∈ Finset.univ.filter (fun u : Σ r : ι, Fin (p r) ↦ u.1 = s),
        Matrix.blockEquitableMatrix p c b (e.symm x) u :=
    Finset.sum_bij (fun y _ ↦ e.symm y)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hπ]; exact (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun u hu ↦ ⟨e u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hπ, e.symm_apply_apply]; exact (Finset.mem_filter.mp hu).2⟩,
        e.symm_apply_apply u⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, hEqSigma (e.symm x) s, hπ]

/-- Characteristic-polynomial factorization of a reindexed `Matrix.blockEquitableMatrix`. -/
theorem charpoly_reindex_blockEquitableMatrix {X ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] {p : ι → ℕ} (hp : ∀ r, 1 ≤ p r) (c : ι → ℝ)
    (b : Matrix ι ι ℝ) (e : (Σ r : ι, Fin (p r)) ≃ X) :
    (Matrix.reindex e e (Matrix.blockEquitableMatrix p c b)).charpoly =
      (∏ r : ι, (Polynomial.X + Polynomial.C (c r)) ^ (p r - 1)) *
        (Matrix.blockEquitableQuotient p c b).charpoly := by
  rw [Matrix.charpoly_reindex, Matrix.charpoly_blockEquitableMatrix p hp, mul_comm]

/-- The characteristic polynomial of `Matrix.blockDiagonal M` is the product of `(M i).charpoly`. -/
theorem charpoly_blockDiagonal_eq_prod {o n R : Type*} [Fintype o] [DecidableEq o]
    [Fintype n] [DecidableEq n] [CommRing R] (M : o → Matrix n n R) :
    (Matrix.blockDiagonal M).charpoly = ∏ i : o, (M i).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal fun i ↦ (M i).charmatrix := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hi : i = j <;> by_cases ha : a = b <;>
      simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hi, ha]
  rw [Matrix.charpoly, h, Matrix.det_blockDiagonal]
  rfl

/-- Similarity invariance `Q.charpoly = D.charpoly` when integer matrices `P, P'` with
`P * P' = m • 1` and `P' * P = m • 1` (`m ≠ 0`) intertwine real matrices `Q` and `D`. -/
theorem charpoly_eq_of_intBasis_intertwine {n : Type*} [Fintype n] [DecidableEq n]
    {Q D : Matrix n n ℝ} (P P' : Matrix n n ℤ) {m : ℤ} (hm : m ≠ 0)
    (hPP' : P * P' = m • 1) (hP'P : P' * P = m • 1)
    (hinter : Q * (Int.castRingHom ℝ).mapMatrix P = (Int.castRingHom ℝ).mapMatrix P * D) :
    Q.charpoly = D.charpoly := by
  let φ := (Int.castRingHom ℝ).mapMatrix (m := n)
  let P_R : Matrix n n ℝ := φ P
  let P_inv : Matrix n n ℝ := ((m : ℝ)⁻¹) • φ P'
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmap : φ (m • (1 : Matrix n n ℤ)) = (m : ℝ) • 1 := by
    rw [map_zsmul, map_one]
    ext i j
    by_cases h : i = j <;> simp [h]
  have hright : P_R * P_inv = 1 := by
    dsimp only [P_R, P_inv]
    rw [Matrix.mul_smul, ← map_mul, hPP', hmap, smul_smul, inv_mul_cancel₀ hmR, one_smul]
  have hleft : P_inv * P_R = 1 := by
    dsimp only [P_R, P_inv]
    rw [Matrix.smul_mul, ← map_mul, hP'P, hmap, smul_smul, inv_mul_cancel₀ hmR, one_smul]
  have hconj : P_inv * (Q * P_R) = D := by
    rw [hinter, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
  rw [← hconj, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hright, Matrix.mul_one]

/-- Explicit characteristic polynomial `X ^ 2 - C M.trace * X + C M.det` of a `2 × 2` matrix. -/
theorem charpoly_fin_two_eq {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    map_add, map_sub, map_mul]
  ring

/-- Factorization of a real monic quadratic `X ^ 2 + C b * X + C c` with nonnegative discriminant
`0 ≤ b ^ 2 - 4 * c`. -/
theorem X_sq_add_C_mul_X_add_C_eq_mul {b c : ℝ} (hd : 0 ≤ b ^ 2 - 4 * c) :
    Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c =
      (Polynomial.X - Polynomial.C ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2)) *
        (Polynomial.X - Polynomial.C ((-b - Real.sqrt (b ^ 2 - 4 * c)) / 2)) := by
  let r₁ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
  let r₂ := (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2
  have hsq := Real.sq_sqrt hd
  have hmul : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) =
      Polynomial.X ^ 2 + Polynomial.C (-(r₁ + r₂)) * Polynomial.X + Polynomial.C (r₁ * r₂) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [hmul, show -(r₁ + r₂) = b by dsimp only [r₁, r₂]; ring,
    show r₁ * r₂ = c by dsimp only [r₁, r₂]; nlinarith]

/-- Root multiset of a real monic quadratic `X ^ 2 + C b * X + C c` with `0 ≤ b ^ 2 - 4 * c`. -/
theorem roots_X_sq_add_C_mul_X_add_C {b c : ℝ} (hd : 0 ≤ b ^ 2 - 4 * c) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).roots =
      {(-b + Real.sqrt (b ^ 2 - 4 * c)) / 2, (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2} := by
  rw [X_sq_add_C_mul_X_add_C_eq_mul hd,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

end EquitableQuotient

/-! ### 3. Seidel-Equitable Vertex Partitions of Hypergraphs -/

section HypergraphSeidelEquitable

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- A cell map `π : V → ι` forms a *Seidel-equitable vertex partition* of a finite set-based
hypergraph `H` with Seidel quotient matrix `Q` if `π` is equitable for `hypergraphSeidelMatrix H ℝ`
with quotient `Q`. -/
def IsHypergraphSeidelEquitable (H : Hypergraph V) (π : V → ι) (Q : Matrix ι ι ℝ) : Prop :=
  Matrix.IsEquitablePartition π Q (hypergraphSeidelMatrix H ℝ)

theorem isHypergraphSeidelEquitable_def (H : Hypergraph V) (π : V → ι) (Q : Matrix ι ι ℝ) :
    IsHypergraphSeidelEquitable H π Q ↔
      Matrix.IsEquitablePartition π Q (hypergraphSeidelMatrix H ℝ) := by rfl

@[simp, grind =]
theorem isHypergraphSeidelEquitable_iff {H : Hypergraph V} {π : V → ι} {Q : Matrix ι ι ℝ} :
    IsHypergraphSeidelEquitable H π Q ↔
      Matrix.IsEquitablePartition π Q (hypergraphSeidelMatrix H ℝ) := by rfl

/-- The *Seidel quotient matrix* $Q^{\mathcal{S}}(\mathcal{H})$ of a finite set-based hypergraph `H`
with respect to a vertex partition `π : V → ι`. -/
noncomputable def hypergraphSeidelQuotientMatrix (H : Hypergraph V) (π : V → ι) : Matrix ι ι ℝ :=
  equitableQuotient π (hypergraphSeidelMatrix H ℝ)

theorem hypergraphSeidelQuotientMatrix_def (H : Hypergraph V) (π : V → ι) :
    hypergraphSeidelQuotientMatrix H π = equitableQuotient π (hypergraphSeidelMatrix H ℝ) := by rfl

/-- Uniqueness of the Seidel quotient matrix of a set-based hypergraph under a surjective partition
`π : V → ι`. -/
theorem hypergraphSeidelQuotientMatrix_eq_of_equitable {H : Hypergraph V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsHypergraphSeidelEquitable H π Q) :
    hypergraphSeidelQuotientMatrix H π = Q :=
  equitableQuotient_eq_of_isEquitablePartition hπ (isHypergraphSeidelEquitable_iff.mp hEq)

variable [Fintype ι]

/-- For a surjective Seidel-equitable partition `π` of `H` with quotient `Q`, `Q.charpoly` divides
`(hypergraphSeidelMatrix H ℝ).charpoly`. -/
theorem charpoly_dvd_of_isHypergraphSeidelEquitable {H : Hypergraph V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsHypergraphSeidelEquitable H π Q) :
    Q.charpoly ∣ (hypergraphSeidelMatrix H ℝ).charpoly :=
  (isHypergraphSeidelEquitable_iff.mp hEq).charpoly_dvd hπ

/-- **Seidel quotient spectrum containment for set-based hypergraphs**: for a surjective
Seidel-equitable vertex partition `π` of `H` with quotient `Q`, `Q.charpoly.roots` is contained in
`hypergraphSeidelSpec H`. -/
theorem roots_le_hypergraphSeidelSpec_of_equitable {H : Hypergraph V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsHypergraphSeidelEquitable H π Q) :
    Q.charpoly.roots ≤ hypergraphSeidelSpec H := by
  rw [hypergraphSeidelSpec_def]
  exact (isHypergraphSeidelEquitable_iff.mp hEq).roots_charpoly_le hπ

/-- The characteristic polynomial of any Seidel quotient matrix of a surjective Seidel-equitable
partition of `H` splits completely over `ℝ`. -/
theorem splits_charpoly_of_isHypergraphSeidelEquitable {H : Hypergraph V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsHypergraphSeidelEquitable H π Q) :
    Q.charpoly.Splits :=
  (isHypergraphSeidelEquitable_iff.mp hEq).splits_charpoly hπ
    (isHermitian_hypergraphSeidelMatrix_real H)

/-- Every Seidel quotient matrix on `ι` under a surjective Seidel-equitable partition of `H` has
`Fintype.card ι` real roots counted with multiplicity. -/
theorem card_roots_eq_of_isHypergraphSeidelEquitable {H : Hypergraph V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsHypergraphSeidelEquitable H π Q) :
    Q.charpoly.roots.card = Fintype.card ι :=
  card_roots_charpoly_of_isSymm hπ (isHypergraphSeidelEquitable_iff.mp hEq)
    (isSymm_hypergraphSeidelMatrix H ℝ)

/-- Seidel quotient spectrum containment stated directly for `hypergraphSeidelQuotientMatrix H π`.
-/
theorem hypergraphSeidelQuotientMatrix_roots_le_spec {H : Hypergraph V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsHypergraphSeidelEquitable H π Q) :
    (hypergraphSeidelQuotientMatrix H π).charpoly.roots ≤ hypergraphSeidelSpec H := by
  rw [hypergraphSeidelQuotientMatrix_eq_of_equitable hπ hEq]
  exact roots_le_hypergraphSeidelSpec_of_equitable hπ hEq

end HypergraphSeidelEquitable

section UniformSeidelEquitable

variable {k : ℕ} {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- A cell map `π : V → ι` forms a *Seidel-equitable vertex partition* of a finite `k`-uniform
hypergraph `H` with Seidel quotient matrix `Q`. -/
def IsSeidelEquitable (H : UniformHypergraph k V) (π : V → ι) (Q : Matrix ι ι ℝ) : Prop :=
  IsHypergraphSeidelEquitable H.toHypergraph π Q

theorem isSeidelEquitable_def (H : UniformHypergraph k V) (π : V → ι) (Q : Matrix ι ι ℝ) :
    IsSeidelEquitable H π Q ↔ IsHypergraphSeidelEquitable H.toHypergraph π Q := by rfl

@[simp, grind =]
theorem isSeidelEquitable_iff {H : UniformHypergraph k V} {π : V → ι} {Q : Matrix ι ι ℝ} :
    IsSeidelEquitable H π Q ↔ Matrix.IsEquitablePartition π Q (seidelMatrix H ℝ) := by
  rw [isSeidelEquitable_def, isHypergraphSeidelEquitable_iff, hypergraphSeidelMatrix_toHypergraph]

/-- The *Seidel quotient matrix* $Q^{\mathcal{S}}(\mathcal{H})$ of a finite `k`-uniform hypergraph
`H` with respect to a vertex partition `π : V → ι`. -/
noncomputable def seidelQuotientMatrix (H : UniformHypergraph k V) (π : V → ι) : Matrix ι ι ℝ :=
  hypergraphSeidelQuotientMatrix H.toHypergraph π

theorem seidelQuotientMatrix_def (H : UniformHypergraph k V) (π : V → ι) :
    seidelQuotientMatrix H π = hypergraphSeidelQuotientMatrix H.toHypergraph π := by rfl

theorem seidelQuotientMatrix_eq_equitableQuotient (H : UniformHypergraph k V) (π : V → ι) :
    seidelQuotientMatrix H π = equitableQuotient π (seidelMatrix H ℝ) := by
  rw [seidelQuotientMatrix_def, hypergraphSeidelQuotientMatrix_def,
    hypergraphSeidelMatrix_toHypergraph]

/-- Uniqueness of `seidelQuotientMatrix H π` under a surjective Seidel-equitable partition `π`. -/
theorem seidelQuotientMatrix_eq_of_isSeidelEquitable {H : UniformHypergraph k V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsSeidelEquitable H π Q) :
    seidelQuotientMatrix H π = Q :=
  hypergraphSeidelQuotientMatrix_eq_of_equitable hπ (isSeidelEquitable_def H π Q |>.mp hEq)

variable [Fintype ι]

/-- Characteristic-polynomial divisibility `Q.charpoly ∣ (seidelMatrix H ℝ).charpoly` for a
surjective Seidel-equitable partition of a `k`-uniform hypergraph. -/
theorem charpoly_dvd_of_isSeidelEquitable {H : UniformHypergraph k V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsSeidelEquitable H π Q) :
    Q.charpoly ∣ (seidelMatrix H ℝ).charpoly := by
  rw [← hypergraphSeidelMatrix_toHypergraph]
  exact charpoly_dvd_of_isHypergraphSeidelEquitable hπ (isSeidelEquitable_def H π Q |>.mp hEq)

/-- **Seidel quotient spectrum containment for uniform hypergraphs**: for a surjective
Seidel-equitable partition `π` of `H` with quotient `Q`, `Q.charpoly.roots ≤ seidelSpec H`. -/
theorem roots_le_seidelSpec_of_isSeidelEquitable {H : UniformHypergraph k V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsSeidelEquitable H π Q) :
    Q.charpoly.roots ≤ seidelSpec H := by
  rw [seidelSpec_def]
  exact roots_le_hypergraphSeidelSpec_of_equitable hπ (isSeidelEquitable_def H π Q |>.mp hEq)

/-- Real splitting of `Q.charpoly` for a surjective Seidel-equitable partition of a `k`-uniform
hypergraph. -/
theorem splits_charpoly_of_isSeidelEquitable {H : UniformHypergraph k V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsSeidelEquitable H π Q) :
    Q.charpoly.Splits :=
  splits_charpoly_of_isHypergraphSeidelEquitable hπ (isSeidelEquitable_def H π Q |>.mp hEq)

/-- Root count `Q.charpoly.roots.card = Fintype.card ι` for a surjective Seidel-equitable partition
of a `k`-uniform hypergraph. -/
theorem card_roots_eq_of_isSeidelEquitable {H : UniformHypergraph k V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsSeidelEquitable H π Q) :
    Q.charpoly.roots.card = Fintype.card ι :=
  card_roots_eq_of_isHypergraphSeidelEquitable hπ (isSeidelEquitable_def H π Q |>.mp hEq)

/-- Seidel spectrum containment stated directly for `seidelQuotientMatrix H π`. -/
theorem seidelQuotientMatrix_roots_le_seidelSpec {H : UniformHypergraph k V} {π : V → ι}
    (hπ : Function.Surjective π) {Q : Matrix ι ι ℝ} (hEq : IsSeidelEquitable H π Q) :
    (seidelQuotientMatrix H π).charpoly.roots ≤ seidelSpec H := by
  rw [seidelQuotientMatrix_eq_of_isSeidelEquitable hπ hEq]
  exact roots_le_seidelSpec_of_isSeidelEquitable hπ hEq

/-- Closed-form decomposition of `seidelEnergy H` when `seidelMatrix H ℝ` is a reindexed
`Matrix.blockEquitableMatrix`. -/
theorem seidelEnergy_eq_of_reindex_blockEquitableMatrix {H : UniformHypergraph k V}
    {p : ι → ℕ} (hp : ∀ r, 1 ≤ p r) (c : ι → ℝ) (b : Matrix ι ι ℝ)
    (e : (Σ r : ι, Fin (p r)) ≃ V)
    (hS : Matrix.reindex e e (Matrix.blockEquitableMatrix p c b) = seidelMatrix H ℝ) :
    seidelEnergy H = (Matrix.blockEquitableQuotient p c b).charpolyEnergy +
      ∑ r : ι, ((p r - 1 : ℕ) : ℝ) * |c r| := by
  rw [seidelEnergy_eq_charpolyEnergy, ← hS, Matrix.charpolyEnergy_reindex,
    Matrix.charpolyEnergy_blockEquitableMatrix p hp c b]

end UniformSeidelEquitable

end Papers.arxiv_2606_17817
