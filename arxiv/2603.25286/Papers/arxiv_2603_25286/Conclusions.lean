module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "Negative
   Avoiding Sequences", arXiv:2603.25286, https://arxiv.org/abs/2603.25286. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2603_25286.LempelAndBound

/-!
# Pair-Selecting Sequences, Coordinate Permutations, and Binary Complements

This module formalizes the remaining Section 8 results of Mitchell and Wild, *Negative Avoiding
Sequences* (`arXiv:2603.25286`):

1. **Pair-selecting Eulerian bridge and specializations**: `IsPermAvoiding`,
   `exists_isPairSelectingSeq_of_eulerianSubgraph`, `IsOrientableSeq`, `IsNegOrientableSeq`, and
   `IsMaximalNAS.neg`.
2. **Coordinatewise permutation bound**: `coordPerm`, `involutive_coordPerm`,
   `ncard_fixedPoints_coordPerm`, and `period_le_pairSelectingBound_coordPerm` (`(k^n - f^n)/2`).
3. **Binary complement sequences (`k = 2`)**: `binaryFlipPerm`, `hammingNorm` (from
   `Mathlib.InformationTheory.Hamming`), `hammingBelowHalfSet`, `hammingBelowHalfSubgraph`, odd
   `n ≥ 3` cardinality and existence, `n = 2` impossibility, and `n = 4` maximal period `8` and
   uniqueness up to cyclic shift, reversal, and bit-flip.

## Main declarations

- `IsPermAvoiding`, `isPairSelectingSeq_iff_isPermAvoiding_edgeGraph`,
  `exists_isPairSelectingSeq_of_eulerianSubgraph`, `IsOrientableSeq`, `IsNegOrientableSeq`,
  `IsMaximalNAS.neg`, `orientable_counterexample_3_2`
- `coordPerm`, `involutive_coordPerm`, `ncard_fixedPoints_coordPerm`,
  `period_le_pairSelectingBound_coordPerm`
- `binaryFlipPerm`, `period_le_binaryComplementBound`, `hammingNorm_coordPerm_binaryFlipPerm`,
  `hammingBelowHalfSet`, `hammingBelowHalfSubgraph`, `ncard_hammingBelowHalfSet_of_odd`,
  `isEulerianSubgraph_hammingBelowHalfSubgraph`, `exists_maximal_binaryComplement_of_odd`,
  `not_exists_maximal_binaryComplement_two`, `isPairSelectingSeq_binaryComplement_four`,
  `unique_binaryComplement_four`

## Source correspondence (`NAS_combined_260423_w_bbl.tex`)

- Section 8 (`\label{section:conclusions}`):
  - Pair-selecting, orientable, and negative orientable sequences:
    `IsPermAvoiding`, `exists_isPairSelectingSeq_of_eulerianSubgraph`, `IsOrientableSeq`,
    `IsNegOrientableSeq`.
  - Coordinatewise involutions and fixed-point bound: `coordPerm`,
    `ncard_fixedPoints_coordPerm`, `period_le_pairSelectingBound_coordPerm`,
    `orientable_counterexample_3_2`.
  - Binary bit-complementation (`k = 2`): `binaryFlipPerm`,
    `period_le_binaryComplementBound`, `hammingBelowHalfSubgraph`,
    `isEulerianSubgraph_hammingBelowHalfSubgraph`, `exists_maximal_binaryComplement_of_odd`,
    `not_exists_maximal_binaryComplement_two`, `isPairSelectingSeq_binaryComplement_four`,
    `unique_binaryComplement_four`.
-/

public section

open Finset Function

namespace Papers.arxiv_2603_25286

section PairSelectingAndOrientable

/-- A subdigraph `T` of `B_k(m)` avoids `p` if whenever `e ∈ edgeSetOf T`, `p e ∉ edgeSetOf T`. -/
def IsPermAvoiding {k m : ℕ} (p : Equiv.Perm (Fin (m + 1) → ZMod k))
    (T : (deBruijnDigraphZMod k m).Subgraph) : Prop := ∀ e ∈ edgeSetOf T, p e ∉ edgeSetOf T
/-- Definitional unfolding of `IsPermAvoiding`. -/
lemma isPermAvoiding_def {k m : ℕ} (p : Equiv.Perm (Fin (m + 1) → ZMod k))
    (T : (deBruijnDigraphZMod k m).Subgraph) :
    IsPermAvoiding p T = ∀ e ∈ edgeSetOf T, p e ∉ edgeSetOf T := by rfl
/-- Characterization of `IsPermAvoiding` in terms of `edgeSetOf T`. -/
@[grind =] theorem isPermAvoiding_iff {k m : ℕ} (p : Equiv.Perm (Fin (m + 1) → ZMod k))
    (T : (deBruijnDigraphZMod k m).Subgraph) :
    IsPermAvoiding p T ↔ ∀ e ∈ edgeSetOf T, p e ∉ edgeSetOf T := by rfl
/-- Antinegativity of `T` in `B_k(m)` (`1 ≤ m`) coincides with avoiding `Equiv.neg`. -/
theorem isAntinegative_iff_isPermAvoiding_neg {k m : ℕ} (hm : 1 ≤ m)
    {T : (deBruijnDigraphZMod k m).Subgraph} :
    IsAntinegative T ↔ IsPermAvoiding (Equiv.neg (Fin (m + 1) → ZMod k)) T := by
  rw [isAntinegative_iff_edgeSetOf hm, isPermAvoiding_iff]; rfl
/-- For `1 ≤ m`, `subgraphOfEdges k m E` avoids `p` iff `E` is disjoint from `p '' E`. -/
theorem isPermAvoiding_subgraphOfEdges_iff {k m : ℕ} (hm : 1 ≤ m)
    (p : Equiv.Perm (Fin (m + 1) → ZMod k)) (E : Set (Fin (m + 1) → ZMod k)) :
    IsPermAvoiding p (subgraphOfEdges k m E) ↔ ∀ e ∈ E, p e ∉ E := by
  rw [isPermAvoiding_iff, edgeSetOf_subgraphOfEdges hm]

/-- Equivalence between `IsPairSelectingSeq` and `IsPermAvoiding` on `edgeGraph`. -/
theorem isPairSelectingSeq_iff_isPermAvoiding_edgeGraph {k n m : ℕ} (hn : 2 ≤ n)
    (p : Equiv.Perm (Fin n → ZMod k)) {S : ℕ → ZMod k} (hwin : IsWindowSeq k n m S) :
    IsPairSelectingSeq k n m p S ↔ IsPermAvoiding
      ((tupleCastEquiv k (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm).permCongr p)
      (edgeGraph k n m S) := by
  have hn1 : 1 ≤ n := by omega
  let ec := tupleCastEquiv k (Nat.sub_add_cancel hn1).symm
  rw [isPairSelectingSeq_def, and_iff_right hwin, isPermAvoiding_iff,
    edgeSetOf_edgeGraph_eq_range hn hwin.1 hwin.2.1]
  refine ⟨fun h e he hpe ↦ ?_, fun h i j hij ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := he; obtain ⟨j, hj⟩ := hpe
    refine h j i (ec.injective ?_)
    change windowPred hn1 S j = ec (p (window S n i))
    rw [hj, Equiv.permCongr_apply]
    change ec (p (ec.symm (ec (window S n i)))) = ec (p (window S n i))
    rw [ec.symm_apply_apply]
  · refine h (windowPred hn1 S j) ⟨j, rfl⟩ ⟨i, ?_⟩
    change windowPred hn1 S i = (ec.permCongr p) (windowPred hn1 S j)
    rw [Equiv.permCongr_apply]
    change ec (window S n i) = ec (p (ec.symm (ec (window S n j))))
    rw [ec.symm_apply_apply, hij]

/-- Every Eulerian subgraph `T` of `B_k(n - 1)` with `m ≥ 1` edges avoiding the reindexed
permutation `p` yields a pair-selecting sequence `S` of period `m` with
`edgeGraph k n m S = T`. -/
theorem exists_isPairSelectingSeq_of_eulerianSubgraph {k n m : ℕ} [Fintype (ZMod k)]
    (hn : 2 ≤ n) (hm : 1 ≤ m) {p : Equiv.Perm (Fin n → ZMod k)}
    {T : (deBruijnDigraphZMod k (n - 1)).Subgraph}
    (hp : IsPermAvoiding
      ((tupleCastEquiv k (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm).permCongr p) T)
    (heul : IsEulerianSubgraph T) (hcard : edgeCount T = m) :
    ∃ S : ℕ → ZMod k, IsPairSelectingSeq k n m p S ∧ edgeGraph k n m S = T := by
  obtain ⟨S, hwin, hsub⟩ := exists_isWindowSeq_of_eulerianSubgraph hn hm heul hcard
  exact ⟨S, (isPairSelectingSeq_iff_isPermAvoiding_edgeGraph hn p hwin).mpr (hsub ▸ hp), hsub⟩

/-- Shifting a pair-selecting sequence preserves `IsPairSelectingSeq` with the same period. -/
theorem IsPairSelectingSeq.shift {k n m : ℕ} {p : Equiv.Perm (Fin n → ZMod k)}
    {S : ℕ → ZMod k} (hS : IsPairSelectingSeq k n m p S) (r : ℕ) :
    IsPairSelectingSeq k n m p (fun t ↦ S (t + r)) := by
  have hwin : ∀ t, window (fun u ↦ S (u + r)) n t = window S n (t + r) := fun t ↦ by
    ext j; simp [window_apply, Nat.add_right_comm]
  refine ⟨⟨hS.1.1, fun t ↦ by simpa [Nat.add_right_comm] using hS.1.2.1 (t + r),
    fun i j hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · rw [hwin i, hwin j] at hij
    exact Nat.ModEq.add_right_cancel' r (hS.1.2.2 (i + r) (j + r) hij)
  · rw [hwin i, hwin j] at hij; exact hS.2 (i + r) (j + r) hij

/-- A `k`-ary orientable sequence of span `n` and period `m`. -/
def IsOrientableSeq (k n m : ℕ) (S : ℕ → ZMod k) : Prop :=
  IsPairSelectingSeq k n m (tupleReverseEquiv k n) S
/-- Definitional unfolding of `IsOrientableSeq`. -/
lemma isOrientableSeq_def (k n m : ℕ) (S : ℕ → ZMod k) :
    IsOrientableSeq k n m S = IsPairSelectingSeq k n m (tupleReverseEquiv k n) S := by rfl
/-- Characterization of `IsOrientableSeq`. -/
@[simp, grind =] theorem isOrientableSeq_iff {k n m : ℕ} {S : ℕ → ZMod k} :
    IsOrientableSeq k n m S ↔ IsPairSelectingSeq k n m (tupleReverseEquiv k n) S := by rfl
/-- A `k`-ary negative orientable sequence of span `n` and period `m`. -/
def IsNegOrientableSeq (k n m : ℕ) (S : ℕ → ZMod k) : Prop :=
  IsPairSelectingSeq k n m (tupleReverseEquiv k n * Equiv.neg (Fin n → ZMod k)) S
/-- Definitional unfolding of `IsNegOrientableSeq`. -/
lemma isNegOrientableSeq_def (k n m : ℕ) (S : ℕ → ZMod k) : IsNegOrientableSeq k n m S =
    IsPairSelectingSeq k n m (tupleReverseEquiv k n * Equiv.neg (Fin n → ZMod k)) S := by rfl
/-- Characterization of `IsNegOrientableSeq`. -/
@[simp, grind =] theorem isNegOrientableSeq_iff {k n m : ℕ} {S : ℕ → ZMod k} :
    IsNegOrientableSeq k n m S ↔
      IsPairSelectingSeq k n m (tupleReverseEquiv k n * Equiv.neg (Fin n → ZMod k)) S := by rfl
/-- Coordinate evaluation of negated tuple reversal. -/
@[simp] theorem tupleReverse_mul_neg_apply {k n : ℕ} (a : Fin n → ZMod k) (i : Fin n) :
    (tupleReverseEquiv k n * Equiv.neg (Fin n → ZMod k)) a i = -a i.rev := by rfl
/-- Negated tuple reversal is an involution on `Fin n → ZMod k`. -/
theorem involutive_tupleReverse_mul_neg (k n : ℕ) :
    Function.Involutive (tupleReverseEquiv k n * Equiv.neg (Fin n → ZMod k)) := fun a ↦ by
  ext i; rw [tupleReverse_mul_neg_apply, tupleReverse_mul_neg_apply, neg_neg, Fin.rev_rev]
/-- Pointwise negation preserves maximal Negative Avoiding Sequences. -/
theorem IsMaximalNAS.neg {k n m : ℕ} {S : ℕ → ZMod k} (hS : IsMaximalNAS k n m S) :
    IsMaximalNAS k n m (fun i ↦ -S i) := ⟨hS.1.neg, hS.2⟩

end PairSelectingAndOrientable

section CoordPermBound

/-- Lifting `σ : Equiv.Perm (ZMod k)` coordinatewise to `Equiv.Perm (Fin n → ZMod k)`. -/
def coordPerm {k n : ℕ} (σ : Equiv.Perm (ZMod k)) : Equiv.Perm (Fin n → ZMod k) where
  toFun a := σ ∘ a
  invFun a := σ.symm ∘ a
  left_inv a := by ext i; simp
  right_inv a := by ext i; simp
/-- Definitional unfolding of `coordPerm` as a function. -/
lemma coordPerm_def {k n : ℕ} (σ : Equiv.Perm (ZMod k)) :
    ⇑(coordPerm (n := n) σ) = fun a ↦ σ ∘ a := by rfl
/-- Coordinate evaluation of `coordPerm σ a`. -/
@[simp, grind =] theorem coordPerm_apply {k n : ℕ} (σ : Equiv.Perm (ZMod k))
    (a : Fin n → ZMod k) (i : Fin n) : coordPerm σ a i = σ (a i) := by rfl
/-- Inverse of `coordPerm σ` is `coordPerm σ.symm`. -/
@[simp] theorem coordPerm_symm {k n : ℕ} (σ : Equiv.Perm (ZMod k)) :
    (coordPerm (n := n) σ).symm = coordPerm (n := n) σ.symm := by rfl
/-- If `σ` is involutive on `ZMod k`, then `coordPerm σ` is involutive on `Fin n → ZMod k`. -/
theorem involutive_coordPerm {k n : ℕ} {σ : Equiv.Perm (ZMod k)} (hσ : Function.Involutive σ) :
    Function.Involutive (coordPerm (n := n) σ) := fun a ↦ funext fun i ↦ hσ (a i)
/-- Reindexing along `tupleCastEquiv` leaves coordinatewise permutations unchanged. -/
@[simp] theorem permCongr_tupleCastEquiv_coordPerm {k n₁ n₂ : ℕ} (h : n₁ = n₂)
    (σ : Equiv.Perm (ZMod k)) : (tupleCastEquiv k h).permCongr (coordPerm σ) = coordPerm σ := by
  ext a i; rfl
/-- Applying `σ` pointwise preserves `IsPairSelectingSeq` for `coordPerm σ`. -/
theorem IsPairSelectingSeq.comp_coordPerm {k n m : ℕ} (σ : Equiv.Perm (ZMod k))
    {S : ℕ → ZMod k} (hS : IsPairSelectingSeq k n m (coordPerm σ) S) :
    IsPairSelectingSeq k n m (coordPerm σ) (fun t ↦ σ (S t)) := by
  have hwin : ∀ t, window (fun u ↦ σ (S u)) n t = coordPerm σ (window S n t) := fun _ ↦ rfl
  refine ⟨⟨hS.1.1, fun t ↦ by dsimp only; rw [hS.1.2.1 t], fun i j hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · rw [hwin i, hwin j] at hij; exact hS.1.2.2 i j ((coordPerm (n := n) σ).injective hij)
  · rw [hwin i, hwin j] at hij; exact hS.2 i j ((coordPerm (n := n) σ).injective hij)

/-- The fixed-point count of `coordPerm σ` equals `{ x : ZMod k | σ x = x }.ncard ^ n`. -/
theorem ncard_fixedPoints_coordPerm {k n : ℕ} [NeZero k] (σ : Equiv.Perm (ZMod k)) :
    { a : Fin n → ZMod k | coordPerm (n := n) σ a = a }.ncard =
      { x : ZMod k | σ x = x }.ncard ^ n := by
  classical
  let F : Finset (ZMod k) := Finset.univ.filter (fun x ↦ σ x = x)
  have hF : { x : ZMod k | σ x = x } = ↑F := by ext x; simp [F]
  have hFn : { a : Fin n → ZMod k | coordPerm (n := n) σ a = a } =
      ↑(Fintype.piFinset fun _ : Fin n ↦ F) := by ext a; simp [F, funext_iff, coordPerm_apply]
  rw [hF, hFn, Set.ncard_coe_finset, Set.ncard_coe_finset, Fintype.card_piFinset]; simp

/-- For involutive `σ` on `ZMod k`, any pair-selecting sequence for `coordPerm σ` of span `n`
and period `m` satisfies `m ≤ (k ^ n - { x | σ x = x }.ncard ^ n) / 2`. -/
theorem period_le_pairSelectingBound_coordPerm {k n m : ℕ} [NeZero k]
    {σ : Equiv.Perm (ZMod k)} (hσ : Function.Involutive σ)
    {S : ℕ → ZMod k} (hS : IsPairSelectingSeq k n m (coordPerm σ) S) :
    m ≤ (k ^ n - { x : ZMod k | σ x = x }.ncard ^ n) / 2 := by
  simpa only [ncard_fixedPoints_coordPerm] using
    period_le_pairSelectingBound (involutive_coordPerm hσ) hS

end CoordPermBound

section BinaryComplement

/-- The binary complement permutation on `ZMod 2` swapping `0` and `1`. -/
def binaryFlipPerm : Equiv.Perm (ZMod 2) := Equiv.addRight (1 : ZMod 2)
/-- Definitional unfolding of `binaryFlipPerm`. -/
lemma binaryFlipPerm_def : binaryFlipPerm = Equiv.addRight (1 : ZMod 2) := by rfl
/-- Evaluation of `binaryFlipPerm` on `ZMod 2`. -/
@[simp, grind =] theorem binaryFlipPerm_apply (x : ZMod 2) :
    binaryFlipPerm x = x + 1 := by rfl
/-- `binaryFlipPerm` is its own inverse. -/
@[simp] theorem binaryFlipPerm_symm :
    binaryFlipPerm.symm = binaryFlipPerm := by ext x; revert x; decide
/-- `binaryFlipPerm` is an involution on `ZMod 2`. -/
theorem involutive_binaryFlipPerm : Function.Involutive binaryFlipPerm :=
  fun x ↦ by revert x; decide
/-- `binaryFlipPerm` has no fixed points in `ZMod 2`. -/
theorem ncard_fixedPoints_binaryFlipPerm : { x : ZMod 2 | binaryFlipPerm x = x }.ncard = 0 := by
  have hemp : { x : ZMod 2 | binaryFlipPerm x = x } = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; revert x; decide
  rw [hemp, Set.ncard_empty]
/-- For `1 ≤ n`, any binary pair-selecting sequence for bit complement satisfies `m ≤ 2^(n-1)`. -/
theorem period_le_binaryComplementBound {n m : ℕ} (hn : 1 ≤ n)
    {S : ℕ → ZMod 2} (hS : IsPairSelectingSeq 2 n m (coordPerm binaryFlipPerm) S) :
    m ≤ 2 ^ (n - 1) := by
  have h := period_le_pairSelectingBound_coordPerm involutive_binaryFlipPerm hS
  rw [ncard_fixedPoints_binaryFlipPerm, zero_pow (by omega), Nat.sub_zero] at h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [pow_succ] using h

private lemma hammingNorm_eq_sum {n : ℕ} (u : Fin n → ZMod 2) :
    hammingNorm u = ∑ i : Fin n, if u i ≠ 0 then 1 else 0 := Finset.card_filter _ _

private lemma hammingNorm_cons {m : ℕ} (x : ZMod 2) (v : Fin m → ZMod 2) :
    hammingNorm (Fin.cons (α := fun _ ↦ ZMod 2) x v) =
      (if x ≠ 0 then 1 else 0) + hammingNorm v := by
  simp [hammingNorm_eq_sum, Fin.sum_univ_succ]

private lemma hammingNorm_snoc {m : ℕ} (v : Fin m → ZMod 2) (y : ZMod 2) :
    hammingNorm (Fin.snoc (α := fun _ ↦ ZMod 2) v y) =
      hammingNorm v + (if y ≠ 0 then 1 else 0) := by
  simp [hammingNorm_eq_sum, Fin.sum_univ_castSucc]

/-- Complementing all bits replaces Hamming weight `w` by `n - w`. -/
theorem hammingNorm_coordPerm_binaryFlipPerm {n : ℕ} (u : Fin n → ZMod 2) :
    hammingNorm (coordPerm binaryFlipPerm u) = n - hammingNorm u := by
  have hflip : ∀ b : ZMod 2, (b + 1 ≠ 0 ↔ ¬ b ≠ 0) := by decide
  have hcompl : Finset.univ.filter (fun i : Fin n ↦ coordPerm binaryFlipPerm u i ≠ 0) =
      (Finset.univ.filter (fun i : Fin n ↦ u i ≠ 0))ᶜ := by
    ext i; simpa [coordPerm_apply, binaryFlipPerm_apply] using hflip (u i)
  rw [hammingNorm, hcompl, Finset.card_compl, Fintype.card_fin, hammingNorm]

/-- Reindexing along `tupleCast` preserves Hamming weight. -/
@[simp] theorem hammingNorm_tupleCast {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₁ → ZMod 2) :
    hammingNorm (tupleCast h u) = hammingNorm u := by subst h; rfl

/-- The set of binary `n`-tuples of Hamming weight strictly less than `n / 2`. -/
def hammingBelowHalfSet (n : ℕ) : Set (Fin n → ZMod 2) := { u | 2 * hammingNorm u < n }
/-- Definitional unfolding of `hammingBelowHalfSet`. -/
lemma hammingBelowHalfSet_def (n : ℕ) :
    hammingBelowHalfSet n = { u | 2 * hammingNorm u < n } := by rfl
/-- Membership characterization of `hammingBelowHalfSet`. -/
@[simp, grind =] theorem mem_hammingBelowHalfSet_iff {n : ℕ} {u : Fin n → ZMod 2} :
    u ∈ hammingBelowHalfSet n ↔ 2 * hammingNorm u < n := by rfl
/-- If `u` has Hamming weight below `n / 2`, its binary complement does not. -/
theorem binaryFlip_not_mem_hammingBelowHalfSet {n : ℕ} {u : Fin n → ZMod 2}
    (hu : u ∈ hammingBelowHalfSet n) : coordPerm binaryFlipPerm u ∉ hammingBelowHalfSet n := by
  rw [mem_hammingBelowHalfSet_iff] at hu ⊢
  rw [hammingNorm_coordPerm_binaryFlipPerm]
  have hle : hammingNorm u ≤ n :=
    (hammingNorm_le_card_fintype (x := u)).trans_eq (Fintype.card_fin n)
  omega
/-- Subgraph of `B_2(m)` whose edges are `(m + 1)`-tuples of Hamming weight `< (m + 1) / 2`. -/
def hammingBelowHalfSubgraph (m : ℕ) : (deBruijnDigraphZMod 2 m).Subgraph :=
  subgraphOfEdges 2 m (hammingBelowHalfSet (m + 1))
/-- Definitional unfolding of `hammingBelowHalfSubgraph`. -/
lemma hammingBelowHalfSubgraph_def (m : ℕ) :
    hammingBelowHalfSubgraph m = subgraphOfEdges 2 m (hammingBelowHalfSet (m + 1)) := by rfl
/-- For `1 ≤ m`, `edgeSetOf (hammingBelowHalfSubgraph m) = hammingBelowHalfSet (m + 1)`. -/
@[simp] theorem edgeSetOf_hammingBelowHalfSubgraph {m : ℕ} (hm : 1 ≤ m) :
    edgeSetOf (hammingBelowHalfSubgraph m) = hammingBelowHalfSet (m + 1) :=
  edgeSetOf_subgraphOfEdges hm _
/-- For `1 ≤ m`, `hammingBelowHalfSubgraph m` avoids bit complementation. -/
theorem isPermAvoiding_hammingBelowHalfSubgraph {m : ℕ} (hm : 1 ≤ m) :
    IsPermAvoiding (coordPerm binaryFlipPerm) (hammingBelowHalfSubgraph m) := by
  rw [hammingBelowHalfSubgraph_def, isPermAvoiding_subgraphOfEdges_iff hm]
  exact fun _ hu ↦ binaryFlip_not_mem_hammingBelowHalfSet hu

/-- For odd `n`, exactly `2 ^ (n - 1)` binary `n`-tuples have Hamming weight below `n / 2`. -/
theorem ncard_hammingBelowHalfSet_of_odd {n : ℕ} (hodd : Odd n) :
    (hammingBelowHalfSet n).ncard = 2 ^ (n - 1) := by
  let A : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ 2 * hammingNorm u < n)
  let B : Finset (Fin n → ZMod 2) := A.image (coordPerm binaryFlipPerm)
  have hcardB : #B = #A :=
    Finset.card_image_of_injective A (coordPerm (n := n) binaryFlipPerm).injective
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦ by
    obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp huB
    rw [Finset.mem_filter] at huA hvA; exact binaryFlip_not_mem_hammingBelowHalfSet hvA.2 huA.2
  have hunion : A ∪ B = Finset.univ := by
    ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hu : u ∈ A
    · exact .inl hu
    · refine .inr (Finset.mem_image.mpr ⟨coordPerm binaryFlipPerm u, ?_,
        involutive_coordPerm involutive_binaryFlipPerm u⟩)
      rw [Finset.mem_filter] at hu ⊢
      have hnot : ¬ (2 * hammingNorm u < n) := fun h ↦ hu ⟨Finset.mem_univ _, h⟩
      have hle : hammingNorm u ≤ n :=
        (hammingNorm_le_card_fintype (x := u)).trans_eq (Fintype.card_fin n)
      obtain ⟨r, rfl⟩ := hodd
      exact ⟨Finset.mem_univ _, by rw [hammingNorm_coordPerm_binaryFlipPerm]; omega⟩
  have h2A : 2 * #A = 2 ^ n := by
    calc 2 * #A = #A + #B := by omega
      _ = #(A ∪ B) := (Finset.card_union_of_disjoint hdisj).symm
      _ = 2 ^ n := by rw [hunion]; simp [ZMod.card]
  have hn_pos : 0 < n := by obtain ⟨r, rfl⟩ := hodd; omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hfin_eq : hammingBelowHalfSet n = ↑A := by ext u; simp [A]
  rw [hfin_eq, Set.ncard_coe_finset]; omega

private lemma isBalanced_hammingBelowHalfSubgraph {m : ℕ} (hm : 1 ≤ m) :
    (hammingBelowHalfSubgraph m).spanningCoe.IsBalanced := by
  classical
  intro v; rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  let S_ext : Finset (ZMod 2) :=
    Finset.univ.filter fun x ↦ 2 * ((if x ≠ 0 then 1 else 0) + hammingNorm v) < m + 1
  have hadj : ∀ x y, (hammingBelowHalfSubgraph m).spanningCoe.Adj x y ↔
      ∃ e ∈ hammingBelowHalfSet (m + 1), edgeSrc e = x ∧ edgeTgt e = y :=
    fun x y ↦ subgraphOfEdges_adj_iff hm _ x y
  have hcons : ∀ {u} {e : Fin (m + 1) → ZMod 2},
      edgeSrc e = u → edgeTgt e = v → e = Fin.cons (u ⟨0, hm⟩) v := fun hu hv ↦ by
    ext i; exact Fin.cases (by rw [← hu]; rfl) (fun _ ↦ by rw [← hv]; rfl) i
  have hsnoc : ∀ {w} {e : Fin (m + 1) → ZMod 2},
      edgeSrc e = v → edgeTgt e = w → e = Fin.snoc v (w ⟨m - 1, by omega⟩) := fun hv hw ↦ by
    ext ⟨j, hj⟩
    by_cases hlt : j < m
    · rw [show (⟨j, hj⟩ : Fin (m + 1)) = (⟨j, hlt⟩ : Fin m).castSucc from rfl,
        Fin.snoc_castSucc, ← hv]; rfl
    · have hsl : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by ext; simp; omega
      rw [show (⟨j, hj⟩ : Fin (m + 1)) = Fin.last m from by ext; simp; omega,
        Fin.snoc_last, ← hw, edgeTgt_apply, hsl]
  have hin : #{u | (hammingBelowHalfSubgraph m).spanningCoe.Adj u v} = #S_ext := by
    refine Finset.card_bij (fun u _ ↦ u ⟨0, hm⟩) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
      (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj] at hu
      obtain ⟨e, he, hs, ht⟩ := hu
      rw [hcons hs ht, mem_hammingBelowHalfSet_iff, hammingNorm_cons] at he
      simpa [S_ext] using he
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj] at hu₁ hu₂
      obtain ⟨_, _, hs₁, ht₁⟩ := hu₁; obtain ⟨_, _, hs₂, ht₂⟩ := hu₂
      rw [← hs₁, ← hs₂, hcons hs₁ ht₁, hcons hs₂ ht₂, h]
    · simp only [S_ext, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨edgeSrc (Fin.cons x v), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj]
      exact ⟨Fin.cons x v, by simpa [hammingNorm_cons] using hx, rfl, Fin.tail_cons _ _⟩
  have hout : #{w | (hammingBelowHalfSubgraph m).spanningCoe.Adj v w} = #S_ext := by
    refine Finset.card_bij (fun w _ ↦ w ⟨m - 1, by omega⟩) (fun w hw ↦ ?_)
      (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj] at hw
      obtain ⟨e, he, hs, ht⟩ := hw
      rw [hsnoc hs ht, mem_hammingBelowHalfSet_iff, hammingNorm_snoc, add_comm] at he
      simpa [S_ext] using he
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj] at hw₁ hw₂
      obtain ⟨_, _, hs₁, ht₁⟩ := hw₁; obtain ⟨_, _, hs₂, ht₂⟩ := hw₂
      rw [← ht₁, ← ht₂, hsnoc hs₁ ht₁, hsnoc hs₂ ht₂, h]
    · simp only [S_ext, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨edgeTgt (Fin.snoc v x), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj]
        exact ⟨Fin.snoc v x, by simpa [hammingNorm_snoc, add_comm] using hx,
          Fin.init_snoc _ _, rfl⟩
      · have hsl : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by ext; simp; omega
        rw [edgeTgt_apply, hsl, Fin.snoc_last]
  rw [hin, hout]

private lemma reflTransGen_hammingBelowHalfSubgraph_zero {m : ℕ} (hm : 1 ≤ m)
    {v : Fin m → ZMod 2} (hv : v ∈ (hammingBelowHalfSubgraph m).verts) :
    Relation.ReflTransGen (hammingBelowHalfSubgraph m).Adj v (0 : Fin m → ZMod 2) := by
  have hlt : 2 * hammingNorm v < m + 1 := by
    obtain ⟨e, he, rfl | rfl⟩ := hv
    · have hsnoc : Fin.snoc (edgeSrc e) (e (Fin.last m)) = e := Fin.snoc_init_self e
      have hw := congrArg hammingNorm hsnoc
      rw [hammingNorm_snoc] at hw; rw [mem_hammingBelowHalfSet_iff] at he; omega
    · have hw := congrArg hammingNorm
        (by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i : Fin.cons (e 0) (edgeTgt e) = e)
      rw [hammingNorm_cons] at hw; rw [mem_hammingBelowHalfSet_iff] at he; omega
  have hstep : ∀ (t : ℕ) (w : Fin m → ZMod 2), 2 * hammingNorm w < m + 1 →
      ∃ w' : Fin m → ZMod 2, Relation.ReflTransGen (hammingBelowHalfSubgraph m).Adj w w' ∧
        2 * hammingNorm w' < m + 1 ∧ ∀ i (hi : m - t ≤ i) (him : i < m), w' ⟨i, him⟩ = 0 := by
    intro t; induction t with
    | zero => intro w hw; exact ⟨w, .refl, hw, fun i hi him ↦ by omega⟩
    | succ t ih =>
      intro w hw; obtain ⟨w₁, hwalk₁, hw₁, htail₁⟩ := ih w hw
      let w₂ : Fin m → ZMod 2 := edgeTgt (Fin.snoc w₁ 0)
      have hadj : (hammingBelowHalfSubgraph m).Adj w₁ w₂ := by
        rw [hammingBelowHalfSubgraph_def, subgraphOfEdges_adj_iff hm]
        refine ⟨Fin.snoc w₁ 0, ?_, Fin.init_snoc _ _, rfl⟩
        simpa [mem_hammingBelowHalfSet_iff, hammingNorm_snoc] using hw₁
      have hw₂_le : hammingNorm w₂ ≤ hammingNorm w₁ := by
        have hcons : Fin.cons (w₁ ⟨0, hm⟩) w₂ = Fin.snoc (α := fun _ ↦ ZMod 2) w₁ 0 := by
          ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
          rw [Fin.cons_zero, show (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc from rfl,
            Fin.snoc_castSucc]
        have hweq := congrArg hammingNorm hcons
        simp only [hammingNorm_cons, hammingNorm_snoc, ne_eq, not_true_eq_false,
          ↓reduceIte, add_zero] at hweq; omega
      refine ⟨w₂, hwalk₁.tail hadj, by omega, fun i hi him ↦ ?_⟩
      by_cases hlt' : i + 1 < m
      · simp only [w₂, edgeTgt_apply, show (⟨i, him⟩ : Fin m).succ =
          (⟨i + 1, hlt'⟩ : Fin m).castSucc from rfl, Fin.snoc_castSucc]
        exact htail₁ (i + 1) (by omega) hlt'
      · have hsl : (⟨i, him⟩ : Fin m).succ = Fin.last m := by ext; simp; omega
        simp only [w₂, edgeTgt_apply, hsl, Fin.snoc_last]
  obtain ⟨w, hwalk, _, hzeros⟩ := hstep m v hlt
  exact (funext fun i ↦ hzeros i.1 (by omega) i.2 : w = 0) ▸ hwalk

/-- For `2 ≤ n`, `hammingBelowHalfSubgraph (n - 1)` is an Eulerian subgraph of `B_2(n - 1)`. -/
theorem isEulerianSubgraph_hammingBelowHalfSubgraph {n : ℕ} (hn : 2 ≤ n) :
    IsEulerianSubgraph (hammingBelowHalfSubgraph (n - 1)) := by
  have hm : 1 ≤ n - 1 := by omega
  refine ⟨isBalanced_hammingBelowHalfSubgraph hm, ?_⟩
  have h0_mem : (0 : Fin (n - 1) → ZMod 2) ∈ (hammingBelowHalfSubgraph (n - 1)).verts :=
    ⟨0, by simp [mem_hammingBelowHalfSet_iff], .inl rfl⟩
  exact connected_coe_of_forall_reflTransGen (hammingBelowHalfSubgraph (n - 1))
    ⟨0, h0_mem⟩ 0 fun v hv ↦ reflTransGen_hammingBelowHalfSubgraph_zero hm hv

/-- For every odd `n ≥ 3`, there exists a maximal binary pair-selecting sequence of span `n` and
period `2 ^ (n - 1)` for bit complementation. -/
theorem exists_maximal_binaryComplement_of_odd {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    ∃ S : ℕ → ZMod 2, IsPairSelectingSeq 2 n (2 ^ (n - 1)) (coordPerm binaryFlipPerm) S := by
  have hm : 1 ≤ n - 1 := by omega
  have heq : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hcard : edgeCount (hammingBelowHalfSubgraph (n - 1)) = 2 ^ (n - 1) := by
    rw [edgeCount_def, edgeSetOf_hammingBelowHalfSubgraph hm]
    have hset : hammingBelowHalfSet (n - 1 + 1) =
        tupleCastEquiv 2 heq.symm '' hammingBelowHalfSet n := by
      ext u; simp only [Set.mem_image, mem_hammingBelowHalfSet_iff]
      refine ⟨fun hu ↦ ⟨tupleCast heq u, by simpa [heq] using hu, by ext i; rfl⟩, ?_⟩
      rintro ⟨v, hv, rfl⟩; change 2 * hammingNorm (tupleCast heq.symm v) < n - 1 + 1
      simpa [heq] using hv
    rw [hset, Set.ncard_image_of_injective _ (tupleCastEquiv 2 heq.symm).injective,
      ncard_hammingBelowHalfSet_of_odd hodd]
  have hp : IsPermAvoiding ((tupleCastEquiv 2 heq.symm).permCongr (coordPerm binaryFlipPerm))
      (hammingBelowHalfSubgraph (n - 1)) := by
    rw [permCongr_tupleCastEquiv_coordPerm]; exact isPermAvoiding_hammingBelowHalfSubgraph hm
  obtain ⟨S, hS, _⟩ := exists_isPairSelectingSeq_of_eulerianSubgraph (by omega : 2 ≤ n)
    Nat.one_le_two_pow hp (isEulerianSubgraph_hammingBelowHalfSubgraph (by omega)) hcard
  exact ⟨S, hS⟩

/-- For `n = 2`, there is no binary pair-selecting sequence of maximal period `2` for bit
complementation. -/
theorem not_exists_maximal_binaryComplement_two :
    ¬ ∃ S : ℕ → ZMod 2, IsPairSelectingSeq 2 2 2 (coordPerm binaryFlipPerm) S := by
  rintro ⟨S, hS⟩
  have hper2 : S 2 = S 0 := hS.1.2.1 0
  by_cases h01 : S 0 = S 1
  · have hwin : window S 2 0 = window S 2 1 := by
      ext j; fin_cases j <;> [exact h01; exact h01.symm.trans hper2.symm]
    have hmod : 0 ≡ 1 [MOD 2] := hS.1.2.2 0 1 hwin
    revert hmod; decide
  · have hflip : ∀ a b : ZMod 2, a ≠ b → b = binaryFlipPerm a := by decide
    refine hS.2 1 0 (by
      ext j; fin_cases j
      · exact hflip (S 0) (S 1) h01
      · exact hper2.trans (hflip (S 1) (S 0) (Ne.symm h01)))

/-- Decidable finite characterization of `IsPairSelectingSeq k n l.length p (listCycleSeq l)`. -/
theorem isPairSelectingSeq_listCycleSeq_iff {k n : ℕ} (p : Equiv.Perm (Fin n → ZMod k))
    (l : List (ZMod k)) (hm : 0 < l.length) :
    IsPairSelectingSeq k n l.length p (listCycleSeq l) ↔
      (∀ i j : Fin l.length, listWindowFin l hm n i = listWindowFin l hm n j → i = j) ∧
      (∀ i j : Fin l.length, listWindowFin l hm n i ≠ p (listWindowFin l hm n j)) := by
  have hwin : ∀ i : Fin l.length, listWindowFin l hm n i = window (listCycleSeq l) n i.1 :=
    fun i ↦ by
      rw [window_listCycleSeq l hm n i.1]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨hinj, havoid⟩ ↦ ?_⟩
  · rw [hwin i, hwin j] at hij
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (h.1.2.2 i.1 j.1 hij) i.2 j.2)
  · rw [hwin i, hwin j] at hij; exact h.2 i.1 j.1 hij
  · refine ⟨⟨hm, periodic_listCycleSeq l, fun s t hst ↦ ?_⟩, fun s t hst ↦ ?_⟩
    · rw [window_listCycleSeq l hm n s, window_listCycleSeq l hm n t] at hst
      exact congrArg Fin.val (hinj _ _ hst)
    · rw [window_listCycleSeq l hm n s, window_listCycleSeq l hm n t] at hst; exact havoid _ _ hst

/-- `[0, 1, 2]` is a `3`-ary orientable sequence of span `2` and period `3` (attaining
`(3 ^ 2 - 3) / 2 = 3`), whereas `tupleReverseEquiv 3 2` has `3` fixed points on `Fin 2 → ZMod 3`
so `(3 ^ 2 - 3 ^ 2) / 2 = 0 < 3`. -/
theorem orientable_counterexample_3_2 :
    IsOrientableSeq 3 2 3 (listCycleSeq [0, 1, 2]) ∧
      { a : Fin 2 → ZMod 3 | tupleReverseEquiv 3 2 a = a }.ncard = 3 := by
  refine ⟨(isPairSelectingSeq_listCycleSeq_iff (tupleReverseEquiv 3 2) [0, 1, 2]
    (by decide)).mpr ⟨by decide, by decide⟩, ?_⟩
  have hfin : { a : Fin 2 → ZMod 3 | tupleReverseEquiv 3 2 a = a } =
      ↑(Finset.univ.filter (fun a : Fin 2 → ZMod 3 ↦ tupleReverseEquiv 3 2 a = a)) := by
    ext a; simp
  rw [hfin, Set.ncard_coe_finset]; decide

/-- For `n = 4`, `[1, 1, 1, 1, 0, 0, 1, 0]` is a maximal binary pair-selecting sequence of period
`8` for bit complementation. -/
theorem isPairSelectingSeq_binaryComplement_four :
    IsPairSelectingSeq 2 4 8 (coordPerm binaryFlipPerm)
      (listCycleSeq [1, 1, 1, 1, 0, 0, 1, 0]) :=
  (isPairSelectingSeq_listCycleSeq_iff (coordPerm binaryFlipPerm)
    [1, 1, 1, 1, 0, 0, 1, 0] (by decide)).mpr ⟨by decide, by decide⟩

private lemma periodic_apply_mod {α : Type*} {f : ℕ → α} {m : ℕ}
    (hf : Function.Periodic f m) (t : ℕ) : f t = f (t % m) := by
  have hmul : ∀ q r : ℕ, f (r + q * m) = f r := fun q r ↦ by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hf, ih]
  conv_lhs => rw [← Nat.mod_add_div t m, Nat.mul_comm]
  exact hmul (t / m) (t % m)

private lemma four_window_unique_choices (v : Fin 4 → ZMod 2)
    (hc1 : listWindowFin [1, 1, 1, 1, v 0, v 1, v 2, v 3] (Nat.zero_lt_succ 7) 4 0 ≠
      listWindowFin [1, 1, 1, 1, v 0, v 1, v 2, v 3] (Nat.zero_lt_succ 7) 4 1)
    (hc2 : listWindowFin [1, 1, 1, 1, v 0, v 1, v 2, v 3] (Nat.zero_lt_succ 7) 4 0 ≠
      listWindowFin [1, 1, 1, 1, v 0, v 1, v 2, v 3] (Nat.zero_lt_succ 7) 4 7)
    (hc3 : listWindowFin [1, 1, 1, 1, v 0, v 1, v 2, v 3] (Nat.zero_lt_succ 7) 4 0 ≠
      coordPerm binaryFlipPerm
        (listWindowFin [1, 1, 1, 1, v 0, v 1, v 2, v 3] (Nat.zero_lt_succ 7) 4 4))
    (hc4 : listWindowFin [1, 1, 1, 1, v 0, v 1, v 2, v 3] (Nat.zero_lt_succ 7) 4 2 ≠
      listWindowFin [1, 1, 1, 1, v 0, v 1, v 2, v 3] (Nat.zero_lt_succ 7) 4 5) :
    (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1 ∧ v 3 = 0) ∨ (v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 0 ∧ v 3 = 0) := by
  revert v hc1 hc2 hc3 hc4; decide

private lemma rev_four_eq (u : ℕ) :
    listCycleSeq ([1, 1, 1, 1, 0, 1, 0, 0] : List (ZMod 2)) u =
      listCycleSeq ([1, 1, 1, 1, 0, 0, 1, 0] : List (ZMod 2)).reverse (u + 4) := by
  rw [periodic_apply_mod (periodic_listCycleSeq _) u,
    periodic_apply_mod (periodic_listCycleSeq _) (u + 4)]
  have hfin : ∀ a : Fin 8, listCycleSeq ([1, 1, 1, 1, 0, 1, 0, 0] : List (ZMod 2)) a.1 =
      listCycleSeq ([1, 1, 1, 1, 0, 0, 1, 0] : List (ZMod 2)).reverse (a.1 + 4) := by decide
  simpa [Nat.add_mod] using hfin ⟨u % 8, Nat.mod_lt u (by decide)⟩

/-- Uniqueness for `n = 4`: every binary pair-selecting sequence of span `4` and maximal period
`8` for bit complementation agrees with `[1, 1, 1, 1, 0, 0, 1, 0]` up to cyclic shift, reversal,
and bit-flip (`0 ↔ 1`). -/
theorem unique_binaryComplement_four {S : ℕ → ZMod 2}
    (hS : IsPairSelectingSeq 2 4 8 (coordPerm binaryFlipPerm) S) :
    ∃ (flip rev : Bool) (r : Fin 8), S = fun t ↦
      (if flip then binaryFlipPerm else Equiv.refl (ZMod 2))
        (listCycleSeq
          (if rev then [1, 1, 1, 1, 0, 0, 1, 0].reverse else [1, 1, 1, 1, 0, 0, 1, 0])
          (t + r.1)) := by
  classical
  have hinj : Set.InjOn (window S 4) (Finset.range 8) := fun i hi j hj hij ↦
    Nat.ModEq.eq_of_lt_of_lt (hS.1.2.2 i j hij)
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  let E : Finset (Fin 4 → ZMod 2) := (Finset.range 8).image (window S 4)
  let pE : Finset (Fin 4 → ZMod 2) := E.image (coordPerm binaryFlipPerm)
  have hcardE : #E = 8 := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcardpE : #pE = 8 := by
    rw [Finset.card_image_of_injective E (coordPerm (n := 4) binaryFlipPerm).injective, hcardE]
  have hdisj : Disjoint E pE := Finset.disjoint_left.mpr fun x hxE hxpE ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxE
    obtain ⟨y, hyE, hyx⟩ := Finset.mem_image.mp hxpE
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyE
    exact hS.2 i j hyx.symm
  have huniv : E ∪ pE = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_union_of_disjoint hdisj, hcardE, hcardpE]; simp [ZMod.card])
  have hex_shift : ∃ (flip : Bool) (S' : ℕ → ZMod 2) (r₀ : ℕ), r₀ < 8 ∧
      (∀ t, S t = (if flip then binaryFlipPerm else Equiv.refl (ZMod 2)) (S' t)) ∧
      IsPairSelectingSeq 2 4 8 (coordPerm binaryFlipPerm) S' ∧
      window S' 4 r₀ = fun _ : Fin 4 ↦ (1 : ZMod 2) := by
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (fun _ : Fin 4 ↦ (1 : ZMod 2))) with
      hE | hpE
    · obtain ⟨r₀, hr₀, hr_eq⟩ := Finset.mem_image.mp hE
      exact ⟨false, S, r₀, Finset.mem_range.mp hr₀, fun _ ↦ rfl, hS, hr_eq⟩
    · obtain ⟨y, hyE, hy_eq⟩ := Finset.mem_image.mp hpE
      obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hyE
      refine ⟨true, fun t ↦ binaryFlipPerm (S t), r₀, Finset.mem_range.mp hr₀,
        fun t ↦ (involutive_binaryFlipPerm (S t)).symm, hS.comp_coordPerm binaryFlipPerm, hy_eq⟩
  obtain ⟨flip, S', r₀, hr₀, hS_eq, hS', hones'⟩ := hex_shift
  let S'' : ℕ → ZMod 2 := fun t ↦ S' (t + r₀)
  have hS'' : IsPairSelectingSeq 2 4 8 (coordPerm binaryFlipPerm) S'' := hS'.shift r₀
  have hones'' : window S'' 4 0 = fun _ : Fin 4 ↦ (1 : ZMod 2) := by
    ext j; simpa [S'', window_apply, Nat.add_comm] using congrFun hones' j
  let v : Fin 4 → ZMod 2 := fun j ↦ S'' (4 + j.1)
  let lv : List (ZMod 2) := [1, 1, 1, 1, v 0, v 1, v 2, v 3]
  have hS''_eq : S'' = listCycleSeq lv := by
    have h0123 : ∀ j : Fin 4, S'' j.1 = 1 := fun j ↦ by
      simpa [window_apply] using congrFun hones'' j
    have hidx : ∀ k : Fin 8, S'' k.1 = lv[k.1]'k.2 := fun k ↦ by
      fin_cases k <;>
        [exact h0123 0; exact h0123 1; exact h0123 2; exact h0123 3; rfl; rfl; rfl; rfl]
    ext t; rw [periodic_apply_mod hS''.1.2.1 t, listCycleSeq_of_ne_nil (List.cons_ne_nil _ _)]
    exact hidx ⟨t % 8, Nat.mod_lt t (by decide)⟩
  have hlist := (isPairSelectingSeq_listCycleSeq_iff (coordPerm binaryFlipPerm) lv
    (Nat.zero_lt_succ 7)).mp (hS''_eq ▸ hS'')
  have hv_cases := four_window_unique_choices v
    (fun heq ↦ absurd (hlist.1 0 1 heq) (by decide : (0 : Fin 8) ≠ 1))
    (fun heq ↦ absurd (hlist.1 0 7 heq) (by decide : (0 : Fin 8) ≠ 7))
    (hlist.2 0 4) (fun heq ↦ absurd (hlist.1 2 5 heq) (by decide : (2 : Fin 8) ≠ 5))
  have hshift : ∃ (rev : Bool) (c : ℕ), ∀ u, S'' u = listCycleSeq
      (if rev then [1, 1, 1, 1, 0, 0, 1, 0].reverse else [1, 1, 1, 1, 0, 0, 1, 0]) (u + c) := by
    rcases hv_cases with ⟨hv0, hv1, hv2, hv3⟩ | ⟨hv0, hv1, hv2, hv3⟩
    · refine ⟨false, 0, fun u ↦ ?_⟩
      rw [hS''_eq, show lv = [1, 1, 1, 1, 0, 0, 1, 0] by dsimp [lv]; rw [hv0, hv1, hv2, hv3]]; rfl
    · refine ⟨true, 4, fun u ↦ ?_⟩
      rw [hS''_eq, show lv = [1, 1, 1, 1, 0, 1, 0, 0] by dsimp [lv]; rw [hv0, hv1, hv2, hv3]]
      exact rev_four_eq u
  obtain ⟨rev, c, hc⟩ := hshift
  refine ⟨flip, rev, ⟨(8 - r₀ + c) % 8, Nat.mod_lt _ (by decide)⟩, funext fun t ↦ ?_⟩
  have hS'_per : S' t = S'' (t + (8 - r₀)) := by
    dsimp only [S'']; rw [Nat.add_assoc, show 8 - r₀ + r₀ = 8 by omega]; exact (hS'.1.2.1 t).symm
  rw [hS_eq t, hS'_per, hc]
  have hlen : (if rev then ([1, 1, 1, 1, 0, 0, 1, 0] : List (ZMod 2)).reverse
      else [1, 1, 1, 1, 0, 0, 1, 0]).length = 8 := by cases rev <;> rfl
  have hper := hlen ▸ periodic_listCycleSeq
    (if rev then ([1, 1, 1, 1, 0, 0, 1, 0] : List (ZMod 2)).reverse else [1, 1, 1, 1, 0, 0, 1, 0])
  rw [periodic_apply_mod hper (t + (8 - r₀) + c),
    periodic_apply_mod hper (t + (8 - r₀ + c) % 8)]
  simp [Nat.add_assoc, Nat.add_mod]

end BinaryComplement

end Papers.arxiv_2603_25286
