module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.Defs
public import Papers.arxiv_2606_25612.WitnessPrimitives
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic Rectangular Boolean Matrix Multiplication Witnesses

This file constructs the full deterministic, zero-axiom algorithm computing the witness matrix
of a rectangular Boolean matrix product `A * B` (`A : a × n`, `B : n × b`) using only
`polylog(n)` rectangular integer matrix multiplications (the combinatorial core of **Theorem 1.2**,
`thm:witness-det`, `main.tex:385-387`, following Alon, Galil, Margalit, and Naor 1992 / Alon and
Naor 1996).

## Main definitions

* `Papers.arxiv_2606_25612.maskedNatMat`, `Papers.arxiv_2606_25612.weightedNatMat`: masked
  `0/1` and index-weighted integer matrices for unique-witness recovery.
* `Papers.arxiv_2606_25612.uniqueWitnessUpdate`, `Papers.arxiv_2606_25612.isolateAndUpdate`:
  unique-witness extraction and prime-polynomial isolation loop.
* `Papers.arxiv_2606_25612.halvingLoop`, `Papers.arxiv_2606_25612.bucketRounds`: deterministic
  halving and dyadic-bucket resolution.
* `Papers.arxiv_2606_25612.detWitnessMul`: complete deterministic witness-matrix algorithm.
* `Papers.arxiv_2606_25612.detWitnessMulMMCount`: exact count of rectangular integer matrix
  multiplications performed by `detWitnessMul`.

## Main results

* `Papers.arxiv_2606_25612.detWitnessMul_isWitnessMatrix`: `detWitnessMul` always computes a
  valid witness matrix (`IsWitnessMatrix A B (detWitnessMul A B)`).
* `Papers.arxiv_2606_25612.detWitnessMulMMCount_le_polylog`: explicit `O((log₂ n + 1)^15)`
  bound on the number of rectangular integer matrix multiplications.
-/

public section

namespace Papers.arxiv_2606_25612

open scoped BigOperators

/-! ### Masked integer matrix products and unique witness extraction -/

/-- `0/1` matrix `A` masked to columns satisfying `U`. -/
@[expose] def maskedNatMat {a n : ℕ} (A : Matrix (Fin a) (Fin n) Bool) (U : Fin n → Bool) :
    Matrix (Fin a) (Fin n) ℕ :=
  Matrix.of fun i k ↦ if A i k && U k then 1 else 0

/-- Entry formula for `maskedNatMat`. -/
theorem maskedNatMat_apply {a n : ℕ} (A : Matrix (Fin a) (Fin n) Bool) (U : Fin n → Bool)
    (i : Fin a) (k : Fin n) :
    maskedNatMat A U i k = if A i k && U k then 1 else 0 := rfl

/-- Column-index-weighted matrix `A'` masked to columns satisfying `U`. -/
@[expose] def weightedNatMat {a n : ℕ} (A : Matrix (Fin a) (Fin n) Bool) (U : Fin n → Bool) :
    Matrix (Fin a) (Fin n) ℕ :=
  Matrix.of fun i k ↦ if A i k && U k then k.val else 0

/-- Entry formula for `weightedNatMat`. -/
theorem weightedNatMat_apply {a n : ℕ} (A : Matrix (Fin a) (Fin n) Bool) (U : Fin n → Bool)
    (i : Fin a) (k : Fin n) :
    weightedNatMat A U i k = if A i k && U k then k.val else 0 := rfl

/-- The witness set of pair `(i, j)` restricted to column mask `U`. -/
@[expose] def witnessSet {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (U : Fin n → Bool) (i : Fin a) (j : Fin b) :
    Finset (Fin n) :=
  Finset.univ.filter fun k ↦ A i k = true ∧ B k j = true ∧ U k = true

/-- `(maskedNatMat A U * boolMatrixToNat B) i j` equals `|witnessSet A B U i j|`. -/
theorem maskedNatMat_mul_eq_card {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (U : Fin n → Bool) (i : Fin a) (j : Fin b) :
    (maskedNatMat A U * boolMatrixToNat B) i j = (witnessSet A B U i j).card := by
  simp only [Matrix.mul_apply, maskedNatMat_apply, boolMatrixToNat_apply, witnessSet,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases A i k <;> cases U k <;> cases B k j <;> rfl

/-- When `(maskedNatMat A U * boolMatrixToNat B) i j = 1`, the weighted integer product
`(weightedNatMat A U * boolMatrixToNat B) i j` returns `k₀.val` for the unique witness
`k₀ ∈ witnessSet A B U i j`. -/
theorem weightedNatMat_mul_of_card_eq_one {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (U : Fin n → Bool) (i : Fin a) (j : Fin b)
    (h1 : (maskedNatMat A U * boolMatrixToNat B) i j = 1) :
    ∃ k₀ : Fin n, A i k₀ = true ∧ B k₀ j = true ∧ U k₀ = true ∧
      (weightedNatMat A U * boolMatrixToNat B) i j = k₀.val := by
  rw [maskedNatMat_mul_eq_card] at h1
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h1
  have hmem : k₀ ∈ witnessSet A B U i j := by rw [hk₀]; exact Finset.mem_singleton_self k₀
  rw [witnessSet, Finset.mem_filter] at hmem
  refine ⟨k₀, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ?_⟩
  have hsum : (weightedNatMat A U * boolMatrixToNat B) i j =
      ∑ k ∈ witnessSet A B U i j, k.val := by
    simp only [Matrix.mul_apply, weightedNatMat_apply, boolMatrixToNat_apply, witnessSet,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases A i k <;> cases U k <;> cases B k j <;> simp
  rw [hsum, hk₀, Finset.sum_singleton]

/-- Partial witness matrix invariant: every `some k` entry is a genuine witness for `A * B`. -/
@[expose] def IsPartialWitness {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (W : Matrix (Fin a) (Fin b) (Option (Fin n))) : Prop :=
  ∀ (i : Fin a) (j : Fin b) (k : Fin n), W i j = some k → A i k = true ∧ B k j = true

/-- One unique-witness extraction step using 2 rectangular integer matrix multiplications. -/
@[expose] def uniqueWitnessUpdate {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (U : Fin n → Bool)
    (W : Matrix (Fin a) (Fin b) (Option (Fin n))) : Matrix (Fin a) (Fin b) (Option (Fin n)) :=
  let Cnt := maskedNatMat A U * boolMatrixToNat B
  let Sum := weightedNatMat A U * boolMatrixToNat B
  Matrix.of fun i j ↦
    match W i j with
    | some k => some k
    | none =>
      if h : Cnt i j = 1 ∧ Sum i j < n then some ⟨Sum i j, h.2⟩ else none

/-- Entry formula for `uniqueWitnessUpdate`. -/
theorem uniqueWitnessUpdate_apply {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (U : Fin n → Bool)
    (W : Matrix (Fin a) (Fin b) (Option (Fin n))) (i : Fin a) (j : Fin b) :
    uniqueWitnessUpdate A B U W i j =
      match W i j with
      | some k => some k
      | none =>
        if h : (maskedNatMat A U * boolMatrixToNat B) i j = 1 ∧
            (weightedNatMat A U * boolMatrixToNat B) i j < n then
          some ⟨(weightedNatMat A U * boolMatrixToNat B) i j, h.2⟩
        else none := rfl

theorem uniqueWitnessUpdate_spec {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (U : Fin n → Bool)
    {W : Matrix (Fin a) (Fin b) (Option (Fin n))} (hW : IsPartialWitness A B W) :
    IsPartialWitness A B (uniqueWitnessUpdate A B U W) ∧
    (∀ i j, (W i j).isSome = true → (uniqueWitnessUpdate A B U W i j).isSome = true) ∧
    (∀ i j, (witnessSet A B U i j).card = 1 → (uniqueWitnessUpdate A B U W i j).isSome = true) := by
  refine ⟨fun i j k hk ↦ ?_, fun i j hsome ↦ ?_, fun i j hcard ↦ ?_⟩
  · simp only [uniqueWitnessUpdate, Matrix.of_apply] at hk
    cases hWij : W i j with
    | some k' =>
      simp only [hWij, Option.some.injEq] at hk
      subst hk
      exact hW i j k' hWij
    | none =>
      simp only [hWij] at hk
      split_ifs at hk with hcond
      simp only [Option.some.injEq] at hk
      obtain ⟨k₀, hA, hB, _, hval⟩ := weightedNatMat_mul_of_card_eq_one A B U i j hcond.1
      have hkk₀ : k = k₀ := by
        rw [← hk]; ext; exact hval
      exact hkk₀ ▸ ⟨hA, hB⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
    simp [uniqueWitnessUpdate, hk]
  · simp only [uniqueWitnessUpdate, Matrix.of_apply]
    cases hWij : W i j with
    | some _ => rfl
    | none =>
      have hcnt : (maskedNatMat A U * boolMatrixToNat B) i j = 1 := by
        rw [maskedNatMat_mul_eq_card]; exact hcard
      obtain ⟨k₀, _, _, _, hval⟩ := weightedNatMat_mul_of_card_eq_one A B U i j hcnt
      have hcond : (maskedNatMat A U * boolMatrixToNat B) i j = 1 ∧
          (weightedNatMat A U * boolMatrixToNat B) i j < n := ⟨hcnt, hval ▸ k₀.isLt⟩
      simp [hcond]

/-! ### Prime-polynomial isolation loop -/

/-- All `(α, y)` pairs in `Fin q × Fin q` as a deterministic list. -/
@[expose] def isoPairs (q : ℕ) : List (Fin q × Fin q) :=
  (List.finRange q).flatMap fun α ↦ (List.finRange q).map fun y ↦ (α, y)

/-- Explicit `flatMap` expansion of `isoPairs`. -/
theorem isoPairs_eq_flatMap (q : ℕ) :
    isoPairs q = (List.finRange q).flatMap fun α ↦ (List.finRange q).map fun y ↦ (α, y) := rfl

/-- Run prime-polynomial isolation over all `(α, y) ∈ Fin q × Fin q` restricted to `U`. -/
@[expose] def isolateAndUpdate {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (q r : ℕ) (U : Fin n → Bool)
    (W : Matrix (Fin a) (Fin b) (Option (Fin n))) : Matrix (Fin a) (Fin b) (Option (Fin n)) :=
  (isoPairs q).foldl (fun Wcur p ↦
    uniqueWitnessUpdate A B (fun k ↦ U k && isoSubset q r p.1.val p.2.val k.val) Wcur) W

/-- Fold representation of `isolateAndUpdate` over `isoPairs q`. -/
theorem isolateAndUpdate_eq_foldl {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (q r : ℕ) (U : Fin n → Bool)
    (W : Matrix (Fin a) (Fin b) (Option (Fin n))) :
    isolateAndUpdate A B q r U W =
      (isoPairs q).foldl (fun Wcur p ↦
        uniqueWitnessUpdate A B (fun k ↦ U k && isoSubset q r p.1.val p.2.val k.val) Wcur) W :=
  rfl

private theorem foldl_uniqueWitness_mono {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) :
    ∀ (l : List (Fin n → Bool)) (W : Matrix (Fin a) (Fin b) (Option (Fin n))),
      IsPartialWitness A B W →
      IsPartialWitness A B (l.foldl (fun Wcur mask ↦ uniqueWitnessUpdate A B mask Wcur) W) ∧
      (∀ i j, (W i j).isSome = true →
        (l.foldl (fun Wcur mask ↦ uniqueWitnessUpdate A B mask Wcur) W i j).isSome = true) ∧
      (∀ mask ∈ l, ∀ i j, (witnessSet A B mask i j).card = 1 →
        (l.foldl (fun Wcur mask ↦ uniqueWitnessUpdate A B mask Wcur) W i j).isSome = true)
  | [], W, hW => ⟨hW, fun _ _ h ↦ h, fun _ h ↦ nomatch h⟩
  | m :: ms, W, hW => by
    obtain ⟨hW1, hmono1, hres1⟩ := uniqueWitnessUpdate_spec A B m hW
    obtain ⟨hW2, hmono2, hres2⟩ := foldl_uniqueWitness_mono A B ms (uniqueWitnessUpdate A B m W) hW1
    refine ⟨hW2, fun i j h ↦ hmono2 i j (hmono1 i j h), fun mask hmem i j hcard ↦ ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hmono2 i j (hres1 i j hcard)
    · exact hres2 mask hmem' i j hcard

theorem isolateAndUpdate_spec {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) {q r M : ℕ} (hq : Nat.Prime q) (hn : n ≤ q ^ r)
    (hMr : M * r < q) (U : Fin n → Bool)
    {W : Matrix (Fin a) (Fin b) (Option (Fin n))} (hW : IsPartialWitness A B W) :
    IsPartialWitness A B (isolateAndUpdate A B q r U W) ∧
    (∀ i j, (W i j).isSome = true → (isolateAndUpdate A B q r U W i j).isSome = true) ∧
    (∀ i j, 1 ≤ (witnessSet A B U i j).card → (witnessSet A B U i j).card ≤ M →
      (isolateAndUpdate A B q r U W i j).isSome = true) := by
  have hfold : isolateAndUpdate A B q r U W =
      ((isoPairs q).map fun p k ↦ U k && isoSubset q r p.1.val p.2.val k.val).foldl
        (fun Wcur mask ↦ uniqueWitnessUpdate A B mask Wcur) W := by
    simp [isolateAndUpdate, List.foldl_map]
  rw [hfold]
  obtain ⟨hW', hmono, hres⟩ := foldl_uniqueWitness_mono A B _ W hW
  refine ⟨hW', hmono, fun i j h1 hM ↦ ?_⟩
  obtain ⟨α, y, huniq⟩ := exists_isoSubset_unique hq hn h1 hM hMr
  have hmem : (fun k ↦ U k && isoSubset q r α.val y.val k.val) ∈
      (isoPairs q).map fun p k ↦ U k && isoSubset q r p.1.val p.2.val k.val := by
    rw [List.mem_map]
    refine ⟨(α, y), ?_, rfl⟩
    simp [isoPairs]
  have hcard : (witnessSet A B (fun k ↦ U k && isoSubset q r α.val y.val k.val) i j).card = 1 := by
    convert huniq using 2
    ext k
    simp [witnessSet, Bool.and_eq_true, and_assoc]
  exact hres _ hmem i j hcard

/-! ### Deterministic halving loop and full witness algorithm -/

/-- All `(α, a, b)` triples in `Fin p × Fin p × Fin p` as a deterministic list. -/
@[expose] def halvingTriples (p : ℕ) : List (Fin p × Fin p × Fin p) :=
  (List.finRange p).flatMap fun α ↦
    (List.finRange p).flatMap fun a ↦
      (List.finRange p).map fun b ↦ (α, a, b)

/-- Explicit `flatMap` expansion of `halvingTriples`. -/
theorem halvingTriples_eq_flatMap (p : ℕ) :
    halvingTriples p =
      (List.finRange p).flatMap fun α ↦
        (List.finRange p).flatMap fun a ↦
          (List.finRange p).map fun b ↦ (α, a, b) := rfl

private theorem mem_halvingTriples {p : ℕ} (idx : Fin p × Fin p × Fin p) :
    idx ∈ halvingTriples p := by
  rcases idx with ⟨α, a, b⟩
  simp [halvingTriples]

/-- Number of active pairs `(i, j)` staying inside `halvingBand K` under halving triple `idx`. -/
@[expose] def halvingScore {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p K : ℕ) (U : Fin n → Bool)
    (C : Matrix (Fin a) (Fin b) ℕ) (active : Finset (Fin a × Fin b))
    (idx : Fin p × Fin p × Fin p) : ℕ :=
  let U' := fun k ↦ U k && halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val
  let C' := maskedNatMat A U' * boolMatrixToNat B
  (active.filter fun ij ↦ halvingBand K (C ij.1 ij.2) (C' ij.1 ij.2) = true).card

/-- Deterministic maximizer of `halvingScore` over `halvingTriples p`. -/
@[expose] def bestHalvingIdx {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p K : ℕ) (hp : 0 < p) (U : Fin n → Bool)
    (C : Matrix (Fin a) (Fin b) ℕ) (active : Finset (Fin a × Fin b)) : Fin p × Fin p × Fin p :=
  let zero : Fin p := ⟨0, hp⟩
  (halvingTriples p).foldl (fun best idx ↦
    if halvingScore A B p K U C active best < halvingScore A B p K U C active idx
    then idx else best) (zero, zero, zero)

private theorem foldl_argmax_ge {α : Type*} (score : α → ℕ) :
    ∀ (l : List α) (init : α),
      score init ≤ score (l.foldl (fun best x ↦ if score best < score x then x else best) init) ∧
      ∀ x ∈ l, score x ≤
        score (l.foldl (fun best x ↦ if score best < score x then x else best) init)
  | [], init => ⟨le_rfl, fun _ h ↦ nomatch h⟩
  | y :: ys, init => by
    simp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨h1, h2⟩ := foldl_argmax_ge score ys y
      refine ⟨le_trans (le_of_lt hlt) h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1
      · exact h2 x hx'
    · obtain ⟨h1, h2⟩ := foldl_argmax_ge score ys init
      refine ⟨h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (Nat.le_of_not_lt hlt) h1
      · exact h2 x hx'

/-- Averaging guarantee for `bestHalvingIdx`: if every active pair has witness count
`C i j = |witnessSet A B U i j| ≥ 2048 * K^3`, then `bestHalvingIdx` retains at least a
`(4K - 1) / (4K)` fraction of `active`. -/
theorem bestHalvingIdx_spec {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) {p K : ℕ} (hK : 1 ≤ K) (hp : Nat.Prime p)
    (hp_gt : 2048 * K ^ 4 < p) (hn : n ≤ p ^ K) (U : Fin n → Bool)
    (C : Matrix (Fin a) (Fin b) ℕ) (active : Finset (Fin a × Fin b))
    (hC : ∀ ij ∈ active, C ij.1 ij.2 = (witnessSet A B U ij.1 ij.2).card)
    (hbig : ∀ ij ∈ active, 2048 * K ^ 3 ≤ (witnessSet A B U ij.1 ij.2).card) :
    (4 * K - 1) * active.card ≤
      4 * K * halvingScore A B p K U C active (bestHalvingIdx A B p K hp.pos U C active) := by
  let idxBest := bestHalvingIdx A B p K hp.pos U C active
  have hmax : ∀ idx : Fin p × Fin p × Fin p,
      halvingScore A B p K U C active idx ≤ halvingScore A B p K U C active idxBest := fun idx ↦
    (foldl_argmax_ge (halvingScore A B p K U C active) (halvingTriples p)
      (⟨0, hp.pos⟩, ⟨0, hp.pos⟩, ⟨0, hp.pos⟩)).2 idx (mem_halvingTriples idx)
  let badPair : (Fin p × Fin p × Fin p) → (Fin a × Fin b) → Bool := fun idx ij ↦
    !halvingBand K (C ij.1 ij.2)
      ((witnessSet A B (fun k ↦ U k && halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val)
        ij.1 ij.2).card)
  have hscore_add_bad : ∀ idx : Fin p × Fin p × Fin p,
      halvingScore A B p K U C active idx +
        (active.filter fun ij ↦ badPair idx ij = true).card = active.card := by
    intro idx
    have hsc : halvingScore A B p K U C active idx =
        (active.filter fun ij ↦ badPair idx ij = false).card := by
      simp only [halvingScore, badPair, Bool.not_eq_false']
      congr 1
      ext ij
      simp [maskedNatMat_mul_eq_card]
    rw [hsc]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    cases badPair idx ij <;> rfl
  have hsum_bad : 4 * K * ∑ idx : Fin p × Fin p × Fin p,
      (active.filter fun ij ↦ badPair idx ij = true).card ≤ active.card * p ^ 3 := by
    have hswap : ∑ idx : Fin p × Fin p × Fin p,
        (active.filter fun ij ↦ badPair idx ij = true).card =
        ∑ ij ∈ active, ((Finset.univ : Finset (Fin p × Fin p × Fin p)).filter
          fun idx ↦ badPair idx ij = true).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ ij ∈ active, 4 * K * ((Finset.univ : Finset (Fin p × Fin p × Fin p)).filter
          fun idx ↦ badPair idx ij = true).card
        ≤ ∑ _ij ∈ active, p ^ 3 := by
          refine Finset.sum_le_sum fun ij hij ↦ ?_
          have hbad_eq : ((Finset.univ : Finset (Fin p × Fin p × Fin p)).filter
              fun idx ↦ badPair idx ij = true) =
              (Finset.univ : Finset (Fin p × Fin p × Fin p)).filter fun idx ↦
                halvingBand K (witnessSet A B U ij.1 ij.2).card
                  ((witnessSet A B U ij.1 ij.2).filter fun k ↦
                    halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val = true).card =
                      false := by
            ext idx
            have hws : witnessSet A B
                (fun k ↦ U k && halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val)
                ij.1 ij.2 =
                (witnessSet A B U ij.1 ij.2).filter fun k ↦
                  halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val = true := by
              ext k
              simp [witnessSet, Bool.and_eq_true, and_assoc]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, badPair, Bool.not_eq_true',
              hC ij hij, hws]
          rw [hbad_eq]
          exact card_bad_halving_le hK hp hp_gt hn (hbig ij hij)
      _ = active.card * p ^ 3 := by simp
  have hsum_score :
      (∑ idx : Fin p × Fin p × Fin p, halvingScore A B p K U C active idx) +
      (∑ idx : Fin p × Fin p × Fin p, (active.filter fun ij ↦ badPair idx ij = true).card) =
      p ^ 3 * active.card := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hscore_add_bad]
    simp [pow_succ, mul_assoc]
  have hsum_le : ∑ idx : Fin p × Fin p × Fin p, halvingScore A B p K U C active idx ≤
      p ^ 3 * halvingScore A B p K U C active idxBest := by
    calc ∑ idx : Fin p × Fin p × Fin p, halvingScore A B p K U C active idx
        ≤ ∑ _idx : Fin p × Fin p × Fin p, halvingScore A B p K U C active idxBest :=
          Finset.sum_le_sum fun idx _ ↦ hmax idx
      _ = p ^ 3 * halvingScore A B p K U C active idxBest := by simp [pow_succ, mul_assoc]
  have hp3_pos : 0 < p ^ 3 := pow_pos hp.pos 3
  have hmul : p ^ 3 * ((4 * K - 1) * active.card) ≤
      p ^ 3 * (4 * K * halvingScore A B p K U C active idxBest) := by
    zify [show 1 ≤ 4 * K by omega] at hsum_bad hsum_score hsum_le ⊢
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hp3_pos

/-- `s` deterministic halving steps returning `(finalMask, finalCounts, survivingActive)`. -/
@[expose] def halvingLoop {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p K : ℕ) (hp : 0 < p) :
    ℕ → (Fin n → Bool) → Matrix (Fin a) (Fin b) ℕ → Finset (Fin a × Fin b) →
      (Fin n → Bool) × Matrix (Fin a) (Fin b) ℕ × Finset (Fin a × Fin b)
  | 0, U, C, active => (U, C, active)
  | s + 1, U, C, active =>
    let idx := bestHalvingIdx A B p K hp U C active
    let U' := fun k ↦ U k && halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val
    let C' := maskedNatMat A U' * boolMatrixToNat B
    let active' := active.filter fun ij ↦ halvingBand K (C ij.1 ij.2) (C' ij.1 ij.2) = true
    halvingLoop A B p K hp s U' C' active'

/-- Base equation for `halvingLoop` at `0` steps. -/
theorem halvingLoop_zero {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p K : ℕ) (hp : 0 < p)
    (U : Fin n → Bool) (C : Matrix (Fin a) (Fin b) ℕ) (active : Finset (Fin a × Fin b)) :
    halvingLoop A B p K hp 0 U C active = (U, C, active) := rfl

/-- Step equation for `halvingLoop` at `s + 1` steps. -/
theorem halvingLoop_succ {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p K : ℕ) (hp : 0 < p) (s : ℕ)
    (U : Fin n → Bool) (C : Matrix (Fin a) (Fin b) ℕ) (active : Finset (Fin a × Fin b)) :
    halvingLoop A B p K hp (s + 1) U C active =
      let idx := bestHalvingIdx A B p K hp U C active
      let U' := fun k ↦ U k && halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val
      let C' := maskedNatMat A U' * boolMatrixToNat B
      let active' := active.filter fun ij ↦ halvingBand K (C ij.1 ij.2) (C' ij.1 ij.2) = true
      halvingLoop A B p K hp s U' C' active' := rfl

private theorem halvingLoop_spec {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) {p K t₀ t : ℕ} (hK : 1 ≤ K) (hp : Nat.Prime p)
    (hp_gt : 2048 * K ^ 4 < p) (hn : n ≤ p ^ K)
    (ht₀_lo : 4096 * K ^ 3 < 2 ^ t₀) (ht₀_hi : 2 ^ t₀ ≤ 2 * (4096 * K ^ 3))
    (ht_lt : t < K) (ht_ge : t₀ ≤ t) :
    ∀ (j s : ℕ), j + s = t - t₀ →
      ∀ (U : Fin n → Bool) (C₀ C : Matrix (Fin a) (Fin b) ℕ) (active : Finset (Fin a × Fin b)),
      (∀ ij ∈ active, 2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1)) →
      (∀ ij ∈ active, C ij.1 ij.2 = (witnessSet A B U ij.1 ij.2).card) →
      (∀ ij ∈ active,
        (4 * K - 1) ^ j * C₀ ij.1 ij.2 ≤ (8 * K) ^ j * C ij.1 ij.2 ∧
        (8 * K) ^ j * C ij.1 ij.2 ≤ (4 * K + 1) ^ j * C₀ ij.1 ij.2) →
      let res := halvingLoop A B p K hp.pos s U C active
      res.2.2 ⊆ active ∧
      (4 * K - 1) ^ s * active.card ≤ (4 * K) ^ s * res.2.2.card ∧
      (∀ ij ∈ res.2.2,
        1 ≤ (witnessSet A B res.1 ij.1 ij.2).card ∧
        (witnessSet A B res.1 ij.1 ij.2).card ≤ 6 * (4096 * K ^ 3))
  | j, 0, hjs, U, C₀, C, active, hC₀, hC, hdrift => by
    intro res
    refine ⟨Finset.Subset.refl _, by simp [res, halvingLoop], fun ij hij ↦ ?_⟩
    have hj_eq : j = t - t₀ := by omega
    have hj_le : j ≤ K := by omega
    have hlow := pow_halving_lower hK hj_le
    have hup := pow_halving_upper hK hj_le
    have h8K : (8 * K) ^ j = 2 ^ j * (4 * K) ^ j := by
      rw [← Nat.mul_pow]; congr 1; omega
    have hpos4K : 0 < (4 * K) ^ j := pow_pos (by omega) j
    obtain ⟨hd1, hd2⟩ := hdrift ij hij
    obtain ⟨hc_lo, hc_hi⟩ := hC₀ ij hij
    rw [h8K] at hd1 hd2
    have h1 : 3 * C₀ ij.1 ij.2 ≤ 4 * 2 ^ j * C ij.1 ij.2 := by
      have hm : (4 * K) ^ j * (3 * C₀ ij.1 ij.2) ≤ (4 * K) ^ j * (4 * 2 ^ j * C ij.1 ij.2) := by
        calc (4 * K) ^ j * (3 * C₀ ij.1 ij.2)
            = 3 * (4 * K) ^ j * C₀ ij.1 ij.2 := by ring
          _ ≤ 4 * (4 * K - 1) ^ j * C₀ ij.1 ij.2 := Nat.mul_le_mul_right _ hlow
          _ = 4 * ((4 * K - 1) ^ j * C₀ ij.1 ij.2) := by ring
          _ ≤ 4 * (2 ^ j * (4 * K) ^ j * C ij.1 ij.2) := Nat.mul_le_mul_left 4 hd1
          _ = (4 * K) ^ j * (4 * 2 ^ j * C ij.1 ij.2) := by ring
      exact Nat.le_of_mul_le_mul_left hm hpos4K
    have h2 : 3 * 2 ^ j * C ij.1 ij.2 ≤ 4 * C₀ ij.1 ij.2 := by
      have hm : (4 * K) ^ j * (3 * 2 ^ j * C ij.1 ij.2) ≤ (4 * K) ^ j * (4 * C₀ ij.1 ij.2) := by
        calc (4 * K) ^ j * (3 * 2 ^ j * C ij.1 ij.2)
            = 3 * (2 ^ j * (4 * K) ^ j * C ij.1 ij.2) := by ring
          _ ≤ 3 * ((4 * K + 1) ^ j * C₀ ij.1 ij.2) := Nat.mul_le_mul_left 3 hd2
          _ = 3 * (4 * K + 1) ^ j * C₀ ij.1 ij.2 := by ring
          _ ≤ 4 * (4 * K) ^ j * C₀ ij.1 ij.2 := Nat.mul_le_mul_right _ hup
          _ = (4 * K) ^ j * (4 * C₀ ij.1 ij.2) := by ring
      exact Nat.le_of_mul_le_mul_left hm hpos4K
    have hpow_t : 2 ^ j * 2 ^ t₀ = 2 ^ t := by rw [← pow_add]; congr 1; omega
    have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hC_ge : 3 * 2 ^ t₀ ≤ 4 * C ij.1 ij.2 := by
      have : 2 ^ j * (3 * 2 ^ t₀) ≤ 2 ^ j * (4 * C ij.1 ij.2) := by
        calc 2 ^ j * (3 * 2 ^ t₀) = 3 * (2 ^ j * 2 ^ t₀) := by ring
          _ = 3 * 2 ^ t := by rw [hpow_t]
          _ ≤ 3 * C₀ ij.1 ij.2 := Nat.mul_le_mul_left 3 hc_lo
          _ ≤ 4 * 2 ^ j * C ij.1 ij.2 := h1
          _ = 2 ^ j * (4 * C ij.1 ij.2) := by ring
      exact Nat.le_of_mul_le_mul_left this h2j_pos
    have hC_le : 3 * C ij.1 ij.2 ≤ 8 * 2 ^ t₀ := by
      have : 2 ^ j * (3 * C ij.1 ij.2) ≤ 2 ^ j * (8 * 2 ^ t₀) := by
        calc 2 ^ j * (3 * C ij.1 ij.2) = 3 * 2 ^ j * C ij.1 ij.2 := by ring
          _ ≤ 4 * C₀ ij.1 ij.2 := h2
          _ ≤ 4 * 2 ^ (t + 1) := Nat.mul_le_mul_left 4 (le_of_lt hc_hi)
          _ = 8 * 2 ^ t := by rw [pow_succ]; ring
          _ = 8 * (2 ^ j * 2 ^ t₀) := by rw [hpow_t]
          _ = 2 ^ j * (8 * 2 ^ t₀) := by ring
      exact Nat.le_of_mul_le_mul_left this h2j_pos
    dsimp only [res, halvingLoop]
    rw [← hC ij hij]
    have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
    omega
  | j, s + 1, hjs, U, C₀, C, active, hC₀, hC, hdrift => by
    have hj_le : j ≤ K := by omega
    have hlow := pow_halving_lower hK hj_le
    have h8K : (8 * K) ^ j = 2 ^ j * (4 * K) ^ j := by
      rw [← Nat.mul_pow]; congr 1; omega
    have hpos4K : 0 < (4 * K) ^ j := pow_pos (by omega) j
    have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hbig : ∀ ij ∈ active, 2048 * K ^ 3 ≤ (witnessSet A B U ij.1 ij.2).card := by
      intro ij hij
      obtain ⟨hd1, _⟩ := hdrift ij hij
      obtain ⟨hc_lo, _⟩ := hC₀ ij hij
      rw [h8K] at hd1
      have h1 : 3 * C₀ ij.1 ij.2 ≤ 4 * 2 ^ j * C ij.1 ij.2 := by
        have hm : (4 * K) ^ j * (3 * C₀ ij.1 ij.2) ≤ (4 * K) ^ j * (4 * 2 ^ j * C ij.1 ij.2) := by
          calc (4 * K) ^ j * (3 * C₀ ij.1 ij.2)
              = 3 * (4 * K) ^ j * C₀ ij.1 ij.2 := by ring
            _ ≤ 4 * (4 * K - 1) ^ j * C₀ ij.1 ij.2 := Nat.mul_le_mul_right _ hlow
            _ = 4 * ((4 * K - 1) ^ j * C₀ ij.1 ij.2) := by ring
            _ ≤ 4 * (2 ^ j * (4 * K) ^ j * C ij.1 ij.2) := Nat.mul_le_mul_left 4 hd1
            _ = (4 * K) ^ j * (4 * 2 ^ j * C ij.1 ij.2) := by ring
        exact Nat.le_of_mul_le_mul_left hm hpos4K
      have hpow_le : 2 ^ j * 2 ^ t₀ ≤ 2 ^ t := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hC_ge : 3 * 2 ^ t₀ ≤ 4 * C ij.1 ij.2 := by
        have : 2 ^ j * (3 * 2 ^ t₀) ≤ 2 ^ j * (4 * C ij.1 ij.2) := by
          calc 2 ^ j * (3 * 2 ^ t₀) = 3 * (2 ^ j * 2 ^ t₀) := by ring
            _ ≤ 3 * 2 ^ t := Nat.mul_le_mul_left 3 hpow_le
            _ ≤ 3 * C₀ ij.1 ij.2 := Nat.mul_le_mul_left 3 hc_lo
            _ ≤ 4 * 2 ^ j * C ij.1 ij.2 := h1
            _ = 2 ^ j * (4 * C ij.1 ij.2) := by ring
        exact Nat.le_of_mul_le_mul_left this h2j_pos
      rw [← hC ij hij]
      omega
    let idx := bestHalvingIdx A B p K hp.pos U C active
    let U' := fun k ↦ U k && halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val
    let C' := maskedNatMat A U' * boolMatrixToNat B
    let active' := active.filter fun ij ↦ halvingBand K (C ij.1 ij.2) (C' ij.1 ij.2) = true
    have hstep_card : (4 * K - 1) * active.card ≤ 4 * K * active'.card :=
      bestHalvingIdx_spec A B hK hp hp_gt hn U C active hC hbig
    have hsub' : active' ⊆ active := Finset.filter_subset _ _
    have hC' : ∀ ij ∈ active', C' ij.1 ij.2 = (witnessSet A B U' ij.1 ij.2).card := fun ij _ ↦
      maskedNatMat_mul_eq_card A B U' ij.1 ij.2
    have hdrift' : ∀ ij ∈ active',
        (4 * K - 1) ^ (j + 1) * C₀ ij.1 ij.2 ≤ (8 * K) ^ (j + 1) * C' ij.1 ij.2 ∧
        (8 * K) ^ (j + 1) * C' ij.1 ij.2 ≤ (4 * K + 1) ^ (j + 1) * C₀ ij.1 ij.2 := by
      intro ij hij
      have hband := of_decide_eq_true (Finset.mem_filter.mp hij).2
      obtain ⟨hd1, hd2⟩ := hdrift ij (hsub' hij)
      constructor
      · calc (4 * K - 1) ^ (j + 1) * C₀ ij.1 ij.2
            = (4 * K - 1) * ((4 * K - 1) ^ j * C₀ ij.1 ij.2) := by rw [pow_succ]; ring
          _ ≤ (4 * K - 1) * ((8 * K) ^ j * C ij.1 ij.2) := Nat.mul_le_mul_left _ hd1
          _ = (8 * K) ^ j * ((4 * K - 1) * C ij.1 ij.2) := by ring
          _ ≤ (8 * K) ^ j * (8 * K * C' ij.1 ij.2) := Nat.mul_le_mul_left _ hband.1
          _ = (8 * K) ^ (j + 1) * C' ij.1 ij.2 := by rw [pow_succ]; ring
      · calc (8 * K) ^ (j + 1) * C' ij.1 ij.2
            = (8 * K) ^ j * (8 * K * C' ij.1 ij.2) := by rw [pow_succ]; ring
          _ ≤ (8 * K) ^ j * ((4 * K + 1) * C ij.1 ij.2) := Nat.mul_le_mul_left _ hband.2
          _ = (4 * K + 1) * ((8 * K) ^ j * C ij.1 ij.2) := by ring
          _ ≤ (4 * K + 1) * ((4 * K + 1) ^ j * C₀ ij.1 ij.2) := Nat.mul_le_mul_left _ hd2
          _ = (4 * K + 1) ^ (j + 1) * C₀ ij.1 ij.2 := by rw [pow_succ]; ring
    obtain ⟨hsub_rec, hcard_rec, hbound_rec⟩ :=
      halvingLoop_spec A B hK hp hp_gt hn ht₀_lo ht₀_hi ht_lt ht_ge (j + 1) s (by omega)
        U' C₀ C' active' (fun ij hij ↦ hC₀ ij (hsub' hij)) hC' hdrift'
    refine ⟨Finset.Subset.trans hsub_rec hsub', ?_, hbound_rec⟩
    calc (4 * K - 1) ^ (s + 1) * active.card
        = (4 * K - 1) ^ s * ((4 * K - 1) * active.card) := by rw [pow_succ]; ring
      _ ≤ (4 * K - 1) ^ s * (4 * K * active'.card) := Nat.mul_le_mul_left _ hstep_card
      _ = 4 * K * ((4 * K - 1) ^ s * active'.card) := by ring
      _ ≤ 4 * K * ((4 * K) ^ s * (halvingLoop A B p K hp.pos s U' C' active').2.2.card) :=
          Nat.mul_le_mul_left _ hcard_rec
      _ = (4 * K) ^ (s + 1) * (halvingLoop A B p K hp.pos s U' C' active').2.2.card := by
          rw [pow_succ]; ring

/-- Run `rounds` deterministic halving-and-isolation rounds for dyadic bucket `t`. -/
@[expose] def bucketRounds {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p q K s t : ℕ) (hp : 0 < p)
    (C₀ : Matrix (Fin a) (Fin b) ℕ) :
    ℕ → Matrix (Fin a) (Fin b) (Option (Fin n)) → Matrix (Fin a) (Fin b) (Option (Fin n))
  | 0, W => W
  | rounds + 1, W =>
    let active : Finset (Fin a × Fin b) := Finset.univ.filter fun ij ↦
      (W ij.1 ij.2).isNone && decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))
    let res := halvingLoop A B p K hp s (fun _ ↦ true) C₀ active
    let W' := isolateAndUpdate A B q K res.1 W
    bucketRounds A B p q K s t hp C₀ rounds W'

/-- Base equation for `bucketRounds` at `0` rounds. -/
theorem bucketRounds_zero {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p q K s t : ℕ) (hp : 0 < p)
    (C₀ : Matrix (Fin a) (Fin b) ℕ) (W : Matrix (Fin a) (Fin b) (Option (Fin n))) :
    bucketRounds A B p q K s t hp C₀ 0 W = W := rfl

/-- Step equation for `bucketRounds` at `rounds + 1` rounds. -/
theorem bucketRounds_succ {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p q K s t : ℕ) (hp : 0 < p)
    (C₀ : Matrix (Fin a) (Fin b) ℕ) (rounds : ℕ) (W : Matrix (Fin a) (Fin b) (Option (Fin n))) :
    bucketRounds A B p q K s t hp C₀ (rounds + 1) W =
      let active : Finset (Fin a × Fin b) := Finset.univ.filter fun ij ↦
        (W ij.1 ij.2).isNone && decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))
      let res := halvingLoop A B p K hp s (fun _ ↦ true) C₀ active
      let W' := isolateAndUpdate A B q K res.1 W
      bucketRounds A B p q K s t hp C₀ rounds W' := rfl

private theorem bucketRounds_spec {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) {p q K t₀ t : ℕ} (hK : 1 ≤ K) (hp : Nat.Prime p)
    (hp_gt : 2048 * K ^ 4 < p) (hq : Nat.Prime q) (hq_gt : 2 * (6 * (4096 * K ^ 3)) * K < q)
    (hnp : n ≤ p ^ K) (hnq : n ≤ q ^ K)
    (ht₀_lo : 4096 * K ^ 3 < 2 ^ t₀) (ht₀_hi : 2 ^ t₀ ≤ 2 * (4096 * K ^ 3))
    (ht_lt : t < K) (ht_ge : t₀ ≤ t) :
    let C₀ := boolMatrixToNat A * boolMatrixToNat B
    ∀ (rounds : ℕ) (W : Matrix (Fin a) (Fin b) (Option (Fin n))),
      IsPartialWitness A B W →
      let rem := (Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
        (W ij.1 ij.2).isNone && decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))
      let Wout := bucketRounds A B p q K (t - t₀) t hp.pos C₀ rounds W
      let remOut := (Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
        (Wout ij.1 ij.2).isNone && decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))
      IsPartialWitness A B Wout ∧
      (∀ i j, (W i j).isSome = true → (Wout i j).isSome = true) ∧
      remOut.card * 2 ^ rounds ≤ rem.card := by
  intro C₀ rounds
  induction rounds with
  | zero =>
    intro W hW
    exact ⟨hW, fun _ _ h ↦ h, by simp [bucketRounds]⟩
  | succ rounds ih =>
    intro W hW
    let active : Finset (Fin a × Fin b) := Finset.univ.filter fun ij ↦
      (W ij.1 ij.2).isNone && decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))
    have hC₀_eq : ∀ ij ∈ active, C₀ ij.1 ij.2 = (witnessSet A B (fun _ ↦ true) ij.1 ij.2).card := by
      intro ij _
      have hmask : maskedNatMat A (fun _ ↦ true) = boolMatrixToNat A := by
        ext i k; simp [maskedNatMat_apply, boolMatrixToNat_apply]
      rw [← maskedNatMat_mul_eq_card, hmask]
    have hC₀_band : ∀ ij ∈ active, 2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1) := by
      intro ij hij
      have hmem := (Finset.mem_filter.mp hij).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      exact hmem.2
    obtain ⟨hsub, hcard_surv, hbound⟩ :=
      halvingLoop_spec A B hK hp hp_gt hnp ht₀_lo ht₀_hi ht_lt ht_ge 0 (t - t₀) (by omega)
        (fun _ ↦ true) C₀ C₀ active hC₀_band hC₀_eq (fun _ _ ↦ by simp)
    let res := halvingLoop A B p K hp.pos (t - t₀) (fun _ ↦ true) C₀ active
    let W' := isolateAndUpdate A B q K res.1 W
    have hMr : 6 * (4096 * K ^ 3) * K < q := by
      have h2eq : 2 * (6 * (4096 * K ^ 3)) * K = 2 * (6 * (4096 * K ^ 3) * K) := by ring
      omega
    obtain ⟨hW', hmono', hres'⟩ := isolateAndUpdate_spec A B hq hnq hMr res.1 hW
    let active' : Finset (Fin a × Fin b) := Finset.univ.filter fun ij ↦
      (W' ij.1 ij.2).isNone && decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))
    have hactive'_sub : active' ⊆ active \ res.2.2 := by
      intro ij hij
      rw [Finset.mem_sdiff]
      have hmem := (Finset.mem_filter.mp hij).2
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hmem
      constructor
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq]
        refine ⟨?_, hmem.2⟩
        by_contra hne
        have hsome : (W ij.1 ij.2).isSome = true := Option.isSome_iff_ne_none.mpr hne
        have hsome' : (W' ij.1 ij.2).isSome = true := hmono' ij.1 ij.2 hsome
        rw [hmem.1] at hsome'
        exact Bool.false_ne_true hsome'
      · intro hsurv
        obtain ⟨h1, hM⟩ := hbound ij hsurv
        have hsome' : (W' ij.1 ij.2).isSome = true := hres' ij.1 ij.2 h1 hM
        rw [hmem.1] at hsome'
        exact Bool.false_ne_true hsome'
    have hlow := pow_halving_lower hK (show t - t₀ ≤ K by omega)
    have h34 : 3 * active.card ≤ 4 * res.2.2.card := by
      have hpos4K : 0 < (4 * K) ^ (t - t₀) := pow_pos (by omega) _
      have hm : (4 * K) ^ (t - t₀) * (3 * active.card) ≤
          (4 * K) ^ (t - t₀) * (4 * res.2.2.card) := by
        calc (4 * K) ^ (t - t₀) * (3 * active.card)
            = 3 * (4 * K) ^ (t - t₀) * active.card := by ring
          _ ≤ 4 * (4 * K - 1) ^ (t - t₀) * active.card := Nat.mul_le_mul_right _ hlow
          _ = 4 * ((4 * K - 1) ^ (t - t₀) * active.card) := by ring
          _ ≤ 4 * ((4 * K) ^ (t - t₀) * res.2.2.card) := Nat.mul_le_mul_left 4 hcard_surv
          _ = (4 * K) ^ (t - t₀) * (4 * res.2.2.card) := by ring
      exact Nat.le_of_mul_le_mul_left hm hpos4K
    have hhalf : active'.card * 2 ≤ active.card := by
      have hsub_res : res.2.2 ⊆ active := hsub
      have h1 := Finset.card_le_card hactive'_sub
      rw [Finset.card_sdiff_of_subset hsub_res] at h1
      have h2 := Finset.card_le_card hsub_res
      omega
    obtain ⟨hWout, hmonoOut, hremOut⟩ := ih W' hW'
    refine ⟨hWout, fun i j h ↦ hmonoOut i j (hmono' i j h), ?_⟩
    dsimp only [bucketRounds]
    calc ((Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
            (bucketRounds A B p q K (t - t₀) t hp.pos C₀ rounds W' ij.1 ij.2).isNone &&
              decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))).card *
            2 ^ (rounds + 1)
        = (((Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
            (bucketRounds A B p q K (t - t₀) t hp.pos C₀ rounds W' ij.1 ij.2).isNone &&
              decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))).card *
            2 ^ rounds) * 2 := by rw [pow_succ]; ring
      _ ≤ active'.card * 2 := Nat.mul_le_mul_right 2 hremOut
      _ ≤ active.card := hhalf

/-- **Deterministic rectangular BMM witness algorithm** (combinatorial core of **Theorem 1.2**,
`thm:witness-det`, `main.tex:385-387`): computes a valid witness matrix for `A * B` using only
`polylog(n)` rectangular integer matrix multiplications. -/
@[expose] def detWitnessMul {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) : Matrix (Fin a) (Fin b) (Option (Fin n)) :=
  if n = 0 then Matrix.of fun _ _ ↦ none
  else
    let K := Nat.log 2 n + 1
    let L := 4096 * K ^ 3
    let M := 6 * L
    let t₀ := Nat.log 2 (2 * L)
    let p := findPrime (2048 * K ^ 4)
    let q := findPrime (2 * M * K)
    let C₀ := boolMatrixToNat A * boolMatrixToNat B
    let W₀ : Matrix (Fin a) (Fin b) (Option (Fin n)) := Matrix.of fun _ _ ↦ none
    let W₁ := isolateAndUpdate A B q K (fun _ ↦ true) W₀
    let rounds := Nat.log 2 (a * b) + 1
    if hp : 0 < p then
      (List.finRange K).foldl (fun Wcur t ↦
        if t₀ ≤ t.val then bucketRounds A B p q K (t.val - t₀) t.val hp C₀ rounds Wcur
        else Wcur) W₁
    else W₁

/-- Characterization of `detWitnessMul` when `n ≠ 0` and the chosen prime `p` is positive. -/
theorem detWitnessMul_of_ne_zero {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (hn0 : n ≠ 0)
    (hp : 0 < findPrime (2048 * (Nat.log 2 n + 1) ^ 4)) :
    let K := Nat.log 2 n + 1
    let L := 4096 * K ^ 3
    let M := 6 * L
    let t₀ := Nat.log 2 (2 * L)
    let p := findPrime (2048 * K ^ 4)
    let q := findPrime (2 * M * K)
    let C₀ := boolMatrixToNat A * boolMatrixToNat B
    let W₀ : Matrix (Fin a) (Fin b) (Option (Fin n)) := Matrix.of fun _ _ ↦ none
    let W₁ := isolateAndUpdate A B q K (fun _ ↦ true) W₀
    let rounds := Nat.log 2 (a * b) + 1
    detWitnessMul A B =
      (List.finRange K).foldl (fun Wcur t ↦
        if t₀ ≤ t.val then bucketRounds A B p q K (t.val - t₀) t.val hp C₀ rounds Wcur
        else Wcur) W₁ := by
  simp [detWitnessMul, hn0, hp]

/-- **Correctness of `detWitnessMul`**: for all dimensions `a, n, b` and binary matrices `A, B`,
`detWitnessMul A B` is a valid witness matrix (`IsWitnessMatrix A B (detWitnessMul A B)`). -/
theorem detWitnessMul_isWitnessMatrix {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) : IsWitnessMatrix A B (detWitnessMul A B) := by
  by_cases hn0 : n = 0
  · subst hn0
    intro i j
    refine ⟨?_, fun k hk ↦ Fin.elim0 k⟩
    intro _
    exact boolMatMul_zero_inner A B i j
  · simp only [detWitnessMul, hn0, ite_false]
    set K := Nat.log 2 n + 1
    set L := 4096 * K ^ 3
    set M := 6 * L
    set t₀ := Nat.log 2 (2 * L)
    set p := findPrime (2048 * K ^ 4)
    set q := findPrime (2 * M * K)
    set C₀ := boolMatrixToNat A * boolMatrixToNat B
    set W₀ : Matrix (Fin a) (Fin b) (Option (Fin n)) := Matrix.of fun _ _ ↦ none
    set W₁ := isolateAndUpdate A B q K (fun _ ↦ true) W₀
    set rounds := Nat.log 2 (a * b) + 1
    have hK : 1 ≤ K := by omega
    have hK4_ne : 2048 * K ^ 4 ≠ 0 := by
      have : 1 ≤ K ^ 4 := one_le_pow₀ hK
      omega
    have h2MK_eq : 2 * M * K = 49152 * K ^ 4 := by dsimp only [M, L]; ring
    have hMK_ne : 2 * M * K ≠ 0 := by
      rw [h2MK_eq]
      have : 1 ≤ K ^ 4 := one_le_pow₀ hK
      omega
    obtain ⟨hp, hp_gt, _⟩ := findPrime_spec hK4_ne
    obtain ⟨hq, hq_gt, _⟩ := findPrime_spec hMK_ne
    change Nat.Prime p at hp
    change 2048 * K ^ 4 < p at hp_gt
    change Nat.Prime q at hq
    change 2 * M * K < q at hq_gt
    have h2K : n < 2 ^ K := Nat.lt_pow_succ_log_self (by omega) n
    have hnp : n ≤ p ^ K := le_trans (le_of_lt h2K) (Nat.pow_le_pow_left hp.two_le K)
    have hnq : n ≤ q ^ K := le_trans (le_of_lt h2K) (Nat.pow_le_pow_left hq.two_le K)
    have ht₀_lo : L < 2 ^ t₀ := by
      have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (2 * L)
      rw [pow_succ] at h
      change 2 * L < 2 ^ t₀ * 2 at h
      omega
    have ht₀_hi : 2 ^ t₀ ≤ 2 * L := by
      have h2L : 2 * L ≠ 0 := by
        have : 1 ≤ K ^ 3 := one_le_pow₀ hK
        dsimp only [L]; omega
      exact Nat.pow_log_le_self 2 h2L
    have hW₀ : IsPartialWitness A B W₀ := fun _ _ _ h ↦ by simp [W₀] at h
    have hMr : M * K < q := by
      have h1 : 2 * (M * K) = 2 * M * K := by ring
      omega
    obtain ⟨hW₁, _, hW₁_res⟩ := isolateAndUpdate_spec A B hq hnq hMr (fun _ ↦ true) hW₀
    have hp_pos : 0 < p := hp.pos
    simp only [hp_pos, dite_true]
    have hfold_inv : ∀ (l : List (Fin K)) (W : Matrix (Fin a) (Fin b) (Option (Fin n))),
        IsPartialWitness A B W →
        let Wf := l.foldl (fun Wcur t ↦
          if t₀ ≤ t.val then bucketRounds A B p q K (t.val - t₀) t.val hp.pos C₀ rounds Wcur
          else Wcur) W
        IsPartialWitness A B Wf ∧
        (∀ i j, (W i j).isSome = true → (Wf i j).isSome = true) ∧
        (∀ t ∈ l, t₀ ≤ t.val → ∀ i j,
          2 ^ t.val ≤ C₀ i j → C₀ i j < 2 ^ (t.val + 1) → (Wf i j).isSome = true) := by
      intro l
      induction l with
      | nil => intro W hW; exact ⟨hW, fun _ _ h ↦ h, fun _ h ↦ nomatch h⟩
      | cons t ts ih =>
        intro W hW
        simp only [List.foldl_cons]
        by_cases hge : t₀ ≤ t.val
        · simp only [hge, ite_true]
          obtain ⟨hWb, hmonob, hremb⟩ := bucketRounds_spec A B hK hp hp_gt hq hq_gt hnp hnq
            ht₀_lo ht₀_hi t.isLt hge rounds W hW
          have hremb' : ((Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
              (bucketRounds A B p q K (t.val - t₀) t.val hp.pos C₀ rounds W ij.1 ij.2).isNone &&
              decide (2 ^ t.val ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t.val + 1))).card *
              2 ^ rounds ≤
              ((Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
                (W ij.1 ij.2).isNone &&
                decide (2 ^ t.val ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t.val + 1))).card := hremb
          have hrem_zero : ((Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
              (bucketRounds A B p q K (t.val - t₀) t.val hp.pos C₀ rounds W ij.1 ij.2).isNone &&
              decide (2 ^ t.val ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t.val + 1))).card = 0 := by
            have hlt : a * b < 2 ^ rounds := Nat.lt_pow_succ_log_self (by omega) (a * b)
            have hle_ab : ((Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
                (W ij.1 ij.2).isNone &&
                decide (2 ^ t.val ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t.val + 1))).card ≤
                a * b := by
              calc _ ≤ (Finset.univ : Finset (Fin a × Fin b)).card := Finset.card_filter_le _ _
                _ = a * b := by simp
            by_contra hne0
            have hpos : 1 ≤ ((Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
                (bucketRounds A B p q K (t.val - t₀) t.val hp.pos C₀ rounds W ij.1 ij.2).isNone &&
                decide (2 ^ t.val ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t.val + 1))).card :=
              Nat.pos_of_ne_zero hne0
            have hge2 : 2 ^ rounds ≤
                ((Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
                  (bucketRounds A B p q K (t.val - t₀) t.val hp.pos C₀ rounds W ij.1 ij.2).isNone &&
                  decide (2 ^ t.val ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t.val + 1))).card *
                  2 ^ rounds := by
              simpa using Nat.mul_le_mul_right (2 ^ rounds) hpos
            omega
          obtain ⟨hWf, hmonof, hresf⟩ := ih _ hWb
          refine ⟨hWf, fun i j h ↦ hmonof i j (hmonob i j h), fun t' ht' ht'ge i j hlo hhi ↦ ?_⟩
          rcases List.mem_cons.mp ht' with rfl | ht's
          · apply hmonof
            by_contra hnot
            have hnone : (bucketRounds A B p q K (t'.val - t₀) t'.val hp.pos C₀ rounds W i j).isNone
                = true := by
              cases hval : bucketRounds A B p q K (t'.val - t₀) t'.val hp.pos C₀ rounds W i j
              · rfl
              · have hs :
                    (bucketRounds A B p q K (t'.val - t₀) t'.val hp.pos C₀ rounds W i j).isSome =
                      true := by rw [hval]; rfl
                exact absurd hs hnot
            have hmem : (i, j) ∈ (Finset.univ : Finset (Fin a × Fin b)).filter fun ij ↦
                (bucketRounds A B p q K (t'.val - t₀) t'.val hp.pos C₀ rounds W ij.1 ij.2).isNone &&
                decide (2 ^ t'.val ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t'.val + 1)) := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by simp [hnone, hlo, hhi]⟩
            have hpos := Finset.card_pos.mpr ⟨(i, j), hmem⟩
            omega
          · exact hresf t' ht's ht'ge i j hlo hhi
        · simp only [hge, ite_false]
          obtain ⟨hWf, hmonof, hresf⟩ := ih W hW
          refine ⟨hWf, hmonof, fun t' ht' ht'ge i j hlo hhi ↦ ?_⟩
          rcases List.mem_cons.mp ht' with rfl | ht's
          · exact absurd ht'ge hge
          · exact hresf t' ht's ht'ge i j hlo hhi
    obtain ⟨hWfinal, hmonoFinal, hbucketsFinal⟩ := hfold_inv (List.finRange K) W₁ hW₁
    intro i j
    refine ⟨?_, hWfinal i j⟩
    intro hnone
    by_contra hbm
    have hbm' : boolMatMul A B i j = true := by cases h : boolMatMul A B i j <;> simp_all
    have hpos : 0 < C₀ i j := (boolMatMul_eq_true_iff_natMul_pos A B i j).mp hbm'
    have hmask : maskedNatMat A (fun _ ↦ true) = boolMatrixToNat A := by
      ext r c; simp [maskedNatMat_apply, boolMatrixToNat_apply]
    have hcard_eq : (witnessSet A B (fun _ ↦ true) i j).card = C₀ i j := by
      rw [← maskedNatMat_mul_eq_card, hmask]
    have hC_le_n : C₀ i j ≤ n := by
      rw [← hcard_eq]
      calc (witnessSet A B (fun _ ↦ true) i j).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    have hsome : ((List.finRange K).foldl (fun Wcur t ↦
        if t₀ ≤ t.val then bucketRounds A B p q K (t.val - t₀) t.val hp_pos C₀ rounds Wcur
        else Wcur) W₁ i j).isSome = true := by
      by_cases hsmall : C₀ i j ≤ M
      · exact hmonoFinal i j (hW₁_res i j (by omega) (by omega))
      · have hlog_lt : Nat.log 2 (C₀ i j) < K := by
          have : Nat.log 2 (C₀ i j) ≤ Nat.log 2 n := Nat.log_mono_right hC_le_n
          omega
        let t : Fin K := ⟨Nat.log 2 (C₀ i j), hlog_lt⟩
        have hlo : 2 ^ t.val ≤ C₀ i j := Nat.pow_log_le_self 2 (by omega)
        have hhi : C₀ i j < 2 ^ (t.val + 1) := Nat.lt_pow_succ_log_self (by omega) (C₀ i j)
        have htge : t₀ ≤ t.val := by
          have h2L : 2 * L ≤ C₀ i j := by dsimp only [M] at hsmall; omega
          exact Nat.log_mono_right h2L
        exact hbucketsFinal t (List.mem_finRange t) htge i j hlo hhi
    rw [hnone] at hsome
    exact Bool.false_ne_true hsome

/-! ### Exact count of rectangular integer matrix multiplications (`polylog(n)`) -/

/-- Exact number of rectangular integer matrix multiplications performed by `detWitnessMul` on
dimensions `(a, n, b)`. -/
@[expose] def detWitnessMulMMCount (a n b : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let K := Nat.log 2 n + 1
    let L := 4096 * K ^ 3
    let M := 6 * L
    let p := findPrime (2048 * K ^ 4)
    let q := findPrime (2 * M * K)
    let rounds := Nat.log 2 (a * b) + 1
    1 + 2 * q ^ 2 + K * rounds * (K * (p ^ 3 + 1) + 2 * q ^ 2)

/-- Explicit polylogarithmic bound on `detWitnessMulMMCount` whenever `a ≤ n` and `b ≤ n`:
at most `2 ^ 40 * (Nat.log 2 n + 1) ^ 15` rectangular integer matrix multiplications. -/
theorem detWitnessMulMMCount_le_polylog {a n b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    detWitnessMulMMCount a n b ≤ (2 ^ 40) * (Nat.log 2 n + 1) ^ 15 := by
  by_cases hn0 : n = 0
  · simp [detWitnessMulMMCount, hn0]
  · simp only [detWitnessMulMMCount, hn0, ite_false]
    set K := Nat.log 2 n + 1
    set L := 4096 * K ^ 3
    set M := 6 * L
    set p := findPrime (2048 * K ^ 4)
    set q := findPrime (2 * M * K)
    set rounds := Nat.log 2 (a * b) + 1
    have hK : 1 ≤ K := by omega
    have hK4_ne : 2048 * K ^ 4 ≠ 0 := by have := one_le_pow₀ hK (n := 4); omega
    have h2MK_eq : 2 * M * K = 49152 * K ^ 4 := by dsimp only [M, L]; ring
    have hMK_ne : 2 * M * K ≠ 0 := by
      rw [h2MK_eq]; have := one_le_pow₀ hK (n := 4); omega
    have hp_le : p ≤ 4096 * K ^ 4 := by
      have := (findPrime_spec hK4_ne).2.2; omega
    have hq_le : q ≤ 98304 * K ^ 4 := by
      have h1 : q ≤ 2 * (2 * M * K) := (findPrime_spec hMK_ne).2.2
      rw [h2MK_eq] at h1
      omega
    have hrounds_le : rounds ≤ 2 * K := by
      have hab : a * b < 2 ^ (2 * K) := by
        have hn2K : n < 2 ^ K := Nat.lt_pow_succ_log_self (by omega) n
        calc a * b ≤ n * n := Nat.mul_le_mul ha hb
          _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul'' hn2K hn2K
          _ = 2 ^ (2 * K) := by rw [← pow_add]; congr 1; omega
      have hlog : Nat.log 2 (a * b) < 2 * K := by
        by_cases hab0 : a * b = 0
        · simp [hab0]; omega
        · exact Nat.log_lt_of_lt_pow hab0 hab
      omega
    have hK_le : ∀ m ≤ 15, K ^ m ≤ K ^ 15 := fun m hm ↦ Nat.pow_le_pow_right hK hm
    have hp3 : p ^ 3 + 1 ≤ (4096 ^ 3 + 1) * K ^ 12 := by
      have h1 : p ^ 3 ≤ (4096 * K ^ 4) ^ 3 := Nat.pow_le_pow_left hp_le 3
      have h2 : (4096 * K ^ 4) ^ 3 = 4096 ^ 3 * K ^ 12 := by ring
      have hK12 : 1 ≤ K ^ 12 := one_le_pow₀ hK
      omega
    have hq2 : 2 * q ^ 2 ≤ 2 * 98304 ^ 2 * K ^ 8 := by
      have h1 : q ^ 2 ≤ (98304 * K ^ 4) ^ 2 := Nat.pow_le_pow_left hq_le 2
      have h2 : (98304 * K ^ 4) ^ 2 = 98304 ^ 2 * K ^ 8 := by ring
      omega
    have hK15 : 1 ≤ K ^ 15 := one_le_pow₀ hK
    have hK8 : K ^ 8 ≤ K ^ 15 := hK_le 8 (by omega)
    have hinner : K * (p ^ 3 + 1) + 2 * q ^ 2 ≤ (4096 ^ 3 + 1 + 2 * 98304 ^ 2) * K ^ 13 := by
      have h1 : K * (p ^ 3 + 1) ≤ (4096 ^ 3 + 1) * K ^ 13 := by
        calc K * (p ^ 3 + 1) ≤ K * ((4096 ^ 3 + 1) * K ^ 12) := Nat.mul_le_mul_left K hp3
          _ = (4096 ^ 3 + 1) * K ^ 13 := by ring
      have h2 : 2 * q ^ 2 ≤ 2 * 98304 ^ 2 * K ^ 13 := by
        have hK813 : K ^ 8 ≤ K ^ 13 := Nat.pow_le_pow_right hK (by omega)
        exact le_trans hq2 (Nat.mul_le_mul_left _ hK813)
      omega
    have hloop : K * rounds * (K * (p ^ 3 + 1) + 2 * q ^ 2) ≤
        2 * (4096 ^ 3 + 1 + 2 * 98304 ^ 2) * K ^ 15 := by
      have hKr : K * rounds ≤ 2 * K ^ 2 := by
        calc K * rounds ≤ K * (2 * K) := Nat.mul_le_mul_left K hrounds_le
          _ = 2 * K ^ 2 := by ring
      calc K * rounds * (K * (p ^ 3 + 1) + 2 * q ^ 2)
          ≤ (2 * K ^ 2) * ((4096 ^ 3 + 1 + 2 * 98304 ^ 2) * K ^ 13) :=
            Nat.mul_le_mul hKr hinner
        _ = 2 * (4096 ^ 3 + 1 + 2 * 98304 ^ 2) * K ^ 15 := by ring
    have hq2_15 : 2 * q ^ 2 ≤ 2 * 98304 ^ 2 * K ^ 15 :=
      le_trans hq2 (Nat.mul_le_mul_left _ hK8)
    have hconst : 1 + 2 * 98304 ^ 2 + 2 * (4096 ^ 3 + 1 + 2 * 98304 ^ 2) ≤ 2 ^ 40 := by norm_num
    calc 1 + 2 * q ^ 2 + K * rounds * (K * (p ^ 3 + 1) + 2 * q ^ 2)
        ≤ 1 * K ^ 15 + 2 * 98304 ^ 2 * K ^ 15 +
            2 * (4096 ^ 3 + 1 + 2 * 98304 ^ 2) * K ^ 15 := by omega
      _ = (1 + 2 * 98304 ^ 2 + 2 * (4096 ^ 3 + 1 + 2 * 98304 ^ 2)) * K ^ 15 := by ring
      _ ≤ (2 ^ 40) * K ^ 15 := Nat.mul_le_mul_right _ hconst

end Papers.arxiv_2606_25612
