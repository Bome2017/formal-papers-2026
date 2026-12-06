module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj, "Faux
   Determinism", lipics-ccc-2026-39, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_39.Defs
import Papers.lipics_ccc_2026_39.ClassicalSecurity
import Papers.lipics_ccc_2026_39.TreeOfORs
import Papers.lipics_ccc_2026_39.QuantumSecurity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort

/-!
# Sensitivity Problem and Hardness of Finding High-Sensitivity Inputs

This module formalizes Section 5 (Definition 25, Theorem 26) and Lemma 6 of Shalev Ben-David and
M. H. Ebtehaj, *Faux Determinism* (LIPIcs CCC 2026, DOI `10.4230/LIPIcs.CCC.2026.39`), on standard
Lean axioms.

## Main definitions

- `findBSRel`, `findBSSuccessProb`, `SolvesFindBS`: the `findBS^s` oracle search problem and
  randomized oracle-solver model (Definition 25).
- `IsOmegaPolyLog`, `IsLittleOSqrt`: asymptotic growth predicates `ω(polylog(n))` and `o(√n)`.
- `firstOne`, `patchedOracle`: canonical `FIND1_n` witness (`min {i : x_i = 1}`) and the
  patched decision-tree oracle used in Theorem 26.

## Main results

- `solvesFindOne_firstOne`, `nonempty_solvesFindOne`, `firstOne_partialBlockSensitivity_ge`:
  non-vacuity of the `findBS^s` promise domain and linear block-sensitivity witness for `firstOne`.
- `patchedOracle_exists_high_bs`, `patchedOracle_high_bs_implies_adversarial`: existence of
  high-sensitivity inputs for patched depth-`(s - 2)` decision trees and the reduction from
  high-sensitivity inputs to adversarial inputs for `FIND1_n`.
- `solvesFindOne_partialBlockSensitivity_cube_ge`: direct elementary block-sensitivity lower bound
  for every oracle `f` solving `FIND1_n`.
- `theorem_26`, `theorem_26_not_solvesFindBS`, `theorem_26_superpoly`: Theorem 26 — query and
  success-probability lower bounds (`2^{√s / 5}`, `2^{-√s / 5}`) for `findBS^s` when
  `ω(1) ≤ s(n) ≤ o(√n)`, and super-polynomial query hardness when `ω(polylog(n)) ≤ s(n) ≤ o(√n)`.
- `lemma_6`, `exists_omegaPolyLog_littleOSqrt`: Lemma 6 — finding an input of Hamming weight at
  least `n / 2` with block sensitivity `ω(polylog(n))` requires strictly more than `poly(n)` oracle
  queries.
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString QueryComplexity

/-! ### Part 1: Definition 25 (`findBSRel`), solver model, asymptotics, and non-vacuity -/

/-- The sensitivity search problem `findBS^s` at input length `n`: given oracle access to
`f : BitString n → Fin n` solving `FIND1_n`, valid outputs are inputs `x` with Hamming weight at
least `n / 2` and `bs(f, x) ≥ s`. -/
@[nolint defsWithUnderscore]
def findBSRel (n s : ℕ) (f : BitString n → Fin n) (x : BitString n) : Prop :=
  SolvesFindOne n f ∧ FindBSValid n s f x

lemma findBSRel_iff {n s : ℕ} {f : BitString n → Fin n} {x : BitString n} :
    findBSRel n s f x ↔ SolvesFindOne n f ∧ FindBSValid n s f x :=
  Iff.rfl

/-- Success probability of a randomized oracle algorithm `𝒜` for `findBS^s` on oracle `f`:
`Pr_{A ~ 𝒜}[FindBSValid n s f (A.eval f)]`. -/
@[nolint defsWithUnderscore]
noncomputable def findBSSuccessProb (n s : ℕ)
    (𝒜 : RandDTree (BitString n) (Fin n) (BitString n)) (f : BitString n → Fin n) : ℝ :=
  (𝒜.dist.toOuterMeasure
    { A : DTree (BitString n) (Fin n) (BitString n) | FindBSValid n s f (A.eval f) }).toReal

lemma findBSSuccessProb_eq (n s : ℕ)
    (𝒜 : RandDTree (BitString n) (Fin n) (BitString n)) (f : BitString n → Fin n) :
    findBSSuccessProb n s 𝒜 f =
      (𝒜.dist.toOuterMeasure
        { A : DTree (BitString n) (Fin n) (BitString n) |
          FindBSValid n s f (A.eval f) }).toReal := by
  unfold findBSSuccessProb; rfl

lemma findBSSuccessProb_nonneg (n s : ℕ)
    (𝒜 : RandDTree (BitString n) (Fin n) (BitString n)) (f : BitString n → Fin n) :
    0 ≤ findBSSuccessProb n s 𝒜 f :=
  ENNReal.toReal_nonneg

lemma findBSSuccessProb_le_one (n s : ℕ)
    (𝒜 : RandDTree (BitString n) (Fin n) (BitString n)) (f : BitString n → Fin n) :
    findBSSuccessProb n s 𝒜 f ≤ 1 := by
  unfold findBSSuccessProb
  have hle : 𝒜.dist.toOuterMeasure
      { A : DTree (BitString n) (Fin n) (BitString n) | FindBSValid n s f (A.eval f) } ≤ 1 :=
    (𝒜.dist.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe])
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- A randomized oracle algorithm `𝒜` solves `findBS^s` with fewer than `q` queries and success
probability at least `p` if every tree in its support makes fewer than `q` queries on every oracle
and, on every valid `FIND1_n` oracle `f` admitting a high-sensitivity input, `𝒜` outputs a valid
`x` with probability at least `p`. -/
@[nolint defsWithUnderscore]
def SolvesFindBS (n s : ℕ) (q p : ℝ)
    (𝒜 : RandDTree (BitString n) (Fin n) (BitString n)) : Prop :=
  (∀ A ∈ 𝒜.dist.support, ∀ f : BitString n → Fin n, (A.cost f : ℝ) < q) ∧
  ∀ f : BitString n → Fin n, SolvesFindOne n f →
    (∃ x : BitString n, FindBSValid n s f x) →
    p ≤ findBSSuccessProb n s 𝒜 f

lemma solvesFindBS_iff {n s : ℕ} {q p : ℝ}
    {𝒜 : RandDTree (BitString n) (Fin n) (BitString n)} :
    SolvesFindBS n s q p 𝒜 ↔
      (∀ A ∈ 𝒜.dist.support, ∀ f : BitString n → Fin n, (A.cost f : ℝ) < q) ∧
      ∀ f : BitString n → Fin n, SolvesFindOne n f →
        (∃ x : BitString n, FindBSValid n s f x) →
        p ≤ findBSSuccessProb n s 𝒜 f :=
  Iff.rfl

/-- Asymptotic super-polylogarithmic growth: `s(n) = ω(polylog(n))`, i.e., for every `k : ℕ` and
`C : ℝ`, eventually `C * (log n)^k ≤ s(n)`. -/
@[nolint defsWithUnderscore]
def IsOmegaPolyLog (s : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (C : ℝ), ∀ᶠ n : ℕ in Filter.atTop, C * (Real.log (n : ℝ)) ^ k ≤ (s n : ℝ)

lemma isOmegaPolyLog_iff {s : ℕ → ℕ} :
    IsOmegaPolyLog s ↔
      ∀ (k : ℕ) (C : ℝ), ∀ᶠ n : ℕ in Filter.atTop, C * (Real.log (n : ℝ)) ^ k ≤ (s n : ℝ) :=
  Iff.rfl

/-- Asymptotic sub-square-root growth: `s(n) = o(√n)`, i.e., for every `c > 0`, eventually
`s(n) ≤ c * √n`. -/
@[nolint defsWithUnderscore]
def IsLittleOSqrt (s : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in Filter.atTop, (s n : ℝ) ≤ c * Real.sqrt (n : ℝ)

lemma isLittleOSqrt_iff {s : ℕ → ℕ} :
    IsLittleOSqrt s ↔
      ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in Filter.atTop, (s n : ℝ) ≤ c * Real.sqrt (n : ℝ) :=
  Iff.rfl

/-- Canonical `FIND1_n` function returning the smallest index `i : Fin n` with `x i = true`, or `0`
if `x` is the all-`false` string. -/
@[nolint defsWithUnderscore]
def firstOne {n : ℕ} [NeZero n] (x : BitString n) : Fin n :=
  if h : (Finset.univ.filter fun i : Fin n => x i = true).Nonempty then
    (Finset.univ.filter fun i : Fin n => x i = true).min' h
  else 0

lemma firstOne_eq_true {n : ℕ} [NeZero n] {x : BitString n} (hx : ∃ i : Fin n, x i = true) :
    x (firstOne x) = true := by
  obtain ⟨i, hi⟩ := hx
  have hne : (Finset.univ.filter fun j : Fin n => x j = true).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  unfold firstOne; simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

lemma firstOne_le_of_eq_true {n : ℕ} [NeZero n] {x : BitString n} {i : Fin n} (hi : x i = true) :
    firstOne x ≤ i := by
  have hmem : i ∈ Finset.univ.filter fun j : Fin n => x j = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hne : (Finset.univ.filter fun j : Fin n => x j = true).Nonempty := ⟨i, hmem⟩
  unfold firstOne; simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ i hmem

/-- `firstOne` solves `FIND1_n` for every `n ≥ 1`. -/
theorem solvesFindOne_firstOne (n : ℕ) [NeZero n] : SolvesFindOne n (firstOne (n := n)) := by
  rw [solvesFindOne_iff]; intro x hwt
  have hpos : 0 < BitString.weight x := by have := NeZero.pos n; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact firstOne_eq_true ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Non-vacuity witness: the promise domain `SolvesFindOne n` is nonempty for every `n ≥ 1`. -/
theorem nonempty_solvesFindOne (n : ℕ) [NeZero n] :
    ∃ f : BitString n → Fin n, SolvesFindOne n f :=
  ⟨firstOne, solvesFindOne_firstOne n⟩

/-! ### Part 2: Bit-string helpers and block-sensitivity lower bounds -/

private def strOfZeros {n : ℕ} (Z : Finset (Fin n)) : BitString n := fun i => decide (i ∉ Z)

private lemma strOfZeros_apply_mem {n : ℕ} {Z : Finset (Fin n)} {i : Fin n} (hi : i ∈ Z) :
    strOfZeros Z i = false := by simp [strOfZeros, hi]

private lemma strOfZeros_apply_notMem {n : ℕ} {Z : Finset (Fin n)} {i : Fin n} (hi : i ∉ Z) :
    strOfZeros Z i = true := by simp [strOfZeros, hi]

private lemma weight_strOfZeros {n : ℕ} (Z : Finset (Fin n)) :
    BitString.weight (strOfZeros Z) = n - Z.card := by
  have hfilt : (Finset.univ.filter fun i : Fin n => strOfZeros Z i = true) = Finset.univ \ Z :=
    Finset.ext fun i => by simp [strOfZeros]
  rw [BitString.weight, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin]

private lemma strOfZeros_mem_dom {n : ℕ} (hn : 0 < n) {Z : Finset (Fin n)}
    (hZ : 2 * Z.card ≤ n) : strOfZeros Z ∈ (findOneRel n).dom := by
  rw [mem_dom_findOneRel_iff hn, weight_strOfZeros]
  have hle : Z.card ≤ n := by simpa using Finset.card_le_univ Z
  omega

private lemma flipOn_strOfZeros_of_subset {n : ℕ} {Z B : Finset (Fin n)} (hB : B ⊆ Z) :
    BitString.flipOn B (strOfZeros Z) = strOfZeros (Z \ B) := funext fun i => by
  rw [BitString.flipOn_apply]
  by_cases hiB : i ∈ B
  · simp [strOfZeros, hiB, hB hiB]
  · simp [strOfZeros, hiB]

private lemma flipOn_strOfZeros_of_disjoint {n : ℕ} {Z B : Finset (Fin n)}
    (hB : Disjoint Z B) :
    BitString.flipOn B (strOfZeros Z) = strOfZeros (Z ∪ B) := funext fun i => by
  rw [BitString.flipOn_apply]
  by_cases hiB : i ∈ B
  · simp [strOfZeros, hiB, Finset.disjoint_right.mp hB hiB]
  · simp [strOfZeros, hiB]

private lemma partialBlockSensitivityAt_le_partialBlockSensitivity {n : ℕ} {O : Type*}
    {D : Set (BitString n)} {f : BitString n → O} {x : BitString n} (hx : x ∈ D) :
    partialBlockSensitivityAt D f x ≤ partialBlockSensitivity D f := by
  rw [partialBlockSensitivity_eq]
  refine le_csSup ⟨n, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, _, rfl⟩
  rw [partialBlockSensitivityAt_eq]
  exact csSup_le ⟨0, hasBlockSensitivityAtLeast_iff.mpr
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩ fun _ hb => hb.le_length

/-- Non-vacuity block-sensitivity witness: `firstOne` has block sensitivity at least `n / 2` on
the `FIND1_n` domain for every `n ≥ 1`. -/
theorem firstOne_partialBlockSensitivity_ge (n : ℕ) [NeZero n] :
    ∃ x : BitString n, FindBSValid n (n / 2) (firstOne (n := n)) x := by
  have hn : 0 < n := NeZero.pos n
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < n / 2
  have hZcard : Z.card = n / 2 := by
    simpa using Finset.card_bij (s := Z) (t := (Finset.univ : Finset (Fin (n / 2))))
      (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_self n 2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
  let x := strOfZeros Z
  have hxwt : n ≤ 2 * BitString.weight x :=
    (mem_dom_findOneRel_iff hn).mp (strOfZeros_mem_dom hn (by omega))
  refine ⟨x, findBSValid_iff.mpr ⟨hxwt, le_partialBlockSensitivityAt_iff.mpr ?_⟩⟩
  rw [hasBlockSensitivityAtLeast_iff]
  let pick : Fin (n / 2) → Fin n := fun j => ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_self n 2)⟩
  refine ⟨fun j => {pick j}, fun j₁ j₂ hne => by
    simp only [Function.onFun, Finset.disjoint_singleton]
    exact fun h => hne (Fin.ext (by simpa [pick] using congrArg Fin.val h)), fun j => ?_⟩
  rw [isPartialSensitiveBlock_iff]
  let a := pick j
  have hflip : BitString.flipOn ({a} : Finset (Fin n)) x = strOfZeros (Z \ {a}) :=
    flipOn_strOfZeros_of_subset (Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩))
  have hcard_sub : 2 * (Z \ {a}).card ≤ n := by
    have : (Z \ {a}).card ≤ Z.card := Finset.card_le_card Finset.sdiff_subset; omega
  refine ⟨by dsimp only; rw [show {pick j} = ({a} : Finset (Fin n)) from rfl, hflip]
             exact strOfZeros_mem_dom hn hcard_sub, fun heq => ?_⟩
  have hle_a : firstOne (BitString.flipOn ({a} : Finset (Fin n)) x) ≤ a :=
    firstOne_le_of_eq_true (by rw [hflip]; exact strOfZeros_apply_notMem (by simp))
  have hx_true := solvesFindOne_iff.mp (solvesFindOne_firstOne n) x hxwt
  have hnotZ : firstOne x ∉ Z := fun hmem => by
    have hf := strOfZeros_apply_mem hmem; rw [show strOfZeros Z = x from rfl, hx_true] at hf
    cases hf
  have ha_lt : a < firstOne x := Fin.mk_lt_mk.mpr (lt_of_lt_of_le j.2 (by
    by_contra hlt; exact hnotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩)))
  have hlt := lt_of_le_of_lt hle_a ha_lt
  dsimp only at heq
  rw [show {pick j} = ({a} : Finset (Fin n)) from rfl] at heq
  rw [heq] at hlt; exact lt_irrefl _ hlt

/-- The patched decision-tree oracle: on inputs `x` with Hamming weight at least `n / 2`, returns
`T.eval x` if `x (T.eval x) = true` and `firstOne x` otherwise; returns `0` outside the `FIND1_n`
promise. -/
@[nolint defsWithUnderscore]
def patchedOracle {n : ℕ} [NeZero n] (T : DTree (Fin n) Bool (Fin n)) (x : BitString n) : Fin n :=
  if n ≤ 2 * BitString.weight x then
    if x (T.eval x) = true then T.eval x else firstOne x
  else 0

lemma patchedOracle_of_valid {n : ℕ} [NeZero n] (T : DTree (Fin n) Bool (Fin n))
    {x : BitString n} (hwt : n ≤ 2 * BitString.weight x) (hT : x (T.eval x) = true) :
    patchedOracle T x = T.eval x := by
  simp [patchedOracle, hwt, hT]

lemma patchedOracle_of_invalid {n : ℕ} [NeZero n] (T : DTree (Fin n) Bool (Fin n))
    {x : BitString n} (hwt : n ≤ 2 * BitString.weight x) (hT : x (T.eval x) = false) :
    patchedOracle T x = firstOne x := by
  simp [patchedOracle, hwt, hT]

/-- For every decision tree `T`, `patchedOracle T` solves `FIND1_n`. -/
theorem solvesFindOne_patchedOracle {n : ℕ} [NeZero n] (T : DTree (Fin n) Bool (Fin n)) :
    SolvesFindOne n (patchedOracle T) := by
  rw [solvesFindOne_iff]; intro x hwt; unfold patchedOracle
  rw [ite_eq_left_iff.mpr fun h => (h hwt).elim]
  by_cases hT : x (T.eval x) = true
  · rw [ite_eq_left_iff.mpr fun h => (h hT).elim]; exact hT
  · rw [ite_eq_right_iff.mpr fun h => (hT h).elim]
    exact solvesFindOne_iff.mp (solvesFindOne_firstOne n) x hwt

/-- Every patched depth-`d` decision tree admits an input in `dom(FIND1_n)` with block sensitivity
at least `s`, whenever `2 * (d + 1 + s) ≤ n`. -/
theorem patchedOracle_exists_high_bs {n s : ℕ} [NeZero n] (T : DTree (Fin n) Bool (Fin n))
    (hn : 2 * (T.depth + 1 + s) ≤ n) :
    ∃ x : BitString n, FindBSValid n s (patchedOracle T) x := by
  have hnpos : 0 < n := NeZero.pos n
  let S : Finset (Fin n) := insert (T.eval (fun _ => false)) (T.queriedSet (fun _ => false))
  have hScard : S.card ≤ T.depth + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (DTree.card_queriedSet_le_depth T _) 1)
  let R : Finset (Fin n) := Finset.univ \ S
  have hRcard : R.card = n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let L : List (Fin n) := (R.sort (· ≤ ·)).take s
  have hsort_len : (R.sort (· ≤ ·)).length = R.card := Finset.length_sort _
  have hLlen : L.length = s := by rw [List.length_take, hsort_len, min_eq_left (by omega)]
  have hsort_lt : (R.sort (· ≤ ·)).Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort R (· ≤ ·)
    have hnd : (R.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup R (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    exact fun i j hi hj hij => lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)
  have hL_nodup : L.Nodup := hsort_lt.take.imp ne_of_lt
  have hL_sub_R : ∀ a ∈ L, a ∈ R := fun a ha =>
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take ha)
  have hL_disj_S : Disjoint S L.toFinset := Finset.disjoint_right.mpr fun a ha =>
    (Finset.mem_sdiff.mp (hL_sub_R a (List.mem_toFinset.mp ha))).2
  let Z : Finset (Fin n) := S ∪ L.toFinset
  have hZcard : Z.card = S.card + s := by
    rw [Finset.card_union_of_disjoint hL_disj_S, List.toFinset_card_of_nodup hL_nodup, hLlen]
  let x : BitString n := strOfZeros Z
  have hxwt : n ≤ 2 * BitString.weight x :=
    (mem_dom_findOneRel_iff hnpos).mp (strOfZeros_mem_dom hnpos (by omega))
  have hx_S : ∀ i ∈ S, x i = false := fun i hi => strOfZeros_apply_mem (Finset.mem_union_left _ hi)
  have hfx : patchedOracle T x = firstOne x := by
    have hTx := T.eval_eq_of_eqOn_queriedSet fun i hi => hx_S i (Finset.mem_insert_of_mem hi)
    exact patchedOracle_of_invalid T hxwt (by rw [hTx]; exact hx_S _ (Finset.mem_insert_self _ _))
  refine ⟨x, findBSValid_iff.mpr ⟨hxwt, le_partialBlockSensitivityAt_iff.mpr ?_⟩⟩
  rw [hasBlockSensitivityAtLeast_iff]
  let pick : Fin s → Fin n := fun j => L[j.1]'(by rw [hLlen]; exact j.2)
  have hpick_inj : Function.Injective pick := fun j₁ j₂ heq => Fin.ext <| by
    have hnd := List.nodup_iff_injective_getElem.mp hL_nodup
    have := @hnd ⟨j₁.1, by rw [hLlen]; exact j₁.2⟩ ⟨j₂.1, by rw [hLlen]; exact j₂.2⟩ heq
    simpa using congrArg Fin.val this
  refine ⟨fun j => {pick j}, fun j₁ j₂ hne => by
    simp only [Function.onFun, Finset.disjoint_singleton]; exact fun h => hne (hpick_inj h),
    fun j => ?_⟩
  rw [isPartialSensitiveBlock_iff]
  let a : Fin n := pick j
  let y : BitString n := BitString.flipOn ({a} : Finset (Fin n)) x
  have haL : a ∈ L := List.getElem_mem _
  have haNotS : a ∉ S := (Finset.mem_sdiff.mp (hL_sub_R a haL)).2
  have hflip : y = strOfZeros (Z \ {a}) :=
    flipOn_strOfZeros_of_subset (Finset.singleton_subset_iff.mpr
      (Finset.mem_union_right _ (List.mem_toFinset.mpr haL)))
  have hydom : y ∈ (findOneRel n).dom := by
    rw [hflip]; apply strOfZeros_mem_dom hnpos
    have : (Z \ {a}).card ≤ Z.card := Finset.card_le_card Finset.sdiff_subset; omega
  have hywt : n ≤ 2 * BitString.weight y := (mem_dom_findOneRel_iff hnpos).mp hydom
  have hy_S : ∀ i ∈ S, y i = false := fun i hi => by
    have hne : i ≠ a := fun h => haNotS (h ▸ hi)
    simp [y, BitString.flipOn_apply, hne, hx_S i hi]
  have hfy : patchedOracle T y = firstOne y := by
    have hTy := T.eval_eq_of_eqOn_queriedSet fun i hi => hy_S i (Finset.mem_insert_of_mem hi)
    exact patchedOracle_of_invalid T hywt (by rw [hTy]; exact hy_S _ (Finset.mem_insert_self _ _))
  refine ⟨hydom, fun heq => ?_⟩
  change patchedOracle T y = patchedOracle T x at heq
  rw [hfy, hfx] at heq
  have hle_a : firstOne y ≤ a :=
    firstOne_le_of_eq_true (by rw [hflip]; exact strOfZeros_apply_notMem (by simp))
  have hx_true := solvesFindOne_iff.mp (solvesFindOne_firstOne n) x hxwt
  have hfx_notZ : firstOne x ∉ Z := fun hmem => by
    have hf := strOfZeros_apply_mem hmem; rw [show strOfZeros Z = x from rfl, hx_true] at hf
    cases hf
  have hfx_R : firstOne x ∈ R :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS => hfx_notZ (Finset.mem_union_left _ hS)⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hfx_R)
  have hidx_ge : s ≤ idx := by
    by_contra hlt
    have hmemL : firstOne x ∈ L := by
      have hget : L[idx]'(by rw [hLlen]; omega) = (R.sort (· ≤ ·))[idx]'hidx_lt := List.getElem_take
      rw [← hidx_eq, ← hget]
      exact List.getElem_mem _
    exact hfx_notZ (Finset.mem_union_right _ (List.mem_toFinset.mpr hmemL))
  have ha_lt : a < firstOne x := by
    have ha_eq : a = (R.sort (· ≤ ·))[j.1]'(by rw [hsort_len]; omega) := List.getElem_take
    rw [ha_eq, ← hidx_eq]
    exact (List.pairwise_iff_getElem.mp hsort_lt) j.1 idx (by rw [hsort_len]; omega) hidx_lt
      (by omega)
  have hlt := lt_of_le_of_lt hle_a ha_lt
  rw [heq] at hlt; exact lt_irrefl _ hlt

/-- Reduction from high-sensitivity inputs to adversarial inputs: if `T` has depth at most `s - 2`
and `x` is a valid `findBS^s` output for `patchedOracle T`, then `x` is an adversarial input for `T`
on `FIND1_n`. -/
theorem patchedOracle_high_bs_implies_adversarial {n s : ℕ} [NeZero n]
    (T : DTree (Fin n) Bool (Fin n)) (hdepth : T.depth + 2 ≤ s) {x : BitString n}
    (hvalid : FindBSValid n s (patchedOracle T) x) :
    IsAdversarialInput (findOneRel n) T x := by
  have hnpos : 0 < n := NeZero.pos n
  obtain ⟨hxwt, hbs⟩ := findBSValid_iff.mp hvalid
  rw [isAdversarialInput_iff]
  refine ⟨(mem_dom_findOneRel_iff hnpos).mpr hxwt, fun hgood => ?_⟩
  have hxT : x (T.eval x) = true := hgood.2
  have hfx : patchedOracle T x = T.eval x := patchedOracle_of_valid T hxwt hxT
  obtain ⟨blocks, hdisj, hsens⟩ :=
    hasBlockSensitivityAtLeast_iff.mp (le_partialBlockSensitivityAt_iff.mp hbs)
  let Q : Finset (Fin n) := T.queriedSet x
  have hQcard : Q.card ≤ T.depth := DTree.card_queriedSet_le_depth T x
  let hit : Finset (Fin s) := Finset.univ.filter fun j : Fin s => ¬ Disjoint (blocks j) Q
  let free : Finset (Fin s) := Finset.univ.filter fun j : Fin s => Disjoint (blocks j) Q
  have hhit_le : hit.card ≤ Q.card := by
    have hex : ∀ j ∈ hit, ∃ q ∈ Q, q ∈ blocks j := fun j hj => by
      obtain ⟨q, hqB, hqQ⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
      exact ⟨q, hqQ, hqB⟩
    choose pick hpickQ hpickB using hex
    refine Finset.card_le_card_of_injOn (fun j => if hj : j ∈ hit then pick j hj else 0)
      (fun j hj => by
        have hj' := Finset.mem_coe.mp hj; simp only [hj', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hpickQ j hj'))
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have hj₁' := Finset.mem_coe.mp hj₁; have hj₂' := Finset.mem_coe.mp hj₂
        simp only [hj₁', hj₂', ↓reduceDIte] at heq; by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (hpickB j₁ hj₁') (heq ▸ hpickB j₂ hj₂'))
  have hpart : hit.card + free.card = s := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv : hit ∪ free = Finset.univ := Finset.ext fun j => by
        simp only [hit, free, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; tauto
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · exact Finset.disjoint_left.mpr fun j h1 h2 =>
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < free.card)
  have hmem_of_free : ∀ j ∈ free, T.eval x ∈ blocks j := fun j hj => by
    have hdQ : Disjoint (blocks j) Q := (Finset.mem_filter.mp hj).2
    obtain ⟨hdom_j, hne_j⟩ := isPartialSensitiveBlock_iff.mp (hsens j)
    have hwt_j := (mem_dom_findOneRel_iff hnpos).mp hdom_j
    have hTj : T.eval (BitString.flipOn (blocks j) x) = T.eval x :=
      T.eval_eq_of_eqOn_queriedSet fun q hq =>
        BitString.flipOn_apply_of_notMem (Finset.disjoint_right.mp hdQ hq)
    have hfalse : BitString.flipOn (blocks j) x (T.eval x) = false := by
      cases hbit : BitString.flipOn (blocks j) x (T.eval x)
      · rfl
      · exact (hne_j (by rw [hfx, patchedOracle_of_valid T hwt_j (by rw [hTj]; exact hbit),
          hTj])).elim
    by_contra hnotmem
    have heq := BitString.flipOn_apply_of_notMem (x := x) hnotmem
    rw [hfalse, hxT] at heq; cases heq
  exact Finset.disjoint_left.mp (hdisj hne) (hmem_of_free j₁ hj₁) (hmem_of_free j₂ hj₂)

/-! ### Direct elementary block-sensitivity lower bound for arbitrary `FIND1_n` oracles -/

private lemma pairwise_snoc_disjoint {α : Type*} {r : ℕ} {blocks : Fin r → Finset α}
    {B : Finset α} (hdisj : Pairwise (Function.onFun Disjoint blocks))
    (hB : ∀ j : Fin r, Disjoint (blocks j) B) :
    Pairwise (Function.onFun Disjoint (Fin.snoc blocks B)) := by
  intro i j hij
  by_cases hi : i = Fin.last r
  · subst hi
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hij.symm
    simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
    exact (hB j').symm
  · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    by_cases hj : j = Fin.last r
    · subst hj
      simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
      exact hB i'
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp only [Function.onFun, Fin.snoc_castSucc]
      exact hdisj fun heq => hij (congrArg Fin.castSucc heq)

private lemma card_min_downward_sensitive_le {n : ℕ} (hn : 0 < n) {f : BitString n → Fin n}
    {Z B : Finset (Fin n)} (hdisj : Disjoint Z B) (hZB : 2 * (Z.card + B.card) ≤ n)
    (hsens : f (strOfZeros (Z ∪ B)) ≠ f (strOfZeros Z))
    (hmin : ∀ B' ⊆ B, B'.card < B.card → f (strOfZeros (Z ∪ B')) = f (strOfZeros Z)) :
    B.card ≤ partialBlockSensitivity (findOneRel n).dom f := by
  let y := strOfZeros (Z ∪ B)
  have hy_card : 2 * (Z ∪ B).card ≤ n := by rw [Finset.card_union_of_disjoint hdisj]; exact hZB
  have hydom : y ∈ (findOneRel n).dom := strOfZeros_mem_dom hn hy_card
  have hle_at : B.card ≤ partialBlockSensitivityAt (findOneRel n).dom f y := by
    rw [le_partialBlockSensitivityAt_iff, hasBlockSensitivityAtLeast_iff]
    let e := B.equivFin
    refine ⟨fun j => {(e.symm j).1}, ?_, ?_⟩
    · intro j₁ j₂ hne
      simp only [Function.onFun, Finset.disjoint_singleton]
      exact fun heq => hne (e.symm.injective (Subtype.ext heq))
    · intro j
      rw [isPartialSensitiveBlock_iff]
      let a := (e.symm j).1
      have haB : a ∈ B := (e.symm j).2
      have haNotZ : a ∉ Z := Finset.disjoint_right.mp hdisj haB
      have hflip : BitString.flipOn ({a} : Finset (Fin n)) y = strOfZeros (Z ∪ (B \ {a})) := by
        rw [show y = strOfZeros (Z ∪ B) from rfl,
          flipOn_strOfZeros_of_subset (Finset.singleton_subset_iff.mpr
            (Finset.mem_union_right _ haB))]
        congr 1; ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        exact ⟨fun ⟨h, hne⟩ => h.elim Or.inl fun hb => Or.inr ⟨hb, hne⟩,
          fun h => h.elim (fun hz => ⟨Or.inl hz, fun he => haNotZ (he ▸ hz)⟩)
            fun ⟨hb, hne⟩ => ⟨Or.inr hb, hne⟩⟩
      have hsub : B \ {a} ⊆ B := Finset.sdiff_subset
      have hlt : (B \ {a}).card < B.card := Finset.card_lt_card (Finset.sdiff_ssubset
        (Finset.singleton_subset_iff.mpr haB) (Finset.singleton_nonempty a))
      have hcard' : 2 * (Z ∪ (B \ {a})).card ≤ n := by
        have : (Z ∪ (B \ {a})).card ≤ (Z ∪ B).card :=
          Finset.card_le_card (Finset.union_subset_union_right hsub)
        omega
      rw [hflip]
      exact ⟨strOfZeros_mem_dom hn hcard', by rw [hmin (B \ {a}) hsub hlt]; exact hsens.symm⟩
  exact hle_at.trans (partialBlockSensitivityAt_le_partialBlockSensitivity hydom)

private lemma exists_downward_cert {n : ℕ} (hn : 0 < n) {f : BitString n → Fin n}
    (hf : SolvesFindOne n f) {Z : Finset (Fin n)} (hZ : 2 * Z.card ≤ n) :
    let b := partialBlockSensitivity (findOneRel n).dom f
    ∃ U : Finset (Fin n),
      Disjoint Z U ∧
      U.card ≤ b * b ∧
      (∀ T : Finset (Fin n), Disjoint (Z ∪ U) T → 2 * (Z.card + T.card) ≤ n →
        f (strOfZeros (Z ∪ T)) = f (strOfZeros Z)) ∧
      (2 * (Z.card + 1) ≤ n → f (strOfZeros Z) ∈ U) := by
  classical
  intro b
  let GoodFamily (r : ℕ) : Prop :=
    ∃ blocks : Fin r → Finset (Fin n),
      Pairwise (Function.onFun Disjoint blocks) ∧
      ∀ j : Fin r, Disjoint Z (blocks j) ∧ (blocks j).card ≤ b ∧
        2 * (Z.card + (blocks j).card) ≤ n ∧
        f (strOfZeros (Z ∪ blocks j)) ≠ f (strOfZeros Z)
  have hbdd_le : ∀ r, GoodFamily r → r ≤ b := by
    rintro r ⟨blocks, hdisj, hprops⟩
    have hZdom : strOfZeros Z ∈ (findOneRel n).dom := strOfZeros_mem_dom hn hZ
    have hle_at : r ≤ partialBlockSensitivityAt (findOneRel n).dom f (strOfZeros Z) := by
      rw [le_partialBlockSensitivityAt_iff, hasBlockSensitivityAtLeast_iff]
      refine ⟨blocks, hdisj, fun j => ?_⟩
      rw [isPartialSensitiveBlock_iff]
      obtain ⟨hd, _, hcard, hne⟩ := hprops j
      rw [flipOn_strOfZeros_of_disjoint hd]
      have hcu : 2 * (Z ∪ blocks j).card ≤ n := by
        rw [Finset.card_union_of_disjoint hd]; exact hcard
      exact ⟨strOfZeros_mem_dom hn hcu, hne⟩
    exact hle_at.trans (partialBlockSensitivityAt_le_partialBlockSensitivity hZdom)
  have hbdd : BddAbove { r : ℕ | GoodFamily r } := ⟨b, fun r hr => hbdd_le r hr⟩
  have hne : { r : ℕ | GoodFamily r }.Nonempty :=
    ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let r := sSup { k : ℕ | GoodFamily k }
  have hr_mem : GoodFamily r := Nat.sSup_mem hne hbdd
  have hr_le : r ≤ b := csSup_le hne fun k hk => hbdd_le k hk
  obtain ⟨blocks, hdisj, hprops⟩ := hr_mem
  let U : Finset (Fin n) := Finset.univ.biUnion blocks
  have hZU : Disjoint Z U := Finset.disjoint_right.mpr fun a ha => by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
    exact Finset.disjoint_right.mp (hprops j).1 hj
  have hUcard : U.card ≤ b * b :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => (hprops j).2.1)).trans
      (by simpa using Nat.mul_le_mul_right b hr_le)
  have hconst : ∀ T : Finset (Fin n), Disjoint (Z ∪ U) T → 2 * (Z.card + T.card) ≤ n →
      f (strOfZeros (Z ∪ T)) = f (strOfZeros Z) := by
    intro T hdisjT hcardT
    by_contra hneT
    let S : Set ℕ := { k : ℕ | ∃ B ⊆ T, B.card = k ∧ f (strOfZeros (Z ∪ B)) ≠ f (strOfZeros Z) }
    have hSne : S.Nonempty := ⟨T.card, T, Finset.Subset.rfl, rfl, hneT⟩
    obtain ⟨B, hBT, hBcard, hBne⟩ := Nat.find_spec hSne
    have hBdisjZ : Disjoint Z B :=
      Finset.disjoint_of_subset_right hBT (Finset.disjoint_union_left.mp hdisjT).1
    have hBdisjU : Disjoint U B :=
      Finset.disjoint_of_subset_right hBT (Finset.disjoint_union_left.mp hdisjT).2
    have hBcard_le : 2 * (Z.card + B.card) ≤ n := by have := Finset.card_le_card hBT; omega
    have hBmin : ∀ B' ⊆ B, B'.card < B.card → f (strOfZeros (Z ∪ B')) = f (strOfZeros Z) := by
      intro B' hB' hlt; by_contra hne'
      exact Nat.find_min hSne (by omega : B'.card < Nat.find hSne)
        ⟨B', hB'.trans hBT, rfl, hne'⟩
    have hBleb : B.card ≤ b :=
      card_min_downward_sensitive_le hn hBdisjZ hBcard_le hBne hBmin
    have hgood_succ : GoodFamily (r + 1) := by
      refine ⟨Fin.snoc blocks B, pairwise_snoc_disjoint hdisj fun j =>
        Finset.disjoint_of_subset_left
          (Finset.subset_biUnion_of_mem blocks (Finset.mem_univ j)) hBdisjU, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simpa using ⟨hBdisjZ, hBleb, hBcard_le, hBne⟩
      · simpa using hprops j'
    have hle : r + 1 ≤ r := le_csSup hbdd hgood_succ
    omega
  refine ⟨U, hZU, hUcard, hconst, fun hZ1 => ?_⟩
  by_contra hnotU
  have hwtZ : n ≤ 2 * BitString.weight (strOfZeros Z) :=
    (mem_dom_findOneRel_iff hn).mp (strOfZeros_mem_dom hn hZ)
  have htrue : strOfZeros Z (f (strOfZeros Z)) = true :=
    solvesFindOne_iff.mp hf (strOfZeros Z) hwtZ
  have hnotZ : f (strOfZeros Z) ∉ Z := fun hmem => by
    have hf' := strOfZeros_apply_mem hmem; rw [htrue] at hf'; cases hf'
  have hdisj_sing : Disjoint (Z ∪ U) {f (strOfZeros Z)} := by
    simp [Finset.disjoint_singleton_right, hnotZ, hnotU]
  have heq := hconst {f (strOfZeros Z)} hdisj_sing (by simpa using hZ1)
  have hwt1 : n ≤ 2 * BitString.weight (strOfZeros (Z ∪ {f (strOfZeros Z)})) := by
    rw [weight_strOfZeros, Finset.card_union_of_disjoint (by simp [hnotZ]), Finset.card_singleton]
    omega
  have htrue1 := solvesFindOne_iff.mp hf (strOfZeros (Z ∪ {f (strOfZeros Z)})) hwt1
  rw [heq] at htrue1
  have hfalse1 : strOfZeros (Z ∪ {f (strOfZeros Z)}) (f (strOfZeros Z)) = false :=
    strOfZeros_apply_mem (by simp)
  rw [htrue1] at hfalse1; cases hfalse1

/-- Direct elementary block-sensitivity lower bound for every function `f` solving `FIND1_n`:
if `b = partialBlockSensitivity (findOneRel n).dom f`, then `n ≤ 2 * ((b + 1) * b ^ 2 + 1)`. -/
theorem solvesFindOne_partialBlockSensitivity_cube_ge {n : ℕ} (hn : 0 < n)
    {f : BitString n → Fin n} (hf : SolvesFindOne n f) :
    let b := partialBlockSensitivity (findOneRel n).dom f
    n ≤ 2 * ((b + 1) * b ^ 2 + 1) := by
  classical
  intro b
  by_contra hgt; push Not at hgt
  have hstep : ∀ k : ℕ, k ≤ b + 1 →
      ∃ (Z : Finset (Fin n)) (Us : Fin k → Finset (Fin n)),
        Z.card ≤ k * b ^ 2 ∧
        Pairwise (Function.onFun Disjoint Us) ∧
        (∀ j : Fin k, Us j ⊆ Z) ∧
        (∀ j : Fin k, ∀ T : Finset (Fin n), Disjoint Z T → 2 * (Z.card + T.card) ≤ n →
          f (strOfZeros ((Z \ Us j) ∪ T)) ∈ Us j) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, Fin.elim0, by simp, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨Z, Us, hZcard, hdisj, hsub, hsens⟩ := ih (by omega)
      have hkb : k * b ^ 2 ≤ (b + 1) * b ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have hZle : 2 * Z.card ≤ n := by omega
      have hZ1 : 2 * (Z.card + 1) ≤ n := by omega
      obtain ⟨U, hZU, hUcard, hconst, hmemU⟩ := exists_downward_cert hn hf hZle
      refine ⟨Z ∪ U, Fin.snoc Us U, ?_,
        pairwise_snoc_disjoint hdisj fun j => Finset.disjoint_of_subset_left (hsub j) hZU,
        fun j => Fin.lastCases (by simp) (fun j' => by
          simpa using (hsub j').trans Finset.subset_union_left) j,
        fun j T hdisjT hcardT => ?_⟩
      · calc (Z ∪ U).card ≤ Z.card + U.card := Finset.card_union_le Z U
          _ ≤ k * b ^ 2 + b * b := Nat.add_le_add hZcard hUcard
          _ = (k + 1) * b ^ 2 := by ring
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.snoc_last]
          have hsdiff : (Z ∪ U) \ U = Z := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hnu⟩ => h.elim id fun hu => (hnu hu).elim,
              fun hz => ⟨Or.inl hz, Finset.disjoint_left.mp hZU hz⟩⟩
          rw [hsdiff, hconst T hdisjT (by
            have := Finset.card_le_card (Finset.subset_union_left (s₁ := Z) (s₂ := U)); omega)]
          exact hmemU hZ1
        · simp only [Fin.snoc_castSucc]
          have hsdiff : ((Z ∪ U) \ Us j') ∪ T = (Z \ Us j') ∪ (U ∪ T) := by
            ext i; simp only [Finset.mem_union, Finset.mem_sdiff]
            exact ⟨fun h => h.elim (fun ⟨hzu, hnu⟩ => hzu.elim (fun hz => Or.inl ⟨hz, hnu⟩)
                fun hu => Or.inr (Or.inl hu)) fun ht => Or.inr (Or.inr ht),
              fun h => h.elim (fun ⟨hz, hnu⟩ => Or.inl ⟨Or.inl hz, hnu⟩) fun hut =>
                hut.elim (fun hu => Or.inl ⟨Or.inr hu, fun h =>
                  Finset.disjoint_left.mp hZU (hsub j' h) hu⟩) fun ht => Or.inr ht⟩
          rw [hsdiff]
          have hdisjUT : Disjoint Z (U ∪ T) :=
            Finset.disjoint_union_right.mpr ⟨hZU, (Finset.disjoint_union_left.mp hdisjT).1⟩
          have hcardUT : 2 * (Z.card + (U ∪ T).card) ≤ n := by
            have : Z.card + (U ∪ T).card ≤ (Z ∪ U).card + T.card := by
              rw [Finset.card_union_of_disjoint hZU]; have := Finset.card_union_le U T; omega
            omega
          exact hsens j' (U ∪ T) hdisjUT hcardUT
  obtain ⟨Z, Us, hZcard, hdisj, hsub, hsens⟩ := hstep (b + 1) le_rfl
  have hZle : 2 * Z.card ≤ n := by omega
  have hZdom : strOfZeros Z ∈ (findOneRel n).dom := strOfZeros_mem_dom hn hZle
  have hwtZ : n ≤ 2 * BitString.weight (strOfZeros Z) := (mem_dom_findOneRel_iff hn).mp hZdom
  have hnotZ : f (strOfZeros Z) ∉ Z := fun hmem => by
    have htrue := solvesFindOne_iff.mp hf (strOfZeros Z) hwtZ
    have hfalse := strOfZeros_apply_mem hmem
    rw [htrue] at hfalse; cases hfalse
  have hge : b + 1 ≤ partialBlockSensitivityAt (findOneRel n).dom f (strOfZeros Z) := by
    rw [le_partialBlockSensitivityAt_iff, hasBlockSensitivityAtLeast_iff]
    refine ⟨Us, hdisj, fun j => ?_⟩
    rw [isPartialSensitiveBlock_iff, flipOn_strOfZeros_of_subset (hsub j)]
    have hcard' : 2 * (Z \ Us j).card ≤ n := by
      have := Finset.card_le_card (Finset.sdiff_subset (s := Z) (t := Us j)); omega
    refine ⟨strOfZeros_mem_dom hn hcard', fun heq => ?_⟩
    have hmem : f (strOfZeros (Z \ Us j)) ∈ Us j := by
      simpa using hsens j ∅ (Finset.disjoint_empty_right Z) (by simpa using hZle)
    rw [heq] at hmem; exact hnotZ (hsub j hmem)
  have hle : partialBlockSensitivityAt (findOneRel n).dom f (strOfZeros Z) ≤ b :=
    partialBlockSensitivityAt_le_partialBlockSensitivity hZdom
  omega

/-! ### Part 4: Theorem 26 and Lemma 6 -/

/-- Oracle-to-`FIND1` patching transformation: given an arbitrary oracle `f : BitString n → Fin n`,
returns `f x` on inputs `x` with Hamming weight `≥ n / 2` where `x (f x) = true`, `firstOne x`
when `x (f x) = false`, and `0` outside the `FIND1_n` promise. -/
private def patchedFun {n : ℕ} [NeZero n] (f : BitString n → Fin n) (x : BitString n) : Fin n :=
  if n ≤ 2 * BitString.weight x then
    if x (f x) = true then f x else firstOne x
  else 0

private lemma patchedFun_eval {n : ℕ} [NeZero n] (T : DTree (Fin n) Bool (Fin n)) :
    patchedFun T.eval = patchedOracle T := rfl

/-- Simulates a `findBS^s` oracle algorithm `A` against a `FIND1_n` oracle `f` by querying `f` only
on inputs in `dom(FIND1_n)` and patching invalid outputs with `firstOne`. -/
private def simAdvOfSolver {n : ℕ} [NeZero n] :
    DTree (BitString n) (Fin n) (BitString n) → DTree (BitString n) (Fin n) (BitString n)
  | .leaf x => .leaf x
  | .node x k =>
      if n ≤ 2 * BitString.weight x then
        .node x fun y => simAdvOfSolver (k (if x y = true then y else firstOne x))
      else
        simAdvOfSolver (k 0)

private lemma queriesInDom_simAdvOfSolver {n : ℕ} [NeZero n]
    (A : DTree (BitString n) (Fin n) (BitString n)) :
    AdversaryQueriesInDom (findOneRel n) (simAdvOfSolver A) := by
  induction A with
  | leaf x => exact .leaf x
  | node x k ih =>
    unfold simAdvOfSolver
    split_ifs with hwt
    · exact .node x ((mem_dom_findOneRel_iff (NeZero.pos n)).mpr hwt) _ fun y => ih _
    · exact ih 0

private lemma eval_simAdvOfSolver {n : ℕ} [NeZero n]
    (A : DTree (BitString n) (Fin n) (BitString n)) (f : BitString n → Fin n) :
    (simAdvOfSolver A).eval f = A.eval (patchedFun f) := by
  induction A with
  | leaf x => rfl
  | node x k ih =>
    unfold simAdvOfSolver
    split_ifs with hwt
    · simp only [DTree.eval_node, ih, patchedFun, hwt, ↓reduceIte]
    · simp only [DTree.eval_node, ih, patchedFun, hwt, ↓reduceIte]

private lemma cost_simAdvOfSolver_le {n : ℕ} [NeZero n]
    (A : DTree (BitString n) (Fin n) (BitString n)) (f : BitString n → Fin n) :
    (simAdvOfSolver A).cost f ≤ A.cost (patchedFun f) := by
  induction A with
  | leaf _ => simp [simAdvOfSolver]
  | node x k ih =>
    unfold simAdvOfSolver
    split_ifs with hwt
    · simp only [DTree.cost_node, patchedFun, hwt, ↓reduceIte]
      exact Nat.add_le_add_left (ih _) 1
    · simp only [DTree.cost_node, patchedFun, hwt, ↓reduceIte]
      exact (ih 0).trans (Nat.le_add_left _ 1)

private lemma pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top <|
    (p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe])

private lemma exists_support_le_of_pmf_fubini {α β : Type*} (p : PMF α) (q : PMF β)
    (P Q : α → β → Prop) {ε : ℝ} (hε0 : 0 ≤ ε)
    (himp : ∀ a ∈ p.support, ∀ b, P a b → Q a b)
    (hQ : ∀ b ∈ q.support, (p.toOuterMeasure { a | Q a b }).toReal ≤ ε) :
    ∃ a ∈ p.support, (q.toOuterMeasure { b | P a b }).toReal ≤ ε := by
  classical
  let e : ENNReal := ENNReal.ofReal ε
  have hQ_enn : ∀ b ∈ q.support, p.toOuterMeasure { a | Q a b } ≤ e := fun b hb => by
    rw [← ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top p _)]
    exact ENNReal.ofReal_le_ofReal (hQ b hb)
  have havg : ∑' a, p a * q.toOuterMeasure { b | P a b } ≤ e := by
    calc ∑' a, p a * q.toOuterMeasure { b | P a b }
        = ∑' a, ∑' b, if P a b then p a * q b else 0 := tsum_congr fun a => by
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun b => by by_cases h : P a b <;> simp [Set.indicator, h]
      _ ≤ ∑' a, ∑' b, if Q a b then p a * q b else 0 :=
          tsum_le_tsum fun a => tsum_le_tsum fun b => by
            by_cases ha : a ∈ p.support
            · by_cases hP : P a b <;> simp [hP, fun h => himp a ha b h]
            · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
      _ = ∑' b, ∑' a, if Q a b then p a * q b else 0 := tsum_comm
      _ = ∑' b, q b * p.toOuterMeasure { a | Q a b } := tsum_congr fun b => by
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun a => by by_cases h : Q a b <;> simp [Set.indicator, h, mul_comm]
      _ ≤ ∑' b, q b * e := tsum_le_tsum fun b => by
          by_cases hb : b ∈ q.support
          · exact mul_le_mul' le_rfl (hQ_enn b hb)
          · rw [PMF.mem_support_iff, not_not] at hb; simp [hb]
      _ = e := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  by_contra hnot; push Not at hnot
  have hgt_enn : ∀ a ∈ p.support, e < q.toOuterMeasure { b | P a b } := fun a ha => by
    rw [← ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top q _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hε0 (hnot a ha))).mpr (hnot a ha)
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hstrict : p a₀ * e < p a₀ * q.toOuterMeasure { b | P a₀ b } := by
    rw [mul_comm (p a₀) e, mul_comm (p a₀)]
    exact ENNReal.mul_lt_mul_left ((PMF.mem_support_iff p a₀).mp ha₀) (p.apply_ne_top a₀)
      (hgt_enn a₀ ha₀)
  have hrest_le : (∑' a, if a = a₀ then 0 else p a * e) ≤
      ∑' a, if a = a₀ then 0 else p a * q.toOuterMeasure { b | P a b } := tsum_le_tsum fun a => by
    split_ifs with heq
    · exact le_rfl
    · by_cases ha : a ∈ p.support
      · exact mul_le_mul' le_rfl (le_of_lt (hgt_enn a ha))
      · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
  have hrest_ne_top : (∑' a, if a = a₀ then 0 else p a * e) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
      (tsum_le_tsum fun a => by split_ifs <;> simp :
        (∑' a, if a = a₀ then 0 else p a * e) ≤ ∑' a, p a * e).trans_eq
        (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hsplit1 : e = p a₀ * e + ∑' a, if a = a₀ then 0 else p a * e := by
    have := tsum_eq_add_tsum_ite (f := fun a => p a * e) a₀
    rwa [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at this
  have hlt : e < ∑' a, p a * q.toOuterMeasure { b | P a b } := by
    have hsplit2 := tsum_eq_add_tsum_ite (f := fun a => p a * q.toOuterMeasure { b | P a b }) a₀
    rw [hsplit1, hsplit2]
    exact lt_of_lt_of_le (ENNReal.add_lt_add_right hrest_ne_top hstrict)
      (add_le_add le_rfl hrest_le)
  exact not_lt_of_ge havg hlt

private lemma avg_findBSSuccessProb_le {n s : ℕ} [NeZero n]
    (𝒯 : RandDTree (Fin n) Bool (Fin n)) (h𝒯 : 𝒯.maxDepth + 2 ≤ s)
    (𝒜 : RandDTree (BitString n) (Fin n) (BitString n)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hadv : ∀ A ∈ 𝒜.dist.support, advSuccessProb (findOneRel n) 𝒯 (simAdvOfSolver A) ≤ ε) :
    ∃ T ∈ 𝒯.dist.support, findBSSuccessProb n s 𝒜 (patchedOracle T) ≤ ε := by
  refine exists_support_le_of_pmf_fubini 𝒯.dist 𝒜.dist
    (fun T A => FindBSValid n s (patchedOracle T) (A.eval (patchedOracle T)))
    (fun T A => IsAdversarialInput (findOneRel n) T ((simAdvOfSolver A).eval T.eval))
    hε0 (fun T hT A hvalid => ?_) (fun A hA => by simpa [advSuccessProb_eq] using hadv A hA)
  have hTd : T.depth + 2 ≤ s :=
    (Nat.add_le_add_right ((RandDTree.maxDepth_le_iff 𝒯).mp le_rfl T hT) 2).trans h𝒯
  rw [eval_simAdvOfSolver, patchedFun_eval]
  exact patchedOracle_high_bs_implies_adversarial T hTd hvalid

private lemma sqrt_div_five_lt_sqrt_sub_two_div_four {s : ℕ} (hs : 6 ≤ s) :
    Real.sqrt (s : ℝ) / 5 < Real.sqrt ((s - 2 : ℕ) : ℝ) / 4 := by
  have hsR : (6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsub : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hsub, div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hsq : (4 * Real.sqrt (s : ℝ)) ^ 2 < (5 * Real.sqrt ((s : ℝ) - 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; linarith
  nlinarith [Real.sqrt_nonneg (s : ℝ), Real.sqrt_nonneg ((s : ℝ) - 2)]

/-- Query and success-probability lower bound for `findBS^s`: for any integer-valued function `s`
satisfying `ω(1) ≤ s(n) ≤ o(√n)`, for all sufficiently large `n`, any randomized algorithm `𝒜`
making fewer than `2^{√s(n) / 5}` oracle queries fails to achieve success probability
`2^{-√s(n) / 5}` on some valid `FIND1_n` oracle `f` admitting a valid `findBS^s` witness. -/
theorem theorem_26 {s : ℕ → ℕ}
    (hs_top : Filter.Tendsto s Filter.atTop Filter.atTop)
    (hs_sqrt : IsLittleOSqrt s) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ 𝒜 : RandDTree (BitString n) (Fin n) (BitString n),
        (∀ A ∈ 𝒜.dist.support, ∀ f : BitString n → Fin n,
          (A.cost f : ℝ) < (2 : ℝ) ^ (Real.sqrt (s n : ℝ) / 5)) →
        ∃ f : BitString n → Fin n,
          SolvesFindOne n f ∧
          (∃ x : BitString n, FindBSValid n (s n) f x) ∧
          findBSSuccessProb n (s n) 𝒜 f < (2 : ℝ) ^ (-(Real.sqrt (s n : ℝ) / 5)) := by
  obtain ⟨t₀, _, hcor⟩ := cor_16
  filter_upwards [hs_top.eventually_ge_atTop (max (t₀ + 2) 6),
    hs_sqrt (1 / 4) (by norm_num), Filter.eventually_ge_atTop 4] with n hsn_lo hsn_hi hn4
  have _ : NeZero n := ⟨by omega⟩
  have hsn6 : 6 ≤ s n := le_trans (le_max_right _ _) hsn_lo
  obtain ⟨𝒯, h𝒯_depth, h𝒯_faux⟩ := hcor n (s n - 2) (by
    have := le_trans (le_max_left _ _) hsn_lo; omega)
  have hlt_exp := sqrt_div_five_lt_sqrt_sub_two_div_four hsn6
  have hq_lt : (2 : ℝ) ^ (Real.sqrt (s n : ℝ) / 5) <
      (2 : ℝ) ^ (Real.sqrt ((s n - 2 : ℕ) : ℝ) / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_exp
  have hε_lt : (2 : ℝ) ^ (-(Real.sqrt ((s n - 2 : ℕ) : ℝ) / 4)) <
      (2 : ℝ) ^ (-(Real.sqrt (s n : ℝ) / 5)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hlt_exp)
  have h2s_le : 4 * s n ≤ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    exact_mod_cast (by linarith : 4 * (s n : ℝ) ≤ (n : ℝ))
  intro 𝒜 hcost
  obtain ⟨T, hTsupp, hprob_le⟩ :=
    avg_findBSSuccessProb_le (s := s n) 𝒯 (by omega) 𝒜
      (ε := (2 : ℝ) ^ (-(Real.sqrt ((s n - 2 : ℕ) : ℝ) / 4))) (by positivity) fun A hA =>
    isFauxDet_iff.mp h𝒯_faux (simAdvOfSolver A) (queriesInDom_simAdvOfSolver A) fun f =>
      lt_trans (lt_of_le_of_lt (by exact_mod_cast cost_simAdvOfSolver_le A f)
        (hcost A hA (patchedFun f))) hq_lt
  have hTdepth : T.depth ≤ s n - 2 := ((RandDTree.maxDepth_le_iff 𝒯).mp h𝒯_depth) T hTsupp
  exact ⟨patchedOracle T, solvesFindOne_patchedOracle T,
    patchedOracle_exists_high_bs T (by omega), lt_of_le_of_lt hprob_le hε_lt⟩

/-- Negation form of the `findBS^s` lower bound: eventually no algorithm solves `findBS^s` with
fewer than `2^{√s(n) / 5}` queries and success probability at least `2^{-√s(n) / 5}`. -/
theorem theorem_26_not_solvesFindBS {s : ℕ → ℕ}
    (hs_top : Filter.Tendsto s Filter.atTop Filter.atTop) (hs_sqrt : IsLittleOSqrt s) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ 𝒜 : RandDTree (BitString n) (Fin n) (BitString n),
        ¬ SolvesFindBS n (s n)
            ((2 : ℝ) ^ (Real.sqrt (s n : ℝ) / 5))
            ((2 : ℝ) ^ (-(Real.sqrt (s n : ℝ) / 5))) 𝒜 := by
  filter_upwards [theorem_26 hs_top hs_sqrt] with n hn 𝒜 hsol
  obtain ⟨hcost, hprob⟩ := solvesFindBS_iff.mp hsol
  obtain ⟨f, hf, hex, hlt⟩ := hn 𝒜 hcost
  linarith [hprob f hf hex]

/-- If `s(n) = ω(polylog(n))`, then `s(n) → ∞`. -/
lemma isOmegaPolyLog_tendsto_atTop {s : ℕ → ℕ} (hs : IsOmegaPolyLog s) :
    Filter.Tendsto s Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hs 0 (b : ℝ))
  exact ⟨N, fun n hn => by have h := hN n hn; simp only [pow_zero, mul_one] at h; exact_mod_cast h⟩

/-- If `s(n) = ω(polylog(n))`, then `2^{√s(n) / 5}` is super-polynomial. -/
theorem isSuperPoly_two_rpow_sqrt_div_five {s : ℕ → ℕ} (hs : IsOmegaPolyLog s) :
    IsSuperPoly (fun n => (2 : ℝ) ^ (Real.sqrt (s n : ℝ) / 5)) := by
  rw [isSuperPoly_iff]; intro p hp
  obtain ⟨C₀, c, _, hp_ev⟩ := isPoly_iff.mp hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := 5 * ((c : ℝ) + 1) / Real.log 2
  filter_upwards [hp_ev, hs 2 (M ^ 2), tendsto_natCast_atTop_atTop.eventually_ge_atTop C₀,
    Filter.eventually_ge_atTop 3] with n hpn hsn hC0n hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt : M * Real.log (n : ℝ) ≤ Real.sqrt (s n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ M * Real.log (n : ℝ))]
    exact Real.sqrt_le_sqrt (by rw [mul_pow]; exact hsn)
  have hexp : ((c : ℝ) + 1) * Real.log (n : ℝ) ≤ (Real.sqrt (s n : ℝ) / 5) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt (le_of_lt hlog2)
    have hM_eq : M * Real.log (n : ℝ) * Real.log 2 = 5 * ((c : ℝ) + 1) * Real.log (n : ℝ) := by
      dsimp only [M]; field_simp [ne_of_gt hlog2]
    linarith
  have hpn' : p n ≤ (n : ℝ) ^ (c + 1) :=
    hpn.trans ((mul_le_mul_of_nonneg_right hC0n (by positivity)).trans_eq (by rw [pow_succ,
      mul_comm]))
  calc p n ≤ (n : ℝ) ^ (c + 1) := hpn'
    _ = Real.exp (((c : ℝ) + 1) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]; push_cast; ring_nf
    _ ≤ Real.exp ((Real.sqrt (s n : ℝ) / 5) * Real.log 2) := Real.exp_le_exp.mpr hexp
    _ = (2 : ℝ) ^ (Real.sqrt (s n : ℝ) / 5) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf

/-- If `s(n) = ω(polylog(n))`, then `2^{-√s(n) / 5}` is negligible. -/
theorem isNegligible_two_rpow_neg_sqrt_div_five {s : ℕ → ℕ} (hs : IsOmegaPolyLog s) :
    IsNegligible (fun n => (2 : ℝ) ^ (-(Real.sqrt (s n : ℝ) / 5))) := by
  have hsup := isSuperPoly_iff.mp (isSuperPoly_two_rpow_sqrt_div_five hs)
  rw [isNegligible_iff]; intro c
  have hpoly : IsPoly (fun n : ℕ => (n : ℝ) ^ c) :=
    isPoly_iff.mpr ⟨1, c, zero_le_one, Filter.Eventually.of_forall fun n => by simp⟩
  filter_upwards [hsup _ hpoly, Filter.eventually_ge_atTop 1] with n hqn hn1
  rw [Real.rpow_neg (by norm_num), zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) hqn

/-- Super-polynomial query hardness for `findBS^s`: for `ω(polylog(n)) ≤ s(n) ≤ o(√n)`, any
polynomial-query family `𝒜` fails to achieve any constant success probability `ε > 0` on
`findBS^s` for all sufficiently large `n`. -/
theorem theorem_26_superpoly {s : ℕ → ℕ} (hs_polylog : IsOmegaPolyLog s)
    (hs_sqrt : IsLittleOSqrt s) {p : ℕ → ℝ} (hp : IsPoly p) {ε : ℝ} (hε : 0 < ε)
    (𝒜 : ∀ n, RandDTree (BitString n) (Fin n) (BitString n))
    (hcost : ∀ᶠ n in Filter.atTop,
      ∀ A ∈ (𝒜 n).dist.support, ∀ f : BitString n → Fin n, (A.cost f : ℝ) < p n) :
    ∀ᶠ n : ℕ in Filter.atTop, ¬ SolvesFindBS n (s n) (p n) ε (𝒜 n) := by
  have hq_ev := isSuperPoly_iff.mp (isSuperPoly_two_rpow_sqrt_div_five hs_polylog) p hp
  have hnegl := isNegligible_iff.mp (isNegligible_two_rpow_neg_sqrt_div_five hs_polylog) 1
  have hinv_ev : ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) ^ (-(1 : ℤ))) ≤ ε := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (ε⁻¹),
      Filter.eventually_ge_atTop 1] with n hn _
    rw [zpow_neg, zpow_one]; simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hε) hn
  filter_upwards [theorem_26 (isOmegaPolyLog_tendsto_atTop hs_polylog) hs_sqrt,
    hq_ev, hnegl, hinv_ev, hcost] with n h26 hqn hεn hinv hc hsol
  obtain ⟨_, hprob⟩ := solvesFindBS_iff.mp hsol
  obtain ⟨f, hf, hex, hlt⟩ := h26 (𝒜 n) fun A hA f => lt_of_lt_of_le (hc A hA f) hqn
  linarith [hprob f hf hex]

/-- No polynomial-query randomized algorithm solves `findBS^s` with constant success probability
`ε > 0` (in particular `2/3`) when `ω(polylog(n)) ≤ s(n) ≤ o(√n)`. -/
theorem lemma_6 {s : ℕ → ℕ} (hs_polylog : IsOmegaPolyLog s) (hs_sqrt : IsLittleOSqrt s)
    {p : ℕ → ℝ} (hp : IsPoly p) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ 𝒜 : ∀ n, RandDTree (BitString n) (Fin n) (BitString n),
      ∀ᶠ n : ℕ in Filter.atTop, SolvesFindBS n (s n) (p n) ε (𝒜 n) := by
  rintro ⟨𝒜, h𝒜⟩
  have hnot := theorem_26_superpoly hs_polylog hs_sqrt hp hε 𝒜
    (h𝒜.mono fun _ h => (solvesFindBS_iff.mp h).1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h𝒜.and hnot)
  exact (hN N le_rfl).2 (hN N le_rfl).1

/-- Non-vacuity witness for `Lemma 6` and the asymptotic window `ω(polylog(n)) ≤ s(n) ≤ o(√n)`:
`s(n) = ⌊n^{1/4}⌋`, `p(n) = n^2`, and `ε = 2/3` jointly satisfy `IsOmegaPolyLog s`,
`IsLittleOSqrt s`, `IsPoly p`, and `0 < ε`. -/
theorem exists_omegaPolyLog_littleOSqrt :
    ∃ (s : ℕ → ℕ) (p : ℕ → ℝ) (ε : ℝ),
      IsOmegaPolyLog s ∧ IsLittleOSqrt s ∧ IsPoly p ∧ 0 < ε := by
  have hpow_top : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun n => Nat.floor ((n : ℝ) ^ (1 / 4 : ℝ)), fun n => (n : ℝ) ^ 2, 2 / 3, ?_, ?_, ?_, ?_⟩
  · rw [isOmegaPolyLog_iff]; intro k C
    have hev :=
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
        tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < (max C 0 + 1)⁻¹ by positivity)
    filter_upwards [hev, hpow_top.eventually_ge_atTop (max C 0 + 1),
      Filter.eventually_ge_atTop 2] with n hbn hMle hge2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_natCast,
      abs_of_nonneg (pow_nonneg hlog_nn k),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ))] at hbn
    have hMpos : 0 < max C 0 + 1 := by positivity
    have hmul : (max C 0 + 1) * (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbn (le_of_lt hMpos)
      rwa [mul_inv_cancel_left₀ (ne_of_gt hMpos)] at this
    have hfl : (n : ℝ) ^ (1 / 4 : ℝ) - 1 < (Nat.floor ((n : ℝ) ^ (1 / 4 : ℝ)) : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 4 : ℝ)); linarith
    have hC_le : C * (Real.log (n : ℝ)) ^ k ≤ max C 0 * (Real.log (n : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlog_nn k)
    rcases le_total (1 : ℝ) ((Real.log (n : ℝ)) ^ k) with hge1 | hle1
    · linarith
    · have := mul_le_mul_of_nonneg_left hle1 (le_max_right C 0); linarith
  · rw [isLittleOSqrt_iff]; intro c hc
    filter_upwards [hpow_top.eventually_ge_atTop (c⁻¹), Filter.eventually_ge_atTop 1] with n hn _
    have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]; norm_num
    have hmul : 1 ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn (le_of_lt hc)
      rwa [mul_inv_cancel₀ (ne_of_gt hc)] at this
    calc (Nat.floor ((n : ℝ) ^ (1 / 4 : ℝ)) : ℝ)
        ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ))
      _ = c * Real.sqrt (n : ℝ) := by rw [hsqrt_eq]; ring
  · exact isPoly_iff.mpr ⟨1, 2, zero_le_one, Filter.Eventually.of_forall fun n => by simp⟩
  · norm_num

end Papers.lipics_ccc_2026_39

end
