module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth, "NOC NOC,
   who's there? Clustering systems of tree-child and normal networks", arXiv:2609.13336,
   https://arxiv.org/abs/2609.13336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth,
"NOC NOC, who's there? Clustering systems of tree-child and normal networks",
arXiv:2609.13336 (v1), https://arxiv.org/abs/2609.13336.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.13336/README.md.
-/

public import Papers.arxiv_2609_13336.HasseRealization

/-!
# Polynomial-Time NOC Recognition and Hasse Network Construction (`arXiv:2609.13336`)

This module formalizes Corollary 8 from Section 4 of Anna Lindeberg
and Marc Hellmuth, *"NOC NOC, who's there? Clustering systems of tree-child and normal networks"*
(`arXiv:2609.13336v1`).

Following the paper's proof verbatim, clusters on an ordered `n`-element ground set `Fin n` are
represented by characteristic vectors `Fin n → Bool`. Every elementary coordinate scan, bit-OR
update, and list-length probe is counted explicitly:

1. **NOC recognition in $O(\min\{|\mathfrak{C}|^2 n, n^5\})$ steps**: `recognizeNOC` performs an
   early cardinality check against `n * (n + 1) / 2` (stopping after at most
   `n * (n + 1) / 2 + 1` elements), then for each ordered pair `(C, D)` performs a single `n`-step
   characteristic-vector scan (`scanOverlap`) to decide overlap and accumulate the union `U_C`,
   followed by an `n`-step scan (`hasUncoveredCoord`) testing `C \ U_C ≠ ∅`. We prove exact
   correctness (`recognizeNOC_eq_true_iff`) and the universal step bound
   `(recognizeNOC L).2 ≤ 5 * min (L.length ^ 2 * n) (n ^ 5)` for all nonempty ground sets and
   nonempty families (`recognizeNOC_steps_le`).
2. **Polynomial-time normal network construction**: `constructHasseAdj` tests strict inclusion and
   intermediate clusters via characteristic-vector scans in at most `3 * L.length ^ 3 * n` steps
   (and `3 * n ^ 7` steps on NOC systems), producing the explicit adjacency table of
   `constructedHasseNetwork`, which is proved isomorphic to `hasseNetwork hℭ` and normal whenever
   `recognizeNOC L` returns `true`.
3. **General decidability and benchmarks**: `decideHasNOCProperty`, `instDecidableHasNOCProperty`,
   and concrete positive and negative evaluations on `Fin 3`.

## Main declarations

* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.charVecToFinset`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.finsetToCharVec`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.familyOfCharVecList`
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.checkLengthLe`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.scanOverlap`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.accumulateOverlapUnion`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.hasUncoveredCoord`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.recognizeNOC`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.recognizeNOC_eq_true_iff`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.recognizeNOC_steps_le`
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.scanSsubset`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.scanCovers`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.constructHasseAdj`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.constructHasseAdj_steps_le`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.constructHasseAdj_steps_le_pow_seven`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.constructedHasseNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.constructedHasseNetwork_iso_hasseNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.recognize_and_construct_normal_network`
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.decideHasNOCProperty`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.decideHasNOCProperty_eq_true_iff`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.instDecidableHasNOCProperty`

## Source correspondence

`main.tex` (`arXiv:2609.13336v1`):

* Section 4 (Corollary 8, lines 472–499):
  `recognizeNOC`, `recognizeNOC_eq_true_iff`, `recognizeNOC_steps_le`,
  `constructHasseAdj`, `constructHasseAdj_steps_le`, `constructHasseAdj_steps_le_pow_seven`,
  `constructedHasseNetwork`, `constructedHasseNetwork_iso_hasseNetwork`,
  `recognize_and_construct_normal_network`, `decideHasNOCProperty`,
  `decideHasNOCProperty_eq_true_iff`, `instDecidableHasNOCProperty`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13336

open Finset Function

namespace PhylogeneticNetwork

/-! ### 1. Characteristic-vector encoding on `Fin n` -/

section CharVecEncoding

/-- The subset of `Fin n` encoded by a characteristic vector `v : Fin n → Bool`. -/
def charVecToFinset {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ v i = true)

/-- Definitional unfolding of `charVecToFinset`. -/
lemma charVecToFinset_def {n : ℕ} (v : Fin n → Bool) :
    charVecToFinset v = Finset.univ.filter (fun i ↦ v i = true) := rfl

/-- Membership characterization for `charVecToFinset`. -/
@[simp, grind =] theorem mem_charVecToFinset {n : ℕ} {v : Fin n → Bool} {i : Fin n} :
    i ∈ charVecToFinset v ↔ v i = true := by
  simp [charVecToFinset]

/-- The characteristic vector of a subset `S : Finset (Fin n)`. -/
def finsetToCharVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∈ S)

/-- Definitional unfolding of `finsetToCharVec`. -/
lemma finsetToCharVec_def {n : ℕ} (S : Finset (Fin n)) :
    finsetToCharVec S = fun i ↦ decide (i ∈ S) := rfl

/-- Evaluation of `finsetToCharVec`. -/
@[simp, grind =] theorem finsetToCharVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    finsetToCharVec S i = decide (i ∈ S) := rfl

/-- Converting a `Finset (Fin n)` to its characteristic vector and back is the identity. -/
@[simp] theorem charVecToFinset_finsetToCharVec {n : ℕ} (S : Finset (Fin n)) :
    charVecToFinset (finsetToCharVec S) = S := by
  ext i
  simp

/-- Converting a characteristic vector to a `Finset (Fin n)` and back is the identity. -/
@[simp] theorem finsetToCharVec_charVecToFinset {n : ℕ} (v : Fin n → Bool) :
    finsetToCharVec (charVecToFinset v) = v := by
  funext i
  cases h : v i <;> simp [h]

/-- `charVecToFinset` is injective. -/
theorem charVecToFinset_injective {n : ℕ} : Function.Injective (charVecToFinset (n := n)) :=
  Function.LeftInverse.injective finsetToCharVec_charVecToFinset

/-- The finite set family represented by a list `L` of characteristic vectors in `{0, 1}^n`. -/
def familyOfCharVecList {n : ℕ} (L : List (Fin n → Bool)) : Finset (Finset (Fin n)) :=
  (L.map charVecToFinset).toFinset

/-- Definitional unfolding of `familyOfCharVecList`. -/
lemma familyOfCharVecList_def {n : ℕ} (L : List (Fin n → Bool)) :
    familyOfCharVecList L = (L.map charVecToFinset).toFinset := rfl

/-- Membership characterization for `familyOfCharVecList`. -/
@[simp, grind =] theorem mem_familyOfCharVecList {n : ℕ} {L : List (Fin n → Bool)}
    {C : Finset (Fin n)} :
    C ∈ familyOfCharVecList L ↔ ∃ v ∈ L, charVecToFinset v = C := by
  simp [familyOfCharVecList]

/-- A duplicate-free list `L` of characteristic vectors represents a family of cardinality
`L.length`. -/
theorem card_familyOfCharVecList_of_nodup {n : ℕ} {L : List (Fin n → Bool)} (hNodup : L.Nodup) :
    (familyOfCharVecList L).card = L.length := by
  rw [familyOfCharVecList_def, List.toFinset_card_of_nodup (hNodup.map charVecToFinset_injective),
    List.length_map]

end CharVecEncoding

/-! ### 2. Step-counted NOC recognition algorithm in $O(\min\{m^2 n, n^5\})$ steps -/

section RecognitionAlgorithm

/-- Bounded-cost length check: tests `L.length ≤ bound` while inspecting at most `bound + 1` list
cells. Returns `(result, steps)`. -/
def checkLengthLe {α : Type*} : List α → ℕ → Bool × ℕ
  | [], _ => (true, 1)
  | _ :: _, 0 => (false, 1)
  | _ :: tl, k + 1 =>
    let r := checkLengthLe tl k
    (r.1, r.2 + 1)

/-- Correctness of `checkLengthLe`: it returns `true` if and only if `L.length ≤ bound`. -/
theorem checkLengthLe_fst_eq_true_iff {α : Type*} :
    ∀ (L : List α) (bound : ℕ), (checkLengthLe L bound).1 = true ↔ L.length ≤ bound
  | [], _ => by simp [checkLengthLe]
  | _ :: _, 0 => by simp [checkLengthLe]
  | _ :: tl, k + 1 => by
    simp only [checkLengthLe, List.length_cons, Nat.add_le_add_iff_right]
    exact checkLengthLe_fst_eq_true_iff tl k

/-- Step bound for `checkLengthLe`: it inspects at most `min L.length bound + 1` cells. -/
theorem checkLengthLe_snd_le {α : Type*} :
    ∀ (L : List α) (bound : ℕ), (checkLengthLe L bound).2 ≤ min L.length bound + 1
  | [], _ => by simp [checkLengthLe]
  | _ :: _, 0 => by simp [checkLengthLe]
  | _ :: tl, k + 1 => by
    have ih := checkLengthLe_snd_le tl k
    simp only [checkLengthLe, List.length_cons]
    omega

/-- Tail-recursive single-pass loop for `scanOverlap`. -/
def scanOverlapLoop {n : ℕ} (u v : Fin n → Bool) :
    List (Fin n) → Bool → Bool → Bool → ℕ → (Bool × Bool × Bool) × ℕ
  | [], b, uOnly, vOnly, s => ((b, uOnly, vOnly), s)
  | i :: rest, b, uOnly, vOnly, s =>
    scanOverlapLoop u v rest
      (b || (u i && v i))
      (uOnly || (u i && !v i))
      (vOnly || (!u i && v i))
      (s + 1)

private lemma scanOverlapLoop_spec {n : ℕ} (u v : Fin n → Bool) :
    ∀ (xs : List (Fin n)) (b uOnly vOnly : Bool) (s : ℕ),
      let r := scanOverlapLoop u v xs b uOnly vOnly s
      (r.1.1 = true ↔ b = true ∨ ∃ i ∈ xs, u i = true ∧ v i = true) ∧
      (r.1.2.1 = true ↔ uOnly = true ∨ ∃ i ∈ xs, u i = true ∧ v i = false) ∧
      (r.1.2.2 = true ↔ vOnly = true ∨ ∃ i ∈ xs, u i = false ∧ v i = true) ∧
      r.2 = s + xs.length
  | [], b, uOnly, vOnly, s => by simp [scanOverlapLoop]
  | i :: rest, b, uOnly, vOnly, s => by
    have ih := scanOverlapLoop_spec u v rest
      (b || (u i && v i))
      (uOnly || (u i && !v i))
      (vOnly || (!u i && v i))
      (s + 1)
    simp only [scanOverlapLoop, List.mem_cons, List.length_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ih.1]
      simp only [Bool.or_eq_true, Bool.and_eq_true, exists_eq_or_imp, or_assoc]
    · rw [ih.2.1]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', exists_eq_or_imp, or_assoc]
    · rw [ih.2.2.1]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', exists_eq_or_imp, or_assoc]
    · rw [ih.2.2.2]
      omega

/-- Single-scan overlap test on two characteristic vectors `u, v : Fin n → Bool`, costing exactly
`n` elementary coordinate inspections. -/
def scanOverlap {n : ℕ} (u v : Fin n → Bool) : Bool × ℕ :=
  let r := scanOverlapLoop u v (List.finRange n) false false false 0
  (r.1.1 && r.1.2.1 && r.1.2.2, r.2)

/-- `scanOverlap u v` executes exactly `n` steps. -/
@[simp] theorem scanOverlap_steps {n : ℕ} (u v : Fin n → Bool) :
    (scanOverlap u v).2 = n := by
  have h := (scanOverlapLoop_spec u v (List.finRange n) false false false 0).2.2.2
  simpa [scanOverlap] using h

/-- `scanOverlap u v` returns `true` if and only if the represented sets overlap. -/
theorem scanOverlap_eq_true_iff {n : ℕ} (u v : Fin n → Bool) :
    (scanOverlap u v).1 = true ↔ Overlaps (charVecToFinset u) (charVecToFinset v) := by
  have h := scanOverlapLoop_spec u v (List.finRange n) false false false 0
  simp only [scanOverlap, Bool.and_eq_true, overlaps_iff, Finset.not_subset,
    mem_charVecToFinset, Bool.not_eq_true]
  rw [h.1, h.2.1, h.2.2.1]
  simp only [Bool.false_eq_true, false_or, List.mem_finRange, true_and, and_assoc]
  exact ⟨fun ⟨h1, h2, i, hu, hv⟩ ↦ ⟨h1, h2, i, hv, hu⟩,
    fun ⟨h1, h2, i, hv, hu⟩ ↦ ⟨h1, h2, i, hu, hv⟩⟩

/-- Bitwise union of two characteristic vectors `acc` and `d`, charged `n` elementary bit-OR
operations. -/
def unionCharVec {n : ℕ} (acc d : Fin n → Bool) : (Fin n → Bool) × ℕ :=
  (fun i ↦ acc i || d i, n)

/-- Tail-recursive accumulator loop for `accumulateOverlapUnion`. -/
def accumulateOverlapUnionAux {n : ℕ} (c : Fin n → Bool) :
    List (Fin n → Bool) → (Fin n → Bool) → ℕ → (Fin n → Bool) × ℕ
  | [], acc, s => (acc, s)
  | d :: rest, acc, s =>
    let rOv := scanOverlap d c
    if rOv.1 then
      let rU := unionCharVec acc d
      accumulateOverlapUnionAux c rest rU.1 (s + rOv.2 + rU.2)
    else
      accumulateOverlapUnionAux c rest acc (s + rOv.2)

private lemma accumulateOverlapUnionAux_spec {n : ℕ} (c : Fin n → Bool) :
    ∀ (L : List (Fin n → Bool)) (acc : Fin n → Bool) (s : ℕ),
      let r := accumulateOverlapUnionAux c L acc s
      (∀ i : Fin n, r.1 i = true ↔
        acc i = true ∨ ∃ d ∈ L, Overlaps (charVecToFinset d) (charVecToFinset c) ∧ d i = true) ∧
      r.2 ≤ s + 2 * L.length * n
  | [], acc, s => by simp [accumulateOverlapUnionAux]
  | d :: rest, acc, s => by
    simp only [accumulateOverlapUnionAux, List.mem_cons, List.length_cons]
    by_cases hOv : (scanOverlap d c).1 = true
    · simp only [hOv, ↓reduceIte, unionCharVec, scanOverlap_steps]
      have ih := accumulateOverlapUnionAux_spec c rest (fun i ↦ acc i || d i) (s + n + n)
      have hOv' : Overlaps (charVecToFinset d) (charVecToFinset c) :=
        (scanOverlap_eq_true_iff d c).mp hOv
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [ih.1 i]
        simp only [Bool.or_eq_true, exists_eq_or_imp]
        constructor
        · rintro ((hacc | hdi) | hex)
          · exact Or.inl hacc
          · exact Or.inr (Or.inl ⟨hOv', hdi⟩)
          · exact Or.inr (Or.inr hex)
        · rintro (hacc | ⟨-, hdi⟩ | hex)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr hdi)
          · exact Or.inr hex
      · have := ih.2
        linarith
    · have hf : (scanOverlap d c).1 = false := Bool.eq_false_iff.mpr hOv
      simp only [hf, Bool.false_eq_true, ↓reduceIte, scanOverlap_steps]
      have ih := accumulateOverlapUnionAux_spec c rest acc (s + n)
      have hNotOv : ¬ Overlaps (charVecToFinset d) (charVecToFinset c) :=
        fun h ↦ hOv ((scanOverlap_eq_true_iff d c).mpr h)
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [ih.1 i]
        simp only [exists_eq_or_imp, hNotOv, false_and, false_or]
      · have := ih.2
        linarith

/-- Computes the characteristic vector of `overlapUnion (familyOfCharVecList L) (charVecToFinset c)`
by scanning every `d ∈ L` against `c`. -/
def accumulateOverlapUnion {n : ℕ} (c : Fin n → Bool) (L : List (Fin n → Bool)) :
    (Fin n → Bool) × ℕ :=
  accumulateOverlapUnionAux c L (fun _ ↦ false) 0

/-- Correctness of `accumulateOverlapUnion`. -/
theorem charVecToFinset_accumulateOverlapUnion {n : ℕ} (c : Fin n → Bool)
    (L : List (Fin n → Bool)) :
    charVecToFinset (accumulateOverlapUnion c L).1 =
      overlapUnion (familyOfCharVecList L) (charVecToFinset c) := by
  have h := (accumulateOverlapUnionAux_spec c L (fun _ ↦ false) 0).1
  ext i
  rw [mem_charVecToFinset, mem_overlapUnion]
  change (accumulateOverlapUnionAux c L (fun _ ↦ false) 0).1 i = true ↔ _
  rw [h i]
  simp only [Bool.false_eq_true, false_or, mem_familyOfCharVecList]
  constructor
  · rintro ⟨d, hd, hOv, hdi⟩
    exact ⟨charVecToFinset d, ⟨d, hd, rfl⟩, hOv, mem_charVecToFinset.mpr hdi⟩
  · rintro ⟨D, ⟨d, hd, rfl⟩, hOv, hdi⟩
    exact ⟨d, hd, hOv, mem_charVecToFinset.mp hdi⟩

/-- Step bound for `accumulateOverlapUnion`: at most `2 * L.length * n` elementary operations. -/
theorem accumulateOverlapUnion_steps_le {n : ℕ} (c : Fin n → Bool) (L : List (Fin n → Bool)) :
    (accumulateOverlapUnion c L).2 ≤ 2 * L.length * n := by
  have h := (accumulateOverlapUnionAux_spec c L (fun _ ↦ false) 0).2
  simpa [accumulateOverlapUnion] using h

/-- Tail-recursive single-pass loop for `hasUncoveredCoord`. -/
def hasUncoveredCoordLoop {n : ℕ} (c u : Fin n → Bool) :
    List (Fin n) → Bool → ℕ → Bool × ℕ
  | [], found, s => (found, s)
  | i :: rest, found, s =>
    hasUncoveredCoordLoop c u rest (found || (c i && !u i)) (s + 1)

private lemma hasUncoveredCoordLoop_spec {n : ℕ} (c u : Fin n → Bool) :
    ∀ (xs : List (Fin n)) (found : Bool) (s : ℕ),
      let r := hasUncoveredCoordLoop c u xs found s
      (r.1 = true ↔ found = true ∨ ∃ i ∈ xs, c i = true ∧ u i = false) ∧
      r.2 = s + xs.length
  | [], found, s => by simp [hasUncoveredCoordLoop]
  | i :: rest, found, s => by
    have ih := hasUncoveredCoordLoop_spec c u rest (found || (c i && !u i)) (s + 1)
    simp only [hasUncoveredCoordLoop, List.mem_cons, List.length_cons]
    refine ⟨?_, ?_⟩
    · rw [ih.1]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', exists_eq_or_imp, or_assoc]
    · rw [ih.2]
      omega

/-- Single-scan test for `charVecToFinset c \ charVecToFinset u ≠ ∅`, costing exactly `n` steps. -/
def hasUncoveredCoord {n : ℕ} (c u : Fin n → Bool) : Bool × ℕ :=
  hasUncoveredCoordLoop c u (List.finRange n) false 0

/-- `hasUncoveredCoord c u` executes exactly `n` steps. -/
@[simp] theorem hasUncoveredCoord_steps {n : ℕ} (c u : Fin n → Bool) :
    (hasUncoveredCoord c u).2 = n := by
  have h := (hasUncoveredCoordLoop_spec c u (List.finRange n) false 0).2
  simpa [hasUncoveredCoord] using h

/-- `hasUncoveredCoord c u` returns `true` if and only if `charVecToFinset c` is not a subset of
`charVecToFinset u`. -/
theorem hasUncoveredCoord_eq_true_iff {n : ℕ} (c u : Fin n → Bool) :
    (hasUncoveredCoord c u).1 = true ↔ ¬ charVecToFinset c ⊆ charVecToFinset u := by
  have h := (hasUncoveredCoordLoop_spec c u (List.finRange n) false 0).1
  simp only [hasUncoveredCoord, Finset.not_subset, mem_charVecToFinset, Bool.not_eq_true]
  rw [h]
  simp only [Bool.false_eq_true, false_or, List.mem_finRange, true_and]

/-- Outer loop testing `IsNOCIn` for each characteristic vector in `todo` against `all`. -/
def checkAllNOCLoop {n : ℕ} (all : List (Fin n → Bool)) :
    List (Fin n → Bool) → Bool → ℕ → Bool × ℕ
  | [], ok, s => (ok, s)
  | c :: rest, ok, s =>
    let rU := accumulateOverlapUnion c all
    let rCov := hasUncoveredCoord c rU.1
    checkAllNOCLoop all rest (ok && rCov.1) (s + rU.2 + rCov.2)

private lemma checkAllNOCLoop_spec {n : ℕ} (all : List (Fin n → Bool)) :
    ∀ (todo : List (Fin n → Bool)) (ok : Bool) (s : ℕ),
      let r := checkAllNOCLoop all todo ok s
      (r.1 = true ↔ ok = true ∧
        ∀ c ∈ todo, IsNOCIn (familyOfCharVecList all) (charVecToFinset c)) ∧
      r.2 ≤ s + todo.length * (2 * all.length * n + n)
  | [], ok, s => by simp [checkAllNOCLoop]
  | c :: rest, ok, s => by
    simp only [checkAllNOCLoop, List.mem_cons, List.length_cons]
    let rU := accumulateOverlapUnion c all
    let rCov := hasUncoveredCoord c rU.1
    have ih := checkAllNOCLoop_spec all rest (ok && rCov.1) (s + rU.2 + rCov.2)
    have hCov : rCov.1 = true ↔ IsNOCIn (familyOfCharVecList all) (charVecToFinset c) := by
      rw [hasUncoveredCoord_eq_true_iff, charVecToFinset_accumulateOverlapUnion, isNOCIn_iff]
    refine ⟨?_, ?_⟩
    · rw [ih.1, Bool.and_eq_true, hCov]
      constructor
      · rintro ⟨⟨hok, hc⟩, hrest⟩
        refine ⟨hok, fun d hd ↦ hd.elim (fun heq ↦ heq ▸ hc) (hrest d)⟩
      · rintro ⟨hok, hall⟩
        exact ⟨⟨hok, hall c (Or.inl rfl)⟩, fun d hd ↦ hall d (Or.inr hd)⟩
    · have hU_le : rU.2 ≤ 2 * all.length * n := accumulateOverlapUnion_steps_le c all
      have hC_eq : rCov.2 = n := hasUncoveredCoord_steps c rU.1
      have hih := ih.2
      nlinarith

/-- Step-counted NOC recognition algorithm on characteristic vectors in `{0, 1}^n`:
first checks `L.length ≤ n * (n + 1) / 2` in at most `min L.length (n * (n + 1) / 2) + 1` steps,
returning `false` immediately if exceeded, and otherwise tests `IsNOCIn` for every `c ∈ L` by
single-pass characteristic-vector overlap scans. -/
def recognizeNOC {n : ℕ} (L : List (Fin n → Bool)) : Bool × ℕ :=
  let rLen := checkLengthLe L (n * (n + 1) / 2)
  if rLen.1 then
    checkAllNOCLoop L L true rLen.2
  else
    (false, rLen.2)

/-- Exact correctness of `recognizeNOC` for any duplicate-free characteristic-vector list `L`. -/
theorem recognizeNOC_eq_true_iff {n : ℕ} {L : List (Fin n → Bool)} (hNodup : L.Nodup) :
    (recognizeNOC L).1 = true ↔ HasNOCProperty (familyOfCharVecList L) := by
  simp only [recognizeNOC]
  by_cases hLen : (checkLengthLe L (n * (n + 1) / 2)).1 = true
  · simp only [hLen, ↓reduceIte]
    have h := (checkAllNOCLoop_spec L L true (checkLengthLe L (n * (n + 1) / 2)).2).1
    rw [h]
    simp only [true_and, hasNOCProperty_iff, mem_familyOfCharVecList]
    constructor
    · rintro hall C ⟨v, hv, rfl⟩
      exact hall v hv
    · intro hall v hv
      exact hall (charVecToFinset v) ⟨v, hv, rfl⟩
  · have hf : (checkLengthLe L (n * (n + 1) / 2)).1 = false := Bool.eq_false_iff.mpr hLen
    simp only [hf, Bool.false_eq_true, ↓reduceIte, false_iff]
    intro hnoc
    have hcard : (familyOfCharVecList L).card ≤ n * (n + 1) / 2 := by
      simpa using card_le_of_hasNOCProperty hnoc
    rw [card_familyOfCharVecList_of_nodup hNodup] at hcard
    exact hLen ((checkLengthLe_fst_eq_true_iff L (n * (n + 1) / 2)).mpr hcard)

/-- Exact `O(min (m ^ 2 * n) (n ^ 5))` step bound for `recognizeNOC` on every nonempty family over
a nonempty ground set `Fin n` (without assuming the NOC property holds). -/
theorem recognizeNOC_steps_le {n : ℕ} (hn : 1 ≤ n) {L : List (Fin n → Bool)}
    (hL : 1 ≤ L.length) :
    (recognizeNOC L).2 ≤ 5 * min (L.length ^ 2 * n) (n ^ 5) := by
  simp only [recognizeNOC]
  set m := L.length
  set B := n * (n + 1) / 2
  have hB_le : B ≤ n ^ 2 := by
    have hmul : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    exact Nat.div_le_of_le_mul hmul
  have hsLen : (checkLengthLe L B).2 ≤ min m B + 1 := checkLengthLe_snd_le L B
  by_cases hLen : (checkLengthLe L B).1 = true
  · simp only [hLen, ↓reduceIte]
    have hm_le : m ≤ B := (checkLengthLe_fst_eq_true_iff L B).mp hLen
    have hloop := (checkAllNOCLoop_spec L L true (checkLengthLe L B).2).2
    have hmin_eq : min (m ^ 2 * n) (n ^ 5) = m ^ 2 * n := by
      apply min_eq_left
      have hm_sq : m ≤ n ^ 2 := hm_le.trans hB_le
      calc
        m ^ 2 * n ≤ (n ^ 2) ^ 2 * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hm_sq 2)
        _ = n ^ 5 := by ring
    rw [hmin_eq]
    have hlen_le : (checkLengthLe L B).2 ≤ m + 1 :=
      hsLen.trans (Nat.add_le_add_right (min_le_left m B) 1)
    have h1 : m ≤ m ^ 2 * n := by nlinarith
    have h2 : 1 ≤ m ^ 2 * n := by nlinarith
    have h3 : m * n ≤ m ^ 2 * n := by nlinarith
    calc
      (checkAllNOCLoop L L true (checkLengthLe L B).2).2
          ≤ (checkLengthLe L B).2 + m * (2 * m * n + n) := hloop
      _ ≤ (m + 1) + (2 * m ^ 2 * n + m * n) := by nlinarith
      _ ≤ 5 * (m ^ 2 * n) := by nlinarith
  · have hf : (checkLengthLe L B).1 = false := Bool.eq_false_iff.mpr hLen
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hm_gt : B < m := Nat.lt_of_not_ge (fun hle ↦
      hLen ((checkLengthLe_fst_eq_true_iff L B).mpr hle))
    have hs_le : (checkLengthLe L B).2 ≤ B + 1 :=
      hsLen.trans (Nat.add_le_add_right (min_le_right m B) 1)
    have h_le_m : B + 1 ≤ 5 * (m ^ 2 * n) := by
      have hm_ge : B + 1 ≤ m := hm_gt
      have : m ≤ m ^ 2 * n := by nlinarith
      omega
    have h_le_n : B + 1 ≤ 5 * n ^ 5 := by
      have hn2_le : n ^ 2 ≤ n ^ 5 := Nat.pow_le_pow_right hn (by decide)
      have h1_le : 1 ≤ n ^ 5 := one_le_pow₀ hn
      omega
    exact hs_le.trans (by
      rcases le_total (m ^ 2 * n) (n ^ 5) with hle | hle
      · rw [min_eq_left hle]; exact h_le_m
      · rw [min_eq_right hle]; exact h_le_n)

end RecognitionAlgorithm

/-! ### 3. Polynomial-time Hasse network construction -/

section HasseConstruction

/-- Tail-recursive single-pass loop for `scanSsubset`. -/
def scanSsubsetLoop {n : ℕ} (b a : Fin n → Bool) :
    List (Fin n) → Bool → Bool → ℕ → (Bool × Bool) × ℕ
  | [], allImp, someStrict, s => ((allImp, someStrict), s)
  | i :: rest, allImp, someStrict, s =>
    scanSsubsetLoop b a rest
      (allImp && (!b i || a i))
      (someStrict || (!b i && a i))
      (s + 1)

private lemma scanSsubsetLoop_spec {n : ℕ} (b a : Fin n → Bool) :
    ∀ (xs : List (Fin n)) (allImp someStrict : Bool) (s : ℕ),
      let r := scanSsubsetLoop b a xs allImp someStrict s
      (r.1.1 = true ↔ allImp = true ∧ ∀ i ∈ xs, b i = true → a i = true) ∧
      (r.1.2 = true ↔ someStrict = true ∨ ∃ i ∈ xs, b i = false ∧ a i = true) ∧
      r.2 = s + xs.length
  | [], allImp, someStrict, s => by simp [scanSsubsetLoop]
  | i :: rest, allImp, someStrict, s => by
    have ih := scanSsubsetLoop_spec b a rest
      (allImp && (!b i || a i))
      (someStrict || (!b i && a i))
      (s + 1)
    simp only [scanSsubsetLoop, List.mem_cons, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.1]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', forall_eq_or_imp, and_assoc]
      constructor
      · rintro ⟨hall, hbi, hrest⟩
        refine ⟨hall, fun hbt ↦ ?_, hrest⟩
        rcases hbi with hbf | hat
        · exact Bool.noConfusion (hbt.symm.trans hbf)
        · exact hat
      · rintro ⟨hall, hbi, hrest⟩
        refine ⟨hall, ?_, hrest⟩
        cases hb : b i
        · exact Or.inl rfl
        · exact Or.inr (hbi hb)
    · rw [ih.2.1]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', exists_eq_or_imp, or_assoc]
    · rw [ih.2.2]
      omega

/-- Single-scan strict-inclusion test `charVecToFinset b ⊂ charVecToFinset a` in `n` steps. -/
def scanSsubset {n : ℕ} (b a : Fin n → Bool) : Bool × ℕ :=
  let r := scanSsubsetLoop b a (List.finRange n) true false 0
  (r.1.1 && r.1.2, r.2)

/-- `scanSsubset b a` executes exactly `n` steps. -/
@[simp] theorem scanSsubset_steps {n : ℕ} (b a : Fin n → Bool) :
    (scanSsubset b a).2 = n := by
  have h := (scanSsubsetLoop_spec b a (List.finRange n) true false 0).2.2
  simpa [scanSsubset] using h

/-- `scanSsubset b a` returns `true` if and only if `charVecToFinset b ⊂ charVecToFinset a`. -/
theorem scanSsubset_eq_true_iff {n : ℕ} (b a : Fin n → Bool) :
    (scanSsubset b a).1 = true ↔ charVecToFinset b ⊂ charVecToFinset a := by
  have h := scanSsubsetLoop_spec b a (List.finRange n) true false 0
  simp only [scanSsubset, Bool.and_eq_true]
  rw [h.1, h.2.1]
  simp only [true_and, Bool.false_eq_true, false_or, List.mem_finRange, forall_true_left]
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨hsub, ⟨i, hbi, hai⟩⟩
    refine ⟨fun x hx ↦ mem_charVecToFinset.mpr (hsub x (mem_charVecToFinset.mp hx)), fun hEq ↦ ?_⟩
    have hi : i ∈ charVecToFinset b := hEq ▸ mem_charVecToFinset.mpr hai
    exact Bool.false_ne_true (hbi.symm.trans (mem_charVecToFinset.mp hi))
  · rintro ⟨hsub, hne⟩
    refine ⟨fun i hi ↦ mem_charVecToFinset.mp (hsub (mem_charVecToFinset.mpr hi)), ?_⟩
    have hnot : ¬ charVecToFinset a ⊆ charVecToFinset b :=
      fun hba ↦ hne (Finset.Subset.antisymm hsub hba)
    obtain ⟨i, hai, hbi⟩ := Finset.not_subset.mp hnot
    exact ⟨i, Bool.eq_false_iff.mpr (by simpa [mem_charVecToFinset] using hbi),
      mem_charVecToFinset.mp hai⟩

/-- Loop checking that no member of `L` lies strictly between `b` and `a`. -/
def scanNoBetweenLoop {n : ℕ} (a b : Fin n → Bool) :
    List (Fin n → Bool) → Bool → ℕ → Bool × ℕ
  | [], ok, s => (ok, s)
  | c :: rest, ok, s =>
    let r₁ := scanSsubset b c
    let r₂ := scanSsubset c a
    scanNoBetweenLoop a b rest (ok && !(r₁.1 && r₂.1)) (s + r₁.2 + r₂.2)

private lemma scanNoBetweenLoop_spec {n : ℕ} (a b : Fin n → Bool) :
    ∀ (L : List (Fin n → Bool)) (ok : Bool) (s : ℕ),
      let r := scanNoBetweenLoop a b L ok s
      (r.1 = true ↔ ok = true ∧
        ¬ ∃ c ∈ L, charVecToFinset b ⊂ charVecToFinset c ∧ charVecToFinset c ⊂ charVecToFinset a) ∧
      r.2 = s + 2 * L.length * n
  | [], ok, s => by simp [scanNoBetweenLoop]
  | c :: rest, ok, s => by
    simp only [scanNoBetweenLoop, List.mem_cons, List.length_cons, scanSsubset_steps]
    have ih := scanNoBetweenLoop_spec a b rest
      (ok && !((scanSsubset b c).1 && (scanSsubset c a).1)) (s + n + n)
    refine ⟨?_, ?_⟩
    · rw [ih.1]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        scanSsubset_eq_true_iff, not_exists, not_and]
      constructor
      · rintro ⟨⟨hok, hnotc⟩, hrest⟩
        refine ⟨hok, fun d hd hbd hda ↦ ?_⟩
        rcases hd with rfl | hd_rest
        · exact hnotc hbd hda
        · exact hrest d hd_rest hbd hda
      · rintro ⟨hok, hall⟩
        exact ⟨⟨hok, fun hbc hca ↦ hall c (Or.inl rfl) hbc hca⟩,
          fun d hd hbd hda ↦ hall d (Or.inr hd) hbd hda⟩
    · rw [ih.2]
      ring

/-- Tests `CoversIn (familyOfCharVecList L) (charVecToFinset a) (charVecToFinset b)` in
`(2 * L.length + 1) * n` elementary coordinate steps. -/
def scanCovers {n : ℕ} (a b : Fin n → Bool) (L : List (Fin n → Bool)) : Bool × ℕ :=
  let rSub := scanSsubset b a
  let rBet := scanNoBetweenLoop a b L true 0
  (rSub.1 && rBet.1, rSub.2 + rBet.2)

/-- `scanCovers a b L` executes exactly `(2 * L.length + 1) * n` steps. -/
@[simp] theorem scanCovers_steps {n : ℕ} (a b : Fin n → Bool) (L : List (Fin n → Bool)) :
    (scanCovers a b L).2 = (2 * L.length + 1) * n := by
  have h := (scanNoBetweenLoop_spec a b L true 0).2
  simp only [scanCovers, scanSsubset_steps, h, zero_add]
  ring

/-- `scanCovers a b L` returns `true` if and only if `charVecToFinset a` covers
`charVecToFinset b` in `familyOfCharVecList L`. -/
theorem scanCovers_eq_true_iff {n : ℕ} (a b : Fin n → Bool) (L : List (Fin n → Bool)) :
    (scanCovers a b L).1 = true ↔
      CoversIn (familyOfCharVecList L) (charVecToFinset a) (charVecToFinset b) := by
  have h := (scanNoBetweenLoop_spec a b L true 0).1
  simp only [scanCovers, Bool.and_eq_true, scanSsubset_eq_true_iff, coversIn_iff,
    mem_familyOfCharVecList]
  rw [h]
  simp only [true_and]
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor
  · rintro ⟨c, hc, hbc, hca⟩
    exact ⟨charVecToFinset c, ⟨c, hc, rfl⟩, hbc, hca⟩
  · rintro ⟨C, ⟨c, hc, rfl⟩, hbc, hca⟩
    exact ⟨c, hc, hbc, hca⟩

/-- Computes the Boolean adjacency matrix of the Hasse diagram of `L` together with its exact
elementary step count across all `L.length ^ 2` ordered pairs. -/
def constructHasseAdj {n : ℕ} (L : List (Fin n → Bool)) :
    (Fin L.length → Fin L.length → Bool) × ℕ :=
  (fun i j ↦ (scanCovers L[i] L[j] L).1,
    ∑ i : Fin L.length, ∑ j : Fin L.length, (scanCovers L[i] L[j] L).2)

/-- Correctness of `constructHasseAdj`. -/
theorem constructHasseAdj_fst_eq_true_iff {n : ℕ} (L : List (Fin n → Bool))
    (i j : Fin L.length) :
    (constructHasseAdj L).1 i j = true ↔
      CoversIn (familyOfCharVecList L) (charVecToFinset L[i]) (charVecToFinset L[j]) :=
  scanCovers_eq_true_iff L[i] L[j] L

/-- Polynomial step bound for `constructHasseAdj`: at most `3 * L.length ^ 3 * n` elementary steps
whenever `L` is nonempty. -/
theorem constructHasseAdj_steps_le {n : ℕ} {L : List (Fin n → Bool)} (hL : 1 ≤ L.length) :
    (constructHasseAdj L).2 ≤ 3 * L.length ^ 3 * n := by
  simp only [constructHasseAdj, scanCovers_steps, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have h1 : 2 * L.length + 1 ≤ 3 * L.length := by omega
  have h2 : (2 * L.length + 1) * n ≤ 3 * L.length * n := Nat.mul_le_mul_right n h1
  calc
    L.length * (L.length * ((2 * L.length + 1) * n))
        ≤ L.length * (L.length * (3 * L.length * n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = 3 * L.length ^ 3 * n := by ring

/-- On any duplicate-free NOC list `L` over `Fin n` (`n ≥ 1`), `constructHasseAdj L` executes at
most `3 * n ^ 7` elementary steps. -/
theorem constructHasseAdj_steps_le_pow_seven {n : ℕ} (hn : 1 ≤ n) {L : List (Fin n → Bool)}
    (hNodup : L.Nodup) (hL : 1 ≤ L.length) (hnoc : HasNOCProperty (familyOfCharVecList L)) :
    (constructHasseAdj L).2 ≤ 3 * n ^ 7 := by
  have hm_le : L.length ≤ n ^ 2 := by
    have hcard : (familyOfCharVecList L).card ≤ n * (n + 1) / 2 := by
      simpa using card_le_of_hasNOCProperty hnoc
    rw [card_familyOfCharVecList_of_nodup hNodup] at hcard
    have hmul : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    exact hcard.trans (Nat.div_le_of_le_mul hmul)
  have h1 := constructHasseAdj_steps_le hL
  have h2 : L.length ^ 3 ≤ (n ^ 2) ^ 3 := Nat.pow_le_pow_left hm_le 3
  calc
    (constructHasseAdj L).2 ≤ 3 * L.length ^ 3 * n := h1
    _ ≤ 3 * (n ^ 2) ^ 3 * n := by nlinarith
    _ = 3 * n ^ 7 := by ring

/-- Bijection between indices `Fin L.length` and clusters in `familyOfCharVecList L`. -/
noncomputable def vertexEquivHasse {n : ℕ} (L : List (Fin n → Bool)) (hNodup : L.Nodup) :
    Fin L.length ≃ {C : Finset (Fin n) // C ∈ familyOfCharVecList L} :=
  Equiv.ofBijective
    (fun i : Fin L.length ↦
      ⟨charVecToFinset L[i], mem_familyOfCharVecList.mpr ⟨L[i], List.getElem_mem i.isLt, rfl⟩⟩)
    ⟨fun i j h ↦ by
        have hv : L[i] = L[j] := charVecToFinset_injective (congrArg Subtype.val h)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hv),
      fun ⟨C, hC⟩ ↦ by
        obtain ⟨v, hvL, rfl⟩ := mem_familyOfCharVecList.mp hC
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvL
        exact ⟨⟨k, hk⟩, rfl⟩⟩

/-- The digraph on `Fin L.length` defined by the Boolean adjacency matrix `(constructHasseAdj L).1`.
-/
def constructedDigraph {n : ℕ} (L : List (Fin n → Bool)) : Digraph (Fin L.length) where
  Adj i j := (constructHasseAdj L).1 i j = true

/-- Digraph isomorphism between `constructedDigraph L` and `hasseDigraph (familyOfCharVecList L)`.
-/
noncomputable def constructedDigraphIsoHasse {n : ℕ} (L : List (Fin n → Bool)) (hNodup : L.Nodup) :
    (constructedDigraph L).Iso (hasseDigraph (familyOfCharVecList L)) where
  toEquiv := vertexEquivHasse L hNodup
  map_rel_iff' := fun {i j} ↦ by
    change CoversIn (familyOfCharVecList L) (charVecToFinset L[i]) (charVecToFinset L[j]) ↔
      (constructHasseAdj L).1 i j = true
    exact (constructHasseAdj_fst_eq_true_iff L i j).symm

/-- The explicit finite phylogenetic network on `V := Fin L.length` constructed by
`constructHasseAdj L` for a duplicate-free characteristic-vector list `L` representing a clustering
system on `Fin n`. -/
noncomputable def constructedHasseNetwork {n : ℕ} (L : List (Fin n → Bool)) (hNodup : L.Nodup)
    (hℭ : IsClusteringSystem (familyOfCharVecList L)) : PhylogeneticNetwork (Fin n) where
  V := Fin L.length
  digraph := constructedDigraph L
  isAcyclic := (constructedDigraphIsoHasse L hNodup).isAcyclic_iff.mpr
    (isAcyclic_hasseDigraph (familyOfCharVecList L))
  existsUnique_root := by
    let φ := constructedDigraphIsoHasse L hNodup
    obtain ⟨ρ, hρ_src, hρ_uniq⟩ := (hasseNetwork hℭ).existsUnique_root
    refine ⟨φ.symm ρ, (Digraph.Iso.isSource_iff φ.symm).mpr hρ_src, fun v hv ↦ ?_⟩
    have hφv : (hasseDigraph (familyOfCharVecList L)).IsSource (φ v) :=
      (Digraph.Iso.isSource_iff φ).mpr hv
    have heq : φ v = ρ := hρ_uniq (φ v) hφv
    simp [← heq]
  leaf := ⟨fun x ↦ (vertexEquivHasse L hNodup).symm ⟨{x}, hℭ.singleton_mem x⟩, fun x y h ↦ by
    have h1 := (vertexEquivHasse L hNodup).symm.injective h
    exact Finset.singleton_injective (congrArg Subtype.val h1)⟩
  range_leaf := by
    let φ := constructedDigraphIsoHasse L hNodup
    ext v
    rw [Digraph.mem_leafSet_iff, ← Digraph.Iso.isSink_iff φ, ← Digraph.mem_leafSet_iff,
      ← (hasseNetwork hℭ).range_leaf]
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (φ.apply_symm_apply ⟨{x}, hℭ.singleton_mem x⟩).symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have hx' : (⟨{x}, hℭ.singleton_mem x⟩ : {C : Finset (Fin n) // C ∈ familyOfCharVecList L}) =
          φ v := hx
      change φ.symm ⟨{x}, hℭ.singleton_mem x⟩ = v
      rw [hx']
      exact φ.symm_apply_apply v

/-- The network constructed by `constructHasseAdj` is isomorphic to `hasseNetwork hℭ`. -/
noncomputable def constructedHasseNetworkIsoHasse {n : ℕ} (L : List (Fin n → Bool))
    (hNodup : L.Nodup) (hℭ : IsClusteringSystem (familyOfCharVecList L)) :
    (constructedHasseNetwork L hNodup hℭ).Iso (hasseNetwork hℭ) where
  toRelIso := constructedDigraphIsoHasse L hNodup
  map_leaf x := (vertexEquivHasse L hNodup).apply_symm_apply ⟨{x}, hℭ.singleton_mem x⟩

/-- `constructedHasseNetwork` realizes `familyOfCharVecList L`. -/
@[simp] theorem clusteringSystem_constructedHasseNetwork {n : ℕ} (L : List (Fin n → Bool))
    (hNodup : L.Nodup) (hℭ : IsClusteringSystem (familyOfCharVecList L)) :
    (constructedHasseNetwork L hNodup hℭ).clusteringSystem = familyOfCharVecList L := by
  rw [← (constructedHasseNetworkIsoHasse L hNodup hℭ).clusteringSystem_eq,
    clusteringSystem_hasseNetwork]

/-- Combined recognition and construction theorem: given a duplicate-free characteristic-vector
list `L` representing a clustering system `ℭ` on `Fin n`:
1. `recognizeNOC L` decides both `HasNOCProperty ℭ` and normal-network realizability of `ℭ` in at
   most `5 * min (L.length ^ 2 * n) (n ^ 5)` elementary steps.
2. Whenever `recognizeNOC L` accepts, `constructHasseAdj L` builds the adjacency table of the
   normal realization `constructedHasseNetwork L hNodup hℭ` in at most `3 * L.length ^ 3 * n`
   (and at most `3 * n ^ 7`) elementary steps. -/
theorem recognize_and_construct_normal_network {n : ℕ} {L : List (Fin n → Bool)}
    (hNodup : L.Nodup) (hℭ : IsClusteringSystem (familyOfCharVecList L)) :
    ((recognizeNOC L).1 = true ↔ HasNOCProperty (familyOfCharVecList L)) ∧
      ((recognizeNOC L).1 = true ↔
        ∃ N : PhylogeneticNetwork (Fin n),
          N.IsNormal ∧ N.clusteringSystem = familyOfCharVecList L) ∧
      (recognizeNOC L).2 ≤ 5 * min (L.length ^ 2 * n) (n ^ 5) ∧
      ((recognizeNOC L).1 = true →
        (constructedHasseNetwork L hNodup hℭ).IsNormal ∧
          (constructedHasseNetwork L hNodup hℭ).clusteringSystem = familyOfCharVecList L ∧
          (constructHasseAdj L).2 ≤ 3 * L.length ^ 3 * n ∧
          (constructHasseAdj L).2 ≤ 3 * n ^ 7) := by
  have hn : 1 ≤ n := by
    obtain ⟨x⟩ := hℭ.nonempty_ground
    exact Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 x)
  have hL : 1 ≤ L.length := by
    rw [← card_familyOfCharVecList_of_nodup hNodup]
    exact hℭ.isSetSystem.card_pos
  refine ⟨recognizeNOC_eq_true_iff hNodup,
    (recognizeNOC_eq_true_iff hNodup).trans (hasNOCProperty_iff_exists_isNormal_realizes hℭ),
    recognizeNOC_steps_le hn hL, fun hacc ↦ ?_⟩
  have hnoc : HasNOCProperty (familyOfCharVecList L) :=
    (recognizeNOC_eq_true_iff hNodup).mp hacc
  have hnorm : (constructedHasseNetwork L hNodup hℭ).IsNormal :=
    (constructedHasseNetworkIsoHasse L hNodup hℭ).isNormal_iff.mp
      (isNormal_hasseNetwork_of_hasNOCProperty hℭ hnoc)
  exact ⟨hnorm, clusteringSystem_constructedHasseNetwork L hNodup hℭ,
    constructHasseAdj_steps_le hL,
    constructHasseAdj_steps_le_pow_seven hn hNodup hL hnoc⟩

end HasseConstruction

/-! ### 4. General decidability and concrete benchmarks -/

section DecidabilityAndBenchmarks

variable {X : Type*} [DecidableEq X]

/-- Computable Boolean decision procedure for the NOC property of a finite set family `ℭ`. -/
def decideHasNOCProperty (ℭ : Finset (Finset X)) : Bool :=
  decide (∀ C ∈ ℭ, ¬ C ⊆ (ℭ.filter (fun D ↦ (∃ x ∈ D, x ∈ C) ∧ ¬ D ⊆ C ∧ ¬ C ⊆ D)).biUnion id)

/-- Definitional unfolding of `decideHasNOCProperty`. -/
lemma decideHasNOCProperty_def (ℭ : Finset (Finset X)) :
    decideHasNOCProperty ℭ =
      decide (∀ C ∈ ℭ,
        ¬ C ⊆ (ℭ.filter (fun D ↦ (∃ x ∈ D, x ∈ C) ∧ ¬ D ⊆ C ∧ ¬ C ⊆ D)).biUnion id) :=
  rfl

/-- Correctness of `decideHasNOCProperty`: it returns `true` if and only if `ℭ` has the NOC
property. -/
theorem decideHasNOCProperty_eq_true_iff {ℭ : Finset (Finset X)} :
    decideHasNOCProperty ℭ = true ↔ HasNOCProperty ℭ := by
  rw [decideHasNOCProperty_def, decide_eq_true_iff, hasNOCProperty_iff]
  refine forall₂_congr fun C _ ↦ ?_
  rw [isNOCIn_iff]
  apply not_congr
  have hU : (ℭ.filter (fun D ↦ (∃ x ∈ D, x ∈ C) ∧ ¬ D ⊆ C ∧ ¬ C ⊆ D)).biUnion id =
      overlapUnion ℭ C := by
    ext x
    rw [Finset.mem_biUnion, mem_overlapUnion]
    simp only [Finset.mem_filter, id_eq, overlaps_iff, and_assoc]
  rw [hU]

/-- Decidability instance for `HasNOCProperty` via `decideHasNOCProperty`. -/
instance instDecidableHasNOCProperty (ℭ : Finset (Finset X)) :
    Decidable (HasNOCProperty ℭ) :=
  decidable_of_iff (decideHasNOCProperty ℭ = true) decideHasNOCProperty_eq_true_iff

/-- The extremal NOC clustering system on `Fin 3` is recognized as normal-realizable by
`decideHasNOCProperty`. -/
theorem decideHasNOCProperty_extremalNOCSystem_three :
    decideHasNOCProperty (extremalNOCSystem 3) = true :=
  decideHasNOCProperty_eq_true_iff.mpr (hasNOCProperty_extremalNOCSystem 3)

/-- On `Fin 3`, the clustering system containing all `2`-element pairs and all singletons fails the
NOC property (`decideHasNOCProperty` returns `false`), hence admits no normal or tree-child
realization. -/
theorem not_exists_isTreeChild_realizes_trianglePairs :
    let ℭ : Finset (Finset (Fin 3)) :=
      {Finset.univ, {0, 1}, {1, 2}, {0, 2}, {0}, {1}, {2}}
    decideHasNOCProperty ℭ = false ∧
      ¬ ∃ N : PhylogeneticNetwork (Fin 3), N.IsTreeChild ∧ N.clusteringSystem = ℭ := by
  let ℭ : Finset (Finset (Fin 3)) :=
    {Finset.univ, {0, 1}, {1, 2}, {0, 2}, {0}, {1}, {2}}
  have hdec : decideHasNOCProperty ℭ = false := by decide
  have hnot_noc : ¬ HasNOCProperty ℭ := by
    rw [← decideHasNOCProperty_eq_true_iff, hdec]
    decide
  have hℭ : IsClusteringSystem ℭ := by
    refine ⟨by simp [ℭ], ?_, fun x ↦ ?_⟩
    · intro h0
      simp only [ℭ, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with h | h | h | h | h | h | h <;> exact absurd h (by decide)
    · fin_cases x <;> simp [ℭ]
  refine ⟨hdec, fun h ↦ hnot_noc ((hasNOCProperty_iff_exists_isTreeChild_realizes hℭ).mpr h)⟩

/-- Concrete evaluation of `recognizeNOC` on the `7`-cluster triangle-pairs family over `Fin 3`:
triggers the early cardinality cutoff `7 > 3 * 4 / 2 = 6` in `7` steps without scanning pairs. -/
theorem recognizeNOC_trianglePairs_cutoff :
    let L : List (Fin 3 → Bool) :=
      [finsetToCharVec Finset.univ, finsetToCharVec {0, 1}, finsetToCharVec {1, 2},
        finsetToCharVec {0, 2}, finsetToCharVec {0}, finsetToCharVec {1}, finsetToCharVec {2}]
    (recognizeNOC L).1 = false ∧ (recognizeNOC L).2 = 7 := by
  decide

end DecidabilityAndBenchmarks

end PhylogeneticNetwork

end Papers.arxiv_2609_13336
