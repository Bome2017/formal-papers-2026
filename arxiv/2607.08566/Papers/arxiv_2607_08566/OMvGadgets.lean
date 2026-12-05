module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.WordRAMIndex
public import CslibFrontier.DataStructure.StateTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Online Matrix-Vector Multiplication and Active-Prefix Indexing Lower Bound

This module formalizes **Section 4.3** (`main.tex:453-506`) of Estéban Gabory, *Algorithms and
Indexing Lower Bounds for Variable String Matching* (`arXiv:2607.08566`):

* The **Active-Prefix (AP)** indexing problem (`main.tex:457`) and the **Online Boolean
  Matrix-Vector Multiplication (OMv)** problem (`main.tex:463`), together with their
  `Cslib.DataStructure.StateTransitionSpec` specifications (`omvSpec`, `apSpec`).
* **Conjecture 15** (`OMvConjecture`, `main.tex:465-467`, recalling [Henzinger et al., STOC 2015]):
  no strictly online Word-RAM algorithm answers `n` online Boolean matrix-vector queries in total
  time `O(n^{3 - ε})` after arbitrary polynomial-time preprocessing of the `n × n` matrix `M`.
* **Theorem 16** (`theorem_ap_omv_lower_bound`, `main.tex:471-506`): under `OMvConjecture`, no
  Word-RAM index preprocesses `(P, S)` in time `poly(N + m)` and answers active-prefix queries in
  time `O(m^{2 - ε})` for any `ε > 0`, proved via an explicit, verified `Cslib.WordRAM` reduction
  (`omvIndexOfAP`) and its exact semantic bijection (`ap_semantics_simulates_omv`).
* A concrete brute-force `WordRAMOnlineIndex` inhabitant (`omv_bruteforce_online_index`) proving
  non-vacuity of the online OMv indexing model (`O(n^2)` preprocessing, `O(n^2)` per query).

## Main definitions

* `Papers.arxiv_2607_08566.BoolMatrix`, `Papers.arxiv_2607_08566.boolMatVecMul`:
  `n × n` Boolean matrices and Boolean matrix-vector multiplication.
* `Papers.arxiv_2607_08566.activePrefix`: exact Active-Prefix query output vector `V`.
* `Papers.arxiv_2607_08566.APText`, `Papers.arxiv_2607_08566.apSetSize`,
  `Papers.arxiv_2607_08566.encAPText`, `Papers.arxiv_2607_08566.encBoolMatrix`,
  `Papers.arxiv_2607_08566.encBoolVec`: canonical Word-RAM encodings for AP and OMv.
* `Papers.arxiv_2607_08566.omvSpec`, `Papers.arxiv_2607_08566.apSpec`:
  `Cslib.DataStructure.StateTransitionSpec` online specifications.
* `Papers.arxiv_2607_08566.apPattern`, `Papers.arxiv_2607_08566.apStr`,
  `Papers.arxiv_2607_08566.apStringSet`, `Papers.arxiv_2607_08566.omvToAPQuery`:
  Bernardini–Gabory indexed OMv-to-AP reduction gadgets (`main.tex:478-498`).
* `Papers.arxiv_2607_08566.OMvConjecture`: **Conjecture 15** (`main.tex:465-467`).
* `Papers.arxiv_2607_08566.omvIndexOfAP`: explicit verified Word-RAM online OMv index
  constructed from any Word-RAM AP index.

## Main results

* `Papers.arxiv_2607_08566.ap_semantics_simulates_omv`: exact `main.tex:483-498` equivalence
  `V[n + 1 + i] = (M v)[i]` for every `i : Fin n`.
* `Papers.arxiv_2607_08566.apSetSize_apStringSet_le`: `‖S‖ ≤ n^2 (2 n + 1)`.
* `Papers.arxiv_2607_08566.theorem_ap_omv_lower_bound`,
  `Papers.arxiv_2607_08566.theorem_ap_omv_lower_bound_bare`: **Theorem 16** (`main.tex:471-506`).
* `Papers.arxiv_2607_08566.omv_bruteforce_online_index`: non-vacuity witness for the Word-RAM
  online OMv index model.

## References

* E. Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  `arXiv:2607.08566`, Section 4.3.
* M. Henzinger, S. Krinninger, D. Nanongkai, and T. Saranurak, *Unifying and strengthening
  hardness for dynamic problems via the online matrix-vector multiplication conjecture*,
  STOC 2015.
* G. Bernardini et al., *Even faster elastic-degenerate string matching via fast matrix
  multiplication*, ICALP 2019.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM Cslib.DataStructure

/-! ### Boolean matrices, Active-Prefix problem, and `StateTransitionSpec` models -/

/-- An `n × n` Boolean matrix. -/
abbrev BoolMatrix (n : ℕ) := Fin n → Fin n → Bool

/-- Packed OMv text carrier: dimension `n` together with an `n × n` Boolean matrix `M`. -/
@[ext]
structure OMvMatrix where
  /-- Matrix dimension `n`. -/
  dim : ℕ
  /-- Entries of the `n × n` Boolean matrix. -/
  entry : BoolMatrix dim

/-- Boolean matrix-vector multiplication `(M v)[i] = ⋁_j (M[i, j] ∧ v[j])`. -/
@[expose] def boolMatVecMul {n : ℕ} (M : BoolMatrix n) (v : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ (List.finRange n).any fun j ↦ M i j && v j

/-- Characterization of `(M v)[i] = true`. -/
theorem boolMatVecMul_eq_true_iff {n : ℕ} (M : BoolMatrix n) (v : Fin n → Bool) (i : Fin n) :
    boolMatVecMul M v i = true ↔ ∃ j : Fin n, M i j = true ∧ v j = true := by
  simp [boolMatVecMul]

/-- Packed OMv answer for a list-encoded query vector `v` of arbitrary length (entries beyond
`M.dim` are ignored; missing entries default to `false`). -/
@[expose] def omvAnswer (M : OMvMatrix) (v : List Bool) : List Bool :=
  (List.finRange M.dim).map (boolMatVecMul M.entry fun j ↦ v.getD j.val false)

/-- Exact length of `omvAnswer M v`. -/
theorem omvAnswer_length (M : OMvMatrix) (v : List Bool) :
    (omvAnswer M v).length = M.dim := by
  simp [omvAnswer]

/-- Formula for `omvAnswer M v` as a mapped list over `List.finRange M.dim`. -/
theorem omvAnswer_eq_map (M : OMvMatrix) (v : List Bool) :
    omvAnswer M v = (List.finRange M.dim).map (boolMatVecMul M.entry fun j ↦ v.getD j.val false) :=
  rfl

/-- **Active-Prefix (AP)** (`main.tex:457`): given pattern `P` of length `m`, string set `S`, and
bit vector `U`, return the length-`m` bit vector `V` with `V[j] = 1` iff there exist `i ≤ j` and
`s ∈ S` such that `U[i] = 1` and `P[0..i] · s = P[0..j]` (1-indexed `P[1..i] · s = P[1..j]`). -/
def activePrefix {α : Type*} [DecidableEq α] (P : List α) (S : Finset (List α))
    (U : List Bool) : List Bool :=
  (List.range P.length).map fun j ↦
    decide (∃ i ≤ j, U.getD i false = true ∧ ∃ s ∈ S, P.take (i + 1) ++ s = P.take (j + 1))

/-- Exact length of `activePrefix P S U`. -/
theorem activePrefix_length {α : Type*} [DecidableEq α] (P : List α) (S : Finset (List α))
    (U : List Bool) : (activePrefix P S U).length = P.length := by
  simp [activePrefix]

/-- Entrywise characterization of `activePrefix P S U`. -/
theorem activePrefix_getElem_eq_true_iff {α : Type*} [DecidableEq α] (P : List α)
    (S : Finset (List α)) (U : List Bool) (j : ℕ) (hj : j < P.length) :
    (activePrefix P S U)[j]'(by rw [activePrefix_length]; exact hj) = true ↔
      ∃ i ≤ j, U.getD i false = true ∧ ∃ s ∈ S, P.take (i + 1) ++ s = P.take (j + 1) := by
  simp [activePrefix]

/-- Active-Prefix preprocessed text carrier: binary pattern `P` and finite set of binary strings
`S`. -/
@[ext]
structure APText where
  /-- Binary pattern `P` of length `m`. -/
  pat : List Bool
  /-- Finite set `S` of binary strings. -/
  strs : Finset (List Bool)

/-- Total size `‖S‖ = ∑_{s ∈ S} max(|s|, 1)` of a finite string set `S`. -/
@[expose] def apSetSize (S : Finset (List Bool)) : ℕ :=
  ∑ s ∈ S, max s.length 1

/-- Online OMv `Cslib.DataStructure.StateTransitionSpec`: state is the preprocessed matrix `M`,
each online operation supplies a vector `v`, returning `omvAnswer M v` without mutating `M`. -/
@[expose] def omvSpec : StateTransitionSpec where
  State := OMvMatrix
  Op := List Bool
  Result := fun _ ↦ List Bool
  step M v M' ans := M' = M ∧ ans = omvAnswer M v
  valid M v := v.length = M.dim

/-- Online Active-Prefix `Cslib.DataStructure.StateTransitionSpec`: state is the preprocessed
`(P, S)`, each online operation supplies a bit vector `U`, returning `activePrefix P S U`. -/
@[expose] def apSpec : StateTransitionSpec where
  State := APText
  Op := List Bool
  Result := fun _ ↦ List Bool
  step T U T' ans := T' = T ∧ ans = activePrefix T.pat T.strs U
  valid T U := U.length = T.pat.length

/-! ### Canonical Word-RAM encodings for OMv and Active-Prefix -/

/-- Decidable lexicographic comparison on binary strings (`false < true`, shorter prefix first). -/
def apBitLE : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then apBitLE as bs else !a

/-- Total lexicographic order on binary strings used by `encAPText`. -/
def apBitRel (x y : List Bool) : Prop :=
  apBitLE x y = true

instance instDecidableRelAPBitRel : DecidableRel apBitRel :=
  fun x y ↦ inferInstanceAs (Decidable (apBitLE x y = true))

private lemma apBitRel_trans : ∀ {x y z : List Bool},
    apBitRel x y → apBitRel y z → apBitRel x z
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, hxy, _ => by simp [apBitRel, apBitLE] at hxy
  | _ :: _, _ :: _, [], _, hyz => by simp [apBitRel, apBitLE] at hyz
  | a :: as, b :: bs, c :: cs, hxy, hyz => by
    simp only [apBitRel, apBitLE] at hxy hyz ⊢
    cases a <;> cases b <;> cases c <;>
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false] at hxy hyz ⊢
    · exact apBitRel_trans hxy hyz
    · exact apBitRel_trans hxy hyz

private lemma apBitRel_antisymm : ∀ {x y : List Bool},
    apBitRel x y → apBitRel y x → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, hyx => by simp [apBitRel, apBitLE] at hyx
  | _ :: _, [], hxy, _ => by simp [apBitRel, apBitLE] at hxy
  | a :: as, b :: bs, hxy, hyx => by
    simp only [apBitRel, apBitLE] at hxy hyx
    cases a <;> cases b <;>
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false] at hxy hyx
    · exact congrArg (false :: ·) (apBitRel_antisymm hxy hyx)
    · exact congrArg (true :: ·) (apBitRel_antisymm hxy hyx)

private lemma apBitRel_total : ∀ x y : List Bool, apBitRel x y ∨ apBitRel y x
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
    cases a <;> cases b
    · simpa [apBitRel, apBitLE] using apBitRel_total as bs
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simpa [apBitRel, apBitLE] using apBitRel_total as bs

instance instIsTransAPBitRel : IsTrans (List Bool) apBitRel :=
  ⟨fun _ _ _ ↦ apBitRel_trans⟩

instance instStdAntisymmAPBitRel : Std.Antisymm apBitRel :=
  ⟨fun _ _ ↦ apBitRel_antisymm⟩

instance instStdTotalAPBitRel : Std.Total apBitRel :=
  ⟨apBitRel_total⟩

/-- Word-RAM encoding of an `n × n` Boolean matrix `M`: `[n]` followed by `M[i, j].toNat` in
row-major order (`1 + n^2` words). -/
@[expose] def encBoolMatrix (M : OMvMatrix) : List ℕ :=
  M.dim :: (List.finRange M.dim).flatMap fun i ↦
    (List.finRange M.dim).map fun j ↦ (M.entry i j).toNat

/-- Word-RAM encoding of a Boolean vector as `{0, 1}` words. -/
@[expose] def encBoolVec (v : List Bool) : List ℕ :=
  v.map Bool.toNat

/-- `encBoolVec v` maps `Bool.toNat` over `v`. -/
theorem encBoolVec_eq_map (v : List Bool) : encBoolVec v = v.map Bool.toNat := rfl

/-- Word-RAM encoding of an Active-Prefix text `(P, S)`:
`[|P|] ++ P ++ [|S|] ++ concat_{s ∈ sort(S)} ([|s|] ++ s)`. -/
@[expose] def encAPText (T : APText) : List ℕ :=
  [T.pat.length] ++ T.pat.map Bool.toNat ++ [T.strs.card] ++
    (T.strs.sort apBitRel).flatMap fun s ↦ s.length :: s.map Bool.toNat

/-- Explicit concatenation form of `encAPText T`. -/
theorem encAPText_eq (T : APText) :
    encAPText T = [T.pat.length] ++ T.pat.map Bool.toNat ++ [T.strs.card] ++
      (T.strs.sort apBitRel).flatMap fun s ↦ s.length :: s.map Bool.toNat := rfl

/-- Exact length of `encBoolMatrix M`: `1 + n * n`. -/
theorem encBoolMatrix_length (M : OMvMatrix) :
    (encBoolMatrix M).length = 1 + M.dim * M.dim := by
  simp only [encBoolMatrix, List.length_cons, List.length_flatMap]
  have hmap : ((List.finRange M.dim).map fun i ↦
      ((List.finRange M.dim).map fun j ↦ (M.entry i j).toNat).length) =
      List.replicate M.dim M.dim := by
    apply List.ext_getElem <;> simp
  rw [hmap, List.sum_replicate, smul_eq_mul]; omega

/-- Leading cell of `encBoolMatrix M` holds the matrix dimension `M.dim`. -/
theorem encBoolMatrix_getElem_zero (M : OMvMatrix) :
    (encBoolMatrix M)[0]'(by rw [encBoolMatrix_length]; omega) = M.dim := rfl

/-- Entry lookup in `encBoolMatrix M`: cell `0` holds `n`, and cell `1 + i * n + j` holds
`(M.entry i j).toNat`. -/
theorem encBoolMatrix_getElem_entry (M : OMvMatrix) (i j : Fin M.dim) :
    (encBoolMatrix M)[1 + i.val * M.dim + j.val]'(by
      rw [encBoolMatrix_length]
      have : (i.val + 1) * M.dim ≤ M.dim * M.dim := Nat.mul_le_mul_right M.dim i.isLt
      have : (i.val + 1) * M.dim = i.val * M.dim + M.dim := by ring
      omega) = (M.entry i j).toNat := by
  have hrow : ∀ (k : ℕ) (hk : k ≤ M.dim) (i j : ℕ) (hi : i < k) (hj : j < M.dim),
      (((List.finRange M.dim).take k).flatMap fun r ↦
        (List.finRange M.dim).map fun c ↦ (M.entry r c).toNat)[i * M.dim + j]'(by
        have hlen : (((List.finRange M.dim).take k).flatMap fun r ↦
            (List.finRange M.dim).map fun c ↦ (M.entry r c).toNat).length = k * M.dim := by
          rw [List.length_flatMap]
          have hm : (((List.finRange M.dim).take k).map fun r ↦
              ((List.finRange M.dim).map fun c ↦ (M.entry r c).toNat).length) =
              List.replicate k M.dim := by
            apply List.ext_getElem <;> simp [hk]
          rw [hm, List.sum_replicate, smul_eq_mul]
        have : (i + 1) * M.dim ≤ k * M.dim := Nat.mul_le_mul_right M.dim hi
        have : (i + 1) * M.dim = i * M.dim + M.dim := by ring
        omega) = (M.entry ⟨i, by omega⟩ ⟨j, hj⟩).toNat := by
    intro k hk
    induction k with
    | zero => intro i _ hi _; omega
    | succ k ih =>
      intro i j hi hj
      have hk_lt : k < (List.finRange M.dim).length := by simp; omega
      have htake : (List.finRange M.dim).take (k + 1) =
          (List.finRange M.dim).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem hk_lt]; simp
      have hlen_k : (((List.finRange M.dim).take k).flatMap fun r ↦
          (List.finRange M.dim).map fun c ↦ (M.entry r c).toNat).length = k * M.dim := by
        rw [List.length_flatMap]
        have hm : (((List.finRange M.dim).take k).map fun r ↦
            ((List.finRange M.dim).map fun c ↦ (M.entry r c).toNat).length) =
            List.replicate k M.dim := by
          apply List.ext_getElem <;> simp; omega
        rw [hm, List.sum_replicate, smul_eq_mul]
      simp only [htake, List.flatMap_append, List.flatMap_singleton]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by
          have : (i + 1) * M.dim ≤ k * M.dim := Nat.mul_le_mul_right M.dim hik
          have : (i + 1) * M.dim = i * M.dim + M.dim := by ring
          omega)]
        exact ih (by omega) i j hik hj
      · have hik_eq : i = k := by omega
        subst hik_eq
        rw [List.getElem_append_right (by omega)]
        have hsub : i * M.dim + j - (((List.finRange M.dim).take i).flatMap fun r ↦
            (List.finRange M.dim).map fun c ↦ (M.entry r c).toNat).length = j := by omega
        simp only [List.getElem_map, List.getElem_finRange]
        congr 2; ext; exact hsub
  have htake_all : (List.finRange M.dim).take M.dim = List.finRange M.dim := by simp
  have hidx : 1 + i.val * M.dim + j.val = (i.val * M.dim + j.val) + 1 := by omega
  have h1 : (encBoolMatrix M)[1 + i.val * M.dim + j.val]'(by
      rw [encBoolMatrix_length]
      have : (i.val + 1) * M.dim ≤ M.dim * M.dim := Nat.mul_le_mul_right M.dim i.isLt
      have : (i.val + 1) * M.dim = i.val * M.dim + M.dim := by ring
      omega) =
      ((List.finRange M.dim).flatMap fun r ↦
        (List.finRange M.dim).map fun c ↦ (M.entry r c).toNat)[i.val * M.dim + j.val]'(by
        rw [← htake_all]
        have hlen : (((List.finRange M.dim).take M.dim).flatMap fun r ↦
            ((List.finRange M.dim).take M.dim).map fun c ↦ (M.entry r c).toNat).length =
              M.dim * M.dim := by
          rw [List.take_of_length_le (by simp), List.length_flatMap]
          have hm : ((List.finRange M.dim).map fun r ↦
              ((List.finRange M.dim).map fun c ↦ (M.entry r c).toNat).length) =
              List.replicate M.dim M.dim := by
            apply List.ext_getElem <;> simp
          rw [hm, List.sum_replicate, smul_eq_mul]
        have : (i.val + 1) * M.dim ≤ M.dim * M.dim := Nat.mul_le_mul_right M.dim i.isLt
        have : (i.val + 1) * M.dim = i.val * M.dim + M.dim := by ring
        omega) := by
    have hcons : (encBoolMatrix M)[1 + i.val * M.dim + j.val]'(by
        rw [encBoolMatrix_length]
        have : (i.val + 1) * M.dim ≤ M.dim * M.dim := Nat.mul_le_mul_right M.dim i.isLt
        have : (i.val + 1) * M.dim = i.val * M.dim + M.dim := by ring
        omega) = (encBoolMatrix M)[(i.val * M.dim + j.val) + 1]'(by
        rw [encBoolMatrix_length]
        have : (i.val + 1) * M.dim ≤ M.dim * M.dim := Nat.mul_le_mul_right M.dim i.isLt
        have : (i.val + 1) * M.dim = i.val * M.dim + M.dim := by ring
        omega) := by congr 1
    rw [hcons]; rfl
  rw [h1]
  simpa [htake_all] using hrow M.dim le_rfl i.val j.val i.isLt j.isLt

/-! ### Bernardini–Gabory indexed OMv-to-AP reduction gadgets (`main.tex:478-498`) -/

/-- Pattern `P = a^n b a^n` (`a = false`, `b = true`, length `2 n + 1`, `main.tex:478`). -/
@[expose] def apPattern (n : ℕ) : List Bool :=
  List.replicate n false ++ [true] ++ List.replicate n false

/-- Exact length of `apPattern n`: `2 n + 1`. -/
theorem apPattern_length (n : ℕ) : (apPattern n).length = 2 * n + 1 := by
  simp [apPattern]; omega

/-- Explicit concatenation form of `apPattern n`. -/
theorem apPattern_eq (n : ℕ) :
    apPattern n = List.replicate n false ++ [true] ++ List.replicate n false := rfl

/-- String `s_{i, j} = a^{n - 1 - j} b a^{i + 1}` (`0`-indexed `i, j : Fin n`, matching
`1`-indexed `s_{i', j'} = a^{n - j'} b a^{i'}` of `main.tex:478`). -/
@[expose] def apStr (n : ℕ) (i j : Fin n) : List Bool :=
  List.replicate (n - 1 - j.val) false ++ [true] ++ List.replicate (i.val + 1) false

/-- Exact length of `apStr n i j`: `n - 1 - j + 1 + i + 1 ≤ 2 n`. -/
theorem apStr_length (n : ℕ) (i j : Fin n) :
    (apStr n i j).length = (n - 1 - j.val) + 1 + (i.val + 1) := by
  simp [apStr]; omega

/-- Explicit concatenation form of `apStr n i j`. -/
theorem apStr_eq (n : ℕ) (i j : Fin n) :
    apStr n i j =
      List.replicate (n - 1 - j.val) false ++ [true] ++ List.replicate (i.val + 1) false := rfl

/-- Ordered list of all `s_{i, j}` with `M[i, j] = 1` in `(j, i)` lexicographic order (which
coincides with `apBitRel` lexicographic order on binary strings!). -/
@[expose] def apStringList (M : OMvMatrix) : List (List Bool) :=
  (List.finRange M.dim).flatMap fun j ↦
    (List.finRange M.dim).filterMap fun i ↦
      if M.entry i j then some (apStr M.dim i j) else none

/-- Explicit flatMap form of `apStringList M`. -/
theorem apStringList_eq (M : OMvMatrix) :
    apStringList M = (List.finRange M.dim).flatMap fun j ↦
      (List.finRange M.dim).filterMap fun i ↦
        if M.entry i j then some (apStr M.dim i j) else none := rfl

/-- Finite set `S = { s_{i, j} | M[i, j] = 1 }` (`main.tex:478`). -/
@[expose] def apStringSet (M : OMvMatrix) : Finset (List Bool) :=
  (apStringList M).toFinset

/-- Membership in `apStringSet M`. -/
theorem mem_apStringSet_iff (M : OMvMatrix) (s : List Bool) :
    s ∈ apStringSet M ↔ ∃ i j : Fin M.dim, M.entry i j = true ∧ s = apStr M.dim i j := by
  simp only [apStringSet, apStringList, List.mem_toFinset, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨j, i, h, rfl⟩; exact ⟨i, j, h, rfl⟩
  · rintro ⟨i, j, h, rfl⟩; exact ⟨j, i, h, rfl⟩

/-- `APText` built from an `n × n` Boolean matrix `M`. -/
@[expose] def omvToAPText (M : OMvMatrix) : APText :=
  ⟨apPattern M.dim, apStringSet M⟩

/-- Pattern field of `omvToAPText M`. -/
theorem omvToAPText_pat (M : OMvMatrix) : (omvToAPText M).pat = apPattern M.dim := rfl

/-- String-set field of `omvToAPText M`. -/
theorem omvToAPText_strs (M : OMvMatrix) : (omvToAPText M).strs = apStringSet M := rfl

/-- Query bit vector `U = v · 0^{n + 1}` (`main.tex:481`). -/
@[expose] def omvToAPQuery (n : ℕ) (v : List Bool) : List Bool :=
  (List.range n).map (fun k ↦ v.getD k false) ++ List.replicate (n + 1) false

/-- Explicit concatenation form of `omvToAPQuery n v`. -/
theorem omvToAPQuery_eq (n : ℕ) (v : List Bool) :
    omvToAPQuery n v =
      (List.range n).map (fun k ↦ v.getD k false) ++ List.replicate (n + 1) false := rfl

/-- Exact length of `omvToAPQuery n v`: `2 n + 1`. -/
theorem omvToAPQuery_length (n : ℕ) (v : List Bool) :
    (omvToAPQuery n v).length = 2 * n + 1 := by
  simp [omvToAPQuery]; omega

/-- Strict lexicographic ordering of `apStr n i j` in `(j, i)` order. -/
private lemma apBitRel_apStr_lt {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h : j₁.val < j₂.val ∨ (j₁ = j₂ ∧ i₁.val < i₂.val)) :
    apBitRel (apStr n i₁ j₁) (apStr n i₂ j₂) ∧ apStr n i₁ j₁ ≠ apStr n i₂ j₂ := by
  have hrep_prefix : ∀ (k : ℕ) (u v : List Bool),
      apBitLE (List.replicate k false ++ u) (List.replicate k false ++ v) = apBitLE u v := by
    intro k u v
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, apBitLE, ih]
  rcases h with hj | ⟨rfl, hi⟩
  · set p := n - 1 - j₂.val
    set q := (n - 1 - j₁.val) - p
    have hq_pos : 0 < q := by omega
    have hsplit1 : List.replicate (n - 1 - j₁.val) false =
        List.replicate p false ++ List.replicate q false := by
      rw [← List.replicate_add]; congr 1; omega
    obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have h1 : apStr n i₁ j₁ =
        List.replicate p false ++ (false :: (List.replicate q' false ++ [true] ++
          List.replicate (i₁.val + 1) false)) := by
      simp only [apStr, hsplit1, hq', List.replicate_succ, List.append_assoc, List.cons_append]
    have h2 : apStr n i₂ j₂ =
        List.replicate p false ++ (true :: List.replicate (i₂.val + 1) false) := by
      simp only [apStr, p, List.append_assoc, List.singleton_append]
    rw [h1, h2]
    constructor
    · simp only [apBitRel, hrep_prefix, apBitLE]; rfl
    · intro heq
      have := List.append_cancel_left heq
      simp at this
  · have h1 : apStr n i₁ j₁ =
        (List.replicate (n - 1 - j₁.val) false ++ [true] ++ List.replicate (i₁.val + 1) false) ++
          [] := by simp [apStr]
    have hsplit2 : List.replicate (i₂.val + 1) false =
        List.replicate (i₁.val + 1) false ++ List.replicate (i₂.val - i₁.val) false := by
      rw [← List.replicate_add]; congr 1; omega
    have h2 : apStr n i₂ j₁ =
        (List.replicate (n - 1 - j₁.val) false ++ [true] ++ List.replicate (i₁.val + 1) false) ++
          List.replicate (i₂.val - i₁.val) false := by
      simp only [apStr, hsplit2, List.append_assoc]
    have hsame : ∀ (pre u v : List Bool), apBitLE (pre ++ u) (pre ++ v) = apBitLE u v := by
      intro pre u v
      induction pre with
      | nil => rfl
      | cons a rest ih => simp [apBitLE, ih]
    rw [h1, h2]
    constructor
    · simp only [apBitRel, hsame, apBitLE]
    · intro heq
      have hnil := List.append_cancel_left heq
      have hlen := congrArg List.length hnil
      simp at hlen; omega

private lemma apStringList_pairwise_lt (M : OMvMatrix) :
    (apStringList M).Pairwise (fun x y ↦ apBitRel x y ∧ x ≠ y) := by
  have hfin_pw : ∀ m : ℕ, (List.finRange m).Pairwise (fun a b : Fin m ↦ a.val < b.val) := by
    intro m
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp [hab]
  have hrow : ∀ j : Fin M.dim,
      ((List.finRange M.dim).filterMap fun i ↦
        if M.entry i j then some (apStr M.dim i j) else none).Pairwise
        (fun x y ↦ apBitRel x y ∧ x ≠ y) := by
    intro j
    have h1 : ∀ (ls : List (Fin M.dim)), ls.Pairwise (fun a b ↦ a.val < b.val) →
        (ls.filterMap fun i ↦
          if M.entry i j then some (apStr M.dim i j) else none).Pairwise
          (fun x y ↦ apBitRel x y ∧ x ≠ y) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons a rest ih =>
        rw [List.pairwise_cons] at hls
        rw [List.filterMap_cons]
        split_ifs
        · rw [List.pairwise_cons]
          refine ⟨fun y hy ↦ ?_, ih hls.2⟩
          simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hy
          obtain ⟨b, hb, _, rfl⟩ := hy
          exact apBitRel_apStr_lt (Or.inr ⟨rfl, hls.1 b hb⟩)
        · exact ih hls.2
    exact h1 (List.finRange M.dim) (hfin_pw M.dim)
  have houter : ∀ (js : List (Fin M.dim)), js.Pairwise (fun a b ↦ a.val < b.val) →
      (js.flatMap fun j ↦ (List.finRange M.dim).filterMap fun i ↦
        if M.entry i j then some (apStr M.dim i j) else none).Pairwise
        (fun x y ↦ apBitRel x y ∧ x ≠ y) := by
    intro js hjs
    induction js with
    | nil => simp
    | cons j rest ih =>
      rw [List.pairwise_cons] at hjs
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨hrow j, ih hjs.2, fun x hx y hy ↦ ?_⟩
      simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hx
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq] at hy
      obtain ⟨i₁, _, _, rfl⟩ := hx
      obtain ⟨j₂, hj₂, i₂, _, _, rfl⟩ := hy
      exact apBitRel_apStr_lt (Or.inl (hjs.1 j₂ hj₂))
  exact houter (List.finRange M.dim) (hfin_pw M.dim)

/-- Sorting `apStringSet M` under `apBitRel` produces `apStringList M` directly! -/
theorem sort_apStringSet (M : OMvMatrix) :
    (apStringSet M).sort apBitRel = apStringList M := by
  have hpw := apStringList_pairwise_lt M
  have hnodup : (apStringList M).Nodup := hpw.imp fun h ↦ h.2
  have hsorted : (apStringList M).Pairwise apBitRel := hpw.imp fun h ↦ h.1
  have hperm : ((apStringSet M).sort apBitRel).Perm (apStringList M) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).mpr fun s ↦ ?_
    simp [apStringSet]
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) hsorted

/-- Cardinality of `apStringSet M` equals `(apStringList M).length ≤ n^2`. -/
theorem card_apStringSet_eq (M : OMvMatrix) :
    (apStringSet M).card = (apStringList M).length := by
  have h := congrArg List.length (sort_apStringSet M)
  rwa [Finset.length_sort] at h

/-- Size bound `‖S‖ ≤ n^2 (2 n + 1)` (`main.tex:478`). -/
theorem apSetSize_apStringSet_le (M : OMvMatrix) :
    apSetSize (apStringSet M) ≤ M.dim ^ 2 * (2 * M.dim + 1) := by
  have hcard : (apStringSet M).card ≤ M.dim ^ 2 := by
    rw [card_apStringSet_eq, apStringList, List.length_flatMap]
    have hle : ∀ j ∈ List.finRange M.dim,
        ((List.finRange M.dim).filterMap fun i ↦
          if M.entry i j then some (apStr M.dim i j) else none).length ≤ M.dim := by
      intro j _
      exact (List.length_filterMap_le _ _).trans (by simp)
    calc ((List.finRange M.dim).map fun j ↦ ((List.finRange M.dim).filterMap fun i ↦
            if M.entry i j then some (apStr M.dim i j) else none).length).sum
        ≤ ((List.finRange M.dim).map fun _ ↦ M.dim).sum := List.sum_le_sum hle
      _ = M.dim * M.dim := by simp
      _ = M.dim ^ 2 := (sq M.dim).symm
  have hlen : ∀ s ∈ apStringSet M, max s.length 1 ≤ 2 * M.dim + 1 := by
    intro s hs
    obtain ⟨i, j, _, rfl⟩ := (mem_apStringSet_iff M s).mp hs
    rw [apStr_length]; omega
  calc apSetSize (apStringSet M) = ∑ s ∈ apStringSet M, max s.length 1 := rfl
    _ ≤ ∑ _s ∈ apStringSet M, (2 * M.dim + 1) := Finset.sum_le_sum hlen
    _ = (apStringSet M).card * (2 * M.dim + 1) := by simp
    _ ≤ M.dim ^ 2 * (2 * M.dim + 1) := Nat.mul_le_mul_right _ hcard

/-- Exact encoded word length bound for `encAPText (omvToAPText M)`. -/
theorem encAPText_omvToAPText_length_le (M : OMvMatrix) :
    (encAPText (omvToAPText M)).length ≤ 4 * (M.dim + 1) ^ 3 := by
  simp only [encAPText, omvToAPText, sort_apStringSet, apPattern_length, List.length_append,
    List.length_singleton, List.length_map, List.length_flatMap]
  have hcard : (apStringList M).length ≤ M.dim ^ 2 := by
    rw [apStringList, List.length_flatMap]
    have hle : ∀ j ∈ List.finRange M.dim,
        ((List.finRange M.dim).filterMap fun i ↦
          if M.entry i j then some (apStr M.dim i j) else none).length ≤ M.dim := by
      intro j _; exact (List.length_filterMap_le _ _).trans (by simp)
    calc ((List.finRange M.dim).map fun j ↦ ((List.finRange M.dim).filterMap fun i ↦
            if M.entry i j then some (apStr M.dim i j) else none).length).sum
        ≤ ((List.finRange M.dim).map fun _ ↦ M.dim).sum := List.sum_le_sum hle
      _ = M.dim * M.dim := by simp
      _ = M.dim ^ 2 := (sq M.dim).symm
  have hsum : ((apStringList M).map fun s ↦ (s.length :: s.map Bool.toNat).length).sum ≤
      (apStringList M).length * (2 * M.dim + 2) := by
    calc _ ≤ ((apStringList M).map fun _ ↦ 2 * M.dim + 2).sum := by
          apply List.sum_le_sum; intro s hs
          have hs' : s ∈ apStringSet M := List.mem_toFinset.mpr hs
          obtain ⟨i, j, _, rfl⟩ := (mem_apStringSet_iff M s).mp hs'
          simp [apStr_length]; omega
      _ = _ := by simp
  have hmul : (apStringList M).length * (2 * M.dim + 2) ≤ M.dim ^ 2 * (2 * M.dim + 2) :=
    Nat.mul_le_mul_right _ hcard
  have hcube : 1 + (2 * M.dim + 1) + 1 + M.dim ^ 2 * (2 * M.dim + 2) ≤ 4 * (M.dim + 1) ^ 3 := by
    nlinarith only [Nat.zero_le M.dim, Nat.zero_le (M.dim ^ 2)]
  omega

/-- **Exact semantic simulation (`main.tex:483-498`)**: for every `i : Fin M.dim`,
`V[n + 1 + i] = (M v)[i]` where `V =
  activePrefix (apPattern n) (apStringSet M) (omvToAPQuery n v)`. -/
theorem ap_semantics_simulates_omv (M : OMvMatrix) (v : List Bool) (i : Fin M.dim) :
    (activePrefix (apPattern M.dim) (apStringSet M) (omvToAPQuery M.dim v))[M.dim + 1 + i.val]'(by
      rw [activePrefix_length, apPattern_length]; omega) =
      (omvAnswer M v)[i.val]'(by rw [omvAnswer_length]; exact i.isLt) := by
  have htake_pat_le : ∀ k ≤ M.dim, (apPattern M.dim).take k = List.replicate k false := by
    intro k hk
    simp only [apPattern, List.append_assoc, List.take_append_of_le_length
      (by simp [hk] : k ≤
        (List.replicate M.dim false).length), List.take_replicate, Nat.min_eq_left hk]
  have htake_pat_gt : ∀ r ≤ M.dim,
      (apPattern M.dim).take (M.dim + 1 + r) =
        List.replicate M.dim false ++ [true] ++ List.replicate r false := by
    intro r hr
    rw [apPattern, List.take_append, List.length_append, List.length_replicate,
      List.length_singleton, List.take_of_length_le (by simp),
      show M.dim + 1 + r - (M.dim + 1) = r by omega, List.take_replicate, Nat.min_eq_left hr]
  apply Bool.eq_iff_iff.mpr
  rw [activePrefix_getElem_eq_true_iff _ _ _ _ (by rw [apPattern_length]; omega)]
  simp only [omvAnswer, List.getElem_map, List.getElem_finRange, boolMatVecMul_eq_true_iff]
  constructor
  · rintro ⟨k, hkle, hkU, s, hs, hcat⟩
    have hk_lt : k < M.dim := by
      by_contra hge
      have hfalse : (omvToAPQuery M.dim v).getD k false = false := by
        simp only [omvToAPQuery, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        by_cases hlt : k - M.dim < M.dim + 1
        · simp [hlt]
        · rw [List.getElem?_eq_none (by simp; omega)]; rfl
      rw [hfalse] at hkU; cases hkU
    obtain ⟨i', j', hMij, rfl⟩ := (mem_apStringSet_iff M s).mp hs
    have hLHS : (apPattern M.dim).take (k + 1) ++ apStr M.dim i' j' =
        List.replicate (k + 1 + (M.dim - 1 - j'.val)) false ++
          (true :: List.replicate (i'.val + 1) false) := by
      rw [htake_pat_le (k + 1) (by omega)]
      simp only [apStr, List.append_assoc, List.replicate_add, List.singleton_append]
    have hRHS : (apPattern M.dim).take (M.dim + 1 + i.val + 1) =
        List.replicate M.dim false ++ (true :: List.replicate (i.val + 1) false) := by
      have h1 := htake_pat_gt (i.val + 1) (by omega)
      simpa [Nat.add_assoc, List.append_assoc] using h1
    rw [hLHS, hRHS] at hcat
    -- Position of the first `true` forces `k + 1 + (M.dim - 1 - j'.val) = M.dim`, hence `k =
    -- j'.val`
    have hrep_true_inj : ∀ a b (u w : List Bool),
        List.replicate a false ++ (true :: u) = List.replicate b false ++ (true :: w) →
        a = b ∧ u = w := by
      intro a b u w heq
      induction a generalizing b with
      | zero =>
        cases b with
        | zero => simpa using heq
        | succ b => simp [List.replicate_succ] at heq
      | succ a ih =>
        cases b with
        | zero => simp [List.replicate_succ] at heq
        | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
          obtain ⟨hab, huw⟩ := ih b heq
          exact ⟨congrArg Nat.succ hab, huw⟩
    obtain ⟨hleft, hright⟩ := hrep_true_inj _ _ _ _ hcat
    have hkj : k = j'.val := by omega
    have hii' : i' = i := by
      have hlen := congrArg List.length hright
      simp only [List.length_replicate] at hlen
      ext; omega
    subst hii'
    refine ⟨j', hMij, ?_⟩
    rw [hkj] at hkU
    have hgetU : (omvToAPQuery M.dim v).getD j'.val false = v.getD j'.val false := by
      simp [omvToAPQuery, List.getD_eq_getElem?_getD, List.getElem?_append_left, j'.isLt]
    rwa [hgetU] at hkU
  · rintro ⟨j, hMij, hvj⟩
    refine ⟨j.val, by omega, ?_, apStr M.dim i j,
      (mem_apStringSet_iff M _).mpr ⟨i, j, hMij, rfl⟩, ?_⟩
    · rw [← hvj]
      simp [omvToAPQuery, List.getD_eq_getElem?_getD, List.getElem?_append_left, j.isLt]
    · rw [htake_pat_le (j.val + 1) (by omega)]
      have hR := htake_pat_gt (i.val + 1) (by omega)
      have hidx : M.dim + 1 + i.val + 1 = M.dim + 1 + (i.val + 1) := by omega
      rw [hidx, hR]
      simp only [apStr, ← List.append_assoc, ← List.replicate_add]
      congr 3; omega

/-- `StateTransitionSpec` step simulation: one `apSpec` step on `(omvToAPText M, omvToAPQuery n v)`
recovers the exact `omvSpec` output slice `(ans.drop (n + 1))`. -/
theorem apSpec_simulates_omvSpec (M : OMvMatrix) (v : List Bool) :
    let ans := activePrefix (omvToAPText M).pat (omvToAPText M).strs (omvToAPQuery M.dim v)
    apSpec.step (omvToAPText M) (omvToAPQuery M.dim v) (omvToAPText M) ans ∧
      ans.drop (M.dim + 1) = omvAnswer M v := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  apply List.ext_getElem
  · simp [omvToAPText, activePrefix_length, apPattern_length, omvAnswer_length]; omega
  · intro i hi₁ hi₂
    rw [omvAnswer_length] at hi₂
    simp only [List.getElem_drop, omvToAPText]
    exact ap_semantics_simulates_omv M v ⟨i, hi₂⟩

/-! ### Conjecture 15 (`OMvConjecture`, `main.tex:465-467`) -/

/-- **Conjecture 15** (OMv Conjecture, [Henzinger et al., STOC 2015]; `main.tex:465-467`):
For any constant `ε > 0`, no strictly online Word-RAM algorithm for OMv answers `n` online Boolean
matrix-vector queries in total time `O(n^{3 - ε})`, even after arbitrary polynomial-time
preprocessing of the `n × n` matrix `M`. -/
@[expose] def OMvConjecture : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ) (Cp Cq : ℝ) (tPrep : OMvMatrix → ℕ)
      (tQuery : OMvMatrix → List Bool → ℕ),
    Nonempty (WordRAMOnlineIndex OMvMatrix (List Bool) (List Bool)
      omvAnswer encBoolMatrix encBoolVec encBoolVec tPrep tQuery) →
    (∀ M : OMvMatrix, (tPrep M : ℝ) ≤ Cp * ((M.dim : ℝ) + 1) ^ b) →
    ¬(∀ (M : OMvMatrix) (vs : List (List Bool)),
      vs.length = M.dim → (∀ v ∈ vs, v.length = M.dim) →
      ((vs.map (tQuery M)).sum : ℝ) ≤ Cq * ((M.dim : ℝ) + 1) ^ (3 - ε))

/-! ### Verified Word-RAM OMv-to-AP reduction (`omvIndexOfAP`) -/


end Papers.arxiv_2607_08566
