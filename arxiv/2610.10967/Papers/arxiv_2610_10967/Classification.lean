module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingying Zhu, Serge Richard, "Elementary
   cellular automata: spectral properties of Koopman operator for finite periodic realizations",
   arXiv:2610.10967, https://arxiv.org/abs/2610.10967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Fold
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2610_10967.Basic
public import Papers.arxiv_2610_10967.TransitionNetwork
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Classification and Prime-Size Uniformity for Elementary Cellular Automata

Formalizes Section 3 and Section 4.1 of Zhu and Richard (`arXiv:2610.10967`):
1. Maximal cycle length `C_max(n)` and the 5-category / 13-row Table 1 classification of all 88
   symmetry clusters of elementary cellular automata.
2. Exact cycle length spectra for Category `I_1` and `I_2` rules (`0, 8, 128, 136`) for every
   system size `n ≥ 4`.
3. Section 4.1: Spectral uniformity for prime system sizes `n = p`, including exact cycle length
   multiplicities for Rule 170 (`p ≥ 5`).

## Main declarations

- `Papers.«arxiv-2610.10967».maxCycleLength`,
  `Papers.«arxiv-2610.10967».mem_cycleLengthSpectrum_le_maxCycleLength`,
  `Papers.«arxiv-2610.10967».maxCycleLength_mem_cycleLengthSpectrum`: Maximal cycle length
  `C_max(n)`.
- `Papers.«arxiv-2610.10967».ECACategory`, `Papers.«arxiv-2610.10967».ECAFamily`,
  `Papers.«arxiv-2610.10967».familyCategory`, `Papers.«arxiv-2610.10967».classifyRule`,
  `Papers.«arxiv-2610.10967».table1Rows`, `Papers.«arxiv-2610.10967».table1_eq_clusterReps`:
  Five-category and 13-row Table 1 spectral classification of all 88 cluster representatives.
- `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule0`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule8`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule128`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule136`: Exact spectra for Category `I_1`
  and `I_2` rules.
- `Papers.«arxiv-2610.10967».prime_cycleLengthSpectrum_of_dvd`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule170_prime`: Prime-size spectral uniformity.

## Source correspondence

- `ECA.tex`, Section 3 (`\label{sec_classification}`,
  `\label{table_summary}`) and Section 4.1 (`\label{sec_additional}`).
- Section 4.1 (`ECA.tex:907`) remarks that for prime `n = p`, the cycle length spectrum `Γ_{R_n}`
  contains only `0`, `1`, and `p`; since every cycle length is at least `1`, `0 ∉ Γ_{R_n}`
  (`prime_cycleLengthSpectrum_of_dvd`; see `README.md`).
-/

public section

namespace Papers.arxiv_2610_10967

open Function Dynamics

/-! ### Section 3: Maximal Cycle Length `C_max(n)` and Table 1 Classification -/

/-- Maximal cycle length `C_max(n)` in the state transition network of `T`. -/
@[expose] noncomputable def maxCycleLength {α : Type*} [Finite α] (T : α → α) : ℕ :=
  (cycleLengthSpectrum T).fold max 1

lemma maxCycleLength_def {α : Type*} [Finite α] (T : α → α) :
    maxCycleLength T = (cycleLengthSpectrum T).fold max 1 :=
  rfl

/-- Every cycle length in `Γ_T` is bounded above by `maxCycleLength T`. -/
theorem mem_cycleLengthSpectrum_le_maxCycleLength {α : Type*} [Finite α] (T : α → α) {m : ℕ}
    (hm : m ∈ cycleLengthSpectrum T) : m ≤ maxCycleLength T := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hm
  rw [maxCycleLength_def, hs, Multiset.fold_cons_left]
  exact le_max_left m _

private lemma fold_max_one_mem {s : Multiset ℕ} (hne : s ≠ 0) (hpos : ∀ m ∈ s, 1 ≤ m) :
    s.fold max 1 ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
    rw [Multiset.fold_cons_left]
    by_cases ht : t = 0
    · subst ht; simp [Nat.max_eq_left (hpos a (Multiset.mem_singleton_self a))]
    · have hmem := ih ht (fun m hm ↦ hpos m (Multiset.mem_cons_of_mem hm))
      rcases le_total a (t.fold max 1) with hle | hle
      · rw [Nat.max_eq_right hle]; exact Multiset.mem_cons_of_mem hmem
      · rw [Nat.max_eq_left hle]; exact Multiset.mem_cons_self a t

/-- On a nonempty finite state space, `maxCycleLength T` is attained in `cycleLengthSpectrum T`. -/
theorem maxCycleLength_mem_cycleLengthSpectrum {α : Type*} [Finite α] [Nonempty α] (T : α → α) :
    maxCycleLength T ∈ cycleLengthSpectrum T := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  have hmem : componentCycleLength T (Quotient.mk (funcGraphSetoid T) x₀) ∈
      cycleLengthSpectrum T :=
    Multiset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hne : cycleLengthSpectrum T ≠ 0 := fun h ↦ by simp [h] at hmem
  exact fold_max_one_mem hne (fun m hm ↦ mem_cycleLengthSpectrum_pos T hm)

/-- Five main spectral categories of elementary cellular automata (Section 3). -/
inductive ECACategory
  | I | II | III | IV | V
  deriving DecidableEq, Repr

/-- Spectral families subdividing the five ECA categories (Section 3 and Section 4.3). -/
inductive ECAFamily
  | I_1 | I_2 | I_half
  | II_1 | II_half | II_2 | II_3
  | III_1 | III_half | III_2
  | IV_0 | IV_1 | IV_2 | IV_3
  | V
  deriving DecidableEq, Repr

/-- Coarse spectral category associated with each `ECAFamily`. -/
@[expose] def familyCategory : ECAFamily → ECACategory
  | .I_1 | .I_2 | .I_half => .I
  | .II_1 | .II_half | .II_2 | .II_3 => .II
  | .III_1 | .III_half | .III_2 => .III
  | .IV_0 | .IV_1 | .IV_2 | .IV_3 => .IV
  | .V => .V

/-- Spectral family assignment on all 256 ECA rules via their minimal cluster representative. -/
@[expose] def classifyRule (w : Fin 256) : ECAFamily :=
  match (clusterRep w).val with
  | 0 | 8 => .I_1
  | 128 | 136 => .I_2
  | 32 | 160 => .I_half
  | 4 | 12 | 13 | 36 | 44 | 72 | 76 | 77 | 78 | 104 | 132 | 140 | 164 | 172 | 200 | 204 | 232 =>
    .II_1
  | 108 => .II_half
  | 1 | 5 | 19 | 23 | 28 | 29 | 33 | 37 | 50 | 51 | 156 | 178 => .II_2
  | 62 => .II_3
  | 2 | 10 | 24 | 34 | 40 | 42 | 46 | 56 | 57 | 130 | 138 | 152 | 162 | 168 | 170 | 184 => .III_1
  | 6 | 11 | 14 | 15 | 38 | 43 | 134 | 142 => .III_half
  | 3 | 7 | 27 | 35 | 58 => .III_2
  | 9 | 25 | 26 | 73 | 74 | 94 => .IV_0
  | 22 | 41 | 54 | 110 => .IV_1
  | 60 | 90 | 105 | 150 | 154 => .IV_2
  | 18 | 122 | 126 | 146 => .IV_3
  | _ => .V

/-- Symmetry-equivalent rules belong to the same spectral family. -/
theorem classifyRule_of_ruleEquiv {w₁ w₂ : Fin 256} (h : RuleEquiv w₁ w₂) :
    classifyRule w₁ = classifyRule w₂ := by
  simp only [classifyRule, (clusterRep_eq_iff_ruleEquiv w₁ w₂).mpr h]

/-- The 13 rows of Table 1 (`\label{table_summary}`) partitioning the 88 cluster representatives. -/
@[expose] def table1Rows : List (Finset (Fin 256)) :=
  [ {0, 8, 32, 128, 136, 160},
    {4, 12, 13, 36, 44, 72, 76, 77, 78, 104, 132, 140, 164, 172, 200, 204, 232},
    {108},
    {1, 5, 19, 23, 28, 29, 33, 37, 50, 51, 156, 178},
    {62},
    {2, 10, 24, 34, 40, 42, 46, 56, 57, 130, 138, 152, 162, 168, 170, 184},
    {6, 11, 14, 15, 38, 43, 134, 142},
    {3, 7, 27, 35, 58},
    {9, 25, 26, 73, 74, 94},
    {22, 41, 54, 110},
    {60, 90, 105, 150, 154},
    {18, 122, 126, 146},
    {30, 45, 106} ]

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] (l : List (Finset α)) (x : α) :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ l.any (fun s ↦ decide (x ∈ s)) = true := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma table1_any_eq_clusterRep (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    let w : Fin 256 := Fin.ofNat 256 (a + 16 * b)
    table1Rows.any (fun s ↦ decide (w ∈ s)) = decide (clusterRep w = w) := by
  interval_cases a <;> interval_cases b <;> decide

private lemma table1_rows_check :
    table1Rows.map Finset.card = [6, 17, 1, 12, 1, 16, 8, 5, 6, 4, 5, 4, 3] ∧
    ([0, 8, 32, 128, 136, 160] : List (Fin 256)).all
      (fun w ↦ decide (familyCategory (classifyRule w) = .I)) = true ∧
    ([4, 12, 13, 36, 44, 72, 76, 77, 78, 104, 132, 140, 164, 172, 200, 204, 232] :
        List (Fin 256)).all (fun w ↦ decide (classifyRule w = .II_1)) = true ∧
    classifyRule 108 = .II_half ∧
    ([1, 5, 19, 23, 28, 29, 33, 37, 50, 51, 156, 178] : List (Fin 256)).all
      (fun w ↦ decide (classifyRule w = .II_2)) = true ∧
    classifyRule 62 = .II_3 ∧
    ([2, 10, 24, 34, 40, 42, 46, 56, 57, 130, 138, 152, 162, 168, 170, 184] :
        List (Fin 256)).all (fun w ↦ decide (classifyRule w = .III_1)) = true ∧
    ([6, 11, 14, 15, 38, 43, 134, 142] : List (Fin 256)).all
      (fun w ↦ decide (classifyRule w = .III_half)) = true ∧
    ([3, 7, 27, 35, 58] : List (Fin 256)).all
      (fun w ↦ decide (classifyRule w = .III_2)) = true ∧
    ([9, 25, 26, 73, 74, 94] : List (Fin 256)).all
      (fun w ↦ decide (classifyRule w = .IV_0)) = true ∧
    ([22, 41, 54, 110] : List (Fin 256)).all
      (fun w ↦ decide (classifyRule w = .IV_1)) = true ∧
    ([60, 90, 105, 150, 154] : List (Fin 256)).all
      (fun w ↦ decide (classifyRule w = .IV_2)) = true ∧
    ([18, 122, 126, 146] : List (Fin 256)).all
      (fun w ↦ decide (classifyRule w = .IV_3)) = true ∧
    ([30, 45, 106] : List (Fin 256)).all
      (fun w ↦ decide (classifyRule w = .V)) = true := by
  decide

private lemma all_of_mem_finset {α : Type*} {p : α → Bool} {l : List α}
    (hall : l.all p = true) {s : Finset α} (hmem : ∀ x ∈ s, x ∈ l) :
    ∀ x ∈ s, p x = true :=
  fun x hx ↦ List.all_eq_true.mp hall x (hmem x hx)

/-- Table 1 (`\label{table_summary}`) partitions `clusterReps` into 13 rows of exact
cardinalities `(6, 17, 1, 12, 1, 16, 8, 5, 6, 4, 5, 4, 3)` matching `classifyRule`. -/
theorem table1_eq_clusterReps :
    table1Rows.foldr (· ∪ ·) ∅ = clusterReps ∧
    table1Rows.map Finset.card = [6, 17, 1, 12, 1, 16, 8, 5, 6, 4, 5, 4, 3] ∧
    (∀ w ∈ ({0, 8, 32, 128, 136, 160} : Finset (Fin 256)),
      familyCategory (classifyRule w) = .I) ∧
    (∀ w ∈ ({4, 12, 13, 36, 44, 72, 76, 77, 78, 104, 132, 140, 164, 172, 200, 204, 232} :
        Finset (Fin 256)), classifyRule w = .II_1) ∧
    classifyRule 108 = .II_half ∧
    (∀ w ∈ ({1, 5, 19, 23, 28, 29, 33, 37, 50, 51, 156, 178} : Finset (Fin 256)),
      classifyRule w = .II_2) ∧
    classifyRule 62 = .II_3 ∧
    (∀ w ∈ ({2, 10, 24, 34, 40, 42, 46, 56, 57, 130, 138, 152, 162, 168, 170, 184} :
        Finset (Fin 256)), classifyRule w = .III_1) ∧
    (∀ w ∈ ({6, 11, 14, 15, 38, 43, 134, 142} : Finset (Fin 256)),
      classifyRule w = .III_half) ∧
    (∀ w ∈ ({3, 7, 27, 35, 58} : Finset (Fin 256)), classifyRule w = .III_2) ∧
    (∀ w ∈ ({9, 25, 26, 73, 74, 94} : Finset (Fin 256)), classifyRule w = .IV_0) ∧
    (∀ w ∈ ({22, 41, 54, 110} : Finset (Fin 256)), classifyRule w = .IV_1) ∧
    (∀ w ∈ ({60, 90, 105, 150, 154} : Finset (Fin 256)), classifyRule w = .IV_2) ∧
    (∀ w ∈ ({18, 122, 126, 146} : Finset (Fin 256)), classifyRule w = .IV_3) ∧
    (∀ w ∈ ({30, 45, 106} : Finset (Fin 256)), classifyRule w = .V) := by
  have ⟨hcards, hI, hII1, h108, hII2, h62, hIII1, hIIIh, hIII2, hIV0, hIV1, hIV2, hIV3, hV⟩ :=
    table1_rows_check
  refine ⟨?_, hcards,
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hI (by simp) w hw),
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hII1 (by simp) w hw),
    h108,
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hII2 (by simp) w hw),
    h62,
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hIII1 (by simp) w hw),
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hIIIh (by simp) w hw),
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hIII2 (by simp) w hw),
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hIV0 (by simp) w hw),
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hIV1 (by simp) w hw),
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hIV2 (by simp) w hw),
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hIV3 (by simp) w hw),
    fun w hw ↦ of_decide_eq_true (all_of_mem_finset hV (by simp) w hw)⟩
  ext w
  rw [mem_foldr_union_iff, clusterReps_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hw := w.isLt
  have ha : w.val % 16 < 16 := Nat.mod_lt _ (by omega)
  have hb : w.val / 16 < 16 := Nat.div_lt_of_lt_mul (by omega)
  have hfin : Fin.ofNat 256 (w.val % 16 + 16 * (w.val / 16)) = w := by
    ext
    simp only [Fin.val_ofNat, Nat.mod_add_div, Nat.mod_eq_of_lt hw]
  have hbool := table1_any_eq_clusterRep (w.val % 16) (w.val / 16) ha hb
  dsimp only at hbool
  rw [hfin] at hbool
  rw [hbool, decide_eq_true_iff]

/-! ### Exact Category `I_1` and `I_2` Spectra for All `n ≥ 4` -/

private def constState (n : ℕ) (b : Bool) : State n := fun _ ↦ b

private lemma rightNeighbor_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    ((rightNeighbor^[k]) j).val = (j.val + k) % n := by
  induction k generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, rightNeighbor_def]
    simp only [Nat.mod_add_mod]; congr 1; omega

private lemma leftNeighbor_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    ((leftNeighbor^[k]) j).val = (j.val + k * (n - 1)) % n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  induction k generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, leftNeighbor_def]
    simp only [Nat.mod_add_mod]; congr 1
    have : k + 1 = 1 + k := by omega
    rw [this, Nat.add_mul, one_mul]; omega

private lemma spectrum_eq_singleton_one {α : Type*} [Finite α] (T : α → α) (z : α)
    (hz : T z = z) (hall : ∀ u : α, ∃ k : ℕ, (T^[k]) u = z) :
    cycleLengthSpectrum T = ({1} : Multiset ℕ) := by
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  let q₀ := Quotient.mk (funcGraphSetoid T) z
  have huniv : (Finset.univ : Finset (Quotient (funcGraphSetoid T))) = {q₀} := by
    ext q; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn q fun u ↦ ?_
    obtain ⟨k, hk⟩ := hall u; exact Quotient.sound ⟨k, 0, hk⟩
  have hz_per : z ∈ periodicPts T := mk_mem_periodicPts zero_lt_one hz
  rw [cycleLengthSpectrum_def, huniv, Finset.singleton_val, Multiset.map_singleton,
    componentCycleLength_eq_minimalPeriod T hz_per, minimalPeriod_eq_one_iff_isFixedPt.mpr hz]

private lemma spectrum_eq_pair_one_one {α : Type*} [Finite α] (T : α → α) (z₀ z₁ : α)
    (hz₀ : T z₀ = z₀) (hz₁ : T z₁ = z₁) (hne : z₀ ≠ z₁)
    (hall : ∀ u : α, (∃ k : ℕ, (T^[k]) u = z₀) ∨ (∃ k : ℕ, (T^[k]) u = z₁)) :
    cycleLengthSpectrum T = ({1, 1} : Multiset ℕ) := by
  classical
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  let q₀ := Quotient.mk (funcGraphSetoid T) z₀
  let q₁ := Quotient.mk (funcGraphSetoid T) z₁
  have hq_ne : q₀ ≠ q₁ := fun h ↦ by
    obtain ⟨a, b, hab⟩ := Quotient.exact h
    rw [Function.IsFixedPt.iterate hz₀ a, Function.IsFixedPt.iterate hz₁ b] at hab
    exact hne hab
  have huniv : (Finset.univ : Finset (Quotient (funcGraphSetoid T))) = {q₀, q₁} := by
    ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn q fun u ↦ ?_
    rcases hall u with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl (Quotient.sound ⟨k, 0, hk⟩)
    · exact Or.inr (Quotient.sound ⟨k, 0, hk⟩)
  rw [cycleLengthSpectrum_def, huniv, Finset.insert_val_of_notMem (by simp [hq_ne]),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton,
    componentCycleLength_eq_minimalPeriod T (mk_mem_periodicPts zero_lt_one hz₀),
    componentCycleLength_eq_minimalPeriod T (mk_mem_periodicPts zero_lt_one hz₁),
    minimalPeriod_eq_one_iff_isFixedPt.mpr hz₀, minimalPeriod_eq_one_iff_isFixedPt.mpr hz₁]
  rfl

/-- Exact cycle length spectrum for Rule 0 (family `I_1`): `{1}` for all `n ≥ 4`. -/
theorem cycleLengthSpectrum_rule0 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 0) (n := n)) = ({1} : Multiset ℕ) := by
  have : NeZero n := ⟨by omega⟩
  have h0 : ∀ u : State n, globalRule (wolframRule 0) u = constState n false := by
    intro u; ext j; simp only [globalRule_apply, constState]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  exact spectrum_eq_singleton_one _ (constState n false) (h0 _) fun u ↦ ⟨1, h0 u⟩

/-- Exact cycle length spectrum for Rule 8 (family `I_1`): `{1}` for all `n ≥ 4`. -/
theorem cycleLengthSpectrum_rule8 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 8) (n := n)) = ({1} : Multiset ℕ) := by
  have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 8) (n := n)
  have hstep : ∀ (u : State n) (j : Fin n),
      T u j = (!u (leftNeighbor j) && u j && u (rightNeighbor j)) := by
    intro u j; simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have h2 : ∀ u : State n, (T^[2]) u = constState n false := by
    intro u; ext j
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hstep,
      leftNeighbor_rightNeighbor, constState]
    cases u (leftNeighbor j) <;> cases u j <;> cases u (rightNeighbor j) <;>
      cases u (rightNeighbor (rightNeighbor j)) <;> simp
  exact spectrum_eq_singleton_one T (constState n false)
    (by ext j; simp [hstep, constState]) fun u ↦ ⟨2, h2 u⟩

/-- Exact cycle length spectrum for Rule 128 (family `I_2`): `{1, 1}` for all `n ≥ 4`. -/
theorem cycleLengthSpectrum_rule128 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 128) (n := n)) = ({1, 1} : Multiset ℕ) := by
  have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 128) (n := n)
  have hstep : ∀ (u : State n) (j : Fin n),
      T u j = (u (leftNeighbor j) && u j && u (rightNeighbor j)) := by
    intro u j; simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have hspread : ∀ (u : State n) (j₀ : Fin n), u j₀ = false →
      ∀ (m r : ℕ), r ≤ m → (T^[m]) u ((rightNeighbor^[r]) j₀) = false := by
    intro u j₀ hj₀ m
    induction m with
    | zero => intro r hr; interval_cases r; simpa using hj₀
    | succ m ih =>
      intro r hr; rw [Function.iterate_succ_apply', hstep]
      by_cases hrm : r ≤ m
      · rw [ih r hrm]; simp
      · obtain rfl : r = m + 1 := by omega
        rw [Function.iterate_succ_apply', leftNeighbor_rightNeighbor, ih m (le_refl m)]; simp
  refine spectrum_eq_pair_one_one T (constState n false) (constState n true)
    (by ext j; simp [hstep, constState]) (by ext j; simp [hstep, constState])
    (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [constState] at this) fun u ↦ ?_
  by_cases hall1 : u = constState n true
  · exact Or.inr ⟨0, hall1⟩
  · left
    have hex0 : ∃ j₀ : Fin n, u j₀ = false := by
      by_contra hno; push Not at hno
      exact hall1 (funext fun j ↦ Bool.eq_true_of_not_eq_false (hno j))
    obtain ⟨j₀, hj₀⟩ := hex0
    refine ⟨n, funext fun j ↦ ?_⟩
    let r := (j.val + n - j₀.val) % n
    have hidx : (rightNeighbor^[r]) j₀ = j := by
      ext; rw [rightNeighbor_iterate_val]; simp only [r, Nat.add_mod_mod]
      have h1 : j₀.val + (j.val + n - j₀.val) = j.val + n := by have := j₀.isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [← hidx]; exact hspread u j₀ hj₀ n r (le_of_lt (Nat.mod_lt _ (by omega)))

/-- Exact cycle length spectrum for Rule 136 (family `I_2`): `{1, 1}` for all `n ≥ 4`. -/
theorem cycleLengthSpectrum_rule136 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 136) (n := n)) = ({1, 1} : Multiset ℕ) := by
  have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 136) (n := n)
  have hstep : ∀ (u : State n) (j : Fin n), T u j = (u j && u (rightNeighbor j)) := by
    intro u j; simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have hspread : ∀ (u : State n) (j₀ : Fin n), u j₀ = false →
      ∀ (m r : ℕ), r ≤ m → (T^[m]) u ((leftNeighbor^[r]) j₀) = false := by
    intro u j₀ hj₀ m
    induction m with
    | zero => intro r hr; interval_cases r; simpa using hj₀
    | succ m ih =>
      intro r hr; rw [Function.iterate_succ_apply', hstep]
      by_cases hrm : r ≤ m
      · rw [ih r hrm]; simp
      · obtain rfl : r = m + 1 := by omega
        rw [Function.iterate_succ_apply', rightNeighbor_leftNeighbor, ih m (le_refl m)]; simp
  refine spectrum_eq_pair_one_one T (constState n false) (constState n true)
    (by ext j; simp [hstep, constState]) (by ext j; simp [hstep, constState])
    (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [constState] at this) fun u ↦ ?_
  by_cases hall1 : u = constState n true
  · exact Or.inr ⟨0, hall1⟩
  · left
    have hex0 : ∃ j₀ : Fin n, u j₀ = false := by
      by_contra hno; push Not at hno
      exact hall1 (funext fun j ↦ Bool.eq_true_of_not_eq_false (hno j))
    obtain ⟨j₀, hj₀⟩ := hex0
    refine ⟨n, funext fun j ↦ ?_⟩
    let r := (j₀.val + n - j.val) % n
    have hidx : (leftNeighbor^[r]) j₀ = j := by
      ext; rw [leftNeighbor_iterate_val]
      have hmod_mul : (j₀.val + r * (n - 1)) % n =
          (j₀.val + (j₀.val + n - j.val) * (n - 1)) % n := by
        simp [r, Nat.add_mod, Nat.mul_mod]
      rw [hmod_mul]
      have h1 : (j₀.val + (j₀.val + n - j.val) * (n - 1)) % n =
          (j₀.val + (j₀.val + n - j.val) * n - (j₀.val + n - j.val)) % n := by
        congr 1; have : j₀.val + n - j.val ≤ (j₀.val + n - j.val) * n :=
          Nat.le_mul_of_pos_right _ (by omega); rw [Nat.mul_sub, mul_one]; omega
      rw [h1]
      have h2 : j₀.val + (j₀.val + n - j.val) * n - (j₀.val + n - j.val) =
          j.val + (j₀.val + n - j.val - 1) * n := by
        have := j.isLt; have := j₀.isLt
        let k := j₀.val + n - j.val
        have hk : 1 ≤ k := by omega
        have hkn : k * n = (k - 1) * n + n := by
          calc k * n = ((k - 1) + 1) * n := by rw [Nat.sub_add_cancel hk]
            _ = (k - 1) * n + n := by rw [Nat.add_mul, one_mul]
        change j₀.val + k * n - k = j.val + (k - 1) * n
        rw [hkn]; omega
      rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    rw [← hidx]; exact hspread u j₀ hj₀ n r (le_of_lt (Nat.mod_lt _ (by omega)))

/-! ### Section 4.1: Prime `n` Spectral Uniformity -/

/-- When `p` is prime and every cycle length in `Γ_T` divides `p`, every cycle length equals `1`
or `p`, and `0 ∉ Γ_T` (repairing `ECA.tex:907`). -/
theorem prime_cycleLengthSpectrum_of_dvd {α : Type*} [Finite α] (T : α → α) {p : ℕ}
    (hp : Nat.Prime p) (hdvd : ∀ m ∈ cycleLengthSpectrum T, m ∣ p) :
    (∀ m ∈ cycleLengthSpectrum T, m = 1 ∨ m = p) ∧ 0 ∉ cycleLengthSpectrum T :=
  ⟨fun m hm ↦ hp.eq_one_or_self_of_dvd m (hdvd m hm), zero_notMem_cycleLengthSpectrum T⟩

private lemma globalRule_170_eq_shiftState {n : ℕ} [NeZero n] :
    globalRule (wolframRule 170) (n := n) = shiftState := by
  ext u j; simp only [globalRule_apply, shiftState_apply]
  rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
    rcases u (rightNeighbor j) with _ | _ <;> rfl

private lemma multiset_sum_of_mem_one_or_p {s : Multiset ℕ} {p : ℕ}
    (hmem : ∀ m ∈ s, m = 1 ∨ m = p) (hne : 1 ≠ p) :
    s.sum = s.count 1 * 1 + s.count p * p := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hmem a (Multiset.mem_cons_self a t)
    have ht := ih (fun m hm ↦ hmem m (Multiset.mem_cons_of_mem hm))
    simp only [Multiset.sum_cons, Multiset.count_cons, ht]
    rcases ha with rfl | rfl
    · have : ¬ p = 1 := Ne.symm hne; simp [this]; ring
    · simp [hne]; ring

/-- For prime `p ≥ 5`, every cycle length of Rule 170 divides `p`, `1` occurs with multiplicity
`2` (the two uniform fixed states), and `p` occurs with multiplicity `(2^p - 2) / p`. -/
theorem cycleLengthSpectrum_rule170_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (∀ m ∈ cycleLengthSpectrum (globalRule (wolframRule 170) (n := p)), m ∣ p) ∧
    Multiset.count 1 (cycleLengthSpectrum (globalRule (wolframRule 170) (n := p))) = 2 ∧
    Multiset.count p (cycleLengthSpectrum (globalRule (wolframRule 170) (n := p))) =
      (2 ^ p - 2) / p := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let T := globalRule (wolframRule 170) (n := p)
  have hT_eq : T = shiftState := globalRule_170_eq_shiftState
  have hT_iter : ∀ (k : ℕ) (u : State p) (j : Fin p), (T^[k]) u j = u ((rightNeighbor^[k]) j) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro u j; rw [Function.iterate_succ_apply', hT_eq, shiftState_apply]
      rw [← hT_eq, ih, Function.iterate_succ_apply rightNeighbor k j]
  have hper_all : ∀ u : State p, IsPeriodicPt T p u := by
    intro u; ext j; rw [hT_iter]
    have hr : (rightNeighbor^[p]) j = j := by
      ext; rw [rightNeighbor_iterate_val]; simp [Nat.mod_eq_of_lt j.isLt]
    rw [hr]
  have hdvd : ∀ m ∈ cycleLengthSpectrum T, m ∣ p := by
    intro m hm
    let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
    rw [cycleLengthSpectrum_def, Multiset.mem_map] at hm
    obtain ⟨q, _, rfl⟩ := hm; obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
    rw [componentCycleLength_eq_minimalPeriod T hu]; exact (hper_all u).minimalPeriod_dvd
  have hfixed_iff : ∀ u : State p, T u = u ↔ u = constState p false ∨ u = constState p true := by
    intro u; constructor
    · intro hfix
      have hconst : ∀ k : ℕ, (hk : k < p) → u ⟨k, hk⟩ = u ⟨0, by omega⟩ := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hstep := congrFun hfix ⟨k, by omega⟩
          rw [hT_eq, shiftState_apply] at hstep
          have hr : rightNeighbor (⟨k, by omega⟩ : Fin p) = ⟨k + 1, hk⟩ := by
            ext; simp [rightNeighbor_def, Nat.mod_eq_of_lt hk]
          rw [hr] at hstep
          exact hstep.trans (ih (by omega))
      cases hb : u ⟨0, by omega⟩
      · left; ext ⟨k, hk⟩; exact (hconst k hk).trans hb
      · right; ext ⟨k, hk⟩; exact (hconst k hk).trans hb
    · rintro (rfl | rfl) <;> ext j <;> simp [hT_eq, constState]
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  let q₀ := Quotient.mk (funcGraphSetoid T) (constState p false)
  let q₁ := Quotient.mk (funcGraphSetoid T) (constState p true)
  have hf0 : T (constState p false) = constState p false := (hfixed_iff _).mpr (Or.inl rfl)
  have hf1 : T (constState p true) = constState p true := (hfixed_iff _).mpr (Or.inr rfl)
  have hq01 : q₀ ≠ q₁ := fun h ↦ by
    obtain ⟨a, b, hab⟩ := Quotient.exact h
    rw [Function.IsFixedPt.iterate hf0 a, Function.IsFixedPt.iterate hf1 b] at hab
    have := congrFun hab ⟨0, by omega⟩; simp [constState] at this
  have hcomp_one_iff : ∀ q : Quotient (funcGraphSetoid T),
      componentCycleLength T q = 1 ↔ q = q₀ ∨ q = q₁ := by
    intro q; obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
    rw [componentCycleLength_eq_minimalPeriod T hu, minimalPeriod_eq_one_iff_isFixedPt,
      IsFixedPt, hfixed_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hfix_of_rel : ∀ (z : State p), T z = z →
        Quotient.mk (funcGraphSetoid T) u = Quotient.mk (funcGraphSetoid T) z → T u = u := by
      intro z hz hrel
      obtain ⟨a, b, hab⟩ := Quotient.exact hrel
      rw [Function.IsFixedPt.iterate hz b] at hab
      obtain ⟨m, hm_pos, hm_per⟩ := hu
      have hiter : ∀ k : ℕ, (T^[a + k]) u = z := fun k ↦ by
        rw [add_comm, Function.iterate_add_apply, hab, Function.IsFixedPt.iterate hz k]
      have heq : (T^[a * m]) u = u := hm_per.const_mul a
      have ham : a * m = a + (a * m - a) := by
        have : a ≤ a * m := Nat.le_mul_of_pos_right a hm_pos; omega
      rw [ham, hiter] at heq; rw [← heq, hz]
    rcases h with h0 | h1
    · exact (hfixed_iff u).mp (hfix_of_rel _ hf0 h0)
    · exact (hfixed_iff u).mp (hfix_of_rel _ hf1 h1)
  have hcount1 : Multiset.count 1 (cycleLengthSpectrum T) = 2 := by
    rw [cycleLengthSpectrum_def, Multiset.count_map]
    have hfilt : (Finset.univ.filter fun q : Quotient (funcGraphSetoid T) ↦
        1 = componentCycleLength T q) = {q₀, q₁} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [eq_comm]
      exact hcomp_one_iff q
    change (Finset.univ.filter fun q : Quotient (funcGraphSetoid T) ↦
      1 = componentCycleLength T q).card = 2
    rw [hfilt, Finset.card_pair hq01]
  have hsum : (cycleLengthSpectrum T).sum = 2 ^ p := by
    rw [sum_cycleLengthSpectrum]
    have hall_per : ∀ u : State p, u ∈ periodicPts T :=
      fun u ↦ mk_mem_periodicPts (by omega) (hper_all u)
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall_per), card_state]
  have hsum_decomp := multiset_sum_of_mem_one_or_p
    (prime_cycleLengthSpectrum_of_dvd T hp hdvd).1 (by omega : 1 ≠ p)
  rw [hsum, hcount1, mul_one] at hsum_decomp
  have hp_pow : 2 ≤ 2 ^ p := by
    have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega); simpa using this
  have hmul : Multiset.count p (cycleLengthSpectrum T) * p = 2 ^ p - 2 := by omega
  exact ⟨hdvd, hcount1, by rw [← hmul, Nat.mul_div_cancel _ (by omega)]⟩

end Papers.arxiv_2610_10967
