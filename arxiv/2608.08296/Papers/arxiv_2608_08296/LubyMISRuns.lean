module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.LubyMISBucketArrays
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Ring

/-!
# Monotone-Key Run Grouping and Strict-CREW MIS Score Evaluators (`Q`, `E`, `E_hat`)

This module proves the general monotone-key run-grouping summation theorem `sum_runs_eq_sum_keys`
and implements three strict-CREW PRAM evaluators used in the deterministic MIS bit-fixing halving
rounds:

1. `lubyMISQOnlyProg`: computes `misQ H T U` from `estW[0..lenST)`.
2. `lubyMISEOnlyProg`: computes `misE H T U` from `essV[0..lenSS)` and `outDegT`.
3. `lubyMISEhatProg`: computes `misEhat H T U r p` from `essV`, `essU`, `outDegT`, and `pArr`.

## Main definitions

- `runStartP`, `runLo`, `runHi`: run-boundary predicates and endpoints for a monotone key array.
- `lubyMISQOnlyProg`, `lubyMISEOnlyProg`, `lubyMISEhatProg`: strict-CREW PRAM score evaluators.

## Main results

- `sum_runs_eq_sum_keys`: summing any zero-at-empty functional `F` over contiguous monotone-key
  runs equals summing `F` over key fibers.
- `eval_lubyMISQOnlyProg`, `eval_lubyMISEOnlyProg`, `eval_lubyMISEhatProg`: exact strict-CREW
  specifications in linear work and `O(log n_r)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Monotone-Key Run Decomposition -/

/-- Run-start predicate for a key function `κ : ℕ → ℕ`: `true` at `i = 0` or wherever
`κ (i - 1) ≠ κ i`. -/
@[expose] def runStartP (κ : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (i = 0 ∨ κ (i - 1) ≠ κ i)

/-- `runStartP κ i = true` iff `i = 0` or `κ (i - 1) ≠ κ i`. -/
theorem runStartP_eq_true (κ : ℕ → ℕ) (i : ℕ) :
    runStartP κ i = true ↔ i = 0 ∨ κ (i - 1) ≠ κ i := by
  simp only [runStartP, decide_eq_true_eq]

/-- Start index of the `g`-th contiguous run of `κ` on `0..len-1` (`0` if out of range). -/
@[expose] def runLo (κ : ℕ → ℕ) (len g : ℕ) : ℕ :=
  ((List.range len).filter (runStartP κ)).getD g 0

/-- Exclusive end index of the `g`-th contiguous run of `κ` on `0..len-1`. -/
@[expose] def runHi (κ : ℕ → ℕ) (len g : ℕ) : ℕ :=
  if g + 1 < filterCount (runStartP κ) len then runLo κ len (g + 1) else len

/-- When `g + 1` is a valid run index, `runHi κ len g = runLo κ len (g + 1)`. -/
theorem runHi_eq_runLo {κ : ℕ → ℕ} {len g : ℕ} (h : g + 1 < filterCount (runStartP κ) len) :
    runHi κ len g = runLo κ len (g + 1) := by
  simp only [runHi, h, ite_true]

/-- For the last run (`¬ g + 1 < filterCount (runStartP κ) len`), `runHi κ len g = len`. -/
theorem runHi_eq_len {κ : ℕ → ℕ} {len g : ℕ} (h : ¬ g + 1 < filterCount (runStartP κ) len) :
    runHi κ len g = len := by
  simp only [runHi, h, ite_false]

/-- Exact `getElem` characterization of `runLo`. -/
theorem runLo_eq_getElem (κ : ℕ → ℕ) (len g : ℕ)
    (hg : g < filterCount (runStartP κ) len) :
    runLo κ len g = ((List.range len).filter (runStartP κ))[g]'hg := by
  simp only [runLo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]

/-- Every run start index is strictly less than `len`. -/
theorem runLo_lt_len (κ : ℕ → ℕ) (len g : ℕ) (hg : g < filterCount (runStartP κ) len) :
    runLo κ len g < len := by
  rw [runLo_eq_getElem κ len g hg]
  have hM := List.getElem_mem (l := (List.range len).filter (runStartP κ)) hg
  exact List.mem_range.mp (List.mem_filter.mp hM).1

private theorem runLo_pred_true (κ : ℕ → ℕ) (len g : ℕ) (hg : g < filterCount (runStartP κ) len) :
    runStartP κ (runLo κ len g) = true := by
  rw [runLo_eq_getElem κ len g hg]
  have hM := List.getElem_mem (l := (List.range len).filter (runStartP κ)) hg
  exact (List.mem_filter.mp hM).2

private theorem runLo_strictMono (κ : ℕ → ℕ) (len : ℕ) {g₁ g₂ : ℕ}
    (h12 : g₁ < g₂) (h2 : g₂ < filterCount (runStartP κ) len) :
    runLo κ len g₁ < runLo κ len g₂ := by
  have h1 : g₁ < filterCount (runStartP κ) len := lt_trans h12 h2
  rw [runLo_eq_getElem κ len g₁ h1, runLo_eq_getElem κ len g₂ h2]
  have hPw : ((List.range len).filter (runStartP κ)).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  exact List.pairwise_iff_getElem.mp hPw g₁ g₂ h1 h2 h12

private theorem runLo_zero_of_pos (κ : ℕ → ℕ) {len : ℕ} (hlen : 0 < len) :
    0 < filterCount (runStartP κ) len ∧ runLo κ len 0 = 0 := by
  have hMem : 0 ∈ (List.range len).filter (runStartP κ) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hlen, by simp [runStartP]⟩
  rcases List.mem_iff_getElem.mp hMem with ⟨g, hg, hgEq⟩
  have hPos : 0 < filterCount (runStartP κ) len := Nat.lt_of_le_of_lt (Nat.zero_le g) hg
  refine ⟨hPos, ?_⟩
  by_cases hg0 : g = 0
  · subst hg0; rw [runLo_eq_getElem κ len 0 hPos]; exact hgEq
  · have hLt := runLo_strictMono κ len (Nat.pos_of_ne_zero hg0) hg
    rw [runLo_eq_getElem κ len g hg, hgEq] at hLt
    omega

/-- Run endpoints satisfy `runLo κ len g < runHi κ len g ≤ len`. -/
theorem runLo_lt_runHi_le (κ : ℕ → ℕ) (len g : ℕ) (hg : g < filterCount (runStartP κ) len) :
    runLo κ len g < runHi κ len g ∧ runHi κ len g ≤ len := by
  unfold runHi
  split_ifs with h
  · exact ⟨runLo_strictMono κ len (Nat.lt_succ_self g) h, le_of_lt (runLo_lt_len κ len (g + 1) h)⟩
  · exact ⟨runLo_lt_len κ len g hg, le_refl len⟩

/-- Every element in the `g`-th run `[runLo g, runHi g)` has key equal to `κ (runLo g)`. -/
theorem key_eq_on_run (κ : ℕ → ℕ) (len g : ℕ) (hg : g < filterCount (runStartP κ) len)
    {i : ℕ} (h1 : runLo κ len g ≤ i) (h2 : i < runHi κ len g) :
    κ i = κ (runLo κ len g) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  induction d with
  | zero => simp
  | succ k ih =>
    have hHiLe : runHi κ len g ≤ len := (runLo_lt_runHi_le κ len g hg).2
    have hIdx : runLo κ len g + k + 1 < len := by omega
    have hNotIn : runLo κ len g + k + 1 ∉ (List.range len).filter (runStartP κ) := fun hMem ↦ by
      rcases List.mem_iff_getElem.mp hMem with ⟨g', hg', hg'Eq⟩
      change g' < filterCount (runStartP κ) len at hg'
      have hGt : runLo κ len g < runLo κ len g' := by
        rw [runLo_eq_getElem κ len g' hg', hg'Eq]; omega
      have hgLt : g < g' := by
        by_contra hLe
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hLe) with rfl | hLt'
        · omega
        · have := runLo_strictMono κ len hLt' hg; omega
      have hSucc : g + 1 < filterCount (runStartP κ) len := by omega
      have hHiEq : runHi κ len g = runLo κ len (g + 1) := by unfold runHi; simp [hSucc]
      by_cases hEq : g + 1 = g'
      · subst hEq; rw [runLo_eq_getElem κ len (g + 1) hg', hg'Eq] at hHiEq; omega
      · have := runLo_strictMono κ len (by omega : g + 1 < g') hg'
        rw [runLo_eq_getElem κ len g' hg', hg'Eq] at this; omega
    have hPFalse : runStartP κ (runLo κ len g + k + 1) = false := by
      by_contra hNotF
      have hPt : runStartP κ (runLo κ len g + k + 1) = true := by
        cases h : runStartP κ (runLo κ len g + k + 1) <;> simp_all
      exact hNotIn (List.mem_filter.mpr ⟨List.mem_range.mpr hIdx, hPt⟩)
    simp only [runStartP, decide_eq_false_iff_not, not_or, not_ne_iff] at hPFalse
    have hEqPrev : κ (runLo κ len g + k) = κ (runLo κ len g + k + 1) := by
      simpa using hPFalse.2
    rw [← Nat.add_assoc, ← hEqPrev]
    exact ih (by omega) (by omega)

/-- For monotone `κ`, distinct runs have strictly ordered keys. -/
theorem key_runLo_strictMono {κ : ℕ → ℕ} {len : ℕ}
    (hMono : ∀ i j, i ≤ j → j < len → κ i ≤ κ j)
    {g₁ g₂ : ℕ} (h12 : g₁ < g₂) (h2 : g₂ < filterCount (runStartP κ) len) :
    κ (runLo κ len g₁) < κ (runLo κ len g₂) := by
  have h1 : g₁ < filterCount (runStartP κ) len := lt_trans h12 h2
  have hLo12 := runLo_strictMono κ len h12 h2
  have hLo2Lt := runLo_lt_len κ len g₂ h2
  have hPred := runLo_pred_true κ len g₂ h2
  simp only [runStartP, decide_eq_true_eq] at hPred
  have hNe0 : runLo κ len g₂ ≠ 0 := by omega
  have hNe : κ (runLo κ len g₂ - 1) ≠ κ (runLo κ len g₂) := by
    rcases hPred with h0 | hne
    · exact absurd h0 hNe0
    · exact hne
  have hLe1 : κ (runLo κ len g₁) ≤ κ (runLo κ len g₂ - 1) :=
    hMono _ _ (by omega) (by omega)
  have hLe2 : κ (runLo κ len g₂ - 1) ≤ κ (runLo κ len g₂) :=
    hMono _ _ (by omega) hLo2Lt
  omega

/-- Every `i < len` belongs to `[runLo g, runHi g)` for some `g < filterCount (runStartP κ) len`. -/
theorem exists_run_of_lt (κ : ℕ → ℕ) {len i : ℕ} (hi : i < len) :
    ∃ g < filterCount (runStartP κ) len, runLo κ len g ≤ i ∧ i < runHi κ len g := by
  set m := filterCount (runStartP κ) len
  have h0 := runLo_zero_of_pos κ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  have hInd : ∀ t ≤ m, 0 < t →
      (i < if t < m then runLo κ len t else len) →
      ∃ g < t, runLo κ len g ≤ i ∧ i < runHi κ len g := by
    intro t ht htPos
    induction t with
    | zero => omega
    | succ k ih =>
      intro hiBound
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨0, Nat.zero_lt_one, by omega, ?_⟩
        unfold runHi; simpa using hiBound
      · by_cases hLe : runLo κ len k ≤ i
        · refine ⟨k, Nat.lt_succ_self k, hLe, ?_⟩
          unfold runHi; exact hiBound
        · rcases ih (by omega) (by omega) (by simp [show k < m by omega]; omega) with
            ⟨g, hg, h1, h2⟩
          exact ⟨g, Nat.lt_succ_of_lt hg, h1, h2⟩
  exact hInd m (le_refl m) h0.1 (by simp [hi])

/-- Master monotone-key run-grouping summation identity: for any monotone `κ` on `0..len-1`,
any finite key superset `S_keys`, and any functional `F : Finset ℕ → ℕ` with `F ∅ = 0`,
summing `F` over key fibers equals summing `F` over contiguous runs `[runLo g, runHi g)`. -/
theorem sum_runs_eq_sum_keys {κ : ℕ → ℕ} {len : ℕ}
    (hMono : ∀ i j, i ≤ j → j < len → κ i ≤ κ j)
    (S_keys : Finset ℕ) (hCov : ∀ i < len, κ i ∈ S_keys)
    (F : Finset ℕ → ℕ) (hF0 : F ∅ = 0) :
    ∑ g ∈ Finset.range (filterCount (runStartP κ) len),
      F (Finset.Ico (runLo κ len g) (runHi κ len g)) =
    ∑ x ∈ S_keys, F ((Finset.range len).filter fun i ↦ κ i = x) := by
  set m := filterCount (runStartP κ) len
  have hFiber : ∀ g < m,
      (Finset.range len).filter (fun i ↦ κ i = κ (runLo κ len g)) =
        Finset.Ico (runLo κ len g) (runHi κ len g) := fun g hg ↦ by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hKi⟩
      rcases exists_run_of_lt κ hi with ⟨g', hg', h1, h2⟩
      have hEq : κ (runLo κ len g') = κ (runLo κ len g) :=
        (key_eq_on_run κ len g' hg' h1 h2).symm.trans hKi
      have hgEq : g' = g := by
        rcases lt_trichotomy g' g with hlt | rfl | hgt
        · have := key_runLo_strictMono hMono hlt hg; omega
        · rfl
        · have := key_runLo_strictMono hMono hgt hg'; omega
      subst hgEq; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_lt_of_le h2 (runLo_lt_runHi_le κ len g hg).2, key_eq_on_run κ len g hg h1 h2⟩
  have hSplit : S_keys =
      (S_keys.filter fun x ↦ ∃ g < m, κ (runLo κ len g) = x) ∪
      (S_keys.filter fun x ↦ ¬ ∃ g < m, κ (runLo κ len g) = x) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : ∃ g < m, κ (runLo κ len g) = x <;> simp [h]
  have hDisj : Disjoint (S_keys.filter fun x ↦ ∃ g < m, κ (runLo κ len g) = x)
      (S_keys.filter fun x ↦ ¬ ∃ g < m, κ (runLo κ len g) = x) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hZero : ∑ x ∈ S_keys.filter (fun x ↦ ¬ ∃ g < m, κ (runLo κ len g) = x),
      F ((Finset.range len).filter fun i ↦ κ i = x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hNot := (Finset.mem_filter.mp hx).2
    have hEmp : (Finset.range len).filter (fun i ↦ κ i = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi hKi
      rcases exists_run_of_lt κ (Finset.mem_range.mp hi) with ⟨g, hg, h1, h2⟩
      exact hNot ⟨g, hg, (key_eq_on_run κ len g hg h1 h2).symm.trans hKi⟩
    rw [hEmp, hF0]
  rw [hSplit, Finset.sum_union hDisj, hZero, add_zero]
  refine Finset.sum_bij (fun g _ ↦ κ (runLo κ len g))
    (fun g hg ↦ Finset.mem_filter.mpr
      ⟨hCov _ (runLo_lt_len κ len g (Finset.mem_range.mp hg)),
       ⟨g, Finset.mem_range.mp hg, rfl⟩⟩)
    (fun g₁ h1 g₂ h2 hEq ↦ by
      have h1' := Finset.mem_range.mp h1
      have h2' := Finset.mem_range.mp h2
      rcases lt_trichotomy g₁ g₂ with hlt | rfl | hgt
      · have := key_runLo_strictMono hMono hlt h2'; omega
      · rfl
      · have := key_runLo_strictMono hMono hgt h1'; omega)
    (fun x hx ↦ by
      rcases (Finset.mem_filter.mp hx).2 with ⟨g, hg, hEq⟩
      exact ⟨g, Finset.mem_range.mpr hg, hEq⟩)
    (fun g hg ↦ by rw [hFiber g (Finset.mem_range.mp hg)])

/-! ### Evaluator 1: `lubyMISQOnlyProg` (`misQ H T U`) -/

/-- Strict-CREW PRAM program evaluating `misQ H T U` from sorted `estW[0..lenST)`.
Inputs: `env 0 = lenST`, `arr 0 = estW`. Output: `env 0 = misQ H T U`. -/
def lubyMISQOnlyProg : PRAMProg :=
  .seq (.allocFill 1 15 (.reg 0) (.reg 15)) <|
  .seq (.allocFill 2 15 (.reg 0)
    (.ite (.reg 15)
      (.sub (.const 1) (.eq (.load 0 (.sub (.reg 15) (.const 1))) (.load 0 (.reg 15))))
      (.const 1))) <|
  .seq (.call [.reg 0] [1, 2] [1] [3] filterProg) <|
  .seq (.allocFill 4 15 (.reg 1)
    (.sub (.ite (.lt (.add (.reg 15) (.const 1)) (.reg 1))
      (.load 3 (.add (.reg 15) (.const 1))) (.reg 0)) (.load 3 (.reg 15)))) <|
  .seq (.allocFill 5 15 (.reg 1)
    (.div (.mul (.load 4 (.reg 15)) (.sub (.load 4 (.reg 15)) (.const 1))) (.const 2))) <|
  .call [.reg 1] [5] [0] [6] prefixSumProg

/-- Exact strict-CREW specification of `lubyMISQOnlyProg`. -/
theorem eval_lubyMISQOnlyProg {w n_r lenST : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {T U : Finset (Fin n_r)} {estV : ArrId} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : lenST * lenST + 16 * (n_r + lenST + 2) < 2 ^ w)
    (he0 : s.env 0 = lenST)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hST : MISSortedST H T U lenST s.mem (s.arrEnv 0) estV) :
    ∃ s' W D R T_set,
      Eval .crew w lubyMISQOnlyProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = misQ H T U ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      W ≤ 900 * (lenST + 1) ∧
      D ≤ 400 * (Nat.clog 2 lenST + 1) + 200 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  let κ : ℕ → ℕ := fun i ↦ s.mem (s.arrEnv 0) i
  have hMono : ∀ i j, i ≤ j → j < lenST → κ i ≤ κ j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · have hLt := hST.2.1 i j hlt hj
      rcases hST.1 i (lt_trans hlt hj) with ⟨wi, vi, hwi, hvi, _⟩
      rcases hST.1 j hj with ⟨wj, vj, hwj, hvj, _⟩
      have h1 : κ i * n_r + vi.1 < κ j * n_r + vj.1 := by
        simpa [κ, hvi, hvj] using hLt
      by_contra hGt
      have hGe : κ j + 1 ≤ κ i := by omega
      have hM : (κ j + 1) * n_r ≤ κ i * n_r := Nat.mul_le_mul_right n_r hGe
      have hE : (κ j + 1) * n_r = κ j * n_r + n_r := by ring
      have := vj.isLt; omega
  have hWlt : ∀ i < lenST, κ i < n_r := fun i hi ↦ by
    rcases hST.1 i hi with ⟨w', _, hw', _⟩; simp only [κ, hw']; exact w'.isLt
  -- Step 1: `allocFill 1` (`idx[i] = i`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 1) (var := 15) (countExpr := .reg 0)
      (valExpr := .reg 15) (s := s) (WExpr.fits_reg (by rw [he0]; omega))
      (fun i hi ↦ by
        have hil : i < lenST := by simpa [he0] using hi
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A1, hs1AOth, hs1E, hs1W, hs1O, _, _⟩
  have hs1Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs1M0 : ∀ j, s1.mem (s1.arrEnv 0) j = κ j := fun j ↦ by
    rw [hs1AOth 0 (by omega)]; exact hs1Pres0 _ j hFresh0
  -- Step 2: `allocFill 2` (`isStart[i] = runStartP κ i`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 2) (var := 15) (countExpr := .reg 0)
      (valExpr := .ite (.reg 15)
        (.sub (.const 1) (.eq (.load 0 (.sub (.reg 15) (.const 1))) (.load 0 (.reg 15))))
        (.const 1))
      (s := s1) (WExpr.fits_reg (by rw [hs1E, he0]; omega))
      (fun i hi ↦ by
        have hil : i < lenST := by simpa [hs1E, he0] using hi
        refine ⟨by omega, WExpr.fits_reg (by simp; omega), ?_⟩
        split_ifs with h0
        · have hiPos : 0 < i := by
            simp only [WExpr.eval_reg, Function.update_self] at h0; omega
          have hFprev : (WExpr.load 0 (.sub (.reg 15) (.const 1))).Fits w s1.mem s1.arrEnv
              (Function.update s1.env 15 i) :=
            WExpr.fits_load (WExpr.fits_sub (WExpr.fits_reg (by simp; omega))
              (WExpr.fits_const (c := 1) (by omega)))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
                  Function.update_self, hs1M0]
                  have := hWlt (i - 1) (by omega); omega)
          have hFcur : (WExpr.load 0 (.reg 15)).Fits w s1.mem s1.arrEnv
              (Function.update s1.env 15 i) :=
            WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hs1M0]
                  have := hWlt i hil; omega)
          exact WExpr.fits_sub (WExpr.fits_const (c := 1) (by omega))
            (WExpr.fits_eq (by omega) hFprev hFcur)
        · exact WExpr.fits_const (c := 1) (by omega)) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A2, hs2AOth, hs2E, hs2W, hs2O, _, _⟩
  have hs2Pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hNA ↦ hs2O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs2Pres1 aid j fun hA ↦
        hNA (by rw [hs1Sc, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs1Pres0 aid j hNA)
  have hs2Idx : ∀ i < lenST, s2.mem (s2.arrEnv 1) i = i := fun i hi ↦ by
    rw [hs2AOth 1 (by omega), hs1A1,
      hs2Pres1 _ i (by rw [hs1Sc, hs1Nx]; exact not_allocUnder_cons_of_lt (by omega)),
      hs1W i (by rw [WExpr.eval_reg, he0]; exact hi)]
    simp
  have hs2Start : ∀ i < lenST, s2.mem (s2.arrEnv 2) i = if runStartP κ i = true then 1 else 0 :=
    fun i hi ↦ by
      rw [hs2A2, hs2W i (by rw [WExpr.eval_reg, hs1E, he0]; exact hi)]
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WExpr.eval_ite, WordBinOp.eval_sub, WordBinOp.eval_eq, Function.update_self, hs1M0,
          runStartP, decide_eq_true_eq]
      by_cases h0 : i = 0
      · simp [h0]
      · by_cases heq : κ (i - 1) = κ i <;> simp [h0, heq]
  -- Step 3: `call filterProg` → `env 1 = numRuns`, `arr 3 = rs`
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun r ↦ ([WExpr.reg 0].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD r 0
      arrEnv := fun r ↦ s2.arrEnv ([1, 2].getD r 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_0 : sc3.env 0 = lenST := by simp [sc3, hs2E, hs1E, he0]
  have hPred3 : ∀ i < lenST, decide (sc3.mem (sc3.arrEnv 1) i ≠ 0) = runStartP κ i := fun i hi ↦ by
    change decide (s2.mem (s2.arrEnv 2) i ≠ 0) = _
    rw [hs2Start i hi]; cases runStartP κ i <;> simp
  have hList3 : (List.range lenST).filter (fun i ↦ decide (sc3.mem (sc3.arrEnv 1) i ≠ 0)) =
      (List.range lenST).filter (runStartP κ) :=
    List.filter_congr fun i hi ↦ hPred3 i (List.mem_range.mp hi)
  have hCnt3 : filterCount (fun i ↦ decide (sc3.mem (sc3.arrEnv 1) i ≠ 0)) lenST =
      filterCount (runStartP κ) lenST := by
    change ((List.range lenST).filter _).length = ((List.range lenST).filter _).length
    rw [hList3]
  rcases eval_filterProg (w := w) (s := sc3) hw (by rw [hsc3_0]; omega)
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s2.scope s2.nextArr (s2.arrEnv 1) at h1
        rw [hs2AOth 1 (by omega), hs1A1, hs2Sc, hs1Sc, hs2Nx, hs1Nx] at h1
        exact not_allocUnder_cons_of_lt (by omega) h1)
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s2.scope s2.nextArr (s2.arrEnv 2) at h1
        rw [hs2A2, hs2Sc, hs2Nx] at h1; exact not_allocUnder_cons_of_lt (by omega) h1)
      (fun i hi ↦ by
        rw [hsc3_0] at hi; change s2.mem (s2.arrEnv 1) i < 2 ^ w; rw [hs2Idx i hi]; omega)
      (fun i hi ↦ by
        rw [hsc3_0] at hi; change s2.mem (s2.arrEnv 2) i ≤ 1
        rw [hs2Start i hi]; split_ifs <;> omega) with
    ⟨sb3, W3, D3, _, _, hEb3, _, _, hsb3A0, hTb3, _, hsb3E0, hsb3Mem, hW3, hD3⟩
  have hCall3 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [1, 2])
    (retRegs := [1]) (retArrs := [3]) (body := filterProg) (s := s2)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs2E, hs1E, he0]; omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [1] ((List.range 1).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [3] ((List.range 1).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  set numRuns := filterCount (runStartP κ) lenST
  have hNumLe : numRuns ≤ lenST := filterCount_le (runStartP κ) lenST
  have hs3E0 : s3.env 0 = lenST := by simp [s3, List.range_one, hs2E, hs1E, he0]
  have hs3E1 : s3.env 1 = numRuns := by
    simp only [s3, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_self]
    rw [hsb3E0, hsc3_0, hCnt3]
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦
      Eval.mem_eq_of_not_writes hEb3 fun hT ↦ hNA (AllocUnder.of_child (hTb3 aid j hT))
  have hs3Rs : ∀ g < numRuns, s3.mem (s3.arrEnv 3) g = runLo κ lenST g := fun g hg ↦ by
    have hA3 : s3.arrEnv 3 = sb3.arrEnv 0 := by simp [s3, List.range_one]
    rw [hA3]; change sb3.mem (sb3.arrEnv 0) g = _
    have hg' : g < filterCount (fun i ↦ decide (sc3.mem (sc3.arrEnv 1) i ≠ 0)) (sc3.env 0) := by
      rw [hsc3_0, hCnt3]; exact hg
    rw [hsb3Mem g hg']
    have hEq : ((List.range (sc3.env 0)).filter
        (fun i ↦ decide (sc3.mem (sc3.arrEnv 1) i ≠ 0)))[g]'hg' = runLo κ lenST g := by
      rw [runLo_eq_getElem κ lenST g hg]; simp only [hsc3_0, hList3]; rfl
    rw [hEq]; exact hs2Idx _ (runLo_lt_len κ lenST g hg)
  -- Step 4: `allocFill 4` (`lenG[g] = runHi g - runLo g`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 4) (var := 15) (countExpr := .reg 1)
      (valExpr := .sub (.ite (.lt (.add (.reg 15) (.const 1)) (.reg 1))
        (.load 3 (.add (.reg 15) (.const 1))) (.reg 0)) (.load 3 (.reg 15)))
      (s := s3) (WExpr.fits_reg (by rw [hs3E1]; omega))
      (fun g hg ↦ by
        have hgn : g < numRuns := by simpa [hs3E1] using hg
        have hFG1 : (WExpr.add (.reg 15) (.const 1)).Fits w s3.mem s3.arrEnv
            (Function.update s3.env 15 g) :=
          WExpr.fits_add (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (c := 1) (by omega))
            (by simp; omega)
        have hFLt : (WExpr.lt (.add (.reg 15) (.const 1)) (.reg 1)).Fits w s3.mem s3.arrEnv
            (Function.update s3.env 15 g) :=
          WExpr.fits_lt (by omega) hFG1 (WExpr.fits_reg (by simp [hs3E1]; omega))
        have hFIte : (WExpr.ite (.lt (.add (.reg 15) (.const 1)) (.reg 1))
            (.load 3 (.add (.reg 15) (.const 1))) (.reg 0)).Fits w s3.mem s3.arrEnv
            (Function.update s3.env 15 g) := by
          refine ⟨hFLt, ?_⟩
          split_ifs with hcond
          · have hSucc : g + 1 < numRuns := by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt,
                  WordBinOp.eval_add, Function.update_self,
                  Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs3E1] at hcond
              by_contra hNot; simp [hNot] at hcond
            exact WExpr.fits_load hFG1 (by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, hs3Rs (g + 1) hSucc]
              have := runLo_lt_len κ lenST (g + 1) hSucc; omega)
          · exact WExpr.fits_reg (by simp [hs3E0]; omega)
        have hFLo : (WExpr.load 3 (.reg 15)).Fits w s3.mem s3.arrEnv
            (Function.update s3.env 15 g) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs3Rs g hgn]
                have := runLo_lt_len κ lenST g hgn; omega)
        exact ⟨by omega, WExpr.fits_sub hFIte hFLo⟩) with
    ⟨s4, hE4, hs4Sc, hs4Nx, hs4A4, hs4AOth, hs4E, hs4W, hs4O, _, _⟩
  have hs4Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦ hs4O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs4LenG : ∀ g < numRuns, s4.mem (s4.arrEnv 4) g = runHi κ lenST g - runLo κ lenST g :=
    fun g hg ↦ by
      rw [hs4A4, hs4W g (by rw [WExpr.eval_reg, hs3E1]; exact hg)]
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WExpr.eval_ite, WordBinOp.eval_sub, WordBinOp.eval_lt, WordBinOp.eval_add,
          Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), hs3E1, hs3E0, hs3Rs g hg, runHi]
      by_cases hS : g + 1 < numRuns
      · simp [hS, numRuns, hs3Rs (g + 1) hS]
      · simp [hS, numRuns]
  -- Step 5: `allocFill 5` (`pair[g] = lenG[g] * (lenG[g] - 1) / 2`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 5) (var := 15) (countExpr := .reg 1)
      (valExpr := .div (.mul (.load 4 (.reg 15)) (.sub (.load 4 (.reg 15)) (.const 1))) (.const 2))
      (s := s4) (WExpr.fits_reg (by rw [hs4E, hs3E1]; omega))
      (fun g hg ↦ by
        have hgn : g < numRuns := by simpa [hs4E, hs3E1] using hg
        have hLgLe : s4.mem (s4.arrEnv 4) g ≤ lenST := by
          rw [hs4LenG g hgn]; have := (runLo_lt_runHi_le κ lenST g hgn).2; omega
        have hF4 : (WExpr.load 4 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 g) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; omega)
        have hFSub : (WExpr.sub (.load 4 (.reg 15)) (.const 1)).Fits w s4.mem s4.arrEnv
            (Function.update s4.env 15 g) :=
          WExpr.fits_sub hF4 (WExpr.fits_const (c := 1) (by omega))
        have hProdLe : s4.mem (s4.arrEnv 4) g * (s4.mem (s4.arrEnv 4) g - 1) ≤ lenST * lenST :=
          Nat.mul_le_mul hLgLe (by omega)
        exact ⟨by omega, WExpr.fits_div
          (WExpr.fits_mul hF4 hFSub (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WordBinOp.eval_sub, Function.update_self]; omega))
          (WExpr.fits_const (c := 2) (by omega)) (by simp)⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A5, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ hs5O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 6: `call prefixSumProg` on `pair[0..numRuns)` → `env 0 = misQ H T U`
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun r ↦ ([WExpr.reg 1].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD r 0
      arrEnv := fun r ↦ s5.arrEnv ([5].getD r 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hsc6_0 : sc6.env 0 = numRuns := by simp [sc6, hs5E, hs4E, hs3E1]
  have hSumQ : ∑ g ∈ Finset.range numRuns, sc6.mem (sc6.arrEnv 0) g = misQ H T U := by
    have hTerm : ∀ g < numRuns, sc6.mem (sc6.arrEnv 0) g =
        (Finset.Ico (runLo κ lenST g) (runHi κ lenST g)).card *
        ((Finset.Ico (runLo κ lenST g) (runHi κ lenST g)).card - 1) / 2 := fun g hg ↦ by
      change s5.mem (s5.arrEnv 5) g = _
      rw [hs5A5, hs5W g (by rw [WExpr.eval_reg, hs4E, hs3E1]; exact hg)]
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_div, WordBinOp.eval_mul, WordBinOp.eval_sub, Function.update_self,
          hs4LenG g hg, Nat.card_Ico]
    rw [Finset.sum_congr rfl fun g hg ↦ hTerm g (Finset.mem_range.mp hg)]
    have hCov : ∀ i < lenST, κ i ∈ T.image Fin.val := fun i hi ↦ by
      rcases hST.1 i hi with ⟨w', _, hw', _, hwT, _⟩
      exact Finset.mem_image.mpr ⟨w', hwT, hw'.symm⟩
    rw [sum_runs_eq_sum_keys hMono (T.image Fin.val) hCov (fun I ↦ I.card * (I.card - 1) / 2)
      (by simp)]
    rw [Finset.sum_image fun a _ b _ h ↦ Fin.ext h]
    refine Finset.sum_congr rfl fun w' hw'T ↦ ?_
    have hCardEq : ((Finset.range lenST).filter fun i ↦ κ i = w'.1).card = misInDeg H U w' := by
      refine Finset.card_bij
        (fun i hi ↦
          have hEx := hST.1 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          ⟨s.mem estV i, by rcases hEx with ⟨_, v, _, hv, _⟩; rw [hv]; exact v.isLt⟩)
        (fun i hi ↦ by
          rcases Finset.mem_filter.mp hi with ⟨hiR, hKi⟩
          rcases hST.1 i (Finset.mem_range.mp hiR) with ⟨w0, v0, hw0, hv0, _, hvU, hori⟩
          have hwEq : w0 = w' := Fin.ext (hw0.symm.trans hKi)
          subst hwEq
          have hvEq : (⟨s.mem estV i, by rw [hv0]; exact v0.isLt⟩ : Fin n_r) = v0 := Fin.ext hv0
          rw [hvEq]; exact Finset.mem_filter.mpr ⟨hvU, hori⟩)
        (fun i₁ h1 i₂ h2 hEq ↦ by
          rcases Finset.mem_filter.mp h1 with ⟨h1R, hK1⟩
          rcases Finset.mem_filter.mp h2 with ⟨h2R, hK2⟩
          have hvEq : s.mem estV i₁ = s.mem estV i₂ := by
            have := congrArg Fin.val hEq; simpa using this
          rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
          · have := hST.2.1 i₁ i₂ hlt (Finset.mem_range.mp h2R)
            simp only [κ] at hK1 hK2; rw [hK1, hK2, hvEq] at this; omega
          · rfl
          · have := hST.2.1 i₂ i₁ hgt (Finset.mem_range.mp h1R)
            simp only [κ] at hK1 hK2; rw [hK1, hK2, hvEq] at this; omega)
        (fun v hv ↦ by
          rcases Finset.mem_filter.mp hv with ⟨hvU, hori⟩
          rcases hST.2.2 w' hw'T v hvU hori with ⟨i, hi, hwi, hvi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hwi⟩, Fin.ext hvi⟩)
    rw [hCardEq]
  have hQLe : misQ H T U ≤ lenST * lenST := by
    have hA : misA H T U = lenST := hST.len_eq_misA.symm
    calc misQ H T U
        ≤ ∑ w' ∈ T, misInDeg H U w' * misInDeg H U w' :=
          Finset.sum_le_sum fun w' _ ↦
            le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
      _ ≤ ∑ w' ∈ T, misInDeg H U w' * lenST := Finset.sum_le_sum fun w' hw' ↦
          Nat.mul_le_mul_left _ (hA ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw')
      _ = misA H T U * lenST := by rw [← Finset.sum_mul]; rfl
      _ = lenST * lenST := by rw [hA]
  rcases eval_prefixSumProg (w := w) (s := sc6) hw (by rw [hsc6_0]; omega)
      (by rw [hsc6_0, hSumQ]; omega) with
    ⟨sb6, W6, D6, _, _, hEb6, _, _, _, hTb6, _, hsb6E0, _, hW6, hD6⟩
  have hCall6 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [5])
    (retRegs := [0]) (retArrs := [6]) (body := prefixSumProg) (s := s5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs5E, hs4E, hs3E1]; omega)) hEb6
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [0] ((List.range 1).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [6] ((List.range 1).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  have hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb6 fun hT ↦
        hNA (by have h1 := AllocUnder.of_child (hTb6 aid j hT)
                rw [hs5Sc, hs4Sc] at h1
                change AllocUnder s2.scope _ aid at h1
                rw [hs2Sc, hs1Sc] at h1
                exact AllocUnder.mono (by
                  rw [hs5Nx, hs4Nx]; change s.nextArr ≤ s2.nextArr + 1 + 1 + 1; omega) h1)).trans
      ((hs5Pres4 aid j fun hA ↦ hNA (by
        rw [hs4Sc] at hA; change AllocUnder s2.scope _ aid at hA; rw [hs2Sc, hs1Sc] at hA
        exact AllocUnder.mono (by
          rw [hs4Nx]; change s.nextArr ≤ s2.nextArr + 1 + 1; omega) hA)).trans
      ((hs4Pres3 aid j fun hA ↦ hNA (by
        change AllocUnder s2.scope (s2.nextArr + 1) aid at hA
        rw [hs2Sc, hs1Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans
      ((hs3Pres2 aid j fun hA ↦ hNA (by
        rw [hs2Sc, hs1Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans (hs2Pres0 aid j hNA))))
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISQOnlyProg s s6 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hCall3 (Eval.seq hE4 (Eval.seq hE5 hCall6))))⟩
  refine ⟨s6, _, _, Rall, Tall, hAll,
    by change s5.scope = s.scope; rw [hs5Sc, hs4Sc]; exact hs2Sc.trans hs1Sc,
    by change s.nextArr < s5.nextArr + 1; rw [hs5Nx, hs4Nx]
       change s.nextArr < s2.nextArr + 1 + 1 + 1 + 1; omega,
    by simp only [s6, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_self]
       rw [hsb6E0, hsc6_0, hSumQ],
    hs6Pres0, ?_, ?_⟩
  · rw [hsc3_0] at hW3; rw [hsc6_0] at hW6
    have hL0 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = lenST := he0
    have hL1 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = lenST := by
      rw [WExpr.eval_reg, hs1E, he0]
    have hL3 : (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = numRuns := hs3E1
    have hL4 : (WExpr.reg 1).eval w s4.mem s4.arrEnv s4.env = numRuns := by
      rw [WExpr.eval_reg, hs4E, hs3E1]
    rw [hL0, hL1, hL3, hL4]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hMs : max 1 lenST ≤ lenST + 1 := max_le (by omega) (by omega)
    have hMr : max 1 numRuns ≤ lenST + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc3_0] at hD3; rw [hsc6_0] at hD6
    have hC : Nat.clog 2 numRuns ≤ Nat.clog 2 lenST := Nat.clog_mono_right 2 hNumLe
    simp
    omega

/-! ### Evaluator 2: `lubyMISEOnlyProg` (`misE H T U`) -/

/-- Strict-CREW PRAM program evaluating `misE H T U` from `essV[0..lenSS)` and `outDegT`.
Inputs: `env 0 = lenSS`, `arr 0 = essV`, `arr 1 = outDegT`. Output: `env 0 = misE H T U`. -/
def lubyMISEOnlyProg : PRAMProg :=
  .seq (.allocFill 2 15 (.reg 0) (.load 1 (.load 0 (.reg 15)))) <|
  .call [.reg 0] [2] [0] [3] prefixSumProg

/-- Exact strict-CREW specification of `lubyMISEOnlyProg`. -/
theorem eval_lubyMISEOnlyProg {w n_r lenSS : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {T U : Finset (Fin n_r)} {essU : ArrId} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : n_r * lenSS + 16 * (n_r + lenSS + 2) < 2 ^ w)
    (he0 : s.env 0 = lenSS)
    (hSS : MISDirectedSS H U lenSS s.mem (s.arrEnv 0) essU)
    (hOutDeg : ∀ v : Fin n_r, s.mem (s.arrEnv 1) v.1 = misOutDegT H T v) :
    ∃ s' W D R T_set,
      Eval .crew w lubyMISEOnlyProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = misE H T U ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      W ≤ 400 * (lenSS + 1) ∧
      D ≤ 180 * (Nat.clog 2 lenSS + 1) + 50 := by
  have hOutLeN : ∀ v : Fin n_r, misOutDegT H T v ≤ n_r := fun v ↦
    le_trans (Finset.card_le_univ _) (by simp)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 2) (var := 15) (countExpr := .reg 0)
      (valExpr := .load 1 (.load 0 (.reg 15))) (s := s)
      (WExpr.fits_reg (by rw [he0]; omega))
      (fun i hi ↦ by
        have hil : i < lenSS := by simpa [he0] using hi
        rcases hSS.1 i hil with ⟨v, _, hv, _⟩
        have hF0 : (WExpr.load 0 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hv]; have := v.isLt; omega)
        exact ⟨by omega, WExpr.fits_load hF0
          (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hv, hOutDeg v]
              have := hOutLeN v; omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A2, _, hs1E, hs1W, hs1O, _, _⟩
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun r ↦ ([WExpr.reg 0].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD r 0
      arrEnv := fun r ↦ s1.arrEnv ([2].getD r 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = lenSS := by simp [sc2, hs1E, he0]
  have hSumE : ∑ i ∈ Finset.range lenSS, sc2.mem (sc2.arrEnv 0) i = misE H T U := by
    have hEq : ∑ i ∈ Finset.range lenSS, sc2.mem (sc2.arrEnv 0) i =
        ∑ i ∈ Finset.range lenSS,
          if h : s.mem (s.arrEnv 0) i < n_r ∧ s.mem essU i < n_r then
            misOutDegT H T ⟨s.mem (s.arrEnv 0) i, h.1⟩ else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hil := Finset.mem_range.mp hi
      rcases hSS.1 i hil with ⟨v, u, hv, hu, _⟩
      have h1 : s.mem (s.arrEnv 0) i < n_r := by rw [hv]; exact v.isLt
      have h2 : s.mem essU i < n_r := by rw [hu]; exact u.isLt
      change s1.mem (s1.arrEnv 2) i = _
      rw [hs1A2, hs1W i (by rw [WExpr.eval_reg, he0]; exact hil)]
      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h1, h2, and_self,
          ↓reduceDIte]
      have hVeq : (⟨s.mem (s.arrEnv 0) i, h1⟩ : Fin n_r) = v := Fin.ext hv
      rw [hVeq, hv, hOutDeg v]
    rw [hEq, hSS.sum_eq (fun v _ ↦ misOutDegT H T v)]
    simp only [misE_eq_sum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hELe : misE H T U ≤ n_r * lenSS := by
    rw [← hSumE]
    calc ∑ i ∈ Finset.range lenSS, sc2.mem (sc2.arrEnv 0) i
        ≤ ∑ _i ∈ Finset.range lenSS, n_r := Finset.sum_le_sum fun i hi ↦ by
            have hil := Finset.mem_range.mp hi
            rcases hSS.1 i hil with ⟨v, _, hv, _⟩
            change s1.mem (s1.arrEnv 2) i ≤ n_r
            rw [hs1A2, hs1W i (by rw [WExpr.eval_reg, he0]; exact hil)]
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hv, hOutDeg v]
            exact hOutLeN v
      _ = lenSS * n_r := by simp
      _ = n_r * lenSS := mul_comm _ _
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by rw [hsc2_0, hSumE]; omega) with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, _, hTb2, _, hsb2E0, _, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [2])
    (retRegs := [0]) (retArrs := [3]) (body := prefixSumProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs1E, he0]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [0] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [3] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  refine ⟨s2, _, _, _, _, Eval.seq hE1 hCall2, hs1Sc, by change s.nextArr < s1.nextArr + 1; omega,
    by simp only [s2, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_self]
       rw [hsb2E0, hsc2_0, hSumE],
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb2 fun hT ↦
        hNA (AllocUnder.mono (by omega) (hs1Sc ▸ AllocUnder.of_child (hTb2 aid j hT)))).trans
        (hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))),
    ?_, ?_⟩
  · rw [hsc2_0] at hW2
    have hL0 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = lenSS := he0
    rw [hL0]
    simp only [WExpr.cost_reg, WExpr.cost_load, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
    have hMl : max 1 lenSS ≤ lenSS + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc2_0] at hD2
    simp
    omega

/-! ### Evaluator 3: `lubyMISEhatProg` (`misEhat H T U r p`) -/

/-- Strict-CREW PRAM program evaluating `misEhat H T U r p` from `essV`, `essU`, `outDegT`, `pArr`.
Inputs: `env 0 = lenSS`, `env 1 = 2^r` (`≥ 1`), `arr 0 = essV`, `arr 1 = essU`, `arr 2 = outDegT`,
`arr 3 = pArr`. Output: `env 0 = misEhat H T U r p`. -/
def lubyMISEhatProg : PRAMProg :=
  .seq (.allocFill 4 15 (.reg 0)
    (.mul (.load 2 (.load 0 (.reg 15)))
      (.ite (.eq (.div (.load 0 (.reg 15)) (.reg 1)) (.div (.load 1 (.reg 15)) (.reg 1)))
        (.mul (.const 2) (.eq (.load 3 (.load 0 (.reg 15))) (.load 3 (.load 1 (.reg 15)))))
        (.const 1)))) <|
  .call [.reg 0] [4] [0] [5] prefixSumProg

/-- Exact strict-CREW specification of `lubyMISEhatProg`. -/
theorem eval_lubyMISEhatProg {w n_r lenSS r : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {T U : Finset (Fin n_r)} {p : Fin n_r → ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 2 * n_r * lenSS + 2 ^ r + 16 * (n_r + lenSS + 2) < 2 ^ w)
    (he0 : s.env 0 = lenSS) (he1 : s.env 1 = 2 ^ r)
    (hSS : MISDirectedSS H U lenSS s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hOutDeg : ∀ v : Fin n_r, s.mem (s.arrEnv 2) v.1 = misOutDegT H T v)
    (hpVal : ∀ v : Fin n_r, s.mem (s.arrEnv 3) v.1 = p v)
    (hp01 : ∀ v : Fin n_r, p v ≤ 1) :
    ∃ s' W D R T_set,
      Eval .crew w lubyMISEhatProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = misEhat H T U r p ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      W ≤ 450 * (lenSS + 1) ∧
      D ≤ 180 * (Nat.clog 2 lenSS + 1) + 60 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hPowPos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hOutLeN : ∀ v : Fin n_r, misOutDegT H T v ≤ n_r := fun v ↦
    le_trans (Finset.card_le_univ _) (by simp)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 4) (var := 15) (countExpr := .reg 0)
      (valExpr := .mul (.load 2 (.load 0 (.reg 15)))
        (.ite (.eq (.div (.load 0 (.reg 15)) (.reg 1)) (.div (.load 1 (.reg 15)) (.reg 1)))
          (.mul (.const 2) (.eq (.load 3 (.load 0 (.reg 15))) (.load 3 (.load 1 (.reg 15)))))
          (.const 1)))
      (s := s) (WExpr.fits_reg (by rw [he0]; omega))
      (fun i hi ↦ by
        have hil : i < lenSS := by simpa [he0] using hi
        rcases hSS.1 i hil with ⟨v, u, hv, hu, _⟩
        have hF0 : (WExpr.load 0 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hv]; have := v.isLt; omega)
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hu]; have := u.isLt; omega)
        have hFr1 : (WExpr.reg 1).Fits w s.mem s.arrEnv (Function.update s.env 15 i) :=
          WExpr.fits_reg (by simp [he1]; omega)
        have hFOut : (WExpr.load 2 (.load 0 (.reg 15))).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_load hF0 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hv,
                hOutDeg v]; have := hOutLeN v; omega)
        have hFCond : (WExpr.eq (.div (.load 0 (.reg 15)) (.reg 1))
            (.div (.load 1 (.reg 15)) (.reg 1))).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_eq (by omega)
            (WExpr.fits_div hF0 hFr1 (by simp [he1]))
            (WExpr.fits_div hF1 hFr1 (by simp [he1]))
        have hFpV : (WExpr.load 3 (.load 0 (.reg 15))).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_load hF0 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hv,
                hpVal v]; have := hp01 v; omega)
        have hFpU : (WExpr.load 3 (.load 1 (.reg 15))).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_load hF1 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hu,
                hpVal u]; have := hp01 u; omega)
        have hFIte : (WExpr.ite
            (.eq (.div (.load 0 (.reg 15)) (.reg 1)) (.div (.load 1 (.reg 15)) (.reg 1)))
            (.mul (.const 2) (.eq (.load 3 (.load 0 (.reg 15))) (.load 3 (.load 1 (.reg 15)))))
            (.const 1)).Fits w s.mem s.arrEnv (Function.update s.env 15 i) := by
          refine ⟨hFCond, ?_⟩
          split_ifs
          · exact WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
              (WExpr.fits_eq (by omega) hFpV hFpU)
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                  WordBinOp.eval_eq, Function.update_self]
                  split_ifs <;> omega)
          · exact WExpr.fits_const (c := 1) (by omega)
        exact ⟨by omega, WExpr.fits_mul hFOut hFIte (by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
              WExpr.eval_ite, WordBinOp.eval_eq, WordBinOp.eval_div, WordBinOp.eval_mul,
              Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), he1, hv, hu,
              hOutDeg v, hpVal v, hpVal u]
          have hOut := hOutLeN v
          have hFac : (if (if v.1 / 2 ^ r = u.1 / 2 ^ r then 1 else 0) ≠ 0 then
              2 * if p v = p u then 1 else 0 else 1) ≤ 2 := by split_ifs <;> omega
          have hP : misOutDegT H T v *
              (if (if v.1 / 2 ^ r = u.1 / 2 ^ r then 1 else 0) ≠ 0 then
                2 * if p v = p u then 1 else 0 else 1) ≤ n_r * 2 :=
            Nat.mul_le_mul hOut hFac
          have h2n : n_r * 2 ≤ 2 * n_r * lenSS := by
            have h1 : 1 ≤ lenSS := by omega
            have h2 := Nat.mul_le_mul_left (2 * n_r) h1
            omega
          omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A4, _, hs1E, hs1W, hs1O, _, _⟩
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun q ↦ ([WExpr.reg 0].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD q 0
      arrEnv := fun q ↦ s1.arrEnv ([4].getD q 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = lenSS := by simp [sc2, hs1E, he0]
  have hSumEhat : ∑ i ∈ Finset.range lenSS, sc2.mem (sc2.arrEnv 0) i = misEhat H T U r p := by
    have hEq : ∑ i ∈ Finset.range lenSS, sc2.mem (sc2.arrEnv 0) i =
        ∑ i ∈ Finset.range lenSS,
          if h : s.mem (s.arrEnv 0) i < n_r ∧ s.mem (s.arrEnv 1) i < n_r then
            let v : Fin n_r := ⟨s.mem (s.arrEnv 0) i, h.1⟩
            let u : Fin n_r := ⟨s.mem (s.arrEnv 1) i, h.2⟩
            misOutDegT H T v *
              (if v.1 / 2 ^ r ≠ u.1 / 2 ^ r then 1 else if p v = p u then 2 else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hil := Finset.mem_range.mp hi
      rcases hSS.1 i hil with ⟨v, u, hv, hu, _⟩
      have h1 : s.mem (s.arrEnv 0) i < n_r := by rw [hv]; exact v.isLt
      have h2 : s.mem (s.arrEnv 1) i < n_r := by rw [hu]; exact u.isLt
      change s1.mem (s1.arrEnv 4) i = _
      rw [hs1A4, hs1W i (by rw [WExpr.eval_reg, he0]; exact hil)]
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WExpr.eval_ite, WordBinOp.eval_mul, WordBinOp.eval_eq, WordBinOp.eval_div,
          Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), he1, h1, h2,
          and_self, ↓reduceDIte]
      simp only [hv, hu, hOutDeg v, hpVal v, hpVal u]
      by_cases hDiv : v.1 / 2 ^ r = u.1 / 2 ^ r <;> by_cases hpEq : p v = p u <;> simp [hDiv, hpEq]
    rw [hEq, hSS.sum_eq (fun v u ↦
      misOutDegT H T v * (if v.1 / 2 ^ r ≠ u.1 / 2 ^ r then 1 else if p v = p u then 2 else 0))]
    rfl
  have hEhatLe : misEhat H T U r p ≤ 2 * n_r * lenSS := by
    rw [← hSumEhat]
    calc ∑ i ∈ Finset.range lenSS, sc2.mem (sc2.arrEnv 0) i
        ≤ ∑ _i ∈ Finset.range lenSS, (2 * n_r) := Finset.sum_le_sum fun i hi ↦ by
            have hil := Finset.mem_range.mp hi
            rcases hSS.1 i hil with ⟨v, u, hv, hu, _⟩
            change s1.mem (s1.arrEnv 4) i ≤ 2 * n_r
            rw [hs1A4, hs1W i (by rw [WExpr.eval_reg, he0]; exact hil)]
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WExpr.eval_ite, WordBinOp.eval_mul, WordBinOp.eval_eq, WordBinOp.eval_div,
                Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), he1, hv, hu,
                hOutDeg v, hpVal v, hpVal u]
            have hOut := hOutLeN v
            have hFac : (if (if v.1 / 2 ^ r = u.1 / 2 ^ r then 1 else 0) ≠ 0 then
                2 * if p v = p u then 1 else 0 else 1) ≤ 2 := by split_ifs <;> omega
            have hP := Nat.mul_le_mul hOut hFac
            omega
      _ = lenSS * (2 * n_r) := by simp
      _ = 2 * n_r * lenSS := mul_comm _ _
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by rw [hsc2_0, hSumEhat]; omega) with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, _, hTb2, _, hsb2E0, _, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [4])
    (retRegs := [0]) (retArrs := [5]) (body := prefixSumProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs1E, he0]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [0] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [5] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  refine ⟨s2, _, _, _, _, Eval.seq hE1 hCall2, hs1Sc, by change s.nextArr < s1.nextArr + 1; omega,
    by simp only [s2, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_self]
       rw [hsb2E0, hsc2_0, hSumEhat],
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb2 fun hT ↦
        hNA (AllocUnder.mono (by omega) (hs1Sc ▸ AllocUnder.of_child (hTb2 aid j hT)))).trans
        (hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))),
    ?_, ?_⟩
  · rw [hsc2_0] at hW2
    have hL0 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = lenSS := he0
    rw [hL0]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hMl : max 1 lenSS ≤ lenSS + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc2_0] at hD2
    simp
    omega

end Papers.arxiv_2608_08296
