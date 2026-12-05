module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nazmul Alam Shanto, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Permutation Matching Under Parikh Budgets: Linear-Time Detection,
   Packing, and Disjoint Selection", arXiv:2601.09577, https://arxiv.org/abs/2601.09577.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09577.Prelims

/-!
# MFSP: Maximum Feasible Substring under Pattern Supply

This module formalizes Section 4 (`sec:mfsp`, `main.tex:399-565`) of Shanto, Rahat, and Hasan,
*Permutation Matching Under Parikh Budgets: Linear-Time Detection, Packing, and Disjoint Selection*
(`arXiv:2601.09577`).

## Main definitions

* `Papers.arxiv_2601_09577.violCountOn` and `violCount`: violation counter
  `|{c ∈ Σ : cnt(c) > sup(c)}|` (`main.tex:437`).
* `Papers.arxiv_2601_09577.MfspState`: maintained two-pointer state `(cnt, viol, ℓ, L⋆, ℓ⋆, r⋆)`
  of Algorithm 2 (`alg:mfsp`, `main.tex:442-478`).
* `Papers.arxiv_2601_09577.mfspRun` and `mfspSubstr`: Algorithm 2 execution and recovered optimal
  substring `T[ℓ⋆..r⋆]`.

## Main results

* `mfsp_feasible`: the substring returned by Algorithm 2 is supply-feasible.
* `mfsp_length_eq`: the returned substring has length `L⋆`, with valid endpoints `(ℓ⋆, r⋆)`
  (and `(0, -1)` when `L⋆ = 0`).
* `mfsp_optimal` and `mfsp_optimal_isInfix` (Theorem 3, `thm:mfsp-correct`, `main.tex:508-511`):
  every feasible substring of `T` has length at most `L⋆`.
* `mfsp_correct`: combined statement of Theorem 3 (`thm:mfsp-correct`).
* `mfsp_left_le_length`: total left-pointer advancements across all iterations are at most `n`
  (two-pointer amortization invariant, `main.tex:553-555`).
-/

public section

namespace Papers.arxiv_2601_09577

/-- Maintained state of Algorithm 2 (`alg:mfsp`, `main.tex:442-478`). -/
@[ext]
structure MfspState (α : Type*) where
  /-- Current window symbol counts `cnt(c)` for `T[left..r]`. -/
  cnt : α → ℕ
  /-- Number of symbols `c` currently violating `cnt(c) > sup(c)`. -/
  viol : ℕ
  /-- Current left endpoint `ℓ`. -/
  left : ℕ
  /-- Maximum feasible substring length `L⋆` found so far. -/
  bestLen : ℕ
  /-- Left endpoint `ℓ⋆` of the best feasible substring found so far. -/
  bestStart : ℕ
  /-- Right endpoint `r⋆` (initialized to `-1` for the empty substring) of the best feasible
  substring found so far. -/
  bestEnd : ℤ

section ViolationCounter

variable {α : Type*}

/-- Violation counter restricted to a finite symbol set `U`: `|{c ∈ U : cnt(c) > sup(c)}|`. -/
def violCountOn (U : Finset α) (sup cnt : α → ℕ) : ℕ :=
  (U.filter fun c : α ↦ sup c < cnt c).card

/-- Full-alphabet violation counter `viol = |{c ∈ Σ : cnt(c) > sup(c)}|` (`main.tex:437`). -/
def violCount [Fintype α] (sup cnt : α → ℕ) : ℕ :=
  violCountOn Finset.univ sup cnt

theorem violCountOn_eq_zero_iff (U : Finset α) (sup cnt : α → ℕ) :
    violCountOn U sup cnt = 0 ↔ ∀ c ∈ U, cnt c ≤ sup c := by
  simp [violCountOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem violCount_eq_zero_iff [Fintype α] (sup cnt : α → ℕ) :
    violCount sup cnt = 0 ↔ ∀ c : α, cnt c ≤ sup c := by
  simp [violCount, violCountOn_eq_zero_iff]

@[simp]
theorem violCountOn_zero (U : Finset α) (sup : α → ℕ) : violCountOn U sup (fun _ ↦ 0) = 0 := by
  rw [violCountOn_eq_zero_iff]
  intro c _
  exact Nat.zero_le _

theorem violCountOn_le_card (U : Finset α) (sup cnt : α → ℕ) : violCountOn U sup cnt ≤ U.card :=
  Finset.card_filter_le _ _

/-- Incrementing `cnt(c)` by `1` for `c ∈ U` increases `violCountOn U` by `1` iff `cnt(c)` crosses
from `≤ sup(c)` to `> sup(c)` (`main.tex:455-459`). -/
theorem violCountOn_update_inc [DecidableEq α] {U : Finset α} (sup cnt : α → ℕ) {c : α}
    (hcU : c ∈ U) :
    violCountOn U sup (Function.update cnt c (cnt c + 1)) =
      if cnt c ≤ sup c ∧ sup c < cnt c + 1 then violCountOn U sup cnt + 1
      else violCountOn U sup cnt := by
  let S := U.filter fun a : α ↦ sup a < cnt a
  let S' := U.filter fun a : α ↦ sup a < Function.update cnt c (cnt c + 1) a
  change S'.card = if cnt c ≤ sup c ∧ sup c < cnt c + 1 then S.card + 1 else S.card
  have hother : ∀ a : α, a ≠ c → (a ∈ S' ↔ a ∈ S) := by
    intro a ha
    simp only [S, S', Finset.mem_filter, Function.update_of_ne ha]
  by_cases hcross : cnt c ≤ sup c ∧ sup c < cnt c + 1
  · have hcNot : c ∉ S := by
      simp only [S, Finset.mem_filter]
      omega
    have hEq : S' = insert c S := by
      ext a
      by_cases hac : a = c
      · subst hac
        simp [S', hcU, hcross.2]
      · simp [Finset.mem_insert, hac, hother a hac]
    rw [ite_eq_left hcross, hEq, Finset.card_insert_of_notMem hcNot]
  · have hEq : S' = S := by
      ext a
      by_cases hac : a = c
      · subst hac
        simp only [S, S', Finset.mem_filter, Function.update_self]
        constructor <;> rintro ⟨haU, h⟩ <;> exact ⟨haU, by omega⟩
      · exact hother a hac
    rw [ite_eq_right hcross, hEq]

/-- Decrementing `cnt(d)` by `1` for `d ∈ U` decreases `violCountOn U` by `1` iff `cnt(d)` crosses
from `> sup(d)` to `≤ sup(d)` (`main.tex:463-467`). -/
theorem violCountOn_update_dec [DecidableEq α] {U : Finset α} (sup cnt : α → ℕ) {d : α}
    (hdU : d ∈ U) :
    violCountOn U sup (Function.update cnt d (cnt d - 1)) =
      if sup d < cnt d ∧ cnt d - 1 ≤ sup d then violCountOn U sup cnt - 1
      else violCountOn U sup cnt := by
  let S := U.filter fun a : α ↦ sup a < cnt a
  let S' := U.filter fun a : α ↦ sup a < Function.update cnt d (cnt d - 1) a
  change S'.card = if sup d < cnt d ∧ cnt d - 1 ≤ sup d then S.card - 1 else S.card
  have hother : ∀ a : α, a ≠ d → (a ∈ S' ↔ a ∈ S) := by
    intro a ha
    simp only [S, S', Finset.mem_filter, Function.update_of_ne ha]
  by_cases hcross : sup d < cnt d ∧ cnt d - 1 ≤ sup d
  · have hdMem : d ∈ S := Finset.mem_filter.mpr ⟨hdU, hcross.1⟩
    have hEq : S' = S.erase d := by
      ext a
      by_cases had : a = d
      · subst had
        simp only [S', Finset.mem_filter, Function.update_self, Finset.mem_erase, ne_eq,
          not_true_eq_false, false_and, iff_false, not_and, not_lt]
        exact fun _ ↦ hcross.2
      · simp [Finset.mem_erase, had, hother a had]
    rw [ite_eq_left hcross, hEq, Finset.card_erase_of_mem hdMem]
  · have hEq : S' = S := by
      ext a
      by_cases had : a = d
      · subst had
        simp only [S, S', Finset.mem_filter, Function.update_self]
        constructor <;> rintro ⟨haU, h⟩ <;> exact ⟨haU, by omega⟩
      · exact hother a had
    rw [ite_eq_right hcross, hEq]

end ViolationCounter

section Algorithm2

variable {α : Type*} [DecidableEq α]

/-- Initial state of Algorithm 2 (`main.tex:449-450`): `ℓ = 0`, `L⋆ = 0`, `(ℓ⋆, r⋆) = (0, -1)`,
`cnt = 0`, `viol = 0`. -/
def mfspInit : MfspState α where
  cnt := fun _ ↦ 0
  viol := 0
  left := 0
  bestLen := 0
  bestStart := 0
  bestEnd := -1

/-- Right-endpoint insertion step (`main.tex:454-459`): add `c = T[r]` to `cnt` and update
`viol` on threshold crossing. -/
def mfspAddChar (sup : α → ℕ) (st : MfspState α) (c : α) : MfspState α :=
  let x := st.cnt c
  let cnt' := Function.update st.cnt c (x + 1)
  let viol' := if x ≤ sup c ∧ sup c < x + 1 then st.viol + 1 else st.viol
  { st with cnt := cnt', viol := viol' }

/-- Left-endpoint removal step (`main.tex:462-468`): remove `d = T[ℓ]` from `cnt`, update `viol`
on threshold crossing, and increment `ℓ`. -/
def mfspRemoveChar (sup : α → ℕ) (st : MfspState α) (d : α) : MfspState α :=
  let y := st.cnt d
  let cnt' := Function.update st.cnt d (y - 1)
  let viol' := if sup d < y ∧ y - 1 ≤ sup d then st.viol - 1 else st.viol
  { st with cnt := cnt', viol := viol', left := st.left + 1 }

/-- Inner `while viol > 0` shrinking loop of Algorithm 2 (`main.tex:461-469`). The guard
`st.left ≤ r` is automatically satisfied whenever `0 < st.viol` under the window invariant. -/
def mfspShrink (sup : α → ℕ) (T : List α) (r : ℕ) (hr : r < T.length)
    (st : MfspState α) : MfspState α :=
  if h : 0 < st.viol ∧ st.left ≤ r then
    mfspShrink sup T r hr (mfspRemoveChar sup st (T[st.left]'(by omega)))
  else
    st
termination_by r + 1 - st.left
decreasing_by
  simp only [mfspRemoveChar]
  omega

/-- One outer-loop iteration for right endpoint `r` (`main.tex:453-476`). -/
def mfspStep (sup : α → ℕ) (T : List α) (r : ℕ) (hr : r < T.length)
    (st : MfspState α) : MfspState α :=
  let st₁ := mfspAddChar sup st (T[r]'hr)
  let st₂ := mfspShrink sup T r hr st₁
  let curLen := r + 1 - st₂.left
  if st₂.bestLen < curLen then
    { st₂ with bestLen := curLen, bestStart := st₂.left, bestEnd := (r : ℤ) }
  else
    st₂

/-- Outer `for r ← 0 to k - 1` loop of Algorithm 2 (`main.tex:453-476`). -/
def mfspLoop (sup : α → ℕ) (T : List α) : (k : ℕ) → k ≤ T.length → MfspState α
  | 0, _ => mfspInit
  | k + 1, hk =>
    mfspStep sup T k (by omega) (mfspLoop sup T k (by omega))

/-- Algorithm 2 (`alg:mfsp`, `main.tex:442-478`): MFSP by Two-Pointer Supply Feasibility. -/
def mfspRun (T P : List α) : MfspState α :=
  mfspLoop (freq P) T T.length le_rfl

/-- The substring `T[ℓ⋆..r⋆]` returned by Algorithm 2 (empty when `L⋆ = 0` and
`(ℓ⋆, r⋆) = (0, -1)`). -/
def mfspSubstr (T P : List α) : List α :=
  subwordInt T (mfspRun T P).bestStart (mfspRun T P).bestEnd

omit [DecidableEq α] in
@[simp] theorem mfspInit_cnt : (mfspInit (α := α)).cnt = fun _ ↦ 0 := by rfl
omit [DecidableEq α] in
@[simp] theorem mfspInit_viol : (mfspInit (α := α)).viol = 0 := by rfl
omit [DecidableEq α] in
@[simp] theorem mfspInit_left : (mfspInit (α := α)).left = 0 := by rfl
omit [DecidableEq α] in
@[simp] theorem mfspInit_bestLen : (mfspInit (α := α)).bestLen = 0 := by rfl
omit [DecidableEq α] in
@[simp] theorem mfspInit_bestStart : (mfspInit (α := α)).bestStart = 0 := by rfl
omit [DecidableEq α] in
@[simp] theorem mfspInit_bestEnd : (mfspInit (α := α)).bestEnd = -1 := by rfl

theorem mfspAddChar_cnt (sup : α → ℕ) (st : MfspState α) (c : α) :
    (mfspAddChar sup st c).cnt = Function.update st.cnt c (st.cnt c + 1) := by rfl

theorem mfspAddChar_viol (sup : α → ℕ) (st : MfspState α) (c : α) :
    (mfspAddChar sup st c).viol =
      if st.cnt c ≤ sup c ∧ sup c < st.cnt c + 1 then st.viol + 1 else st.viol := by rfl

@[simp] theorem mfspAddChar_left (sup : α → ℕ) (st : MfspState α) (c : α) :
    (mfspAddChar sup st c).left = st.left := by rfl

@[simp] theorem mfspAddChar_bestLen (sup : α → ℕ) (st : MfspState α) (c : α) :
    (mfspAddChar sup st c).bestLen = st.bestLen := by rfl

@[simp] theorem mfspAddChar_bestStart (sup : α → ℕ) (st : MfspState α) (c : α) :
    (mfspAddChar sup st c).bestStart = st.bestStart := by rfl

@[simp] theorem mfspAddChar_bestEnd (sup : α → ℕ) (st : MfspState α) (c : α) :
    (mfspAddChar sup st c).bestEnd = st.bestEnd := by rfl

theorem mfspRemoveChar_cnt (sup : α → ℕ) (st : MfspState α) (d : α) :
    (mfspRemoveChar sup st d).cnt = Function.update st.cnt d (st.cnt d - 1) := by rfl

theorem mfspRemoveChar_viol (sup : α → ℕ) (st : MfspState α) (d : α) :
    (mfspRemoveChar sup st d).viol =
      if sup d < st.cnt d ∧ st.cnt d - 1 ≤ sup d then st.viol - 1 else st.viol := by rfl

@[simp] theorem mfspRemoveChar_left (sup : α → ℕ) (st : MfspState α) (d : α) :
    (mfspRemoveChar sup st d).left = st.left + 1 := by rfl

@[simp] theorem mfspRemoveChar_bestLen (sup : α → ℕ) (st : MfspState α) (d : α) :
    (mfspRemoveChar sup st d).bestLen = st.bestLen := by rfl

@[simp] theorem mfspRemoveChar_bestStart (sup : α → ℕ) (st : MfspState α) (d : α) :
    (mfspRemoveChar sup st d).bestStart = st.bestStart := by rfl

@[simp] theorem mfspRemoveChar_bestEnd (sup : α → ℕ) (st : MfspState α) (d : α) :
    (mfspRemoveChar sup st d).bestEnd = st.bestEnd := by rfl

theorem mfspShrink_of_not (sup : α → ℕ) (T : List α) (r : ℕ) (hr : r < T.length)
    (st : MfspState α) (h : ¬(0 < st.viol ∧ st.left ≤ r)) :
    mfspShrink sup T r hr st = st := by
  rw [mfspShrink, dite_eq_right h]

theorem mfspShrink_of_pos (sup : α → ℕ) (T : List α) (r : ℕ) (hr : r < T.length)
    (st : MfspState α) (h : 0 < st.viol ∧ st.left ≤ r) :
    mfspShrink sup T r hr st =
      mfspShrink sup T r hr (mfspRemoveChar sup st (T[st.left]'(by omega))) := by
  rw [mfspShrink, dite_eq_left h]

@[simp] theorem mfspLoop_zero (sup : α → ℕ) (T : List α) (h : 0 ≤ T.length) :
    mfspLoop sup T 0 h = mfspInit := by rfl

theorem mfspLoop_succ (sup : α → ℕ) (T : List α) (k : ℕ) (hk : k + 1 ≤ T.length) :
    mfspLoop sup T (k + 1) hk =
      let st₁ := mfspAddChar sup (mfspLoop sup T k (by omega)) (T[k]'(by omega))
      let st₂ := mfspShrink sup T k (by omega) st₁
      if st₂.bestLen < k + 1 - st₂.left then
        { st₂ with bestLen := k + 1 - st₂.left, bestStart := st₂.left, bestEnd := (k : ℤ) }
      else st₂ := by rfl

theorem mfspRun_eq_mfspLoop (T P : List α) :
    mfspRun T P = mfspLoop (freq P) T T.length le_rfl := by rfl

private theorem isFeasible_subwordRange_iff_violCountOn (P T : List α) (l r' : ℕ) :
    IsFeasible P (subwordRange T l r') ↔
      violCountOn T.toFinset (freq P) (freq (subwordRange T l r')) = 0 := by
  rw [isFeasible_iff, violCountOn_eq_zero_iff]
  constructor
  · intro h c _
    exact h c
  · intro h c
    by_cases hc : c ∈ T
    · exact h c (List.mem_toFinset.mpr hc)
    · have hcSub : c ∉ subwordRange T l r' := fun hmem ↦ hc (mem_of_mem_subwordRange hmem)
      rw [freq_eq_zero_of_notMem hcSub]
      exact Nat.zero_le _

private theorem mfspShrink_spec (P T : List α) (r : ℕ) (hr : r < T.length) :
    ∀ (st : MfspState α),
      st.left ≤ r + 1 →
      st.cnt = freq (subwordRange T st.left (r + 1)) →
      st.viol = violCountOn T.toFinset (freq P) st.cnt →
      (0 < st.left → ¬ IsFeasible P (subwordRange T (st.left - 1) (r + 1))) →
      let st' := mfspShrink (freq P) T r hr st
      st.left ≤ st'.left ∧
      st'.left ≤ r + 1 ∧
      st'.cnt = freq (subwordRange T st'.left (r + 1)) ∧
      st'.viol = violCountOn T.toFinset (freq P) st'.cnt ∧
      st'.viol = 0 ∧
      (0 < st'.left → ¬ IsFeasible P (subwordRange T (st'.left - 1) (r + 1))) ∧
      st'.bestLen = st.bestLen ∧
      st'.bestStart = st.bestStart ∧
      st'.bestEnd = st.bestEnd := by
  intro st
  induction hfuel : r + 1 - st.left generalizing st with
  | zero =>
    intro hle hcnt hviol hmin
    have hsub : subwordRange T st.left (r + 1) = [] := subwordRange_eq_nil (by omega)
    have hcnt0 : st.cnt = fun _ ↦ 0 := by
      funext c
      simp [hcnt, hsub]
    have hv0 : st.viol = 0 := by rw [hviol, hcnt0, violCountOn_zero]
    have hcond : ¬(0 < st.viol ∧ st.left ≤ r) := by omega
    have heq : mfspShrink (freq P) T r hr st = st := by
      rw [mfspShrink, dite_eq_right hcond]
    dsimp only
    rw [heq]
    exact ⟨le_rfl, hle, hcnt, hviol, hv0, hmin, rfl, rfl, rfl⟩
  | succ d ih =>
    intro hle hcnt hviol hmin
    by_cases hv : 0 < st.viol
    · have hl_le : st.left ≤ r := by omega
      have hcond : 0 < st.viol ∧ st.left ≤ r := ⟨hv, hl_le⟩
      let st₁ := mfspRemoveChar (freq P) st (T[st.left]'(by omega))
      have hshrink_eq : mfspShrink (freq P) T r hr st = mfspShrink (freq P) T r hr st₁ := by
        rw [mfspShrink, dite_eq_left hcond]
      have hcnt₁ : st₁.cnt = freq (subwordRange T st₁.left (r + 1)) := by
        funext c
        have hpeel := subwordRange_shrink_left (T := T) (l := st.left) (r' := r + 1)
          (by omega) (by omega)
        have hfc := congrArg (fun S ↦ freq S c) hpeel
        rw [freq_cons] at hfc
        simp only [st₁, mfspRemoveChar]
        by_cases hc : c = T[st.left]'(by omega)
        · rw [hc, Function.update_self, hcnt]
          have hfc' := hfc
          rw [hc] at hfc'
          simp only [↓reduceIte] at hfc'
          omega
        · rw [Function.update_of_ne hc, hcnt, hfc]
          have hne : (T[st.left]'(by omega) = c) ↔ False := ⟨fun h ↦ hc h.symm, False.elim⟩
          simp [hne]
      have hmemT : T[st.left]'(by omega) ∈ T.toFinset :=
        List.mem_toFinset.mpr (List.getElem_mem _)
      have hviol₁ : st₁.viol = violCountOn T.toFinset (freq P) st₁.cnt := by
        simp only [st₁, mfspRemoveChar]
        rw [hviol, violCountOn_update_dec (freq P) st.cnt hmemT]
      have hmin₁ : 0 < st₁.left → ¬ IsFeasible P (subwordRange T (st₁.left - 1) (r + 1)) := by
        intro _ hfeas
        have hsub : st₁.left - 1 = st.left := by simp [st₁, mfspRemoveChar]
        rw [hsub] at hfeas
        have hv0 : violCountOn T.toFinset (freq P) st.cnt = 0 := by
          rw [hcnt]
          exact (isFeasible_subwordRange_iff_violCountOn P T st.left (r + 1)).mp hfeas
        omega
      have hst₁_left : st₁.left = st.left + 1 := rfl
      have hfuel₁ : r + 1 - st₁.left = d := by omega
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ih st₁ hfuel₁ (by omega) hcnt₁ hviol₁ hmin₁
      dsimp only
      rw [hshrink_eq]
      exact ⟨by omega, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · have hv0 : st.viol = 0 := by omega
      have hcond : ¬(0 < st.viol ∧ st.left ≤ r) := by omega
      have heq : mfspShrink (freq P) T r hr st = st := by
        rw [mfspShrink, dite_eq_right hcond]
      dsimp only
      rw [heq]
      exact ⟨le_rfl, hle, hcnt, hviol, hv0, hmin, rfl, rfl, rfl⟩

/-- Prefix invariant maintained by Algorithm 2 after processing indices `0 .. k - 1`. -/
private structure MfspInv (P T : List α) (k : ℕ) (st : MfspState α) : Prop where
  left_le : st.left ≤ k
  cnt_eq : st.cnt = freq (subwordRange T st.left k)
  viol_eq : st.viol = violCountOn T.toFinset (freq P) st.cnt
  viol_zero : st.viol = 0
  left_min : 0 < st.left → ¬ IsFeasible P (subwordRange T (st.left - 1) k)
  best_feasible : IsFeasible P (subwordInt T st.bestStart st.bestEnd)
  best_len_eq : (subwordInt T st.bestStart st.bestEnd).length = st.bestLen
  best_zero_eq : st.bestLen = 0 → st.bestStart = 0 ∧ st.bestEnd = -1
  best_pos_bounds : 0 < st.bestLen →
    st.bestStart ≤ st.bestEnd.toNat ∧ st.bestEnd.toNat < k ∧
    st.bestEnd = (st.bestEnd.toNat : ℤ) ∧
    st.bestLen = st.bestEnd.toNat - st.bestStart + 1
  prefix_opt : ∀ l r, l ≤ r → r < k → IsFeasible P (subword T l r) → r - l + 1 ≤ st.bestLen

private theorem mfspLoop_inv (P T : List α) :
    ∀ (k : ℕ) (hk : k ≤ T.length), MfspInv P T k (mfspLoop (freq P) T k hk)
  | 0, _ => by
    refine ⟨le_rfl, ?_, ?_, rfl, fun h ↦ absurd h (Nat.not_lt_zero _), ?_, ?_,
      fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ hr _ ↦ absurd hr (Nat.not_lt_zero _)⟩
    · funext c
      simp [mfspLoop, mfspInit]
    · simp [mfspLoop, mfspInit]
    · simp [mfspLoop, mfspInit, subwordInt_of_lt (show (-1 : ℤ) < 0 by omega)]
    · simp [mfspLoop, mfspInit, subwordInt_of_lt (show (-1 : ℤ) < 0 by omega)]
  | k + 1, hk => by
    have hklt : k < T.length := by omega
    have hprev := mfspLoop_inv P T k (by omega)
    set st := mfspLoop (freq P) T k (by omega)
    let st₁ := mfspAddChar (freq P) st (T[k]'hklt)
    let st₂ := mfspShrink (freq P) T k hklt st₁
    have hst_left_le : st.left ≤ k := hprev.left_le
    have hst₁_left : st₁.left = st.left := rfl
    have hst₁_cnt : st₁.cnt = freq (subwordRange T st₁.left (k + 1)) := by
      funext c
      rw [hst₁_left, subwordRange_extend_right hst_left_le hklt, freq_append, freq_cons,
        freq_nil, zero_add]
      simp only [st₁, mfspAddChar]
      by_cases hc : c = T[k]'hklt
      · rw [hc, Function.update_self, hprev.cnt_eq]
        simp
      · rw [Function.update_of_ne hc, hprev.cnt_eq]
        have hne : (T[k]'hklt = c) ↔ False := ⟨fun h ↦ hc h.symm, False.elim⟩
        simp [hne]
    have hmemTk : T[k]'hklt ∈ T.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have hst₁_viol : st₁.viol = violCountOn T.toFinset (freq P) st₁.cnt := by
      simp only [st₁, mfspAddChar]
      rw [hprev.viol_eq, violCountOn_update_inc (freq P) st.cnt hmemTk]
    have hst₁_min : 0 < st₁.left → ¬ IsFeasible P (subwordRange T (st₁.left - 1) (k + 1)) := by
      intro hpos hfeas
      rw [hst₁_left] at hpos hfeas
      have hfeas_prev : IsFeasible P (subwordRange T (st.left - 1) k) :=
        hfeas.of_subwordRange_mono le_rfl (Nat.le_succ k) (by omega)
      exact hprev.left_min hpos hfeas_prev
    obtain ⟨_, hsh_rk, hsh_cnt, hsh_veq, hsh_v0, hsh_min, hsh_blen, hsh_bstart, hsh_bend⟩ :=
      mfspShrink_spec P T k hklt st₁ (by rw [hst₁_left]; omega)
        hst₁_cnt hst₁_viol hst₁_min
    have hst₂_feas : IsFeasible P (subwordRange T st₂.left (k + 1)) := by
      rw [isFeasible_subwordRange_iff_violCountOn, ← hsh_cnt, ← hsh_veq, hsh_v0]
    have hmax_k : ∀ l, l ≤ k → IsFeasible P (subword T l k) → st₂.left ≤ l := by
      intro l hlk hfeas
      have hst₂_rk : st₂.left ≤ k + 1 := hsh_rk
      by_contra hlt
      have hpos : 0 < st₂.left := by omega
      rw [subword_eq_subwordRange] at hfeas
      have hsub_feas : IsFeasible P (subwordRange T (st₂.left - 1) (k + 1)) :=
        hfeas.of_subwordRange_mono (by omega) le_rfl (by omega)
      exact hsh_min hpos hsub_feas
    change MfspInv P T (k + 1)
      (if st₂.bestLen < k + 1 - st₂.left then
        { st₂ with bestLen := k + 1 - st₂.left, bestStart := st₂.left, bestEnd := (k : ℤ) }
      else st₂)
    split_ifs with himp
    · have hle_k : st₂.left ≤ k := by omega
      have hsub_eq : subwordInt T st₂.left (k : ℤ) = subwordRange T st₂.left (k + 1) := by
        rw [subwordInt_of_le (by omega), subword_eq_subwordRange]
        simp
      refine ⟨hsh_rk, hsh_cnt, hsh_veq, hsh_v0, hsh_min, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [hsub_eq] using hst₂_feas
      · dsimp only
        rw [hsub_eq]
        exact subwordRange_length hsh_rk (by omega)
      · intro h0
        dsimp only at h0
        omega
      · intro _
        dsimp only
        refine ⟨by simpa using hle_k, by simp, by simp, ?_⟩
        simp only [Int.toNat_natCast]
        omega
      · intro l r hlr hrk hfeas
        dsimp only
        by_cases hreq : r = k
        · subst hreq
          have := hmax_k l hlr hfeas
          omega
        · have hprev_opt : r - l + 1 ≤ st.bestLen := hprev.prefix_opt l r hlr (by omega) hfeas
          have hblen_eq : st₂.bestLen = st.bestLen := hsh_blen
          omega
    · refine ⟨hsh_rk, hsh_cnt, hsh_veq, hsh_v0, hsh_min, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsh_bstart, hsh_bend]
        exact hprev.best_feasible
      · rw [hsh_bstart, hsh_bend, hsh_blen]
        exact hprev.best_len_eq
      · intro h0
        rw [hsh_blen] at h0
        rw [hsh_bstart, hsh_bend]
        exact hprev.best_zero_eq h0
      · intro hpos
        rw [hsh_blen] at hpos
        rw [hsh_bstart, hsh_bend, hsh_blen]
        obtain ⟨h1, h2, h3, h4⟩ := hprev.best_pos_bounds hpos
        have h2' : st.bestEnd.toNat < k := h2
        exact ⟨h1, Nat.lt_succ_of_lt h2', h3, h4⟩
      · intro l r hlr hrk hfeas
        by_cases hreq : r = k
        · subst hreq
          have := hmax_k l hlr hfeas
          omega
        · rw [hsh_blen]
          exact hprev.prefix_opt l r hlr (by omega) hfeas

/-- The substring returned by Algorithm 2 is supply-feasible (`freq S ⪯ freq P`). -/
theorem mfsp_feasible (T P : List α) : IsFeasible P (mfspSubstr T P) :=
  (mfspLoop_inv P T T.length le_rfl).best_feasible

/-- The substring returned by Algorithm 2 has length equal to `L⋆ = (mfspRun T P).bestLen`. -/
theorem mfsp_length_eq (T P : List α) : (mfspSubstr T P).length = (mfspRun T P).bestLen :=
  (mfspLoop_inv P T T.length le_rfl).best_len_eq

/-- Endpoint validity of Algorithm 2: if `L⋆ = 0` then `(ℓ⋆, r⋆) = (0, -1)`; if `L⋆ > 0` then
`0 ≤ ℓ⋆ ≤ r⋆ < n` and `L⋆ = r⋆ - ℓ⋆ + 1`. -/
theorem mfsp_endpoints (T P : List α) :
    ((mfspRun T P).bestLen = 0 →
      (mfspRun T P).bestStart = 0 ∧ (mfspRun T P).bestEnd = -1) ∧
    (0 < (mfspRun T P).bestLen →
      (mfspRun T P).bestStart ≤ (mfspRun T P).bestEnd.toNat ∧
      (mfspRun T P).bestEnd.toNat < T.length ∧
      (mfspRun T P).bestEnd = ((mfspRun T P).bestEnd.toNat : ℤ) ∧
      (mfspRun T P).bestLen = (mfspRun T P).bestEnd.toNat - (mfspRun T P).bestStart + 1) :=
  ⟨(mfspLoop_inv P T T.length le_rfl).best_zero_eq,
   (mfspLoop_inv P T T.length le_rfl).best_pos_bounds⟩

/-- Optimality of Algorithm 2 over all closed substrings `T[l..r]` (`main.tex:415-417`). -/
theorem mfsp_optimal (T P : List α) {l r : ℕ} (hlr : l ≤ r) (hr : r < T.length)
    (hfeas : IsFeasible P (subword T l r)) :
    r - l + 1 ≤ (mfspRun T P).bestLen :=
  (mfspLoop_inv P T T.length le_rfl).prefix_opt l r hlr hr hfeas

/-- Optimality of Algorithm 2 over all contiguous substrings (infixes) `S <:+: T`. -/
theorem mfsp_optimal_isInfix (T P : List α) {S : List α} (hS : S <:+: T)
    (hfeas : IsFeasible P S) :
    S.length ≤ (mfspRun T P).bestLen := by
  rcases exists_subwordRange_of_isInfix hS with ⟨l, r', hlr', hr'T, rfl⟩
  by_cases hlt : l < r'
  · have heq : subwordRange T l r' = subword T l (r' - 1) := by
      rw [subword_eq_subwordRange]
      have : r' - 1 + 1 = r' := by omega
      rw [this]
    rw [heq] at hfeas
    have hopt := mfsp_optimal T P (l := l) (r := r' - 1) (by omega) (by omega) hfeas
    have hlen := subwordRange_length hlr' hr'T
    omega
  · have hnil : subwordRange T l r' = [] := subwordRange_eq_nil (by omega)
    rw [hnil]
    exact Nat.zero_le _

/-- **Theorem 3** (`thm:mfsp-correct`, `main.tex:508-511`): Algorithm 2 outputs indices
`(ℓ⋆, r⋆)` and length `L⋆` such that `T[ℓ⋆..r⋆]` is supply-feasible, has length `L⋆`, and achieves
the maximum length among all feasible substrings of `T`. -/
theorem mfsp_correct (T P : List α) :
    IsFeasible P (mfspSubstr T P) ∧
    (mfspSubstr T P).length = (mfspRun T P).bestLen ∧
    (∀ l r, l ≤ r → r < T.length → IsFeasible P (subword T l r) →
      r - l + 1 ≤ (mfspRun T P).bestLen) ∧
    (∀ S, S <:+: T → IsFeasible P S → S.length ≤ (mfspRun T P).bestLen) :=
  ⟨mfsp_feasible T P, mfsp_length_eq T P,
   fun _ _ hlr hr hfeas ↦ mfsp_optimal T P hlr hr hfeas,
   fun _ hS hfeas ↦ mfsp_optimal_isInfix T P hS hfeas⟩

/-- Two-pointer amortization bound (`main.tex:553-555`): the left pointer `ℓ` starts at `0`,
advances by `1` on each inner-while iteration, and ends at `(mfspRun T P).left ≤ T.length`. -/
theorem mfsp_left_le_length (T P : List α) :
    (mfspRun T P).left ≤ T.length :=
  (mfspLoop_inv P T T.length le_rfl).left_le

/-- State invariant of `mfspLoop` after `k` outer-loop iterations (used for Word-RAM simulation). -/
theorem mfspLoop_state_props (T P : List α) (k : ℕ) (hk : k ≤ T.length) :
    let st := mfspLoop (freq P) T k hk
    st.left ≤ k ∧
    st.cnt = freq (subwordRange T st.left k) ∧
    st.viol = violCountOn T.toFinset (freq P) st.cnt ∧
    st.viol = 0 ∧
    (st.bestLen = 0 → st.bestStart = 0 ∧ st.bestEnd = -1) ∧
    (0 < st.bestLen → st.bestEnd.toNat < k ∧ st.bestEnd = (st.bestEnd.toNat : ℤ)) := by
  have h := mfspLoop_inv P T k hk
  refine ⟨h.left_le, h.cnt_eq, h.viol_eq, h.viol_zero, h.best_zero_eq, fun hpos ↦ ?_⟩
  have hb := h.best_pos_bounds hpos
  exact ⟨hb.2.1, hb.2.2.1⟩

end Algorithm2

end Papers.arxiv_2601_09577
