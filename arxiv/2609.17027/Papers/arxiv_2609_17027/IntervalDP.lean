module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Junjie Liao,
"Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms",
arXiv:2609.17027v1 (2026-09-15), https://arxiv.org/abs/2609.17027v1.
Original paper copyright (c) 2026 Junjie Liao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2609_17027.Matchings

/-!
# Interval Subwords and Exact Recurrence for Noncrossing Matchings

For a word `v : List B` over a generating alphabet `B`, this module develops half-open interval
subwords `intervalWord v i j`, recursive prepend constructors `consUnmatched` and `consMatched` on
`NoncrossingMatching`, and the exact interval dynamic-programming recurrence for the minimum
unmatched-position statistic `minUnmatched (intervalWord v i j)`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17027.intervalWord`, `Papers.arxiv_2609_17027.matchCandidates`:
  half-open interval subwords `v[i..j)` and equal-label partner indices `r ∈ (i, j)`.
* `Papers.arxiv_2609_17027.NoncrossingMatching.cast`,
  `Papers.arxiv_2609_17027.NoncrossingMatching.consUnmatched`,
  `Papers.arxiv_2609_17027.NoncrossingMatching.consMatched`: transport and recursive prepend
  constructors for noncrossing equal-label partial matchings.
* `Papers.arxiv_2609_17027.minUnmatched_intervalWord_of_le`,
  `Papers.arxiv_2609_17027.minUnmatched_intervalWord_eq_foldl`,
  `Papers.arxiv_2609_17027.minUnmatched_intervalWord_eq_inf`: exact interval dynamic-programming
  recurrence for `minUnmatched (intervalWord v i j)`.

## Source correspondence

Section 3.5 (`Noncrossing matchings and a cubic-time algorithm`, lines 575–587) of
`main_.tex`:
* Eq. `\eqref{eq:dp}` (lines 575–587): `intervalWord`, `matchCandidates`,
  `minUnmatched_intervalWord_of_le`, `minUnmatched_intervalWord_eq_foldl`,
  `minUnmatched_intervalWord_eq_inf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17027

/-! ### 1. Interval subwords and matching constructors -/

section IntervalSubwords

variable {B : Type*}

/-- The half-open interval subword `v[i..j)` extracted from `v : List B`, equal to
`(v.drop i).take (j - i)`. -/
def intervalWord (v : List B) (i j : ℕ) : List B :=
  (v.drop i).take (j - i)

/-- Definitional unfolding of `intervalWord`. -/
theorem intervalWord_def (v : List B) (i j : ℕ) :
    intervalWord v i j = (v.drop i).take (j - i) := by rfl

@[simp]
theorem intervalWord_of_le (v : List B) {i j : ℕ} (h : j ≤ i) :
    intervalWord v i j = [] := by
  rw [intervalWord_def, Nat.sub_eq_zero_of_le h, List.take_zero]

theorem intervalWord_self (v : List B) (i : ℕ) :
    intervalWord v i i = [] :=
  intervalWord_of_le v le_rfl

@[simp]
theorem intervalWord_full (v : List B) :
    intervalWord v 0 v.length = v := by
  simp [intervalWord_def]

@[simp]
theorem length_intervalWord (v : List B) (i j : ℕ) :
    (intervalWord v i j).length = min (j - i) (v.length - i) := by
  simp [intervalWord_def]

/-- Length of `intervalWord v i j` when `j ≤ v.length`. -/
theorem length_intervalWord_of_le (v : List B) {i j : ℕ} (hj : j ≤ v.length) :
    (intervalWord v i j).length = j - i := by
  rw [length_intervalWord]
  omega

/-- Indexing formula for `intervalWord v i j`. -/
theorem getElem_intervalWord (v : List B) (i j k : ℕ) (hk : k < (intervalWord v i j).length) :
    (intervalWord v i j)[k] = v[i + k]'(by rw [length_intervalWord] at hk; omega) := by
  simp [intervalWord_def]

/-- Left-endpoint splitting of a nonempty interval subword `intervalWord v i j` (`i < j`). -/
theorem intervalWord_cons {v : List B} {i j : ℕ} (hij : i < j) (hj : j ≤ v.length) :
    intervalWord v i j = v[i]'(by omega) :: intervalWord v (i + 1) j := by
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · rw [List.length_cons, length_intervalWord_of_le v hj, length_intervalWord_of_le v hj]
    omega
  · rw [getElem_intervalWord]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.getElem_cons_succ, getElem_intervalWord]
      congr 1
      omega

/-- Prefix of `intervalWord v (i + 1) j` up to partner `r ∈ (i, j)`. -/
theorem intervalWord_take_of_lt {v : List B} {i r j : ℕ} (hir : i < r) (hrj : r < j) :
    (intervalWord v (i + 1) j).take (r - (i + 1)) = intervalWord v (i + 1) r := by
  rw [intervalWord_def, intervalWord_def, List.take_take, Nat.min_eq_left (by omega)]

/-- Suffix of `intervalWord v (i + 1) j` past partner `r ∈ (i, j)`. -/
theorem intervalWord_drop_of_lt {v : List B} {i r j : ℕ} (hir : i < r) (hrj : r < j)
    (hj : j ≤ v.length) :
    (intervalWord v (i + 1) j).drop (r - i) = intervalWord v (r + 1) j := by
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · rw [List.length_drop, length_intervalWord_of_le v hj, length_intervalWord_of_le v hj]
    omega
  · rw [List.getElem_drop, getElem_intervalWord, getElem_intervalWord]
    congr 1
    omega

/-- Splitting `intervalWord v i j` around an equal-label partner `r ∈ (i, j)` (`v[r]? = v[i]?`). -/
theorem intervalWord_split {v : List B} {i r j : ℕ} (hij : i < j) (hj : j ≤ v.length)
    (hir : i < r) (hrj : r < j) (hvr : v[r]? = v[i]?) :
    intervalWord v i j =
      v[i]'(by omega) ::
        (intervalWord v (i + 1) r ++ v[i]'(by omega) :: intervalWord v (r + 1) j) := by
  have hvi : v[r]'(by omega) = v[i]'(by omega) := by
    have h1 : v[r]? = some (v[r]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h2 : v[i]? = some (v[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [h1, h2] at hvr
    exact Option.some.inj hvr
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · rw [List.length_cons, List.length_append, List.length_cons,
      length_intervalWord_of_le v hj, length_intervalWord_of_le v (by omega),
      length_intervalWord_of_le v hj]
    omega
  · rw [getElem_intervalWord]
    cases k with
    | zero => simp
    | succ k' =>
      rw [List.getElem_cons_succ]
      by_cases hlt : k' < (intervalWord v (i + 1) r).length
      · rw [List.getElem_append_left hlt, getElem_intervalWord]
        congr 1
        omega
      · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
        have hlenr : (intervalWord v (i + 1) r).length = r - (i + 1) :=
          length_intervalWord_of_le v (by omega)
        rcases eq_or_lt_of_le (Nat.not_lt.mp hlt) with heq | hgt
        · have hidx : i + (k' + 1) = r := by omega
          have h0 : v[i + (k' + 1)] = (v[i] :: intervalWord v (r + 1) j)[0] := by
            simpa [hidx] using hvi
          refine h0.trans ?_
          congr 1
          omega
        · have hlen2 : (intervalWord v (r + 1) j).length = j - (r + 1) :=
            length_intervalWord_of_le v hj
          have hm_lt : k' - (intervalWord v (i + 1) r).length - 1 <
              (intervalWord v (r + 1) j).length := by
            rw [List.length_cons, List.length_append, List.length_cons] at hk₂
            omega
          refine (?_ : v[i + (k' + 1)] =
              (intervalWord v (r + 1) j)[k' - (intervalWord v (i + 1) r).length - 1]'hm_lt).trans ?_
          · rw [getElem_intervalWord]
            congr 1
            omega
          · have hstep : (v[i] :: intervalWord v (r + 1) j)[
                (k' - (intervalWord v (i + 1) r).length - 1) + 1]'(by
                  simpa [List.length_cons] using Nat.succ_lt_succ hm_lt) =
                (intervalWord v (r + 1) j)[k' - (intervalWord v (i + 1) r).length - 1]'hm_lt :=
              List.getElem_cons_succ _ _ _ _
            rw [← hstep]
            congr 1
            omega

end IntervalSubwords

namespace NoncrossingMatching

/-- Transport a noncrossing equal-label partial matching along a word equality. -/
def cast {B : Type*} {v₁ v₂ : List B} (h : v₁ = v₂) (M : NoncrossingMatching v₁) :
    NoncrossingMatching v₂ :=
  h ▸ M

@[simp]
theorem unmatchedCount_cast {B : Type*} {v₁ v₂ : List B} (h : v₁ = v₂)
    (M : NoncrossingMatching v₁) :
    (M.cast h).unmatchedCount = M.unmatchedCount := by
  subst h
  rfl

/-- Prepend an unmatched position carrying letter `s` to a noncrossing matching on `tl`. -/
def consUnmatched {B : Type*} (s : B) {tl : List B} (M : NoncrossingMatching tl) :
    NoncrossingMatching (s :: tl) :=
  let f : Fin (s :: tl).length → Fin (s :: tl).length :=
    Fin.cases 0 fun i ↦ (M.perm i).succ
  have hinv : Function.Involutive f := by
    intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · rfl
    · simp only [f, Fin.cases_succ, M.perm_apply_perm]
  { perm :=
      { toFun := f
        invFun := f
        left_inv := hinv
        right_inv := hinv }
    involutive := hinv
    noncrossing := by
      rw [Equiv.Perm.isNoncrossingMatching_iff]
      intro a b hab hba hlt
      refine Fin.cases ?_ (fun a' ↦ ?_) a hab hba hlt
      · intro _ hba _
        exact (Fin.not_lt_zero b) hba
      · refine Fin.cases ?_ (fun b' ↦ ?_) b
        · intro hab _ _
          exact (Fin.not_lt_zero a'.succ) hab
        · intro hab hba hlt
          exact Equiv.Perm.isNoncrossingMatching_iff.mp M.noncrossing
            (Fin.succ_lt_succ_iff.mp hab)
            (Fin.succ_lt_succ_iff.mp hba)
            (Fin.succ_lt_succ_iff.mp hlt)
    label_eq := by
      intro k
      refine Fin.cases rfl (fun i ↦ ?_) k
      exact M.label_eq i }

@[simp]
theorem unmatchedCount_consUnmatched {B : Type*} (s : B) {tl : List B}
    (M : NoncrossingMatching tl) :
    (consUnmatched s M).unmatchedCount = 1 + M.unmatchedCount := by
  have hset : (consUnmatched s M).unmatchedPositions =
      insert 0 (M.unmatchedPositions.map (Fin.succEmb tl.length)) := by
    ext k
    rw [PartialMatching.mem_unmatchedPositions, Finset.mem_insert, Finset.mem_map]
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
    · constructor
      · intro hi
        refine Or.inr ⟨i, PartialMatching.mem_unmatchedPositions.mpr ?_, rfl⟩
        exact Fin.succ_injective _ hi
      · rintro (hzero | ⟨j, hj, hjk⟩)
        · exact False.elim (Fin.succ_ne_zero i hzero)
        · cases Fin.succ_injective _ hjk
          exact congrArg Fin.succ (PartialMatching.mem_unmatchedPositions.mp hj)
  have hnotMem : (0 : Fin (s :: tl).length) ∉ M.unmatchedPositions.map (Fin.succEmb tl.length) := by
    intro hm
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hm
    exact Fin.succ_ne_zero j hj
  rw [PartialMatching.unmatchedCount_def, PartialMatching.unmatchedCount_def, hset,
    Finset.card_insert_of_notMem hnotMem, Finset.card_map]
  omega

private def consMatchedFun {B : Type*} (s : B) {u z : List B}
    (M₁ : NoncrossingMatching u) (M₂ : NoncrossingMatching z) :
    Fin (s :: (u ++ s :: z)).length → Fin (s :: (u ++ s :: z)).length := fun k ↦
  if hk0 : k.1 = 0 then
    ⟨u.length + 1, by simp⟩
  else if hk1 : k.1 < u.length + 1 then
    ⟨(M₁.perm ⟨k.1 - 1, by omega⟩).1 + 1, by
      have := (M₁.perm ⟨k.1 - 1, by omega⟩).isLt; simp; omega⟩
  else if hkr : k.1 = u.length + 1 then
    ⟨0, by simp⟩
  else
    ⟨(M₂.perm ⟨k.1 - (u.length + 2), by have := k.isLt; simp at this; omega⟩).1 + (u.length + 2), by
      have := (M₂.perm ⟨k.1 - (u.length + 2), by have := k.isLt; simp at this; omega⟩).isLt
      simp; omega⟩

private lemma consMatchedFun_zero {B : Type*} (s : B) {u z : List B}
    (M₁ : NoncrossingMatching u) (M₂ : NoncrossingMatching z)
    {k : Fin (s :: (u ++ s :: z)).length} (hk : k.1 = 0) :
    (consMatchedFun s M₁ M₂ k).1 = u.length + 1 := by
  simp [consMatchedFun, hk]

private lemma consMatchedFun_left {B : Type*} (s : B) {u z : List B}
    (M₁ : NoncrossingMatching u) (M₂ : NoncrossingMatching z)
    {k : Fin (s :: (u ++ s :: z)).length} (hk0 : k.1 ≠ 0) (hk1 : k.1 < u.length + 1) :
    (consMatchedFun s M₁ M₂ k).1 = (M₁.perm ⟨k.1 - 1, by omega⟩).1 + 1 := by
  simp [consMatchedFun, hk0, hk1]

private lemma consMatchedFun_mid {B : Type*} (s : B) {u z : List B}
    (M₁ : NoncrossingMatching u) (M₂ : NoncrossingMatching z)
    {k : Fin (s :: (u ++ s :: z)).length} (hkr : k.1 = u.length + 1) :
    (consMatchedFun s M₁ M₂ k).1 = 0 := by
  simp [consMatchedFun, hkr]

private lemma consMatchedFun_right {B : Type*} (s : B) {u z : List B}
    (M₁ : NoncrossingMatching u) (M₂ : NoncrossingMatching z)
    {k : Fin (s :: (u ++ s :: z)).length} (hkr : u.length + 1 < k.1) :
    (consMatchedFun s M₁ M₂ k).1 =
      (M₂.perm ⟨k.1 - (u.length + 2), by have := k.isLt; simp at this; omega⟩).1 +
        (u.length + 2) := by
  have hk0 : k.1 ≠ 0 := by omega
  have hk1 : ¬ k.1 < u.length + 1 := by omega
  have hne : k.1 ≠ u.length + 1 := by omega
  simp [consMatchedFun, hk0, hk1, hne]

private lemma consMatchedFun_involutive {B : Type*} (s : B) {u z : List B}
    (M₁ : NoncrossingMatching u) (M₂ : NoncrossingMatching z) :
    Function.Involutive (consMatchedFun s M₁ M₂) := by
  intro k
  apply Fin.ext
  by_cases hk0 : k.1 = 0
  · rw [consMatchedFun_mid s M₁ M₂ (consMatchedFun_zero s M₁ M₂ hk0), hk0]
  · by_cases hk1 : k.1 < u.length + 1
    · have hfk := consMatchedFun_left s M₁ M₂ hk0 hk1
      have hlt := (M₁.perm ⟨k.1 - 1, by omega⟩).isLt
      rw [consMatchedFun_left s M₁ M₂ (by omega) (by omega)]
      have hidx : (⟨(consMatchedFun s M₁ M₂ k).1 - 1, by omega⟩ : Fin u.length) =
          M₁.perm ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp [hfk])
      rw [hidx, M₁.perm_apply_perm]
      dsimp
      omega
    · by_cases hkr : k.1 = u.length + 1
      · rw [consMatchedFun_zero s M₁ M₂ (consMatchedFun_mid s M₁ M₂ hkr), hkr]
      · have hgt : u.length + 1 < k.1 := by omega
        have hfk := consMatchedFun_right s M₁ M₂ hgt
        rw [consMatchedFun_right s M₁ M₂ (by omega)]
        have hidx : (⟨(consMatchedFun s M₁ M₂ k).1 - (u.length + 2), by
            have := (consMatchedFun s M₁ M₂ k).isLt; simp at this; omega⟩ : Fin z.length) =
            M₂.perm ⟨k.1 - (u.length + 2), by have := k.isLt; simp at this; omega⟩ :=
          Fin.ext (by simp [hfk])
        rw [hidx, M₂.perm_apply_perm]
        dsimp
        omega

/-- Prepend a matched arc connecting position `0` to the separating copy of `s` between `u` and
`z`, using `M₁` on the interior `u` and `M₂` on the exterior `z`. -/
def consMatched {B : Type*} (s : B) {u z : List B}
    (M₁ : NoncrossingMatching u) (M₂ : NoncrossingMatching z) :
    NoncrossingMatching (s :: (u ++ s :: z)) where
  perm :=
    { toFun := consMatchedFun s M₁ M₂
      invFun := consMatchedFun s M₁ M₂
      left_inv := consMatchedFun_involutive s M₁ M₂
      right_inv := consMatchedFun_involutive s M₁ M₂ }
  involutive := consMatchedFun_involutive s M₁ M₂
  noncrossing := by
    rw [Equiv.Perm.isNoncrossingMatching_iff]
    intro a b hab hba hlt
    rw [Fin.lt_def] at hab hba hlt
    change a.1 < b.1 at hab
    change b.1 < (consMatchedFun s M₁ M₂ a).1 at hba
    change (consMatchedFun s M₁ M₂ a).1 < (consMatchedFun s M₁ M₂ b).1 at hlt
    by_cases ha0 : a.1 = 0
    · have hfa := consMatchedFun_zero s M₁ M₂ ha0
      have hfb := consMatchedFun_left s M₁ M₂ (k := b) (by omega) (by omega)
      have hlt₁ := (M₁.perm ⟨b.1 - 1, by omega⟩).isLt
      omega
    · by_cases ha1 : a.1 < u.length + 1
      · have hfa := consMatchedFun_left s M₁ M₂ ha0 ha1
        have hlt₁ := (M₁.perm ⟨a.1 - 1, by omega⟩).isLt
        have hfb := consMatchedFun_left s M₁ M₂ (k := b) (by omega) (by omega)
        have hlt₁' : (⟨a.1 - 1, by omega⟩ : Fin u.length) < ⟨b.1 - 1, by omega⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        have hlt₂' : (⟨b.1 - 1, by omega⟩ : Fin u.length) < M₁.perm ⟨a.1 - 1, by omega⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        have hlt₃' : M₁.perm ⟨a.1 - 1, by omega⟩ < M₁.perm ⟨b.1 - 1, by omega⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        exact Equiv.Perm.isNoncrossingMatching_iff.mp M₁.noncrossing hlt₁' hlt₂' hlt₃'
      · by_cases har : a.1 = u.length + 1
        · have hfa := consMatchedFun_mid s M₁ M₂ har
          omega
        · have hfa := consMatchedFun_right s M₁ M₂ (k := a) (by omega)
          have hfb := consMatchedFun_right s M₁ M₂ (k := b) (by omega)
          have hlt₁' : (⟨a.1 - (u.length + 2), by
              have := a.isLt; simp at this; omega⟩ : Fin z.length) <
              ⟨b.1 - (u.length + 2), by have := b.isLt; simp at this; omega⟩ :=
            Fin.lt_def.mpr (by dsimp; omega)
          have hlt₂' : (⟨b.1 - (u.length + 2), by
              have := b.isLt; simp at this; omega⟩ : Fin z.length) <
              M₂.perm ⟨a.1 - (u.length + 2), by have := a.isLt; simp at this; omega⟩ :=
            Fin.lt_def.mpr (by dsimp; omega)
          have hlt₃' : M₂.perm ⟨a.1 - (u.length + 2), by
              have := a.isLt; simp at this; omega⟩ <
              M₂.perm ⟨b.1 - (u.length + 2), by have := b.isLt; simp at this; omega⟩ :=
            Fin.lt_def.mpr (by dsimp; omega)
          exact Equiv.Perm.isNoncrossingMatching_iff.mp M₂.noncrossing hlt₁' hlt₂' hlt₃'
  label_eq := by
    intro k
    change (s :: (u ++ s :: z))[(consMatchedFun s M₁ M₂ k).1] = (s :: (u ++ s :: z))[k.1]
    have hget_u : ∀ m (hm : m < u.length),
        (s :: (u ++ s :: z))[m + 1]'(by simp; omega) = u[m] := by
      intro m hm
      rw [List.getElem_cons_succ, List.getElem_append_left hm]
    have hget_z : ∀ m (hm : m < z.length),
        (s :: (u ++ s :: z))[m + (u.length + 2)]'(by simp; omega) = z[m] := by
      intro m hm
      have h1 : (s :: (u ++ s :: z))[m + (u.length + 2)]'(by simp; omega) =
          (s :: (u ++ s :: z))[(m + u.length + 1) + 1]'(by simp; omega) := by
        congr 1
      rw [h1, List.getElem_cons_succ, List.getElem_append_right (by omega)]
      have h2 : (s :: z)[m + u.length + 1 - u.length]'(by simp; omega) =
          (s :: z)[m + 1]'(by simp; omega) := by
        congr 1; omega
      rw [h2, List.getElem_cons_succ]
    by_cases hk0 : k.1 = 0
    · have hfk := consMatchedFun_zero s M₁ M₂ hk0
      simp [hk0, hfk]
    · by_cases hk1 : k.1 < u.length + 1
      · have hfk := consMatchedFun_left s M₁ M₂ hk0 hk1
        have hlt := (M₁.perm ⟨k.1 - 1, by omega⟩).isLt
        have hlhs : (s :: (u ++ s :: z))[(consMatchedFun s M₁ M₂ k).1] =
            (s :: (u ++ s :: z))[(M₁.perm ⟨k.1 - 1, by omega⟩).1 + 1]'(by simp; omega) := by
          congr 1
        have hrhs : (s :: (u ++ s :: z))[k.1] =
            (s :: (u ++ s :: z))[(k.1 - 1) + 1]'(by simp; omega) := by
          congr 1; omega
        rw [hlhs, hrhs, hget_u _ hlt, hget_u _ (by omega)]
        exact M₁.label_eq ⟨k.1 - 1, by omega⟩
      · by_cases hkr : k.1 = u.length + 1
        · have hfk := consMatchedFun_mid s M₁ M₂ hkr
          simp [hkr, hfk]
        · have hfk := consMatchedFun_right s M₁ M₂ (k := k) (by omega)
          have hlt := (M₂.perm ⟨k.1 - (u.length + 2), by
            have := k.isLt; simp at this; omega⟩).isLt
          have hlhs : (s :: (u ++ s :: z))[(consMatchedFun s M₁ M₂ k).1] =
              (s :: (u ++ s :: z))[(M₂.perm ⟨k.1 - (u.length + 2), by
                have := k.isLt; simp at this; omega⟩).1 + (u.length + 2)]'(by simp; omega) := by
            congr 1
          have hrhs : (s :: (u ++ s :: z))[k.1] =
              (s :: (u ++ s :: z))[(k.1 - (u.length + 2)) + (u.length + 2)]'(by
                have := k.isLt; simp at this ⊢; omega) := by
            congr 1; omega
          rw [hlhs, hrhs, hget_z _ hlt, hget_z _ (by have := k.isLt; simp at this; omega)]
          exact M₂.label_eq ⟨k.1 - (u.length + 2), by have := k.isLt; simp at this; omega⟩

@[simp]
theorem unmatchedCount_consMatched {B : Type*} (s : B) {u z : List B}
    (M₁ : NoncrossingMatching u) (M₂ : NoncrossingMatching z) :
    (consMatched s M₁ M₂).unmatchedCount = M₁.unmatchedCount + M₂.unmatchedCount := by
  let emb₁ : Fin u.length ↪ Fin (s :: (u ++ s :: z)).length :=
    ⟨fun i ↦ ⟨i.1 + 1, by have := i.isLt; simp; omega⟩,
      fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let emb₂ : Fin z.length ↪ Fin (s :: (u ++ s :: z)).length :=
    ⟨fun i ↦ ⟨i.1 + (u.length + 2), by have := i.isLt; simp; omega⟩,
      fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hdisj : Disjoint (M₁.unmatchedPositions.map emb₁) (M₂.unmatchedPositions.map emb₂) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hk₁
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hk₂
    have hval : i.1 + 1 = j.1 + (u.length + 2) := (congrArg Fin.val hj).symm
    have := i.isLt
    omega
  have hunion : (consMatched s M₁ M₂).unmatchedPositions =
      (M₁.unmatchedPositions.map emb₁) ∪ (M₂.unmatchedPositions.map emb₂) := by
    ext k
    simp only [PartialMatching.mem_unmatchedPositions, Finset.mem_union, Finset.mem_map]
    constructor
    · intro hk
      have hval : (consMatchedFun s M₁ M₂ k).1 = k.1 := congrArg Fin.val hk
      by_cases hk0 : k.1 = 0
      · rw [consMatchedFun_zero s M₁ M₂ hk0] at hval; omega
      · by_cases hk1 : k.1 < u.length + 1
        · left
          rw [consMatchedFun_left s M₁ M₂ hk0 hk1] at hval
          refine ⟨⟨k.1 - 1, by omega⟩, Fin.ext (by dsimp; omega),
            Fin.ext (by change k.1 - 1 + 1 = k.1; omega)⟩
        · by_cases hkr : k.1 = u.length + 1
          · rw [consMatchedFun_mid s M₁ M₂ hkr] at hval; omega
          · right
            rw [consMatchedFun_right s M₁ M₂ (by omega)] at hval
            refine ⟨⟨k.1 - (u.length + 2), by have := k.isLt; simp at this; omega⟩,
              Fin.ext (by dsimp; omega),
              Fin.ext (by change k.1 - (u.length + 2) + (u.length + 2) = k.1; omega)⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · apply Fin.ext
        have hlt := i.isLt
        change (consMatchedFun s M₁ M₂ (emb₁ i)).1 = (emb₁ i).1
        have h1 : (emb₁ i).1 ≠ 0 := by change i.1 + 1 ≠ 0; omega
        have h2 : (emb₁ i).1 < u.length + 1 := by change i.1 + 1 < u.length + 1; omega
        rw [consMatchedFun_left s M₁ M₂ h1 h2]
        have hidx : (⟨(emb₁ i).1 - 1, by
            change i.1 + 1 - 1 < u.length; omega⟩ : Fin u.length) = i :=
          Fin.ext (by change i.1 + 1 - 1 = i.1; omega)
        rw [hidx, hi]
        rfl
      · apply Fin.ext
        have hlt := i.isLt
        change (consMatchedFun s M₁ M₂ (emb₂ i)).1 = (emb₂ i).1
        have hgt : u.length + 1 < (emb₂ i).1 := by
          change u.length + 1 < i.1 + (u.length + 2); omega
        rw [consMatchedFun_right s M₁ M₂ hgt]
        have hidx : (⟨(emb₂ i).1 - (u.length + 2), by
            change i.1 + (u.length + 2) - (u.length + 2) < z.length; omega⟩ : Fin z.length) =
            i :=
          Fin.ext (by change i.1 + (u.length + 2) - (u.length + 2) = i.1; omega)
        rw [hidx, hi]
        rfl
  rw [PartialMatching.unmatchedCount_def, PartialMatching.unmatchedCount_def,
    PartialMatching.unmatchedCount_def, hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map]

end NoncrossingMatching

/-! ### 2. Exact interval dynamic-programming recurrence -/

section IntervalRecurrence

/-- Base case of the interval recurrence: an empty interval (`j ≤ i`) has `0` unmatched
positions. -/
theorem minUnmatched_intervalWord_of_le {B : Type*} (v : List B) {i j : ℕ} (h : j ≤ i) :
    minUnmatched (intervalWord v i j) = 0 := by
  rw [intervalWord_of_le v h, minUnmatched_nil]

variable {B : Type*} [DecidableEq B]

/-- Equal-label candidate partner positions `r ∈ (i, j)` for the left endpoint `i` of the
half-open interval `[i, j)` in `v`. -/
def matchCandidates (v : List B) (i j : ℕ) : List ℕ :=
  (List.range' (i + 1) (j - (i + 1))).filter fun r ↦ decide (v[r]? = v[i]?)

/-- Definitional unfolding of `matchCandidates`. -/
theorem matchCandidates_def (v : List B) (i j : ℕ) :
    matchCandidates v i j =
      (List.range' (i + 1) (j - (i + 1))).filter fun r ↦ decide (v[r]? = v[i]?) := by rfl

@[simp, grind =]
theorem mem_matchCandidates {v : List B} {i j r : ℕ} :
    r ∈ matchCandidates v i j ↔ i < r ∧ r < j ∧ v[r]? = v[i]? := by
  simp only [matchCandidates_def, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, by omega⟩, h3⟩

private lemma le_foldl_min_iff {α : Type*} (l : List α) (f : α → ℕ) (init k : ℕ) :
    k ≤ l.foldl (fun acc x ↦ min acc (f x)) init ↔ k ≤ init ∧ ∀ x ∈ l, k ≤ f x := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

private lemma foldl_min_le_init {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ min acc (f x)) init ≤ init :=
  ((le_foldl_min_iff l f init _).mp le_rfl).1

private lemma foldl_min_le_of_mem {α : Type*} {l : List α} (f : α → ℕ) (init : ℕ) {x : α}
    (hx : x ∈ l) :
    l.foldl (fun acc y ↦ min acc (f y)) init ≤ f x :=
  ((le_foldl_min_iff l f init _).mp le_rfl).2 x hx

/-- Exact interval dynamic-programming recurrence for `minUnmatched (intervalWord v i j)` in
executable `foldl min` form over `matchCandidates v i j`. -/
theorem minUnmatched_intervalWord_eq_foldl (v : List B) {i j : ℕ}
    (hij : i < j) (hj : j ≤ v.length) :
    minUnmatched (intervalWord v i j) =
      (matchCandidates v i j).foldl
        (fun acc r ↦ min acc
          (minUnmatched (intervalWord v (i + 1) r) +
            minUnmatched (intervalWord v (r + 1) j)))
        (1 + minUnmatched (intervalWord v (i + 1) j)) := by
  refine le_antisymm ?_ ?_
  · rw [le_foldl_min_iff]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · obtain ⟨M, hM⟩ := exists_unmatchedCount_eq_minUnmatched (intervalWord v (i + 1) j)
      let M' : NoncrossingMatching (intervalWord v i j) :=
        (NoncrossingMatching.consUnmatched (v[i]'(by omega)) M).cast
          (intervalWord_cons hij hj).symm
      calc
        minUnmatched (intervalWord v i j) ≤ M'.unmatchedCount := minUnmatched_le M'
        _ = 1 + minUnmatched (intervalWord v (i + 1) j) := by
          simp [M', hM]
    · rcases mem_matchCandidates.mp hr with ⟨hir, hrj, hvr⟩
      obtain ⟨M₁, hM₁⟩ := exists_unmatchedCount_eq_minUnmatched (intervalWord v (i + 1) r)
      obtain ⟨M₂, hM₂⟩ := exists_unmatchedCount_eq_minUnmatched (intervalWord v (r + 1) j)
      let M' : NoncrossingMatching (intervalWord v i j) :=
        (NoncrossingMatching.consMatched (v[i]'(by omega)) M₁ M₂).cast
          (intervalWord_split hij hj hir hrj hvr).symm
      calc
        minUnmatched (intervalWord v i j) ≤ M'.unmatchedCount := minUnmatched_le M'
        _ = minUnmatched (intervalWord v (i + 1) r) + minUnmatched (intervalWord v (r + 1) j) := by
          simp [M', hM₁, hM₂]
  · rw [le_minUnmatched_iff]
    intro M
    let M' : NoncrossingMatching (v[i]'(by omega) :: intervalWord v (i + 1) j) :=
      M.cast (intervalWord_cons hij hj)
    have hM' : M'.unmatchedCount = M.unmatchedCount := NoncrossingMatching.unmatchedCount_cast _ M
    by_cases h0 : M'.perm 0 = 0
    · have htail := M'.unmatchedCount_tailOfUnmatchedZero h0
      have hle := minUnmatched_le (M'.tailOfUnmatchedZero h0)
      exact (foldl_min_le_init _ _ _).trans (by omega)
    · let p := (M'.perm 0).1
      have hp_pos : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ h0 (Fin.ext hp0)
      have hlen_M' : (v[i]'(by omega) :: intervalWord v (i + 1) j).length = j - i := by
        rw [List.length_cons, length_intervalWord_of_le v hj]
        omega
      have hp_lt : p < j - i := hlen_M' ▸ (M'.perm 0).isLt
      let r := i + p
      have hir : i < r := by omega
      have hrj : r < j := by omega
      have hvr : v[r]? = v[i]? := by
        have hlab := M'.label_eq 0
        have h1 : (v[i]'(by omega) :: intervalWord v (i + 1) j)[p]'(M'.perm 0).isLt =
            v[r]'(by omega) := by
          have hstep : (v[i]'(by omega) :: intervalWord v (i + 1) j)[p]'(M'.perm 0).isLt =
              (v[i]'(by omega) :: intervalWord v (i + 1) j)[(p - 1) + 1]'(by
                rw [hlen_M']; omega) := by
            congr 1; omega
          rw [hstep, List.getElem_cons_succ, getElem_intervalWord]
          congr 1
          omega
        have h2 : (v[i]'(by omega) :: intervalWord v (i + 1) j)[0] = v[i]'(by omega) := rfl
        have hveq : v[r]'(by omega) = v[i]'(by omega) := h1.symm.trans (hlab.trans h2)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hveq]
      have hr_mem : r ∈ matchCandidates v i j := mem_matchCandidates.mpr ⟨hir, hrj, hvr⟩
      have htake : (intervalWord v (i + 1) j).take (p - 1) = intervalWord v (i + 1) r := by
        have hp1 : p - 1 = r - (i + 1) := by omega
        rw [hp1, intervalWord_take_of_lt hir hrj]
      have hdrop : (intervalWord v (i + 1) j).drop p = intervalWord v (r + 1) j := by
        have hp2 : p = r - i := by omega
        rw [hp2, intervalWord_drop_of_lt hir hrj hj]
      let M₁ : NoncrossingMatching (intervalWord v (i + 1) r) :=
        (M'.leftOfMatchedZero h0).cast htake
      let M₂ : NoncrossingMatching (intervalWord v (r + 1) j) :=
        (M'.rightOfMatchedZero h0).cast hdrop
      have hsum : M₁.unmatchedCount + M₂.unmatchedCount = M.unmatchedCount := by
        simp only [M₁, M₂, NoncrossingMatching.unmatchedCount_cast,
          M'.unmatchedCount_left_add_right_of_matchedZero h0, hM']
      have hle₁ := minUnmatched_le M₁
      have hle₂ := minUnmatched_le M₂
      exact (foldl_min_le_of_mem _ _ hr_mem).trans (by omega)

/-- Verbatim `WithTop ℕ` / `Finset.inf` formulation of the interval recurrence:
`D(i, j) = min(1 + D(i + 1, j), inf_{i < r < j, v_r = v_i} (D(i + 1, r) + D(r + 1, j)))`. -/
theorem minUnmatched_intervalWord_eq_inf (v : List B) {i j : ℕ}
    (hij : i < j) (hj : j ≤ v.length) :
    (minUnmatched (intervalWord v i j) : WithTop ℕ) =
      min ((1 + minUnmatched (intervalWord v (i + 1) j) : ℕ) : WithTop ℕ)
        (((Finset.Ioo i j).filter fun r ↦ v[r]? = v[i]?).inf fun r ↦
          ((minUnmatched (intervalWord v (i + 1) r) +
            minUnmatched (intervalWord v (r + 1) j) : ℕ) : WithTop ℕ)) := by
  let f : ℕ → ℕ := fun r ↦
    minUnmatched (intervalWord v (i + 1) r) + minUnmatched (intervalWord v (r + 1) j)
  let init : ℕ := 1 + minUnmatched (intervalWord v (i + 1) j)
  let S : Finset ℕ := (Finset.Ioo i j).filter fun r ↦ v[r]? = v[i]?
  have hmem : ∀ r, r ∈ S ↔ r ∈ matchCandidates v i j := fun r ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_Ioo, mem_matchCandidates, and_assoc]
  have hfold := minUnmatched_intervalWord_eq_foldl v hij hj
  refine le_antisymm ?_ ?_
  · rw [le_min_iff, Finset.le_inf_iff]
    refine ⟨Nat.cast_le.mpr (hfold ▸ foldl_min_le_init _ _ _), fun r hr ↦ ?_⟩
    exact Nat.cast_le.mpr (hfold ▸ foldl_min_le_of_mem f init ((hmem r).mp hr))
  · change min (init : WithTop ℕ) (S.inf fun r ↦ (f r : WithTop ℕ)) ≤
      (minUnmatched (intervalWord v i j) : WithTop ℕ)
    by_cases hS : S.Nonempty
    · obtain ⟨r₀, hr₀, hinf⟩ := Finset.exists_mem_eq_inf S hS (fun r ↦ (f r : WithTop ℕ))
      rw [hinf]
      have hle_coe :
          ((min init (f r₀) : ℕ) : WithTop ℕ) = min (init : WithTop ℕ) (f r₀ : WithTop ℕ) := by
        cases le_total init (f r₀) with
        | inl h => simp [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
        | inr h => simp [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]
      rw [← hle_coe, Nat.cast_le, hfold, le_foldl_min_iff]
      refine ⟨min_le_left _ _, fun r hr ↦ (min_le_right _ _).trans ?_⟩
      have hle : (f r₀ : WithTop ℕ) ≤ (f r : WithTop ℕ) :=
        hinf ▸ Finset.inf_le ((hmem r).mpr hr)
      exact Nat.cast_le.mp hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.inf_empty, min_top_right,
        Nat.cast_le, hfold, le_foldl_min_iff]
      refine ⟨le_rfl, fun r hr ↦ False.elim ?_⟩
      exact hS ⟨r, (hmem r).mpr hr⟩

end IntervalRecurrence

end Papers.arxiv_2609_17027
