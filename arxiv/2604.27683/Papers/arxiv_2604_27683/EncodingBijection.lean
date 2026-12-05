module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sucharita Biswas,
"Families of Shape-Wilf-Equivalent Claw-Shaped Partially Ordered Patterns",
arXiv:2604.27683 (2026-04-30), https://arxiv.org/abs/2604.27683.
Original paper copyright (c) 2026 Sucharita Biswas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2604_27683.ValidPositions

/-!
# Top-Down Encoding Bijection for Claw-Avoiding Ferrers-Board Transversals

This module formalizes the recursive top-down insertion encoding and its inverse decoding
(`encodeWord`, `decodePerm`, `encodingEquiv`), establishing the bijection between
$S_\lambda(P^a_{(m,k,d)})$ and the set of valid encoding words for any Ferrers board $\lambda$
(Note 4, `\label{bijection}`), together with the product cardinality formula
`natCard_boardAvoiding_eq_prod_validCount` and the worked example on $\lambda = (6,6,6,6,5,3)$
from Figures 2 and 3.

## Main declarations

- `finsetRank`, `one_le_finsetRank`, `finsetRank_le_card`, `finsetRank_sort_getElem`,
  `sort_getElem_finsetRank`: 1-indexed order rank inside finite linearly ordered sets and its
  inversion via `Finset.sort`.
- `validCount`, `validCount_eq_card`, `IsValidEncodingWord`, `validEncodingWordEquivPi`,
  `natCard_validEncodingWord`: invariant row valid-position counts and the set of valid encoding
  words.
- `encodeWord`, `isValidEncodingWord_encodeWord`, `decodePerm`, `encodingEquiv`,
  `natCard_boardAvoiding_eq_prod_validCount`: the computable encoding map, decoding inverse,
  bundled equivalence $\phi_a$ (Note 4), and product enumeration over the Ferrers board.
- `workedBoard`, `workedTransversal`, `workedEncodingWord`, `workedImageTransversal`,
  `workedExample_roundtrip`: formal verification of the worked example in Figures 2 and 3
  mapping $(2,6,5,1,3,4)$ via $(2,1,2,3,1,0)$ to $(5,6,2,1,4,3)$.

## Source correspondence

Corresponds to Section 2 (encoding procedure, Figures 2–3, and Note 4 `\label{bijection}`) of
`arXiv:2604.27683`:
- Encoding word alphabet and rules (`w_i = j` when `|I| ≥ 2`, `w_i = 0` when `|I| = 1`):
  `validCount`, `IsValidEncodingWord`, `encodeWord`.
- Decoding procedure and bijection $\phi_a$ (Note 4 `\label{bijection}`): `decodePerm`,
  `encodingEquiv`, `natCard_boardAvoiding_eq_prod_validCount`.
- Worked example (`\lambda = (6,6,6,6,5,3)`, $P^1_{(4,1,2)}$ to $P^2_{(4,1,2)}$, Figures 2–3):
  `workedBoard`, `workedTransversal`, `workedEncodingWord`, `workedImageTransversal`,
  `workedExample_roundtrip`.
-/

@[expose] public section

namespace Papers.arxiv_2604_27683

/-! ### 1. Order rank in a `Finset` and inversion via `Finset.sort` -/

section FinsetRank

/-- The 1-indexed position `(s.filter (· ≤ x)).card` of `x` among the elements of `s`. -/
def finsetRank {α : Type*} [LinearOrder α] (s : Finset α) (x : α) : ℕ :=
  (s.filter fun y ↦ y ≤ x).card

theorem finsetRank_def {α : Type*} [LinearOrder α] (s : Finset α) (x : α) :
    finsetRank s x = (s.filter fun y ↦ y ≤ x).card := rfl

/-- If `x ∈ s`, then `1 ≤ finsetRank s x`. -/
theorem one_le_finsetRank {α : Type*} [LinearOrder α] {s : Finset α} {x : α} (hx : x ∈ s) :
    1 ≤ finsetRank s x :=
  Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩)

/-- `finsetRank s x` is bounded above by `s.card`. -/
theorem finsetRank_le_card {α : Type*} [LinearOrder α] (s : Finset α) (x : α) :
    finsetRank s x ≤ s.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- `whiteColPos` equals `finsetRank` inside `whiteCols`. -/
theorem whiteColPos_eq_finsetRank {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (ω : Equiv.Perm (Fin n)) (r : Fin n) :
    whiteColPos F ω r = finsetRank (whiteCols F ω r) (ω.symm r) := rfl

/-- The 1-indexed rank of the `i`-th sorted element of `s` is `i + 1`. -/
theorem finsetRank_sort_getElem {α : Type*} [LinearOrder α] (s : Finset α) {i : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) :
    finsetRank s ((s.sort (· ≤ ·))[i]) = i + 1 := by
  have hi' : i < s.card := by simpa only [Finset.length_sort] using hi
  have heq : (s.sort (· ≤ ·))[i] = s.orderEmbOfFin rfl ⟨i, hi'⟩ :=
    (Finset.orderEmbOfFin_apply s rfl ⟨i, hi'⟩).symm
  rw [heq, finsetRank_def]
  have himg : s.filter (fun y ↦ y ≤ s.orderEmbOfFin rfl ⟨i, hi'⟩) =
      (Finset.univ.filter fun j : Fin s.card ↦ j ≤ (⟨i, hi'⟩ : Fin s.card)).image
        (s.orderEmbOfFin rfl) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hys, hle⟩
      obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨y, hys⟩
      have hyeq : s.orderEmbOfFin rfl j = y := by
        rw [← Finset.coe_orderIsoOfFin_apply s rfl j, hj]
      refine ⟨j, ?_, hyeq⟩
      rw [← hyeq] at hle
      exact (s.orderEmbOfFin rfl).le_iff_le.mp hle
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s rfl j, (s.orderEmbOfFin rfl).monotone hj⟩
  rw [himg, Finset.card_image_of_injective _ (s.orderEmbOfFin rfl).injective]
  have hrange : (Finset.univ.filter fun j : Fin s.card ↦ j ≤ (⟨i, hi'⟩ : Fin s.card)).image
      Fin.val = Finset.range (i + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Finset.mem_range]
    exact ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ Nat.lt_succ_of_le hj,
      fun hk ↦ ⟨⟨k, by omega⟩, Nat.le_of_lt_succ hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hrange, Finset.card_range]

/-- Indexing `s.sort (· ≤ ·)` at `finsetRank s x - 1` recovers `x` for any `x ∈ s`. -/
theorem sort_getElem_finsetRank {α : Type*} [LinearOrder α] (s : Finset α) {x : α}
    (hx : x ∈ s) :
    (s.sort (· ≤ ·))[finsetRank s x - 1]'(by
      rw [Finset.length_sort]
      have h1 := one_le_finsetRank hx
      have h2 := finsetRank_le_card s x
      omega) = x := by
  obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨x, hx⟩
  have hxj : x = (s.sort (· ≤ ·))[j.val]'(by rw [Finset.length_sort]; exact j.isLt) := by
    have h1 : (s.orderIsoOfFin rfl j).1 = x := congrArg Subtype.val hj
    rw [Finset.coe_orderIsoOfFin_apply s rfl j, Finset.orderEmbOfFin_apply s rfl j] at h1
    exact h1.symm
  have hrank : finsetRank s x = j.val + 1 := by
    rw [hxj, finsetRank_sort_getElem]
  have hidx : finsetRank s x - 1 = j.val := by omega
  simp_rw [hidx]
  exact hxj.symm

end FinsetRank

/-! ### 2. Valid counts and valid encoding words -/

section EncodingWords

/-- The invariant number of valid positions at row `r` of board `F` for parameters `(m, k, d)`
(independent of the boundary parameter `a`). -/
def validCount {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (m k d : ℕ) (r : Fin n) : ℕ :=
  (validIndexSet 1 m k d (whiteCount F r)).card

theorem validCount_def {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (m k d : ℕ)
    (r : Fin n) :
    validCount F m k d r = (validIndexSet 1 m k d (whiteCount F r)).card := rfl

/-- For any `a ≥ 1` with `a + k * d ≤ m`, `(validIndexSet a m k d (whiteCount F r)).card`
coincides with `validCount F m k d r`. -/
theorem validCount_eq_card {n a m k d : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m) (r : Fin n) :
    (validIndexSet a m k d (whiteCount F r)).card = validCount F m k d r :=
  validIndexSet_card_indep_a ha le_rfl hkd (by omega)

/-- A word `w : Fin n → ℕ` is a valid encoding word for Ferrers board `F` and parameters
`(m, k, d)` if at every top-down step `s : Fin n` (row `s.rev`), the valid count `cnt` is at
least `1`, with `w s = 0` when `cnt = 1` and `1 ≤ w s ≤ cnt` when `2 ≤ cnt`. -/
def IsValidEncodingWord {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (m k d : ℕ) (w : Fin n → ℕ) : Prop :=
  ∀ s : Fin n,
    1 ≤ validCount F m k d s.rev ∧
      (validCount F m k d s.rev = 1 → w s = 0) ∧
      (2 ≤ validCount F m k d s.rev → 1 ≤ w s ∧ w s ≤ validCount F m k d s.rev)

theorem isValidEncodingWord_def {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (m k d : ℕ) (w : Fin n → ℕ) :
    IsValidEncodingWord F m k d w ↔
      ∀ s : Fin n,
        1 ≤ validCount F m k d s.rev ∧
          (validCount F m k d s.rev = 1 → w s = 0) ∧
          (2 ≤ validCount F m k d s.rev → 1 ≤ w s ∧ w s ≤ validCount F m k d s.rev) :=
  Iff.rfl

@[simp, grind =]
theorem isValidEncodingWord_iff {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (m k d : ℕ) (w : Fin n → ℕ) :
    IsValidEncodingWord F m k d w ↔
      ∀ s : Fin n,
        1 ≤ validCount F m k d s.rev ∧
          (validCount F m k d s.rev = 1 → w s = 0) ∧
          (2 ≤ validCount F m k d s.rev → 1 ≤ w s ∧ w s ≤ validCount F m k d s.rev) :=
  Iff.rfl

/-- Computable decidability of `IsValidEncodingWord`. -/
instance instDecidableIsValidEncodingWord {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (m k d : ℕ) (w : Fin n → ℕ) : Decidable (IsValidEncodingWord F m k d w) :=
  inferInstanceAs (Decidable (∀ s : Fin n,
    1 ≤ validCount F m k d s.rev ∧
      (validCount F m k d s.rev = 1 → w s = 0) ∧
      (2 ≤ validCount F m k d s.rev → 1 ≤ w s ∧ w s ≤ validCount F m k d s.rev)))

/-- Equivalence between valid encoding letters at a coordinate with count `cnt` and `Fin cnt`. -/
def validLetterEquiv (cnt : ℕ) :
    {x : ℕ // 1 ≤ cnt ∧ (cnt = 1 → x = 0) ∧ (2 ≤ cnt → 1 ≤ x ∧ x ≤ cnt)} ≃ Fin cnt where
  toFun x :=
    if h1 : cnt = 1 then ⟨0, by omega⟩
    else ⟨x.1 - 1, by
      have hpos : 1 ≤ cnt := x.2.1
      have h2 : 2 ≤ cnt := by omega
      have hx := x.2.2.2 h2
      omega⟩
  invFun y :=
    if h1 : cnt = 1 then ⟨0, by omega, fun _ ↦ rfl, fun h2 ↦ absurd h2 (by omega)⟩
    else ⟨y.val + 1, by have := y.isLt; omega, fun hc ↦ absurd hc h1,
      fun _ ↦ ⟨by omega, by have := y.isLt; omega⟩⟩
  left_inv x := Subtype.ext <| by
    by_cases h1 : cnt = 1
    · simp only [h1, ↓reduceDIte]
      exact (x.2.2.1 h1).symm
    · have hpos : 1 ≤ cnt := x.2.1
      have h2 : 2 ≤ cnt := by omega
      have hx := x.2.2.2 h2
      simp only [h1, ↓reduceDIte]
      omega
  right_inv y := Fin.ext <| by
    by_cases h1 : cnt = 1
    · simp only [h1, ↓reduceDIte]
      have hy : y.val < 1 := h1 ▸ y.isLt
      omega
    · simp only [h1, ↓reduceDIte]
      omega

/-- Equivalence between valid encoding words and dependent choices in `Fin (validCount ...)`. -/
def validEncodingWordEquivPi {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (m k d : ℕ) :
    {w : Fin n → ℕ // IsValidEncodingWord F m k d w} ≃
      ∀ s : Fin n, Fin (validCount F m k d s.rev) where
  toFun w s := validLetterEquiv (validCount F m k d s.rev) ⟨w.1 s, w.2 s⟩
  invFun f := ⟨fun s ↦ ((validLetterEquiv (validCount F m k d s.rev)).symm (f s)).1,
    fun s ↦ ((validLetterEquiv (validCount F m k d s.rev)).symm (f s)).2⟩
  left_inv w := Subtype.ext <| funext fun s ↦
    congrArg Subtype.val ((validLetterEquiv (validCount F m k d s.rev)).left_inv ⟨w.1 s, w.2 s⟩)
  right_inv f := funext fun s ↦
    (validLetterEquiv (validCount F m k d s.rev)).right_inv (f s)

/-- The cardinality of the set of valid encoding words equals `∏ r : Fin n, validCount F m k d r`.
-/
theorem natCard_validEncodingWord {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (m k d : ℕ) :
    Nat.card {w : Fin n → ℕ // IsValidEncodingWord F m k d w} =
      ∏ r : Fin n, validCount F m k d r := by
  rw [Nat.card_congr (validEncodingWordEquivPi F m k d), Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Equiv.prod_comp Fin.revPerm (validCount F m k d)

end EncodingWords

/-! ### 3. Computable encoding, inverse decoding, and Note 4 bijection -/

section EncodingAndDecoding

/-- Encode a transversal `ω` into a word `Fin n → ℕ` by recording at top-down step `s` (`0` if
`|I| = 1`, else the 1-indexed rank of `whiteColPos F ω s.rev` inside `validIndexSet`). -/
def encodeWord {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (a m k d : ℕ) (ω : Equiv.Perm (Fin n)) (s : Fin n) : ℕ :=
  let I := validIndexSet a m k d (whiteCount F s.rev)
  if I.card = 1 then 0 else finsetRank I (whiteColPos F ω s.rev)

theorem encodeWord_def {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (a m k d : ℕ) (ω : Equiv.Perm (Fin n)) (s : Fin n) :
    encodeWord F a m k d ω s =
      if (validIndexSet a m k d (whiteCount F s.rev)).card = 1 then 0
      else finsetRank (validIndexSet a m k d (whiteCount F s.rev)) (whiteColPos F ω s.rev) := rfl

/-- If `ω` is a transversal of Ferrers board `F` avoiding `clawFamily a m k d ha hkd`, then
`encodeWord F a m k d ω` is a valid encoding word. -/
theorem isValidEncodingWord_encodeWord {n a m k d : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) {ω : Equiv.Perm (Fin n)}
    (hω : ∀ c : Fin n, F c (ω c))
    (hav : Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily a m k d ha hkd)) :
    IsValidEncodingWord F m k d (encodeWord F a m k d ω) := by
  intro s
  have hmem := (avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos hF hω ha hkd).mp hav s.rev
  have hcard_eq : (validIndexSet a m k d (whiteCount F s.rev)).card = validCount F m k d s.rev :=
    validCount_eq_card F ha hkd s.rev
  have hpos : 1 ≤ validCount F m k d s.rev := by
    rw [← hcard_eq]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hmem⟩)
  refine ⟨hpos, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [encodeWord_def, hcard_eq]
    simp [h1]
  · rw [encodeWord_def, hcard_eq]
    have hne : validCount F m k d s.rev ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    refine ⟨one_le_finsetRank hmem, ?_⟩
    rw [← hcard_eq]
    exact finsetRank_le_card _ _

/-- Single top-down decoding step at step `t` (`0 ≤ t < n`), updating the gray columns `used`,
`rowToCol`, and `colToRow`. -/
def decodeStep {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (a m k d : ℕ) (w : Fin n → ℕ) (t : ℕ)
    (st : Finset (Fin n) × (Fin n → Fin n) × (Fin n → Fin n)) :
    Finset (Fin n) × (Fin n → Fin n) × (Fin n → Fin n) :=
  if ht : t < n then
    let s : Fin n := ⟨t, ht⟩
    let r : Fin n := s.rev
    let I := validIndexSet a m k d (whiteCount F r)
    let rank0 : ℕ := if I.card = 1 then 0 else w s - 1
    let idx : ℕ := (I.sort (· ≤ ·)).getD rank0 1
    let remCols := rowCols F r \ st.1
    let c : Fin n := (remCols.sort (· ≤ ·)).getD (idx - 1) ⟨0, Nat.zero_lt_of_lt ht⟩
    (insert c st.1, fun r' ↦ if r' = r then c else st.2.1 r',
      fun c' ↦ if c' = c then r else st.2.2 c')
  else st

/-- Iterative state `(used, rowToCol, colToRow)` after `t` top-down steps of decoding `w`. -/
def decodeState {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (a m k d : ℕ) (w : Fin n → ℕ) :
    ℕ → Finset (Fin n) × (Fin n → Fin n) × (Fin n → Fin n)
  | 0 => (∅, fun r ↦ r, fun c ↦ c)
  | t + 1 => decodeStep F a m k d w t (decodeState F a m k d w t)

/-- One-step invariant and rank specification for `decodeStep`. -/
theorem decodeStep_spec {n a m k d : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) {w : Fin n → ℕ}
    (hw : IsValidEncodingWord F m k d w) (t : ℕ) (ht : t < n)
    {used : Finset (Fin n)} {rowToCol colToRow : Fin n → Fin n}
    (hcard : used.card = t)
    (hused : ∀ c ∈ used, n - t ≤ (colToRow c).val ∧ rowToCol (colToRow c) = c)
    (hrow : ∀ r : Fin n, n - t ≤ r.val →
      rowToCol r ∈ used ∧ colToRow (rowToCol r) = r ∧ F (rowToCol r) r) :
    let st' := decodeStep F a m k d w t (used, rowToCol, colToRow)
    let s : Fin n := ⟨t, ht⟩
    let r : Fin n := s.rev
    let I := validIndexSet a m k d (whiteCount F r)
    let rank0 : ℕ := if I.card = 1 then 0 else w s - 1
    let idx : ℕ := (I.sort (· ≤ ·)).getD rank0 1
    let remCols := rowCols F r \ used
    let c : Fin n := (remCols.sort (· ≤ ·)).getD (idx - 1) ⟨0, Nat.zero_lt_of_lt ht⟩
    remCols.card = whiteCount F r ∧
      idx ∈ I ∧
      finsetRank I idx = rank0 + 1 ∧
      c ∈ remCols ∧
      finsetRank remCols c = idx ∧
      st'.1.card = t + 1 ∧
      (∀ c' ∈ st'.1, n - (t + 1) ≤ (st'.2.2 c').val ∧ st'.2.1 (st'.2.2 c') = c') ∧
      (∀ r' : Fin n, n - (t + 1) ≤ r'.val →
        st'.2.1 r' ∈ st'.1 ∧ st'.2.2 (st'.2.1 r') = r' ∧ F (st'.2.1 r') r') := by
  intro st' s r I rank0 idx remCols c
  have hs : r.val = n - (t + 1) := Fin.val_rev s
  have hsub : used ⊆ rowCols F r := by
    intro c' hc'
    obtain ⟨hrow_ge, hrow_inv⟩ := hused c' hc'
    have hF_prev := (hrow (colToRow c') hrow_ge).2.2
    rw [hrow_inv] at hF_prev
    have hle : r ≤ colToRow c' := Fin.le_def.mpr (by omega)
    exact (mem_rowCols_iff F r c').mpr (hF le_rfl hle hF_prev)
  have hrem_card : remCols.card = whiteCount F r := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, ← rowLength_def, whiteCount_def, hs]
    congr 1
    omega
  have hws := hw s
  have hcnt_eq : I.card = validCount F m k d s.rev := validCount_eq_card F ha hkd r
  have hI_pos : 1 ≤ I.card := hcnt_eq.symm ▸ hws.1
  have hrank0_lt : rank0 < I.card := by
    dsimp only [rank0]
    by_cases h1 : I.card = 1
    · simp only [h1, ↓reduceIte]; omega
    · have h2 : 2 ≤ validCount F m k d s.rev := by omega
      have hw_bounds := hws.2.2 h2
      simp only [h1, ↓reduceIte]
      omega
  have hrank0_sort : rank0 < (I.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact hrank0_lt
  have hidx_eq : idx = (I.sort (· ≤ ·))[rank0] := by
    dsimp only [idx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrank0_sort, Option.getD_some]
  have hidx_mem : idx ∈ I := by
    rw [hidx_eq, ← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem hrank0_sort
  have hidx_rank : finsetRank I idx = rank0 + 1 := by
    rw [hidx_eq]
    exact finsetRank_sort_getElem I hrank0_sort
  have hI_sub : I ⊆ Finset.Icc 1 (whiteCount F r) :=
    validIndexSet_subset_Icc (Or.inl (by omega))
  have hidx_icc := Finset.mem_Icc.mp (hI_sub hidx_mem)
  have hidx_lt_rem : idx - 1 < remCols.card := by omega
  have hidx_sort : idx - 1 < (remCols.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact hidx_lt_rem
  have hc_eq : c = (remCols.sort (· ≤ ·))[idx - 1] := by
    dsimp only [c]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_sort, Option.getD_some]
  have hc_mem : c ∈ remCols := by
    rw [hc_eq, ← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem hidx_sort
  have hc_rank : finsetRank remCols c = idx := by
    rw [hc_eq]
    have h := finsetRank_sort_getElem remCols hidx_sort
    omega
  have hc_row : F c r := (mem_rowCols_iff F r c).mp (Finset.mem_sdiff.mp hc_mem).1
  have hc_not_used : c ∉ used := (Finset.mem_sdiff.mp hc_mem).2
  have hst'_eq : st' = (insert c used, fun r' ↦ if r' = r then c else rowToCol r',
      fun c' ↦ if c' = c then r else colToRow c') := by
    dsimp only [st', decodeStep]
    exact dite_eq_left_of_eq_true (eq_true ht)
  have hcard' : st'.1.card = t + 1 := by
    rw [hst'_eq]; dsimp only
    rw [Finset.card_insert_of_notMem hc_not_used, hcard]
  have hused' : ∀ c' ∈ st'.1, n - (t + 1) ≤ (st'.2.2 c').val ∧ st'.2.1 (st'.2.2 c') = c' := by
    rw [hst'_eq]; dsimp only
    intro c' hc'
    rcases Finset.mem_insert.mp hc' with rfl | hc'u
    · simp only [↓reduceIte]
      exact ⟨by omega, trivial⟩
    · have hne_c : c' ≠ c := fun heq ↦ hc_not_used (heq ▸ hc'u)
      have hprev := hused c' hc'u
      have hne_r : colToRow c' ≠ r := fun heq ↦ by
        have := heq ▸ hprev.1
        omega
      simp only [hne_c, ↓reduceIte, hne_r, hprev.2, and_true]
      omega
  have hrow' : ∀ r' : Fin n, n - (t + 1) ≤ r'.val →
      st'.2.1 r' ∈ st'.1 ∧ st'.2.2 (st'.2.1 r') = r' ∧ F (st'.2.1 r') r' := by
    rw [hst'_eq]; dsimp only
    intro r' hr'
    by_cases hrr' : r' = r
    · subst hrr'
      simp only [↓reduceIte, Finset.mem_insert_self, true_and]
      exact hc_row
    · have hne_val : r'.val ≠ r.val := fun h ↦ hrr' (Fin.ext h)
      have hr'_ge : n - t ≤ r'.val := by omega
      have hprev := hrow r' hr'_ge
      have hne_c : rowToCol r' ≠ c := fun heq ↦ hc_not_used (heq ▸ hprev.1)
      simp only [hrr', ↓reduceIte, Finset.mem_insert, hprev.1, or_true, hne_c, hprev.2, and_self]
  exact ⟨hrem_card, hidx_mem, hidx_rank, hc_mem, hc_rank, hcard', hused', hrow'⟩

/-- Global state invariant preserved at every stage `t ≤ n` of `decodeState`. -/
theorem decodeState_invariant {n a m k d : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) {w : Fin n → ℕ}
    (hw : IsValidEncodingWord F m k d w) :
    ∀ t : ℕ, t ≤ n →
      let st := decodeState F a m k d w t
      st.1.card = t ∧
        (∀ c ∈ st.1, n - t ≤ (st.2.2 c).val ∧ st.2.1 (st.2.2 c) = c) ∧
        (∀ r : Fin n, n - t ≤ r.val → st.2.1 r ∈ st.1 ∧ st.2.2 (st.2.1 r) = r ∧ F (st.2.1 r) r)
  | 0, _ => ⟨Finset.card_empty, fun _ hc ↦ absurd hc (Finset.notMem_empty _),
      fun r hr ↦ absurd hr (Nat.not_le_of_lt r.isLt)⟩
  | t + 1, ht => by
    have ih := decodeState_invariant hF ha hkd hw t (by omega)
    have hstep := decodeStep_spec hF ha hkd hw t (by omega) ih.1 ih.2.1 ih.2.2
    exact ⟨hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2⟩

/-- Once `rowToCol` assigns a row `r` by stage `t`, subsequent steps `k' ≥ t` preserve it. -/
theorem decodeState_gt_eq {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (a m k d : ℕ) (w : Fin n → ℕ) (t k' : ℕ) (hk : t ≤ k') :
    let st := decodeState F a m k d w t
    let st' := decodeState F a m k d w k'
    ∀ r : Fin n, n - t ≤ r.val → st'.2.1 r = st.2.1 r := by
  induction k' with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0
    intro _ _ _ _
    rfl
  | succ k' ih =>
    by_cases htk : t ≤ k'
    · intro st st' r hr
      have ih' := ih htk r hr
      change (decodeStep F a m k d w k' (decodeState F a m k d w k')).2.1 r =
        (decodeState F a m k d w t).2.1 r
      dsimp only [decodeStep]
      by_cases hlt : k' < n
      · rw [dite_eq_left_of_eq_true (eq_true hlt)]
        dsimp only
        have hne : r ≠ (⟨k', hlt⟩ : Fin n).rev := by
          intro h
          have hval : r.val = n - (k' + 1) := h ▸ Fin.val_rev ⟨k', hlt⟩
          omega
        simp only [hne, ↓reduceIte]
        exact ih'
      · rw [dite_eq_right_of_eq_false (eq_false hlt)]
        exact ih'
    · have hteq : t = k' + 1 := by omega
      subst hteq
      intro _ _ _ _
      rfl

/-- At stage `t ≤ n`, the gray column set `used` equals `{c | n - t ≤ (colToRow c).val}`. -/
theorem decodeState_used_eq_gt {n a m k d : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) {w : Fin n → ℕ}
    (hw : IsValidEncodingWord F m k d w) (t : ℕ) (ht : t ≤ n) :
    let st := decodeState F a m k d w t
    let colToRow := (decodeState F a m k d w n).2.2
    st.1 = Finset.univ.filter fun c ↦ n - t ≤ (colToRow c).val := by
  have inv_t := decodeState_invariant hF ha hkd hw t ht
  have inv_n := decodeState_invariant hF ha hkd hw n le_rfl
  have hcol_agree : ∀ r : Fin n, n - t ≤ r.val →
      (decodeState F a m k d w n).2.1 r = (decodeState F a m k d w t).2.1 r :=
    decodeState_gt_eq F a m k d w t n ht
  have h_sub : (decodeState F a m k d w t).1 ⊆
      Finset.univ.filter fun c ↦ n - t ≤ ((decodeState F a m k d w n).2.2 c).val := by
    intro c hc
    obtain ⟨hge, heq⟩ := inv_t.2.1 c hc
    have h1 := hcol_agree _ hge
    rw [heq] at h1
    have hinv_c := (inv_n.2.2 ((decodeState F a m k d w t).2.2 c) (by omega)).2.1
    rw [h1] at hinv_c
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv_c]; exact hge⟩
  have huniv : (decodeState F a m k d w n).1 = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [inv_n.1])
  have hbij : ∀ r : Fin n,
      (decodeState F a m k d w n).2.2 ((decodeState F a m k d w n).2.1 r) = r := fun r ↦
    (inv_n.2.2 r (by omega)).2.1
  have hbij2 : ∀ c : Fin n,
      (decodeState F a m k d w n).2.1 ((decodeState F a m k d w n).2.2 c) = c := fun c ↦
    (inv_n.2.1 c (huniv ▸ Finset.mem_univ c)).2
  have himg : (Finset.univ.filter fun c : Fin n ↦
      n - t ≤ ((decodeState F a m k d w n).2.2 c).val).image
      (fun c ↦ ((decodeState F a m k d w n).2.2 c).val) = Finset.Ico (n - t) n := by
    ext k'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨hc, ((decodeState F a m k d w n).2.2 c).isLt⟩
    · rintro ⟨hk1, hk2⟩
      exact ⟨(decodeState F a m k d w n).2.1 ⟨k', hk2⟩,
        by rw [hbij ⟨k', hk2⟩]; exact hk1, by rw [hbij ⟨k', hk2⟩]⟩
  have hinj : Function.Injective fun c : Fin n ↦ ((decodeState F a m k d w n).2.2 c).val :=
    fun c₁ c₂ heq ↦ by
      have hfin : (decodeState F a m k d w n).2.2 c₁ = (decodeState F a m k d w n).2.2 c₂ :=
        Fin.ext heq
      have h2 := congrArg (decodeState F a m k d w n).2.1 hfin
      rwa [hbij2 c₁, hbij2 c₂] at h2
  have hcard_rhs : (Finset.univ.filter fun c : Fin n ↦
      n - t ≤ ((decodeState F a m k d w n).2.2 c).val).card = t := by
    rw [← Finset.card_image_of_injective _ hinj, himg, Nat.card_Ico]
    omega
  exact Finset.eq_of_subset_of_card_le h_sub (by rw [inv_t.1, hcard_rhs])

/-- Decode a valid encoding word `w` into the unique `clawFamily`-avoiding transversal of
Ferrers board `F`. -/
def decodePerm {n a m k d : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) {w : Fin n → ℕ}
    (hw : IsValidEncodingWord F m k d w) : Equiv.Perm (Fin n) :=
  let st := decodeState F a m k d w n
  { toFun := st.2.2
    invFun := st.2.1
    left_inv := fun c ↦ by
      have inv_n := decodeState_invariant hF ha hkd hw n le_rfl
      have hcard : (decodeState F a m k d w n).1.card = n := inv_n.1
      have huniv : (decodeState F a m k d w n).1 = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp [hcard])
      exact (inv_n.2.1 c (huniv ▸ Finset.mem_univ c)).2
    right_inv := fun r ↦ by
      have inv_n := decodeState_invariant hF ha hkd hw n le_rfl
      exact (inv_n.2.2 r (by omega)).2.1 }

/-- The decoded permutation `decodePerm` is a transversal of `F`, avoids `clawFamily`, and
re-encodes to `w`. -/
theorem decodePerm_properties {n a m k d : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) {w : Fin n → ℕ}
    (hw : IsValidEncodingWord F m k d w) :
    (∀ c : Fin n, F c (decodePerm F hF ha hkd hw c)) ∧
      Equiv.Perm.AvoidsBoardPOPSet F (decodePerm F hF ha hkd hw)
        (clawFamily a m k d ha hkd) ∧
      encodeWord F a m k d (decodePerm F hF ha hkd hw) = w := by
  let ω := decodePerm F hF ha hkd hw
  have inv_n := decodeState_invariant hF ha hkd hw n le_rfl
  have htrans : ∀ c : Fin n, F c (ω c) := fun c ↦ by
    have hr := inv_n.2.2 (ω c) (by omega)
    have hc : (decodeState F a m k d w n).2.1 (ω c) = c := ω.symm_apply_apply c
    have hFcr : F ((decodeState F a m k d w n).2.1 (ω c)) (ω c) := hr.2.2
    rwa [hc] at hFcr
  have hstep_all : ∀ s : Fin n,
      whiteColPos F ω s.rev ∈ validIndexSet a m k d (whiteCount F s.rev) ∧
        encodeWord F a m k d ω s = w s := fun s ↦ by
    have inv_s := decodeState_invariant hF ha hkd hw s.val s.isLt.le
    have hstep := decodeStep_spec hF ha hkd hw s.val s.isLt inv_s.1 inv_s.2.1 inv_s.2.2
    have hcol_s : ω.symm s.rev =
        ((rowCols F s.rev \ (decodeState F a m k d w s.val).1).sort (· ≤ ·)).getD
          (((validIndexSet a m k d (whiteCount F s.rev)).sort (· ≤ ·)).getD
            (if (validIndexSet a m k d (whiteCount F s.rev)).card = 1 then 0 else w s - 1) 1 - 1)
          ⟨0, Nat.zero_lt_of_lt s.isLt⟩ := by
      have hagree := decodeState_gt_eq F a m k d w (s.val + 1) n s.isLt
        s.rev (by rw [Fin.val_rev])
      change (decodeState F a m k d w n).2.1 s.rev = _
      rw [hagree]
      change (decodeStep F a m k d w s.val (decodeState F a m k d w s.val)).2.1 s.rev = _
      dsimp only [decodeStep]
      rw [dite_eq_left_of_eq_true (eq_true s.isLt)]
      dsimp only
      simp only [Fin.eta, ↓reduceIte]
    have hused_s : (decodeState F a m k d w s.val).1 =
        Finset.univ.filter fun c ↦ s.rev < ω c := by
      rw [decodeState_used_eq_gt hF ha hkd hw s.val s.isLt.le]
      have hs_lt : s.val < n := s.isLt
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_rev]
      change n - s.val ≤ (ω c).val ↔ n - (s.val + 1) < (ω c).val
      omega
    have hrem_white :
        rowCols F s.rev \ (decodeState F a m k d w s.val).1 = whiteCols F ω s.rev := by
      rw [hused_s]
      ext c
      simp only [Finset.mem_sdiff, mem_rowCols_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt, mem_whiteCols_iff]
    have hpos_eq : whiteColPos F ω s.rev =
        ((validIndexSet a m k d (whiteCount F s.rev)).sort (· ≤ ·)).getD
          (if (validIndexSet a m k d (whiteCount F s.rev)).card = 1 then 0 else w s - 1) 1 := by
      rw [whiteColPos_eq_finsetRank, hcol_s, ← hrem_white]
      simpa only [Fin.eta] using hstep.2.2.2.2.1
    have hmem_s : whiteColPos F ω s.rev ∈ validIndexSet a m k d (whiteCount F s.rev) := by
      rw [hpos_eq]
      simpa only [Fin.eta] using hstep.2.1
    refine ⟨hmem_s, ?_⟩
    rw [encodeWord_def]
    split_ifs with h1
    · have hcnt1 : validCount F m k d s.rev = 1 := by
        rw [← validCount_eq_card F ha hkd s.rev]; exact h1
      exact ((hw s).2.1 hcnt1).symm
    · have hrank : finsetRank (validIndexSet a m k d (whiteCount F s.rev))
          (((validIndexSet a m k d (whiteCount F s.rev)).sort (· ≤ ·)).getD
            (if (validIndexSet a m k d (whiteCount F s.rev)).card = 1 then 0 else w s - 1) 1) =
          (if (validIndexSet a m k d (whiteCount F s.rev)).card = 1 then 0 else w s - 1) + 1 := by
        simpa only [Fin.eta] using hstep.2.2.1
      rw [hpos_eq, hrank]
      have h1' : (validIndexSet a m k d (whiteCount F s.rev)).card ≠ 1 := h1
      have hcnt_eq := validCount_eq_card F ha hkd s.rev
      have h2 : 2 ≤ validCount F m k d s.rev := by have := (hw s).1; omega
      have hw_bounds := (hw s).2.2 h2
      simp only [h1', ↓reduceIte]
      omega
  refine ⟨htrans,
    (avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos hF htrans ha hkd).mpr fun r ↦ ?_,
    funext fun s ↦ (hstep_all s).2⟩
  simpa only [Fin.rev_rev] using (hstep_all r.rev).1

/-- Decoding the encoded word of any avoiding transversal `ω` recovers `ω`. -/
theorem decodePerm_encodeWord {n a m k d : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) {ω : Equiv.Perm (Fin n)}
    (hω : ∀ c : Fin n, F c (ω c))
    (hav : Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily a m k d ha hkd)) :
    decodePerm F hF ha hkd (isValidEncodingWord_encodeWord hF ha hkd hω hav) = ω := by
  let w := encodeWord F a m k d ω
  have hw := isValidEncodingWord_encodeWord hF ha hkd hω hav
  have hprefix : ∀ t : ℕ, t ≤ n →
      (decodeState F a m k d w t).1 = (Finset.univ.filter fun c : Fin n ↦ n - t ≤ (ω c).val) ∧
      ∀ r : Fin n, n - t ≤ r.val → (decodeState F a m k d w t).2.1 r = ω.symm r := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨?_, fun r hr ↦ absurd hr (Nat.not_le_of_lt r.isLt)⟩
      ext c
      simp only [decodeState, Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ,
        Nat.sub_zero, true_and, false_iff, not_le]
      exact (ω c).isLt
    | succ t ih =>
      obtain ⟨ih_used, ih_row⟩ := ih (by omega)
      have inv_t := decodeState_invariant hF ha hkd hw t (by omega)
      have hstep := decodeStep_spec hF ha hkd hw t (by omega) inv_t.1 inv_t.2.1 inv_t.2.2
      let s : Fin n := ⟨t, by omega⟩
      let r : Fin n := s.rev
      have hrem_eq : rowCols F r \ (decodeState F a m k d w t).1 = whiteCols F ω r := by
        have hr_val : r.val = n - (t + 1) := Fin.val_rev s
        rw [ih_used]
        ext c
        simp only [Finset.mem_sdiff, mem_rowCols_iff, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le, mem_whiteCols_iff, Fin.le_def]
        refine and_congr_right fun _ ↦ ?_
        rw [hr_val]
        omega
      let I := validIndexSet a m k d (whiteCount F r)
      let rank0 : ℕ := if I.card = 1 then 0 else w s - 1
      have hmem_pos : whiteColPos F ω r ∈ I :=
        (avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos hF hω ha hkd).mp hav r
      have hidx_eq : (I.sort (· ≤ ·)).getD rank0 1 = whiteColPos F ω r := by
        have hI_pos : 1 ≤ I.card := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hmem_pos⟩)
        have hrank_eq : rank0 = finsetRank I (whiteColPos F ω r) - 1 := by
          change (if I.card = 1 then 0 else encodeWord F a m k d ω s - 1) =
            finsetRank I (whiteColPos F ω r) - 1
          rw [encodeWord_def]
          change (if I.card = 1 then 0
              else (if I.card = 1 then 0 else finsetRank I (whiteColPos F ω r)) - 1) =
            finsetRank I (whiteColPos F ω r) - 1
          by_cases h1 : I.card = 1
          · have hle : finsetRank I (whiteColPos F ω r) ≤ 1 := h1 ▸ finsetRank_le_card I _
            have h1_le := one_le_finsetRank hmem_pos
            simp only [h1, ↓reduceIte]
            omega
          · simp only [h1, ↓reduceIte]
        have hlt : rank0 < (I.sort (· ≤ ·)).length := by
          rw [Finset.length_sort, hrank_eq]
          have h1 := one_le_finsetRank hmem_pos
          have h2 := finsetRank_le_card I (whiteColPos F ω r)
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        simp_rw [hrank_eq]
        exact sort_getElem_finsetRank I hmem_pos
      have hlt_n : t < n := by omega
      have hc_eq : ((rowCols F r \ (decodeState F a m k d w t).1).sort (· ≤ ·)).getD
          ((I.sort (· ≤ ·)).getD rank0 1 - 1) ⟨0, Nat.zero_lt_of_lt hlt_n⟩ = ω.symm r := by
        rw [hrem_eq, hidx_eq, whiteColPos_eq_finsetRank]
        have hmem_symm := symm_mem_whiteCols hω r
        have hlt : finsetRank (whiteCols F ω r) (ω.symm r) - 1 <
            ((whiteCols F ω r).sort (· ≤ ·)).length := by
          rw [Finset.length_sort]
          have h1 := one_le_finsetRank hmem_symm
          have h2 := finsetRank_le_card (whiteCols F ω r) (ω.symm r)
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact sort_getElem_finsetRank (whiteCols F ω r) hmem_symm
      have hst_used : (decodeState F a m k d w (t + 1)).1 =
          insert (ω.symm r) (decodeState F a m k d w t).1 := by
        dsimp only [decodeState, decodeStep]
        rw [dite_eq_left_of_eq_true (eq_true hlt_n)]
        exact congrArg (fun x ↦ insert x (decodeState F a m k d w t).1) hc_eq
      have hst_row : (decodeState F a m k d w (t + 1)).2.1 =
          fun r' ↦ if r' = r then ω.symm r else (decodeState F a m k d w t).2.1 r' := by
        dsimp only [decodeState, decodeStep]
        rw [dite_eq_left_of_eq_true (eq_true hlt_n)]
        exact congrArg (fun x r' ↦ if r' = r then x else (decodeState F a m k d w t).2.1 r') hc_eq
      refine ⟨?_, ?_⟩
      · rw [hst_used, ih_used]
        ext c
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | hge)
          · rw [ω.apply_symm_apply, Fin.val_rev]
          · omega
        · intro hge
          by_cases hcr : ω c = r
          · left; exact (ω.symm_apply_eq.mpr hcr.symm).symm
          · right
            have hne : (ω c).val ≠ r.val := fun h ↦ hcr (Fin.ext h)
            have hr_val : r.val = n - (t + 1) := Fin.val_rev s
            omega
      · intro r' hr'
        rw [hst_row]
        by_cases hrr' : r' = r
        · subst hrr'; simp
        · simp only [hrr', ↓reduceIte]
          have hne : r'.val ≠ r.val := fun h ↦ hrr' (Fin.ext h)
          have hr_val : r.val = n - (t + 1) := Fin.val_rev s
          exact ih_row r' (by omega)
  obtain ⟨_, hrow_n⟩ := hprefix n le_rfl
  refine Equiv.ext fun c ↦ ?_
  have h1 : (decodePerm F hF ha hkd hw).symm (ω c) = ω.symm (ω c) := hrow_n (ω c) (by omega)
  rw [ω.symm_apply_apply] at h1
  exact ((decodePerm F hF ha hkd hw).symm_apply_eq.mp h1).symm

/-- Explicit computable bijection between Ferrers-board transversals avoiding $P^a_{(m,k,d)}$
and the set of valid encoding words for `F`. -/
def encodingEquiv {n a m k d : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) :
    {ω : Equiv.Perm (Fin n) //
      (∀ c : Fin n, F c (ω c)) ∧
        Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily a m k d ha hkd)} ≃
      {w : Fin n → ℕ // IsValidEncodingWord F m k d w} where
  toFun ω := ⟨encodeWord F a m k d ω.1, isValidEncodingWord_encodeWord hF ha hkd ω.2.1 ω.2.2⟩
  invFun w :=
    let props := decodePerm_properties hF ha hkd w.2
    ⟨decodePerm F hF ha hkd w.2, props.1, props.2.1⟩
  left_inv ω := Subtype.ext (decodePerm_encodeWord hF ha hkd ω.2.1 ω.2.2)
  right_inv w := Subtype.ext (decodePerm_properties hF ha hkd w.2).2.2

@[simp, grind =]
theorem encodingEquiv_apply {n a m k d : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m)
    (ω : {ω : Equiv.Perm (Fin n) //
      (∀ c : Fin n, F c (ω c)) ∧
        Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily a m k d ha hkd)}) :
    (encodingEquiv F hF ha hkd ω).1 = encodeWord F a m k d ω.1 := rfl

@[simp, grind =]
theorem encodingEquiv_symm_apply {n a m k d : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hkd : a + k * d ≤ m)
    (w : {w : Fin n → ℕ // IsValidEncodingWord F m k d w}) :
    ((encodingEquiv F hF ha hkd).symm w).1 = decodePerm F hF ha hkd w.2 := rfl

/-- The cardinality of $S_F(P^a_{(m,k,d)})$ equals `∏ r : Fin n, validCount F m k d r`. -/
theorem natCard_boardAvoiding_eq_prod_validCount {n a m k d : ℕ}
    (F : Fin n → Fin n → Prop) [DecidableRel F] (hF : IsFerrersBoard F)
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m) :
    Nat.card {ω : Equiv.Perm (Fin n) //
      (∀ c : Fin n, F c (ω c)) ∧
        Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily a m k d ha hkd)} =
      ∏ r : Fin n, validCount F m k d r := by
  rw [Nat.card_congr (encodingEquiv F hF ha hkd), natCard_validEncodingWord]

end EncodingAndDecoding

/-! ### 4. Worked example (`main.tex`, Figures 2 and 3) -/

section WorkedExample

/-- The Ferrers board $\lambda = (6,6,6,6,5,3)$ with bottom-to-top row lengths. -/
def workedBoard : Fin 6 → Fin 6 → Prop :=
  boardOfRowLengths ![6, 6, 6, 6, 5, 3]

/-- Computable decidability of `workedBoard`. -/
instance instDecidableRelWorkedBoard : DecidableRel workedBoard :=
  instDecidableRelBoardOfRowLengths _

/-- `workedBoard` is a Ferrers board. -/
theorem isFerrersBoard_workedBoard : IsFerrersBoard workedBoard :=
  isFerrersBoard_boardOfRowLengths (by decide)

/-- The transversal $T_\lambda = (2,6,5,1,3,4)$ (0-indexed `![1,5,4,0,2,3]`) of `workedBoard`. -/
def workedTransversal : Equiv.Perm (Fin 6) where
  toFun := ![1, 5, 4, 0, 2, 3]
  invFun := ![3, 0, 4, 5, 2, 1]
  left_inv := by decide
  right_inv := by decide

/-- The encoding word $w_{T_\lambda} = (2,1,2,3,1,0)$. -/
def workedEncodingWord : Fin 6 → ℕ := ![2, 1, 2, 3, 1, 0]

/-- The decoded transversal $T'_\lambda = (5,6,2,1,4,3)$ (0-indexed `![4,5,1,0,3,2]`). -/
def workedImageTransversal : Equiv.Perm (Fin 6) where
  toFun := ![4, 5, 1, 0, 3, 2]
  invFun := ![3, 2, 5, 4, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- `workedTransversal` is a valid transversal of `workedBoard` avoiding $P^1_{(4,1,2)}$. -/
theorem workedTransversal_avoids_clawFamily_1 :
    (∀ c : Fin 6, workedBoard c (workedTransversal c)) ∧
      Equiv.Perm.AvoidsBoardPOPSet workedBoard workedTransversal
        (clawFamily 1 4 1 2 (by decide) (by decide)) :=
  ⟨by decide,
    (avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos isFerrersBoard_workedBoard
      (by decide) (by decide) (by decide)).mpr (by decide)⟩

/-- `workedImageTransversal` is a valid transversal of `workedBoard` avoiding $P^2_{(4,1,2)}$. -/
theorem workedImageTransversal_avoids_clawFamily_2 :
    (∀ c : Fin 6, workedBoard c (workedImageTransversal c)) ∧
      Equiv.Perm.AvoidsBoardPOPSet workedBoard workedImageTransversal
        (clawFamily 2 4 1 2 (by decide) (by decide)) :=
  ⟨by decide,
    (avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos isFerrersBoard_workedBoard
      (by decide) (by decide) (by decide)).mpr (by decide)⟩

/-- Encoding `workedTransversal` under $P^1_{(4,1,2)}$ produces `workedEncodingWord`
(`(2,1,2,3,1,0)`), and decoding under $P^2_{(4,1,2)}$ produces
`workedImageTransversal = (5,6,2,1,4,3)`, which avoids $P^2_{(4,1,2)}$ on `workedBoard`. -/
theorem workedExample_roundtrip :
    encodeWord workedBoard 1 4 1 2 workedTransversal = workedEncodingWord ∧
      IsValidEncodingWord workedBoard 4 1 2 workedEncodingWord ∧
      ((encodingEquiv workedBoard isFerrersBoard_workedBoard
          (by decide : 1 ≤ 2) (by decide : 2 + 1 * 2 ≤ 4)).symm
        ((encodingEquiv workedBoard isFerrersBoard_workedBoard
            (by decide : 1 ≤ 1) (by decide : 1 + 1 * 2 ≤ 4))
          ⟨workedTransversal, workedTransversal_avoids_clawFamily_1⟩)).1 =
        workedImageTransversal ∧
      Equiv.Perm.AvoidsBoardPOPSet workedBoard workedImageTransversal
        (clawFamily 2 4 1 2 (by decide) (by decide)) := by
  have henc1 : encodeWord workedBoard 1 4 1 2 workedTransversal = workedEncodingWord := by
    funext s
    fin_cases s <;> decide
  have henc2 : encodeWord workedBoard 2 4 1 2 workedImageTransversal = workedEncodingWord := by
    funext s
    fin_cases s <;> decide
  have hw : IsValidEncodingWord workedBoard 4 1 2 workedEncodingWord := by
    rw [← henc1]
    exact isValidEncodingWord_encodeWord isFerrersBoard_workedBoard (by decide) (by decide)
      workedTransversal_avoids_clawFamily_1.1 workedTransversal_avoids_clawFamily_1.2
  have hphi2 : (encodingEquiv workedBoard isFerrersBoard_workedBoard
      (by decide : 1 ≤ 2) (by decide : 2 + 1 * 2 ≤ 4))
      ⟨workedImageTransversal, workedImageTransversal_avoids_clawFamily_2⟩ =
      ⟨workedEncodingWord, hw⟩ := Subtype.ext henc2
  have hphi1 : (encodingEquiv workedBoard isFerrersBoard_workedBoard
      (by decide : 1 ≤ 1) (by decide : 1 + 1 * 2 ≤ 4))
      ⟨workedTransversal, workedTransversal_avoids_clawFamily_1⟩ =
      ⟨workedEncodingWord, hw⟩ := Subtype.ext henc1
  refine ⟨henc1, hw, ?_, workedImageTransversal_avoids_clawFamily_2.2⟩
  rw [hphi1, ← hphi2, Equiv.symm_apply_apply]

end WorkedExample

end Papers.arxiv_2604_27683
