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

public import Papers.arxiv_2604_27683.PartiallyOrderedPattern

/-!
# Valid Positions and Cardinality Formulas for the Claw-POP Encoding

This module defines the valid-position index set $I$ (`validIndexSet`), the remaining white
columns `whiteCols` and invariant white column count `whiteCount` at each top-down insertion step
on a Ferrers board `F`, and establishes:
- Lemma 4 & Note 3: characterization of valid positions for avoiding $P^a_{(m,k,d)}$ (`l ≥ m`
  and `l < m`), together with the equivalence between global board avoidance of $P^a_{(m,k,d)}$
  and local validity at every row;
- Theorem 5 & Note 5: exact cardinality formula for $|I|$, showing it equals
  $m - kd - 1 + k \cdot \max(0, d - l + m - 1)$ and is independent of the boundary parameter $a$;
- Corollary 6: non-negativity of the cardinality formula;
- Corollary 7: characterization of when $|I| = 0$ ($a = 1$, $m = kd + 1$, and $l \ge d(k+1)$);
- Note 6: non-existence of avoiding transversals whenever any row has $|I| = 0$ or insufficient
  white columns.

## Main declarations

- `validIndexSet`, `validIndexSet_of_lt`, `validIndexSet_subset_Icc`,
  `mem_validIndexSet_iff_no_claw_bounds`: the valid-position set $I$ and its unified
  bound characterization.
- `whiteCols`, `whiteCount`, `whiteColPos`, `card_whiteCols_eq`, `one_le_whiteColPos`,
  `whiteColPos_le_whiteCount`: white-column tracking during top-down Ferrers insertion.
- `mem_validIndexSet_iff_no_claw_at_row`, `avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos`:
  row-by-row characterization of $P^a_{(m,k,d)}$-avoidance on any Ferrers board (Lemma 4,
  Note 3).
- `validIndexSet_card`, `validIndexSet_card_int`, `validIndexSet_card_indep_a`: cardinality
  formula for $|I|$ and $a$-invariance (Theorem 5, Note 5).
- `validIndexFormula_nonneg`, `validIndexSet_card_eq_zero_iff`,
  `isEmpty_boardAvoiding_of_card_validIndexSet_eq_zero`: Corollaries 6 and 7 and Note 6.

## Source correspondence

Corresponds to Section 2 (Lemma 4 through Note 6) of `arXiv:2604.27683`:
- Lemma 4 (valid position set $I$, `l ≥ m`) and Note 3 (`l < m`):
  `validIndexSet`, `validIndexSet_of_lt`, `mem_validIndexSet_iff_no_claw_at_row`,
  `avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos`.
- Theorem 5 (`\label{size_I}`) and Note 5: `validIndexSet_card`, `validIndexSet_card_int`,
  `validIndexSet_card_indep_a`.
- Corollary 6 (non-negativity of the formula): `validIndexFormula_nonneg`.
- Corollary 7 (empty $I$ iff $a = 1$, $m = kd + 1$, $l \ge d(k+1)$):
  `validIndexSet_card_eq_zero_iff`.
- Note 6 (`|I| = 0` yields empty $S_\lambda(P^a_{(m,k,d)})$):
  `isEmpty_boardAvoiding_of_card_validIndexSet_eq_zero`.
- Convention note: Corollary 7 inherits the positive-$k$ standing hypothesis from Corollary 6,
  captured in generalized form via `k = 0 → d = 0` per Note 2.
-/

@[expose] public section

namespace Papers.arxiv_2604_27683

/-! ### 1. The valid-position index set `I` -/

section ValidIndexSet

/-- The valid-position index set `I ⊆ {1, ..., l}` for placing an entry in a row with `l` white
columns while avoiding `P^a_{(m,k,d)}`: `[l]` when `l < m`, and
`[a - 1] ∪ {i ∈ [l] \ {a + j d} | ∀ j ≤ k, a + j d < i → l - i < m - (a + j d)}` when
`m ≤ l`. -/
def validIndexSet (a m k d l : ℕ) : Finset ℕ :=
  if l < m then Finset.Icc 1 l
  else
    Finset.Icc 1 (a - 1) ∪
      ((Finset.Icc 1 l \ (Finset.univ : Finset (Fin (k + 1))).image (fun j ↦ a + j.val * d)).filter
        fun i ↦ ∀ j : Fin (k + 1), a + j.val * d < i → l - i < m - (a + j.val * d))

theorem validIndexSet_def (a m k d l : ℕ) :
    validIndexSet a m k d l =
      if l < m then Finset.Icc 1 l
      else
        Finset.Icc 1 (a - 1) ∪
          ((Finset.Icc 1 l \
              (Finset.univ : Finset (Fin (k + 1))).image (fun j ↦ a + j.val * d)).filter
            fun i ↦ ∀ j : Fin (k + 1), a + j.val * d < i → l - i < m - (a + j.val * d)) :=
  rfl

/-- If `l < m`, then every white column position `1, ..., l` is valid. -/
@[simp, grind =]
theorem validIndexSet_of_lt (a m k d l : ℕ) (h : l < m) :
    validIndexSet a m k d l = Finset.Icc 1 l := by
  rw [validIndexSet_def]
  split_ifs
  rfl

/-- Every element of `validIndexSet a m k d l` lies in `Finset.Icc 1 l` whenever `a ≤ m` or
`l < m`. -/
theorem validIndexSet_subset_Icc {a m k d l : ℕ} (h : a ≤ m ∨ l < m) :
    validIndexSet a m k d l ⊆ Finset.Icc 1 l := by
  rw [validIndexSet_def]
  split_ifs with hlt
  · exact Finset.Subset.rfl
  · rcases h with ham | hlt'
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter, Finset.mem_sdiff] at hi ⊢
      rcases hi with ⟨hi1, hia⟩ | ⟨⟨⟨hi1, hil⟩, _⟩, _⟩
      · exact ⟨hi1, by omega⟩
      · exact ⟨hi1, hil⟩
    · exact absurd hlt' hlt

@[simp, grind =]
theorem mem_validIndexSet_of_le {a m k d l : ℕ} (hml : m ≤ l) (i : ℕ) :
    i ∈ validIndexSet a m k d l ↔
      i ∈ Finset.Icc 1 (a - 1) ∨
        (i ∈ Finset.Icc 1 l ∧ (∀ j : Fin (k + 1), a + j.val * d ≠ i) ∧
          ∀ j : Fin (k + 1), a + j.val * d < i → l - i < m - (a + j.val * d)) := by
  rw [validIndexSet_def]
  split_ifs with hlt
  · exact absurd hml (not_le_of_gt hlt)
  · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_univ, true_and, not_exists, and_assoc]

/-- Unified characterization of `validIndexSet`: `i ∈ validIndexSet a m k d l` iff `1 ≤ i ≤ l`
and for no `j ≤ k` are there at least `a + j*d - 1` entries before `i` and at least
`m - (a + j*d)` entries after `i`. -/
theorem mem_validIndexSet_iff_no_claw_bounds {a m k d l : ℕ}
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m) (i : ℕ) :
    i ∈ validIndexSet a m k d l ↔
      i ∈ Finset.Icc 1 l ∧
        ∀ j : Fin (k + 1), ¬ (a + j.val * d ≤ i ∧ m - (a + j.val * d) ≤ l - i) := by
  have hle_m : ∀ j : Fin (k + 1), a + j.val * d ≤ m := fun j ↦ by
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    have hm : j.val * d ≤ k * d := Nat.mul_le_mul_right d hj
    omega
  by_cases hlm : l < m
  · rw [validIndexSet_of_lt _ _ _ _ _ hlm, Finset.mem_Icc]
    refine ⟨fun ⟨hi1, hil⟩ ↦ ⟨⟨hi1, hil⟩, fun j ⟨h1, h2⟩ ↦ ?_⟩, fun ⟨hi, _⟩ ↦ hi⟩
    have hj := hle_m j
    omega
  · have hml : m ≤ l := not_lt.mp hlm
    rw [mem_validIndexSet_of_le hml]
    constructor
    · rintro (hi | ⟨hi, hne, hlt⟩)
      · rw [Finset.mem_Icc] at hi
        refine ⟨Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, fun j ⟨h1, _⟩ ↦ by omega⟩
      · refine ⟨hi, fun j ⟨hle, hge⟩ ↦ ?_⟩
        rcases eq_or_lt_of_le hle with heq | hltj
        · exact hne j heq
        · exact (hlt j hltj).not_ge hge
    · rintro ⟨hi, hno⟩
      have hi' := Finset.mem_Icc.mp hi
      by_cases hia : i < a
      · exact Or.inl (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩)
      · refine Or.inr ⟨hi, fun j heq ↦ ?_, fun j hltj ↦ ?_⟩
        · refine hno j ⟨heq.le, ?_⟩
          have hj := hle_m j
          omega
        · by_contra hge
          rw [not_lt] at hge
          exact hno j ⟨hltj.le, hge⟩

end ValidIndexSet

/-! ### 2. White columns and row-by-row characterization on Ferrers boards -/

section WhiteColumns

/-- The finset of white (still available) columns lying in row `r` when placing row `r` in the
top-down insertion process for a transversal `ω`. -/
def whiteCols {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (ω : Equiv.Perm (Fin n))
    (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c ↦ F c r ∧ ω c ≤ r

/-- The invariant number of white columns in row `r` of a Ferrers board `F`. -/
def whiteCount {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (r : Fin n) : ℕ :=
  rowLength F r - (n - 1 - r.val)

/-- The 1-indexed position of `ω`'s entry in row `r` among the white columns `whiteCols F ω r`. -/
def whiteColPos {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (ω : Equiv.Perm (Fin n))
    (r : Fin n) : ℕ :=
  ((whiteCols F ω r).filter fun c ↦ c ≤ ω.symm r).card

theorem whiteCols_def {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (ω : Equiv.Perm (Fin n)) (r : Fin n) :
    whiteCols F ω r = Finset.univ.filter fun c ↦ F c r ∧ ω c ≤ r := rfl

theorem whiteCount_def {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F] (r : Fin n) :
    whiteCount F r = rowLength F r - (n - 1 - r.val) := rfl

theorem whiteColPos_def {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (ω : Equiv.Perm (Fin n)) (r : Fin n) :
    whiteColPos F ω r = ((whiteCols F ω r).filter fun c ↦ c ≤ ω.symm r).card := rfl

@[simp, grind =]
theorem mem_whiteCols_iff {n : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (ω : Equiv.Perm (Fin n)) (r c : Fin n) :
    c ∈ whiteCols F ω r ↔ F c r ∧ ω c ≤ r := by
  simp [whiteCols_def]

/-- The column occupied by `ω` in row `r` belongs to `whiteCols F ω r` whenever `ω` is a
transversal of `F`. -/
theorem symm_mem_whiteCols {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    {ω : Equiv.Perm (Fin n)} (hω : ∀ c, F c (ω c)) (r : Fin n) :
    ω.symm r ∈ whiteCols F ω r := by
  rw [mem_whiteCols_iff, ω.apply_symm_apply]
  exact ⟨by simpa only [ω.apply_symm_apply] using hω (ω.symm r), le_rfl⟩

private theorem card_gt_rows {n : ℕ} (ω : Equiv.Perm (Fin n)) (r : Fin n) :
    (Finset.univ.filter fun c : Fin n ↦ r < ω c).card = n - 1 - r.val := by
  have himg : (Finset.univ.filter fun c : Fin n ↦ r < ω c).image (fun c ↦ (ω c).val) =
      Finset.Ico (r.val + 1) n := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨hc, (ω c).isLt⟩
    · rintro ⟨hrk, hkn⟩
      exact ⟨ω.symm ⟨k, hkn⟩, by simp only [ω.apply_symm_apply]; exact hrk, by simp⟩
  have hinj : Function.Injective fun c : Fin n ↦ (ω c).val :=
    fun _ _ h ↦ ω.injective (Fin.ext h)
  rw [← Finset.card_image_of_injective _ hinj, himg, Nat.card_Ico]
  omega

/-- For any Ferrers board `F` and transversal `ω`, `(whiteCols F ω r).card` equals the
`ω`-independent invariant `whiteCount F r`. -/
theorem card_whiteCols_eq {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) {ω : Equiv.Perm (Fin n)} (hω : ∀ c, F c (ω c)) (r : Fin n) :
    (whiteCols F ω r).card = whiteCount F r := by
  have hpart : rowCols F r =
      whiteCols F ω r ∪ (Finset.univ.filter fun c : Fin n ↦ r < ω c) := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_rowCols_iff, mem_whiteCols_iff]
    constructor
    · intro hFcr
      rcases le_or_gt (ω c) r with hle | hgt
      · exact Or.inl ⟨hFcr, hle⟩
      · exact Or.inr hgt
    · rintro (⟨hFcr, _⟩ | hgt)
      · exact hFcr
      · exact hF le_rfl hgt.le (hω c)
  have hdisj : Disjoint (whiteCols F ω r) (Finset.univ.filter fun c : Fin n ↦ r < ω c) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [mem_whiteCols_iff] at hc1
    rw [Finset.mem_filter] at hc2
    exact hc1.2.not_gt hc2.2
  have hcard : rowLength F r = (whiteCols F ω r).card + (n - 1 - r.val) := by
    rw [rowLength_def, hpart, Finset.card_union_of_disjoint hdisj, card_gt_rows]
  rw [whiteCount_def, hcard, Nat.add_sub_cancel]

/-- In any Ferrers board admitting a transversal `ω`, row `r` strictly exceeds `n - 1 - r` in
length, so `1 ≤ whiteCount F r`. -/
theorem lt_rowLength_of_transversal {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) {ω : Equiv.Perm (Fin n)} (hω : ∀ c, F c (ω c)) (r : Fin n) :
    n - 1 - r.val < rowLength F r := by
  have hpos : 0 < (whiteCols F ω r).card := Finset.card_pos.mpr ⟨_, symm_mem_whiteCols hω r⟩
  rw [card_whiteCols_eq hF hω r, whiteCount_def] at hpos
  omega

/-- `1 ≤ whiteColPos F ω r` whenever `ω` is a transversal of `F`. -/
theorem one_le_whiteColPos {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    {ω : Equiv.Perm (Fin n)} (hω : ∀ c, F c (ω c)) (r : Fin n) :
    1 ≤ whiteColPos F ω r := by
  rw [whiteColPos_def]
  exact Nat.succ_le_of_lt
    (Finset.card_pos.mpr ⟨ω.symm r, Finset.mem_filter.mpr ⟨symm_mem_whiteCols hω r, le_rfl⟩⟩)

/-- `whiteColPos F ω r ≤ whiteCount F r` for any Ferrers board `F` and transversal `ω`. -/
theorem whiteColPos_le_whiteCount {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) {ω : Equiv.Perm (Fin n)} (hω : ∀ c, F c (ω c)) (r : Fin n) :
    whiteColPos F ω r ≤ whiteCount F r := by
  rw [whiteColPos_def, ← card_whiteCols_eq hF hω r]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem card_lt_whiteCols_eq {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    {ω : Equiv.Perm (Fin n)} (hω : ∀ c, F c (ω c)) (r : Fin n) :
    ((whiteCols F ω r).filter fun c ↦ c < ω.symm r).card = whiteColPos F ω r - 1 := by
  have hsplit : (whiteCols F ω r).filter (fun c ↦ c ≤ ω.symm r) =
      insert (ω.symm r) ((whiteCols F ω r).filter fun c ↦ c < ω.symm r) := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_filter, le_iff_lt_or_eq]
    constructor
    · rintro ⟨hc, hlt | heq⟩
      · exact Or.inr ⟨hc, hlt⟩
      · exact Or.inl heq
    · rintro (rfl | ⟨hc, hlt⟩)
      · exact ⟨symm_mem_whiteCols hω r, Or.inr rfl⟩
      · exact ⟨hc, Or.inl hlt⟩
  have hnot : ω.symm r ∉ (whiteCols F ω r).filter (fun c ↦ c < ω.symm r) := by
    simp
  rw [whiteColPos_def, hsplit, Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]

private theorem card_gt_whiteCols_eq {n : ℕ} {F : Fin n → Fin n → Prop} [DecidableRel F]
    (hF : IsFerrersBoard F) {ω : Equiv.Perm (Fin n)} (hω : ∀ c, F c (ω c)) (r : Fin n) :
    ((whiteCols F ω r).filter fun c ↦ ω.symm r < c).card =
      whiteCount F r - whiteColPos F ω r := by
  have hpart : whiteCols F ω r =
      (whiteCols F ω r).filter (fun c ↦ c ≤ ω.symm r) ∪
        (whiteCols F ω r).filter (fun c ↦ ω.symm r < c) := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hc
      rcases le_or_gt c (ω.symm r) with hle | hgt
      · exact Or.inl ⟨hc, hle⟩
      · exact Or.inr ⟨hc, hgt⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hdisj : Disjoint ((whiteCols F ω r).filter fun c ↦ c ≤ ω.symm r)
      ((whiteCols F ω r).filter fun c ↦ ω.symm r < c) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact (Finset.mem_filter.mp hc1).2.not_gt (Finset.mem_filter.mp hc2).2
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, card_whiteCols_eq hF hω r, ← whiteColPos_def] at hcard
  omega

/-- Helper: there exists a strictly increasing embedding `e : Fin m ↪o Fin n` in `S` sending `r₀`
to `c₀ ∈ S` iff `S` has at least `r₀` elements `< c₀` and at least `m - 1 - r₀` elements `> c₀`.
-/
private theorem exists_orderEmb_root_eq_iff {n m : ℕ} (S : Finset (Fin n)) {c₀ : Fin n}
    (hc₀ : c₀ ∈ S) (r₀ : Fin m) :
    (∃ e : Fin m ↪o Fin n, (∀ i, e i ∈ S) ∧ e r₀ = c₀) ↔
      r₀.val ≤ (S.filter fun c ↦ c < c₀).card ∧
        m - 1 - r₀.val ≤ (S.filter fun c ↦ c₀ < c).card := by
  let L := S.filter fun c ↦ c < c₀
  let R := S.filter fun c ↦ c₀ < c
  constructor
  · rintro ⟨e, heS, her⟩
    constructor
    · let f : Fin r₀.val → L := fun i ↦
        ⟨e ⟨i.val, Nat.lt_trans i.isLt r₀.isLt⟩, Finset.mem_filter.mpr
          ⟨heS _, her ▸ e.strictMono (Fin.lt_def.mpr i.isLt)⟩⟩
      have hf : Function.Injective f := fun i j hij ↦ Fin.ext <| by
        have h1 : (⟨i.val, Nat.lt_trans i.isLt r₀.isLt⟩ : Fin m) =
            ⟨j.val, Nat.lt_trans j.isLt r₀.isLt⟩ :=
          e.injective (congrArg Subtype.val hij)
        exact congrArg (Fin.val (n := m)) h1
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hf
    · let f : Fin (m - 1 - r₀.val) → R := fun i ↦
        ⟨e ⟨r₀.val + 1 + i.val, by have := i.isLt; omega⟩, Finset.mem_filter.mpr
          ⟨heS _, by
            rw [← her]
            exact e.strictMono (Fin.lt_def.mpr
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self r₀.val) (Nat.le_add_right _ i.val)))⟩⟩
      have hf : Function.Injective f := fun i j hij ↦ Fin.ext <| by
        have h1 : (⟨r₀.val + 1 + i.val, by have := i.isLt; omega⟩ : Fin m) =
            ⟨r₀.val + 1 + j.val, by have := j.isLt; omega⟩ :=
          e.injective (congrArg Subtype.val hij)
        have h2 : r₀.val + 1 + i.val = r₀.val + 1 + j.val := congrArg (Fin.val (n := m)) h1
        omega
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hf
  · rintro ⟨hL, hR⟩
    have hL' : r₀.val ≤ L.card := hL
    have hR' : m - 1 - r₀.val ≤ R.card := hR
    let eL := L.orderEmbOfFin (rfl : L.card = L.card)
    let eR := R.orderEmbOfFin (rfl : R.card = R.card)
    let g : Fin m → Fin n := fun i ↦
      if hi : i.val < r₀.val then eL ⟨i.val, Nat.lt_of_lt_of_le hi hL'⟩
      else if heq : i.val = r₀.val then c₀
      else eR ⟨i.val - r₀.val - 1, by
        have hi_lt : i.val < m := i.isLt
        have hgt : r₀.val < i.val := Nat.lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heq)
        omega⟩
    have hg_lt : ∀ i : Fin m, i.val < r₀.val → g i < c₀ := fun i hi ↦ by
      simp only [g, hi, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem L rfl _)).2
    have hg_eq : ∀ i : Fin m, i.val = r₀.val → g i = c₀ := fun i hi ↦ by
      rw [Fin.ext hi]
      simp only [g, lt_irrefl, ↓reduceDIte]
    have hgt_g : ∀ i : Fin m, r₀.val < i.val → c₀ < g i := fun i hi ↦ by
      have hn1 : ¬ i.val < r₀.val := by omega
      have hn2 : i.val ≠ r₀.val := by omega
      simp only [g, hn1, ↓reduceDIte, hn2]
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem R rfl _)).2
    have hg_mono : StrictMono g := fun i j hij ↦ by
      have hij' : i.val < j.val := hij
      by_cases hi : i.val < r₀.val
      · by_cases hj : j.val < r₀.val
        · simp only [g, hi, hj, ↓reduceDIte]
          exact eL.strictMono (Fin.lt_def.mpr hij')
        · rcases eq_or_lt_of_le (not_lt.mp hj) with hjeq | hjgt
          · rw [hg_eq j hjeq.symm]
            exact hg_lt i hi
          · exact lt_trans (hg_lt i hi) (hgt_g j hjgt)
      · rcases eq_or_lt_of_le (not_lt.mp hi) with hieq | higt
        · have hjgt : r₀.val < j.val := by omega
          rw [hg_eq i hieq.symm]
          exact hgt_g j hjgt
        · have hjgt : r₀.val < j.val := by omega
          have hnj : ¬ j.val < r₀.val := by omega
          have hnei : i.val ≠ r₀.val := by omega
          have hnej : j.val ≠ r₀.val := by omega
          simp only [g, hi, hnj, ↓reduceDIte, hnei, hnej]
          exact eR.strictMono (Fin.lt_def.mpr (by dsimp; omega))
    refine ⟨OrderEmbedding.ofStrictMono g hg_mono, fun i ↦ ?_, ?_⟩
    · dsimp only [OrderEmbedding.coe_ofStrictMono, g]
      split_ifs with h1 h2
      · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem L rfl _)).1
      · exact hc₀
      · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem R rfl _)).1
    · dsimp only [OrderEmbedding.coe_ofStrictMono, g]
      have hn : ¬ r₀.val < r₀.val := lt_irrefl _
      simp only [hn, ↓reduceDIte]

/-- At row `r` of a Ferrers board `F`, `whiteColPos F ω r ∈ validIndexSet` iff placing `ω.symm r`
at row `r` creates no occurrence of `clawFamily` with root `(ω.symm r, r)` using white columns
of row `r`. -/
theorem mem_validIndexSet_iff_no_claw_at_row {n a m k d : ℕ}
    {F : Fin n → Fin n → Prop} [DecidableRel F] (hF : IsFerrersBoard F)
    {ω : Equiv.Perm (Fin n)} (hω : ∀ c, F c (ω c)) (ha : 1 ≤ a) (hkd : a + k * d ≤ m)
    (r : Fin n) :
    whiteColPos F ω r ∈ validIndexSet a m k d (whiteCount F r) ↔
      ∀ j : Fin (k + 1), ∀ hlt : a - 1 + j.val * d < m,
        ¬ ∃ e : Fin m ↪o Fin n,
          (∀ i : Fin m, e i ∈ whiteCols F ω r) ∧ e ⟨a - 1 + j.val * d, hlt⟩ = ω.symm r := by
  rw [mem_validIndexSet_iff_no_claw_bounds ha hkd]
  have h1 := one_le_whiteColPos hω r
  have h2 := whiteColPos_le_whiteCount hF hω r
  rw [Finset.mem_Icc, and_iff_right ⟨h1, h2⟩]
  refine forall_congr' fun j ↦ ?_
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  have hm : j.val * d ≤ k * d := Nat.mul_le_mul_right d hj
  have hlt : a - 1 + j.val * d < m := by omega
  constructor
  · intro h hlt' ⟨e, heS, her⟩
    have hbounds := (exists_orderEmb_root_eq_iff (whiteCols F ω r) (symm_mem_whiteCols hω r)
      ⟨a - 1 + j.val * d, hlt'⟩).mp ⟨e, heS, her⟩
    rw [card_lt_whiteCols_eq hω r, card_gt_whiteCols_eq hF hω r] at hbounds
    exact h ⟨by dsimp at hbounds; omega, by dsimp at hbounds; omega⟩
  · intro h ⟨hle, hge⟩
    refine h hlt ((exists_orderEmb_root_eq_iff (whiteCols F ω r) (symm_mem_whiteCols hω r)
      ⟨a - 1 + j.val * d, hlt⟩).mpr ⟨?_, ?_⟩)
    · rw [card_lt_whiteCols_eq hω r]; dsimp; omega
    · rw [card_gt_whiteCols_eq hF hω r]; dsimp; omega

/-- Complete row-by-row characterization of `clawFamily`-avoidance on a Ferrers board `F`: a
transversal `ω` of `F` avoids `P^a_{(m,k,d)}` inside `F` iff at every row `r`, its white-column
index lies in `validIndexSet`. -/
theorem avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos {n a m k d : ℕ}
    {F : Fin n → Fin n → Prop} [DecidableRel F] (hF : IsFerrersBoard F)
    {ω : Equiv.Perm (Fin n)} (hω : ∀ c, F c (ω c)) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) :
    Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily a m k d ha hkd) ↔
      ∀ r : Fin n, whiteColPos F ω r ∈ validIndexSet a m k d (whiteCount F r) := by
  rw [Equiv.Perm.avoidsBoardPOPSet_clawFamily_iff ha hkd]
  constructor
  · intro h r
    rw [mem_validIndexSet_iff_no_claw_at_row hF hω ha hkd r]
    rintro j hlt ⟨e, heS, her⟩
    refine h j hlt ((Equiv.Perm.containsBoardPOP_clawPOP_iff F ω ⟨a - 1 + j.val * d, hlt⟩).mpr
      ⟨e, fun i i' ↦ ?_, fun i hi ↦ ?_⟩)
    · have hiS := (mem_whiteCols_iff F ω r (e i)).mp (heS i)
      have hi'S := (mem_whiteCols_iff F ω r (e i')).mp (heS i')
      exact hF le_rfl hi'S.2 hiS.1
    · have hiS := (mem_whiteCols_iff F ω r (e i)).mp (heS i)
      have hne : e i ≠ ω.symm r := fun heq ↦ hi (e.injective (heq.trans her.symm))
      have hne_row : ω (e i) ≠ r := fun heq ↦ hne (by rw [← heq, ω.symm_apply_apply])
      rw [her, ω.apply_symm_apply]
      exact lt_of_le_of_ne hiS.2 hne_row
  · intro h j hlt hcont
    rcases (Equiv.Perm.containsBoardPOP_clawPOP_iff F ω ⟨a - 1 + j.val * d, hlt⟩).mp hcont with
      ⟨e, hFe, hroot⟩
    let r₀ : Fin n := ω (e ⟨a - 1 + j.val * d, hlt⟩)
    have hr := (mem_validIndexSet_iff_no_claw_at_row hF hω ha hkd r₀).mp (h r₀) j hlt
    refine hr ⟨e, fun i ↦ ?_, (ω.symm_apply_apply _).symm⟩
    rw [mem_whiteCols_iff]
    refine ⟨hFe i ⟨a - 1 + j.val * d, hlt⟩, ?_⟩
    by_cases hi : i = ⟨a - 1 + j.val * d, hlt⟩
    · rw [hi]
    · exact (hroot i hi).le

end WhiteColumns

/-! ### 3. Cardinality of `I` (Theorem 5, Note 5, Corollaries 6 and 7, Note 6) -/

section CardinalityOfI

private def validBase (a : ℕ) : Finset ℕ := Finset.Icc 1 (a - 1)

private def validGap (a d l m j : ℕ) : Finset ℕ :=
  Finset.Icc (a + j * d + (l - m + 1)) (a + (j + 1) * d - 1)

private def validTerm (a k d l m : ℕ) : Finset ℕ :=
  Finset.Icc (a + k * d + (l - m + 1)) l

private lemma mem_validIndexSet_iff_partition {a m k d l : ℕ}
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m) (hml : m ≤ l) (i : ℕ) :
    i ∈ validIndexSet a m k d l ↔
      i ∈ validBase a ∨
        (∃ j ∈ Finset.range k, i ∈ validGap a d l m j) ∨
        i ∈ validTerm a k d l m := by
  rw [mem_validIndexSet_iff_no_claw_bounds ha hkd, Finset.mem_Icc]
  have hle_m : ∀ p : Fin (k + 1), a + p.val * d ≤ m := fun p ↦ by
    have hp : p.val ≤ k := Nat.lt_succ_iff.mp p.isLt
    have hm : p.val * d ≤ k * d := Nat.mul_le_mul_right d hp
    omega
  constructor
  · rintro ⟨⟨hi1, hil⟩, hno⟩
    by_cases hia : i < a
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
    · by_cases hik : a + k * d ≤ i
      · refine Or.inr (Or.inr (Finset.mem_Icc.mpr ⟨?_, hil⟩))
        have hnk := hno ⟨k, Nat.lt_succ_self k⟩
        have hk_m := hle_m ⟨k, Nat.lt_succ_self k⟩
        dsimp at hk_m hnk
        omega
      · refine Or.inr (Or.inl ?_)
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
          subst hk0'
          omega
        have hd_pos : 0 < d := by
          by_contra hd0
          have hd0' : d = 0 := Nat.eq_zero_of_not_pos hd0
          subst hd0'
          omega
        let j : ℕ := (i - a) / d
        have hja : a + j * d ≤ i := by
          have hdm : j * d ≤ i - a := Nat.div_mul_le_self (i - a) d
          omega
        have hj_succ : i < a + (j + 1) * d := by
          have hlt : i - a < j * d + d := Nat.lt_div_mul_add (a := i - a) hd_pos
          rw [Nat.add_one_mul j d]
          omega
        have hj_lt_k : j < k := by
          by_contra hjk
          have hjk' : k ≤ j := not_lt.mp hjk
          have hm : k * d ≤ j * d := Nat.mul_le_mul_right d hjk'
          omega
        have hnj := hno ⟨j, Nat.lt_succ_of_lt hj_lt_k⟩
        have hj_m := hle_m ⟨j, Nat.lt_succ_of_lt hj_lt_k⟩
        dsimp at hnj hj_m
        refine ⟨j, Finset.mem_range.mpr hj_lt_k, Finset.mem_Icc.mpr ⟨?_, by omega⟩⟩
        omega
  · rintro (hi | ⟨j, hj, hij⟩ | hi)
    · rw [validBase, Finset.mem_Icc] at hi
      refine ⟨⟨hi.1, by omega⟩, fun p ⟨hp1, _⟩ ↦ by omega⟩
    · rw [Finset.mem_range] at hj
      rw [validGap, Finset.mem_Icc] at hij
      have hmul_jd : (j + 1) * d = j * d + d := Nat.add_one_mul j d
      have h1 : 1 ≤ i := by omega
      have hlt : i < a + (j + 1) * d := by
        by_cases hd0 : d = 0
        · subst hd0; simp at hij; omega
        · have : 1 ≤ a + (j + 1) * d := by
            have : 1 ≤ (j + 1) * d := Nat.mul_pos (Nat.succ_pos j) (Nat.pos_of_ne_zero hd0)
            omega
          omega
      have hle_akd : a + (j + 1) * d ≤ a + k * d := by
        have hm : (j + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega : j + 1 ≤ k)
        omega
      refine ⟨⟨h1, by omega⟩, fun p ⟨hp1, hp2⟩ ↦ ?_⟩
      have hp_le_j : p.val ≤ j := by
        by_contra hgt
        have hj1 : j + 1 ≤ p.val := Nat.lt_of_not_ge hgt
        have hm := Nat.mul_le_mul_right d hj1
        omega
      have hpd : p.val * d ≤ j * d := Nat.mul_le_mul_right d hp_le_j
      have hp_m := hle_m p
      omega
    · rw [validTerm, Finset.mem_Icc] at hi
      refine ⟨⟨by omega, hi.2⟩, fun p ⟨hp1, hp2⟩ ↦ ?_⟩
      have hp_le : p.val ≤ k := Nat.lt_succ_iff.mp p.isLt
      have hpd : p.val * d ≤ k * d := Nat.mul_le_mul_right d hp_le
      have hp_m := hle_m p
      omega

private lemma validIndexSet_eq_union {a m k d l : ℕ}
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m) (hml : m ≤ l) :
    validIndexSet a m k d l =
      validBase a ∪ ((Finset.range k).biUnion (validGap a d l m) ∪ validTerm a k d l m) := by
  ext i
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_biUnion]
  exact mem_validIndexSet_iff_partition ha hkd hml i

private lemma pairwiseDisjoint_validGap (a d l m k : ℕ) (hml : m ≤ l) :
    (Finset.range k : Set ℕ).PairwiseDisjoint (validGap a d l m) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (validGap a d l m j₁) (validGap a d l m j₂)
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [validGap, Finset.mem_Icc] at hi1 hi2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsucc : j₁ + 1 ≤ j₂ := hlt
    have hmul := Nat.mul_le_mul_right d hsucc
    omega
  · have hsucc : j₂ + 1 ≤ j₁ := hlt
    have hmul := Nat.mul_le_mul_right d hsucc
    omega

private lemma card_validGap_eq (a d l m j : ℕ) (hml : m ≤ l) :
    (validGap a d l m j).card = d + m - 1 - l := by
  rw [validGap, Nat.card_Icc]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    omega
  · have hpos : 1 ≤ a + (j + 1) * d := by
      have : 1 ≤ (j + 1) * d := Nat.mul_pos (Nat.succ_pos j) (Nat.pos_of_ne_zero hd0)
      omega
    have hmul : (j + 1) * d = j * d + d := Nat.add_one_mul j d
    omega

/-- For `1 ≤ a`, `a + k * d ≤ m ≤ l`, the cardinality of `validIndexSet a m k d l` equals
`m - k * d - 1 + k * (d + m - 1 - l)`. -/
theorem validIndexSet_card {a m k d l : ℕ}
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m) (hml : m ≤ l) :
    (validIndexSet a m k d l).card = m - k * d - 1 + k * (d + m - 1 - l) := by
  rw [validIndexSet_eq_union ha hkd hml]
  have hd1 : Disjoint (validBase a)
      ((Finset.range k).biUnion (validGap a d l m) ∪ validTerm a k d l m) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [validBase, Finset.mem_Icc] at hi1
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, validGap, validTerm,
      Finset.mem_Icc] at hi2
    rcases hi2 with ⟨j, _, hj1, _⟩ | ⟨ht1, _⟩ <;> omega
  have hd2 : Disjoint ((Finset.range k).biUnion (validGap a d l m)) (validTerm a k d l m) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_biUnion, Finset.mem_range, validGap, Finset.mem_Icc] at hi1
    rw [validTerm, Finset.mem_Icc] at hi2
    rcases hi1 with ⟨j, hj, _, hi_ub⟩
    have hmul := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj)
    have hj_mul : j.succ * d = (j + 1) * d := rfl
    omega
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_biUnion (pairwiseDisjoint_validGap a d l m k hml)]
  have hbase : (validBase a).card = a - 1 := by
    rw [validBase, Nat.card_Icc]
    omega
  have hgap : (∑ j ∈ Finset.range k, (validGap a d l m j).card) = k * (d + m - 1 - l) := by
    rw [Finset.sum_congr rfl fun j _ ↦ card_validGap_eq a d l m j hml, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
  have hterm : (validTerm a k d l m).card = m - a - k * d := by
    rw [validTerm, Nat.card_Icc]
    omega
  rw [hbase, hgap, hterm]
  omega

/-- Integer closed form for `(validIndexSet a m k d l).card` under `1 ≤ a`, `a + k * d ≤ m ≤ l`:
`m - k * d - 1 + k * max 0 (d - l + m - 1)`. -/
theorem validIndexSet_card_int {a m k d l : ℕ}
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m) (hml : m ≤ l) :
    ((validIndexSet a m k d l).card : ℤ) =
      (m : ℤ) - k * d - 1 + k * max 0 ((d : ℤ) - l + m - 1) := by
  rw [validIndexSet_card ha hkd hml]
  have hm1 : k * d + 1 ≤ m := by omega
  have hm_pos : 1 ≤ m := by omega
  have hsub1 : ((m - k * d - 1 : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) * d - 1 := by
    have hmkd : k * d ≤ m := by omega
    have h1 : 1 ≤ m - k * d := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub hmkd, Nat.cast_mul, Nat.cast_one]
  by_cases hle : l ≤ d + m - 1
  · have hge : (0 : ℤ) ≤ (d : ℤ) - l + m - 1 := by omega
    have hdm1 : 1 ≤ d + m := by omega
    have hsub2 : ((d + m - 1 - l : ℕ) : ℤ) = (d : ℤ) - l + m - 1 := by
      rw [Nat.cast_sub hle, Nat.cast_sub hdm1, Nat.cast_add, Nat.cast_one]
      ring
    rw [Nat.cast_add, hsub1, Nat.cast_mul, hsub2, max_eq_right hge]
  · have hlt : d + m - 1 < l := not_le.mp hle
    have hle0 : (d : ℤ) - l + m - 1 ≤ 0 := by omega
    rw [Nat.sub_eq_zero_of_le hlt.le, Nat.mul_zero, Nat.add_zero, hsub1, max_eq_left hle0,
      mul_zero, add_zero]

/-- `(validIndexSet a m k d l).card` is independent of the boundary parameter `a` for all `l : ℕ`.
-/
theorem validIndexSet_card_indep_a {a b m k d l : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hka : a + k * d ≤ m) (hkb : b + k * d ≤ m) :
    (validIndexSet a m k d l).card = (validIndexSet b m k d l).card := by
  by_cases hlm : l < m
  · rw [validIndexSet_of_lt _ _ _ _ _ hlm, validIndexSet_of_lt _ _ _ _ _ hlm]
  · have hml : m ≤ l := not_lt.mp hlm
    rw [validIndexSet_card ha hka hml, validIndexSet_card hb hkb hml]

/-- Under `0 < a` and `a + k * d ≤ m`, the cardinality expression
`m - k * d - 1 + k * max 0 (d - l + m - 1)` is non-negative. -/
theorem validIndexFormula_nonneg {a d k m l : ℕ} (ha : 0 < a) (hkd : a + k * d ≤ m) :
    (0 : ℤ) ≤ (m : ℤ) - k * d - 1 + k * max 0 ((d : ℤ) - l + m - 1) := by
  have h1 : (0 : ℤ) ≤ (m : ℤ) - k * d - 1 := by
    have hle : k * d + 1 ≤ m := by omega
    have hle' : ((k * d + 1 : ℕ) : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hle
    push_cast at hle'
    omega
  have h2 : (0 : ℤ) ≤ (k : ℤ) * max 0 ((d : ℤ) - l + m - 1) :=
    mul_nonneg (Int.natCast_nonneg k) (le_max_left _ _)
  exact add_nonneg h1 h2

/-- Under `0 < a`, `0 < l`, `a + k * d ≤ m`, and `k = 0 → d = 0`, we have `|I| = 0` iff `a = 1`,
`m = k * d + 1`, and `d * (k + 1) ≤ l`. -/
theorem validIndexSet_card_eq_zero_iff {a m k d l : ℕ}
    (ha : 0 < a) (hl : 0 < l) (hkd : a + k * d ≤ m) (hk0 : k = 0 → d = 0) :
    (validIndexSet a m k d l).card = 0 ↔ a = 1 ∧ m = k * d + 1 ∧ d * (k + 1) ≤ l := by
  by_cases hlm : l < m
  · rw [validIndexSet_of_lt _ _ _ _ _ hlm, Nat.card_Icc]
    constructor
    · intro h; omega
    · rintro ⟨_, rfl, hdl⟩
      by_cases hd0 : d = 0
      · subst hd0; simp only [Nat.mul_zero, Nat.zero_add] at hlm; omega
      · have : k * d + 1 ≤ d * (k + 1) := by
          rw [Nat.mul_add_one, Nat.mul_comm d k]
          omega
        omega
  · have hml : m ≤ l := not_lt.mp hlm
    rw [validIndexSet_card ha hkd hml, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
    constructor
    · rintro ⟨hbase, hk_or⟩
      have hm_eq : m = k * d + 1 := by omega
      have ha_eq : a = 1 := by omega
      have hdl : d * (k + 1) ≤ l := by
        rcases hk_or with rfl | hrem
        · have hd0 : d = 0 := hk0 rfl
          subst hd0
          simp
        · rw [Nat.mul_add_one, Nat.mul_comm d k]
          omega
      exact ⟨ha_eq, hm_eq, hdl⟩
    · rintro ⟨rfl, rfl, hdl⟩
      refine ⟨by omega, Or.inr ?_⟩
      rw [Nat.mul_add_one, Nat.mul_comm d k] at hdl
      omega

/-- If at some row `r` of a Ferrers board `F` either `rowLength F r ≤ n - 1 - r.val` or
`validIndexSet` has cardinality `0`, then there are no `clawFamily`-avoiding transversals of `F`.
-/
theorem isEmpty_boardAvoiding_of_card_validIndexSet_eq_zero {n a m k d : ℕ}
    {F : Fin n → Fin n → Prop} [DecidableRel F] (hF : IsFerrersBoard F)
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m)
    (hzero : ∃ r : Fin n,
      rowLength F r ≤ n - 1 - r.val ∨ (validIndexSet a m k d (whiteCount F r)).card = 0) :
    IsEmpty {ω : Equiv.Perm (Fin n) //
      (∀ c : Fin n, F c (ω c)) ∧
        Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily a m k d ha hkd)} := by
  refine ⟨fun ⟨ω, hω, hav⟩ ↦ ?_⟩
  rcases hzero with ⟨r, hlen | hcard⟩
  · exact (lt_rowLength_of_transversal hF hω r).not_ge hlen
  · have hmem := (avoidsBoardPOPSet_clawFamily_iff_forall_whiteColPos hF hω ha hkd).mp hav r
    have hpos := Finset.card_pos.mpr ⟨whiteColPos F ω r, hmem⟩
    omega

end CardinalityOfI

end Papers.arxiv_2604_27683
