module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Ochem, "Half-flips are 5-avoidable",
   arXiv:2605.18811, https://arxiv.org/abs/2605.18811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18811.FiveAvoidable
public import Papers.arxiv_2605_18811.Optimality

/-!
# Ternary `2`-Half-Flip and Binary `4`-Half-Flip Avoidability (`arXiv:2605.18811`, Section 3)

This module formalizes Section 3 (`main.tex:132–180`) of Pascal Ochem,
*Half-flips are 5-avoidable* (`arXiv:2605.18811v2`), proving under standard Lean axioms that:

1. The ternary `7`-uniform morphic word `f3Word = f_3(m^ω(0)) : ℕ → Fin 3` avoids `2`-half-flips
   (`avoidsHalfFlips_f3Word`), so `2`-half-flips are `3`-avoidable
   (`isHalfFlipAvoidable_two_three`).
2. The binary `7`-uniform morphic word `f2Word = f_2(m^ω(0)) : ℕ → Fin 2` avoids `4`-half-flips
   (`avoidsHalfFlips_f2Word`), so `4`-half-flips are `2`-avoidable
   (`isHalfFlipAvoidable_four_two`).
3. Combining all three constructions with the backtracking optimality bounds of `Optimality.lean`
   yields `thm_main` (Theorems 1.1–1.3) and the exact characterization
   `isHalfFlipAvoidable_iff_thresholds` for all `(k, q) : ℕ × ℕ`.
4. Both morphic words achieve their exact period thresholds: `f3Word` contains a `1`-half-flip at
   index `0` (`hasHalfFlipOfPeriod_one_f3Word`), and `f2Word` contains a `3`-half-flip at
   index `0` (`hasHalfFlipOfPeriod_three_f2Word`).

## Main declarations

- `Papers.arxiv_2605_18811.dvd_7_and_mod_eq_of_halfFlip_f3Word`
- `Papers.arxiv_2605_18811.dvd_7_and_mod_eq_of_halfFlip_f2Word`
- `Papers.arxiv_2605_18811.left_ext_unique_f3Block`
- `Papers.arxiv_2605_18811.descent_f3Word_of_ge_14`
- `Papers.arxiv_2605_18811.not_hasHalfFlipOfPeriod_f3Word_two_to_500`
- `Papers.arxiv_2605_18811.avoidsHalfFlips_f3Word`
- `Papers.arxiv_2605_18811.isHalfFlipAvoidable_two_three`
- `Papers.arxiv_2605_18811.descent_f2Word_of_ge_14`
- `Papers.arxiv_2605_18811.not_hasHalfFlipOfPeriod_f2Word_four_to_500`
- `Papers.arxiv_2605_18811.avoidsHalfFlips_f2Word`
- `Papers.arxiv_2605_18811.isHalfFlipAvoidable_four_two`
- `Papers.arxiv_2605_18811.thm_main`
- `Papers.arxiv_2605_18811.isHalfFlipAvoidable_iff_thresholds`
- `Papers.arxiv_2605_18811.hasHalfFlipOfPeriod_one_f3Word`,
  `Papers.arxiv_2605_18811.not_avoidsHalfFlips_one_f3Word`
- `Papers.arxiv_2605_18811.hasHalfFlipOfPeriod_three_f2Word`,
  `Papers.arxiv_2605_18811.not_avoidsHalfFlips_three_f2Word`
- `Papers.arxiv_2605_18811.counterexample_f2Word_len6_not_sync_mod7`,
  `Papers.arxiv_2605_18811.counterexample_f2Word_len8_not_sync_mod7`,
  `Papers.arxiv_2605_18811.counterexample_f3Block_suffix4_not_injective`

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (Theorems 1.1–1.3, `main.tex:59–65`): `isHalfFlipAvoidable_two_three`,
  `isHalfFlipAvoidable_four_two`, `thm_main`.
- Section 3 (`main.tex:159–180`): `dvd_7_and_mod_eq_of_halfFlip_f3Word`,
  `dvd_7_and_mod_eq_of_halfFlip_f2Word`, `left_ext_unique_f3Block`, `descent_f3Word_of_ge_14`,
  `not_hasHalfFlipOfPeriod_f3Word_two_to_500`, `avoidsHalfFlips_f3Word`,
  `descent_f2Word_of_ge_14`, `not_hasHalfFlipOfPeriod_f2Word_four_to_500`,
  `avoidsHalfFlips_f2Word`. See `README.md#formalization-notes` for details on the sharp mod-`7`
  synchronization threshold (`unique_mod7_of_len9_f2Word`) and the `f_3` suffix-`4` uniqueness
  step (`left_ext_unique_f3Block`).
-/

public section

namespace Papers.arxiv_2605_18811

open TauCeti

/-! ### Mod-`7` Synchronization Congruences for `f3Word` and `f2Word` -/

/-- Any half-flip `u, v` of period `p ≥ 8` in `f3Word` occurring at indices `i₁` and `i₂`
satisfies `7 ∣ p` and `i₁ % 7 = i₂ % 7`. -/
theorem dvd_7_and_mod_eq_of_halfFlip_f3Word {p : ℕ} (hp : 8 ≤ p) {u v : List (Fin 3)}
    (hu_len : u.length = p) (hv_len : v.length = p) {i₁ i₂ : ℕ}
    (huv : List.infSlice f3Word i₁ (2 * p) = u ++ v)
    (hvu : List.infSlice f3Word i₂ (2 * p) = v ++ u) :
    7 ∣ p ∧ i₁ % 7 = i₂ % 7 :=
  dvd_period_and_mod_eq_of_sync (by omega : 7 % 2 = 1) hu_len hv_len huv hvu
    (fun _ _ hx hy ↦ unique_mod7_of_len8_f3Word (hu_len ▸ hp) (hu_len ▸ hx) (hu_len ▸ hy))
    (fun _ _ hx hy ↦ unique_mod7_of_len8_f3Word (hv_len ▸ hp) (hv_len ▸ hx) (hv_len ▸ hy))

/-- Any half-flip `u, v` of period `p ≥ 9` in `f2Word` occurring at indices `i₁` and `i₂`
satisfies `7 ∣ p` and `i₁ % 7 = i₂ % 7`. -/
theorem dvd_7_and_mod_eq_of_halfFlip_f2Word {p : ℕ} (hp : 9 ≤ p) {u v : List (Fin 2)}
    (hu_len : u.length = p) (hv_len : v.length = p) {i₁ i₂ : ℕ}
    (huv : List.infSlice f2Word i₁ (2 * p) = u ++ v)
    (hvu : List.infSlice f2Word i₂ (2 * p) = v ++ u) :
    7 ∣ p ∧ i₁ % 7 = i₂ % 7 :=
  dvd_period_and_mod_eq_of_sync (by omega : 7 % 2 = 1) hu_len hv_len huv hvu
    (fun _ _ hx hy ↦ unique_mod7_of_len9_f2Word (hu_len ▸ hp) (hu_len ▸ hx) (hu_len ▸ hy))
    (fun _ _ hx hy ↦ unique_mod7_of_len9_f2Word (hv_len ▸ hp) (hv_len ▸ hx) (hv_len ▸ hy))

/-! ### Ternary Word `f3Word`: `2`-Half-Flip Avoidance and `3`-Avoidability -/

/-- If `U` is nonempty and both `a :: U` and `b :: U` are factors of `ochemWord` whose `f3Block`
images share the same length-`4` suffix (dropping `3` letters), then `a = b`. -/
theorem left_ext_unique_f3Block {U : List (Fin 5)} (hU : U ≠ []) {a b : Fin 5}
    (ha : List.IsFactorOfInf (a :: U) ochemWord)
    (hb : List.IsFactorOfInf (b :: U) ochemWord)
    (hsuff : (List.ofFn (f3Block a)).drop 3 = (List.ofFn (f3Block b)).drop 3) :
    a = b := by
  rcases (f3Block_suffix4_eq_iff a b).mp hsuff with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact False.elim (not_both_left_ext_one_four_ochemWord hU ⟨ha, hb⟩)
  · exact False.elim (not_both_left_ext_one_four_ochemWord hU ⟨hb, ha⟩)

/-- Any half-flip of period `p ≥ 14` in `f3Word` satisfies `7 ∣ p` and descends to a half-flip of
period `p / 7` in `ochemWord`. -/
theorem descent_f3Word_of_ge_14 {p : ℕ} (hp : 14 ≤ p)
    (hhf : InfiniteWord.HasHalfFlipOfPeriod p f3Word) :
    7 ∣ p ∧ InfiniteWord.HasHalfFlipOfPeriod (p / 7) ochemWord := by
  rw [f3Word_def] at hhf
  refine hasHalfFlipOfPeriod_of_applyUniform (q := 7) (p := p) (α_len := 4) (β_len := 4)
    (by omega : 7 % 2 = 1) (by omega : 2 * 7 ≤ p) (by omega : 4 + 4 ≤ 7 + 1) f3Block_injective
    (fun _ _ _ _ _ _ hpref ↦ f3Block_prefix4_injective hpref)
    (fun _ hU _ _ ha hb hsuff ↦ left_ext_unique_f3Block hU ha hb hsuff)
    (fun {t} ht i j hi hj ↦ ?_) hhf
  rw [← f3Word_def, ← ht] at hi hj
  exact unique_mod7_of_len8_f3Word (by omega : 8 ≤ t.length) hi hj

/-- The ternary morphic word `f3Word` contains no half-flip of period `p` for `2 ≤ p ≤ 500`. -/
theorem not_hasHalfFlipOfPeriod_f3Word_two_to_500 {p : ℕ} (hp2 : 2 ≤ p) (hp500 : p ≤ 500) :
    ¬ InfiniteWord.HasHalfFlipOfPeriod p f3Word := by
  intro hhf
  by_cases hp13 : p ≤ 13
  · exact not_hasHalfFlipOfPeriod_f3Word_two_to_13 hp2 hp13 hhf
  · obtain ⟨_, hhf_sub⟩ := descent_f3Word_of_ge_14 (by omega) hhf
    exact not_hasHalfFlipOfPeriod_ochemWord_le_500 (by omega : p / 7 ≤ 500) hhf_sub

/-- The ternary morphic word `f3Word : ℕ → Fin 3` avoids `2`-half-flips. -/
theorem avoidsHalfFlips_f3Word : InfiniteWord.AvoidsHalfFlips 2 f3Word := by
  rw [InfiniteWord.avoidsHalfFlips_iff_forall_period]
  intro p hp2 hhf
  by_cases hp500 : p ≤ 500
  · exact not_hasHalfFlipOfPeriod_f3Word_two_to_500 hp2 hp500 hhf
  · obtain ⟨_, hhf_sub⟩ := descent_f3Word_of_ge_14 (by omega) hhf
    exact InfiniteWord.avoidsHalfFlips_iff_forall_period.mp avoidsHalfFlips_ochemWord (p / 7)
      (by omega) hhf_sub

/-- `2`-half-flips are `3`-avoidable. -/
theorem isHalfFlipAvoidable_two_three : InfiniteWord.IsHalfFlipAvoidable 2 3 := by
  rw [InfiniteWord.isHalfFlipAvoidable_iff]
  exact ⟨f3Word, avoidsHalfFlips_f3Word⟩

/-! ### Binary Word `f2Word`: `4`-Half-Flip Avoidance, `2`-Avoidability, and Main Theorem -/

/-- Any half-flip of period `p ≥ 14` in `f2Word` satisfies `7 ∣ p` and descends to a half-flip of
period `p / 7` in `ochemWord`. -/
theorem descent_f2Word_of_ge_14 {p : ℕ} (hp : 14 ≤ p)
    (hhf : InfiniteWord.HasHalfFlipOfPeriod p f2Word) :
    7 ∣ p ∧ InfiniteWord.HasHalfFlipOfPeriod (p / 7) ochemWord := by
  rw [f2Word_def] at hhf
  refine hasHalfFlipOfPeriod_of_applyUniform (q := 7) (p := p) (α_len := 4) (β_len := 4)
    (by omega : 7 % 2 = 1) (by omega : 2 * 7 ≤ p) (by omega : 4 + 4 ≤ 7 + 1) f2Block_injective
    (fun _ _ _ _ _ _ hpref ↦ f2Block_prefix4_injective hpref)
    (fun _ _ _ _ _ _ hsuff ↦ f2Block_suffix4_injective hsuff)
    (fun {t} ht i j hi hj ↦ ?_) hhf
  rw [← f2Word_def, ← ht] at hi hj
  exact unique_mod7_of_len9_f2Word (by omega : 9 ≤ t.length) hi hj

/-- The binary morphic word `f2Word` contains no half-flip of period `p` for `4 ≤ p ≤ 500`. -/
theorem not_hasHalfFlipOfPeriod_f2Word_four_to_500 {p : ℕ} (hp4 : 4 ≤ p) (hp500 : p ≤ 500) :
    ¬ InfiniteWord.HasHalfFlipOfPeriod p f2Word := by
  intro hhf
  by_cases hp13 : p ≤ 13
  · exact not_hasHalfFlipOfPeriod_f2Word_four_to_13 hp4 hp13 hhf
  · obtain ⟨_, hhf_sub⟩ := descent_f2Word_of_ge_14 (by omega) hhf
    exact not_hasHalfFlipOfPeriod_ochemWord_le_500 (by omega : p / 7 ≤ 500) hhf_sub

/-- The binary morphic word `f2Word : ℕ → Fin 2` avoids `4`-half-flips. -/
theorem avoidsHalfFlips_f2Word : InfiniteWord.AvoidsHalfFlips 4 f2Word := by
  rw [InfiniteWord.avoidsHalfFlips_iff_forall_period]
  intro p hp4 hhf
  by_cases hp500 : p ≤ 500
  · exact not_hasHalfFlipOfPeriod_f2Word_four_to_500 hp4 hp500 hhf
  · obtain ⟨_, hhf_sub⟩ := descent_f2Word_of_ge_14 (by omega) hhf
    exact InfiniteWord.avoidsHalfFlips_iff_forall_period.mp avoidsHalfFlips_ochemWord (p / 7)
      (by omega) hhf_sub

/-- `4`-half-flips are `2`-avoidable. -/
theorem isHalfFlipAvoidable_four_two : InfiniteWord.IsHalfFlipAvoidable 4 2 := by
  rw [InfiniteWord.isHalfFlipAvoidable_iff]
  exact ⟨f2Word, avoidsHalfFlips_f2Word⟩

/-- Joint avoidability theorem: `1`-half-flips are `5`-avoidable, `2`-half-flips are
`3`-avoidable, and `4`-half-flips are `2`-avoidable. -/
theorem thm_main :
    InfiniteWord.IsHalfFlipAvoidable 1 5 ∧
      InfiniteWord.IsHalfFlipAvoidable 2 3 ∧
      InfiniteWord.IsHalfFlipAvoidable 4 2 :=
  ⟨isHalfFlipAvoidable_one_five, isHalfFlipAvoidable_two_three, isHalfFlipAvoidable_four_two⟩

/-- Exact characterization of `k`-half-flip `q`-avoidability across all period thresholds `k : ℕ`
and alphabet sizes `q : ℕ`, combining the morphic constructions `(1, 5)`, `(2, 3)`, `(4, 2)` with
the backtracking optimality bounds. -/
theorem isHalfFlipAvoidable_iff_thresholds {k q : ℕ} :
    InfiniteWord.IsHalfFlipAvoidable k q ↔
      5 ≤ q ∨ (3 ≤ q ∧ 2 ≤ k) ∨ (2 ≤ q ∧ 4 ≤ k) := by
  constructor
  · intro h
    by_cases hq5 : 5 ≤ q
    · exact Or.inl hq5
    · by_cases hq3 : 3 ≤ q
      · refine Or.inr (Or.inl ⟨hq3, ?_⟩)
        by_contra hk2
        have h1 : InfiniteWord.IsHalfFlipAvoidable 1 q := by
          rcases eq_or_ne k 0 with rfl | hkne
          · rcases InfiniteWord.isHalfFlipAvoidable_iff.mp h with ⟨w, hw⟩
            exact InfiniteWord.isHalfFlipAvoidable_iff.mpr
              ⟨w, InfiniteWord.avoidsHalfFlips_zero_iff_one.mp hw⟩
          · exact (show k = 1 by omega) ▸ h
        exact not_isHalfFlipAvoidable_one_of_le_four (by omega) h1
      · by_cases hq2 : 2 ≤ q
        · refine Or.inr (Or.inr ⟨hq2, ?_⟩)
          by_contra hk4
          have hq_eq : q = 2 := by omega
          exact not_isHalfFlipAvoidable_of_le_three_two (by omega) (hq_eq ▸ h)
        · rcases eq_or_ne k 0 with rfl | hkne
          · rcases InfiniteWord.isHalfFlipAvoidable_iff.mp h with ⟨w, hw⟩
            have h1 := InfiniteWord.isHalfFlipAvoidable_iff.mpr
              ⟨w, InfiniteWord.avoidsHalfFlips_zero_iff_one.mp hw⟩
            exact False.elim (not_isHalfFlipAvoidable_of_pos_of_le_one le_rfl (by omega) h1)
          · exact False.elim (not_isHalfFlipAvoidable_of_pos_of_le_one (by omega) (by omega) h)
  · rintro (hq5 | ⟨hq3, hk2⟩ | ⟨hq2, hk4⟩)
    · have h5 : InfiniteWord.IsHalfFlipAvoidable 0 5 := by
        rcases InfiniteWord.isHalfFlipAvoidable_iff.mp isHalfFlipAvoidable_one_five with ⟨w, hw⟩
        exact InfiniteWord.isHalfFlipAvoidable_iff.mpr
          ⟨w, InfiniteWord.avoidsHalfFlips_zero_iff_one.mpr hw⟩
      exact (h5.mono_right hq5).mono_left (Nat.zero_le k)
    · exact (isHalfFlipAvoidable_two_three.mono_right hq3).mono_left hk2
    · exact (isHalfFlipAvoidable_four_two.mono_right hq2).mono_left hk4

/-! ### Sharpness of `f3Word` and `f2Word` and Explicit Counterexamples -/

private lemma infSlice_ochemWord_zero_95 :
    List.infSlice ochemWord 0 95 = ochemBlockList 0 := by
  have hm := infSlice_ochemWord_mul 0 1
  simpa [List.infSlice_one, ochemWord_zero, UniformMorphism.expandWord_singleton,
    wordBlock_ochemMorphism] using hm

private lemma infSlice_ochemWord_of_le_95 (a m : ℕ) (ham : a + m ≤ 95) :
    List.infSlice ochemWord a m = ((ochemBlockList 0).drop a).take m := by
  rw [← infSlice_ochemWord_zero_95, List.infSlice_drop, List.infSlice_take, Nat.zero_add,
    Nat.min_eq_left (by omega)]

private lemma infSlice_applyUniform7_of_le_95 {β : Type*} (f : Fin 5 → Fin 7 → β)
    (blk : Fin 5 → List β) (hblk : ∀ x, List.ofFn (f x) = blk x)
    (i a m r L : ℕ) (hi : i = 7 * a + r) (ham : a + m ≤ 95) (hrL : r + L ≤ 7 * m) :
    List.infSlice (InfiniteWord.applyUniform (by omega : 0 < 7) f ochemWord) i L =
      (((((ochemBlockList 0).drop a).take m).flatMap blk).drop r).take L := by
  have hfun : (fun x ↦ List.ofFn (f x)) = blk := funext hblk
  rw [hi, ← hfun, ← List.expandUniform_def, ← infSlice_ochemWord_of_le_95 a m ham,
    ← InfiniteWord.infSlice_applyUniform_mul (by omega : 0 < 7) f ochemWord a m,
    List.infSlice_drop, List.infSlice_take, Nat.min_eq_left (by omega)]

/-- The ternary word `f3Word` contains a half-flip of period `1` (namely `[0] ++ [0]` at index
`0`), showing that its avoidance threshold `k = 2` cannot be lowered to `1`. -/
theorem hasHalfFlipOfPeriod_one_f3Word : InfiniteWord.HasHalfFlipOfPeriod 1 f3Word := by
  have hslice : List.infSlice f3Word 0 2 = [0, 0] := by
    rw [f3Word_def,
      infSlice_applyUniform7_of_le_95 f3Block f3BlockList ofFn_f3Block 0 0 1 0 2 rfl (by omega)
        (by omega)]
    decide +kernel
  have hfac : List.IsFactorOfInf ([0] ++ [0]) f3Word := List.isFactorOfInf_iff.mpr ⟨0, hslice⟩
  rw [InfiniteWord.hasHalfFlipOfPeriod_iff]
  exact ⟨le_rfl, [0], [0], rfl, rfl, hfac, hfac⟩

/-- The ternary word `f3Word` does not avoid `1`-half-flips. -/
theorem not_avoidsHalfFlips_one_f3Word : ¬ InfiniteWord.AvoidsHalfFlips 1 f3Word :=
  fun h ↦ InfiniteWord.avoidsHalfFlips_iff_forall_period.mp h 1 le_rfl
    hasHalfFlipOfPeriod_one_f3Word

/-- The binary word `f2Word` contains a half-flip of period `3` (namely `[0, 0, 0] ++ [0, 0, 0]`
at index `0`), showing that its avoidance threshold `k = 4` cannot be lowered to `3`. -/
theorem hasHalfFlipOfPeriod_three_f2Word : InfiniteWord.HasHalfFlipOfPeriod 3 f2Word := by
  have hslice : List.infSlice f2Word 0 6 = [0, 0, 0, 0, 0, 0] := by
    rw [f2Word_def,
      infSlice_applyUniform7_of_le_95 f2Block f2BlockList ofFn_f2Block 0 0 1 0 6 rfl (by omega)
        (by omega)]
    decide +kernel
  have hfac : List.IsFactorOfInf ([0, 0, 0] ++ [0, 0, 0]) f2Word :=
    List.isFactorOfInf_iff.mpr ⟨0, hslice⟩
  rw [InfiniteWord.hasHalfFlipOfPeriod_iff]
  exact ⟨by omega, [0, 0, 0], [0, 0, 0], rfl, rfl, hfac, hfac⟩

/-- The binary word `f2Word` does not avoid `3`-half-flips. -/
theorem not_avoidsHalfFlips_three_f2Word : ¬ InfiniteWord.AvoidsHalfFlips 3 f2Word :=
  fun h ↦ InfiniteWord.avoidsHalfFlips_iff_forall_period.mp h 3 le_rfl
    hasHalfFlipOfPeriod_three_f2Word

private lemma infSlice_f2Word_5_8 :
    List.infSlice f2Word 5 8 = [0, 1, 0, 0, 1, 0, 0, 1] := by
  rw [f2Word_def,
    infSlice_applyUniform7_of_le_95 f2Block f2BlockList ofFn_f2Block 5 0 2 5 8 rfl (by omega)
      (by omega)]
  decide +kernel

private lemma infSlice_f2Word_44_8 :
    List.infSlice f2Word 44 8 = [0, 1, 0, 0, 1, 0, 0, 1] := by
  rw [f2Word_def,
    infSlice_applyUniform7_of_le_95 f2Block f2BlockList ofFn_f2Block 44 6 2 2 8 rfl (by omega)
      (by omega)]
  decide +kernel

/-- Explicit length-`8` synchronization counterexample on `f2Word`: the factor
`[0, 1, 0, 0, 1, 0, 0, 1]` occurs at indices `5` (`5 % 7 = 5`) and `44` (`44 % 7 = 2`), showing
that `unique_mod7_of_len9_f2Word` (`9 ≤ t.length`) is sharp. -/
theorem counterexample_f2Word_len8_not_sync_mod7 :
    ∃ t : List (Fin 2), t.length = 8 ∧
      ∃ i j : ℕ, i % 7 ≠ j % 7 ∧ List.infSlice f2Word i 8 = t ∧ List.infSlice f2Word j 8 = t :=
  ⟨[0, 1, 0, 0, 1, 0, 0, 1], rfl, 5, 44, by omega, infSlice_f2Word_5_8, infSlice_f2Word_44_8⟩

/-- Explicit length-`6` synchronization counterexample on `f2Word`: the factor
`[0, 1, 0, 0, 1, 0]` occurs at indices `5` (`5 % 7 = 5`) and `44` (`44 % 7 = 2`), refuting
mod-`7` synchronization at length `6`. -/
theorem counterexample_f2Word_len6_not_sync_mod7 :
    ∃ t : List (Fin 2), t.length = 6 ∧
      ∃ i j : ℕ, i % 7 ≠ j % 7 ∧ List.infSlice f2Word i 6 = t ∧ List.infSlice f2Word j 6 = t := by
  refine ⟨[0, 1, 0, 0, 1, 0], rfl, 5, 44, by omega, ?_, ?_⟩
  · have h := congrArg (List.take 6) infSlice_f2Word_5_8
    rwa [List.infSlice_take] at h
  · have h := congrArg (List.take 6) infSlice_f2Word_44_8
    rwa [List.infSlice_take] at h

/-- Explicit suffix collision for `f3Block`: distinct letters `1, 4 : Fin 5` share the same
length-`4` suffix `[2, 1, 2, 2]`. -/
theorem counterexample_f3Block_suffix4_not_injective :
    ∃ a b : Fin 5, a ≠ b ∧ (List.ofFn (f3Block a)).drop 3 = (List.ofFn (f3Block b)).drop 3 := by
  refine ⟨1, 4, by decide, ?_⟩
  rw [ofFn_f3Block, ofFn_f3Block]
  decide

end Papers.arxiv_2605_18811

end
