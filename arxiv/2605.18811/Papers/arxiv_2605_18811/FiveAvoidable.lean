module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Ochem, "Half-flips are 5-avoidable",
   arXiv:2605.18811, https://arxiv.org/abs/2605.18811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18811.FiniteChecks
public import Papers.arxiv_2605_18811.UniformDescent

/-!
# `1`-Half-Flips Are `5`-Avoidable (`arXiv:2605.18811`, Section 2)

This module formalizes Section 2 (`main.tex:67–131`) of Pascal Ochem, *Half-flips are 5-avoidable*
(`arXiv:2605.18811`), proving unconditionally under standard Lean axioms that the `95`-uniform
pure morphic word `ochemWord = ochemMorphism.fixedPoint 0 : ℕ → Fin 5` avoids `1`-half-flips, and
hence `1`-half-flips are `5`-avoidable (`\label{thm-main}`, item 1).

## Proof structure

1. **Full block containment, mod-`95` congruence, and divisibility (`main.tex:82–95`)**:
   Every factor of `ochemWord` of length exceeding `500` contains at least `4` consecutive full
   `m`-blocks (`expandWord_four_infix_of_gt_500_ochemWord`) and hence the common synchronizing
   prefix `cWord` (`cWord_infix_of_gt_500_ochemWord`). More sharply, by
   `unique_mod95_of_len44_ochemWord`, every factor of length `p ≥ 44` synchronizes modulo `95`, so
   any half-flip of period `p ≥ 44` in `ochemWord` satisfies `95 ∣ p` with aligned starting
   residues (`dvd_95_and_mod_eq_of_halfFlip_ochemWord`).
2. **Prefix and suffix extension uniqueness (`main.tex:100–131`)**:
   - Length-`68` prefixes of `m(a)` determine `a` up to the non-consecutive pair `{0, 3}`, which
     `not_both_right_ext_zero_three_ochemWord` excludes on nonempty right extensions
     (`right_ext_unique_ochemBlock`), giving period descent for `x_u > 70`
     (`descent_ochemWord_gt_70`).
   - Length-`20` suffixes of `m(a)` determine `a` up to the non-consecutive pair `{1, 4}`, which
     `not_both_left_ext_one_four_ochemWord` excludes on nonempty left extensions
     (`left_ext_unique_ochemBlock`), giving period descent for `x_u ≤ 70`
     (`descent_ochemWord_le_70`).
3. **Base range `p ≤ 500` and minimal-period contradiction (`main.tex:80–83, 117, 130`)**:
   Combining `p ≤ 43`, `p = 95`, and one-step descent on `190 ≤ p ≤ 500` establishes
   `not_hasHalfFlipOfPeriod_ochemWord_le_500`. Minimal-period descent for `p > 500` then proves
   `avoidsHalfFlips_ochemWord` and `isHalfFlipAvoidable_one_five`.

## Main declarations

- `Papers.arxiv_2605_18811.ofFn_ochemBlock_eq_wordBlock`
- `Papers.arxiv_2605_18811.expandWord_four_infix_of_gt_500_ochemWord`
- `Papers.arxiv_2605_18811.cWord_infix_of_gt_500_ochemWord`
- `Papers.arxiv_2605_18811.dvd_95_and_mod_eq_of_halfFlip_ochemWord`
- `Papers.arxiv_2605_18811.right_ext_unique_ochemBlock`
- `Papers.arxiv_2605_18811.left_ext_unique_ochemBlock`
- `Papers.arxiv_2605_18811.descent_ochemWord_gt_70`
- `Papers.arxiv_2605_18811.descent_ochemWord_le_70`
- `Papers.arxiv_2605_18811.descent_ochemWord_of_ge_190`
- `Papers.arxiv_2605_18811.not_hasHalfFlipOfPeriod_ochemWord_le_500`
- `Papers.arxiv_2605_18811.avoidsHalfFlips_ochemWord`
- `Papers.arxiv_2605_18811.isHalfFlipAvoidable_one_five`

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{thm-main}`, item 1, `main.tex:59–65`): `isHalfFlipAvoidable_one_five`.
- Section 2 (`main.tex:79–95`): `not_hasHalfFlipOfPeriod_ochemWord_le_500`,
  `expandWord_four_infix_of_gt_500_ochemWord`, `cWord_infix_of_gt_500_ochemWord`,
  `dvd_95_and_mod_eq_of_halfFlip_ochemWord`.
- Section 2 (`main.tex:100–118`): `right_ext_unique_ochemBlock`, `descent_ochemWord_gt_70`.
- Section 2 (`main.tex:119–131`): `left_ext_unique_ochemBlock`, `descent_ochemWord_le_70`,
  `descent_ochemWord_of_ge_190`, `avoidsHalfFlips_ochemWord`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_18811

open TauCeti

/-! ### Block Identification, Full-Block Containment, and Mod-`95` Synchronization -/

/-- For each letter `a : Fin 5`, `List.ofFn (ochemMorphism.block a)` coincides with
`ochemMorphism.wordBlock a`. -/
theorem ofFn_ochemBlock_eq_wordBlock (a : Fin 5) :
    List.ofFn (ochemMorphism.block a) = ochemMorphism.wordBlock a := by
  rw [List.ofFn_eq_map, ← UniformMorphism.wordBlock_def]

/-- Every factor `t` of `ochemWord` of length `t.length > 500` contains the `m`-expansion of a
length-`4` factor of `ochemWord` (`4` consecutive full `95`-letter blocks) as an infix. -/
theorem expandWord_four_infix_of_gt_500_ochemWord {t : List (Fin 5)}
    (ht_fac : List.IsFactorOfInf t ochemWord) (ht_len : 500 < t.length) :
    ∃ U : List (Fin 5), U.length = 4 ∧ List.IsFactorOfInf U ochemWord ∧
      ochemMorphism.expandWord U <:+: t := by
  rcases List.isFactorOfInf_iff.mp ht_fac with ⟨i, hi⟩
  let a := i / 95 + 1
  have ha_ge : i ≤ 95 * a := by
    have hdiv := Nat.div_add_mod i 95
    have hmod : i % 95 < 95 := Nat.mod_lt i (by omega)
    dsimp [a]
    omega
  have ha_end : 95 * a + 95 * 4 ≤ i + t.length := by
    have hdiv := Nat.div_add_mod i 95
    dsimp [a]
    omega
  let sLen := 95 * a - i
  let rLen := t.length - (sLen + 95 * 4)
  refine ⟨List.infSlice ochemWord a 4, List.length_infSlice _ _ _,
    List.isFactorOfInf_infSlice _ _ _, ?_⟩
  refine ⟨List.infSlice ochemWord i sLen, List.infSlice ochemWord (95 * a + 95 * 4) rLen, ?_⟩
  rw [← infSlice_ochemWord_mul a 4]
  have h1 : i + sLen = 95 * a := by omega
  have h2 : sLen + 95 * 4 + rLen = t.length := by omega
  calc
    List.infSlice ochemWord i sLen ++ List.infSlice ochemWord (95 * a) (95 * 4) ++
        List.infSlice ochemWord (95 * a + 95 * 4) rLen
      = List.infSlice ochemWord i (sLen + 95 * 4) ++
          List.infSlice ochemWord (i + (sLen + 95 * 4)) rLen := by
          rw [List.infSlice_add ochemWord i sLen (95 * 4), ← Nat.add_assoc, h1]
    _ = List.infSlice ochemWord i t.length := by
          rw [← List.infSlice_add, h2]
    _ = t := hi

/-- Every factor `t` of `ochemWord` of length `t.length > 500` contains the length-`48`
synchronizing word `cWord` as an infix. -/
theorem cWord_infix_of_gt_500_ochemWord {t : List (Fin 5)}
    (ht_fac : List.IsFactorOfInf t ochemWord) (ht_len : 500 < t.length) :
    cWord <:+: t := by
  obtain ⟨U, hU_len, _, hU_inf⟩ := expandWord_four_infix_of_gt_500_ochemWord ht_fac ht_len
  obtain ⟨b, U', rfl⟩ := List.exists_cons_of_ne_nil (by
    rw [List.ne_nil_iff_length_pos, hU_len]; omega)
  rw [UniformMorphism.expandWord_cons] at hU_inf
  exact ((cWord_isPrefix_wordBlock b).isInfix.trans
    (List.prefix_append _ _).isInfix).trans hU_inf

/-- Any half-flip `u, v` of period `p ≥ 44` in `ochemWord` occurring at indices `i₁` and `i₂`
satisfies `95 ∣ p` and `i₁ % 95 = i₂ % 95`. -/
theorem dvd_95_and_mod_eq_of_halfFlip_ochemWord {p : ℕ} (hp : 44 ≤ p) {u v : List (Fin 5)}
    (hu_len : u.length = p) (hv_len : v.length = p) {i₁ i₂ : ℕ}
    (huv : List.infSlice ochemWord i₁ (2 * p) = u ++ v)
    (hvu : List.infSlice ochemWord i₂ (2 * p) = v ++ u) :
    95 ∣ p ∧ i₁ % 95 = i₂ % 95 :=
  dvd_period_and_mod_eq_of_sync (by omega : 95 % 2 = 1) hu_len hv_len huv hvu
    (fun _ _ hx hy ↦ unique_mod95_of_len44_ochemWord (hu_len ▸ hp) (hu_len ▸ hx) (hu_len ▸ hy))
    (fun _ _ hx hy ↦ unique_mod95_of_len44_ochemWord (hv_len ▸ hp) (hv_len ▸ hx) (hv_len ▸ hy))

/-! ### Right-Extension and Left-Extension Uniqueness for `ochemMorphism` -/

/-- If `U` is nonempty and both `U ++ [a]` and `U ++ [b]` are factors of `ochemWord` whose
trailing letter blocks share the same length-`68` prefix, then `a = b`. -/
theorem right_ext_unique_ochemBlock {U : List (Fin 5)} (hU : U ≠ []) {a b : Fin 5}
    (ha : List.IsFactorOfInf (U ++ [a]) ochemWord)
    (hb : List.IsFactorOfInf (U ++ [b]) ochemWord)
    (hpref : (List.ofFn (ochemMorphism.block a)).take 68 =
      (List.ofFn (ochemMorphism.block b)).take 68) :
    a = b := by
  rw [ofFn_ochemBlock_eq_wordBlock, ofFn_ochemBlock_eq_wordBlock,
    ochemBlock_prefix68_eq_iff] at hpref
  rcases hpref with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact False.elim (not_both_right_ext_zero_three_ochemWord hU ⟨ha, hb⟩)
  · exact False.elim (not_both_right_ext_zero_three_ochemWord hU ⟨hb, ha⟩)

/-- If `U` is nonempty and both `a :: U` and `b :: U` are factors of `ochemWord` whose leading
letter blocks share the same length-`20` suffix (dropping `75` letters), then `a = b`. -/
theorem left_ext_unique_ochemBlock {U : List (Fin 5)} (hU : U ≠ []) {a b : Fin 5}
    (ha : List.IsFactorOfInf (a :: U) ochemWord)
    (hb : List.IsFactorOfInf (b :: U) ochemWord)
    (hsuff : (List.ofFn (ochemMorphism.block a)).drop 75 =
      (List.ofFn (ochemMorphism.block b)).drop 75) :
    a = b := by
  rw [ofFn_ochemBlock_eq_wordBlock, ofFn_ochemBlock_eq_wordBlock,
    ochemBlock_suffix20_eq_iff] at hsuff
  rcases hsuff with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact False.elim (not_both_left_ext_one_four_ochemWord hU ⟨ha, hb⟩)
  · exact False.elim (not_both_left_ext_one_four_ochemWord hU ⟨hb, ha⟩)

/-! ### Case Split on Residue `r` (`r > 70` vs. `r ≤ 70`) and Period Descent -/

/-- Period descent in `ochemWord` for block offset `70 < r < 95`: a half-flip of period `95 * m`
(`2 ≤ m`) at offset `r` descends to a half-flip of period `m` in `ochemWord`. -/
theorem descent_ochemWord_gt_70 {m : ℕ} (hm : 2 ≤ m) {u v : List (Fin 5)}
    (hu_len : u.length = 95 * m) (hv_len : v.length = 95 * m) {a₁ a₂ r : ℕ}
    (hr_lt : r < 95) (hr_gt : 70 < r)
    (huv : List.infSlice ochemWord (95 * a₁ + r) (2 * (95 * m)) = u ++ v)
    (hvu : List.infSlice ochemWord (95 * a₂ + r) (2 * (95 * m)) = v ++ u) :
    InfiniteWord.HasHalfFlipOfPeriod m ochemWord := by
  conv at huv => lhs; rw [ochemWord_eq_applyUniform]
  conv at hvu => lhs; rw [ochemWord_eq_applyUniform]
  exact hasHalfFlipOfPeriod_of_applyUniform_prefix (by omega : 0 < 95) hm
    ochemBlock_ofFn_injective
    (fun _ hU _ _ ha hb hpref ↦ right_ext_unique_ochemBlock hU ha hb hpref)
    hu_len hv_len hr_lt (by omega : 68 ≤ r) huv hvu

/-- Period descent in `ochemWord` for block offset `r ≤ 70`: a half-flip of period `95 * m`
(`2 ≤ m`) at offset `r` descends to a half-flip of period `m` in `ochemWord`. -/
theorem descent_ochemWord_le_70 {m : ℕ} (hm : 2 ≤ m) {u v : List (Fin 5)}
    (hu_len : u.length = 95 * m) (hv_len : v.length = 95 * m) {a₁ a₂ r : ℕ}
    (hr_le : r ≤ 70)
    (huv : List.infSlice ochemWord (95 * a₁ + r) (2 * (95 * m)) = u ++ v)
    (hvu : List.infSlice ochemWord (95 * a₂ + r) (2 * (95 * m)) = v ++ u) :
    InfiniteWord.HasHalfFlipOfPeriod m ochemWord := by
  conv at huv => lhs; rw [ochemWord_eq_applyUniform]
  conv at hvu => lhs; rw [ochemWord_eq_applyUniform]
  exact hasHalfFlipOfPeriod_of_applyUniform_suffix (by omega : 0 < 95) hm
    ochemBlock_ofFn_injective
    (fun _ hU _ _ ha hb hsuff ↦ left_ext_unique_ochemBlock hU ha hb hsuff)
    hu_len hv_len (by omega : r < 95) (by omega : 20 ≤ 95 - r) huv hvu

/-- Any half-flip of period `p ≥ 190` in `ochemWord` satisfies `95 ∣ p` and descends to a
half-flip of period `p / 95` in `ochemWord`. -/
theorem descent_ochemWord_of_ge_190 {p : ℕ} (hp : 190 ≤ p)
    (hhf : InfiniteWord.HasHalfFlipOfPeriod p ochemWord) :
    95 ∣ p ∧ InfiniteWord.HasHalfFlipOfPeriod (p / 95) ochemWord := by
  rcases InfiniteWord.hasHalfFlipOfPeriod_iff.mp hhf with ⟨_, u, v, hu_len, hv_len, huv_f, hvu_f⟩
  rcases List.isFactorOfInf_iff.mp huv_f with ⟨i₁, hi₁⟩
  rcases List.isFactorOfInf_iff.mp hvu_f with ⟨i₂, hi₂⟩
  rw [List.length_append, hu_len, hv_len, ← Nat.two_mul] at hi₁
  rw [List.length_append, hv_len, hu_len, ← Nat.two_mul] at hi₂
  obtain ⟨hdvd, hmod⟩ :=
    dvd_95_and_mod_eq_of_halfFlip_ochemWord (by omega : 44 ≤ p) hu_len hv_len hi₁ hi₂
  refine ⟨hdvd, ?_⟩
  let m := p / 95
  have hp_eq : 95 * m = p := Nat.mul_div_cancel' hdvd
  have hm : 2 ≤ m := by omega
  let r := i₁ % 95
  have hr_lt : r < 95 := Nat.mod_lt i₁ (by omega)
  have hi₁_eq : 95 * (i₁ / 95) + r = i₁ := Nat.div_add_mod i₁ 95
  have hi₂_eq : 95 * (i₂ / 95) + r = i₂ := by dsimp [r]; rw [hmod]; exact Nat.div_add_mod i₂ 95
  have hu_len' : u.length = 95 * m := hu_len.trans hp_eq.symm
  have hv_len' : v.length = 95 * m := hv_len.trans hp_eq.symm
  have huv' : List.infSlice ochemWord (95 * (i₁ / 95) + r) (2 * (95 * m)) = u ++ v := by
    rwa [hi₁_eq, hp_eq]
  have hvu' : List.infSlice ochemWord (95 * (i₂ / 95) + r) (2 * (95 * m)) = v ++ u := by
    rwa [hi₂_eq, hp_eq]
  rcases lt_or_ge 70 r with hr_gt | hr_le
  · exact descent_ochemWord_gt_70 hm hu_len' hv_len' hr_lt hr_gt huv' hvu'
  · exact descent_ochemWord_le_70 hm hu_len' hv_len' hr_le huv' hvu'

/-! ### Base Range `p ≤ 500`, `1`-Half-Flip Avoidance of `ochemWord`, and `5`-Avoidability -/

private lemma not_hasHalfFlipOfPeriod_ochemWord_44_to_189 {p : ℕ} (hp44 : 44 ≤ p)
    (hp189 : p < 190) : ¬ InfiniteWord.HasHalfFlipOfPeriod p ochemWord := by
  intro hhf
  rcases InfiniteWord.hasHalfFlipOfPeriod_iff.mp hhf with ⟨_, u, v, hu_len, hv_len, huv_f, hvu_f⟩
  rcases List.isFactorOfInf_iff.mp huv_f with ⟨i₁, hi₁⟩
  rcases List.isFactorOfInf_iff.mp hvu_f with ⟨i₂, hi₂⟩
  rw [List.length_append, hu_len, hv_len, ← Nat.two_mul] at hi₁
  rw [List.length_append, hv_len, hu_len, ← Nat.two_mul] at hi₂
  obtain ⟨hdvd, _⟩ := dvd_95_and_mod_eq_of_halfFlip_ochemWord hp44 hu_len hv_len hi₁ hi₂
  have hp_eq : 95 * (p / 95) = p := Nat.mul_div_cancel' hdvd
  have hp95 : p = 95 := by omega
  exact not_hasHalfFlipOfPeriod_ochemWord_95 (hp95 ▸ hhf)

/-- The pure morphic word `ochemWord` contains no half-flip of period `p ≤ 500`. -/
theorem not_hasHalfFlipOfPeriod_ochemWord_le_500 {p : ℕ} (hp : p ≤ 500) :
    ¬ InfiniteWord.HasHalfFlipOfPeriod p ochemWord := by
  intro hhf
  have hp1 : 1 ≤ p := hhf.pos
  by_cases hp43 : p ≤ 43
  · exact not_hasHalfFlipOfPeriod_ochemWord_le_43 hp1 hp43 hhf
  · by_cases hp189 : p < 190
    · exact not_hasHalfFlipOfPeriod_ochemWord_44_to_189 (by omega) hp189 hhf
    · obtain ⟨_, hhf_sub⟩ := descent_ochemWord_of_ge_190 (by omega) hhf
      exact not_hasHalfFlipOfPeriod_ochemWord_le_43 (by omega) (by omega) hhf_sub

/-- The `95`-uniform pure morphic word `ochemWord : ℕ → Fin 5` avoids `1`-half-flips. -/
theorem avoidsHalfFlips_ochemWord : InfiniteWord.AvoidsHalfFlips 1 ochemWord := by
  rw [InfiniteWord.avoidsHalfFlips_iff]
  intro hcont
  obtain ⟨p, _, hhf, hmin⟩ := InfiniteWord.exists_minimal_halfFlip_period hcont
  by_cases hp500 : p ≤ 500
  · exact not_hasHalfFlipOfPeriod_ochemWord_le_500 hp500 hhf
  · obtain ⟨_, hhf_sub⟩ := descent_ochemWord_of_ge_190 (by omega) hhf
    exact hmin (p / 95) (by omega) (Nat.div_lt_self (by omega) (by omega)) hhf_sub

/-- `1`-half-flips are `5`-avoidable. -/
theorem isHalfFlipAvoidable_one_five : InfiniteWord.IsHalfFlipAvoidable 1 5 := by
  rw [InfiniteWord.isHalfFlipAvoidable_iff]
  exact ⟨ochemWord, avoidsHalfFlips_ochemWord⟩

end Papers.arxiv_2605_18811

end
