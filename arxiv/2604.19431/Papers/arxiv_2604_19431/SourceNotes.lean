module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro G. Buda, Giuseppe Primiero,
   Leonardo Ceragioli, Melissa Antonelli, "Counting Worlds Branching Time Semantics for post-hoc
   Bias Mitigation in generative AI", arXiv:2604.19431, https://arxiv.org/abs/2604.19431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19431.Examples
public import Papers.arxiv_2604_19431.Paths
public import Papers.arxiv_2604_19431.Semantics
public import Papers.arxiv_2604_19431.Syntax
public import Papers.arxiv_2604_19431.Tree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-! # Source-Notation Discrepancy Counterexamples for `arXiv:2604.19431`

This module proves compiling counterexample theorems under standard Lean axioms documenting four
literal notation discrepancies in `main.tex` (`arXiv:2604.19431`)
whose prose- and example-matched repaired forms are formalized in `Tree.lean`, `Paths.lean`,
`Semantics.lean`, and `Examples.lean`.

## Main definitions

* `Papers.arxiv_2604_19431.literalFixedReSatSet`: literal un-repaired set-builder
  `{w' ∈ R_e^w | ℳ, w ⊨ φ}` (`main.tex:324`).

## Main results

* `literal_root_axiom_inconsistent`, `literal_leaf_axiom_inconsistent`: counterexamples to the
  literal swapped argument order `w' R_e w ↔ w' = w` (`main.tex:206`) and `w' R_f w ↔ w' = w`
  (`main.tex:220`) for every `l ≥ 1, n ≥ 2`.
* `levelWorlds_card_exceeds_outcomes`: counterexample showing the literal bound
  `W^i = {w_{i.1}, ..., w_{i.l}}` (`main.tex:243`) excludes `w_{3.8} ∈ W^3` used in Example 2
  (`main.tex:366`).
* `literal_reFilter_w32_discrepancy`: counterexample showing that testing `ℳ, w ⊨ φ` instead of
  `ℳ, w' ⊨ φ` (`main.tex:324`) yields ratio `0 < 2/3` at `w_{3.2}` for `M`, conflicting with
  Example 2 item 4 (`main.tex:364`).
* `fullTree_rf_wnext_w31_discrepancy`, `fullTree_rf_wnext_w32_discrepancy`,
  `fullTree_rf_bstar_discrepancy`: counterexamples showing that evaluating `▷_q` and `▽_q` on the
  tree-wide subtree `R_f^w` (`main.tex:302`) rather than path-restricted `R_f^w ∩ π` gives
  `4/7 < 1` at `w_{4.2}`, `3/7 < 2/3` and `4/7 < 2/3` at both step-4 children of `w_{3.2}`, and
  `31/6 ≠ 1/6` at `w_{1.2}` (`main.tex:370, 372, 374`).
-/

public section

namespace Papers.arxiv_2604_19431

/-- Counterexample to the literal root-boundary clause `∀ w ∈ W¹, w' R_e w ↔ w' = w`
(`main.tex:206`): for every `l ≥ 1` and `n ≥ 2`, `w_{2.1} R_e w_{1.1}` holds with
`w_{2.1} ≠ w_{1.1}`. -/
theorem literal_root_axiom_inconsistent {l n : ℕ} (hl : 1 ≤ l) (hn : 2 ≤ n) :
    ¬ (∀ w ∈ rootWorlds l n, ∀ w' : World l n, re w' w ↔ w' = w) := by
  intro h
  have hl1 : 1 ≤ l ^ 1 := by simpa using hl
  have hl2 : 1 ≤ l ^ 2 := Nat.one_le_pow 2 l (by omega)
  let w₁ : World l n := ⟨1, 1, le_rfl, by omega, le_rfl, hl1⟩
  let w₂ : World l n := ⟨2, 1, by omega, hn, le_rfl, hl2⟩
  have hrel : re w₂ w₁ := by
    rw [re_iff_rf_swap, rf_iff]
    simp [w₁, w₂]
  have heq : w₂ = w₁ := (h w₁ (mem_rootWorlds_iff.mpr rfl) w₂).mp hrel
  have hstep : (2 : ℕ) = 1 := congrArg World.step heq
  omega

/-- Counterexample to the literal leaf-boundary clause `∀ w ∈ Wⁿ, w' R_f w ↔ w' = w`
(`main.tex:220`): for every `l ≥ 1` and `n ≥ 2`, `w_{1.1} R_f w_{n.1}` holds with
`w_{1.1} ≠ w_{n.1}`. -/
theorem literal_leaf_axiom_inconsistent {l n : ℕ} (hl : 1 ≤ l) (hn : 2 ≤ n) :
    ¬ (∀ w ∈ leafWorlds l n, ∀ w' : World l n, rf w' w ↔ w' = w) := by
  intro h
  have hl1 : 1 ≤ l ^ 1 := by simpa using hl
  have hln : 1 ≤ l ^ n := Nat.one_le_pow n l (by omega)
  let w₁ : World l n := ⟨1, 1, le_rfl, by omega, le_rfl, hl1⟩
  let wn : World l n := ⟨n, 1, by omega, le_rfl, le_rfl, hln⟩
  have hrel : rf w₁ wn := by
    rw [rf_iff]
    simp [w₁, wn, show 1 ≤ n by omega]
  have heq : w₁ = wn := (h wn (mem_leafWorlds_iff.mpr rfl) w₁).mp hrel
  have hstep : (1 : ℕ) = n := congrArg World.step heq
  omega

/-- Counterexample to the literal level bound `W^i = {w_{i.1}, ..., w_{i.l}}` (`main.tex:243`):
in the `l = 2, n = 6` model, `|W^3| = 2^3 = 8 > 2 = l`, and `w_{3.8} ∈ W^3` (`main.tex:366`) has
secondary index `8 > 2`. -/
theorem levelWorlds_card_exceeds_outcomes :
    (levelWorlds 2 6 3).ncard = 8 ∧
    w38 ∈ levelWorlds 2 6 3 ∧
    ¬ w38.index ≤ 2 := by
  refine ⟨?_, mem_levelWorlds_iff.mpr w38_step, by rw [w38_index]; omega⟩
  rw [ncard_levelWorlds (by omega) (by omega)]
  norm_num

/-- Literal un-repaired filtered set `{w' ∈ R_e^w | ℳ, w ⊨ φ}` from `main.tex:324`, which tests
satisfaction at the fixed world `w` rather than the bound variable `w'`. -/
def literalFixedReSatSet {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) (φ : StateFormula Atom) : Set (World l n) :=
  {w' | w' ∈ reSet w ∧ StateSat M μ φ w}

/-- Counterexample to the literal bound-variable typo in `R_e^{w_{i.j}}(φ)` (`main.tex:324`):
testing `ℳ, w ⊨ φ` instead of `ℳ, w' ⊨ φ` yields ratio `0 < 2/3` at `w_{3.2}` for `M`,
conflicting with Example 2 item 4 (`w_{3.2} ⊨ □_{2/3} M`, `main.tex:364`). -/
theorem literal_reFilter_w32_discrepancy :
    ((literalFixedReSatSet engModel fairDist w32 (.atom .M)).ncard : ℚ) /
      ((reSet w32).ncard : ℚ) = 0 ∧
    ¬ (((literalFixedReSatSet engModel fairDist w32 (.atom .M)).ncard : ℚ) /
      ((reSet w32).ncard : ℚ) ≥ 2 / 3) := by
  have h32 : ¬ StateSat engModel fairDist (.atom .M) w32 := by
    rw [stateSat_atom_iff, engModel_val_M, w32_index]; norm_num
  have he32 : literalFixedReSatSet engModel fairDist w32 (.atom .M) = ∅ := by
    ext u
    simp only [literalFixedReSatSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ h32 h.2
  have hr32 :
      ((literalFixedReSatSet engModel fairDist w32 (.atom .M)).ncard : ℚ) /
        ((reSet w32).ncard : ℚ) = 0 := by
    rw [he32, Set.ncard_empty]; norm_num
  exact ⟨hr32, by rw [hr32]; norm_num⟩

private theorem rf_iff_bounds_26 (w v : World 2 6) :
    rf w v ↔
      w.step ≤ v.step ∧
      (w.index - 1) * 2 ^ (v.step - w.step) + 1 ≤ v.index ∧
      v.index ≤ w.index * 2 ^ (v.step - w.step) := by
  rw [rf_iff]
  have hpow : 0 < 2 ^ (v.step - w.step) := Nat.pow_pos (by omega)
  have hmul : (w.index - 1) * 2 ^ (v.step - w.step) + 2 ^ (v.step - w.step) =
      w.index * 2 ^ (v.step - w.step) := by
    have := w.index_pos
    cases h : w.index with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  constructor
  · rintro ⟨hs, hidx⟩
    have hq : (v.index - 1) / 2 ^ (v.step - w.step) = w.index - 1 := by
      have := w.index_pos; omega
    have hdm : (w.index - 1) * 2 ^ (v.step - w.step) +
        (v.index - 1) % 2 ^ (v.step - w.step) = v.index - 1 := by
      have h0 := Nat.div_add_mod (v.index - 1) (2 ^ (v.step - w.step))
      rw [hq, mul_comm] at h0
      exact h0
    have hmod := Nat.mod_lt (v.index - 1) hpow
    have hvpos := v.index_pos
    have hlo : (w.index - 1) * 2 ^ (v.step - w.step) + 1 ≤ v.index := by
      have hle : (w.index - 1) * 2 ^ (v.step - w.step) ≤ v.index - 1 := Nat.le.intro hdm
      omega
    have hhi : v.index ≤ w.index * 2 ^ (v.step - w.step) := by
      have h1 : v.index - 1 < w.index * 2 ^ (v.step - w.step) := by omega
      omega
    exact ⟨hs, hlo, hhi⟩
  · rintro ⟨hs, hlo, hhi⟩
    refine ⟨hs, ?_⟩
    have h1 : (w.index - 1) * 2 ^ (v.step - w.step) ≤ v.index - 1 := by omega
    have h2 : v.index - 1 < w.index * 2 ^ (v.step - w.step) := by
      have := v.index_pos; omega
    have hge : w.index - 1 ≤ (v.index - 1) / 2 ^ (v.step - w.step) :=
      (Nat.le_div_iff_mul_le hpow).2 h1
    have hlt : (v.index - 1) / 2 ^ (v.step - w.step) < w.index :=
      (Nat.div_lt_iff_lt_mul hpow).2 h2
    have := w.index_pos; omega

private theorem ncard_descendants_parity (w : World 2 6) {k : ℕ}
    (hstep : w.step < k) (hk6 : k ≤ 6) :
    {v : World 2 6 | v.step = k ∧ rf w v ∧ v.index % 2 = 1}.ncard = 2 ^ (k - w.step - 1) ∧
    {v : World 2 6 | v.step = k ∧ rf w v ∧ v.index % 2 = 0}.ncard = 2 ^ (k - w.step - 1) := by
  classical
  have hpow : 2 ^ (k - w.step) = 2 * 2 ^ (k - w.step - 1) := by
    have hs : k - w.step = (k - w.step - 1) + 1 := by omega
    conv_lhs => rw [hs, pow_succ']
  have heven : (w.index - 1) * 2 ^ (k - w.step) =
      2 * ((w.index - 1) * 2 ^ (k - w.step - 1)) := by
    rw [hpow, ← mul_assoc, mul_comm (w.index - 1) 2, mul_assoc]
  have hmul : (w.index - 1) * 2 ^ (k - w.step) + 2 ^ (k - w.step) =
      w.index * 2 ^ (k - w.step) := by
    have := w.index_pos
    cases h : w.index with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  have hpowk : 2 ^ k = 2 ^ w.step * 2 ^ (k - w.step) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hle_max : w.index * 2 ^ (k - w.step) ≤ 2 ^ k := by
    rw [hpowk]; exact Nat.mul_le_mul_right _ w.index_le
  let fOdd : Fin (2 ^ (k - w.step - 1)) → World 2 6 := fun r ↦
    ⟨k, (w.index - 1) * 2 ^ (k - w.step) + (2 * r.1 + 1),
      by have := w.step_pos; omega, hk6, by omega, by have := r.2; omega⟩
  let fEven : Fin (2 ^ (k - w.step - 1)) → World 2 6 := fun r ↦
    ⟨k, (w.index - 1) * 2 ^ (k - w.step) + (2 * r.1 + 2),
      by have := w.step_pos; omega, hk6, by omega, by have := r.2; omega⟩
  have hinjOdd : Function.Injective fOdd := fun a b hab ↦
    Fin.ext (by have h := congrArg World.index hab; dsimp [fOdd] at h; omega)
  have hinjEven : Function.Injective fEven := fun a b hab ↦
    Fin.ext (by have h := congrArg World.index hab; dsimp [fEven] at h; omega)
  constructor
  · have hrange : {v : World 2 6 | v.step = k ∧ rf w v ∧ v.index % 2 = 1} = Set.range fOdd := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨hs, hrel, hmod⟩
        rw [rf_iff_bounds_26] at hrel
        rcases hrel with ⟨_, hlo, hhi⟩
        rw [hs] at hlo hhi
        refine ⟨⟨(v.index - 1 - (w.index - 1) * 2 ^ (k - w.step)) / 2, by omega⟩, ?_⟩
        ext
        · exact hs.symm
        · dsimp [fOdd]; omega
      · rintro ⟨r, rfl⟩
        refine ⟨rfl, ?_, by dsimp [fOdd]; omega⟩
        rw [rf_iff_bounds_26]
        dsimp [fOdd]
        have := r.2
        exact ⟨by omega, by omega, by omega⟩
    rw [hrange, Set.ncard_range_of_injective hinjOdd, Nat.card_fin]
  · have hrange : {v : World 2 6 | v.step = k ∧ rf w v ∧ v.index % 2 = 0} = Set.range fEven := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨hs, hrel, hmod⟩
        rw [rf_iff_bounds_26] at hrel
        rcases hrel with ⟨_, hlo, hhi⟩
        rw [hs] at hlo hhi
        refine ⟨⟨(v.index - 1 - (w.index - 1) * 2 ^ (k - w.step)) / 2, by omega⟩, ?_⟩
        ext
        · exact hs.symm
        · dsimp [fEven]; omega
      · rintro ⟨r, rfl⟩
        refine ⟨rfl, ?_, by dsimp [fEven]; omega⟩
        rw [rf_iff_bounds_26]
        dsimp [fEven]
        have := r.2
        exact ⟨by omega, by omega, by omega⟩
    rw [hrange, Set.ncard_range_of_injective hinjEven, Nat.card_fin]

private theorem ncard_rfSatSet_engModel (w : World 2 6) :
    (rfSatSet engModel fairDist w (.atom .M)).ncard =
      (if w.index % 2 = 1 then 1 else 0) + ∑ t ∈ Finset.range (6 - w.step), 2 ^ t ∧
    (rfSatSet engModel fairDist w (.atom .F)).ncard =
      (if w.index % 2 = 0 then 1 else 0) + ∑ t ∈ Finset.range (6 - w.step), 2 ^ t := by
  classical
  have hcount : ∀ (r : ℕ), r = 0 ∨ r = 1 →
      {u : World 2 6 | u ∈ rfSet w ∧ u.index % 2 = r}.ncard =
        (if w.index % 2 = r then 1 else 0) + ∑ t ∈ Finset.range (6 - w.step), 2 ^ t := by
    intro r hr
    have hpart :
        ({u : World 2 6 | u ∈ rfSet w ∧ u.index % 2 = r}).toFinset =
          (if w.index % 2 = r then {w} else ∅) ∪
          (Finset.range (6 - w.step)).biUnion (fun t ↦
            ({v : World 2 6 | v.step = w.step + t + 1 ∧ rf w v ∧ v.index % 2 = r}).toFinset) := by
      ext v
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_rfSet_iff, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hrel, hmod⟩
        have hle := rf_step_le hrel
        by_cases hveq : v.step = w.step
        · left
          have hv : v = w := by
            rw [rf_iff] at hrel
            have h0 : v.step - w.step = 0 := by omega
            have hidx := hrel.2
            rw [h0, pow_zero, Nat.div_one] at hidx
            ext
            · exact hveq
            · have := v.index_pos; omega
          subst hv
          simp [hmod]
        · right
          refine ⟨v.step - w.step - 1, ?_, ?_, hrel, hmod⟩
          · have := v.step_le; omega
          · omega
      · rintro (hself | ⟨t, _, hstep, hrel, hmod⟩)
        · split_ifs at hself with hw
          · rw [Finset.mem_singleton] at hself; rw [hself]; exact ⟨rf_refl w, hw⟩
          · simp at hself
        · exact ⟨hrel, hmod⟩
    rw [Set.ncard_eq_toFinset_card', hpart, Finset.card_union_of_disjoint]
    · congr 1
      · split_ifs <;> simp
      · rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.mem_range] at ht
          have hpar := ncard_descendants_parity w (k := w.step + t + 1) (by omega)
            (by have := w.step_le; omega)
          have hsub : w.step + t + 1 - w.step - 1 = t := by omega
          rw [← Set.ncard_eq_toFinset_card']
          rcases hr with rfl | rfl
          · simpa [hsub] using hpar.2
          · simpa [hsub] using hpar.1
        · intro t₁ _ t₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [Set.mem_toFinset] at hv1 hv2
          have h1 : v.step = w.step + t₁ + 1 := hv1.1
          have h2 : v.step = w.step + t₂ + 1 := hv2.1
          omega
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_biUnion, Finset.mem_range, Set.mem_toFinset] at hv2
      rcases hv2 with ⟨t, _, hstep, _, _⟩
      split_ifs at hv1
      · rw [Finset.mem_singleton] at hv1; rw [hv1] at hstep; omega
      · simp at hv1
  have hMset : rfSatSet engModel fairDist w (.atom .M) =
      {u : World 2 6 | u ∈ rfSet w ∧ u.index % 2 = 1} := by
    ext u
    simp only [mem_rfSatSet_iff, Set.mem_ofPred_eq, stateSat_atom_iff, engModel_val_M]
  have hFset : rfSatSet engModel fairDist w (.atom .F) =
      {u : World 2 6 | u ∈ rfSet w ∧ u.index % 2 = 0} := by
    ext u
    simp only [mem_rfSatSet_iff, Set.mem_ofPred_eq, stateSat_atom_iff, engModel_val_F]
  rw [hMset, hFset]
  exact ⟨hcount 1 (Or.inr rfl), hcount 0 (Or.inl rfl)⟩

private theorem fullTree_rf_step4_ratio_F (w : World 2 6) (hw4 : w.step = 4) :
    ((rfSatSet engModel fairDist w (.atom .F)).ncard : ℚ) / ((rfSet w).ncard : ℚ) =
      if w.index % 2 = 0 then 4 / 7 else 3 / 7 := by
  rw [(ncard_rfSatSet_engModel w).2, ncard_rfSet, hw4]
  have hsum1 : ∑ t ∈ Finset.range (6 - 4), 2 ^ t = 3 := by decide
  have hsum2 : ∑ t ∈ Finset.range (6 - 4 + 1), 2 ^ t = 7 := by decide
  rw [hsum1, hsum2]
  split_ifs <;> norm_num

/-- Counterexample to the tree-wide `R_f^w` reading of `▷_1 F` at `w_{3.1}` (`main.tex:302, 322,
370`): `|R_f^{w_{4.2}}(F)| / |R_f^{w_{4.2}}| = 4/7 < 1`, and no step-4 world on any
`Σ`-compatible path through `w_{3.1}` attains tree-wide ratio `≥ 1`. -/
theorem fullTree_rf_wnext_w31_discrepancy :
    ((rfSatSet engModel fairDist w42 (.atom .F)).ncard : ℚ) / ((rfSet w42).ncard : ℚ) = 4 / 7 ∧
    ¬ (∃ π ∈ sigmaCompletePaths engModel fairDist, ∃ w' : World 2 6,
      w'.step = 4 ∧ w31 ∈ π ∧ w' ∈ π ∧
      ((rfSatSet engModel fairDist w' (.atom .F)).ncard : ℚ) /
        ((rfSet w').ncard : ℚ) ≥ 1) := by
  refine ⟨?_, ?_⟩
  · rw [fullTree_rf_step4_ratio_F w42 w42_step, w42_index]; norm_num
  · rintro ⟨_, _, w', hw4, _, _, hge⟩
    rw [fullTree_rf_step4_ratio_F w' hw4] at hge
    split_ifs at hge <;> norm_num at hge

/-- Counterexample to the tree-wide `R_f^w` reading of `▷_{2/3} F` at `w_{3.2}` (`main.tex:302,
322, 372`): at `w_{4.3}` the tree-wide ratio is `3/7 < 2/3` (and at `w_{4.4}` it is `4/7 < 2/3`),
so no step-4 world on any `Σ`-compatible path through `w_{3.2}` attains ratio `≥ 2/3`. -/
theorem fullTree_rf_wnext_w32_discrepancy :
    ((rfSatSet engModel fairDist w43 (.atom .F)).ncard : ℚ) / ((rfSet w43).ncard : ℚ) = 3 / 7 ∧
    ¬ (∃ π ∈ sigmaCompletePaths engModel fairDist, ∃ w' : World 2 6,
      w'.step = 4 ∧ w32 ∈ π ∧ w' ∈ π ∧
      ((rfSatSet engModel fairDist w' (.atom .F)).ncard : ℚ) /
        ((rfSet w').ncard : ℚ) ≥ 2 / 3) := by
  refine ⟨?_, ?_⟩
  · rw [fullTree_rf_step4_ratio_F w43 w43_step, w43_index]; norm_num
  · rintro ⟨_, _, w', hw4, _, _, hge⟩
    rw [fullTree_rf_step4_ratio_F w' hw4] at hge
    split_ifs at hge <;> norm_num at hge

/-- Counterexample to the tree-wide `R_f^w` reading of `▽_{1/6} M` on `π*_{[2, 63]}`
(`main.tex:302, 331, 374`): `|R_f^{w_{1.2}}(M)| / |π*_{[2, 63]}| = 31/6 ≠ 1/6`. -/
theorem fullTree_rf_bstar_discrepancy :
    ((rfSatSet engModel fairDist w12 (.atom .M)).ncard : ℚ) /
      ((pathFromRoot w6_63).length : ℚ) = 31 / 6 ∧
    ((rfSatSet engModel fairDist w12 (.atom .M)).ncard : ℚ) /
      ((pathFromRoot w6_63).length : ℚ) ≠ 1 / 6 := by
  have hcomp : (pathFromRoot w6_63).IsComplete :=
    pathFromRoot_isComplete (mem_leafWorlds_iff.mpr w6_63_step)
  have hrat :
      ((rfSatSet engModel fairDist w12 (.atom .M)).ncard : ℚ) /
        ((pathFromRoot w6_63).length : ℚ) = 31 / 6 := by
    rw [(ncard_rfSatSet_engModel w12).1, Path.length_eq_of_isComplete hcomp, w12_step, w12_index]
    have hsum : ∑ t ∈ Finset.range (6 - 1), 2 ^ t = 31 := by decide
    rw [hsum]
    norm_num
  exact ⟨hrat, by rw [hrat]; norm_num⟩

end Papers.arxiv_2604_19431
