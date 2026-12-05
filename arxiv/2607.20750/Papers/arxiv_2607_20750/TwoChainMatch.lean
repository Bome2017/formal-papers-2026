module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Eğecioğlu, Collier Gaiser, Mei Yin,
   "Pattern avoidance in permutations and their rotations", arXiv:2607.20750 (v1),
   https://arxiv.org/abs/2607.20750v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20750.Defs
public import Papers.arxiv_2607_20750.ClassicalAvoidance
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rotational 2-Chain Avoidance: Erdős–Szekeres Pair and Matching Simion–Schmidt Cases

Formalization under standard Lean axioms of the Erdős–Szekeres pair `(123 : 321)` and the five
rotational 2-chain cases matching classical pair avoidance (`|S_n^{(2)}(q₁ : q₂)| = |S_n(q₁, q₂)|`)
from Section 5 of Ömer Eğecioğlu, Collier Gaiser, and Mei Yin, *Pattern avoidance in permutations
and their rotations* (`arXiv:2607.20750v1`, lines 502–585), together with all dihedral orbit
corollaries:

1. **Erdős–Szekeres bound for `(123 : 321)` and `(321 : 123)`**: deleting the leading entry sends
   any permutation in `S_{m+1}^{(2)}(123 : 321)` to a permutation in `S_m(123, 321)`, yielding
   `posRot2ChainFinset n perm123 perm321 = ∅` for all `n ≥ 6`, alongside sharpness at `n = 5`
   (`52143 ∈ S_5^{(2)}(123 : 321)`).
2. **Exponential 2-chains `(123 : 132)` and `(132 : 312)` (`2 ^ (n - 1)`) and setwise inequality**:
   explicit block decompositions `p = ℓ α β` establish `|S_n^{(2)}(123 : 132)| = 2 ^ (n - 1)` and
   `|S_n^{(2)}(132 : 312)| = 2 ^ (n - 1)` for `n ≥ 2`, dihedral symmetries give all eight pattern
   pairs in their orbits, and the witness `35421 ∈ S_5` shows
   `S_5^{(2)}(123 : 132) ≠ S_5(123, 132)` despite equal cardinalities.
3. **First-entry branching 2-chains `(132 : 231)` and `(213 : 312)` (`2 ^ (n - 1)`)**:
   restricting the leading entry to `{n - 1, n}` (for `132 : 231`) and `{1, n}` (for `213 : 312`)
   yields explicit bijections with `Bool × S_{n-1}(q₁, q₂)` and count `2 ^ (n - 1)` for `n ≥ 2`,
   along with all orbit partners (`312 : 213`, `231 : 132`) and equality with `(231 : 321)`.
4. **Quadratic 2-chain `(123 : 312)` (`Nat.choose n 2 + 1`)**: partitioning by `p(1) = n` versus
   `p(1) < n` (rotations of the decreasing permutation) yields an explicit bijection with
   `S_{n-1}(123, 312) ⊕ Fin (n - 1)` and count `Nat.choose n 2 + 1` for `n ≥ 2`, together with
   its full dihedral orbit `{123 : 312, 321 : 132, 213 : 321, 231 : 123}`.

## Main declarations

- `Papers.arxiv_2607_20750.posRot2ChainFinset_perm123_perm321_eq_empty`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm321`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm321_perm123`,
  `Papers.arxiv_2607_20750.posRot2ChainFinset_perm123_perm321_five_nonempty`: Erdős–Szekeres
  emptiness for `n ≥ 6` and sharpness at `n = 5`.
- `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm132`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm132_perm312`,
  `Papers.arxiv_2607_20750.remark53Perm`,
  `Papers.arxiv_2607_20750.posRot2ChainFinset_perm123_perm132_ne_avoidsPair`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm132_eq_avoidsPair`: `2 ^ (n - 1)`
  enumerations for `(123 : 132)` and `(132 : 312)`, symmetry orbits, and `35421` separation witness.
- `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm132_perm231`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm213_perm312`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm213_perm312_eq_perm231_perm321`:
  `2 ^ (n - 1)` enumerations for `(132 : 231)` and `(213 : 312)` and symmetry orbits.
- `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm312`,
  `Papers.arxiv_2607_20750.card_posRot2ChainFinset_perm123_perm312_eq_avoidsPair`:
  `Nat.choose n 2 + 1` enumeration for `(123 : 312)` and its four-element symmetry orbit.

## Source correspondence

Section 5 of `Rotations_7-22-2026.tex` (`arXiv:2607.20750v1`, lines 502–585):
- Dihedral orbit equations (lines 504–517) and Erdős–Szekeres bound (line 519):
  `posRot2ChainFinset_perm123_perm321_eq_empty`, `card_posRot2ChainFinset_perm123_perm321`,
  `card_posRot2ChainFinset_perm321_perm123`, `posRot2ChainFinset_perm123_perm321_five_nonempty`.
- Proposition 5.2 (`\label{Prop:123;132}`, lines 538–550):
  `card_posRot2ChainFinset_perm123_perm132`, `card_posRot2ChainFinset_perm132_perm312`, and orbit
  corollaries (`321:312`, `231:321`, `213:123`, `312:132`, `213:231`, `231:213`).
- Remark 5.3 (lines 552–554): `remark53Perm`, `remark53Perm_mem_posRot2ChainFinset`,
  `remark53Perm_notMem_avoidsPairFinset`, `posRot2ChainFinset_perm123_perm132_ne_avoidsPair`,
  `card_posRot2ChainFinset_perm123_perm132_eq_avoidsPair`.
- Proposition 5.4 (lines 556–568): `card_posRot2ChainFinset_perm132_perm231`,
  `card_posRot2ChainFinset_perm213_perm312`, orbit corollaries (`312:213`, `231:132`), and
  `card_posRot2ChainFinset_perm213_perm312_eq_perm231_perm321`.
- Proposition 5.5 (lines 570–583): `card_posRot2ChainFinset_perm123_perm312`, orbit corollaries
  (`321:132`, `213:321`, `231:123`), and `card_posRot2ChainFinset_perm123_perm312_eq_avoidsPair`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20750

/-! ### 1. First-entry insertion/deletion and second-rotation structural helpers -/

section StructuralHelpers

private def unsuccAbove {m : ℕ} (v y : Fin (m + 1)) (hne : y ≠ v) : Fin m :=
  if hlt : y.val < v.val then ⟨y.val, by have := v.isLt; omega⟩
  else ⟨y.val - 1, by have := y.isLt; have := Fin.val_ne_of_ne hne; omega⟩

private lemma succAbove_unsuccAbove {m : ℕ} (v y : Fin (m + 1)) (hne : y ≠ v) :
    v.succAbove (unsuccAbove v y hne) = y := by
  dsimp only [unsuccAbove]
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hlt))]
    exact Fin.ext rfl
  · have hgt : v.val < y.val := by have := Fin.val_ne_of_ne hne; omega
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
    exact Fin.ext (by dsimp; omega)

private lemma unsuccAbove_succAbove {m : ℕ} (v : Fin (m + 1)) (a : Fin m) :
    unsuccAbove v (v.succAbove a) (Fin.succAbove_ne v a) = a :=
  (Fin.strictMono_succAbove v).injective (succAbove_unsuccAbove v _ _)

private def consPerm {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x := if hx : x = 0 then v else v.succAbove (σ (x.pred hx))
  invFun y := if hy : y = v then 0 else (σ.symm (unsuccAbove v y hy)).succ
  left_inv x := by
    by_cases hx : x = 0
    · simp [hx]
    · have hne : v.succAbove (σ (x.pred hx)) ≠ v := Fin.succAbove_ne v _
      simp only [hx, ↓reduceDIte, hne, unsuccAbove_succAbove, σ.symm_apply_apply, Fin.succ_pred]
  right_inv y := by
    by_cases hy : y = v
    · simp [hy]
    · have hne : (σ.symm (unsuccAbove v y hy)).succ ≠ 0 := Fin.succ_ne_zero _
      simp only [hy, ↓reduceDIte, hne, Fin.pred_succ, σ.apply_symm_apply, succAbove_unsuccAbove]

@[simp] private lemma consPerm_zero {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    consPerm v σ 0 = v := by
  simp [consPerm]

@[simp] private lemma consPerm_succ {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (j : Fin m) : consPerm v σ j.succ = v.succAbove (σ j) := by
  simp [consPerm, Fin.succ_ne_zero]

private def tailPerm {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) where
  toFun j := unsuccAbove (p 0) (p j.succ) (fun h ↦ Fin.succ_ne_zero j (p.injective h))
  invFun z := (p.symm ((p 0).succAbove z)).pred
    (fun h ↦ Fin.succAbove_ne (p 0) z ((p.apply_symm_apply _).symm.trans (congrArg p h)))
  left_inv j := by
    dsimp only
    simp only [succAbove_unsuccAbove, p.symm_apply_apply, Fin.pred_succ]
  right_inv z := by
    dsimp only
    simp only [Fin.succ_pred, p.apply_symm_apply, unsuccAbove_succAbove]

@[simp] private lemma consPerm_tailPerm {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) :
    consPerm (p 0) (tailPerm p) = p := by
  ext x
  refine Fin.cases ?_ (fun j ↦ ?_) x
  · simp
  · simp [tailPerm, succAbove_unsuccAbove]

@[simp] private lemma tailPerm_consPerm {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    tailPerm (consPerm v σ) = σ := by
  ext j
  simp [tailPerm, unsuccAbove_succAbove]

private lemma posRot_two_castSucc {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    posRot p 2 j.castSucc = p j.succ := by
  rw [posRot_apply_of_lt p (by rw [Fin.val_castSucc]; omega)]
  exact congrArg p (Fin.ext (by simp [Fin.val_castSucc]))

private lemma posRot_two_last {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) :
    posRot p 2 (Fin.last m) = p 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.ext (by omega)
  · rw [posRot_apply_of_ge p (by omega : 2 ≤ m + 1) (by simp)]
    exact congrArg p (Fin.ext (by simp))

private lemma succAbove_lt_self_iff {m : ℕ} (v : Fin (m + 1)) (x : Fin m) :
    v.succAbove x < v ↔ x.val < v.val := by
  by_cases h : x.val < v.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h)]
    exact ⟨fun _ ↦ h, fun _ ↦ Fin.lt_def.mpr h⟩
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp h)), Fin.lt_def, Fin.val_succ]
    omega

private lemma self_lt_succAbove_iff {m : ℕ} (v : Fin (m + 1)) (x : Fin m) :
    v < v.succAbove x ↔ v.val ≤ x.val := by
  by_cases h : x.val < v.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h), Fin.lt_def, Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp h)), Fin.lt_def, Fin.val_succ]
    omega

private lemma forall_triple_consPerm {m : ℕ} (v : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (R : ∀ {k}, Fin k → Fin k → Fin k → Prop)
    (hR : ∀ {x y z : Fin m}, R (v.succAbove x) (v.succAbove y) (v.succAbove z) ↔ R x y z) :
    (∀ a b c : Fin (m + 1), a < b → b < c →
        ¬ R (consPerm v σ a) (consPerm v σ b) (consPerm v σ c)) ↔
      (∀ i j k : Fin m, i < j → j < k → ¬ R (σ i) (σ j) (σ k)) ∧
        (∀ j k : Fin m, j < k → ¬ R v (v.succAbove (σ j)) (v.succAbove (σ k))) := by
  constructor
  · intro h
    refine ⟨fun i j k hij hjk hσ ↦ ?_, fun j k hjk hv ↦ ?_⟩
    · refine h i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hij)
        (Fin.succ_lt_succ_iff.mpr hjk) ?_
      simpa only [consPerm_succ, hR] using hσ
    · refine h 0 j.succ k.succ (Fin.succ_pos j) (Fin.succ_lt_succ_iff.mpr hjk) ?_
      simpa only [consPerm_zero, consPerm_succ] using hv
  · rintro ⟨hσ, hv⟩ a b c hab hbc
    have hb0 : b ≠ 0 := (Fin.zero_le a).trans_lt hab |>.ne'
    have hc0 : c ≠ 0 := ((Fin.zero_le a).trans_lt (hab.trans hbc)).ne'
    let j : Fin m := b.pred hb0
    let k : Fin m := c.pred hc0
    have hbj : b = j.succ := (Fin.succ_pred b hb0).symm
    have hck : c = k.succ := (Fin.succ_pred c hc0).symm
    have hjk : j < k := Fin.succ_lt_succ_iff.mp (hbj ▸ hck ▸ hbc)
    by_cases ha0 : a = 0
    · rw [ha0, hbj, hck, consPerm_zero, consPerm_succ, consPerm_succ]
      exact hv j k hjk
    · let i : Fin m := a.pred ha0
      have hai : a = i.succ := (Fin.succ_pred a ha0).symm
      have hij : i < j := Fin.succ_lt_succ_iff.mp (hai ▸ hbj ▸ hab)
      rw [hai, hbj, hck, consPerm_succ, consPerm_succ, consPerm_succ, hR]
      exact hσ i j k hij hjk

private lemma forall_triple_posRot_two_consPerm {m : ℕ} (v : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (S : ∀ {k}, Fin k → Fin k → Fin k → Prop)
    (hS : ∀ {x y z : Fin m}, S (v.succAbove x) (v.succAbove y) (v.succAbove z) ↔ S x y z) :
    (∀ a b c : Fin (m + 1), a < b → b < c →
        ¬ S (posRot (consPerm v σ) 2 a) (posRot (consPerm v σ) 2 b)
            (posRot (consPerm v σ) 2 c)) ↔
      (∀ i j k : Fin m, i < j → j < k → ¬ S (σ i) (σ j) (σ k)) ∧
        (∀ i j : Fin m, i < j → ¬ S (v.succAbove (σ i)) (v.succAbove (σ j)) v) := by
  constructor
  · intro h
    refine ⟨fun i j k hij hjk hσ ↦ ?_, fun i j hij hv ↦ ?_⟩
    · refine h i.castSucc j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        (Fin.castSucc_lt_castSucc_iff.mpr hjk) ?_
      simpa only [posRot_two_castSucc, consPerm_succ, hS] using hσ
    · refine h i.castSucc j.castSucc (Fin.last m) (Fin.castSucc_lt_castSucc_iff.mpr hij)
        (Fin.castSucc_lt_last j) ?_
      simpa only [posRot_two_castSucc, posRot_two_last, consPerm_succ, consPerm_zero] using hv
  · rintro ⟨hσ, hv⟩ a b c hab hbc
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    have hc_lt : c.val < m + 1 := c.isLt
    let i : Fin m := ⟨a.val, by omega⟩
    let j : Fin m := ⟨b.val, by omega⟩
    have hai : a = i.castSucc := Fin.ext (by simp [i])
    have hbj : b = j.castSucc := Fin.ext (by simp [j])
    have hij : i < j := Fin.lt_def.mpr hab'
    by_cases hcl : c.val = m
    · have hcm : c = Fin.last m := Fin.ext hcl
      rw [hai, hbj, hcm, posRot_two_castSucc, posRot_two_castSucc, posRot_two_last,
        consPerm_succ, consPerm_succ, consPerm_zero]
      exact hv i j hij
    · let k : Fin m := ⟨c.val, by omega⟩
      have hck : c = k.castSucc := Fin.ext (by simp [k])
      have hjk : j < k := Fin.lt_def.mpr hbc'
      rw [hai, hbj, hck, posRot_two_castSucc, posRot_two_castSucc, posRot_two_castSucc,
        consPerm_succ, consPerm_succ, consPerm_succ, hS]
      exact hσ i j k hij hjk

private lemma strictAnti_fin_eq {k : ℕ} {g : Fin k → Fin k} (hg : StrictAnti g) (i : Fin k) :
    (g i).val = k - 1 - i.val := by
  have hm : StrictMono (fun x : Fin k ↦ (g x).rev) :=
    fun a b hab ↦ Fin.rev_lt_rev.mpr (hg hab)
  have hid : (g i).rev = i := congrFun hm.eq_id i
  have hgi : g i = i.rev := by simpa only [Fin.rev_rev] using congrArg Fin.rev hid
  rw [hgi, Fin.val_rev]
  omega

private lemma card_avoidsPairFinset_zero (q₁ q₂ : PatternPerm) :
    (avoidsPairFinset 0 q₁ q₂).card = 1 := by
  have huniv : avoidsPairFinset 0 q₁ q₂ = Finset.univ := Finset.ext_iff.mpr fun p ↦ by
    rw [mem_avoidsPairFinset]
    exact ⟨fun _ ↦ Finset.mem_univ p,
      fun _ ↦ ⟨Equiv.Perm.avoidsPattern_zero p q₁, Equiv.Perm.avoidsPattern_zero p q₂⟩⟩
  rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero]

private lemma sum_card_eq_two_pow (f : ℕ → ℕ) (h0 : f 0 = 1)
    (hpos : ∀ k, 1 ≤ k → f k = 2 ^ (k - 1)) (m : ℕ) :
    ∑ l : Fin (m + 1), f l.val = 2 ^ m := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, hpos (m + 1) (by omega),
      Nat.add_sub_cancel, pow_succ']
    omega

end StructuralHelpers

/-! ### 2. Erdős–Szekeres bound for `(123 : 321)` and sharpness at `n = 5` -/

section ErdosSzekeres2Chain

private lemma tailPerm_mem_avoidsPair_perm123_perm321 {m : ℕ} {p : Equiv.Perm (Fin (m + 1))}
    (hp : p ∈ posRot2ChainFinset (m + 1) PatternPerm.perm123 PatternPerm.perm321) :
    tailPerm p ∈ avoidsPairFinset m PatternPerm.perm123 PatternPerm.perm321 := by
  obtain ⟨h123, h321⟩ := mem_posRot2ChainFinset.mp hp
  rw [← consPerm_tailPerm p] at h123 h321
  rw [Equiv.Perm.avoidsPattern_perm123_iff,
    forall_triple_consPerm (p 0) (tailPerm p) (fun a b c ↦ a < b ∧ b < c) (by simp)] at h123
  rw [Equiv.Perm.avoidsPattern_perm321_iff,
    forall_triple_posRot_two_consPerm (p 0) (tailPerm p)
      (fun a b c ↦ c < b ∧ b < a) (by simp)] at h321
  exact mem_avoidsPairFinset.mpr
    ⟨(Equiv.Perm.avoidsPattern_perm123_iff _).mpr h123.1,
     (Equiv.Perm.avoidsPattern_perm321_iff _).mpr h321.1⟩

/-- Erdős–Szekeres bound for the rotational 2-chain `(123 : 321)`: for `6 ≤ n`, no permutation `p`
of `Fin n` satisfies both `p` avoiding `123` and `posRot p 2` avoiding `321`. -/
theorem posRot2ChainFinset_perm123_perm321_eq_empty {n : ℕ} (hn : 6 ≤ n) :
    posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm321 = ∅ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  have hmem := tailPerm_mem_avoidsPair_perm123_perm321 hp
  rw [avoidsPairFinset_perm123_perm321_eq_empty (by omega : 5 ≤ m)] at hmem
  exact Finset.notMem_empty _ hmem

/-- For `6 ≤ n`, `|S_n^{(2)}(123 : 321)| = 0`. -/
theorem card_posRot2ChainFinset_perm123_perm321 {n : ℕ} (hn : 6 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm321).card = 0 := by
  rw [posRot2ChainFinset_perm123_perm321_eq_empty hn, Finset.card_empty]

/-- Complement symmetry equality `|S_n^{(2)}(123 : 321)| = |S_n^{(2)}(321 : 123)|` for all `n`. -/
theorem card_posRot2ChainFinset_perm123_perm321_eq_perm321_perm123 (n : ℕ) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm321).card =
      (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm123).card := by
  have h := card_posRot2ChainFinset_complement n PatternPerm.perm123 PatternPerm.perm321
  simpa only [PatternPerm.complement_perm123, PatternPerm.complement_perm321] using h.symm

/-- For `6 ≤ n`, `|S_n^{(2)}(321 : 123)| = 0`. -/
theorem card_posRot2ChainFinset_perm321_perm123 {n : ℕ} (hn : 6 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm123).card = 0 := by
  rw [← card_posRot2ChainFinset_perm123_perm321_eq_perm321_perm123,
    card_posRot2ChainFinset_perm123_perm321 hn]

/-- For `6 ≤ n`, `posRot2ChainFinset n perm321 perm123` is empty. -/
theorem posRot2ChainFinset_perm321_perm123_eq_empty {n : ℕ} (hn : 6 ≤ n) :
    posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm123 = ∅ :=
  Finset.card_eq_zero.mp (card_posRot2ChainFinset_perm321_perm123 hn)

private def witness5Perm123Perm321 : Equiv.Perm (Fin 5) :=
  (PatternPerm.ofList [5, 2, 1, 4, 3] (by decide) (by decide) (by decide)).perm

/-- Sharpness of the `6 ≤ n` threshold for `(123 : 321)`: at `n = 5`, `posRot2ChainFinset 5 perm123
perm321` is nonempty (witnessed by `52143`). -/
theorem posRot2ChainFinset_perm123_perm321_five_nonempty :
    (posRot2ChainFinset 5 PatternPerm.perm123 PatternPerm.perm321).Nonempty :=
  ⟨witness5Perm123Perm321, by rw [mem_posRot2ChainFinset]; decide⟩

end ErdosSzekeres2Chain

/-! ### 3. Exponential 2-chains `(123 : 132)` and `(132 : 312)` and `35421` separation witness -/

section ExponentialBlock2Chains

private def build123_132Fun {m : ℕ} (l : Fin (m + 1)) (β : Equiv.Perm (Fin l.val))
    (i : Fin (m + 1)) : Fin (m + 1) :=
  if hi0 : i.val = 0 then l
  else if hle : i.val ≤ m - l.val then ⟨m + 1 - i.val, by omega⟩
  else ⟨(β ⟨i.val - (m - l.val + 1), by have := i.isLt; omega⟩).val,
    by have := (β ⟨i.val - (m - l.val + 1), by have := i.isLt; omega⟩).isLt;
       have := l.isLt; omega⟩

private lemma val_build123_132Fun {m : ℕ} (l : Fin (m + 1)) (β : Equiv.Perm (Fin l.val))
    (i : Fin (m + 1)) :
    (build123_132Fun l β i).val =
      if hi0 : i.val = 0 then l.val
      else if hle : i.val ≤ m - l.val then m + 1 - i.val
      else (β ⟨i.val - (m - l.val + 1), by have := i.isLt; omega⟩).val := by
  dsimp only [build123_132Fun]; split_ifs <;> rfl

private noncomputable def build123_132 {m : ℕ} (l : Fin (m + 1)) (β : Equiv.Perm (Fin l.val)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (build123_132Fun l β) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i₁ i₂ h ↦ Fin.ext <| by
        have hv := congrArg Fin.val h
        rw [val_build123_132Fun, val_build123_132Fun] at hv
        have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
        by_cases h10 : i₁.val = 0 <;> by_cases h20 : i₂.val = 0
        · omega
        · by_cases h2le : i₂.val ≤ m - l.val
          · simp only [h10, h20, h2le, ↓reduceDIte] at hv; omega
          · simp only [h10, h20, h2le, ↓reduceDIte] at hv
            have := (β ⟨i₂.val - (m - l.val + 1), by omega⟩).isLt; omega
        · by_cases h1le : i₁.val ≤ m - l.val
          · simp only [h10, h1le, h20, ↓reduceDIte] at hv; omega
          · simp only [h10, h1le, h20, ↓reduceDIte] at hv
            have := (β ⟨i₁.val - (m - l.val + 1), by omega⟩).isLt; omega
        · by_cases h1le : i₁.val ≤ m - l.val <;> by_cases h2le : i₂.val ≤ m - l.val
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv; omega
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have := (β ⟨i₂.val - (m - l.val + 1), by omega⟩).isLt; omega
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have := (β ⟨i₁.val - (m - l.val + 1), by omega⟩).isLt; omega
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have hinj := congrArg Fin.val (β.injective (Fin.ext hv))
            dsimp only at hinj; omega,
       rfl⟩

private lemma val_build123_132 {m : ℕ} (l : Fin (m + 1)) (β : Equiv.Perm (Fin l.val))
    (i : Fin (m + 1)) :
    (build123_132 l β i).val =
      if hi0 : i.val = 0 then l.val
      else if hle : i.val ≤ m - l.val then m + 1 - i.val
      else (β ⟨i.val - (m - l.val + 1), by have := i.isLt; omega⟩).val :=
  val_build123_132Fun l β i

private lemma val_posRot_two_build123_132 {m : ℕ} (l : Fin (m + 1)) (β : Equiv.Perm (Fin l.val))
    (x : Fin (m + 1)) :
    (posRot (build123_132 l β) 2 x).val =
      if h1 : x.val < m - l.val then m - x.val
      else if h2 : x.val < m then (β ⟨x.val - (m - l.val), by omega⟩).val
      else l.val := by
  by_cases hxm : x.val < m
  · let j : Fin m := ⟨x.val, hxm⟩
    have hxj : x = j.castSucc := Fin.ext (by simp [j])
    conv_lhs => rw [hxj, posRot_two_castSucc, val_build123_132]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    by_cases hlt : x.val < m - l.val
    · have hle : j.val + 1 ≤ m - l.val := by dsimp [j]; omega
      simp only [hle, hlt, ↓reduceDIte]; dsimp [j]; omega
    · have hnle : ¬ j.val + 1 ≤ m - l.val := by dsimp [j]; omega
      simp only [hnle, hlt, hxm, ↓reduceDIte]
      exact congrArg Fin.val (congrArg β (Fin.ext (by dsimp [j]; omega)))
  · have hlast : x = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    conv_lhs => rw [hlast, posRot_two_last, val_build123_132]
    have hn1 : ¬ x.val < m - l.val := by omega
    simp [hn1, hxm]

private lemma build123_132_mem {m : ℕ} (l : Fin (m + 1)) {β : Equiv.Perm (Fin l.val)}
    (hβ : β ∈ avoidsPairFinset l.val PatternPerm.perm123 PatternPerm.perm132) :
    build123_132 l β ∈ posRot2ChainFinset (m + 1) PatternPerm.perm123 PatternPerm.perm132 := by
  obtain ⟨hβ123, hβ132⟩ := mem_avoidsPairFinset.mp hβ
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm132_iff]
  refine ⟨fun a b c hab hbc ⟨hab', hbc'⟩ ↦ ?_, fun a b c hab hbc ⟨hac', hcb'⟩ ↦ ?_⟩
  · have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
    rw [Fin.lt_def, val_build123_132, val_build123_132] at hab' hbc'
    have hc_lt := c.isLt; have hl_lt := l.isLt
    by_cases ha0 : a.val = 0
    · have hb0 : b.val ≠ 0 := by omega
      have hc0 : c.val ≠ 0 := by omega
      simp only [ha0, hb0, hc0, ↓reduceDIte] at hab' hbc'
      by_cases hble : b.val ≤ m - l.val
      · simp only [hble, ↓reduceDIte] at hab' hbc'
        split_ifs at hbc' with hcle
        · omega
        · have := (β ⟨c.val - (m - l.val + 1), by omega⟩).isLt; omega
      · simp only [hble, ↓reduceDIte] at hab'
        have := (β ⟨b.val - (m - l.val + 1), by omega⟩).isLt; omega
    · by_cases hale : a.val ≤ m - l.val
      · have hb0 : b.val ≠ 0 := by omega
        simp only [ha0, hb0, hale, ↓reduceDIte] at hab'
        split_ifs at hab' with hble
        · omega
        · have := (β ⟨b.val - (m - l.val + 1), by omega⟩).isLt; omega
      · have hb0 : b.val ≠ 0 := by omega
        have hc0 : c.val ≠ 0 := by omega
        have hble : ¬ b.val ≤ m - l.val := by omega
        have hcle : ¬ c.val ≤ m - l.val := by omega
        simp only [ha0, hb0, hc0, hale, hble, hcle, ↓reduceDIte] at hab' hbc'
        exact (Equiv.Perm.avoidsPattern_perm123_iff β).mp hβ123
          ⟨a.val - (m - l.val + 1), by omega⟩ ⟨b.val - (m - l.val + 1), by omega⟩
          ⟨c.val - (m - l.val + 1), by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          ⟨Fin.lt_def.mpr hab', Fin.lt_def.mpr hbc'⟩
  · have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
    rw [Fin.lt_def, val_posRot_two_build123_132, val_posRot_two_build123_132] at hac' hcb'
    have hc_lt := c.isLt; have hl_lt := l.isLt
    by_cases ha1 : a.val < m - l.val
    · simp only [ha1, ↓reduceDIte] at hac'
      split_ifs at hac' with hc1 hc2
      · omega
      · have := (β ⟨c.val - (m - l.val), by omega⟩).isLt; omega
      · omega
    · have ha2 : a.val < m := by omega
      have hb1 : ¬ b.val < m - l.val := by omega
      have hb2 : b.val < m := by omega
      have hc1 : ¬ c.val < m - l.val := by omega
      simp only [ha1, ha2, hb1, hb2, hc1, ↓reduceDIte] at hac' hcb'
      by_cases hc2 : c.val < m
      · simp only [hc2, ↓reduceDIte] at hac' hcb'
        exact (Equiv.Perm.avoidsPattern_perm132_iff β).mp hβ132
          ⟨a.val - (m - l.val), by omega⟩ ⟨b.val - (m - l.val), by omega⟩
          ⟨c.val - (m - l.val), by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          ⟨Fin.lt_def.mpr hac', Fin.lt_def.mpr hcb'⟩
      · simp only [hc2, ↓reduceDIte] at hcb'
        have := (β ⟨b.val - (m - l.val), by omega⟩).isLt; omega

private lemma structure_of_mem_perm123_perm132 {m : ℕ} {p : Equiv.Perm (Fin (m + 1))}
    (hp : p ∈ posRot2ChainFinset (m + 1) PatternPerm.perm123 PatternPerm.perm132) :
    ∃ β : avoidsPairFinset (p 0).val PatternPerm.perm123 PatternPerm.perm132,
      build123_132 (p 0) β.1 = p := by
  obtain ⟨h123, h132⟩ := mem_posRot2ChainFinset.mp hp
  let l := p 0
  have hl_def : (p 0).val = l.val := rfl
  have hno_lt_gt : ∀ {x y : Fin (m + 1)}, 0 < x.val → x < y → ¬ (p x < l ∧ l < p y) := by
    intro x y hx0 hxy ⟨hxl, hly⟩
    let x' : Fin m := ⟨x.val - 1, by have := x.isLt; omega⟩
    let y' : Fin m := ⟨y.val - 1, by have := y.isLt; omega⟩
    have hx_eq : x'.succ = x := Fin.ext (by dsimp [x']; omega)
    have hy_eq : y'.succ = y := Fin.ext (by dsimp [y']; omega)
    have hlt' : x'.castSucc < y'.castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp (hx_eq.symm ▸ hy_eq.symm ▸ hxy))
    refine (Equiv.Perm.avoidsPattern_perm132_iff (posRot p 2)).mp h132
      x'.castSucc y'.castSucc (Fin.last m) hlt' (Fin.castSucc_lt_last y') ?_
    rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_last, hx_eq, hy_eq]
    exact ⟨hxl, hly⟩
  have hprefix_gt : ∀ {x : Fin (m + 1)}, 0 < x.val → x.val ≤ m - l.val → l < p x := by
    intro x hx0 hxle
    by_contra hnlt
    have hx_lt_l : p x < l := lt_of_le_of_ne (not_lt.mp hnlt) fun heq ↦
      (Nat.ne_of_gt hx0) (congrArg Fin.val (p.injective heq))
    let f : Fin (m - l.val) → Fin (x.val - 1) := fun t ↦
      let y := p.symm ⟨l.val + 1 + t.val, by have := t.isLt; omega⟩
      have hpy : l < p y := by simp [y, Fin.lt_def]; omega
      have hy0 : 0 < y.val := Fin.pos_iff_ne_zero.mpr fun hy ↦ by rw [hy] at hpy; exact hpy.false
      have hyx : y.val < x.val := by
        by_contra hge
        have hlt_xy : x < y := lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hge)) fun h ↦ by
          rw [← h] at hpy; exact hx_lt_l.asymm hpy
        exact hno_lt_gt hx0 hlt_xy ⟨hx_lt_l, hpy⟩
      ⟨y.val - 1, by omega⟩
    have hf : Function.Injective f := fun t₁ t₂ h ↦ by
      have h1 := congrArg Fin.val h; dsimp [f] at h1
      set y₁ := p.symm ⟨l.val + 1 + t₁.val, by have := t₁.isLt; omega⟩
      set y₂ := p.symm ⟨l.val + 1 + t₂.val, by have := t₂.isLt; omega⟩
      have hy₁0 : 0 < y₁.val := Fin.pos_iff_ne_zero.mpr fun hy ↦ by
        have hpy₁ := congrArg (fun z ↦ (p z).val) hy
        simp only [y₁, p.apply_symm_apply] at hpy₁; omega
      have hy₂0 : 0 < y₂.val := Fin.pos_iff_ne_zero.mpr fun hy ↦ by
        have hpy₂ := congrArg (fun z ↦ (p z).val) hy
        simp only [y₂, p.apply_symm_apply] at hpy₂; omega
      have hp_eq := congrArg (fun z ↦ (p z).val) (Fin.ext (by omega) : y₁ = y₂)
      simp only [y₁, y₂, p.apply_symm_apply] at hp_eq
      exact Fin.ext (by omega)
    have hcard : m - l.val ≤ x.val - 1 := by simpa using Fintype.card_le_of_injective f hf
    omega
  have hprefix_val : ∀ {x : Fin (m + 1)}, 0 < x.val → x.val ≤ m - l.val →
      (p x).val = m + 1 - x.val := by
    let g : Fin (m - l.val) → Fin (m - l.val) := fun t ↦
      ⟨(p ⟨t.val + 1, by have := t.isLt; omega⟩).val - (l.val + 1),
        by have := t.isLt; have := (p ⟨t.val + 1, by omega⟩).isLt; omega⟩
    have hg : StrictAnti g := fun a b hab ↦ by
      let xa : Fin (m + 1) := ⟨a.val + 1, by have := a.isLt; omega⟩
      let xb : Fin (m + 1) := ⟨b.val + 1, by have := b.isLt; omega⟩
      have hxab : xa < xb := Fin.lt_def.mpr (Nat.succ_lt_succ hab)
      have hla : l < p xa := hprefix_gt (by dsimp [xa]; omega) (by dsimp [xa]; omega)
      have hlb : l < p xb := hprefix_gt (by dsimp [xb]; omega) (by dsimp [xb]; omega)
      have hnlt : ¬ p xa < p xb := fun hlt ↦
        (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 0 xa xb
          (Fin.lt_def.mpr (by dsimp [xa]; omega)) hxab ⟨hla, hlt⟩
      have hpba : (p xb).val < (p xa).val :=
        lt_of_le_of_ne (Fin.le_def.mp (not_lt.mp hnlt))
          fun heq ↦ hxab.ne (p.injective (Fin.ext heq.symm))
      have hla' : l.val < (p xa).val := hla; have hlb' : l.val < (p xb).val := hlb
      dsimp only [xa, xb] at hpba hla' hlb'
      exact Fin.lt_def.mpr (by dsimp [g]; omega)
    intro x hx0 hxle
    let t : Fin (m - l.val) := ⟨x.val - 1, by omega⟩
    have hxt : (⟨t.val + 1, by have := t.isLt; omega⟩ : Fin (m + 1)) = x :=
      Fin.ext (by dsimp [t]; omega)
    have hpx : (p ⟨t.val + 1, by have := t.isLt; omega⟩).val = (p x).val :=
      congrArg (fun z ↦ (p z).val) hxt
    have hval := strictAnti_fin_eq hg t
    dsimp only [g] at hval; rw [hpx] at hval
    have hgt : l.val < (p x).val := hprefix_gt hx0 hxle
    dsimp [t] at hval; omega
  have hsuffix_lt : ∀ {x : Fin (m + 1)}, m - l.val < x.val → (p x).val < l.val := by
    intro x hgt; by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · have : x.val = 0 := congrArg Fin.val (p.injective (Fin.ext heq.symm)); omega
    · let y : Fin (m + 1) := ⟨m + 1 - (p x).val, by have := (p x).isLt; omega⟩
      have hy_val : (p y).val = (p x).val := by
        rw [hprefix_val (by dsimp [y]; have := (p x).isLt; omega) (by dsimp [y]; omega)]
        dsimp [y]; have := (p x).isLt; omega
      have : y.val = x.val := congrArg Fin.val (p.injective (Fin.ext hy_val))
      dsimp [y] at this; omega
  let f : Fin l.val → Fin l.val := fun t ↦
    let x : Fin (m + 1) := ⟨m - l.val + 1 + t.val, by have := t.isLt; have := l.isLt; omega⟩
    ⟨(p x).val, hsuffix_lt (x := x) (by dsimp [x]; omega)⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have hv : (f t₁).val = (f t₂).val := congrArg Fin.val h; dsimp only [f] at hv
    have hinj := congrArg Fin.val (p.injective (Fin.ext hv))
    exact Fin.ext (by dsimp at hinj; omega)
  let β : Equiv.Perm (Fin l.val) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hβ_apply : ∀ t : Fin l.val,
      (β t).val = (p ⟨m - l.val + 1 + t.val, by have := t.isLt; have := l.isLt; omega⟩).val :=
    fun _ ↦ rfl
  have hβ_mem : β ∈ avoidsPairFinset l.val PatternPerm.perm123 PatternPerm.perm132 := by
    rw [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm123_iff,
      Equiv.Perm.avoidsPattern_perm132_iff]
    refine ⟨fun a b c hab hbc ⟨hab', hbc'⟩ ↦ ?_, fun a b c hab hbc ⟨hac', hcb'⟩ ↦ ?_⟩
    · have hl_lt := l.isLt
      let xa : Fin (m + 1) := ⟨m - l.val + 1 + a.val, by have := a.isLt; omega⟩
      let xb : Fin (m + 1) := ⟨m - l.val + 1 + b.val, by have := b.isLt; omega⟩
      let xc : Fin (m + 1) := ⟨m - l.val + 1 + c.val, by have := c.isLt; omega⟩
      exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 xa xb xc
        (Fin.lt_def.mpr (by dsimp [xa, xb]; have : a.val < b.val := hab; omega))
        (Fin.lt_def.mpr (by dsimp [xb, xc]; have : b.val < c.val := hbc; omega))
        ⟨Fin.lt_def.mpr (by simpa only [hβ_apply] using Fin.lt_def.mp hab'),
         Fin.lt_def.mpr (by simpa only [hβ_apply] using Fin.lt_def.mp hbc')⟩
    · have hl_lt := l.isLt
      let ya : Fin m := ⟨m - l.val + a.val, by have := a.isLt; omega⟩
      let yb : Fin m := ⟨m - l.val + b.val, by have := b.isLt; omega⟩
      let yc : Fin m := ⟨m - l.val + c.val, by have := c.isLt; omega⟩
      refine (Equiv.Perm.avoidsPattern_perm132_iff (posRot p 2)).mp h132
        ya.castSucc yb.castSucc yc.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr
          (Fin.lt_def.mpr (by dsimp [ya, yb]; have : a.val < b.val := hab; omega)))
        (Fin.castSucc_lt_castSucc_iff.mpr
          (Fin.lt_def.mpr (by dsimp [yb, yc]; have : b.val < c.val := hbc; omega))) ?_
      rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_castSucc]
      have hya : ya.succ = ⟨m - l.val + 1 + a.val, by have := a.isLt; omega⟩ :=
        Fin.ext (by dsimp [ya]; omega)
      have hyb : yb.succ = ⟨m - l.val + 1 + b.val, by have := b.isLt; omega⟩ :=
        Fin.ext (by dsimp [yb]; omega)
      have hyc : yc.succ = ⟨m - l.val + 1 + c.val, by have := c.isLt; omega⟩ :=
        Fin.ext (by dsimp [yc]; omega)
      rw [hya, hyb, hyc]
      exact ⟨Fin.lt_def.mpr (by simpa only [hβ_apply] using Fin.lt_def.mp hac'),
             Fin.lt_def.mpr (by simpa only [hβ_apply] using Fin.lt_def.mp hcb')⟩
  refine ⟨⟨β, hβ_mem⟩, ?_⟩
  ext i; rw [val_build123_132]; split_ifs with hi0 hle
  · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq]
  · exact (hprefix_val (Nat.pos_of_ne_zero hi0) hle).symm
  · rw [hβ_apply]
    exact congrArg (fun x ↦ (p x).val) (Fin.ext (by have := i.isLt; dsimp; omega))

private noncomputable def posRot2Chain123And132Equiv (m : ℕ) :
    ((l : Fin (m + 1)) × avoidsPairFinset l.val PatternPerm.perm123 PatternPerm.perm132) ≃
      posRot2ChainFinset (m + 1) PatternPerm.perm123 PatternPerm.perm132 :=
  Equiv.ofBijective
    (fun x ↦ ⟨build123_132 x.1 x.2.1, build123_132_mem x.1 x.2.2⟩)
    ⟨fun x₁ x₂ h ↦ by
      rcases x₁ with ⟨l₁, β₁⟩; rcases x₂ with ⟨l₂, β₂⟩
      have hp : build123_132 l₁ β₁.1 = build123_132 l₂ β₂.1 := congrArg Subtype.val h
      have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ (p 0).val) hp
      simp only [val_build123_132, Fin.val_zero, ↓reduceDIte] at h0
      have hl : l₁ = l₂ := Fin.ext h0; subst hl
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Equiv.ext fun (t : Fin l₁.val) ↦ Fin.ext ?_)))
      have hl_lt := l₁.isLt
      let idx : Fin (m + 1) := ⟨m - l₁.val + 1 + t.val, by have := t.isLt; omega⟩
      have ht := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ (p idx).val) hp
      have hn0 : idx.val ≠ 0 := by dsimp [idx]; omega
      have hnle : ¬ idx.val ≤ m - l₁.val := by dsimp [idx]; omega
      simp only [val_build123_132, hn0, hnle, ↓reduceDIte] at ht
      have hidx : (⟨idx.val - (m - l₁.val + 1), by have := idx.isLt; omega⟩ : Fin l₁.val) = t :=
        Fin.ext (by dsimp [idx]; omega)
      simpa only [hidx] using ht,
     fun y ↦ by
      obtain ⟨β, hβ⟩ := structure_of_mem_perm123_perm132 y.2
      exact ⟨⟨y.1 0, β⟩, Subtype.ext hβ⟩⟩

/-- For `2 ≤ n`, `|S_n^{(2)}(123 : 132)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm123_perm132 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm132).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have heq := Fintype.card_congr (posRot2Chain123And132Equiv m)
  simp only [Fintype.card_sigma, Fintype.card_coe] at heq
  rw [← heq, Nat.add_sub_cancel]
  exact sum_card_eq_two_pow
    (fun k ↦ (avoidsPairFinset k PatternPerm.perm123 PatternPerm.perm132).card)
    (card_avoidsPairFinset_zero _ _)
    (fun k hk ↦ card_avoidsPairFinset_perm123_perm132 hk) m

private def build132_312Fun {m : ℕ} (l : Fin (m + 1)) (α : Equiv.Perm (Fin l.val))
    (i : Fin (m + 1)) : Fin (m + 1) :=
  if hi0 : i.val = 0 then l
  else if hle : i.val ≤ l.val then
    ⟨(α ⟨i.val - 1, by omega⟩).val,
      by have := (α ⟨i.val - 1, by omega⟩).isLt; have := l.isLt; omega⟩
  else i

private lemma val_build132_312Fun {m : ℕ} (l : Fin (m + 1)) (α : Equiv.Perm (Fin l.val))
    (i : Fin (m + 1)) :
    (build132_312Fun l α i).val =
      if hi0 : i.val = 0 then l.val
      else if hle : i.val ≤ l.val then (α ⟨i.val - 1, by omega⟩).val
      else i.val := by
  dsimp only [build132_312Fun]; split_ifs <;> rfl

private noncomputable def build132_312 {m : ℕ} (l : Fin (m + 1)) (α : Equiv.Perm (Fin l.val)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (build132_312Fun l α) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i₁ i₂ h ↦ Fin.ext <| by
        have hv := congrArg Fin.val h
        rw [val_build132_312Fun, val_build132_312Fun] at hv
        by_cases h10 : i₁.val = 0 <;> by_cases h20 : i₂.val = 0
        · omega
        · by_cases h2le : i₂.val ≤ l.val
          · simp only [h10, h20, h2le, ↓reduceDIte] at hv
            have := (α ⟨i₂.val - 1, by omega⟩).isLt; omega
          · simp only [h10, h20, h2le, ↓reduceDIte] at hv; omega
        · by_cases h1le : i₁.val ≤ l.val
          · simp only [h10, h1le, h20, ↓reduceDIte] at hv
            have := (α ⟨i₁.val - 1, by omega⟩).isLt; omega
          · simp only [h10, h1le, h20, ↓reduceDIte] at hv; omega
        · by_cases h1le : i₁.val ≤ l.val <;> by_cases h2le : i₂.val ≤ l.val
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have hinj := congrArg Fin.val (α.injective (Fin.ext hv))
            dsimp only at hinj; omega
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have := (α ⟨i₁.val - 1, by omega⟩).isLt; omega
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv
            have := (α ⟨i₂.val - 1, by omega⟩).isLt; omega
          · simp only [h10, h1le, h20, h2le, ↓reduceDIte] at hv; exact hv,
       rfl⟩

private lemma val_build132_312 {m : ℕ} (l : Fin (m + 1)) (α : Equiv.Perm (Fin l.val))
    (i : Fin (m + 1)) :
    (build132_312 l α i).val =
      if hi0 : i.val = 0 then l.val
      else if hle : i.val ≤ l.val then (α ⟨i.val - 1, by omega⟩).val
      else i.val :=
  val_build132_312Fun l α i

private lemma val_posRot_two_build132_312 {m : ℕ} (l : Fin (m + 1)) (α : Equiv.Perm (Fin l.val))
    (x : Fin (m + 1)) :
    (posRot (build132_312 l α) 2 x).val =
      if h1 : x.val < l.val then (α ⟨x.val, h1⟩).val
      else if x.val < m then x.val + 1
      else l.val := by
  by_cases hxm : x.val < m
  · let j : Fin m := ⟨x.val, hxm⟩
    have hxj : x = j.castSucc := Fin.ext (by simp [j])
    conv_lhs => rw [hxj, posRot_two_castSucc, val_build132_312]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    by_cases hlt : x.val < l.val
    · have hle : j.val + 1 ≤ l.val := by dsimp [j]; omega
      simp only [hle, hlt, ↓reduceDIte]
      exact congrArg Fin.val (congrArg α (Fin.ext (by dsimp [j])))
    · have hnle : ¬ j.val + 1 ≤ l.val := by dsimp [j]; omega
      simp only [hnle, hlt, hxm, ↓reduceDIte, ↓reduceIte]; rfl
  · have hlast : x = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    conv_lhs => rw [hlast, posRot_two_last, val_build132_312]
    have hn1 : ¬ x.val < l.val := by have := l.isLt; omega
    simp [hn1, hxm]

private lemma build132_312_mem {m : ℕ} (l : Fin (m + 1)) {α : Equiv.Perm (Fin l.val)}
    (hα : α ∈ avoidsPairFinset l.val PatternPerm.perm132 PatternPerm.perm312) :
    build132_312 l α ∈ posRot2ChainFinset (m + 1) PatternPerm.perm132 PatternPerm.perm312 := by
  obtain ⟨hα132, hα312⟩ := mem_avoidsPairFinset.mp hα
  rw [mem_posRot2ChainFinset, Equiv.Perm.avoidsPattern_perm132_iff,
    Equiv.Perm.avoidsPattern_perm312_iff]
  refine ⟨fun a b c hab hbc ⟨hac', hcb'⟩ ↦ ?_, fun a b c hab hbc ⟨hbc', hca'⟩ ↦ ?_⟩
  · have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
    rw [Fin.lt_def, val_build132_312, val_build132_312] at hac' hcb'
    by_cases ha0 : a.val = 0
    · have hb0 : b.val ≠ 0 := by omega
      have hc0 : c.val ≠ 0 := by omega
      simp only [ha0, hb0, hc0, ↓reduceDIte] at hac' hcb'
      split_ifs at hac' hcb' with hcle hble
      · have := (α ⟨c.val - 1, by omega⟩).isLt; omega
      · have := (α ⟨c.val - 1, by omega⟩).isLt; omega
      · have := (α ⟨b.val - 1, by omega⟩).isLt; omega
      · omega
    · by_cases hale : a.val ≤ l.val
      · have hb0 : b.val ≠ 0 := by omega
        have hc0 : c.val ≠ 0 := by omega
        simp only [ha0, hb0, hc0, hale, ↓reduceDIte] at hac' hcb'
        by_cases hble : b.val ≤ l.val
        · simp only [hble, ↓reduceDIte] at hcb'
          by_cases hcle : c.val ≤ l.val
          · simp only [hcle, ↓reduceDIte] at hac' hcb'
            exact (Equiv.Perm.avoidsPattern_perm132_iff α).mp hα132
              ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
              ⟨Fin.lt_def.mpr hac', Fin.lt_def.mpr hcb'⟩
          · simp only [hcle, ↓reduceDIte] at hcb'
            have := (α ⟨b.val - 1, by omega⟩).isLt; omega
        · have hcle : ¬ c.val ≤ l.val := by omega
          simp only [hble, hcle, ↓reduceDIte] at hcb'; omega
      · have hb0 : b.val ≠ 0 := by omega
        have hc0 : c.val ≠ 0 := by omega
        have hble : ¬ b.val ≤ l.val := by omega
        have hcle : ¬ c.val ≤ l.val := by omega
        simp only [hb0, hc0, hble, hcle, ↓reduceDIte] at hcb'; omega
  · have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
    have hc_lt := c.isLt
    rw [Fin.lt_def, val_posRot_two_build132_312, val_posRot_two_build132_312] at hbc' hca'
    by_cases ha1 : a.val < l.val
    · simp only [ha1, ↓reduceDIte] at hca'
      have ha_lt := (α ⟨a.val, ha1⟩).isLt
      split_ifs at hca' with hc1 hc2
      · have hb1 : b.val < l.val := by omega
        simp only [hb1, hc1, ↓reduceDIte] at hbc'
        exact (Equiv.Perm.avoidsPattern_perm312_iff α).mp hα312
          ⟨a.val, ha1⟩ ⟨b.val, hb1⟩ ⟨c.val, hc1⟩
          (Fin.lt_def.mpr hab_v) (Fin.lt_def.mpr hbc_v)
          ⟨Fin.lt_def.mpr hbc', Fin.lt_def.mpr hca'⟩
      · omega
      · omega
    · have ha2 : a.val < m := by omega
      have hb1 : ¬ b.val < l.val := by omega
      have hb2 : b.val < m := by omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, ↓reduceIte] at hbc' hca'
      split_ifs at hbc' hca' <;> omega

private lemma structure_of_mem_perm132_perm312 {m : ℕ} {p : Equiv.Perm (Fin (m + 1))}
    (hp : p ∈ posRot2ChainFinset (m + 1) PatternPerm.perm132 PatternPerm.perm312) :
    ∃ α : avoidsPairFinset (p 0).val PatternPerm.perm132 PatternPerm.perm312,
      build132_312 (p 0) α.1 = p := by
  obtain ⟨h132, h312⟩ := mem_posRot2ChainFinset.mp hp
  let l := p 0
  have hl_def : (p 0).val = l.val := rfl
  have hno_gt_lt : ∀ {x y : Fin (m + 1)}, 0 < x.val → x < y → ¬ (p y < l ∧ l < p x) := by
    intro x y hx0 hxy ⟨hyl, hlx⟩
    let x' : Fin m := ⟨x.val - 1, by have := x.isLt; omega⟩
    let y' : Fin m := ⟨y.val - 1, by have := y.isLt; omega⟩
    have hx_eq : x'.succ = x := Fin.ext (by dsimp [x']; omega)
    have hy_eq : y'.succ = y := Fin.ext (by dsimp [y']; omega)
    have hlt' : x'.castSucc < y'.castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp (hx_eq.symm ▸ hy_eq.symm ▸ hxy))
    refine (Equiv.Perm.avoidsPattern_perm312_iff (posRot p 2)).mp h312
      x'.castSucc y'.castSucc (Fin.last m) hlt' (Fin.castSucc_lt_last y') ?_
    rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_last, hx_eq, hy_eq]
    exact ⟨hyl, hlx⟩
  have hprefix_lt : ∀ {x : Fin (m + 1)}, 0 < x.val → x.val ≤ l.val → p x < l := by
    intro x hx0 hxle
    by_contra hnge
    have hl_lt_x : l < p x := lt_of_le_of_ne (not_lt.mp hnge) fun heq ↦
      (Nat.ne_of_gt hx0) (congrArg Fin.val (p.injective heq.symm))
    let f : Fin l.val → Fin (x.val - 1) := fun t ↦
      let y := p.symm ⟨t.val, by have := t.isLt; have := l.isLt; omega⟩
      have hpy : p y < l := by simp [y, Fin.lt_def]
      have hy0 : 0 < y.val := Fin.pos_iff_ne_zero.mpr fun hy ↦ by rw [hy] at hpy; exact hpy.false
      have hyx : y.val < x.val := by
        by_contra hge
        have hlt_xy : x < y := lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hge)) fun h ↦ by
          rw [← h] at hpy; exact hpy.asymm hl_lt_x
        exact hno_gt_lt hx0 hlt_xy ⟨hpy, hl_lt_x⟩
      ⟨y.val - 1, by omega⟩
    have hf : Function.Injective f := fun t₁ t₂ h ↦ by
      have h1 := congrArg Fin.val h; dsimp [f] at h1
      set y₁ := p.symm ⟨t₁.val, by have := t₁.isLt; have := l.isLt; omega⟩
      set y₂ := p.symm ⟨t₂.val, by have := t₂.isLt; have := l.isLt; omega⟩
      have hy₁0 : 0 < y₁.val := Fin.pos_iff_ne_zero.mpr fun hy ↦ by
        have hpy₁ := congrArg (fun z ↦ (p z).val) hy
        simp only [y₁, p.apply_symm_apply] at hpy₁; have := t₁.isLt; omega
      have hy₂0 : 0 < y₂.val := Fin.pos_iff_ne_zero.mpr fun hy ↦ by
        have hpy₂ := congrArg (fun z ↦ (p z).val) hy
        simp only [y₂, p.apply_symm_apply] at hpy₂; have := t₂.isLt; omega
      have hp_eq := congrArg (fun z ↦ (p z).val) (Fin.ext (by omega) : y₁ = y₂)
      simp only [y₁, y₂, p.apply_symm_apply] at hp_eq
      exact Fin.ext hp_eq
    have hcard : l.val ≤ x.val - 1 := by simpa using Fintype.card_le_of_injective f hf
    omega
  let f : Fin l.val → Fin l.val := fun t ↦
    let x : Fin (m + 1) := ⟨t.val + 1, by have := t.isLt; have := l.isLt; omega⟩
    ⟨(p x).val, hprefix_lt (x := x) (by dsimp [x]; omega) (by dsimp [x]; omega)⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have hv : (f t₁).val = (f t₂).val := congrArg Fin.val h; dsimp only [f] at hv
    have hinj := congrArg Fin.val (p.injective (Fin.ext hv))
    exact Fin.ext (by dsimp at hinj; omega)
  let α : Equiv.Perm (Fin l.val) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hα_apply : ∀ t : Fin l.val,
      (α t).val = (p ⟨t.val + 1, by have := t.isLt; have := l.isLt; omega⟩).val := fun _ ↦ rfl
  have hsuffix_gt : ∀ {x : Fin (m + 1)}, l.val < x.val → l < p x := by
    intro x hgt; by_contra hnge
    rcases eq_or_lt_of_le (Fin.le_def.mp (not_lt.mp hnge)) with heq | hlt
    · have : x.val = 0 := congrArg Fin.val (p.injective (Fin.ext heq)); omega
    · let t := α.symm ⟨(p x).val, hlt⟩
      have hval : (p ⟨t.val + 1, by have := t.isLt; have := l.isLt; omega⟩).val = (p x).val := by
        rw [← hα_apply t]; simp [t]
      have hx_eq := congrArg Fin.val (p.injective (Fin.ext hval))
      dsimp at hx_eq; have := t.isLt; omega
  have hsuffix_val : ∀ {x : Fin (m + 1)}, l.val < x.val → p x = x := by
    let g : Fin (m - l.val) → Fin (m - l.val) := fun t ↦
      ⟨(p ⟨l.val + 1 + t.val, by have := t.isLt; omega⟩).val - (l.val + 1),
        by have := t.isLt; have := (p ⟨l.val + 1 + t.val, by omega⟩).isLt; omega⟩
    have hg : StrictMono g := fun a b hab ↦ by
      let xa : Fin (m + 1) := ⟨l.val + 1 + a.val, by have := a.isLt; omega⟩
      let xb : Fin (m + 1) := ⟨l.val + 1 + b.val, by have := b.isLt; omega⟩
      have hxab : xa < xb := Fin.lt_def.mpr (by dsimp [xa, xb]; have : a.val < b.val := hab; omega)
      have hla : l < p xa := hsuffix_gt (by dsimp [xa]; omega)
      have hlb : l < p xb := hsuffix_gt (by dsimp [xb]; omega)
      have hnlt : ¬ p xb < p xa := fun hlt ↦
        (Equiv.Perm.avoidsPattern_perm132_iff p).mp h132 0 xa xb
          (Fin.lt_def.mpr (by dsimp [xa]; omega)) hxab ⟨hlb, hlt⟩
      have hpab : (p xa).val < (p xb).val :=
        lt_of_le_of_ne (Fin.le_def.mp (not_lt.mp hnlt))
          fun heq ↦ hxab.ne (p.injective (Fin.ext heq))
      have hla' : l.val < (p xa).val := hla; have hlb' : l.val < (p xb).val := hlb
      dsimp only [xa, xb] at hpab hla' hlb'
      exact Fin.lt_def.mpr (by dsimp [g]; omega)
    intro x hgt
    let t : Fin (m - l.val) := ⟨x.val - (l.val + 1), by have := x.isLt; omega⟩
    have hxt : (⟨l.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin (m + 1)) = x :=
      Fin.ext (by dsimp [t]; omega)
    have hpx : (p ⟨l.val + 1 + t.val, by have := t.isLt; omega⟩).val = (p x).val :=
      congrArg (fun z ↦ (p z).val) hxt
    have hval := congrArg Fin.val (congrFun hg.eq_id t)
    dsimp only [g] at hval; rw [hpx] at hval
    have hpx_gt : l.val < (p x).val := hsuffix_gt hgt
    dsimp [t] at hval; exact Fin.ext (by omega)
  have hα_mem : α ∈ avoidsPairFinset l.val PatternPerm.perm132 PatternPerm.perm312 := by
    rw [mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm132_iff,
      Equiv.Perm.avoidsPattern_perm312_iff]
    refine ⟨fun a b c hab hbc ⟨hac', hcb'⟩ ↦ ?_, fun a b c hab hbc ⟨hbc', hca'⟩ ↦ ?_⟩
    · have hl_lt := l.isLt
      let xa : Fin (m + 1) := ⟨a.val + 1, by have := a.isLt; omega⟩
      let xb : Fin (m + 1) := ⟨b.val + 1, by have := b.isLt; omega⟩
      let xc : Fin (m + 1) := ⟨c.val + 1, by have := c.isLt; omega⟩
      exact (Equiv.Perm.avoidsPattern_perm132_iff p).mp h132 xa xb xc
        (Fin.lt_def.mpr (Nat.succ_lt_succ hab)) (Fin.lt_def.mpr (Nat.succ_lt_succ hbc))
        ⟨Fin.lt_def.mpr (by simpa only [hα_apply] using Fin.lt_def.mp hac'),
         Fin.lt_def.mpr (by simpa only [hα_apply] using Fin.lt_def.mp hcb')⟩
    · have hl_lt := l.isLt
      let ya : Fin m := ⟨a.val, by have := a.isLt; omega⟩
      let yb : Fin m := ⟨b.val, by have := b.isLt; omega⟩
      let yc : Fin m := ⟨c.val, by have := c.isLt; omega⟩
      refine (Equiv.Perm.avoidsPattern_perm312_iff (posRot p 2)).mp h312
        ya.castSucc yb.castSucc yc.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr hab))
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr hbc)) ?_
      rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_castSucc]
      have hya : ya.succ = ⟨a.val + 1, by have := a.isLt; omega⟩ := Fin.ext (by simp [ya])
      have hyb : yb.succ = ⟨b.val + 1, by have := b.isLt; omega⟩ := Fin.ext (by simp [yb])
      have hyc : yc.succ = ⟨c.val + 1, by have := c.isLt; omega⟩ := Fin.ext (by simp [yc])
      rw [hya, hyb, hyc]
      exact ⟨Fin.lt_def.mpr (by simpa only [hα_apply] using Fin.lt_def.mp hbc'),
             Fin.lt_def.mpr (by simpa only [hα_apply] using Fin.lt_def.mp hca')⟩
  refine ⟨⟨α, hα_mem⟩, ?_⟩
  ext i; rw [val_build132_312]; split_ifs with hi0 hle
  · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq]
  · rw [hα_apply]
    exact congrArg (fun x ↦ (p x).val) (Fin.ext (by dsimp; omega))
  · exact congrArg Fin.val (hsuffix_val (not_le.mp hle)).symm

private noncomputable def posRot2Chain132And312Equiv (m : ℕ) :
    ((l : Fin (m + 1)) × avoidsPairFinset l.val PatternPerm.perm132 PatternPerm.perm312) ≃
      posRot2ChainFinset (m + 1) PatternPerm.perm132 PatternPerm.perm312 :=
  Equiv.ofBijective
    (fun x ↦ ⟨build132_312 x.1 x.2.1, build132_312_mem x.1 x.2.2⟩)
    ⟨fun x₁ x₂ h ↦ by
      rcases x₁ with ⟨l₁, α₁⟩; rcases x₂ with ⟨l₂, α₂⟩
      have hp : build132_312 l₁ α₁.1 = build132_312 l₂ α₂.1 := congrArg Subtype.val h
      have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ (p 0).val) hp
      simp only [val_build132_312, Fin.val_zero, ↓reduceDIte] at h0
      have hl : l₁ = l₂ := Fin.ext h0; subst hl
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Equiv.ext fun (t : Fin l₁.val) ↦ Fin.ext ?_)))
      have hl_lt := l₁.isLt
      let idx : Fin (m + 1) := ⟨t.val + 1, by have := t.isLt; omega⟩
      have ht := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ (p idx).val) hp
      have hn0 : idx.val ≠ 0 := by dsimp [idx]; omega
      have hle : idx.val ≤ l₁.val := by dsimp [idx]; have := t.isLt; omega
      simp only [val_build132_312, hn0, hle, ↓reduceDIte] at ht
      have hidx : (⟨idx.val - 1, by omega⟩ : Fin l₁.val) = t := Fin.ext (by dsimp [idx])
      simpa only [hidx] using ht,
     fun y ↦ by
      obtain ⟨α, hα⟩ := structure_of_mem_perm132_perm312 y.2
      exact ⟨⟨y.1 0, α⟩, Subtype.ext hα⟩⟩

/-- For `2 ≤ n`, `|S_n^{(2)}(132 : 312)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm132_perm312 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm312).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have heq := Fintype.card_congr (posRot2Chain132And312Equiv m)
  simp only [Fintype.card_sigma, Fintype.card_coe] at heq
  rw [← heq, Nat.add_sub_cancel]
  exact sum_card_eq_two_pow
    (fun k ↦ (avoidsPairFinset k PatternPerm.perm132 PatternPerm.perm312).card)
    (card_avoidsPairFinset_zero _ _)
    (fun k hk ↦ card_avoidsPairFinset_perm132_perm312 hk) m

/-- For `2 ≤ n`, `|S_n^{(2)}(321 : 312)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm321_perm312 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm312).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.complement_perm123, ← PatternPerm.complement_perm132,
    card_posRot2ChainFinset_complement, card_posRot2ChainFinset_perm123_perm132 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(231 : 321)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm231_perm321 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm321).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.reverse_perm132, ← PatternPerm.reverse_perm123,
    card_posRot2ChainFinset_reverse, card_posRot2ChainFinset_perm123_perm132 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(213 : 123)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm213_perm123 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm123).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.revComplement_perm132, ← PatternPerm.revComplement_perm123,
    card_posRot2ChainFinset_revComplement, card_posRot2ChainFinset_perm123_perm132 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(312 : 132)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm312_perm132 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm132).card = 2 ^ (n - 1) := by
  have h := card_posRot2ChainFinset_complement n PatternPerm.perm132 PatternPerm.perm312
  rw [PatternPerm.complement_perm132, PatternPerm.complement_perm312] at h
  rw [h, card_posRot2ChainFinset_perm132_perm312 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(213 : 231)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm213_perm231 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm231).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.reverse_perm312, ← PatternPerm.reverse_perm132,
    card_posRot2ChainFinset_reverse, card_posRot2ChainFinset_perm132_perm312 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(231 : 213)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm231_perm213 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm213).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.revComplement_perm312, ← PatternPerm.revComplement_perm132,
    card_posRot2ChainFinset_revComplement, card_posRot2ChainFinset_perm132_perm312 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(123 : 132)| = |S_n(123, 132)|`. -/
theorem card_posRot2ChainFinset_perm123_perm132_eq_avoidsPair {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm132).card =
      (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm132).card := by
  rw [card_posRot2ChainFinset_perm123_perm132 hn,
    card_avoidsPairFinset_perm123_perm132 (by omega)]

/-- For `2 ≤ n`, `|S_n^{(2)}(132 : 312)| = |S_n(132, 312)|`. -/
theorem card_posRot2ChainFinset_perm132_perm312_eq_avoidsPair {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm312).card =
      (avoidsPairFinset n PatternPerm.perm132 PatternPerm.perm312).card := by
  rw [card_posRot2ChainFinset_perm132_perm312 hn,
    card_avoidsPairFinset_perm132_perm312 (by omega)]

/-- The permutation `35421 ∈ S_5`, which lies in `S_5^{(2)}(123 : 132)` (`p = 35421` avoids `123`
and `p^{(2)} = 54213` avoids `132`) while containing `132` (`354`) in `p`. -/
def remark53Perm : Equiv.Perm (Fin 5) :=
  (PatternPerm.ofList [3, 5, 4, 2, 1] (by decide) (by decide) (by decide)).perm

/-- `35421` belongs to `posRot2ChainFinset 5 perm123 perm132`. -/
theorem remark53Perm_mem_posRot2ChainFinset :
    remark53Perm ∈ posRot2ChainFinset 5 PatternPerm.perm123 PatternPerm.perm132 := by
  rw [mem_posRot2ChainFinset]
  decide

/-- `35421` does not belong to `avoidsPairFinset 5 perm123 perm132`. -/
theorem remark53Perm_notMem_avoidsPairFinset :
    remark53Perm ∉ avoidsPairFinset 5 PatternPerm.perm123 PatternPerm.perm132 := by
  rw [mem_avoidsPairFinset]
  decide

/-- Although `posRot2ChainFinset n perm123 perm132` and `avoidsPairFinset n perm123 perm132` have
equal cardinality `2 ^ (n - 1)`, they are distinct finsets at `n = 5`. -/
theorem posRot2ChainFinset_perm123_perm132_ne_avoidsPair :
    posRot2ChainFinset 5 PatternPerm.perm123 PatternPerm.perm132 ≠
      avoidsPairFinset 5 PatternPerm.perm123 PatternPerm.perm132 := fun h ↦
  remark53Perm_notMem_avoidsPairFinset (h ▸ remark53Perm_mem_posRot2ChainFinset)

end ExponentialBlock2Chains

/-! ### 4. First-entry branching 2-chains `(132 : 231)` and `(213 : 312)` -/

section FirstEntryBranching2Chains

private def boolBranch2ChainEquiv {m : ℕ} {q₁ q₂ : PatternPerm}
    (vTrue vFalse : Fin (m + 2)) (hne : vTrue ≠ vFalse)
    (hmem : ∀ (v : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 1))),
      consPerm v σ ∈ posRot2ChainFinset (m + 2) q₁ q₂ ↔
        σ ∈ avoidsPairFinset (m + 1) q₁ q₂ ∧ (v = vTrue ∨ v = vFalse)) :
    Bool × avoidsPairFinset (m + 1) q₁ q₂ ≃ posRot2ChainFinset (m + 2) q₁ q₂ where
  toFun bs :=
    let v := if bs.1 then vTrue else vFalse
    ⟨consPerm v bs.2.1,
      (hmem v bs.2.1).mpr ⟨bs.2.2, by by_cases hb : bs.1 <;> simp [v, hb]⟩⟩
  invFun p :=
    let σ := tailPerm p.1
    have hp' : consPerm (p.1 0) σ ∈ posRot2ChainFinset (m + 2) q₁ q₂ := by
      simpa only [σ, consPerm_tailPerm] using p.2
    (decide (p.1 0 = vTrue), ⟨σ, ((hmem (p.1 0) σ).mp hp').1⟩)
  left_inv bs := by
    rcases bs with ⟨b, σ⟩
    refine Prod.ext ?_ (Subtype.ext (tailPerm_consPerm _ σ.1))
    cases b
    · simp [hne.symm]
    · simp
  right_inv p := Subtype.ext <| by
    let σ := tailPerm p.1
    have hp' : consPerm (p.1 0) σ ∈ posRot2ChainFinset (m + 2) q₁ q₂ := by
      simpa only [σ, consPerm_tailPerm] using p.2
    dsimp only
    rcases ((hmem (p.1 0) σ).mp hp').2 with hT | hF
    · simp only [hT, decide_true, ↓reduceIte]
      rw [← hT]
      exact consPerm_tailPerm p.1
    · have hne' : p.1 0 ≠ vTrue := hF ▸ hne.symm
      simp only [decide_eq_true_eq, hne', ↓reduceIte]
      rw [← hF]
      exact consPerm_tailPerm p.1

private lemma consPerm_mem_posRot2Chain_perm132_perm231_iff {m : ℕ} (v : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 1))) :
    consPerm v σ ∈ posRot2ChainFinset (m + 2) PatternPerm.perm132 PatternPerm.perm231 ↔
      σ ∈ avoidsPairFinset (m + 1) PatternPerm.perm132 PatternPerm.perm231 ∧
        (v = ⟨m, by omega⟩ ∨ v = Fin.last (m + 1)) := by
  rw [mem_posRot2ChainFinset, mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm132_iff,
    Equiv.Perm.avoidsPattern_perm231_iff, Equiv.Perm.avoidsPattern_perm132_iff,
    Equiv.Perm.avoidsPattern_perm231_iff]
  have h1 := forall_triple_consPerm v σ (fun a b c ↦ a < c ∧ c < b) (by simp)
  have h2 := forall_triple_posRot_two_consPerm v σ (fun a b c ↦ c < a ∧ a < b) (by simp)
  rw [h1, h2]
  constructor
  · rintro ⟨⟨h132, hv1⟩, ⟨h231, hv2⟩⟩
    refine ⟨⟨h132, h231⟩, ?_⟩
    by_cases hvm : m ≤ v.val
    · have hv_lt := v.isLt
      rcases (show v.val = m ∨ v.val = m + 1 by omega) with h0 | h1'
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1')
    · have hv_le : v.val + 1 ≤ m := by omega
      let y₁ : Fin (m + 1) := ⟨m - 1, by omega⟩
      let y₂ : Fin (m + 1) := ⟨m, by omega⟩
      let a := σ.symm y₁
      let b := σ.symm y₂
      have hab_ne : a ≠ b := fun h ↦ by
        have hy := congrArg (fun x ↦ (σ x).val) h
        simp only [a, b, σ.apply_symm_apply, y₁, y₂] at hy
        omega
      have hva : v < v.succAbove (σ a) := by
        rw [self_lt_succAbove_iff]
        simp only [a, σ.apply_symm_apply, y₁]
        omega
      have hab_val : v.succAbove (σ a) < v.succAbove (σ b) := by
        rw [(Fin.strictMono_succAbove v).lt_iff_lt]
        simp only [a, b, σ.apply_symm_apply, Fin.lt_def, y₁, y₂]
        omega
      rcases lt_or_gt_of_ne hab_ne with hab | hba
      · exact absurd ⟨hva, hab_val⟩ (hv2 a b hab)
      · exact absurd ⟨hva, hab_val⟩ (hv1 b a hba)
  · rintro ⟨⟨h132, h231⟩, rfl | rfl⟩
    · refine ⟨⟨h132, fun j k _ ⟨hvk, hkj⟩ ↦ ?_⟩, ⟨h231, fun i j _ ⟨hvi, hij'⟩ ↦ ?_⟩⟩
      · rw [self_lt_succAbove_iff] at hvk
        rw [(Fin.strictMono_succAbove _).lt_iff_lt, Fin.lt_def] at hkj
        have := (σ j).isLt
        dsimp at hvk
        omega
      · rw [self_lt_succAbove_iff] at hvi
        rw [(Fin.strictMono_succAbove _).lt_iff_lt, Fin.lt_def] at hij'
        have := (σ j).isLt
        dsimp at hvi
        omega
    · refine ⟨⟨h132, fun _ _ _ ⟨h, _⟩ ↦ (Fin.le_last _).not_gt h⟩,
        ⟨h231, fun _ _ _ ⟨h, _⟩ ↦ (Fin.le_last _).not_gt h⟩⟩

/-- For `2 ≤ n`, `|S_n^{(2)}(132 : 231)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm132_perm231 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm231).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have heq := Fintype.card_congr
    (boolBranch2ChainEquiv ⟨m, by omega⟩ (Fin.last (m + 1))
      (fun h ↦ by have := congrArg Fin.val h; simp at this)
      consPerm_mem_posRot2Chain_perm132_perm231_iff)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at heq
  rw [← heq, card_avoidsPairFinset_perm132_perm231 (by omega : 1 ≤ m + 1)]
  change 2 * 2 ^ m = 2 ^ (m + 1)
  rw [pow_succ']

private lemma consPerm_mem_posRot2Chain_perm213_perm312_iff {m : ℕ} (v : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 1))) :
    consPerm v σ ∈ posRot2ChainFinset (m + 2) PatternPerm.perm213 PatternPerm.perm312 ↔
      σ ∈ avoidsPairFinset (m + 1) PatternPerm.perm213 PatternPerm.perm312 ∧
        (v = 0 ∨ v = Fin.last (m + 1)) := by
  rw [mem_posRot2ChainFinset, mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm213_iff,
    Equiv.Perm.avoidsPattern_perm312_iff, Equiv.Perm.avoidsPattern_perm213_iff,
    Equiv.Perm.avoidsPattern_perm312_iff]
  have h1 := forall_triple_consPerm v σ (fun a b c ↦ b < a ∧ a < c) (by simp)
  have h2 := forall_triple_posRot_two_consPerm v σ (fun a b c ↦ b < c ∧ c < a) (by simp)
  rw [h1, h2]
  constructor
  · rintro ⟨⟨h213, hv1⟩, ⟨h312, hv2⟩⟩
    refine ⟨⟨h213, h312⟩, ?_⟩
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    · by_cases hvl : v = Fin.last (m + 1)
      · exact Or.inr hvl
      · have hv_pos : 0 < v.val := Fin.pos_iff_ne_zero.mpr hv0
        have hv_lt : v.val ≤ m := by
          have := v.isLt; have := Fin.val_ne_of_ne hvl; rw [Fin.val_last] at this; omega
        let a := σ.symm 0
        let b := σ.symm (Fin.last m)
        have hab_ne : a ≠ b := fun h ↦ by
          have hy := congrArg (fun x ↦ (σ x).val) h
          simp only [a, b, σ.apply_symm_apply, Fin.val_zero, Fin.val_last] at hy
          omega
        have ha_lt : v.succAbove (σ a) < v := by
          rw [succAbove_lt_self_iff]
          simp [a, hv_pos]
        have hb_gt : v < v.succAbove (σ b) := by
          rw [self_lt_succAbove_iff]
          simp [b, hv_lt]
        rcases lt_or_gt_of_ne hab_ne with hab | hba
        · exact absurd ⟨ha_lt, hb_gt⟩ (hv1 a b hab)
        · exact absurd ⟨ha_lt, hb_gt⟩ (hv2 b a hba)
  · rintro ⟨⟨h213, h312⟩, rfl | rfl⟩
    · refine ⟨⟨h213, fun _ _ _ ⟨h, _⟩ ↦ (Fin.zero_le _).not_gt h⟩,
        ⟨h312, fun _ _ _ ⟨h, _⟩ ↦ (Fin.zero_le _).not_gt h⟩⟩
    · refine ⟨⟨h213, fun _ _ _ ⟨_, h⟩ ↦ (Fin.le_last _).not_gt h⟩,
        ⟨h312, fun _ _ _ ⟨_, h⟩ ↦ (Fin.le_last _).not_gt h⟩⟩

/-- For `2 ≤ n`, `|S_n^{(2)}(213 : 312)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm213_perm312 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm312).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have heq := Fintype.card_congr
    (boolBranch2ChainEquiv 0 (Fin.last (m + 1))
      (fun h ↦ by have := congrArg Fin.val h; simp at this)
      consPerm_mem_posRot2Chain_perm213_perm312_iff)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at heq
  rw [← heq, card_avoidsPairFinset_comm,
    card_avoidsPairFinset_perm312_perm213 (by omega : 1 ≤ m + 1)]
  change 2 * 2 ^ m = 2 ^ (m + 1)
  rw [pow_succ']

/-- For `2 ≤ n`, `|S_n^{(2)}(312 : 213)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm312_perm213 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm213).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.complement_perm132, ← PatternPerm.complement_perm231,
    card_posRot2ChainFinset_complement, card_posRot2ChainFinset_perm132_perm231 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(231 : 132)| = 2 ^ (n - 1)`. -/
theorem card_posRot2ChainFinset_perm231_perm132 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm132).card = 2 ^ (n - 1) := by
  rw [← PatternPerm.complement_perm213, ← PatternPerm.complement_perm312,
    card_posRot2ChainFinset_complement, card_posRot2ChainFinset_perm213_perm312 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(213 : 312)| = |S_n^{(2)}(231 : 321)|` (both equal `2 ^ (n - 1)`). -/
theorem card_posRot2ChainFinset_perm213_perm312_eq_perm231_perm321 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm312).card =
      (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm321).card := by
  rw [card_posRot2ChainFinset_perm213_perm312 hn, card_posRot2ChainFinset_perm231_perm321 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(132 : 231)| = |S_n(132, 231)|`. -/
theorem card_posRot2ChainFinset_perm132_perm231_eq_avoidsPair {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm231).card =
      (avoidsPairFinset n PatternPerm.perm132 PatternPerm.perm231).card := by
  rw [card_posRot2ChainFinset_perm132_perm231 hn,
    card_avoidsPairFinset_perm132_perm231 (by omega)]

/-- For `2 ≤ n`, `|S_n^{(2)}(213 : 312)| = |S_n(213, 312)|`. -/
theorem card_posRot2ChainFinset_perm213_perm312_eq_avoidsPair {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm312).card =
      (avoidsPairFinset n PatternPerm.perm213 PatternPerm.perm312).card := by
  rw [card_posRot2ChainFinset_perm213_perm312 hn, card_avoidsPairFinset_comm,
    card_avoidsPairFinset_perm312_perm213 (by omega)]

end FirstEntryBranching2Chains

/-! ### 5. Quadratic 2-chain `(123 : 312)` and its four-element dihedral orbit -/

section Quadratic2Chain

private lemma splitDecrPerm_succ_eq_posRot_revPerm {m : ℕ} (r : Fin (m + 1)) :
    splitDecrPerm r.succ =
      posRot (Fin.revPerm : Equiv.Perm (Fin (m + 2))) (m + 2 - r.val) := by
  have hr_lt := r.isLt
  have hrs : r.succ.val = r.val + 1 := Fin.val_succ r
  ext i
  have hi_lt := i.isLt
  by_cases hlt : i.val < r.succ.val
  · rw [val_splitDecrPerm_lt r.succ hlt,
      posRot_apply_of_lt Fin.revPerm (by omega)]
    change r.succ.val - 1 - i.val = (Fin.rev ⟨i.val + (m + 2 - r.val - 1), _⟩).val
    rw [Fin.val_rev]
    dsimp only
    omega
  · have hge : r.succ.val ≤ i.val := not_lt.mp hlt
    rw [val_splitDecrPerm_ge r.succ hge,
      posRot_apply_of_ge Fin.revPerm (by omega : m + 2 - r.val ≤ m + 2) (by omega)]
    change m + 1 + r.succ.val - i.val =
      (Fin.rev ⟨i.val - (m + 2 - (m + 2 - r.val - 1)), _⟩).val
    rw [Fin.val_rev]
    dsimp only
    omega

private lemma splitDecrPerm_succ_mem_posRot2Chain_perm123_perm312 {m : ℕ} (r : Fin (m + 1)) :
    splitDecrPerm r.succ ∈
      posRot2ChainFinset (m + 2) PatternPerm.perm123 PatternPerm.perm312 := by
  have hr_lt := r.isLt
  rw [mem_posRot2ChainFinset, splitDecrPerm_succ_eq_posRot_revPerm r,
    posRot_add_shift Fin.revPerm (by omega) (by omega)]
  exact ⟨posRot_revPerm_avoidsPattern_perm123 _ _, posRot_revPerm_avoidsPattern_perm312 _ _⟩

private lemma consPerm_last_mem_posRot2Chain_perm123_perm312_iff {m : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) :
    consPerm (Fin.last (m + 1)) σ ∈
        posRot2ChainFinset (m + 2) PatternPerm.perm123 PatternPerm.perm312 ↔
      σ ∈ avoidsPairFinset (m + 1) PatternPerm.perm123 PatternPerm.perm312 := by
  rw [mem_posRot2ChainFinset, mem_avoidsPairFinset, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm312_iff, Equiv.Perm.avoidsPattern_perm123_iff,
    Equiv.Perm.avoidsPattern_perm312_iff]
  have h1 := forall_triple_consPerm (Fin.last (m + 1)) σ (fun a b c ↦ a < b ∧ b < c) (by simp)
  have h2 := forall_triple_posRot_two_consPerm (Fin.last (m + 1)) σ
    (fun a b c ↦ b < c ∧ c < a) (by simp)
  rw [h1, h2]
  exact ⟨fun ⟨⟨h123, _⟩, ⟨h312, _⟩⟩ ↦ ⟨h123, h312⟩, fun ⟨h123, h312⟩ ↦
    ⟨⟨h123, fun _ _ _ ⟨h, _⟩ ↦ (Fin.le_last _).not_gt h⟩,
     ⟨h312, fun _ _ _ ⟨_, h⟩ ↦ (Fin.le_last _).not_gt h⟩⟩⟩

private lemma avoidsPair_perm123_perm231_of_posRot2Chain_perm123_perm312 {m : ℕ}
    {p : Equiv.Perm (Fin (m + 2))}
    (hp : p ∈ posRot2ChainFinset (m + 2) PatternPerm.perm123 PatternPerm.perm312)
    (hp0 : p 0 < Fin.last (m + 1)) :
    p ∈ avoidsPairFinset (m + 2) PatternPerm.perm123 PatternPerm.perm231 := by
  obtain ⟨h123, h312⟩ := mem_posRot2ChainFinset.mp hp
  have hno_gt_lt : ∀ {a b : Fin (m + 2)}, 0 < a → a < b → ¬ (p b < p 0 ∧ p 0 < p a) := by
    intro a b ha0 hab ⟨hbp0, hp0a⟩
    let a' : Fin (m + 1) := a.pred ha0.ne'
    let b' : Fin (m + 1) := b.pred (ha0.trans hab).ne'
    have ha_eq : a'.succ = a := Fin.succ_pred a ha0.ne'
    have hb_eq : b'.succ = b := Fin.succ_pred b (ha0.trans hab).ne'
    have hab' : a'.castSucc < b'.castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp (ha_eq.symm ▸ hb_eq.symm ▸ hab))
    refine (Equiv.Perm.avoidsPattern_perm312_iff (posRot p 2)).mp h312
      a'.castSucc b'.castSucc (Fin.last (m + 1)) hab' (Fin.castSucc_lt_last b') ?_
    rw [posRot_two_castSucc, posRot_two_castSucc, posRot_two_last, ha_eq, hb_eq]
    exact ⟨hbp0, hp0a⟩
  refine mem_avoidsPairFinset.mpr ⟨h123, (Equiv.Perm.avoidsPattern_perm231_iff p).mpr ?_⟩
  intro i j k hij hjk ⟨hpki, hpij⟩
  rcases lt_trichotomy (p 0) (p i) with hp0i | hp0_eq | hip0
  · have hi0 : 0 < i := Fin.pos_iff_ne_zero.mpr fun hi ↦ by rw [hi] at hp0i; exact hp0i.false
    exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 0 i j hi0 hij ⟨hp0i, hpij⟩
  · have hi0 : i = 0 := p.injective hp0_eq.symm
    subst hi0
    exact hno_gt_lt hij hjk ⟨hpki, hpij⟩
  · rcases lt_or_ge (p 0) (p j) with hp0j | hpjp0
    · exact hno_gt_lt ((Fin.zero_le i).trans_lt hij) hjk ⟨hpki.trans hip0, hp0j⟩
    · have hj0 : j ≠ 0 := ((Fin.zero_le i).trans_lt hij).ne'
      have hpj_lt : p j < p 0 := lt_of_le_of_ne hpjp0 fun h ↦ hj0 (p.injective h)
      let t := p.symm (Fin.last (m + 1))
      have hpt : p t = Fin.last (m + 1) := p.apply_symm_apply _
      have ht0 : 0 < t := Fin.pos_iff_ne_zero.mpr fun ht ↦ by
        rw [ht] at hpt; exact (hpt ▸ hp0).false
      have hpkt : p k < p t := hpt.symm ▸ (hpki.trans (hip0.trans hp0))
      have hkt : k < t := by
        rcases lt_trichotomy t k with htk | rfl | hkt
        · exact absurd ⟨hpki.trans hip0, hpt.symm ▸ hp0⟩ (hno_gt_lt ht0 htk)
        · exact absurd rfl hpkt.ne
        · exact hkt
      exact (Equiv.Perm.avoidsPattern_perm123_iff p).mp h123 i j t hij (hjk.trans hkt)
        ⟨hpij, hpt.symm ▸ (hpj_lt.trans hp0)⟩

private def posRot2Chain123And312DecompEquiv (m : ℕ) :
    avoidsPairFinset (m + 1) PatternPerm.perm123 PatternPerm.perm312 ⊕ Fin (m + 1) ≃
      posRot2ChainFinset (m + 2) PatternPerm.perm123 PatternPerm.perm312 where
  toFun := Sum.elim
    (fun σ ↦ ⟨consPerm (Fin.last (m + 1)) σ.1,
      (consPerm_last_mem_posRot2Chain_perm123_perm312_iff σ.1).mpr σ.2⟩)
    (fun r ↦ ⟨splitDecrPerm r.succ, splitDecrPerm_succ_mem_posRot2Chain_perm123_perm312 r⟩)
  invFun p :=
    if hr : p.1.symm (Fin.last (m + 1)) = 0 then
      Sum.inl ⟨tailPerm p.1, (consPerm_last_mem_posRot2Chain_perm123_perm312_iff
        (tailPerm p.1)).mp <| by
          have hp0 : p.1 0 = Fin.last (m + 1) := by simpa using (congrArg p.1 hr).symm
          rw [← hp0, consPerm_tailPerm]
          exact p.2⟩
    else
      Sum.inr ((p.1.symm (Fin.last (m + 1))).pred hr)
  left_inv
    | Sum.inl σ => by
      have hsymm : (consPerm (Fin.last (m + 1)) σ.1).symm (Fin.last (m + 1)) = 0 :=
        (consPerm (Fin.last (m + 1)) σ.1).injective (by simp)
      simp [hsymm]
    | Sum.inr r => by simp [Fin.succ_ne_zero]
  right_inv p := Subtype.ext <| by
    by_cases hr : p.1.symm (Fin.last (m + 1)) = 0
    · have hp0 : p.1 0 = Fin.last (m + 1) := by simpa using (congrArg p.1 hr).symm
      simp only [hr, ↓reduceDIte, Sum.elim_inl]
      rw [← hp0, consPerm_tailPerm]
    · have hp0_ne : p.1 0 ≠ Fin.last (m + 1) := fun h ↦
        hr ((p.1.symm_apply_apply 0).symm.trans (congrArg p.1.symm h)).symm
      have hp0_lt : p.1 0 < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last _) hp0_ne
      have hpos : 0 < (p.1.symm (Fin.last (m + 1))).val := Fin.pos_iff_ne_zero.mpr hr
      have hav := avoidsPair_perm123_perm231_of_posRot2Chain_perm123_perm312 p.2 hp0_lt
      simp only [hr, ↓reduceDIte, Sum.elim_inr, Fin.succ_pred]
      exact (eq_splitDecrPerm_of_avoidsPair_perm123_perm231 hav hpos).symm

/-- For `2 ≤ n`, `|S_n^{(2)}(123 : 312)| = Nat.choose n 2 + 1`. -/
theorem card_posRot2ChainFinset_perm123_perm312 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm312).card =
      Nat.choose n 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have heq := Fintype.card_congr (posRot2Chain123And312DecompEquiv m)
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at heq
  have hch : Nat.choose (m + 2) 2 = Nat.choose (m + 1) 1 + Nat.choose (m + 1) 2 :=
    Nat.choose_succ_succ (m + 1) 1
  rw [← heq, card_avoidsPairFinset_perm123_perm312 (by omega : 1 ≤ m + 1), hch,
    Nat.choose_one_right]
  omega

/-- For `2 ≤ n`, `|S_n^{(2)}(321 : 132)| = Nat.choose n 2 + 1`. -/
theorem card_posRot2ChainFinset_perm321_perm132 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm132).card =
      Nat.choose n 2 + 1 := by
  rw [← PatternPerm.complement_perm123, ← PatternPerm.complement_perm312,
    card_posRot2ChainFinset_complement, card_posRot2ChainFinset_perm123_perm312 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(213 : 321)| = Nat.choose n 2 + 1`. -/
theorem card_posRot2ChainFinset_perm213_perm321 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm321).card =
      Nat.choose n 2 + 1 := by
  rw [← PatternPerm.reverse_perm312, ← PatternPerm.reverse_perm123,
    card_posRot2ChainFinset_reverse, card_posRot2ChainFinset_perm123_perm312 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(231 : 123)| = Nat.choose n 2 + 1`. -/
theorem card_posRot2ChainFinset_perm231_perm123 {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm123).card =
      Nat.choose n 2 + 1 := by
  rw [← PatternPerm.revComplement_perm312, ← PatternPerm.revComplement_perm123,
    card_posRot2ChainFinset_revComplement, card_posRot2ChainFinset_perm123_perm312 hn]

/-- For `2 ≤ n`, `|S_n^{(2)}(123 : 312)| = |S_n(123, 312)|`. -/
theorem card_posRot2ChainFinset_perm123_perm312_eq_avoidsPair {n : ℕ} (hn : 2 ≤ n) :
    (posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm312).card =
      (avoidsPairFinset n PatternPerm.perm123 PatternPerm.perm312).card := by
  rw [card_posRot2ChainFinset_perm123_perm312 hn,
    card_avoidsPairFinset_perm123_perm312 (by omega)]

end Quadratic2Chain

end Papers.arxiv_2607_20750

end
