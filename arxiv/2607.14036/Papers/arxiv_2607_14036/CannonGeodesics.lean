module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucía Asencio-Martín and Paloma López-Larios,
"Groups with finitely many shortlex cones", arXiv:2607.14036 (v1),
https://arxiv.org/abs/2607.14036. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2607_14036.CannonGroup
public import Papers.arxiv_2607_14036.WordFellowTravel

/-!
# Word Length, Geodesic Classification, Regularity, and Non-FFTP for Cannon's Group

This module formalizes the word-length formula, Elder's geodesic classification and regularity,
and the failure of FFTP on Cannon's group from Sections 1 and 4
(`sec_intro.tex`, lines 18–20, and
`sec_fftp_vs_slfftp.tex`, lines 6–10) of Lucía Asencio-Martín and
Paloma López-Larios, *Groups with finitely many shortlex cones* (`arXiv:2607.14036v1`):

- **Parity and coordinate lower bounds**: `CannonGroup.cannonTopLayer_wordEval`,
  `CannonGroup.countGenT_mod_two_eq_of_wordEval_eq`,
  `CannonGroup.natAbs_cannonCoords_add_countGenT_le_length`, and
  `CannonGroup.length_mod_two_eq_of_wordEval_eq`.
- **Exact word length and geodesic structure**: `CannonGroup.wordLength_cannonGenSet_eq`,
  `CannonGroup.dist_ge_of_cannonCoords`, unique geodesics
  `CannonGroup.eq_genAPow_of_geodesic_bottom_y_zero` ($a^x$) and
  `CannonGroup.eq_genAPow_append_genT_of_geodesic_top` ($a^x t a^y$), bottom-layer geodesic
  classification `CannonGroup.exists_genAPow_of_geodesic_bottom_y_ne_zero`, four-block decomposition
  `CannonGroup.exists_genAPow_of_countGenT_eq_three`, Elder's full geodesic language
  characterization `CannonGroup.mem_cannonGeodesicLanguage_iff`, and regularity
  `CannonGroup.isRegular_cannonGeodesicLanguage`.
- **Failure of FFTP**: Cayley walks `CannonGroup.cannonWalkFrom`, `CannonGroup.cannonWordOfWalk`,
  twisted-word separation lower bound `CannonGroup.min_le_wordLength_cannonTwistedWord_prefix`, and
  `CannonGroup.not_hasFFTP_cannonGenSet`.

## Main declarations

- `CannonGroup.isGenT`, `CannonGroup.countGenT`,
  `CannonGroup.wordEval_eq_cannonA_zpow_of_countGenT_eq_zero`,
  `CannonGroup.eq_genAPow_of_countGenT_eq_zero`, `CannonGroup.cannonTopLayer_wordEval`,
  `CannonGroup.countGenT_mod_two_eq_of_wordEval_eq`,
  `CannonGroup.natAbs_cannonCoords_add_countGenT_le_length`,
  `CannonGroup.length_mod_two_eq_of_wordEval_eq`.
- `CannonGroup.wordLength_cannonGenSet_eq`, `CannonGroup.dist_ge_of_cannonCoords`,
  `CannonGroup.eq_genAPow_of_geodesic_bottom_y_zero`,
  `CannonGroup.eq_genAPow_append_genT_of_geodesic_top`,
  `CannonGroup.exists_genAPow_of_geodesic_bottom_y_ne_zero`,
  `CannonGroup.exists_genAPow_of_countGenT_eq_three`,
  `CannonGroup.cannonGeodesicLanguage`, `CannonGroup.mem_cannonGeodesicLanguage_iff`,
  `CannonGroup.isRegular_cannonGeodesicLanguage`.
- `CannonGroup.cannonWalkFrom`, `CannonGroup.cannonWordOfWalk`,
  `CannonGroup.min_le_wordLength_cannonTwistedWord_prefix`,
  `CannonGroup.not_hasFFTP_cannonGenSet`.

## Source correspondence

Corresponds to Section 1 (`sec_intro.tex`, lines 18–20) and
Section 4 (`sec_fftp_vs_slfftp.tex`, lines 6–10 and 31–38):
- Word length, geodesic classification, uniqueness of $a^x$ and $a^x t a^y$, regularity of
  geodesics, and failure of FFTP (`sec_intro.tex:18-20`, `sec_fftp_vs_slfftp.tex:8-10`):
  `CannonGroup.wordLength_cannonGenSet_eq`, `CannonGroup.mem_cannonGeodesicLanguage_iff`,
  `CannonGroup.isRegular_cannonGeodesicLanguage`, `CannonGroup.not_hasFFTP_cannonGenSet`.
- Preservation of `#_t` parity and coordinate lower bound (`sec_fftp_vs_slfftp.tex:31-38`):
  `CannonGroup.countGenT_mod_two_eq_of_wordEval_eq`,
  `CannonGroup.natAbs_cannonCoords_add_countGenT_le_length`,
  `CannonGroup.exists_genAPow_of_countGenT_eq_three`.
-/

@[expose] public section

namespace Papers.arxiv_2607_14036

open scoped Computability Pointwise

namespace CannonGroup

/-! ### 1. Counting `genT`, Parity Invariants, and Word-Length Formula -/

/-- Boolean predicate testing whether a symmetric generator letter equals `genT`. -/
def isGenT (s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)) : Bool := cannonTopLayer (s : CannonGroup)

lemma isGenT_def (s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    isGenT s = cannonTopLayer (s : CannonGroup) := rfl

@[simp, grind =] lemma isGenT_genA : isGenT genA = false := by simp [isGenT_def]
@[simp, grind =] lemma isGenT_genAInv : isGenT genAInv = false := by simp [isGenT_def]
@[simp, grind =] lemma isGenT_genT : isGenT genT = true := by simp [isGenT_def]

lemma isGenT_eq_true_iff {s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    isGenT s = true ↔ s = genT := by
  rcases cannonSymmGen_cases s with rfl | rfl | rfl <;> simp [genA_ne_genT, genAInv_ne_genT]

lemma isGenT_eq_false_iff {s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    isGenT s = false ↔ s = genA ∨ s = genAInv := by
  rcases cannonSymmGen_cases s with rfl | rfl | rfl <;>
    simp [genA_ne_genT.symm, genAInv_ne_genT.symm]

/-- Number $\#_t(w)$ of occurrences of the generator `genT` in a word `w`. -/
def countGenT (w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) : ℕ := w.countP isGenT

lemma countGenT_def (w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    countGenT w = w.countP isGenT := rfl

@[simp, grind =] lemma countGenT_nil : countGenT [] = 0 := rfl

@[simp] lemma countGenT_cons (s : ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    (w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    countGenT (s :: w) = countGenT w + if isGenT s then 1 else 0 := by
  simp [countGenT_def, List.countP_cons]

@[simp] lemma countGenT_append (u v : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    countGenT (u ++ v) = countGenT u + countGenT v := by
  simp [countGenT_def, List.countP_append]

@[simp] lemma countGenT_replicate_genA (n : ℕ) : countGenT (List.replicate n genA) = 0 := by
  simp [countGenT_def]

@[simp] lemma countGenT_replicate_genAInv (n : ℕ) : countGenT (List.replicate n genAInv) = 0 := by
  simp [countGenT_def]

@[simp] lemma countGenT_genAPow (z : ℤ) : countGenT (genAPow z) = 0 := by
  rw [genAPow_def]; split_ifs <;> simp

@[simp] lemma countGenT_take_genAPow (z : ℤ) (i : ℕ) : countGenT ((genAPow z).take i) = 0 := by
  rw [genAPow_def]; split_ifs <;> simp [List.take_replicate]

/-- Every `genT`-free word evaluates to `cannonA ^ x` with `|x| ≤ w.length`. -/
theorem wordEval_eq_cannonA_zpow_of_countGenT_eq_zero
    {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} (hw : countGenT w = 0) :
    wordEval w = cannonA ^ cannonX (wordEval w) ∧ (cannonX (wordEval w)).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | cons s ws ih =>
    rw [countGenT_cons] at hw
    have hws : countGenT ws = 0 := by omega
    have hs : isGenT s = false := by cases h : isGenT s <;> simp_all
    obtain ⟨heval, hlen⟩ := ih hws
    rcases isGenT_eq_false_iff.mp hs with rfl | rfl
    · rw [wordEval_cons, val_genA, heval, mul_cannonA_zpow, cannonX_cannonA_zpow, List.length_cons]
      exact ⟨rfl, by omega⟩
    · rw [wordEval_cons, val_genAInv, heval, mul_cannonA_inv_zpow, cannonX_cannonA_zpow,
        List.length_cons]
      exact ⟨rfl, by omega⟩

/-- A `genT`-free word whose length is at most `|cannonX (wordEval w)|` equals
`genAPow (cannonX (wordEval w))`. -/
theorem eq_genAPow_of_countGenT_eq_zero {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hw : countGenT w = 0) (hlen : w.length ≤ (cannonX (wordEval w)).natAbs) :
    w = genAPow (cannonX (wordEval w)) := by
  induction w with
  | nil => simp
  | cons s ws ih =>
    rw [countGenT_cons] at hw
    have hws : countGenT ws = 0 := by omega
    have hs : isGenT s = false := by cases h : isGenT s <;> simp_all
    obtain ⟨heval, hbound⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hws
    set x := cannonX (wordEval ws)
    rw [List.length_cons] at hlen
    rcases isGenT_eq_false_iff.mp hs with rfl | rfl
    · rw [wordEval_cons, val_genA, heval, mul_cannonA_zpow, cannonX_cannonA_zpow] at hlen ⊢
      have hx_nonneg : 0 ≤ x := by omega
      have hih : ws = genAPow x := ih hws (by omega)
      conv_lhs => rw [hih]
      rw [genAPow_def, genAPow_def]; split_ifs <;> try omega
      rw [show (1 + x).natAbs = x.natAbs + 1 by omega, List.replicate_succ]
    · rw [wordEval_cons, val_genAInv, heval, mul_cannonA_inv_zpow, cannonX_cannonA_zpow] at hlen ⊢
      have hx_nonpos : x ≤ 0 := by omega
      have hih : ws = genAPow x := ih hws (by omega)
      conv_lhs => rw [hih]
      have hrep : genAPow x = List.replicate x.natAbs genAInv := by
        rw [genAPow_def]; split_ifs with h0
        · simp [show x = 0 by omega]
        · rfl
      rw [hrep, genAPow_def]; split_ifs <;> try omega
      rw [show (-1 + x).natAbs = x.natAbs + 1 by omega, List.replicate_succ]

private lemma wordEval_step_invariants (g : CannonGroup)
    (w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    cannonTopLayer (g * wordEval w) = (cannonTopLayer g != (countGenT w % 2 == 1)) ∧
      (cannonX (g * wordEval w) - cannonX g).natAbs +
          (cannonY (g * wordEval w) - cannonY g).natAbs + countGenT w ≤ w.length ∧
      ((cannonX (g * wordEval w) : ZMod 2) + (cannonY (g * wordEval w) : ZMod 2) +
          if cannonTopLayer (g * wordEval w) then 1 else 0) =
        (cannonX g : ZMod 2) + (cannonY g : ZMod 2) +
          (if cannonTopLayer g then 1 else 0) + (w.length : ZMod 2) := by
  induction w generalizing g with
  | nil => simp
  | cons s ws ih =>
    rw [wordEval_cons, ← mul_assoc]
    obtain ⟨hl, hdist, hpar⟩ := ih (g * (s : CannonGroup))
    have hneg1 : (-1 : ZMod 2) = 1 := by decide
    have htwo : (2 : ZMod 2) = 0 := by decide
    rcases cannonSymmGen_cases s with rfl | rfl | rfl
    · refine ⟨by simpa [countGenT_cons] using hl, ?_, ?_⟩
      · simp only [val_genA, countGenT_cons, isGenT_genA, Bool.false_eq_true, ↓reduceIte,
          add_zero, List.length_cons] at hdist ⊢
        cases htop : cannonTopLayer g <;> simp [htop] at hdist ⊢ <;> omega
      · rw [hpar]; cases htop : cannonTopLayer g <;> simp [htop] <;> ring
    · refine ⟨by simpa [countGenT_cons] using hl, ?_, ?_⟩
      · simp only [val_genAInv, countGenT_cons, isGenT_genAInv, Bool.false_eq_true, ↓reduceIte,
          add_zero, List.length_cons] at hdist ⊢
        cases htop : cannonTopLayer g <;> simp [htop] at hdist ⊢ <;> omega
      · rw [hpar]; cases htop : cannonTopLayer g <;> simp [htop, hneg1] <;> ring
    · refine ⟨?_, ?_, ?_⟩
      · rw [hl]
        simp only [val_genT, cannonTopLayer_mul, cannonTopLayer_cannonT, countGenT_cons,
          isGenT_genT, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (countGenT ws) with hm | hm
        · have hm' : (countGenT ws + 1) % 2 = 1 := by omega
          cases cannonTopLayer g <;> simp [hm, hm']
        · have hm' : (countGenT ws + 1) % 2 = 0 := by omega
          cases cannonTopLayer g <;> simp [hm, hm']
      · simp only [val_genT, cannonX_mul, cannonX_cannonT, cannonY_mul, cannonY_cannonT,
          ite_self, add_zero] at hdist
        simp only [val_genT, cannonX_mul, cannonX_cannonT, cannonY_mul, cannonY_cannonT,
          ite_self, add_zero, countGenT_cons, isGenT_genT, ↓reduceIte, List.length_cons]
        exact (Nat.add_assoc _ _ 1).symm.le.trans (Nat.add_le_add_right hdist 1)
      · rw [hpar]
        simp only [val_genT, cannonX_mul, cannonX_cannonT, cannonY_mul, cannonY_cannonT,
          ite_self, add_zero, cannonTopLayer_mul, cannonTopLayer_cannonT, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        cases cannonTopLayer g
        · simp; ring
        · simp only [Bool.true_bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
          calc ((cannonX g : ZMod 2) + (cannonY g : ZMod 2) + (ws.length : ZMod 2))
              = (cannonX g : ZMod 2) + (cannonY g : ZMod 2) + (ws.length : ZMod 2) +
                  (2 : ZMod 2) := by rw [htwo, add_zero]
            _ = (cannonX g : ZMod 2) + (cannonY g : ZMod 2) + 1 +
                  ((ws.length : ZMod 2) + 1) := by ring

/-- Layer parity invariant: `cannonTopLayer (wordEval w)` holds iff `countGenT w` is odd. -/
theorem cannonTopLayer_wordEval (w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    cannonTopLayer (wordEval w) = (countGenT w % 2 == 1) := by
  simpa using (wordEval_step_invariants 1 w).1

/-- Any two words representing the same element of `CannonGroup` have equal `#_t` parity. -/
theorem countGenT_mod_two_eq_of_wordEval_eq {w₁ w₂ : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (h : wordEval w₁ = wordEval w₂) : countGenT w₁ % 2 = countGenT w₂ % 2 := by
  have h1 := cannonTopLayer_wordEval w₁; have h2 := cannonTopLayer_wordEval w₂
  rw [h, h2] at h1
  rcases Nat.mod_two_eq_zero_or_one (countGenT w₁) with hm1 | hm1 <;>
    rcases Nat.mod_two_eq_zero_or_one (countGenT w₂) with hm2 | hm2 <;> simp_all

/-- Coordinate-plus-`t` lower bound: $|x(\mathrm{wordEval}(w))| + |y(\mathrm{wordEval}(w))| +
\#_t(w) \le |w|$. -/
theorem natAbs_cannonCoords_add_countGenT_le_length
    (w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    (cannonX (wordEval w)).natAbs + (cannonY (wordEval w)).natAbs + countGenT w ≤ w.length := by
  simpa using (wordEval_step_invariants 1 w).2.1

/-- Any two words representing the same element of `CannonGroup` have equal length modulo $2$. -/
theorem length_mod_two_eq_of_wordEval_eq {w₁ w₂ : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (h : wordEval w₁ = wordEval w₂) : w₁.length % 2 = w₂.length % 2 := by
  have h1 := (wordEval_step_invariants 1 w₁).2.2
  have h2 := (wordEval_step_invariants 1 w₂).2.2
  simp only [one_mul, cannonX_one, cannonY_one, Int.cast_zero, add_zero, cannonTopLayer_one,
    Bool.false_eq_true, ↓reduceIte, zero_add] at h1 h2
  have hz : ((w₁.length : ℕ) : ZMod 2) = ((w₂.length : ℕ) : ZMod 2) := h1.symm.trans (h ▸ h2)
  have hv := congrArg ZMod.val hz
  simpa [ZMod.val_natCast] using hv

/-- Exact group word-length formula on `CannonGroup` with respect to `cannonGenSet`. -/
theorem wordLength_cannonGenSet_eq (g : CannonGroup) :
    Group.wordLength cannonGenSet g =
      if cannonTopLayer g then (cannonX g).natAbs + (cannonY g).natAbs + 1
      else if cannonY g = 0 then (cannonX g).natAbs
      else (cannonX g).natAbs + (cannonY g).natAbs + 2 := by
  obtain ⟨w, rfl, hlen, _⟩ := exists_wordEval_length_eq_wordLength closure_cannonGenSet g
  have hbound := natAbs_cannonCoords_add_countGenT_le_length w
  have htop := cannonTopLayer_wordEval w
  split_ifs with hl hy
  · have ht1 : 1 ≤ countGenT w := by rw [hl] at htop; simp at htop; omega
    refine le_antisymm ?_ (by omega)
    let w₀ := genAPow (cannonX (wordEval w)) ++ [genT] ++ genAPow (cannonY (wordEval w))
    have hw₀ : wordEval w₀ = wordEval w := by apply ext_cannonCoords <;> simp [w₀, hl]
    exact (hw₀ ▸ wordLength_le_length_wordEval w₀).trans_eq (by simp [w₀]; omega)
  · refine le_antisymm ?_ (by omega)
    let w₀ := genAPow (cannonX (wordEval w))
    have hw₀ : wordEval w₀ = wordEval w := by
      apply ext_cannonCoords <;> simp [w₀, hl, hy]
    exact (hw₀ ▸ wordLength_le_length_wordEval w₀).trans_eq (by simp [w₀])
  · have ht_even : countGenT w % 2 = 0 := by
      simp only [Bool.not_eq_true] at hl; rw [hl] at htop
      rcases Nat.mod_two_eq_zero_or_one (countGenT w) with hm | hm <;> simp_all
    have ht_ne : countGenT w ≠ 0 := fun h0 ↦ hy (by
      rw [(wordEval_eq_cannonA_zpow_of_countGenT_eq_zero h0).1, cannonY_cannonA_zpow])
    refine le_antisymm ?_ (by omega)
    let w₀ := genAPow (cannonX (wordEval w)) ++ [genT] ++
      genAPow (cannonY (wordEval w)) ++ [genT]
    have hw₀ : wordEval w₀ = wordEval w := by apply ext_cannonCoords <;> simp [w₀, hl]
    exact (hw₀ ▸ wordLength_le_length_wordEval w₀).trans_eq (by simp [w₀]; omega)

/-- Coordinate lower bound for Cayley-graph word distance in `CannonGroup`:
$|x(u) - x(v)| + |y(u) - y(v)| \le |u^{-1} v|_\Sigma$. -/
theorem dist_ge_of_cannonCoords (u v : CannonGroup) :
    (cannonX u - cannonX v).natAbs + (cannonY u - cannonY v).natAbs ≤
      Group.wordLength cannonGenSet (u⁻¹ * v) := by
  rw [← natAbs_cannonCoords_inv_mul, wordLength_cannonGenSet_eq]
  split_ifs with hl hy <;> simp_all

/-! ### 2. Elder's Geodesic Classification and Regularity -/

lemma exists_append_genT_of_countGenT_eq_succ
    {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} {k : ℕ} (h : countGenT w = k + 1) :
    ∃ u v : List ↥(cannonGenSet ∪ cannonGenSet⁻¹),
      w = u ++ [genT] ++ v ∧ countGenT u = 0 ∧ countGenT v = k := by
  induction w with
  | nil => simp at h
  | cons s ws ih =>
    rw [countGenT_cons] at h
    by_cases hs : isGenT s = true
    · have hs' := isGenT_eq_true_iff.mp hs
      subst hs'; simp only [isGenT_genT, ↓reduceIte] at h
      exact ⟨[], ws, rfl, rfl, Nat.succ.inj h⟩
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      obtain ⟨u, v, rfl, hu, hv⟩ := ih h
      exact ⟨s :: u, v, rfl, by simp [countGenT_cons, hs, hu], hv⟩

lemma sign_of_mul_nonneg {x₁ x₂ : ℤ} (h : 0 ≤ x₁ * x₂) :
    (0 ≤ x₁ ∧ 0 ≤ x₂) ∨ (x₁ ≤ 0 ∧ x₂ ≤ 0) := by
  rcases le_or_gt 0 x₁ with hx₁ | hx₁ <;> rcases le_or_gt 0 x₂ with hx₂ | hx₂
  · exact Or.inl ⟨hx₁, hx₂⟩
  · rcases eq_or_lt_of_le hx₁ with rfl | hpos
    · exact Or.inr ⟨le_rfl, hx₂.le⟩
    · exact absurd h (not_le.mpr (mul_neg_of_pos_of_neg hpos hx₂))
  · rcases eq_or_lt_of_le hx₂ with rfl | hpos
    · exact Or.inr ⟨hx₁.le, le_rfl⟩
    · exact absurd h (not_le.mpr (mul_neg_of_neg_of_pos hx₁ hpos))
  · exact Or.inr ⟨hx₁.le, hx₂.le⟩

/-- Uniqueness of geodesics for elements $(x, 0, -)$ on the bottom layer with $y = 0$. -/
theorem eq_genAPow_of_geodesic_bottom_y_zero {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hl : cannonTopLayer (wordEval w) = false) (hy : cannonY (wordEval w) = 0)
    (hgeo : w.length = Group.wordLength cannonGenSet (wordEval w)) :
    w = genAPow (cannonX (wordEval w)) := by
  rw [wordLength_cannonGenSet_eq] at hgeo
  simp only [hl, hy, Bool.false_eq_true, ↓reduceIte] at hgeo
  have hbound := natAbs_cannonCoords_add_countGenT_le_length w
  exact eq_genAPow_of_countGenT_eq_zero (by omega) (by omega)

/-- Uniqueness of geodesics for elements $(x, y, +)$ on the top layer. -/
theorem eq_genAPow_append_genT_of_geodesic_top {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hl : cannonTopLayer (wordEval w) = true)
    (hgeo : w.length = Group.wordLength cannonGenSet (wordEval w)) :
    w = genAPow (cannonX (wordEval w)) ++ [genT] ++ genAPow (cannonY (wordEval w)) := by
  rw [wordLength_cannonGenSet_eq] at hgeo; simp only [hl, ↓reduceIte] at hgeo
  have hbound := natAbs_cannonCoords_add_countGenT_le_length w
  have htop := cannonTopLayer_wordEval w; rw [hl] at htop
  have ht1 : countGenT w = 1 := by simp at htop; omega
  obtain ⟨u, v, rfl, hu0, hv0⟩ := exists_append_genT_of_countGenT_eq_succ ht1
  obtain ⟨heu, hlu⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hu0
  obtain ⟨hev, hlv⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hv0
  have heval_w : wordEval (u ++ [genT] ++ v) =
      cannonA ^ cannonX (wordEval u) * cannonT * cannonA ^ cannonX (wordEval v) := by
    conv_lhs => rw [wordEval_append, wordEval_append, wordEval_singleton, val_genT, heu, hev]
  have hcx : cannonX (wordEval (u ++ [genT] ++ v)) = cannonX (wordEval u) := by
    rw [heval_w]; simp
  have hcy : cannonY (wordEval (u ++ [genT] ++ v)) = cannonX (wordEval v) := by
    rw [heval_w]; simp
  rw [hcx, hcy] at hgeo ⊢
  simp only [List.length_append, List.length_singleton] at hgeo
  exact congrArg₂ (fun a b ↦ a ++ [genT] ++ b)
    (eq_genAPow_of_countGenT_eq_zero hu0 (by omega))
    (eq_genAPow_of_countGenT_eq_zero hv0 (by omega))

/-- Classification of geodesics for elements $(x, y, -)$ on the bottom layer with $y \neq 0$. -/
theorem exists_genAPow_of_geodesic_bottom_y_ne_zero {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hl : cannonTopLayer (wordEval w) = false) (hy : cannonY (wordEval w) ≠ 0)
    (hgeo : w.length = Group.wordLength cannonGenSet (wordEval w)) :
    ∃ x₁ x₂ : ℤ, x₁ + x₂ = cannonX (wordEval w) ∧ 0 ≤ x₁ * x₂ ∧
      w = genAPow x₁ ++ [genT] ++ genAPow (cannonY (wordEval w)) ++ [genT] ++ genAPow x₂ := by
  rw [wordLength_cannonGenSet_eq, ite_eq_right (by simp [hl]), ite_eq_right hy] at hgeo
  have hbound := natAbs_cannonCoords_add_countGenT_le_length w
  have htop := cannonTopLayer_wordEval w; rw [hl] at htop
  have ht_even : countGenT w % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (countGenT w) with hm | hm <;> simp_all
  have ht_ne : countGenT w ≠ 0 := fun h0 ↦
    hy (by rw [(wordEval_eq_cannonA_zpow_of_countGenT_eq_zero h0).1, cannonY_cannonA_zpow])
  have ht_le : countGenT w ≤ 2 := by omega
  have ht2 : countGenT w = 2 := by omega
  obtain ⟨u₁, rest, rfl, hu₁, hrest⟩ := exists_append_genT_of_countGenT_eq_succ (k := 1) ht2
  obtain ⟨v, u₂, rfl, hv, hu₂⟩ := exists_append_genT_of_countGenT_eq_succ hrest
  obtain ⟨heu₁, hlu₁⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hu₁
  obtain ⟨hev, hlv⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hv
  obtain ⟨heu₂, hlu₂⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hu₂
  let x₁ := cannonX (wordEval u₁)
  let y' := cannonX (wordEval v)
  let x₂ := cannonX (wordEval u₂)
  have heval_w : wordEval (u₁ ++ [genT] ++ (v ++ [genT] ++ u₂)) =
      cannonA ^ x₁ * cannonT * cannonA ^ y' * cannonT * cannonA ^ x₂ := by
    rw [wordEval_append, wordEval_append, wordEval_append, wordEval_append,
      wordEval_singleton, val_genT, heu₁, hev, heu₂]; simp [x₁, y', x₂, mul_assoc]
  have hcx : cannonX (wordEval (u₁ ++ [genT] ++ (v ++ [genT] ++ u₂))) = x₁ + x₂ := by
    rw [heval_w]; simp
  have hcy : cannonY (wordEval (u₁ ++ [genT] ++ (v ++ [genT] ++ u₂))) = y' := by
    rw [heval_w]; simp
  rw [hcx, hcy] at hgeo
  simp only [List.length_append, List.length_singleton] at hgeo
  dsimp only [x₁, y', x₂] at hlu₁ hlv hlu₂ hgeo
  have hmul_nonneg : 0 ≤ x₁ * x₂ := by
    rcases le_or_gt 0 x₁ with hx₁ | hx₁ <;> rcases le_or_gt 0 x₂ with hx₂ | hx₂
    · exact mul_nonneg hx₁ hx₂
    · rcases eq_or_lt_of_le hx₁ with hx₁0 | hx₁pos
      · simp [← hx₁0]
      · dsimp only [x₁, y', x₂] at *; omega
    · rcases eq_or_lt_of_le hx₂ with hx₂0 | hx₂pos
      · simp [← hx₂0]
      · dsimp only [x₁, y', x₂] at *; omega
    · exact mul_nonneg_of_nonpos_of_nonpos hx₁.le hx₂.le
  have hu₁_eq : u₁ = genAPow x₁ := eq_genAPow_of_countGenT_eq_zero hu₁ (by omega)
  have hv_eq : v = genAPow y' := eq_genAPow_of_countGenT_eq_zero hv (by omega)
  have hu₂_eq : u₂ = genAPow x₂ := eq_genAPow_of_countGenT_eq_zero hu₂ (by omega)
  refine ⟨x₁, x₂, hcx.symm, hmul_nonneg, ?_⟩
  rw [hcy]; simp only [hu₁_eq, hv_eq, hu₂_eq, List.append_assoc]

/-- Decomposition of four-block words of length $|x| + |y| + 3$ with $\#_t(w) = 3$ representing
$(x, y, +)$. -/
theorem exists_genAPow_of_countGenT_eq_three {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (ht3 : countGenT w = 3)
    (hlen : w.length = (cannonX (wordEval w)).natAbs + (cannonY (wordEval w)).natAbs + 3) :
    ∃ x₁ y₁ x₂ y₂ : ℤ,
      x₁ + x₂ = cannonX (wordEval w) ∧ y₁ + y₂ = cannonY (wordEval w) ∧
      x₁.natAbs + x₂.natAbs = (cannonX (wordEval w)).natAbs ∧
      y₁.natAbs + y₂.natAbs = (cannonY (wordEval w)).natAbs ∧
      w = genAPow x₁ ++ [genT] ++ genAPow y₁ ++ [genT] ++ genAPow x₂ ++ [genT] ++
        genAPow y₂ := by
  obtain ⟨u₁, r₁, rfl, hu₁, hr₁⟩ := exists_append_genT_of_countGenT_eq_succ ht3
  obtain ⟨v₁, r₂, rfl, hv₁, hr₂⟩ := exists_append_genT_of_countGenT_eq_succ hr₁
  obtain ⟨u₂, v₂, rfl, hu₂, hv₂⟩ := exists_append_genT_of_countGenT_eq_succ hr₂
  obtain ⟨heu₁, hlu₁⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hu₁
  obtain ⟨hev₁, hlv₁⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hv₁
  obtain ⟨heu₂, hlu₂⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hu₂
  obtain ⟨hev₂, hlv₂⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hv₂
  let x₁ := cannonX (wordEval u₁); let y₁ := cannonX (wordEval v₁)
  let x₂ := cannonX (wordEval u₂); let y₂ := cannonX (wordEval v₂)
  have heval_w : wordEval (u₁ ++ [genT] ++ (v₁ ++ [genT] ++ (u₂ ++ [genT] ++ v₂))) =
      cannonA ^ x₁ * cannonT * cannonA ^ y₁ * cannonT * cannonA ^ x₂ * cannonT * cannonA ^ y₂ := by
    rw [wordEval_append, wordEval_append, wordEval_append, wordEval_append, wordEval_append,
      wordEval_append, wordEval_singleton, val_genT, heu₁, hev₁, heu₂, hev₂]
    simp [x₁, y₁, x₂, y₂, mul_assoc]
  have hcx : cannonX (wordEval (u₁ ++ [genT] ++ (v₁ ++ [genT] ++ (u₂ ++ [genT] ++ v₂)))) =
      x₁ + x₂ := by rw [heval_w]; simp
  have hcy : cannonY (wordEval (u₁ ++ [genT] ++ (v₁ ++ [genT] ++ (u₂ ++ [genT] ++ v₂)))) =
      y₁ + y₂ := by rw [heval_w]; simp
  rw [hcx, hcy] at hlen
  simp only [List.length_append, List.length_singleton] at hlen
  dsimp only [x₁, y₁, x₂, y₂] at hlu₁ hlv₁ hlu₂ hlv₂ hlen
  have hu₁_eq : u₁ = genAPow x₁ := eq_genAPow_of_countGenT_eq_zero hu₁ (by omega)
  have hv₁_eq : v₁ = genAPow y₁ := eq_genAPow_of_countGenT_eq_zero hv₁ (by omega)
  have hu₂_eq : u₂ = genAPow x₂ := eq_genAPow_of_countGenT_eq_zero hu₂ (by omega)
  have hv₂_eq : v₂ = genAPow y₂ := eq_genAPow_of_countGenT_eq_zero hv₂ (by omega)
  refine ⟨x₁, y₁, x₂, y₂, hcx.symm, hcy.symm, by omega, by omega, ?_⟩
  simp only [hu₁_eq, hv₁_eq, hu₂_eq, hv₂_eq, List.append_assoc]

/-- The language of all geodesic words of `CannonGroup` over `↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
def cannonGeodesicLanguage : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  {w | w.length = Group.wordLength cannonGenSet (wordEval w)}

lemma cannonGeodesicLanguage_def :
    cannonGeodesicLanguage = {w | w.length = Group.wordLength cannonGenSet (wordEval w)} := rfl

@[simp, grind =] lemma mem_cannonGeodesicLanguage {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    w ∈ cannonGeodesicLanguage ↔ w.length = Group.wordLength cannonGenSet (wordEval w) := Iff.rfl

/-- Elder's explicit normal-form characterization of the geodesic language of Cannon's group:
$w$ is geodesic iff $w$ has one of the forms $a^x$, $a^x t a^y$, or $a^{x_1} t a^{y'} t a^{x_2}$
with $x_1 x_2 \ge 0$ and $y' \neq 0$. -/
theorem mem_cannonGeodesicLanguage_iff {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    w ∈ cannonGeodesicLanguage ↔
      (∃ x : ℤ, w = genAPow x) ∨
        (∃ x y : ℤ, w = genAPow x ++ [genT] ++ genAPow y) ∨
        (∃ x₁ y x₂ : ℤ, 0 ≤ x₁ * x₂ ∧ y ≠ 0 ∧
          w = genAPow x₁ ++ [genT] ++ genAPow y ++ [genT] ++ genAPow x₂) := by
  rw [mem_cannonGeodesicLanguage]
  refine ⟨fun hgeo ↦ ?_, ?_⟩
  · cases hl : cannonTopLayer (wordEval w)
    · by_cases hy : cannonY (wordEval w) = 0
      · exact Or.inl ⟨_, eq_genAPow_of_geodesic_bottom_y_zero hl hy hgeo⟩
      · obtain ⟨x₁, x₂, _, hmul, hw⟩ := exists_genAPow_of_geodesic_bottom_y_ne_zero hl hy hgeo
        exact Or.inr (Or.inr ⟨x₁, _, x₂, hmul, hy, hw⟩)
    · exact Or.inr (Or.inl ⟨_, _, eq_genAPow_append_genT_of_geodesic_top hl hgeo⟩)
  · rintro (⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x₁, y, x₂, hmul, hy, rfl⟩)
    · simp [wordLength_cannonGenSet_eq]
    · simp [wordLength_cannonGenSet_eq]; omega
    · let u := genAPow x₁ ++ [genT] ++ genAPow y ++ [genT] ++ genAPow x₂
      have htop : cannonTopLayer (wordEval u) = false := by simp [u]
      have hx : cannonX (wordEval u) = x₁ + x₂ := by simp [u]
      have hy' : cannonY (wordEval u) = y := by simp [u]
      rw [wordLength_cannonGenSet_eq, htop, hx, hy', ite_eq_right (by simp), ite_eq_right hy]
      simp only [List.length_append, length_genAPow, List.length_singleton]
      rcases sign_of_mul_nonneg hmul with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega

/-! ### 3. Regularity of Cannon's Geodesic Language -/

/-- Regular block language $\{a^n : n \in \mathbb{N}\}$ over `↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
def posAPowLang : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹) := ({[genA]} : Language _)∗

/-- Regular block language $\{a^{-n} : n \in \mathbb{N}\}$ over
`↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
def negAPowLang : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹) := ({[genAInv]} : Language _)∗

/-- Regular block language $\{a^x : x \in \mathbb{Z}\}$ over `↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
def anyAPowLang : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹) := posAPowLang + negAPowLang

/-- Regular block language $\{a^y : y \in \mathbb{Z} \setminus \{0\}\}$ over
`↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
def nonZeroAPowLang : Language ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  {[genA]} * posAPowLang + {[genAInv]} * negAPowLang

lemma mem_posAPowLang_iff {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    w ∈ posAPowLang ↔ ∃ n : ℕ, w = genAPow (n : ℤ) := by
  rw [posAPowLang, mem_kstar_singleton_char_iff]
  refine ⟨fun hw ↦ ⟨w.length, by rw [genAPow_natCast]; exact List.eq_replicate_length.mpr hw⟩, ?_⟩
  rintro ⟨n, rfl⟩ c hc; rw [genAPow_natCast] at hc; exact List.eq_of_mem_replicate hc

lemma mem_negAPowLang_iff {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    w ∈ negAPowLang ↔ ∃ n : ℕ, w = genAPow (-(n : ℤ)) := by
  rw [negAPowLang, mem_kstar_singleton_char_iff]
  refine ⟨fun hw ↦ ⟨w.length,
    by rw [genAPow_neg_natCast]; exact List.eq_replicate_length.mpr hw⟩, ?_⟩
  rintro ⟨n, rfl⟩ c hc; rw [genAPow_neg_natCast] at hc; exact List.eq_of_mem_replicate hc

lemma genAPow_mem_posAPowLang {x : ℤ} (hx : 0 ≤ x) : genAPow x ∈ posAPowLang :=
  mem_posAPowLang_iff.mpr ⟨x.natAbs, by rw [Int.natAbs_of_nonneg hx]⟩

lemma genAPow_mem_negAPowLang {x : ℤ} (hx : x ≤ 0) : genAPow x ∈ negAPowLang :=
  mem_negAPowLang_iff.mpr ⟨x.natAbs, by congr 1; omega⟩

lemma mem_anyAPowLang_iff {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    w ∈ anyAPowLang ↔ ∃ x : ℤ, w = genAPow x := by
  rw [anyAPowLang, Language.mem_add, mem_posAPowLang_iff, mem_negAPowLang_iff]
  refine ⟨by rintro (⟨n, rfl⟩ | ⟨n, rfl⟩); exacts [⟨n, rfl⟩, ⟨-(n : ℤ), rfl⟩], ?_⟩
  rintro ⟨x, rfl⟩
  rcases le_or_gt 0 x with hx | hx
  · exact Or.inl (mem_posAPowLang_iff.mp (genAPow_mem_posAPowLang hx))
  · exact Or.inr (mem_negAPowLang_iff.mp (genAPow_mem_negAPowLang hx.le))

lemma mem_nonZeroAPowLang_iff {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} :
    w ∈ nonZeroAPowLang ↔ ∃ y : ℤ, y ≠ 0 ∧ w = genAPow y := by
  rw [nonZeroAPowLang, Language.mem_add, Language.mem_mul, Language.mem_mul]
  refine ⟨?_, ?_⟩
  · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hu]; obtain ⟨n, rfl⟩ := mem_posAPowLang_iff.mp hv
      exact ⟨(n + 1 : ℕ), by omega, by
        rw [genAPow_natCast, genAPow_natCast, List.singleton_append, ← List.replicate_succ]⟩
    · rw [Set.mem_singleton_iff.mp hu]; obtain ⟨n, rfl⟩ := mem_negAPowLang_iff.mp hv
      exact ⟨-((n + 1 : ℕ) : ℤ), by omega, by
        rw [genAPow_neg_natCast, genAPow_neg_natCast, List.singleton_append,
          ← List.replicate_succ]⟩
  · rintro ⟨y, hy, rfl⟩
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · refine Or.inr ⟨[genAInv], rfl, List.replicate (y.natAbs - 1) genAInv,
        mem_negAPowLang_iff.mpr ⟨y.natAbs - 1, by simp⟩, ?_⟩
      rw [genAPow_def]; split_ifs <;> try omega
      rw [show y.natAbs = (y.natAbs - 1) + 1 by omega, List.replicate_succ]; rfl
    · refine Or.inl ⟨[genA], rfl, List.replicate (y.natAbs - 1) genA,
        mem_posAPowLang_iff.mpr ⟨y.natAbs - 1, by simp⟩, ?_⟩
      rw [genAPow_def]; split_ifs <;> try omega
      rw [show y.natAbs = (y.natAbs - 1) + 1 by omega, List.replicate_succ]; rfl

lemma isRegular_posAPowLang : posAPowLang.IsRegular := isRegular_kstar_singleton_char genA
lemma isRegular_negAPowLang : negAPowLang.IsRegular := isRegular_kstar_singleton_char genAInv
lemma isRegular_anyAPowLang : anyAPowLang.IsRegular :=
  isRegular_posAPowLang.add isRegular_negAPowLang
lemma isRegular_nonZeroAPowLang : nonZeroAPowLang.IsRegular :=
  (isRegular_mul (isRegular_singleton_char genA) isRegular_posAPowLang).add
    (isRegular_mul (isRegular_singleton_char genAInv) isRegular_negAPowLang)

/-- The geodesic language of Cannon's group over `↥(cannonGenSet ∪ cannonGenSet⁻¹)` is regular. -/
theorem isRegular_cannonGeodesicLanguage : cannonGeodesicLanguage.IsRegular := by
  have heq : cannonGeodesicLanguage =
      anyAPowLang + anyAPowLang * {[genT]} * anyAPowLang +
        posAPowLang * {[genT]} * nonZeroAPowLang * {[genT]} * posAPowLang +
        negAPowLang * {[genT]} * nonZeroAPowLang * {[genT]} * negAPowLang := by
    ext w; rw [mem_cannonGeodesicLanguage_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x₁, y, x₂, hmul, hy, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (mem_anyAPowLang_iff.mpr ⟨x, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr
          (Language.append_mem_mul (Language.append_mem_mul
            (mem_anyAPowLang_iff.mpr ⟨x, rfl⟩) rfl) (mem_anyAPowLang_iff.mpr ⟨y, rfl⟩))))
      · rcases sign_of_mul_nonneg hmul with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl (Or.inr
            (Language.append_mem_mul (Language.append_mem_mul (Language.append_mem_mul
              (Language.append_mem_mul (genAPow_mem_posAPowLang h₁) rfl)
              (mem_nonZeroAPowLang_iff.mpr ⟨y, hy, rfl⟩)) rfl) (genAPow_mem_posAPowLang h₂)))
        · exact Or.inr
            (Language.append_mem_mul (Language.append_mem_mul (Language.append_mem_mul
              (Language.append_mem_mul (genAPow_mem_negAPowLang h₁) rfl)
              (mem_nonZeroAPowLang_iff.mpr ⟨y, hy, rfl⟩)) rfl) (genAPow_mem_negAPowLang h₂))
    · simp only [Language.mem_add, Language.mem_mul, mem_anyAPowLang_iff, mem_posAPowLang_iff,
        mem_negAPowLang_iff, mem_nonZeroAPowLang_iff]
      rintro (((⟨x, rfl⟩ | ⟨_, ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩, _, ⟨y, rfl⟩, rfl⟩) |
        ⟨_, ⟨_, ⟨_, ⟨_, ⟨n₁, rfl⟩, _, rfl, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, _, rfl, rfl⟩,
          _, ⟨n₂, rfl⟩, rfl⟩) |
        ⟨_, ⟨_, ⟨_, ⟨_, ⟨n₁, rfl⟩, _, rfl, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, _, rfl, rfl⟩,
          _, ⟨n₂, rfl⟩, rfl⟩)
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr (Or.inl ⟨x, y, rfl⟩)
      · exact Or.inr (Or.inr ⟨n₁, y, n₂, by positivity, hy, rfl⟩)
      · exact Or.inr (Or.inr ⟨-(n₁ : ℤ), y, -(n₂ : ℤ),
          mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega), hy, rfl⟩)
  rw [heq]
  have ht := isRegular_singleton_char genT
  exact (((isRegular_anyAPowLang.add
    (isRegular_mul (isRegular_mul isRegular_anyAPowLang ht) isRegular_anyAPowLang)).add
    (isRegular_mul (isRegular_mul (isRegular_mul (isRegular_mul isRegular_posAPowLang ht)
      isRegular_nonZeroAPowLang) ht) isRegular_posAPowLang)).add
    (isRegular_mul (isRegular_mul (isRegular_mul (isRegular_mul isRegular_negAPowLang ht)
      isRegular_nonZeroAPowLang) ht) isRegular_negAPowLang))

/-! ### 4. Cayley-Graph Walks and Failure of FFTP for Cannon's Group -/

lemma adj_mulCayley_cannonGenSet (u : CannonGroup) (s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    (SimpleGraph.mulCayley cannonGenSet).Adj u (u * (s : CannonGroup)) :=
  mulCayley_adj_mul_symmGen u (val_ne_one s)

/-- Canonical walk in `SimpleGraph.mulCayley cannonGenSet` starting at `u : CannonGroup` and
following a generator word `w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
def cannonWalkFrom (u : CannonGroup) :
    ∀ w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹),
      (SimpleGraph.mulCayley cannonGenSet).Walk u (u * wordEval w)
  | [] => SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl (mul_one u).symm
  | s :: ws =>
    (SimpleGraph.Walk.cons (adj_mulCayley_cannonGenSet u s)
      (cannonWalkFrom (u * (s : CannonGroup)) ws)).copy
      rfl (by rw [wordEval_cons, mul_assoc])

@[simp, grind =] lemma length_cannonWalkFrom (u : CannonGroup)
    (w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    (cannonWalkFrom u w).length = w.length := by
  induction w generalizing u <;> simp [cannonWalkFrom, *]

@[simp, grind =] lemma getVert_cannonWalkFrom (u : CannonGroup)
    (w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) (i : ℕ) :
    (cannonWalkFrom u w).getVert i = u * wordEval (w.take i) := by
  induction w generalizing u i with
  | nil => simp [cannonWalkFrom]
  | cons s ws ih =>
    cases i with
    | zero => simp [cannonWalkFrom]
    | succ k => simp [cannonWalkFrom, ih, mul_assoc]

lemma mem_symm_of_adj_mulCayley_cannonGenSet {u v : CannonGroup}
    (hadj : (SimpleGraph.mulCayley cannonGenSet).Adj u v) :
    u⁻¹ * v ∈ cannonGenSet ∪ cannonGenSet⁻¹ := by
  rw [SimpleGraph.mulCayley_adj] at hadj
  exact hadj.2.imp id fun h ↦ by simpa using Set.inv_mem_inv.mpr h

/-- Extracts the step-label word in `List ↥(cannonGenSet ∪ cannonGenSet⁻¹)` of a walk in
`SimpleGraph.mulCayley cannonGenSet`. -/
def cannonWordOfWalk :
    ∀ {u v : CannonGroup}, (SimpleGraph.mulCayley cannonGenSet).Walk u v →
      List ↥(cannonGenSet ∪ cannonGenSet⁻¹)
  | _, _, .nil => []
  | u, _, .cons (v := m) hadj q =>
    ⟨u⁻¹ * m, mem_symm_of_adj_mulCayley_cannonGenSet hadj⟩ :: cannonWordOfWalk q

@[simp, grind =] lemma length_cannonWordOfWalk {u v : CannonGroup}
    (p : (SimpleGraph.mulCayley cannonGenSet).Walk u v) :
    (cannonWordOfWalk p).length = p.length := by
  induction p <;> simp [cannonWordOfWalk, *]

@[simp, grind =] lemma mul_wordEval_cannonWordOfWalk {u v : CannonGroup}
    (p : (SimpleGraph.mulCayley cannonGenSet).Walk u v) :
    u * wordEval (cannonWordOfWalk p) = v := by
  induction p with
  | nil => simp [cannonWordOfWalk]
  | cons hadj q ih => simp [cannonWordOfWalk, ← mul_assoc, ih]

lemma getVert_eq_take_cannonWordOfWalk {u v : CannonGroup}
    (p : (SimpleGraph.mulCayley cannonGenSet).Walk u v) (i : ℕ) :
    p.getVert i = u * wordEval ((cannonWordOfWalk p).take i) := by
  induction p generalizing i with
  | nil => simp [cannonWordOfWalk]
  | cons hadj q ih =>
    cases i with
    | zero => simp [cannonWordOfWalk]
    | succ k => simp [cannonWordOfWalk, ih k, ← mul_assoc]

/-- Vertex-separation lower bound for the twisted word $w = t a^y t a^x t$: every prefix vertex
of $w$ lies at word distance at least $\min(|x|, |y|)$ from the geodesic midpoint $a^x$. -/
theorem min_le_wordLength_cannonTwistedWord_prefix (x y : ℤ) (i : ℕ) :
    min x.natAbs y.natAbs ≤
      Group.wordLength cannonGenSet
        ((cannonA ^ x)⁻¹ *
          wordEval (([genT] ++ genAPow y ++ [genT] ++ genAPow x ++ [genT]).take i)) := by
  let w := [genT] ++ genAPow y ++ [genT] ++ genAPow x ++ [genT]
  refine le_trans ?_ (dist_ge_of_cannonCoords (cannonA ^ x) (wordEval (w.take i)))
  rw [cannonX_cannonA_zpow, cannonY_cannonA_zpow]
  by_cases hi : i ≤ y.natAbs + 1
  · have htake : w.take i = ([genT] ++ genAPow y).take i := by
      have hlen1 : ([genT] ++ genAPow y).length = y.natAbs + 1 := by simp
      have hw_assoc : w = ([genT] ++ genAPow y) ++ ([genT] ++ genAPow x ++ [genT]) := by
        simp [w, List.append_assoc]
      rw [hw_assoc, List.take_append_of_le_length (hlen1 ▸ hi)]
    have hcx : cannonX (wordEval (w.take i)) = 0 := by
      rw [htake]; cases i with
      | zero => simp
      | succ r =>
        simp only [List.singleton_append, List.take_succ_cons, wordEval_cons, val_genT]
        rw [(wordEval_eq_cannonA_zpow_of_countGenT_eq_zero (countGenT_take_genAPow y r)).1]; simp
    rw [hcx]; omega
  · have hcy : cannonY (wordEval (w.take i)) = y := by
      by_cases hi2 : i ≤ y.natAbs + 2 + x.natAbs
      · have htake : w.take i =
            ([genT] ++ genAPow y ++ [genT]) ++
              ((genAPow x ++ [genT]).take (i - (y.natAbs + 2))) := by
          have hw_assoc : w = ([genT] ++ genAPow y ++ [genT]) ++ (genAPow x ++ [genT]) := by
            simp [w, List.append_assoc]
          have hlen1 : ([genT] ++ genAPow y ++ [genT]).length = y.natAbs + 2 := by
            simp only [List.length_append, List.length_singleton, length_genAPow]; omega
          rw [hw_assoc, List.take_append, List.take_of_length_le (by omega), hlen1]
        have htake2 : (genAPow x ++ [genT]).take (i - (y.natAbs + 2)) =
            (genAPow x).take (i - (y.natAbs + 2)) :=
          List.take_append_of_le_length (by simp; omega)
        rw [htake, htake2, wordEval_append,
          (wordEval_eq_cannonA_zpow_of_countGenT_eq_zero
            (countGenT_take_genAPow x (i - (y.natAbs + 2)))).1]
        simp [mul_assoc]
      · rw [List.take_of_length_le (by simp [w]; omega)]
        dsimp only [w]; simp
    rw [hcy]; omega

/-- Cannon's group $G = \langle a, t \mid t^2 = 1,\, a t a t = t a t a \rangle$ does not satisfy
the falsification by fellow traveller property (`Group.HasFFTP`) with respect to
`cannonGenSet = {a, t}`. -/
theorem not_hasFFTP_cannonGenSet : ¬ Group.HasFFTP cannonGenSet := by
  intro hFFTP
  obtain ⟨K, hK⟩ := Group.hasFFTP_iff_exists_nat.mp hFFTP
  rw [Group.hasFFTPWith_iff, SimpleGraph.hasFFTPWith_iff] at hK
  let n : ℕ := K + 1; let x : ℤ := (n : ℤ)
  let w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
    [genT] ++ genAPow x ++ [genT] ++ genAPow x ++ [genT]
  let g : CannonGroup := wordEval w
  have hg_coords : cannonX g = x ∧ cannonY g = x ∧ cannonTopLayer g = true := by
    simp [g, w, mul_assoc]
  have hdist_g : (SimpleGraph.mulCayley cannonGenSet).dist 1 g = 2 * n + 1 := by
    rw [SimpleGraph.dist_mulCayley_eq_wordLength closure_cannonGenSet, inv_one, one_mul,
      wordLength_cannonGenSet_eq, hg_coords.1, hg_coords.2.1, hg_coords.2.2]
    simp [x]; omega
  let p : (SimpleGraph.mulCayley cannonGenSet).Walk 1 g := (cannonWalkFrom 1 w).copy rfl (one_mul g)
  have hp_len : p.length = 2 * n + 3 := by simp [p, w, x]; omega
  have hp_not_geo : ¬ p.IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff, hp_len, hdist_g]; omega
  obtain ⟨q, hq_lt, hft⟩ := hK.2 p hp_not_geo
  let v := cannonWordOfWalk q
  have hv_eval : wordEval v = g := by simpa using mul_wordEval_cannonWordOfWalk q
  have hv_par : v.length % 2 = w.length % 2 := length_mod_two_eq_of_wordEval_eq hv_eval
  have hv_ge : 2 * n + 1 ≤ v.length := by
    have hle := wordLength_le_length_wordEval v
    rw [hv_eval, wordLength_cannonGenSet_eq, hg_coords.1, hg_coords.2.1, hg_coords.2.2] at hle
    simpa [x, two_mul] using hle
  have hv_len : v.length = 2 * n + 1 := by
    have hlt : v.length < 2 * n + 3 := by simpa [v, hp_len] using hq_lt
    have hw_len : w.length = 2 * n + 3 := by simp [w, x]; omega
    rw [hw_len] at hv_par; omega
  have hv_eq : v = genAPow x ++ [genT] ++ genAPow x := by
    have hgeo : v.length = Group.wordLength cannonGenSet (wordEval v) := by
      rw [hv_len, hv_eval, wordLength_cannonGenSet_eq, hg_coords.1, hg_coords.2.1, hg_coords.2.2]
      simp [x]; omega
    simpa [hv_eval, hg_coords.1, hg_coords.2.1] using
      eq_genAPow_append_genT_of_geodesic_top (by rw [hv_eval, hg_coords.2.2]) hgeo
  obtain ⟨_, gRep, _, _, _, hqp⟩ := SimpleGraph.Walk.asyncFellowTravels_iff.mp hft
  let j : Fin (q.length + 1) := ⟨n, by rw [← length_cannonWordOfWalk q, hv_len]; omega⟩
  have hqj : q.getVert j.1 = cannonA ^ x := by
    rw [getVert_eq_take_cannonWordOfWalk, one_mul]
    change wordEval (v.take j.1) = cannonA ^ x
    rw [hv_eq, List.append_assoc, List.take_left' (by simp [j, x]), wordEval_genAPow]
  have hd_le := (SimpleGraph.walkDistLe_mulCayley_iff_wordLength_le closure_cannonGenSet).mp (hqp j)
  have hp_vert : p.getVert (gRep j).1 = wordEval (w.take (gRep j).1) := by
    dsimp only [p]
    rw [SimpleGraph.Walk.getVert_copy, getVert_cannonWalkFrom, one_mul]
  rw [hqj, hp_vert] at hd_le
  have hd_nat :
      Group.wordLength cannonGenSet ((cannonA ^ x)⁻¹ * wordEval (w.take (gRep j).1)) ≤ K := by
    exact_mod_cast hd_le
  have hd_ge := min_le_wordLength_cannonTwistedWord_prefix x x (gRep j).1
  simp only [min_self, x, Int.natAbs_natCast] at hd_ge
  dsimp only [x, w] at hd_nat; omega

end CannonGroup

end Papers.arxiv_2607_14036

end
