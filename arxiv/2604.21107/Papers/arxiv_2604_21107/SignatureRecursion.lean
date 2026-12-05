module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody Baker, Moshe Cohen, Henry Dam, Rebecca
   Felber, Neal Madras, Ritvik Saha, Daisy Thackrah, "A central limit theorem for the signatures
   of 2-bridge knots", arXiv:2604.21107, https://arxiv.org/abs/2604.21107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21107.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Signature Recursion, Jacobsthal Counts, Symmetry, and Binomial Identities

This module formalizes Section 2 of Baker–Cohen–Dam–Felber–Madras–Saha–Thackrah
(`arXiv:2604.21107`) on exact signature counts `sigCount c σ` of two-bridge knots, proved entirely
under standard Lean axioms:

1. Base cases `c = 3, 4, 5, 6` for `sigCount` and `(twoBridgeSet c).card`.
2. Even crossing-number symmetry `sigCount c σ = sigCount c (-σ)`.
3. Two-step tail-decomposition recurrences on `PosHeadEvenCF`.
4. One-step signature recursions (Lemma 2.4).
5. Jacobsthal count and closed form for `|T(c)|` (Proposition 2.2).
6. Odd crossing-number symmetry about `σ = 3` (Proposition 2.5).
7. Consecutive-crossing binomial sum identities (Theorem 2.6 and its parity dual).
-/

public section

namespace Papers.arxiv_2604_21107

open KnotTheory.TwoBridge

/-! ### 1. Base Cases (`c = 3, 4`) and Even Symmetry -/

private theorem isPosHeadEvenCF_pair {a y : ℤ} (ha : 0 < a) (hy : y ≠ 0) :
    IsPosHeadEvenCF [a, y] := by
  rw [isPosHeadEvenCF_iff]
  exact ⟨⟨1, rfl⟩, a, [y], rfl, ha, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hy⟩

private theorem evenCFCrossing_pair {a y : ℤ} (ha : 0 < a) (hy : y ≠ 0) :
    evenCFCrossing [a, y] =
      2 * a.natAbs + 2 * y.natAbs - if 0 < y then 1 else 0 := by
  rw [evenCFCrossing_cons_cons (by omega) hy (by simp), evenCFCrossing_singleton,
    Int.sign_eq_one_of_pos ha]
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · rw [Int.sign_eq_neg_one_of_neg hneg]
    have hnot : ¬ 0 < y := by omega
    simp [hnot]
  · rw [Int.sign_eq_one_of_pos hpos]
    simp [hpos]

private theorem evenCFSignature_pair {a : ℤ} (ha : 0 < a) (y : ℤ) :
    evenCFSignature [a, y] = 1 + Int.sign y := by
  rw [evenCFSignature_cons, evenCFSignature_cons, evenCFSignature_nil,
    Int.sign_eq_one_of_pos ha, add_zero]

private theorem eq_pair_of_length_two {b : PosHeadEvenCF} (hlen : b.val.length = 2) :
    ∃ a y : ℤ, b.val = [a, y] ∧ 0 < a ∧ y ≠ 0 := by
  rcases isPosHeadEvenCF_iff.mp b.property with ⟨_, a, t, hval, ha, ht⟩
  rcases t with _ | ⟨y, t'⟩
  · simp [hval] at hlen
  · rcases t' with _ | ⟨z, t''⟩
    · exact ⟨a, y, hval, ha, ht y (List.mem_cons_self ..)⟩
    · simp [hval] at hlen

private def cf11 : PosHeadEvenCF :=
  ⟨[1, 1], isPosHeadEvenCF_pair (by omega) (by omega)⟩

private def cf1neg1 : PosHeadEvenCF :=
  ⟨[1, -1], isPosHeadEvenCF_pair (by omega) (by omega)⟩

private theorem eq_pair_of_crossing_le_four {b : PosHeadEvenCF} (hc : evenCFCrossing b.val ≤ 4) :
    ∃ a y : ℤ, b.val = [a, y] ∧ 0 < a ∧ y ≠ 0 := by
  have hlen_le := length_add_one_le_evenCFCrossing b.property.ne_nil
    (fun x hx ↦ b.property.mem_ne_zero hx)
  have hpos : 0 < b.val.length := List.length_pos_of_ne_nil b.property.ne_nil
  rcases b.property.even_length with ⟨k, hk⟩
  exact eq_pair_of_length_two (by omega)

private theorem twoBridgeSet_three_eq : twoBridgeSet 3 = {cf11} := by
  ext b
  rw [mem_twoBridgeSet_iff, Finset.mem_singleton]
  constructor
  · intro hcross
    rcases eq_pair_of_crossing_le_four (b := b) (by omega) with ⟨a, y, hval, ha, hy⟩
    rw [hval, evenCFCrossing_pair ha hy] at hcross
    have hya : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy
    have haa : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (by omega)
    split_ifs at hcross <;> [skip; omega]
    apply Subtype.ext
    rw [hval]; change [a, y] = [1, 1]
    rw [show a = 1 by omega, show y = 1 by omega]
  · rintro rfl
    change evenCFCrossing [1, 1] = 3
    rw [evenCFCrossing_pair (by omega) (by omega)]; decide

private theorem twoBridgeSet_four_eq : twoBridgeSet 4 = {cf1neg1} := by
  ext b
  rw [mem_twoBridgeSet_iff, Finset.mem_singleton]
  constructor
  · intro hcross
    rcases eq_pair_of_crossing_le_four (b := b) (by omega) with ⟨a, y, hval, ha, hy⟩
    rw [hval, evenCFCrossing_pair ha hy] at hcross
    have hya : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy
    have haa : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (by omega)
    split_ifs at hcross <;> [omega; skip]
    apply Subtype.ext
    rw [hval]; change [a, y] = [1, -1]
    rw [show a = 1 by omega, show y = -1 by omega]
  · rintro rfl
    change evenCFCrossing [1, -1] = 4
    rw [evenCFCrossing_pair (by omega) (by omega)]; decide

/-- Base case `c = 3`: the unique 3-crossing two-bridge knot has signature `2`. -/
theorem sigCount_three (σ : ℤ) : sigCount 3 σ = if σ = 2 then 1 else 0 := by
  rw [sigCount_def, twoBridgeSet_three_eq, Finset.filter_singleton]
  have hsig : knotSig cf11 = 2 := by
    rw [knotSig_eq_evenCFSignature]
    change evenCFSignature [1, 1] = 2
    rw [evenCFSignature_pair (by omega)]
    decide
  by_cases h : σ = 2
  · subst h
    simp [hsig]
  · have hne : knotSig cf11 ≠ σ := fun heq ↦ h (heq.symm.trans hsig)
    simp [h, hne]

/-- Base case `c = 4`: the unique 4-crossing two-bridge knot has signature `0`. -/
theorem sigCount_four (σ : ℤ) : sigCount 4 σ = if σ = 0 then 1 else 0 := by
  rw [sigCount_def, twoBridgeSet_four_eq, Finset.filter_singleton]
  have hsig : knotSig cf1neg1 = 0 := by
    rw [knotSig_eq_evenCFSignature]
    change evenCFSignature [1, -1] = 0
    rw [evenCFSignature_pair (by omega)]
    decide
  by_cases h : σ = 0
  · subst h
    simp [hsig]
  · have hne : knotSig cf1neg1 ≠ σ := fun heq ↦ h (heq.symm.trans hsig)
    simp [h, hne]

/-- Base cardinality `|T(3)| = 1`. -/
theorem card_twoBridgeSet_three : (twoBridgeSet 3).card = 1 := by
  rw [twoBridgeSet_three_eq, Finset.card_singleton]

/-- Base cardinality `|T(4)| = 1`. -/
theorem card_twoBridgeSet_four : (twoBridgeSet 4).card = 1 := by
  rw [twoBridgeSet_four_eq, Finset.card_singleton]

/-! ### 2. Even Crossing-Number Symmetry (Proposition 2.5, Even Part) -/

/-- For even crossing number `c`, signature counts are symmetric about `0`. -/
theorem sigCount_even_sym {c : ℕ} (hc : Even c) (σ : ℤ) :
    sigCount c σ = sigCount c (-σ) := by
  rw [sigCount_def, sigCount_def]
  refine Finset.card_bij (fun b _ ↦ revInv b) ?_ ?_ ?_
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbT, hsig⟩
    refine Finset.mem_filter.mpr ⟨revInv_mem_twoBridgeSet_iff.mpr hbT, ?_⟩
    have hev : Even (evenCFCrossing b.val) := (mem_twoBridgeSet_iff.mp hbT).symm ▸ hc
    rw [knotSig_revInv_of_even hev, hsig]
  · intro b₁ _ b₂ _ h
    exact revInv_injective h
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbT, hsig⟩
    refine ⟨revInv b, Finset.mem_filter.mpr ⟨revInv_mem_twoBridgeSet_iff.mpr hbT, ?_⟩,
      revInv_revInv b⟩
    have hev : Even (evenCFCrossing b.val) := (mem_twoBridgeSet_iff.mp hbT).symm ▸ hc
    rw [knotSig_revInv_of_even hev, hsig, neg_neg]

/-! ### 3. Two-Step Tail-Decomposition Recurrences -/

private noncomputable def sigSet (c : ℕ) (σ : ℤ) : Finset PosHeadEvenCF :=
  (twoBridgeSet c).filter (fun b ↦ knotSig b = σ)

private theorem card_sigSet (c : ℕ) (σ : ℤ) : (sigSet c σ).card = sigCount c σ := by
  rw [sigSet, sigCount_def]

private theorem mem_sigSet_iff {c : ℕ} {σ : ℤ} {b : PosHeadEvenCF} :
    b ∈ sigSet c σ ↔ evenCFCrossing b.val = c ∧ evenCFSignature b.val = σ := by
  simp only [sigSet, Finset.mem_filter, mem_twoBridgeSet_iff, knotSig_eq_evenCFSignature]

private def stepUp (x : ℤ) : ℤ := x + Int.sign x
private def stepDown (x : ℤ) : ℤ := x - Int.sign x

private theorem stepUp_ne_zero {x : ℤ} (hx : x ≠ 0) : stepUp x ≠ 0 := by
  dsimp [stepUp]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

private theorem sign_stepUp {x : ℤ} (hx : x ≠ 0) : Int.sign (stepUp x) = Int.sign x := by
  dsimp [stepUp]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos (by omega)]

private theorem natAbs_stepUp {x : ℤ} (hx : x ≠ 0) : (stepUp x).natAbs = x.natAbs + 1 := by
  dsimp [stepUp]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

private theorem stepDown_ne_zero {x : ℤ} (hx : 2 ≤ x.natAbs) : stepDown x ≠ 0 := by
  dsimp [stepDown]
  rcases lt_or_gt_of_ne (show x ≠ 0 by omega) with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

private theorem sign_stepDown {x : ℤ} (hx : 2 ≤ x.natAbs) :
    Int.sign (stepDown x) = Int.sign x := by
  dsimp [stepDown]
  rcases lt_or_gt_of_ne (show x ≠ 0 by omega) with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos (by omega)]

private theorem natAbs_stepDown {x : ℤ} (hx : 2 ≤ x.natAbs) :
    (stepDown x).natAbs = x.natAbs - 1 := by
  dsimp [stepDown]
  rcases lt_or_gt_of_ne (show x ≠ 0 by omega) with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [Int.sign_eq_one_of_pos h]; omega

private theorem stepDown_stepUp {x : ℤ} (hx : x ≠ 0) : stepDown (stepUp x) = x := by
  dsimp [stepDown]; rw [sign_stepUp hx]; dsimp [stepUp]; omega

private theorem stepUp_stepDown {x : ℤ} (hx : 2 ≤ x.natAbs) : stepUp (stepDown x) = x := by
  dsimp [stepUp]; rw [sign_stepDown hx]; dsimp [stepDown]; omega

private theorem split_last_posHead (b : PosHeadEvenCF) :
    ∃ (p : List ℤ) (y : ℤ) (hpne : p ≠ []), b.val = p ++ [y] ∧ 0 < p.head hpne ∧
      (∀ z ∈ p, z ≠ 0) ∧ y ≠ 0 ∧ b.val.getLast b.property.ne_nil = y := by
  have hne : b.val ≠ [] := b.property.ne_nil
  have hpos : 0 < b.val.length := List.length_pos_of_ne_nil hne
  rcases b.property.even_length with ⟨k, hk⟩
  have hlen2 : 2 ≤ b.val.length := by omega
  let p := b.val.dropLast
  let y := b.val.getLast hne
  have hval : b.val = p ++ [y] := (List.dropLast_append_getLast hne).symm
  have hpne : p ≠ [] := by
    intro hp0
    have hplen : p.length = b.val.length - 1 := List.length_dropLast
    rw [hp0] at hplen
    simp at hplen
    omega
  have hphead : 0 < p.head hpne := by
    have hh : b.val.head hne = p.head hpne := by
      have : (p ++ [y]).head (List.append_ne_nil_of_left_ne_nil hpne _) = p.head hpne :=
        List.head_append_of_ne_nil hpne
      simpa [hval] using this
    rw [← hh]
    exact b.property.head_pos
  have hpnz : ∀ z ∈ p, z ≠ 0 := fun z hz ↦
    b.property.mem_ne_zero (hval ▸ List.mem_append_left [y] hz)
  have hynz : y ≠ 0 := b.property.getLast_ne_zero
  exact ⟨p, y, hpne, hval, hphead, hpnz, hynz, rfl⟩

private theorem isPosHeadEvenCF_append_singleton_replace {p : List ℤ} {y y' : ℤ}
    (hb : IsPosHeadEvenCF (p ++ [y])) (hpne : p ≠ []) (hy' : y' ≠ 0) :
    IsPosHeadEvenCF (p ++ [y']) := by
  rw [isPosHeadEvenCF_iff]
  rcases p with _ | ⟨a, t⟩
  · exact absurd rfl hpne
  · have hlen : Even (a :: t ++ [y']).length := by
      have := hb.even_length
      simpa using this
    have ha : 0 < a := by
      have := hb.head_pos
      simpa using this
    have hmem : ∀ x ∈ t ++ [y'], x ≠ 0 := by
      intro x hx
      rcases List.mem_append.mp hx with hxt | hxy
      · exact hb.mem_ne_zero (by simp [hxt])
      · rw [List.mem_singleton.mp hxy]; exact hy'
    exact ⟨hlen, a, t ++ [y'], rfl, ha, hmem⟩

private def lastVal (b : PosHeadEvenCF) : ℤ :=
  b.val.getLast b.property.ne_nil

private theorem lastVal_ne_zero (b : PosHeadEvenCF) : lastVal b ≠ 0 :=
  b.property.getLast_ne_zero

private noncomputable def setB (c : ℕ) (σ : ℤ) : Finset PosHeadEvenCF :=
  (sigSet c σ).filter (fun b ↦ 2 ≤ (lastVal b).natAbs)

private noncomputable def setL2 (c : ℕ) (σ : ℤ) : Finset PosHeadEvenCF :=
  (sigSet c σ).filter (fun b ↦ (lastVal b).natAbs = 1 ∧ b.val.length = 2)

private noncomputable def setA' (c : ℕ) (σ : ℤ) : Finset PosHeadEvenCF :=
  (sigSet c σ).filter (fun b ↦ (lastVal b).natAbs = 1 ∧ 4 ≤ b.val.length)

private theorem card_sigSet_partition (c : ℕ) (σ : ℤ) :
    (sigSet c σ).card = (setB c σ).card + (setL2 c σ).card + (setA' c σ).card := by
  have hunion : sigSet c σ = setB c σ ∪ (setL2 c σ ∪ setA' c σ) := by
    ext b
    simp only [setB, setL2, setA', Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      have hy : 1 ≤ (lastVal b).natAbs := Int.natAbs_pos.mpr (lastVal_ne_zero b)
      by_cases h2 : 2 ≤ (lastVal b).natAbs
      · exact Or.inl ⟨hb, h2⟩
      · have h1 : (lastVal b).natAbs = 1 := by omega
        have hpos : 0 < b.val.length := List.length_pos_of_ne_nil b.property.ne_nil
        rcases b.property.even_length with ⟨k, hk⟩
        by_cases hl : b.val.length = 2
        · exact Or.inr (Or.inl ⟨hb, h1, hl⟩)
        · exact Or.inr (Or.inr ⟨hb, h1, by omega⟩)
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hd1 : Disjoint (setL2 c σ) (setA' c σ) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have h1' := (Finset.mem_filter.mp h1).2.2
    have h2' := (Finset.mem_filter.mp h2).2.2
    omega
  have hd2 : Disjoint (setB c σ) (setL2 c σ ∪ setA' c σ) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2a | h2b
    · have := (Finset.mem_filter.mp h2a).2.1; omega
    · have := (Finset.mem_filter.mp h2b).2.1; omega
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, add_assoc]

private def growLast (b : PosHeadEvenCF) : PosHeadEvenCF :=
  ⟨b.val.dropLast ++ [stepUp (lastVal b)], by
    rcases split_last_posHead b with ⟨p, y, hpne, hval, _, _, hynz, hlast⟩
    have hdrop : b.val.dropLast = p := by
      rw [hval, List.dropLast_append_of_ne_nil (by simp)]; simp
    have hlast' : lastVal b = y := hlast
    rw [hdrop, hlast']
    exact isPosHeadEvenCF_append_singleton_replace (hval ▸ b.property) hpne
      (stepUp_ne_zero hynz)⟩

private def shrinkLast (b : PosHeadEvenCF) (h2 : 2 ≤ (lastVal b).natAbs) : PosHeadEvenCF :=
  ⟨b.val.dropLast ++ [stepDown (lastVal b)], by
    rcases split_last_posHead b with ⟨p, y, hpne, hval, _, _, _, hlast⟩
    have hdrop : b.val.dropLast = p := by
      rw [hval, List.dropLast_append_of_ne_nil (by simp)]; simp
    have hlast' : lastVal b = y := hlast
    rw [hdrop, hlast']
    exact isPosHeadEvenCF_append_singleton_replace (hval ▸ b.property) hpne
      (stepDown_ne_zero (hlast' ▸ h2))⟩

private theorem evenCFCrossing_growLast (b : PosHeadEvenCF) :
    evenCFCrossing (growLast b).val = evenCFCrossing b.val + 2 := by
  rcases split_last_posHead b with ⟨p, y, hpne, hval, _, hpnz, hynz, hlast⟩
  have hdrop : b.val.dropLast = p := by
    rw [hval, List.dropLast_append_of_ne_nil (by simp)]; simp
  have hlast' : lastVal b = y := hlast
  change evenCFCrossing (b.val.dropLast ++ [stepUp (lastVal b)]) = _
  rw [hdrop, hlast', hval,
    evenCFCrossing_append_singleton hpne hpnz (stepUp_ne_zero hynz),
    evenCFCrossing_append_singleton hpne hpnz hynz,
    sign_stepUp hynz, natAbs_stepUp hynz]
  have hya : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hynz
  split_ifs <;> omega

private theorem evenCFSignature_growLast (b : PosHeadEvenCF) :
    evenCFSignature (growLast b).val = evenCFSignature b.val := by
  rcases split_last_posHead b with ⟨p, y, _, hval, _, _, hynz, hlast⟩
  have hdrop : b.val.dropLast = p := by
    rw [hval, List.dropLast_append_of_ne_nil (by simp)]; simp
  have hlast' : lastVal b = y := hlast
  change evenCFSignature (b.val.dropLast ++ [stepUp (lastVal b)]) = _
  rw [hdrop, hlast', hval, evenCFSignature_append_singleton, evenCFSignature_append_singleton,
    sign_stepUp hynz]

private theorem lastVal_growLast (b : PosHeadEvenCF) :
    lastVal (growLast b) = stepUp (lastVal b) := by
  dsimp [lastVal, growLast]
  exact List.getLast_append_singleton _

private theorem growLast_injective : Function.Injective growLast := by
  intro b₁ b₂ h
  have hv := congrArg Subtype.val h
  change b₁.val.dropLast ++ [stepUp (lastVal b₁)] =
    b₂.val.dropLast ++ [stepUp (lastVal b₂)] at hv
  have h12 := List.append_inj_right' hv rfl
  have hdrop := List.append_inj_left' hv rfl
  have hstep : stepUp (lastVal b₁) = stepUp (lastVal b₂) := List.singleton_injective h12
  have hlast : lastVal b₁ = lastVal b₂ := by
    have h1 := stepDown_stepUp (lastVal_ne_zero b₁)
    have h2 := stepDown_stepUp (lastVal_ne_zero b₂)
    rw [← h1, ← h2, hstep]
  apply Subtype.ext
  rw [← List.dropLast_append_getLast b₁.property.ne_nil,
    ← List.dropLast_append_getLast b₂.property.ne_nil, hdrop]
  exact congrArg (fun z ↦ b₂.val.dropLast ++ [z]) hlast

private theorem growLast_shrinkLast (b : PosHeadEvenCF) (h2 : 2 ≤ (lastVal b).natAbs) :
    growLast (shrinkLast b h2) = b := by
  apply Subtype.ext
  change (b.val.dropLast ++ [stepDown (lastVal b)]).dropLast ++
    [stepUp (lastVal (shrinkLast b h2))] = b.val
  have hlast : lastVal (shrinkLast b h2) = stepDown (lastVal b) := by
    dsimp [lastVal, shrinkLast]
    exact List.getLast_append_singleton _
  rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
    hlast, stepUp_stepDown h2]
  exact List.dropLast_append_getLast b.property.ne_nil

private theorem card_setB {c : ℕ} (hc : 2 ≤ c) (σ : ℤ) :
    (setB c σ).card = sigCount (c - 2) σ := by
  rw [← card_sigSet]
  symm
  refine Finset.card_bij (fun b _ ↦ growLast b) ?_ ?_ ?_
  · intro b hb
    rcases mem_sigSet_iff.mp hb with ⟨hcross, hsig⟩
    rw [setB, Finset.mem_filter, mem_sigSet_iff, evenCFCrossing_growLast,
      evenCFSignature_growLast, lastVal_growLast, natAbs_stepUp (lastVal_ne_zero b)]
    have h1 : 1 ≤ (lastVal b).natAbs := Int.natAbs_pos.mpr (lastVal_ne_zero b)
    exact ⟨⟨by omega, hsig⟩, by omega⟩
  · intro b₁ _ b₂ _ h
    exact growLast_injective h
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbs, h2⟩
    rcases mem_sigSet_iff.mp hbs with ⟨hcross, hsig⟩
    refine ⟨shrinkLast b h2, ?_, growLast_shrinkLast b h2⟩
    rw [mem_sigSet_iff]
    have hg := evenCFCrossing_growLast (shrinkLast b h2)
    have hsg := evenCFSignature_growLast (shrinkLast b h2)
    rw [growLast_shrinkLast b h2] at hg hsg
    exact ⟨by omega, by omega⟩

private theorem card_setL2_step {c : ℕ} (hc : 5 ≤ c) (σ : ℤ) :
    (setL2 c σ).card = (setL2 (c - 2) σ).card := by
  symm
  let f : PosHeadEvenCF → PosHeadEvenCF := fun b ↦
    ⟨(b.val.head b.property.ne_nil + 1) :: b.val.tail, by
      rcases isPosHeadEvenCF_iff.mp b.property with ⟨heven, a, t, hval, ha, ht⟩
      rw [isPosHeadEvenCF_iff]
      refine ⟨by simpa [hval] using heven, a + 1, t, ?_, by omega, ht⟩
      simp [hval]⟩
  have hf_pair : ∀ (b : PosHeadEvenCF) (a y : ℤ), b.val = [a, y] → (f b).val = [a + 1, y] := by
    intro b a y hv; dsimp [f]; simp [hv]
  refine Finset.card_bij (fun b _ ↦ f b) ?_ ?_ ?_
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbs, hlast1, hlen2⟩
    rcases mem_sigSet_iff.mp hbs with ⟨hcross, hsig⟩
    rcases eq_pair_of_length_two hlen2 with ⟨a, y, hval, ha, hy⟩
    have hfval := hf_pair b a y hval
    rw [setL2, Finset.mem_filter, mem_sigSet_iff]
    refine ⟨⟨?_, ?_⟩, ?_, by simp [hfval]⟩
    · rw [hfval, evenCFCrossing_pair (by omega) hy, show (a + 1).natAbs = a.natAbs + 1 by omega]
      rw [hval, evenCFCrossing_pair ha hy] at hcross
      have hya : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy
      split_ifs at hcross ⊢ <;> omega
    · rw [hfval, evenCFSignature_pair (by omega)]
      rwa [hval, evenCFSignature_pair ha] at hsig
    · have hl1 : lastVal b = y := by dsimp [lastVal]; simp [hval]
      have hl2 : lastVal (f b) = y := by dsimp [lastVal]; simp [hfval]
      rwa [hl2, ← hl1]
  · intro b₁ hb₁ b₂ hb₂ heq
    rcases eq_pair_of_length_two (Finset.mem_filter.mp hb₁).2.2 with ⟨a₁, y₁, hv₁, _, _⟩
    rcases eq_pair_of_length_two (Finset.mem_filter.mp hb₂).2.2 with ⟨a₂, y₂, hv₂, _, _⟩
    have hval := congrArg Subtype.val heq
    rw [hf_pair b₁ a₁ y₁ hv₁, hf_pair b₂ a₂ y₂ hv₂] at hval
    injection hval with h1 h2
    exact Subtype.ext (by rw [hv₁, hv₂, List.singleton_injective h2, show a₁ = a₂ by omega])
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbs, hlast1, hlen2⟩
    rcases mem_sigSet_iff.mp hbs with ⟨hcross, hsig⟩
    rcases eq_pair_of_length_two hlen2 with ⟨a, y, hval, ha, hy⟩
    have hyabs : y.natAbs = 1 := (show lastVal b = y by dsimp [lastVal]; simp [hval]) ▸ hlast1
    rw [hval, evenCFCrossing_pair ha hy] at hcross
    have ha2 : 2 ≤ a := by split_ifs at hcross <;> omega
    let b' : PosHeadEvenCF := ⟨[a - 1, y], isPosHeadEvenCF_pair (by omega) hy⟩
    refine ⟨b', ?_, Subtype.ext ?_⟩
    · rw [setL2, Finset.mem_filter, mem_sigSet_iff]
      refine ⟨⟨?_, ?_⟩, ?_, rfl⟩
      · change evenCFCrossing [a - 1, y] = c - 2
        rw [evenCFCrossing_pair (by omega) hy, show (a - 1).natAbs = a.natAbs - 1 by omega]
        split_ifs at hcross ⊢ <;> omega
      · change evenCFSignature [a - 1, y] = σ
        rw [evenCFSignature_pair (by omega)]
        rwa [hval, evenCFSignature_pair ha] at hsig
      · change ([a - 1, y].getLast _).natAbs = 1; simpa using hyabs
    · rw [hf_pair b' (a - 1) y rfl, hval, show a - 1 + 1 = a by omega]

private theorem isPosHeadEvenCF_append_pair (b' : PosHeadEvenCF) {x y : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) : IsPosHeadEvenCF (b'.val ++ [x, y]) := by
  rw [isPosHeadEvenCF_iff]
  rcases isPosHeadEvenCF_iff.mp b'.property with ⟨heven, a, t, hval, ha, ht⟩
  refine ⟨?_, a, t ++ [x, y], by simp [hval], ha, ?_⟩
  · rcases heven with ⟨k, hk⟩
    exact ⟨k + 1, by simp; omega⟩
  · intro z hz
    rcases List.mem_append.mp hz with hzt | hzxy
    · exact ht z hzt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzxy
      rcases hzxy with rfl | rfl <;> assumption

private def appendPair (b' : PosHeadEvenCF) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    PosHeadEvenCF :=
  ⟨b'.val ++ [x, y], isPosHeadEvenCF_append_pair b' hx hy⟩

private theorem evenCFCrossing_append_pair (b' : PosHeadEvenCF) {x y : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    evenCFCrossing (b'.val ++ [x, y]) =
      evenCFCrossing b'.val + 2 * x.natAbs + 2 * y.natAbs -
        (if Int.sign (lastVal b') = Int.sign x then 1 else 0) -
        (if Int.sign x = Int.sign y then 1 else 0) := by
  have h1 : b'.val ++ [x, y] = (b'.val ++ [x]) ++ [y] := by simp
  have hne1 : b'.val ++ [x] ≠ [] := by simp
  have hnz1 : ∀ z ∈ b'.val ++ [x], z ≠ 0 := by
    intro z hz
    rcases List.mem_append.mp hz with hzb | hzx
    · exact b'.property.mem_ne_zero hzb
    · rw [List.mem_singleton.mp hzx]; exact hx
  have hgl : (b'.val ++ [x]).getLast hne1 = x := List.getLast_append_singleton _
  rw [h1, evenCFCrossing_append_singleton hne1 hnz1 hy, hgl,
    evenCFCrossing_append_singleton b'.property.ne_nil
      (fun z hz ↦ b'.property.mem_ne_zero hz) hx]
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy
  dsimp [lastVal]
  by_cases ha : Int.sign (b'.val.getLast b'.property.ne_nil) = Int.sign x
  · simp only [ha, ↓reduceIte]
    by_cases hb : Int.sign x = Int.sign y <;> simp only [hb, ↓reduceIte] <;> omega
  · simp only [ha, ↓reduceIte]
    by_cases hb : Int.sign x = Int.sign y <;> simp only [hb, ↓reduceIte] <;> omega

private theorem evenCFSignature_append_pair (b' : PosHeadEvenCF) (x y : ℤ) :
    evenCFSignature (b'.val ++ [x, y]) = evenCFSignature b'.val + Int.sign x + Int.sign y := by
  rw [evenCFSignature_append, evenCFSignature_cons, evenCFSignature_cons, evenCFSignature_nil,
    add_zero, add_assoc]

private theorem split_tail2 (b : PosHeadEvenCF) (hlen : 4 ≤ b.val.length) :
    ∃ (b' : PosHeadEvenCF) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0),
      b = appendPair b' hx hy := by
  set p := b.val.take (b.val.length - 2)
  set q := b.val.drop (b.val.length - 2)
  have htake_len : p.length = b.val.length - 2 := by rw [List.length_take]; omega
  have hdrop_len : q.length = 2 := by rw [List.length_drop]; omega
  have hsplit : b.val = p ++ q := (List.take_append_drop (b.val.length - 2) b.val).symm
  rcases hq : q with _ | ⟨x, _ | ⟨y, _ | ⟨z, w⟩⟩⟩
  · rw [hq] at hdrop_len; simp at hdrop_len
  · rw [hq] at hdrop_len; simp at hdrop_len
  · have hp_ne : p ≠ [] := by
      intro hp0; rw [hp0] at htake_len; simp at htake_len; omega
    have hp_even : Even p.length := by
      rcases b.property.even_length with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    have hp_nz : ∀ u ∈ p, u ≠ 0 := fun u hu ↦
      b.property.mem_ne_zero (hsplit ▸ List.mem_append_left q hu)
    have hp_head : 0 < p.head hp_ne := by
      have hh : b.val.head b.property.ne_nil = p.head hp_ne := by
        have : (p ++ q).head (List.append_ne_nil_of_left_ne_nil hp_ne q) = p.head hp_ne :=
          List.head_append_of_ne_nil hp_ne
        simpa [hsplit] using this
      rw [← hh]
      exact b.property.head_pos
    have hp_pos : IsPosHeadEvenCF p := by
      rw [isPosHeadEvenCF_def, isNonzeroEvenCF_iff]
      exact ⟨⟨hp_even, hp_ne, hp_nz⟩, hp_ne, hp_head⟩
    have hx : x ≠ 0 := b.property.mem_ne_zero (hsplit ▸ List.mem_append_right p (by simp [hq]))
    have hy : y ≠ 0 := b.property.mem_ne_zero (hsplit ▸ List.mem_append_right p (by simp [hq]))
    refine ⟨⟨p, hp_pos⟩, x, y, hx, hy, Subtype.ext ?_⟩
    simpa [appendPair, hq] using hsplit
  · rw [hq] at hdrop_len; simp at hdrop_len

private def penultVal (b : PosHeadEvenCF) : ℤ :=
  b.val.dropLast.getLastD 0

private theorem dropLast_append_pair (l : List ℤ) (x y : ℤ) :
    (l ++ [x, y]).dropLast = l ++ [x] := by
  rw [show l ++ [x, y] = (l ++ [x]) ++ [y] by simp,
    List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]

private theorem penultVal_appendPair (b' : PosHeadEvenCF) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    penultVal (appendPair b' hx hy) = x := by
  dsimp [penultVal, appendPair]
  rw [dropLast_append_pair, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (by simp)]
  simp

private theorem lastVal_appendPair (b' : PosHeadEvenCF) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    lastVal (appendPair b' hx hy) = y := by
  dsimp [lastVal, appendPair]
  rw [List.getLast_append_of_ne_nil _ (by simp)]
  rfl

private theorem appendPair_injective {b₁ b₂ : PosHeadEvenCF} {x₁ y₁ x₂ y₂ : ℤ}
    {hx₁ : x₁ ≠ 0} {hy₁ : y₁ ≠ 0} {hx₂ : x₂ ≠ 0} {hy₂ : y₂ ≠ 0}
    (h : appendPair b₁ hx₁ hy₁ = appendPair b₂ hx₂ hy₂) :
    b₁ = b₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  have hv := congrArg Subtype.val h
  change b₁.val ++ [x₁, y₁] = b₂.val ++ [x₂, y₂] at hv
  have hL := List.append_inj_left' hv rfl
  have hR := List.append_inj_right' hv rfl
  injection hR with hx hy'
  exact ⟨Subtype.ext hL, hx, List.singleton_injective hy'⟩

private noncomputable def setA'Ge2 (c : ℕ) (σ : ℤ) : Finset PosHeadEvenCF :=
  (setA' c σ).filter (fun b ↦ 2 ≤ (penultVal b).natAbs)

private noncomputable def setA'Pos1 (c : ℕ) (σ : ℤ) : Finset PosHeadEvenCF :=
  (setA' c σ).filter (fun b ↦ penultVal b = 1)

private noncomputable def setA'Neg1 (c : ℕ) (σ : ℤ) : Finset PosHeadEvenCF :=
  (setA' c σ).filter (fun b ↦ penultVal b = -1)

private theorem card_setA'_partition (c : ℕ) (σ : ℤ) :
    (setA' c σ).card = (setA'Ge2 c σ).card + (setA'Pos1 c σ).card + (setA'Neg1 c σ).card := by
  have hunion : setA' c σ = setA'Ge2 c σ ∪ (setA'Pos1 c σ ∪ setA'Neg1 c σ) := by
    ext b
    simp only [setA'Ge2, setA'Pos1, setA'Neg1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      have hlen : 4 ≤ b.val.length := (Finset.mem_filter.mp hb).2.2
      rcases split_tail2 b hlen with ⟨b', x, y, hx, hy, rfl⟩
      rw [penultVal_appendPair]
      by_cases h2 : 2 ≤ x.natAbs
      · exact Or.inl ⟨hb, h2⟩
      · have h1 : x = 1 ∨ x = -1 := by omega
        rcases h1 with rfl | rfl
        · exact Or.inr (Or.inl ⟨hb, rfl⟩)
        · exact Or.inr (Or.inr ⟨hb, rfl⟩)
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hd1 : Disjoint (setA'Pos1 c σ) (setA'Neg1 c σ) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hd2 : Disjoint (setA'Ge2 c σ) (setA'Pos1 c σ ∪ setA'Neg1 c σ) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2a | h2b
    · have := (Finset.mem_filter.mp h2a).2; omega
    · have := (Finset.mem_filter.mp h2b).2; omega
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, add_assoc]

private def growPenult (b : PosHeadEvenCF) : PosHeadEvenCF :=
  if h : 4 ≤ b.val.length then
    ⟨b.val.dropLast.dropLast ++ [stepUp (penultVal b), lastVal b], by
      rcases split_tail2 b h with ⟨b', x, y, hx, hy, rfl⟩
      have hd : (appendPair b' hx hy).val.dropLast.dropLast = b'.val := by
        change (b'.val ++ [x, y]).dropLast.dropLast = b'.val
        rw [dropLast_append_pair, List.dropLast_append_of_ne_nil (by simp),
          List.dropLast_singleton, List.append_nil]
      rw [hd, penultVal_appendPair, lastVal_appendPair]
      exact isPosHeadEvenCF_append_pair b' (stepUp_ne_zero hx) hy⟩
  else b

private theorem growPenult_appendPair (b' : PosHeadEvenCF) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    growPenult (appendPair b' hx hy) = appendPair b' (stepUp_ne_zero hx) hy := by
  have hlen : 4 ≤ (appendPair b' hx hy).val.length := by
    have hpos : 0 < b'.val.length := List.length_pos_of_ne_nil b'.property.ne_nil
    rcases b'.property.even_length with ⟨k, hk⟩
    change 4 ≤ (b'.val ++ [x, y]).length
    simp; omega
  apply Subtype.ext
  have hval : (growPenult (appendPair b' hx hy)).val =
      (appendPair b' hx hy).val.dropLast.dropLast ++
        [stepUp (penultVal (appendPair b' hx hy)), lastVal (appendPair b' hx hy)] := by
    dsimp [growPenult]
    split_ifs
    rfl
  rw [hval]
  change (b'.val ++ [x, y]).dropLast.dropLast ++
    [stepUp (penultVal (appendPair b' hx hy)), lastVal (appendPair b' hx hy)] =
    b'.val ++ [stepUp x, y]
  rw [dropLast_append_pair, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
    List.append_nil, penultVal_appendPair, lastVal_appendPair]

private theorem card_setA'Ge2 {c : ℕ} (hc : 2 ≤ c) (σ : ℤ) :
    (setA'Ge2 c σ).card = (setA' (c - 2) σ).card := by
  symm
  refine Finset.card_bij (fun b _ ↦ growPenult b) ?_ ?_ ?_
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbs, hlast1, hlen⟩
    rcases mem_sigSet_iff.mp hbs with ⟨hcross, hsig⟩
    rcases split_tail2 b hlen with ⟨b', x, y, hx, hy, rfl⟩
    rw [growPenult_appendPair]
    rw [setA'Ge2, Finset.mem_filter, setA', Finset.mem_filter, mem_sigSet_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · change evenCFCrossing (b'.val ++ [stepUp x, y]) = c
      rw [evenCFCrossing_append_pair b' (stepUp_ne_zero hx) hy, sign_stepUp hx, natAbs_stepUp hx]
      change evenCFCrossing (b'.val ++ [x, y]) = c - 2 at hcross
      rw [evenCFCrossing_append_pair b' hx hy] at hcross
      have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
      have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy
      split_ifs at hcross ⊢ <;> omega
    · change evenCFSignature (b'.val ++ [stepUp x, y]) = σ
      rw [evenCFSignature_append_pair, sign_stepUp hx]
      change evenCFSignature (b'.val ++ [x, y]) = σ at hsig
      rw [evenCFSignature_append_pair] at hsig
      exact hsig
    · rw [lastVal_appendPair]
      rwa [lastVal_appendPair] at hlast1
    · change 4 ≤ (b'.val ++ [stepUp x, y]).length
      change 4 ≤ (b'.val ++ [x, y]).length at hlen
      simpa using hlen
    · rw [penultVal_appendPair, natAbs_stepUp hx]
      have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
      omega
  · intro b₁ hb₁ b₂ hb₂ heq
    have hl1 : 4 ≤ b₁.val.length := (Finset.mem_filter.mp hb₁).2.2
    have hl2 : 4 ≤ b₂.val.length := (Finset.mem_filter.mp hb₂).2.2
    rcases split_tail2 b₁ hl1 with ⟨b₁', x₁, y₁, hx₁, hy₁, rfl⟩
    rcases split_tail2 b₂ hl2 with ⟨b₂', x₂, y₂, hx₂, hy₂, rfl⟩
    rw [growPenult_appendPair, growPenult_appendPair] at heq
    rcases appendPair_injective heq with ⟨rfl, hx_eq, rfl⟩
    have hx : x₁ = x₂ := by
      rw [← stepDown_stepUp hx₁, ← stepDown_stepUp hx₂, hx_eq]
    subst hx
    rfl
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbA, hpen2⟩
    rcases Finset.mem_filter.mp hbA with ⟨hbs, hlast1, hlen⟩
    rcases mem_sigSet_iff.mp hbs with ⟨hcross, hsig⟩
    rcases split_tail2 b hlen with ⟨b', x, y, hx, hy, rfl⟩
    rw [penultVal_appendPair] at hpen2
    refine ⟨appendPair b' (stepDown_ne_zero hpen2) hy, ?_, ?_⟩
    · rw [setA', Finset.mem_filter, mem_sigSet_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · change evenCFCrossing (b'.val ++ [stepDown x, y]) = c - 2
        rw [evenCFCrossing_append_pair b' (stepDown_ne_zero hpen2) hy,
          sign_stepDown hpen2, natAbs_stepDown hpen2]
        change evenCFCrossing (b'.val ++ [x, y]) = c at hcross
        rw [evenCFCrossing_append_pair b' hx hy] at hcross
        have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy
        split_ifs at hcross ⊢ <;> omega
      · change evenCFSignature (b'.val ++ [stepDown x, y]) = σ
        rw [evenCFSignature_append_pair, sign_stepDown hpen2]
        change evenCFSignature (b'.val ++ [x, y]) = σ at hsig
        rw [evenCFSignature_append_pair] at hsig
        exact hsig
      · rw [lastVal_appendPair]
        rwa [lastVal_appendPair] at hlast1
      · change 4 ≤ (b'.val ++ [stepDown x, y]).length
        change 4 ≤ (b'.val ++ [x, y]).length at hlen
        simpa using hlen
    · rw [growPenult_appendPair]
      apply Subtype.ext
      change b'.val ++ [stepUp (stepDown x), y] = b'.val ++ [x, y]
      rw [stepUp_stepDown hpen2]

private theorem card_setA'_unit {c : ℕ} (hc : 5 ≤ c) (σ x y : ℤ)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hpar : (y = 1 ∧ Odd c) ∨ (y = -1 ∧ Even c)) :
    ((setA' c σ).filter (fun b ↦ penultVal b = x)).card =
      if x = y then
        sigCount (c - 2) (σ - 2 * x) + sigCount (c - 3) (σ - 2 * x)
      else
        sigCount (c - 3) σ + sigCount (c - 4) σ := by
  have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> omega
  have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> omega
  have hxs : Int.sign x = x := by
    rcases hx with rfl | rfl
    · exact Int.sign_eq_one_of_pos (by omega)
    · exact Int.sign_eq_neg_one_of_neg (by omega)
  have hys : Int.sign y = y := by
    rcases hy with rfl | rfl
    · exact Int.sign_eq_one_of_pos (by omega)
    · exact Int.sign_eq_neg_one_of_neg (by omega)
  have hxa : x.natAbs = 1 := by rcases hx with rfl | rfl <;> decide
  have hya : y.natAbs = 1 := by rcases hy with rfl | rfl <;> decide
  have hlast_eq : ∀ b ∈ setA' c σ, lastVal b = y := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbs, hl1, _⟩
    have hcr := (mem_sigSet_iff.mp hbs).1
    rcases hpar with ⟨rfl, hodd⟩ | ⟨rfl, hev⟩
    · have hpos : 0 < lastVal b :=
        (odd_evenCFCrossing_iff_getLast_pos b.property).mp (hcr.symm ▸ hodd)
      omega
    · have hneg : lastVal b < 0 :=
        (even_evenCFCrossing_iff_getLast_neg b.property).mp (hcr.symm ▸ hev)
      omega
  have hcross_eq : ∀ b' : PosHeadEvenCF,
      evenCFCrossing (appendPair b' hx0 hy0).val =
        evenCFCrossing b'.val + (if x = y then 3 else 4) -
          (if Int.sign (lastVal b') = x then 1 else 0) := by
    intro b'
    change evenCFCrossing (b'.val ++ [x, y]) = _
    rw [evenCFCrossing_append_pair b' hx0 hy0, hxs, hys, hxa, hya]
    split_ifs <;> omega
  have hsig_eq : ∀ b' : PosHeadEvenCF,
      evenCFSignature (appendPair b' hx0 hy0).val =
        evenCFSignature b'.val + (if x = y then 2 * x else 0) := by
    intro b'
    change evenCFSignature (b'.val ++ [x, y]) = _
    rw [evenCFSignature_append_pair, hxs, hys]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp <;> ring
  have hsign_iff : ∀ b' : PosHeadEvenCF,
      Int.sign (lastVal b') = x ↔
        (if x = 1 then Odd (evenCFCrossing b'.val) else Even (evenCFCrossing b'.val)) := by
    intro b'
    rcases hx with rfl | rfl
    · simp only [↓reduceIte, odd_evenCFCrossing_iff_getLast_pos b'.property]
      dsimp [lastVal]
      constructor
      · intro h
        by_contra hle
        have hneg : b'.val.getLast b'.property.ne_nil < 0 :=
          lt_of_le_of_ne (not_lt.mp hle) b'.property.getLast_ne_zero
        rw [Int.sign_eq_neg_one_of_neg hneg] at h
        omega
      · intro hpos
        exact Int.sign_eq_one_of_pos hpos
    · have hne : (-1 : ℤ) ≠ 1 := by omega
      simp only [hne, ↓reduceIte, even_evenCFCrossing_iff_getLast_neg b'.property]
      dsimp [lastVal]
      constructor
      · intro h
        by_contra hge
        have hpos : 0 < b'.val.getLast b'.property.ne_nil :=
          lt_of_le_of_ne (not_lt.mp hge) b'.property.getLast_ne_zero.symm
        rw [Int.sign_eq_one_of_pos hpos] at h
        omega
      · intro hneg
        exact Int.sign_eq_neg_one_of_neg hneg
  let c1 : ℕ := if x = y then c - 2 else c - 3
  let c2 : ℕ := if x = y then c - 3 else c - 4
  let σ' : ℤ := if x = y then σ - 2 * x else σ
  have hc12 : c1 ≠ c2 := by dsimp [c1, c2]; split_ifs <;> omega
  have hdisj : Disjoint (sigSet c1 σ') (sigSet c2 σ') := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    exact hc12 ((mem_sigSet_iff.mp h1).1.symm.trans (mem_sigSet_iff.mp h2).1)
  have htarget :
      (if x = y then sigCount (c - 2) (σ - 2 * x) + sigCount (c - 3) (σ - 2 * x)
       else sigCount (c - 3) σ + sigCount (c - 4) σ) =
      (sigSet c1 σ' ∪ sigSet c2 σ').card := by
    rw [Finset.card_union_of_disjoint hdisj, card_sigSet, card_sigSet]
    dsimp [c1, c2, σ']
    split_ifs <;> rfl
  rw [htarget]
  symm
  refine Finset.card_bij (fun b' _ ↦ appendPair b' hx0 hy0) ?_ ?_ ?_
  · intro b' hb'
    rw [Finset.mem_filter, setA', Finset.mem_filter, mem_sigSet_iff,
      penultVal_appendPair, lastVal_appendPair, hcross_eq, hsig_eq]
    have hlen4 : 4 ≤ (appendPair b' hx0 hy0).val.length := by
      have hpos : 0 < b'.val.length := List.length_pos_of_ne_nil b'.property.ne_nil
      rcases b'.property.even_length with ⟨k, hk⟩
      change 4 ≤ (b'.val ++ [x, y]).length
      simp; omega
    refine ⟨⟨⟨?_, ?_⟩, hya, hlen4⟩, rfl⟩
    · rcases Finset.mem_union.mp hb' with h1 | h2
      · have hcr := (mem_sigSet_iff.mp h1).1
        have hmatch : Int.sign (lastVal b') = x := by
          rw [hsign_iff, hcr]
          dsimp [c1]
          rcases hx with rfl | rfl <;> rcases hpar with ⟨rfl, hodd⟩ | ⟨rfl, hev⟩ <;>
            simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by omega, show (1 : ℤ) ≠ -1 by omega]
          · rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          · rcases hev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
          · rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          · rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        simp only [hmatch, ↓reduceIte, hcr]
        dsimp [c1]
        split_ifs <;> omega
      · have hcr := (mem_sigSet_iff.mp h2).1
        have hnomatch : Int.sign (lastVal b') ≠ x := by
          rw [ne_eq, hsign_iff, hcr]
          dsimp [c2]
          rcases hx with rfl | rfl <;> rcases hpar with ⟨rfl, hodd⟩ | ⟨rfl, hev⟩ <;>
            simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by omega, show (1 : ℤ) ≠ -1 by omega]
          · exact Nat.not_odd_iff_even.mpr (by rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
          · exact Nat.not_odd_iff_even.mpr (by rcases hev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩)
          · exact Nat.not_even_iff_odd.mpr (by rcases hodd with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩)
          · exact Nat.not_even_iff_odd.mpr (by rcases hev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩)
        simp only [hnomatch, ↓reduceIte, Nat.sub_zero, hcr]
        dsimp [c2]
        split_ifs <;> omega
    · rcases Finset.mem_union.mp hb' with h1 | h2
      · have hs := (mem_sigSet_iff.mp h1).2
        dsimp [σ'] at hs
        split_ifs at hs ⊢ <;> omega
      · have hs := (mem_sigSet_iff.mp h2).2
        dsimp [σ'] at hs
        split_ifs at hs ⊢ <;> omega
  · intro b₁ _ b₂ _ h
    exact (appendPair_injective h).1
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbA, hpen⟩
    have hly : lastVal b = y := hlast_eq b hbA
    rcases Finset.mem_filter.mp hbA with ⟨hbs, _, hlen⟩
    rcases mem_sigSet_iff.mp hbs with ⟨hcross, hsig⟩
    rcases split_tail2 b hlen with ⟨b', x', y', hx', hy', rfl⟩
    rw [penultVal_appendPair] at hpen
    rw [lastVal_appendPair] at hly
    subst x'; subst y'
    have hcr := hcross_eq b'
    have hsg := hsig_eq b'
    rw [hcross] at hcr
    rw [hsig] at hsg
    refine ⟨b', ?_, Subtype.ext rfl⟩
    rw [Finset.mem_union, mem_sigSet_iff, mem_sigSet_iff]
    by_cases hm : Int.sign (lastVal b') = x
    · left
      simp only [hm, ↓reduceIte] at hcr
      dsimp [c1, σ']
      refine ⟨?_, ?_⟩
      · split_ifs at hcr ⊢ <;> omega
      · split_ifs at hsg ⊢ <;> omega
    · right
      simp only [hm, ↓reduceIte, Nat.sub_zero] at hcr
      dsimp [c2, σ']
      refine ⟨?_, ?_⟩
      · split_ifs at hcr ⊢ <;> omega
      · split_ifs at hsg ⊢ <;> omega

/-- Two-step tail-decomposition recurrence for odd crossing numbers `c ≥ 5`. -/
theorem sigCount_odd_two_step {c : ℕ} (hc : 5 ≤ c) (hodd : Odd c) (σ : ℤ) :
    sigCount c σ =
      2 * sigCount (c - 2) σ + sigCount (c - 2) (σ - 2) +
        sigCount (c - 3) σ + sigCount (c - 3) (σ - 2) := by
  have hpart := card_sigSet_partition c σ
  have hpart2 := card_sigSet_partition (c - 2) σ
  have hB := card_setB (by omega : 2 ≤ c) σ
  have hB2 := card_setB (by omega : 2 ≤ c - 2) σ
  have hL2 := card_setL2_step hc σ
  have hA' := card_setA'_partition c σ
  have hGe2 := card_setA'Ge2 (by omega : 2 ≤ c) σ
  have hPos1 : (setA'Pos1 c σ).card =
      sigCount (c - 2) (σ - 2) + sigCount (c - 3) (σ - 2) := by
    have h := card_setA'_unit hc σ 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl ⟨rfl, hodd⟩)
    simpa [setA'Pos1] using h
  have hNeg1 : (setA'Neg1 c σ).card = sigCount (c - 3) σ + sigCount (c - 4) σ := by
    have h := card_setA'_unit hc σ (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl ⟨rfl, hodd⟩)
    simpa [setA'Neg1] using h
  rw [card_sigSet] at hpart hpart2
  have hc4 : c - 2 - 2 = c - 4 := by omega
  rw [hc4] at hB2
  omega

/-- Two-step tail-decomposition recurrence for even crossing numbers `c ≥ 6`. -/
theorem sigCount_even_two_step {c : ℕ} (hc : 6 ≤ c) (heven : Even c) (σ : ℤ) :
    sigCount c σ =
      2 * sigCount (c - 2) σ + sigCount (c - 2) (σ + 2) +
        sigCount (c - 3) σ + sigCount (c - 3) (σ + 2) := by
  have hpart := card_sigSet_partition c σ
  have hpart2 := card_sigSet_partition (c - 2) σ
  have hB := card_setB (by omega : 2 ≤ c) σ
  have hB2 := card_setB (by omega : 2 ≤ c - 2) σ
  have hL2 := card_setL2_step (by omega : 5 ≤ c) σ
  have hA' := card_setA'_partition c σ
  have hGe2 := card_setA'Ge2 (by omega : 2 ≤ c) σ
  have hPos1 : (setA'Pos1 c σ).card = sigCount (c - 3) σ + sigCount (c - 4) σ := by
    have h := card_setA'_unit (by omega : 5 ≤ c) σ 1 (-1)
      (Or.inl rfl) (Or.inr rfl) (Or.inr ⟨rfl, heven⟩)
    simpa [setA'Pos1] using h
  have hNeg1 : (setA'Neg1 c σ).card =
      sigCount (c - 2) (σ + 2) + sigCount (c - 3) (σ + 2) := by
    have h := card_setA'_unit (by omega : 5 ≤ c) σ (-1) (-1)
      (Or.inr rfl) (Or.inr rfl) (Or.inr ⟨rfl, heven⟩)
    have h2 : σ - 2 * (-1 : ℤ) = σ + 2 := by ring
    simpa [setA'Neg1, h2] using h
  rw [card_sigSet] at hpart hpart2
  have hc4 : c - 2 - 2 = c - 4 := by omega
  rw [hc4] at hB2
  omega

/-! ### 4. One-Step Signature Recursions (Lemma 2.4) and Base Cases `c = 5, 6` -/

private theorem sigCount_rec_strong (c : ℕ) (hc : 3 ≤ c) :
    (Odd c → ∀ σ : ℤ,
      sigCount c σ = sigCount (c - 1) (σ - 2) + sigCount (c - 1) (σ - 4) +
        if σ = 2 then 1 else 0) ∧
    (Even c → ∀ σ : ℤ,
      (sigCount c σ : ℤ) = (sigCount (c - 1) (σ + 2) : ℤ) + (sigCount (c - 1) (σ + 4) : ℤ) -
        if σ = -2 then 1 else 0) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases hc3 : c = 3
    · subst hc3
      refine ⟨fun _ σ ↦ ?_, fun hev ↦ absurd hev (by decide)⟩
      rw [sigCount_three, sigCount_eq_zero_of_lt_three (by omega),
        sigCount_eq_zero_of_lt_three (by omega)]
      omega
    · by_cases hc4 : c = 4
      · subst hc4
        refine ⟨fun hodd ↦ absurd hodd (by decide), fun _ σ ↦ ?_⟩
        rw [sigCount_four, sigCount_three, sigCount_three]
        split_ifs <;> omega
      · have hc5 : 5 ≤ c := by omega
        have hih1 := ih (c - 1) (by omega) (by omega)
        have hih2 := ih (c - 2) (by omega) (by omega)
        refine ⟨fun hodd σ ↦ ?_, fun heven σ ↦ ?_⟩
        · have h2step := sigCount_odd_two_step hc5 hodd σ
          have hev1 : Even (c - 1) := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
          have hodd2 : Odd (c - 2) := by rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          have h1a := hih1.2 hev1 (σ - 2)
          have h1b := hih1.2 hev1 (σ - 4)
          have h2a := hih2.1 hodd2 (σ + 2)
          rw [show c - 1 - 1 = c - 2 by omega] at h1a h1b
          rw [show c - 2 - 1 = c - 3 by omega] at h2a
          rw [show σ - 2 + 2 = σ by ring, show σ - 2 + 4 = σ + 2 by ring] at h1a
          rw [show σ - 4 + 2 = σ - 2 by ring, show σ - 4 + 4 = σ by ring] at h1b
          rw [show σ + 2 - 2 = σ by ring, show σ + 2 - 4 = σ - 2 by ring] at h2a
          zify [h2step] at h2step h2a ⊢
          split_ifs at h1a h1b h2a ⊢ <;> omega
        · have hc6 : 6 ≤ c := by rcases heven with ⟨k, hk⟩; omega
          have h2step := sigCount_even_two_step hc6 heven σ
          have hodd1 : Odd (c - 1) := by rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          have hev2 : Even (c - 2) := by rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          have h1a := hih1.1 hodd1 (σ + 2)
          have h1b := hih1.1 hodd1 (σ + 4)
          have h2a := hih2.2 hev2 (σ - 2)
          rw [show c - 1 - 1 = c - 2 by omega] at h1a h1b
          rw [show c - 2 - 1 = c - 3 by omega] at h2a
          rw [show σ + 2 - 2 = σ by ring, show σ + 2 - 4 = σ - 2 by ring] at h1a
          rw [show σ + 4 - 2 = σ + 2 by ring, show σ + 4 - 4 = σ by ring] at h1b
          rw [show σ - 2 + 2 = σ by ring, show σ - 2 + 4 = σ + 2 by ring] at h2a
          zify [h2step] at h2step h1a h1b ⊢
          split_ifs at h1a h1b h2a ⊢ <;> omega

/-- One-step signature recursion for odd crossing numbers `c ≥ 4`. -/
theorem sigCount_rec_odd {c : ℕ} (hc : 4 ≤ c) (hodd : Odd c) (σ : ℤ) :
    sigCount c σ =
      sigCount (c - 1) (σ - 2) + sigCount (c - 1) (σ - 4) + if σ = 2 then 1 else 0 :=
  (sigCount_rec_strong c (by omega)).1 hodd σ

/-- One-step integer-valued signature recursion for even crossing numbers `c ≥ 4`. -/
theorem sigCount_rec_even_int {c : ℕ} (hc : 4 ≤ c) (heven : Even c) (σ : ℤ) :
    (sigCount c σ : ℤ) =
      (sigCount (c - 1) (σ + 2) : ℤ) + (sigCount (c - 1) (σ + 4) : ℤ) -
        if σ = -2 then 1 else 0 :=
  (sigCount_rec_strong c (by omega)).2 heven σ

/-- One-step natural-number signature recursion for even `c ≥ 4` and `σ ≠ -2`. -/
theorem sigCount_rec_even_ne {c : ℕ} (hc : 4 ≤ c) (heven : Even c) {σ : ℤ} (hσ : σ ≠ -2) :
    sigCount c σ = sigCount (c - 1) (σ + 2) + sigCount (c - 1) (σ + 4) := by
  have h := sigCount_rec_even_int hc heven σ
  simp only [hσ, ↓reduceIte, sub_zero] at h
  omega

/-- One-step natural-number signature recursion for even `c ≥ 4` at `σ = -2`. -/
theorem sigCount_rec_even_neg_two {c : ℕ} (hc : 4 ≤ c) (heven : Even c) :
    sigCount c (-2) + 1 = sigCount (c - 1) 0 + sigCount (c - 1) 2 := by
  have h := sigCount_rec_even_int hc heven (-2)
  norm_num at h
  omega

/-- Base case `c = 5`: exact signature counts. -/
theorem sigCount_five (σ : ℤ) :
    sigCount 5 σ = if σ = 2 then 2 else if σ = 4 then 1 else 0 := by
  have h := sigCount_rec_odd (c := 5) (by omega) ⟨2, rfl⟩ σ
  change sigCount 5 σ = sigCount 4 (σ - 2) + sigCount 4 (σ - 4) + (if σ = 2 then 1 else 0) at h
  rw [h, sigCount_four, sigCount_four]
  split_ifs <;> omega

/-- Base case `c = 6`: exact signature counts. -/
theorem sigCount_six (σ : ℤ) :
    sigCount 6 σ = if σ = -2 then 1 else if σ = 0 then 3 else if σ = 2 then 1 else 0 := by
  have h := sigCount_rec_even_int (c := 6) (by omega) ⟨3, rfl⟩ σ
  change (sigCount 6 σ : ℤ) =
    (sigCount 5 (σ + 2) : ℤ) + (sigCount 5 (σ + 4) : ℤ) - if σ = -2 then 1 else 0 at h
  rw [sigCount_five, sigCount_five] at h
  split_ifs at h ⊢ <;> omega

/-! ### 5. Jacobsthal Count and Closed Form for `|T(c)|` (Proposition 2.2) -/

private theorem sum_sigCount_Icc_eq_card {c : ℕ} {a b : ℤ}
    (ha : a ≤ -(c : ℤ)) (hb : (c : ℤ) ≤ b) :
    ∑ σ ∈ Finset.Icc a b, sigCount c σ = (twoBridgeSet c).card := by
  rw [← sum_sigCount_eq_card c]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc ha hb) ?_
  intro σ _ hnot
  rw [Finset.mem_Icc] at hnot
  exact sigCount_eq_zero_of_lt_natAbs (by omega)

private theorem sum_sigCount_shift_Icc {c : ℕ} {M d : ℤ}
    (hM1 : (c : ℤ) + d ≤ M) (hM2 : (c : ℤ) - d ≤ M) :
    ∑ σ ∈ Finset.Icc (-M) M, sigCount c (σ + d) = (twoBridgeSet c).card := by
  have hbij :
      ∑ σ ∈ Finset.Icc (-M) M, sigCount c (σ + d) =
        ∑ τ ∈ Finset.Icc (-M + d) (M + d), sigCount c τ := by
    refine Finset.sum_bij (fun σ _ ↦ σ + d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro σ hσ; rw [Finset.mem_Icc] at hσ ⊢; omega
    · intro σ₁ _ σ₂ _ h; omega
    · intro τ hτ; rw [Finset.mem_Icc] at hτ
      exact ⟨τ - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij]
  exact sum_sigCount_Icc_eq_card (by omega) (by omega)

/-- Odd-crossing cardinality recurrence `|T(c)| = 2 |T(c - 1)| + 1` for `c ≥ 4`. -/
theorem card_twoBridgeSet_odd_rec {c : ℕ} (hc : 4 ≤ c) (hodd : Odd c) :
    (twoBridgeSet c).card = 2 * (twoBridgeSet (c - 1)).card + 1 := by
  set M : ℤ := (c : ℤ) + 4
  have hL : ∑ σ ∈ Finset.Icc (-M) M, sigCount c σ = (twoBridgeSet c).card :=
    sum_sigCount_Icc_eq_card (by omega) (by omega)
  have hR1 : ∑ σ ∈ Finset.Icc (-M) M, sigCount (c - 1) (σ - 2) = (twoBridgeSet (c - 1)).card := by
    simpa [sub_eq_add_neg] using
      sum_sigCount_shift_Icc (c := c - 1) (M := M) (d := -2) (by omega) (by omega)
  have hR2 : ∑ σ ∈ Finset.Icc (-M) M, sigCount (c - 1) (σ - 4) = (twoBridgeSet (c - 1)).card := by
    simpa [sub_eq_add_neg] using
      sum_sigCount_shift_Icc (c := c - 1) (M := M) (d := -4) (by omega) (by omega)
  have hmem : (2 : ℤ) ∈ Finset.Icc (-M) M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hR3 : ∑ σ ∈ Finset.Icc (-M) M, (if σ = 2 then (1 : ℕ) else 0) = 1 := by simp [hmem]
  have hsum :
      ∑ σ ∈ Finset.Icc (-M) M, sigCount c σ =
        (∑ σ ∈ Finset.Icc (-M) M, sigCount (c - 1) (σ - 2)) +
          (∑ σ ∈ Finset.Icc (-M) M, sigCount (c - 1) (σ - 4)) +
          ∑ σ ∈ Finset.Icc (-M) M, (if σ = 2 then (1 : ℕ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ sigCount_rec_odd hc hodd σ
  rw [hL, hR1, hR2, hR3] at hsum
  omega

/-- Even-crossing cardinality recurrence `|T(c)| + 1 = 2 |T(c - 1)|` for `c ≥ 4`. -/
theorem card_twoBridgeSet_even_rec {c : ℕ} (hc : 4 ≤ c) (heven : Even c) :
    (twoBridgeSet c).card + 1 = 2 * (twoBridgeSet (c - 1)).card := by
  set M : ℤ := (c : ℤ) + 4
  have hL : ∑ σ ∈ Finset.Icc (-M) M, (sigCount c σ : ℤ) = ((twoBridgeSet c).card : ℤ) := by
    exact_mod_cast sum_sigCount_Icc_eq_card (c := c) (a := -M) (b := M) (by omega) (by omega)
  have hR1 : ∑ σ ∈ Finset.Icc (-M) M, (sigCount (c - 1) (σ + 2) : ℤ) =
      ((twoBridgeSet (c - 1)).card : ℤ) := by
    exact_mod_cast sum_sigCount_shift_Icc (c := c - 1) (M := M) (d := 2) (by omega) (by omega)
  have hR2 : ∑ σ ∈ Finset.Icc (-M) M, (sigCount (c - 1) (σ + 4) : ℤ) =
      ((twoBridgeSet (c - 1)).card : ℤ) := by
    exact_mod_cast sum_sigCount_shift_Icc (c := c - 1) (M := M) (d := 4) (by omega) (by omega)
  have hmem : (-2 : ℤ) ∈ Finset.Icc (-M) M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hR3 : ∑ σ ∈ Finset.Icc (-M) M, (if σ = -2 then (1 : ℤ) else 0) = 1 := by simp [hmem]
  have hsum :
      ∑ σ ∈ Finset.Icc (-M) M, (sigCount c σ : ℤ) =
        (∑ σ ∈ Finset.Icc (-M) M, (sigCount (c - 1) (σ + 2) : ℤ)) +
          (∑ σ ∈ Finset.Icc (-M) M, (sigCount (c - 1) (σ + 4) : ℤ)) -
          ∑ σ ∈ Finset.Icc (-M) M, (if σ = -2 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ sigCount_rec_even_int hc heven σ
  rw [hL, hR1, hR2, hR3] at hsum
  omega

/-- Base cardinality `|T(5)| = 3`. -/
theorem card_twoBridgeSet_five : (twoBridgeSet 5).card = 3 := by
  have h := card_twoBridgeSet_odd_rec (c := 5) (by omega) ⟨2, rfl⟩
  change (twoBridgeSet 5).card = 2 * (twoBridgeSet 4).card + 1 at h
  rw [card_twoBridgeSet_four] at h
  exact h

/-- Base cardinality `|T(6)| = 5`. -/
theorem card_twoBridgeSet_six : (twoBridgeSet 6).card = 5 := by
  have h := card_twoBridgeSet_even_rec (c := 6) (by omega) ⟨3, rfl⟩
  change (twoBridgeSet 6).card + 1 = 2 * (twoBridgeSet 5).card at h
  rw [card_twoBridgeSet_five] at h
  omega

private theorem jacobsthal_succ_int (n : ℕ) :
    (jacobsthal (n + 1) : ℤ) = 2 * (jacobsthal n : ℤ) + (-1 : ℤ) ^ n := by
  have h0 := three_mul_jacobsthal_int n
  have h1 := three_mul_jacobsthal_int (n + 1)
  have h3 : (3 : ℤ) * (jacobsthal (n + 1) : ℤ) =
      (3 : ℤ) * (2 * (jacobsthal n : ℤ) + (-1 : ℤ) ^ n) := by
    rw [h1]
    calc
      (2 : ℤ) ^ (n + 1) - (-1 : ℤ) ^ (n + 1)
          = 2 * ((2 : ℤ) ^ n - (-1 : ℤ) ^ n) + 3 * (-1 : ℤ) ^ n := by ring
      _ = 2 * ((3 : ℤ) * (jacobsthal n : ℤ)) + 3 * (-1 : ℤ) ^ n := by rw [← h0]
      _ = (3 : ℤ) * (2 * (jacobsthal n : ℤ) + (-1 : ℤ) ^ n) := by ring
  omega

/-- Cardinality of `T(c)` equals the Jacobsthal number `J(c - 2)` for all `c ≥ 2`. -/
theorem card_twoBridgeSet_eq_jacobsthal {c : ℕ} (hc : 2 ≤ c) :
    (twoBridgeSet c).card = jacobsthal (c - 2) := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases h1 : c = 1
    · subst h1
      rw [twoBridgeSet_eq_empty_of_lt_three (by omega), Finset.card_empty]
      simp [jacobsthal_zero]
    · by_cases h2 : c = 2
      · subst h2
        rw [card_twoBridgeSet_three]
        simp [jacobsthal_one]
      · have hc3 : 3 ≤ c := by omega
        have hih := ih (by omega)
        have hJ := jacobsthal_succ_int (c - 2)
        have hidx : c + 1 - 2 = c - 2 + 1 := by omega
        rw [hidx]
        rcases Nat.even_or_odd (c + 1) with heven | hodd
        · have hrec := card_twoBridgeSet_even_rec (by omega : 4 ≤ c + 1) heven
          have hsub : c + 1 - 1 = c := by omega
          rw [hsub, hih] at hrec
          have hodd_idx : Odd (c - 2) := by rcases heven with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
          rw [hodd_idx.neg_one_pow] at hJ
          omega
        · have hrec := card_twoBridgeSet_odd_rec (by omega : 4 ≤ c + 1) hodd
          have hsub : c + 1 - 1 = c := by omega
          rw [hsub, hih] at hrec
          have hev_idx : Even (c - 2) := by rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          rw [hev_idx.neg_one_pow] at hJ
          omega

/-- Closed-form integer identity `3 |T(c)| = 2 ^ (c - 2) - (-1) ^ c` for all `c ≥ 2`. -/
theorem card_twoBridgeSet_closed_form {c : ℕ} (hc : 2 ≤ c) :
    (3 : ℤ) * (twoBridgeSet c).card = 2 ^ (c - 2) - (-1 : ℤ) ^ c := by
  rw [card_twoBridgeSet_eq_jacobsthal hc, three_mul_jacobsthal_int]
  have hpow : (-1 : ℤ) ^ c = (-1 : ℤ) ^ (c - 2) := by
    have hc2 : c = (c - 2) + 2 := by omega
    conv_lhs => rw [hc2, pow_add]
    ring
  rw [hpow]

/-- Two-term linear recurrence `|T(c)| = |T(c - 1)| + 2 |T(c - 2)|` for all `c ≥ 4`. -/
theorem card_twoBridgeSet_rec {c : ℕ} (hc : 4 ≤ c) :
    (twoBridgeSet c).card =
      (twoBridgeSet (c - 1)).card + 2 * (twoBridgeSet (c - 2)).card := by
  rw [card_twoBridgeSet_eq_jacobsthal (by omega),
    card_twoBridgeSet_eq_jacobsthal (by omega),
    card_twoBridgeSet_eq_jacobsthal (by omega)]
  have h1 : c - 2 = (c - 4) + 2 := by omega
  have h2 : c - 1 - 2 = (c - 4) + 1 := by omega
  have h3 : c - 2 - 2 = c - 4 := by omega
  rw [h3, h2, h1, jacobsthal_add_two]

/-! ### 6. Odd Crossing-Number Symmetry (Proposition 2.5) -/

/-- For odd crossing number `c ≥ 3`, `sigCount c 2 = sigCount c 4 + 1`. -/
theorem sigCount_odd_two_eq_four_add_one {c : ℕ} (hc : 3 ≤ c) (hodd : Odd c) :
    sigCount c 2 = sigCount c 4 + 1 := by
  by_cases hc3 : c = 3
  · subst hc3
    rw [sigCount_three, sigCount_three]
    decide
  · have hc4 : 4 ≤ c := by omega
    have hev : Even (c - 1) := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
    have h2 := sigCount_rec_odd hc4 hodd 2
    have h4 := sigCount_rec_odd hc4 hodd 4
    have hsym := sigCount_even_sym hev 2
    norm_num at h2 h4
    omega

/-- For odd crossing number `c`, `sigCount c σ = sigCount c (6 - σ)` whenever `σ ≠ 2, 4`. -/
theorem sigCount_odd_sym {c : ℕ} (hodd : Odd c) {σ : ℤ} (h2 : σ ≠ 2) (h4 : σ ≠ 4) :
    sigCount c σ = sigCount c (6 - σ) := by
  by_cases hlt : c < 3
  · rw [sigCount_eq_zero_of_lt_three hlt, sigCount_eq_zero_of_lt_three hlt]
  · by_cases hc3 : c = 3
    · subst hc3
      rw [sigCount_three, sigCount_three]
      split_ifs <;> omega
    · have hc4 : 4 ≤ c := by omega
      have hev : Even (c - 1) := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hL := sigCount_rec_odd hc4 hodd σ
      have hR := sigCount_rec_odd hc4 hodd (6 - σ)
      have h6ne : 6 - σ ≠ 2 := by omega
      simp only [h2, h6ne, ↓reduceIte, add_zero] at hL hR
      have hs1 := sigCount_even_sym hev (σ - 2)
      have hs2 := sigCount_even_sym hev (σ - 4)
      have he1 : -(σ - 2) = 6 - σ - 4 := by ring
      have he2 : -(σ - 4) = 6 - σ - 2 := by ring
      rw [he1] at hs1
      rw [he2] at hs2
      omega

/-- For odd crossing number `c`, `sigCount c σ = sigCount c (6 - σ)` for `σ ≥ 6` or `σ ≤ 0`. -/
theorem sigCount_odd_sym_of_ge_six_or_le_zero {c : ℕ} (hodd : Odd c) {σ : ℤ}
    (hσ : 6 ≤ σ ∨ σ ≤ 0) : sigCount c σ = sigCount c (6 - σ) :=
  sigCount_odd_sym hodd (by omega) (by omega)

/-! ### 7. Consecutive-Crossing Binomial Sum Identities (Theorem 2.6) -/

private noncomputable def pairOddEven (m : ℕ) (σ : ℤ) : ℕ :=
  sigCount (2 * m + 1) σ + sigCount (2 * m + 2) σ

private noncomputable def pairEvenOdd (m : ℕ) (σ : ℤ) : ℕ :=
  sigCount (2 * m) σ + sigCount (2 * m + 1) σ

private theorem pairOddEven_eq_shift {m : ℕ} (hm : 1 ≤ m) (σ : ℤ) :
    pairOddEven m σ = pairEvenOdd m (2 - σ) + pairEvenOdd m (4 - σ) := by
  dsimp [pairOddEven, pairEvenOdd]
  have hodd : sigCount (2 * m + 1) σ =
      sigCount (2 * m) (σ - 2) + sigCount (2 * m) (σ - 4) + if σ = 2 then 1 else 0 := by
    have h := (sigCount_rec_strong (2 * m + 1) (by omega)).1 ⟨m, rfl⟩ σ
    simpa [Nat.add_sub_cancel] using h
  have hev : (sigCount (2 * m + 2) (-σ) : ℤ) =
      (sigCount (2 * m + 1) (2 - σ) : ℤ) + (sigCount (2 * m + 1) (4 - σ) : ℤ) -
        if -σ = -2 then 1 else 0 := by
    have h := sigCount_rec_even_int (c := 2 * m + 2) (by omega) ⟨m + 1, by omega⟩ (-σ)
    have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [hsub, show -σ + 2 = 2 - σ by ring, show -σ + 4 = 4 - σ by ring] at h
    exact h
  have hsym0 : sigCount (2 * m + 2) σ = sigCount (2 * m + 2) (-σ) :=
    sigCount_even_sym ⟨m + 1, by omega⟩ σ
  have hsym1 : sigCount (2 * m) (σ - 2) = sigCount (2 * m) (2 - σ) := by
    simpa [neg_sub] using sigCount_even_sym (c := 2 * m) ⟨m, by omega⟩ (σ - 2)
  have hsym2 : sigCount (2 * m) (σ - 4) = sigCount (2 * m) (4 - σ) := by
    simpa [neg_sub] using sigCount_even_sym (c := 2 * m) ⟨m, by omega⟩ (σ - 4)
  rw [hsym0, hodd, hsym1, hsym2]
  zify
  rw [hev]
  split_ifs <;> omega

private theorem pairEvenOdd_succ_eq_shift {m : ℕ} (hm : 1 ≤ m) (σ : ℤ) :
    pairEvenOdd (m + 1) σ = pairOddEven m (2 - σ) + pairOddEven m (4 - σ) := by
  dsimp [pairOddEven, pairEvenOdd]
  have hc1 : 2 * (m + 1) = 2 * m + 2 := by omega
  have hc2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  rw [hc2, hc1]
  have hodd : sigCount (2 * m + 3) σ =
      sigCount (2 * m + 2) (σ - 2) + sigCount (2 * m + 2) (σ - 4) + if σ = 2 then 1 else 0 := by
    have h := sigCount_rec_odd (c := 2 * m + 3) (by omega) ⟨m + 1, by omega⟩ σ
    have hsub : 2 * m + 3 - 1 = 2 * m + 2 := by omega
    rwa [hsub] at h
  have hev : (sigCount (2 * m + 2) (-σ) : ℤ) =
      (sigCount (2 * m + 1) (2 - σ) : ℤ) + (sigCount (2 * m + 1) (4 - σ) : ℤ) -
        if -σ = -2 then 1 else 0 := by
    have h := sigCount_rec_even_int (c := 2 * m + 2) (by omega) ⟨m + 1, by omega⟩ (-σ)
    have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [hsub, show -σ + 2 = 2 - σ by ring, show -σ + 4 = 4 - σ by ring] at h
    exact h
  have hsym0 : sigCount (2 * m + 2) σ = sigCount (2 * m + 2) (-σ) :=
    sigCount_even_sym ⟨m + 1, by omega⟩ σ
  have hsym1 : sigCount (2 * m + 2) (σ - 2) = sigCount (2 * m + 2) (2 - σ) := by
    simpa [neg_sub] using sigCount_even_sym (c := 2 * m + 2) ⟨m + 1, by omega⟩ (σ - 2)
  have hsym2 : sigCount (2 * m + 2) (σ - 4) = sigCount (2 * m + 2) (4 - σ) := by
    simpa [neg_sub] using sigCount_even_sym (c := 2 * m + 2) ⟨m + 1, by omega⟩ (σ - 4)
  rw [hsym0, hodd, hsym1, hsym2]
  zify
  rw [hev]
  split_ifs <;> omega

private theorem binomial_step {A B : ℤ → ℕ} {n : ℕ} {b : ℤ}
    (hrec : ∀ σ : ℤ, B σ = A (2 - σ) + A (4 - σ))
    (hodd : ∀ σ : ℤ, Odd σ → A σ = 0)
    (hch : ∀ k : ℕ, A (2 * (k : ℤ) + b) = Nat.choose n k)
    (hlt : ∀ σ : ℤ, σ < b → A σ = 0) :
    (∀ k : ℕ, B (2 * (k : ℤ) + (2 - b - 2 * (n : ℤ))) = Nat.choose (n + 1) k) ∧
    (∀ σ : ℤ, σ < 2 - b - 2 * (n : ℤ) → B σ = 0) := by
  have hgt : ∀ σ : ℤ, b + 2 * (n : ℤ) < σ → A σ = 0 := by
    intro σ hσ
    rcases Int.even_or_odd σ with ⟨r, hr⟩ | ho
    · by_cases hb_even : Even b
      · rcases hb_even with ⟨s, hs⟩
        have hpos : 0 ≤ σ - b := by omega
        let k : ℕ := ((σ - b) / 2).toNat
        have hk : 2 * (k : ℤ) + b = σ := by omega
        have hkn : n < k := by omega
        rw [← hk, hch k, Nat.choose_eq_zero_of_lt hkn]
      · have hbo : Odd b := Int.not_even_iff_odd.mp hb_even
        have h0 := hch 0
        have hodd_b : A b = 0 := hodd b hbo
        simp only [Nat.cast_zero, mul_zero, zero_add, Nat.choose_zero_right] at h0
        omega
    · exact hodd σ ho
  constructor
  · intro k
    rw [hrec]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero]
      have e1 : 2 - (2 * (0 : ℤ) + (2 - b - 2 * (n : ℤ))) = 2 * (n : ℤ) + b := by ring
      have e2 : 4 - (2 * (0 : ℤ) + (2 - b - 2 * (n : ℤ))) = 2 * ((n + 1 : ℕ) : ℤ) + b := by
        push_cast; ring
      rw [e1, e2, hch n, hch (n + 1), Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega),
        add_zero, Nat.choose_zero_right]
    · by_cases hkn : k ≤ n
      · let j : ℕ := n - k
        have hj1 : j + 1 = n + 1 - k := by omega
        have e1 : 2 - (2 * (k : ℤ) + (2 - b - 2 * (n : ℤ))) = 2 * (j : ℤ) + b := by
          have : (j : ℤ) = (n : ℤ) - (k : ℤ) := by omega
          linarith
        have e2 : 4 - (2 * (k : ℤ) + (2 - b - 2 * (n : ℤ))) = 2 * ((j + 1 : ℕ) : ℤ) + b := by
          have : ((j + 1 : ℕ) : ℤ) = (n : ℤ) + 1 - (k : ℤ) := by omega
          linarith
        rw [e1, e2, hch j, hch (j + 1), ← Nat.choose_succ_succ, Nat.succ_eq_add_one,
          Nat.succ_eq_add_one, hj1, Nat.choose_symm (by omega)]
      · by_cases hkeq : k = n + 1
        · subst hkeq
          have e1 : 2 - (2 * ((n + 1 : ℕ) : ℤ) + (2 - b - 2 * (n : ℤ))) < b := by
            push_cast; omega
          have e2 : 4 - (2 * ((n + 1 : ℕ) : ℤ) + (2 - b - 2 * (n : ℤ))) =
              2 * ((0 : ℕ) : ℤ) + b := by push_cast; ring
          rw [hlt _ e1, e2, hch 0, zero_add, Nat.choose_zero_right, Nat.choose_self]
        · have h1 : 2 - (2 * (k : ℤ) + (2 - b - 2 * (n : ℤ))) < b := by omega
          have h2 : 4 - (2 * (k : ℤ) + (2 - b - 2 * (n : ℤ))) < b := by omega
          rw [hlt _ h1, hlt _ h2, Nat.choose_eq_zero_of_lt (by omega)]
  · intro σ hσ
    rw [hrec, hgt (2 - σ) (by omega), hgt (4 - σ) (by omega)]

private theorem pairEvenOdd_and_pairOddEven_binomial (m : ℕ) (hm : 1 ≤ m) :
    ((∀ k : ℕ, pairEvenOdd m (2 * (k : ℤ) - 2 * (m : ℤ) + 4) = Nat.choose (2 * m - 2) k) ∧
      (∀ σ : ℤ, σ < 4 - 2 * (m : ℤ) → pairEvenOdd m σ = 0)) ∧
    ((∀ k : ℕ, pairOddEven m (2 * (k : ℤ) - 2 * (m : ℤ) + 2) = Nat.choose (2 * m - 1) k) ∧
      (∀ σ : ℤ, σ < 2 - 2 * (m : ℤ) → pairOddEven m σ = 0)) := by
  have hodd_eo : ∀ m' σ, Odd σ → pairEvenOdd m' σ = 0 := fun m' σ ho ↦ by
    dsimp [pairEvenOdd]
    rw [sigCount_eq_zero_of_odd ho, sigCount_eq_zero_of_odd ho]
  have hodd_oe : ∀ m' σ, Odd σ → pairOddEven m' σ = 0 := fun m' σ ho ↦ by
    dsimp [pairOddEven]
    rw [sigCount_eq_zero_of_odd ho, sigCount_eq_zero_of_odd ho]
  have hstep_f : ∀ m', 1 ≤ m' →
      ((∀ k : ℕ, pairEvenOdd m' (2 * (k : ℤ) - 2 * (m' : ℤ) + 4) = Nat.choose (2 * m' - 2) k) ∧
        (∀ σ : ℤ, σ < 4 - 2 * (m' : ℤ) → pairEvenOdd m' σ = 0)) →
      ((∀ k : ℕ, pairOddEven m' (2 * (k : ℤ) - 2 * (m' : ℤ) + 2) = Nat.choose (2 * m' - 1) k) ∧
        (∀ σ : ℤ, σ < 2 - 2 * (m' : ℤ) → pairOddEven m' σ = 0)) := by
    intro m' hm' ⟨hch, hlt⟩
    have hstep := binomial_step (A := pairEvenOdd m') (B := pairOddEven m')
      (n := 2 * m' - 2) (b := 4 - 2 * (m' : ℤ))
      (pairOddEven_eq_shift hm') (hodd_eo m')
      (fun k ↦ by convert hch k using 2; ring) hlt
    have hb' : 2 - (4 - 2 * (m' : ℤ)) - 2 * ((2 * m' - 2 : ℕ) : ℤ) = 2 - 2 * (m' : ℤ) := by
      omega
    have hn' : 2 * m' - 2 + 1 = 2 * m' - 1 := by omega
    refine ⟨fun k ↦ ?_, fun σ hσ ↦ ?_⟩
    · have hk := hstep.1 k
      rw [hb', hn'] at hk
      convert hk using 2; ring
    · exact hstep.2 σ (by omega)
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hg :
          (∀ k : ℕ, pairEvenOdd 1 (2 * (k : ℤ) - 2 * (1 : ℤ) + 4) = Nat.choose (2 * 1 - 2) k) ∧
          (∀ σ : ℤ, σ < 4 - 2 * (1 : ℤ) → pairEvenOdd 1 σ = 0) := by
        constructor
        · intro k
          dsimp [pairEvenOdd]
          rw [sigCount_eq_zero_of_lt_three (by omega), sigCount_three, zero_add]
          cases k with
          | zero => simp
          | succ k =>
            rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
            simp
        · intro σ hσ
          dsimp [pairEvenOdd]
          rw [sigCount_eq_zero_of_lt_three (by omega), sigCount_three, zero_add]
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact ⟨hg, hstep_f 1 le_rfl hg⟩
    · have hm1 : 1 ≤ m := by omega
      rcases ih hm1 with ⟨_, ⟨hch_f, hlt_f⟩⟩
      have hg :
          (∀ k : ℕ, pairEvenOdd (m + 1) (2 * (k : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 4) =
            Nat.choose (2 * (m + 1) - 2) k) ∧
          (∀ σ : ℤ, σ < 4 - 2 * ((m + 1 : ℕ) : ℤ) → pairEvenOdd (m + 1) σ = 0) := by
        have hstep := binomial_step (A := pairOddEven m) (B := pairEvenOdd (m + 1))
          (n := 2 * m - 1) (b := 2 - 2 * (m : ℤ))
          (pairEvenOdd_succ_eq_shift hm1) (hodd_oe m)
          (fun k ↦ by convert hch_f k using 2; ring) hlt_f
        have hb' : 2 - (2 - 2 * (m : ℤ)) - 2 * ((2 * m - 1 : ℕ) : ℤ) =
            4 - 2 * ((m + 1 : ℕ) : ℤ) := by omega
        have hn' : 2 * m - 1 + 1 = 2 * (m + 1) - 2 := by omega
        refine ⟨fun k ↦ ?_, fun σ hσ ↦ ?_⟩
        · have hk := hstep.1 k
          rw [hb', hn'] at hk
          convert hk using 2; ring
        · exact hstep.2 σ (by omega)
      exact ⟨hg, hstep_f (m + 1) (by omega) hg⟩

/-- Consecutive odd-plus-even signature counts form a binomial distribution:
`s(2m + 1, 2k - 2m + 2) + s(2m + 2, 2k - 2m + 2) = C(2m - 1, k)`. -/
theorem sigCount_odd_add_even_eq_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    sigCount (2 * m + 1) (2 * (k : ℤ) - 2 * (m : ℤ) + 2) +
      sigCount (2 * m + 2) (2 * (k : ℤ) - 2 * (m : ℤ) + 2) = Nat.choose (2 * m - 1) k :=
  (pairEvenOdd_and_pairOddEven_binomial m hm).2.1 k

/-- Consecutive even-plus-odd signature counts form a binomial distribution:
`s(2m, 2k - 2m + 4) + s(2m + 1, 2k - 2m + 4) = C(2m - 2, k)`. -/
theorem sigCount_even_add_odd_eq_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    sigCount (2 * m) (2 * (k : ℤ) - 2 * (m : ℤ) + 4) +
      sigCount (2 * m + 1) (2 * (k : ℤ) - 2 * (m : ℤ) + 4) = Nat.choose (2 * m - 2) k :=
  (pairEvenOdd_and_pairOddEven_binomial m hm).1.1 k

/-- Lower-tail vanishing for consecutive odd-plus-even signature counts. -/
theorem sigCount_odd_add_even_eq_zero_of_lt {m : ℕ} (hm : 1 ≤ m) {σ : ℤ}
    (hσ : σ < 2 - 2 * (m : ℤ)) :
    sigCount (2 * m + 1) σ + sigCount (2 * m + 2) σ = 0 :=
  (pairEvenOdd_and_pairOddEven_binomial m hm).2.2 σ hσ

/-- Lower-tail vanishing for consecutive even-plus-odd signature counts. -/
theorem sigCount_even_add_odd_eq_zero_of_lt {m : ℕ} (hm : 1 ≤ m) {σ : ℤ}
    (hσ : σ < 4 - 2 * (m : ℤ)) :
    sigCount (2 * m) σ + sigCount (2 * m + 1) σ = 0 :=
  (pairEvenOdd_and_pairOddEven_binomial m hm).1.2 σ hσ

end Papers.arxiv_2604_21107

