module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30806.DoubleZeroOne
public import Papers.arxiv_2605_30806.FrobeniusBitString

/-!
# Bit Strings for $R_a(\lambda) \uplus D_a(\lambda)$, Blocks, and Strings

Formalizes §4 and §5.1 of Miyazawa–Takagi (arXiv:2605.30806v1):
1. The doubled bit strings $p_{R_a \uplus D_a}(\lambda)$ (`pRPlusDWord`) and
   $p'_{R_a \uplus D_a}(\lambda)$ (`pPrimeRPlusDWord`), their length, crystal weight, left-energy,
   and `ZeroZeroOneOneProp` identities, together with `witness_example_R_a_plus_D_a`.
2. Right-aligned 2-bit blocks (`blockAt`), `01`- and `10`-spots (`isBlockSpot01`,
   `isBlockSpot10`), maximal strings (`IsString`, `stringsOfWord`), the 4-type classification
   (`isString_blocks_form`), the string left-energy formula (`stringLeftEnergy_eq`,
   `leftEnergyWord_zero_eq_sum_strings`, `leftEnergyWord_one_eq_sum_strings`), and the spinon
   count identity (`count_false_sub_count_true_eq_spinons`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram Finset
open scoped BigOperators

/-! ### 1. Bit Strings $p_{R_a \uplus D_a}(\lambda)$ and $p'_{R_a \uplus D_a}(\lambda)$ -/

/-- The bit string $p_{R_a \uplus D_a}(\lambda)$ obtained by replacing `01` with `0011` in
$p_{R_a}(\lambda)$. -/
def pRPlusDWord (a : Fin 2) (μ : YoungDiagram) : List Bool :=
  doubleZeroOne (pRWord a μ)

/-- The intermediate bit string $p'_{R_a \uplus D_a}(\lambda)$ obtained by replacing `01` with
`0011` in $p'_{R_a}(\lambda)$. -/
def pPrimeRPlusDWord (a : Fin 2) (μ : YoungDiagram) : List Bool :=
  doubleZeroOne (pPrimeRWord a μ)

theorem pRPlusDWord_def (a : Fin 2) (μ : YoungDiagram) :
    pRPlusDWord a μ = doubleZeroOne (pRWord a μ) := (rfl)

theorem pPrimeRPlusDWord_def (a : Fin 2) (μ : YoungDiagram) :
    pPrimeRPlusDWord a μ = doubleZeroOne (pPrimeRWord a μ) := (rfl)

theorem isCanonWord_pRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    IsCanonWord a (pRPlusDWord a μ) :=
  isCanonWord_doubleZeroOne (pRWord_length_mod_two a μ)

theorem isCanonWord_pPrimeRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    IsCanonWord a (pPrimeRPlusDWord a μ) :=
  isCanonWord_doubleZeroOne (pPrimeRWord_length_mod_two a μ)

theorem pRPlusDWord_length_mod_two (a : Fin 2) (μ : YoungDiagram) :
    (pRPlusDWord a μ).length % 2 = a.val :=
  ((isCanonWord_iff a _).mp (isCanonWord_pRPlusDWord a μ)).1

theorem pPrimeRPlusDWord_length_mod_two (a : Fin 2) (μ : YoungDiagram) :
    (pPrimeRPlusDWord a μ).length % 2 = a.val :=
  ((isCanonWord_iff a _).mp (isCanonWord_pPrimeRPlusDWord a μ)).1

@[simp] theorem zeroZeroOneOneProp_pRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    ZeroZeroOneOneProp (pRPlusDWord a μ) :=
  zeroZeroOneOneProp_doubleZeroOne (pRWord a μ)

@[simp] theorem zeroZeroOneOneProp_pPrimeRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    ZeroZeroOneOneProp (pPrimeRPlusDWord a μ) :=
  zeroZeroOneOneProp_doubleZeroOne (pPrimeRWord a μ)

@[simp] theorem pRPlusDWord_length (a : Fin 2) (μ : YoungDiagram) :
    (pRPlusDWord a μ).length = 2 * (durfeeRect a μ + (residualDiag a μ).durfee) + a.val := by
  rw [pRPlusDWord_def, length_doubleZeroOne, pRWord_length, numZeroOne_pRWord]; omega

@[simp] theorem pPrimeRPlusDWord_length (a : Fin 2) (μ : YoungDiagram) :
    (pPrimeRPlusDWord a μ).length = 2 * (durfeeRect a μ + (residualDiag a μ).durfee) + a.val := by
  rw [pPrimeRPlusDWord_def, length_doubleZeroOne, pPrimeRWord_length, numZeroOne_pPrimeRWord]
  omega

@[simp] theorem wordEps1_pRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    wordEps1 (pRPlusDWord a μ) = 0 := by
  rw [pRPlusDWord_def, wordEps1_doubleZeroOne, wordEps1_pRWord]

theorem wordIsF1Highest_pRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    wordIsF1Highest (pRPlusDWord a μ) :=
  (wordIsF1Highest_iff_wordEps1_eq_zero _).mpr (wordEps1_pRPlusDWord a μ)

@[simp] theorem wordPhi1_pRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    wordPhi1 (pRPlusDWord a μ) = 2 * fStat a μ + a.val := by
  rw [pRPlusDWord_def, wordPhi1_doubleZeroOne, wordPhi1_pRWord]

@[simp] theorem wordEps1_pPrimeRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    wordEps1 (pPrimeRPlusDWord a μ) = fStat a μ := by
  rw [pPrimeRPlusDWord_def, wordEps1_doubleZeroOne, wordEps1_pPrimeRWord]

@[simp] theorem wordPhi1_pPrimeRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    wordPhi1 (pPrimeRPlusDWord a μ) = fStat a μ + a.val := by
  rw [pPrimeRPlusDWord_def, wordPhi1_doubleZeroOne, wordPhi1_pPrimeRWord]

@[simp] theorem leftEnergyWord_pRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    leftEnergyWord a (pRPlusDWord a μ) =
      ((residualDiag a μ).card : ℤ) + (durfeeRect a μ : ℤ) * ((durfeeRect a μ : ℤ) + a.val) := by
  rw [pRPlusDWord_def, leftEnergyWord_doubleZeroOne (pRWord_length a μ), rightEnergy_pRWord]

@[simp] theorem leftEnergyWord_pPrimeRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    leftEnergyWord a (pPrimeRPlusDWord a μ) =
      ((residualDiag a μ).card : ℤ) + (durfeeRect a μ : ℤ) * ((durfeeRect a μ : ℤ) + a.val) := by
  rw [pPrimeRPlusDWord_def, leftEnergyWord_doubleZeroOne (pPrimeRWord_length a μ),
    rightEnergy_pPrimeRWord]

theorem wordE1Iter_fStat_pPrimeRPlusDWord (a : Fin 2) (μ : YoungDiagram) :
    wordE1Iter (fStat a μ) (pPrimeRPlusDWord a μ) = some (pRPlusDWord a μ) := by
  rw [pPrimeRPlusDWord_def, pRPlusDWord_def, wordE1Iter_eq_eIter]
  exact eIter_wordE1_doubleZeroOne (by
    rw [← wordE1Iter_eq_eIter]; exact wordE1Iter_fStat_pPrimeRWord a μ)

/-- Verification of Example `ex.R_a+D_a` on $\lambda = (15, 10, 6, 3, 2, 1, 1)$. -/
theorem witness_example_R_a_plus_D_a :
    let μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    pRPlusDWord 0 μ = [false, false, false, true, true, false, false, false, true, true] ∧
    pRPlusDWord 1 μ = [false, false, false, false, false, false, false] ∧
    leftEnergyWord 0 (pRPlusDWord 0 μ) = 16 ∧
    leftEnergyWord 1 (pRPlusDWord 1 μ) = 12 ∧
    repDim (ofWord 0 (pRPlusDWord 0 μ) (pRPlusDWord_length_mod_two 0 μ)) = 3 ∧
    repDim (ofWord 1 (pRPlusDWord 1 μ) (pRPlusDWord_length_mod_two 1 μ)) = 8 := by
  dsimp only
  obtain ⟨_, _, _, _, hpR0, hpR1, _, _, hc0, _, _, hc1, hr0, hr1⟩ := witness_example_R_a
  set μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hd0 : durfeeRect 0 μ = 3 := by
    have hlen := congrArg List.length hpR0
    rw [pRWord_length] at hlen; change 2 * durfeeRect 0 μ + 0 = 6 at hlen; omega
  have hd1 : durfeeRect 1 μ = 3 := by
    have hlen := congrArg List.length hpR1
    rw [pRWord_length] at hlen; change 2 * durfeeRect 1 μ + 1 = 7 at hlen; omega
  rw [repDim_ofWord] at hr0 hr1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pRPlusDWord_def, hpR0]
    simp only [doubleZeroOne_cons_false_false, doubleZeroOne_cons_false_true, doubleZeroOne_nil]
  · rw [pRPlusDWord_def, hpR1]
    simp only [doubleZeroOne_cons_false_false, doubleZeroOne_cons_false_singleton]
  · rw [leftEnergyWord_pRPlusDWord, hc0, hd0]; norm_num
  · rw [leftEnergyWord_pRPlusDWord, hc1, hd1]; norm_num
  · rw [repDim_ofWord, pRPlusDWord_def, wordEps1_doubleZeroOne, wordPhi1_doubleZeroOne]; exact hr0
  · rw [repDim_ofWord, pRPlusDWord_def, wordEps1_doubleZeroOne, wordPhi1_doubleZeroOne]; exact hr1

/-! ### 2. Blocks, Spots, Strings, and String Energy -/

/-- The 1-based bit `p_j` of a finite word `w` inside $B(\Lambda_a)$ (`bitAt a w 0 = false`,
matching `p_0 = 0`, and `groundBit a j` for `j > w.length`). -/
def bitAt (a : Fin 2) (w : List Bool) (j : ℕ) : Bool :=
  if hj : 1 ≤ j ∧ j ≤ w.length then w[w.length - j]'(by omega) else groundBit a j

theorem bitAt_def (a : Fin 2) (w : List Bool) (j : ℕ) :
    bitAt a w j =
      if hj : 1 ≤ j ∧ j ≤ w.length then w[w.length - j]'(by omega) else groundBit a j :=
  (rfl)

@[simp] theorem bitAt_zero (a : Fin 2) (w : List Bool) : bitAt a w 0 = false := by
  simp [bitAt_def]

theorem bitAt_of_mem (a : Fin 2) (w : List Bool) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ w.length) :
    bitAt a w j = w[w.length - j]'(by omega) := by
  rw [bitAt_def, dite_eq_left ⟨hj1, hj2⟩]

theorem bitAt_of_gt (a : Fin 2) (w : List Bool) {j : ℕ} (hj : w.length < j) :
    bitAt a w j = groundBit a j := by
  rw [bitAt_def, dite_eq_right (by omega)]

private lemma bitAt_eq_getElem! (a : Fin 2) (w : List Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ w.length) : bitAt a w j = w[w.length - j]! := by
  rw [bitAt_of_mem a w hj1 hj2, getElem!_pos w (w.length - j) (by omega)]

private lemma bitAt_gt_zero_even {w : List Bool} {k : ℕ} (hk : w.length < 2 * k) :
    bitAt 0 w (2 * k) = false := by
  rw [bitAt_of_gt 0 w hk, groundBit_pos 0 (by omega),
    decide_eq_false (by simp only [Fin.val_zero]; omega)]

private lemma bitAt_gt_zero_odd {w : List Bool} {k : ℕ} (hk : w.length < 2 * k - 1) :
    bitAt 0 w (2 * k - 1) = true := by
  rw [bitAt_of_gt 0 w hk, groundBit_pos 0 (by omega),
    decide_eq_true (by simp only [Fin.val_zero]; omega)]

private lemma bitAt_gt_one_even {w : List Bool} {k : ℕ} (hk : w.length < 2 * k) :
    bitAt 1 w (2 * k) = true := by
  rw [bitAt_of_gt 1 w hk, groundBit_pos 1 (by omega),
    decide_eq_true (by simp only [Fin.val_one]; omega)]

private lemma bitAt_gt_one_odd {w : List Bool} {k : ℕ} (hk : w.length < 2 * k - 1) :
    bitAt 1 w (2 * k - 1) = false := by
  rw [bitAt_of_gt 1 w hk, groundBit_pos 1 (by omega),
    decide_eq_false (by simp only [Fin.val_one]; omega)]

theorem bitAt_eq_ofWord_bit {a : Fin 2} (w : List Bool) (hw : w.length % 2 = a.val) (j : ℕ) :
    bitAt a w j = (ofWord a w hw).bit j := by
  rw [bitAt_def, ofWord_bit]

theorem bitAt_eq_zero_of_le {w : List Bool} {j : ℕ} (hj : j ≤ w.length) :
    bitAt 1 w j = bitAt 0 w j := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp
  · rw [bitAt_of_mem 1 w hpos hj, bitAt_of_mem 0 w hpos hj]

/-- Right-aligned 2-bit block `B_k = (p_{2k}, p_{2k-1})` for `k ≥ 1`. -/
def blockAt (a : Fin 2) (w : List Bool) (k : ℕ) : Bool × Bool :=
  (bitAt a w (2 * k), bitAt a w (2 * k - 1))

theorem blockAt_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    blockAt a w k = (bitAt a w (2 * k), bitAt a w (2 * k - 1)) := (rfl)

@[simp] theorem blockAt_fst (a : Fin 2) (w : List Bool) (k : ℕ) :
    (blockAt a w k).1 = bitAt a w (2 * k) := (rfl)

@[simp] theorem blockAt_snd (a : Fin 2) (w : List Bool) (k : ℕ) :
    (blockAt a w k).2 = bitAt a w (2 * k - 1) := (rfl)

theorem blockAt_one_eq_zero_of_le {w : List Bool} {k : ℕ} (hk : 2 * k ≤ w.length) :
    blockAt 1 w k = blockAt 0 w k := by
  rw [blockAt_def, blockAt_def, bitAt_eq_zero_of_le hk, bitAt_eq_zero_of_le (by omega)]

/-- `01`-spot condition at spot `S_k` immediately to the right of `B_k`. -/
def isBlockSpot01 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ blockAt a w k ≠ (false, true) ∧
    (bitAt a w (2 * k - 1) = true ∨ bitAt a w (2 * k - 2) = false)

theorem isBlockSpot01_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isBlockSpot01 a w k ↔
      1 ≤ k ∧ blockAt a w k ≠ (false, true) ∧
        (bitAt a w (2 * k - 1) = true ∨ bitAt a w (2 * k - 2) = false) := Iff.rfl

instance instDecidablePredIsBlockSpot01 (a : Fin 2) (w : List Bool) :
    DecidablePred (isBlockSpot01 a w) := fun k ↦
  inferInstanceAs (Decidable (1 ≤ k ∧ blockAt a w k ≠ (false, true) ∧
    (bitAt a w (2 * k - 1) = true ∨ bitAt a w (2 * k - 2) = false)))

/-- `10`-spot condition at spot `S_k` immediately to the right of `B_k`. -/
def isBlockSpot10 (a : Fin 2) (w : List Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ blockAt a w k ≠ (true, false) ∧
    (bitAt a w (2 * k - 1) = false ∨ bitAt a w (2 * k - 2) = true)

theorem isBlockSpot10_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    isBlockSpot10 a w k ↔
      1 ≤ k ∧ blockAt a w k ≠ (true, false) ∧
        (bitAt a w (2 * k - 1) = false ∨ bitAt a w (2 * k - 2) = true) := Iff.rfl

instance instDecidablePredIsBlockSpot10 (a : Fin 2) (w : List Bool) :
    DecidablePred (isBlockSpot10 a w) := fun k ↦
  inferInstanceAs (Decidable (1 ≤ k ∧ blockAt a w k ≠ (true, false) ∧
    (bitAt a w (2 * k - 1) = false ∨ bitAt a w (2 * k - 2) = true)))

theorem isBlockSpot01_one_iff_zero_of_le {w : List Bool} {k : ℕ} (hk : 2 * k ≤ w.length) :
    isBlockSpot01 1 w k ↔ isBlockSpot01 0 w k := by
  simp only [isBlockSpot01_def, blockAt_one_eq_zero_of_le hk,
    bitAt_eq_zero_of_le (by omega : 2 * k - 1 ≤ w.length),
    bitAt_eq_zero_of_le (by omega : 2 * k - 2 ≤ w.length)]

theorem not_isBlockSpot01_of_gt {a : Fin 2} {w : List Bool} (hw : w.length % 2 = a.val)
    {k : ℕ} (hk : w.length / 2 + 1 < k) : ¬ isBlockSpot01 a w k := by
  intro ⟨_, hne, hdisj⟩
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · exact hne (Prod.ext (bitAt_gt_zero_even (by omega)) (bitAt_gt_zero_odd (by omega)))
  · have h2 := bitAt_gt_one_odd (w := w) (k := k) (by omega)
    have h3 : bitAt 1 w (2 * k - 2) = true := by
      rw [show 2 * k - 2 = 2 * (k - 1) by omega]; exact bitAt_gt_one_even (by omega)
    rcases hdisj with h | h <;> simp_all

theorem not_isBlockSpot10_of_gt {a : Fin 2} {w : List Bool} (hw : w.length % 2 = a.val)
    {k : ℕ} (hk : w.length / 2 + 1 < k) : ¬ isBlockSpot10 a w k := by
  intro ⟨_, hne, hdisj⟩
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · have h2 := bitAt_gt_zero_odd (w := w) (k := k) (by omega)
    have h3 : bitAt 0 w (2 * k - 2) = false := by
      rw [show 2 * k - 2 = 2 * (k - 1) by omega]; exact bitAt_gt_zero_even (by omega)
    rcases hdisj with h | h <;> simp_all
  · exact hne (Prod.ext (bitAt_gt_one_even (by omega)) (bitAt_gt_one_odd (by omega)))

theorem not_isBlockSpot01_zero_top {w : List Bool} (hw : w.length % 2 = 0) :
    ¬ isBlockSpot01 0 w (w.length / 2 + 1) := by
  intro ⟨_, hne, _⟩
  exact hne (Prod.ext (bitAt_gt_zero_even (by omega)) (bitAt_gt_zero_odd (by omega)))

theorem isBlockSpot10_zero_top_iff {w : List Bool} (hw : w.length % 2 = 0) :
    isBlockSpot10 0 w (w.length / 2 + 1) ↔ w.head? = some true := by
  rw [isBlockSpot10_def, blockAt_def, bitAt_gt_zero_even (by omega), bitAt_gt_zero_odd (by omega)]
  simp only [ne_eq, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self,
    not_false_eq_true, false_or, true_and, show 1 ≤ w.length / 2 + 1 by omega]
  rcases w with _ | ⟨x, u⟩
  · simp
  · rw [show 2 * ((x :: u).length / 2 + 1) - 2 = (x :: u).length by simp at hw ⊢; omega,
      bitAt_eq_getElem! 0 (x :: u) (by simp) le_rfl, Nat.sub_self]
    cases x <;> simp

theorem isBlockSpot01_one_top {w : List Bool} (hw : IsCanonWord 1 w) :
    isBlockSpot01 1 w (w.length / 2 + 1) := by
  obtain ⟨hmod, hno⟩ := (isCanonWord_iff 1 w).mp hw
  rw [isBlockSpot01_def, blockAt_def, bitAt_gt_one_even (by omega)]
  refine ⟨by omega, by simp, ?_⟩
  rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
  · simp at hmod
  · simp
  · rw [show 2 * ((x :: y :: u).length / 2 + 1) - 1 = (x :: y :: u).length by
        simp at hmod ⊢; omega,
      show 2 * ((x :: y :: u).length / 2 + 1) - 2 = (x :: y :: u).length - 1 by
        simp at hmod ⊢; omega,
      bitAt_eq_getElem! 1 (x :: y :: u) (by simp) le_rfl,
      bitAt_eq_getElem! 1 (x :: y :: u) (by simp) (by simp)]
    simp only [Nat.sub_self, show (x :: y :: u).length - ((x :: y :: u).length - 1) = 1 by
      simp only [List.length_cons]; omega, List.getElem!_cons_zero, List.getElem!_cons_succ]
    cases x <;> cases y <;> first | exact absurd ⟨u, rfl⟩ hno | simp

theorem isBlockSpot10_one_top_iff {w : List Bool} (hw : w.length % 2 = 1) :
    isBlockSpot10 1 w (w.length / 2 + 1) ↔ 2 ≤ w.length ∧ w[0]! = true ∧ w[1]! = true := by
  rw [isBlockSpot10_def, blockAt_def, bitAt_gt_one_even (by omega)]
  rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
  · simp at hw
  · simp [show 2 * (1 / 2 + 1) - 1 = 1 by omega, bitAt_eq_getElem! 1 [x] le_rfl (by simp)]
  · rw [show 2 * ((x :: y :: u).length / 2 + 1) - 1 = (x :: y :: u).length by simp at hw ⊢; omega,
      show 2 * ((x :: y :: u).length / 2 + 1) - 2 = (x :: y :: u).length - 1 by
        simp at hw ⊢; omega,
      bitAt_eq_getElem! 1 (x :: y :: u) (by simp) le_rfl,
      bitAt_eq_getElem! 1 (x :: y :: u) (by simp) (by simp)]
    simp only [Nat.sub_self, show (x :: y :: u).length - ((x :: y :: u).length - 1) = 1 by
      simp only [List.length_cons]; omega, List.getElem!_cons_zero, List.getElem!_cons_succ]
    cases x <;> cases y <;> simp

/-- A maximal contiguous array of blocks `B_u ... B_v` (`1 ≤ v ≤ u ≤ w.length / 2`) avoiding
`01`-blocks and internal `01`-spots. -/
def IsString (a : Fin 2) (w : List Bool) (u v : ℕ) : Prop :=
  1 ≤ v ∧ v ≤ u ∧ u ≤ w.length / 2 ∧
    (∀ k, v ≤ k → k ≤ u → blockAt a w k ≠ (false, true)) ∧
    (∀ k, v < k → k ≤ u → ¬ isBlockSpot01 a w k) ∧
    (∀ u' v', 1 ≤ v' → v' ≤ u' → u' ≤ w.length / 2 →
      (∀ k, v' ≤ k → k ≤ u' → blockAt a w k ≠ (false, true)) →
      (∀ k, v' < k → k ≤ u' → ¬ isBlockSpot01 a w k) →
      v' ≤ v → u ≤ u' → u' = u ∧ v' = v)

theorem isString_def (a : Fin 2) (w : List Bool) (u v : ℕ) :
    IsString a w u v ↔
      1 ≤ v ∧ v ≤ u ∧ u ≤ w.length / 2 ∧
        (∀ k, v ≤ k → k ≤ u → blockAt a w k ≠ (false, true)) ∧
        (∀ k, v < k → k ≤ u → ¬ isBlockSpot01 a w k) ∧
        (∀ u' v', 1 ≤ v' → v' ≤ u' → u' ≤ w.length / 2 →
          (∀ k, v' ≤ k → k ≤ u' → blockAt a w k ≠ (false, true)) →
          (∀ k, v' < k → k ≤ u' → ¬ isBlockSpot01 a w k) →
          v' ≤ v → u ≤ u' → u' = u ∧ v' = v) := Iff.rfl

theorem isString_iff_boundaries {a : Fin 2} {w : List Bool} {u v : ℕ} :
    IsString a w u v ↔
      1 ≤ v ∧ v ≤ u ∧ u ≤ w.length / 2 ∧
        (∀ k, v ≤ k → k ≤ u → blockAt a w k ≠ (false, true)) ∧
        (∀ k, v < k → k ≤ u → ¬ isBlockSpot01 a w k) ∧
        (v = 1 ∨ blockAt a w (v - 1) = (false, true) ∨ isBlockSpot01 a w v) ∧
        (u = w.length / 2 ∨ blockAt a w (u + 1) = (false, true) ∨ isBlockSpot01 a w (u + 1)) := by
  rw [isString_def]
  refine ⟨fun ⟨hv, hvu, hu, hno, hns, hmax⟩ ↦ ⟨hv, hvu, hu, hno, hns, ?_, ?_⟩,
    fun ⟨hv, hvu, hu, hno, hns, hL, hR⟩ ↦ ⟨hv, hvu, hu, hno, hns, ?_⟩⟩
  · by_contra! h; obtain ⟨_, hblk, hsp⟩ := h
    have := hmax u (v - 1) (by omega) (by omega) hu
      (fun k hk1 hk2 ↦ if hk : k = v - 1 then hk ▸ hblk else hno k (by omega) hk2)
      (fun k hk1 hk2 ↦ if hk : k = v then hk ▸ hsp else hns k (by omega) hk2) (by omega) le_rfl
    omega
  · by_contra! h; obtain ⟨_, hblk, hsp⟩ := h
    have := hmax (u + 1) v hv (by omega) (by omega)
      (fun k hk1 hk2 ↦ if hk : k = u + 1 then hk ▸ hblk else hno k hk1 (by omega))
      (fun k hk1 hk2 ↦ if hk : k = u + 1 then hk ▸ hsp else hns k hk1 (by omega))
      le_rfl (by omega)
    omega
  · intro u' v' hv' hvu' hu' hno' hns' hvv' huu'
    refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
    · rcases hR with rfl | hR | hR <;>
        [omega; exact hno' (u + 1) (by omega) (by omega) hR;
         exact hns' (u + 1) (by omega) (by omega) hR]
    · rcases hL with rfl | hL | hL <;>
        [omega; exact hno' (v - 1) (by omega) (by omega) hL;
         exact hns' v (by omega) (by omega) hL]

private lemma bits_of_no_spot01 {a : Fin 2} {w : List Bool} {k : ℕ}
    (hk : 1 ≤ k) (hno : blockAt a w k ≠ (false, true)) (hns : ¬ isBlockSpot01 a w k) :
    bitAt a w (2 * k - 1) = false ∧ bitAt a w (2 * k - 2) = true := by
  rw [isBlockSpot01_def] at hns; by_contra h
  exact hns ⟨hk, hno, by cases bitAt a w (2 * k - 1) <;> cases bitAt a w (2 * k - 2) <;> simp_all⟩

/-- Four-type block structure of a string `B_u ... B_v`: `00(10)^m 11`, `00(10)^m`, `(10)^(m+1)`,
or `(10)^m 11`. -/
theorem isString_blocks_form {a : Fin 2} {w : List Bool} {u v : ℕ} (h : IsString a w u v) :
    (∀ k, v < k → k < u → blockAt a w k = (true, false)) ∧
      (v < u → (blockAt a w u = (false, false) ∨ blockAt a w u = (true, false)) ∧
        (blockAt a w v = (true, false) ∨ blockAt a w v = (true, true))) ∧
      (u = v → blockAt a w u ≠ (false, true)) := by
  obtain ⟨hv, hvu, _, hno, hns, _⟩ := (isString_def a w u v).mp h
  refine ⟨fun k hvk hku ↦ ?_, fun hlt ↦ ⟨?_, ?_⟩, fun _ ↦ hno u (by omega) le_rfl⟩
  · have h1 :=
      (bits_of_no_spot01 (by omega) (hno k (by omega) (by omega)) (hns k hvk (by omega))).1
    have h2 := (bits_of_no_spot01 (by omega) (hno (k + 1) (by omega) (by omega))
      (hns (k + 1) (by omega) (by omega))).2
    rw [show 2 * (k + 1) - 2 = 2 * k by omega] at h2; exact Prod.ext h2 h1
  · have h1 := (bits_of_no_spot01 (by omega) (hno u (by omega) le_rfl) (hns u hlt le_rfl)).1
    rw [blockAt_def, h1]; cases bitAt a w (2 * u) <;> simp
  · have h2 := (bits_of_no_spot01 (by omega) (hno (v + 1) (by omega) (by omega))
      (hns (v + 1) (by omega) (by omega))).2
    rw [show 2 * (v + 1) - 2 = 2 * v by omega] at h2
    rw [blockAt_def, h2]; cases bitAt a w (2 * v - 1) <;> simp

/-- Left energy of a string `S_{u,v}` with respect to the ground state $\bar{p}^{\Lambda_0}$. -/
def stringLeftEnergy (a : Fin 2) (w : List Bool) (u v : ℕ) : ℤ :=
  ∑ j ∈ Ico (2 * v - 1) (2 * u), (j : ℤ) *
    ((hLeft (bitAt a w (j + 1)) (bitAt a w j) : ℤ) -
      (hLeft (groundBit 0 (j + 1)) (groundBit 0 j) : ℤ))

theorem stringLeftEnergy_def (a : Fin 2) (w : List Bool) (u v : ℕ) :
    stringLeftEnergy a w u v =
      ∑ j ∈ Ico (2 * v - 1) (2 * u), (j : ℤ) *
        ((hLeft (bitAt a w (j + 1)) (bitAt a w j) : ℤ) -
          (hLeft (groundBit 0 (j + 1)) (groundBit 0 j) : ℤ)) := (rfl)

private lemma hLeft_groundBit_zero_odd (k : ℕ) (hk : 1 ≤ k) :
    hLeft (groundBit 0 (2 * k)) (groundBit 0 (2 * k - 1)) = 0 := by
  rw [groundBit_pos 0 (by omega), groundBit_pos 0 (by omega),
    decide_eq_false (by omega), decide_eq_true (by omega), hLeft_false_true]

private lemma hLeft_groundBit_zero_even (k : ℕ) (hk : 2 ≤ k) :
    hLeft (groundBit 0 (2 * k - 1)) (groundBit 0 (2 * k - 2)) = 1 := by
  rw [groundBit_pos 0 (by omega), groundBit_pos 0 (by omega),
    decide_eq_true (by omega), hLeft_true]

private lemma hLeft_ne_zero_one {x y : Bool} (h : (x, y) ≠ (false, true)) : hLeft x y = 1 := by
  cases x <;> cases y <;> simp_all

private lemma sum_Ico_two_mul_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {v u : ℕ}
    (hv : 1 ≤ v) (hvu : v ≤ u) :
    ∑ j ∈ Ico (2 * v - 1) (2 * u), f j =
      (∑ k ∈ Ico v (u + 1), f (2 * k - 1)) + ∑ k ∈ Ico (v + 1) (u + 1), f (2 * k - 2) := by
  induction u, hvu using Nat.le_induction with
  | base =>
    rw [show Ico (2 * v - 1) (2 * v) = {2 * v - 1} by ext x; rw [mem_Ico, mem_singleton]; omega,
      sum_singleton, Nat.Ico_succ_singleton, sum_singleton, Ico_self, sum_empty, add_zero]
  | succ u hvu ih =>
    rw [show 2 * (u + 1) = 2 * u + 1 + 1 by omega,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih,
      sum_Ico_succ_top (by omega : v ≤ u + 1), sum_Ico_succ_top (by omega : v + 1 ≤ u + 1),
      show 2 * (u + 1) - 1 = 2 * u + 1 by omega, show 2 * (u + 1) - 2 = 2 * u by omega]
    abel

theorem stringLeftEnergy_eq {a : Fin 2} {w : List Bool} {u v : ℕ} (h : IsString a w u v) :
    stringLeftEnergy a w u v = (u : ℤ) + v - 1 := by
  obtain ⟨hv, hvu, _, hno, hns, _⟩ := (isString_def a w u v).mp h
  rw [stringLeftEnergy_def, sum_Ico_two_mul_split _ hv hvu]
  have hodd : ∑ k ∈ Ico v (u + 1), (2 * k - 1 : ℕ) *
      ((hLeft (bitAt a w (2 * k - 1 + 1)) (bitAt a w (2 * k - 1)) : ℤ) -
        (hLeft (groundBit 0 (2 * k - 1 + 1)) (groundBit 0 (2 * k - 1)) : ℤ)) =
      ∑ k ∈ Ico v (u + 1), ((2 * k - 1 : ℕ) : ℤ) := by
    refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Ico] at hk
    rw [show 2 * k - 1 + 1 = 2 * k by omega, hLeft_groundBit_zero_odd k (by omega),
      hLeft_ne_zero_one (hno k hk.1 (by omega))]; simp
  have heven : ∑ k ∈ Ico (v + 1) (u + 1), (2 * k - 2 : ℕ) *
      ((hLeft (bitAt a w (2 * k - 2 + 1)) (bitAt a w (2 * k - 2)) : ℤ) -
        (hLeft (groundBit 0 (2 * k - 2 + 1)) (groundBit 0 (2 * k - 2)) : ℤ)) =
      ∑ k ∈ Ico (v + 1) (u + 1), -((2 * k - 2 : ℕ) : ℤ) := by
    refine sum_congr rfl fun k hk ↦ ?_; rw [mem_Ico] at hk
    have hbits :=
      bits_of_no_spot01 (by omega) (hno k (by omega) (by omega)) (hns k hk.1 (by omega))
    rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, hbits.1, hbits.2, hLeft_false_true,
      hLeft_groundBit_zero_even k (by omega)]; ring
  rw [hodd, heven, sum_eq_sum_Ico_succ_bot (by omega : v < u + 1), add_assoc, ← sum_add_distrib]
  have hsub : ∑ k ∈ Ico (v + 1) (u + 1), (((2 * k - 1 : ℕ) : ℤ) + -((2 * k - 2 : ℕ) : ℤ)) =
      ∑ _k ∈ Ico (v + 1) (u + 1), (1 : ℤ) := sum_congr rfl fun k hk ↦ by rw [mem_Ico] at hk; omega
  rw [hsub, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]; omega

/-- Prefix scan of maximal strings in `{1, ..., n}` in left-to-right (descending) order. -/
def stringsPrefix (a : Fin 2) (w : List Bool) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 =>
    let prev := stringsPrefix a w n
    if blockAt a w (n + 1) = (false, true) then prev
    else match prev with
      | (u, v) :: rest =>
        if u = n ∧ ¬ isBlockSpot01 a w (n + 1) then (n + 1, v) :: rest
        else (n + 1, n + 1) :: prev
      | [] => [(n + 1, n + 1)]

@[simp] theorem stringsPrefix_zero (a : Fin 2) (w : List Bool) :
    stringsPrefix a w 0 = [] := (rfl)

theorem stringsPrefix_succ (a : Fin 2) (w : List Bool) (n : ℕ) :
    stringsPrefix a w (n + 1) =
      let prev := stringsPrefix a w n
      if blockAt a w (n + 1) = (false, true) then prev
      else match prev with
        | (u, v) :: rest =>
          if u = n ∧ ¬ isBlockSpot01 a w (n + 1) then (n + 1, v) :: rest
          else (n + 1, n + 1) :: prev
        | [] => [(n + 1, n + 1)] := (rfl)

/-- List of all maximal strings `(u, v)` of `w` in left-to-right (descending) order. -/
def stringsOfWord (a : Fin 2) (w : List Bool) : List (ℕ × ℕ) :=
  stringsPrefix a w (w.length / 2)

theorem stringsOfWord_def (a : Fin 2) (w : List Bool) :
    stringsOfWord a w = stringsPrefix a w (w.length / 2) := (rfl)

private lemma stringsPrefix_bounds (a : Fin 2) (w : List Bool) (n : ℕ) :
    ∀ uv ∈ stringsPrefix a w n, 1 ≤ uv.2 ∧ uv.2 ≤ uv.1 ∧ uv.1 ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stringsPrefix_succ]; dsimp only; split_ifs with hblk
    · exact fun uv huv ↦ let h := ih uv huv; ⟨h.1, h.2.1, by omega⟩
    · cases hprev : stringsPrefix a w n with
      | nil =>
        intro uv huv; rw [List.mem_singleton] at huv; subst huv; exact ⟨by omega, le_rfl, le_rfl⟩
      | cons p rest =>
        rcases p with ⟨u₀, v₀⟩; dsimp only; split_ifs with hc <;> intro uv huv <;>
          rcases List.mem_cons.mp huv with rfl | huv'
        · have h := ih (u₀, v₀) (by rw [hprev]; simp); exact ⟨h.1, by omega, le_rfl⟩
        · have h := ih uv (by rw [hprev]; exact List.mem_cons_of_mem _ huv')
          exact ⟨h.1, h.2.1, by omega⟩
        · exact ⟨by omega, le_rfl, le_rfl⟩
        · have h := ih uv (by rw [hprev]; exact huv'); exact ⟨h.1, h.2.1, by omega⟩

private lemma stringsPrefix_pairwise (a : Fin 2) (w : List Bool) (n : ℕ) :
    (stringsPrefix a w n).Pairwise (fun uv₁ uv₂ ↦ uv₂.1 < uv₁.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stringsPrefix_succ]; dsimp only; split_ifs
    · exact ih
    · cases hprev : stringsPrefix a w n with
      | nil => simp
      | cons p rest =>
        rcases p with ⟨u₀, v₀⟩; rw [hprev] at ih
        obtain ⟨hpw, ih_rest⟩ := List.pairwise_cons.mp ih; dsimp only; split_ifs
        · exact List.pairwise_cons.mpr ⟨hpw, ih_rest⟩
        · refine List.pairwise_cons.mpr ⟨fun uv huv ↦ ?_, ih⟩
          have hb := stringsPrefix_bounds a w n uv (by rw [hprev]; exact huv)
          exact by dsimp only; omega

private lemma stringsPrefix_head_eq (a : Fin 2) (w : List Bool) {n : ℕ} (hn : 1 ≤ n)
    (hblk : blockAt a w n ≠ (false, true)) :
    ∃ v rest, stringsPrefix a w n = (n, v) :: rest := by
  rcases n with _ | n
  · omega
  · rw [stringsPrefix_succ, ite_eq_right hblk]
    cases stringsPrefix a w n with
    | nil => exact ⟨n + 1, [], rfl⟩
    | cons p rest => rcases p with ⟨_, _⟩; dsimp only; split_ifs <;> exact ⟨_, _, rfl⟩

private def IsPrefixString (a : Fin 2) (w : List Bool) (n u v : ℕ) : Prop :=
  1 ≤ v ∧ v ≤ u ∧ u ≤ n ∧
    (∀ k, v ≤ k → k ≤ u → blockAt a w k ≠ (false, true)) ∧
    (∀ k, v < k → k ≤ u → ¬ isBlockSpot01 a w k) ∧
    (v = 1 ∨ blockAt a w (v - 1) = (false, true) ∨ isBlockSpot01 a w v) ∧
    (u = n ∨ blockAt a w (u + 1) = (false, true) ∨ isBlockSpot01 a w (u + 1))

private lemma mem_stringsPrefix_iff (a : Fin 2) (w : List Bool) (n u v : ℕ) :
    (u, v) ∈ stringsPrefix a w n ↔ IsPrefixString a w n u v := by
  induction n generalizing u v with
  | zero => simp only [stringsPrefix_zero, List.not_mem_nil, IsPrefixString, false_iff]; omega
  | succ n ih =>
    rw [stringsPrefix_succ]; dsimp only
    by_cases hblk : blockAt a w (n + 1) = (false, true)
    · rw [ite_eq_left hblk, ih]
      refine ⟨fun ⟨hv, hvu, hu, hno, hns, hL, hR⟩ ↦
          ⟨hv, hvu, by omega, hno, hns, hL,
            hR.elim (fun h ↦ Or.inr (Or.inl (h.symm ▸ hblk))) Or.inr⟩,
        fun ⟨hv, hvu, hu, hno, hns, hL, hR⟩ ↦ ?_⟩
      have hun : u ≤ n := by
        by_contra hgt; obtain rfl : u = n + 1 := by omega
        exact hno (n + 1) hvu le_rfl hblk
      refine ⟨hv, hvu, hun, hno, hns, hL, ?_⟩
      rcases eq_or_ne u n with rfl | hne
      · exact Or.inl rfl
      · rcases hR with h | h | h <;> [omega; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
    · rw [ite_eq_right hblk]
      have hnew_iff : (n = 0 ∨ blockAt a w n = (false, true) ∨ isBlockSpot01 a w (n + 1)) →
          ∀ u v, ((u, v) ∈ (n + 1, n + 1) :: stringsPrefix a w n ↔
            IsPrefixString a w (n + 1) u v) := fun hsep u v ↦ by
        rw [List.mem_cons, Prod.mk.injEq, ih]
        refine ⟨fun h ↦ ?_, fun ⟨hv, hvu, hu, hno, hns, hL, hR⟩ ↦ ?_⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨hv, hvu, hu, hno, hns, hL, hR⟩
          · refine ⟨by omega, le_rfl, le_rfl, fun k hk1 hk2 ↦ (show k = n + 1 by omega) ▸ hblk,
              fun _ _ _ ↦ by omega, ?_, Or.inl rfl⟩
            rcases hsep with rfl | h | h <;>
              [exact Or.inl rfl; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
          · refine ⟨hv, hvu, by omega, hno, hns, hL, ?_⟩
            rcases hR with rfl | h | h
            · rcases hsep with h0 | hbn | hsp <;>
                [omega; exact absurd hbn (hno u hvu le_rfl); exact Or.inr (Or.inr hsp)]
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
        · rcases eq_or_ne u (n + 1) with rfl | hne
          · left; refine ⟨rfl, by_contra fun hvne ↦ ?_⟩
            rcases hsep with rfl | hbn | hsp <;>
              [omega; exact hno n (by omega) (by omega) hbn;
               exact hns (n + 1) (by omega) le_rfl hsp]
          · right; refine ⟨hv, hvu, by omega, hno, hns, hL, ?_⟩
            rcases eq_or_ne u n with rfl | _
            · exact Or.inl rfl
            · rcases hR with h | h | h <;>
                [exact absurd h hne; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
      cases hprev : stringsPrefix a w n with
      | nil =>
        have hsep : n = 0 ∨ blockAt a w n = (false, true) ∨ isBlockSpot01 a w (n + 1) := by
          by_contra! h
          obtain ⟨_, _, hcons⟩ := stringsPrefix_head_eq a w (Nat.pos_of_ne_zero h.1) h.2.1
          simp [hprev] at hcons
        dsimp only
        rw [show [(n + 1, n + 1)] = (n + 1, n + 1) :: stringsPrefix a w n by rw [hprev]]
        exact hnew_iff hsep u v
      | cons p rest =>
        rcases p with ⟨u₀, v₀⟩; dsimp only
        by_cases hc : u₀ = n ∧ ¬ isBlockSpot01 a w (n + 1)
        · rw [ite_eq_left hc]; rcases hc with ⟨rfl, hns_top⟩
          have hp := stringsPrefix_pairwise a w u₀; rw [hprev, List.pairwise_cons] at hp
          have hs₀ : IsPrefixString a w u₀ u₀ v₀ := (ih u₀ v₀).mp (by rw [hprev]; simp)
          rw [List.mem_cons, Prod.mk.injEq]
          refine ⟨fun h ↦ ?_, fun ⟨hv, hvu, hu, hno, hns, hL, hR⟩ ↦ ?_⟩
          · rcases h with ⟨rfl, rfl⟩ | hmem
            · exact ⟨hs₀.1, by have := hs₀.2.1; omega, le_rfl,
                fun k hk1 hk2 ↦
                  if hk : k = u₀ + 1 then hk ▸ hblk else hs₀.2.2.2.1 k hk1 (by omega),
                fun k hk1 hk2 ↦
                  if hk : k = u₀ + 1 then hk ▸ hns_top else hs₀.2.2.2.2.1 k hk1 (by omega),
                hs₀.2.2.2.2.2.1, Or.inl rfl⟩
            · have hs := (ih u v).mp (by rw [hprev]; exact List.mem_cons_of_mem _ hmem)
              have hlt : u < v₀ := hp.1 (u, v) hmem
              refine ⟨hs.1, hs.2.1, by have := hs.2.2.1; omega,
                hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, ?_⟩
              rcases hs.2.2.2.2.2.2 with heq | hR | hR <;>
                [exact absurd heq (by have := hs₀.2.1; omega);
                 exact Or.inr (Or.inl hR); exact Or.inr (Or.inr hR)]
          · rcases eq_or_ne u (u₀ + 1) with rfl | hne
            · have hvn : v ≤ u₀ := by
                by_contra hgt; obtain rfl : v = u₀ + 1 := by omega
                rcases hL with h1 | hb | hs
                · have := hs₀.1; have := hs₀.2.1; omega
                · exact hs₀.2.2.2.1 u₀ hs₀.2.1 le_rfl hb
                · exact hns_top hs
              have hmem := (ih u₀ v).mpr ⟨hv, hvn, le_rfl, fun k hk1 hk2 ↦ hno k hk1 (by omega),
                fun k hk1 hk2 ↦ hns k hk1 (by omega), hL, Or.inl rfl⟩
              rw [hprev, List.mem_cons, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, rfl⟩ | hrest
              · exact Or.inl ⟨rfl, rfl⟩
              · exfalso; have := hp.1 (u₀, v) hrest; have := hs₀.2.1; omega
            · have hun : u < u₀ := by
                by_contra hge; obtain rfl : u = u₀ := by omega
                rcases hR with hR | hR | hR <;> [exact hne hR; exact hblk hR; exact hns_top hR]
              have hmem := (ih u v).mpr ⟨hv, hvu, by omega, hno, hns, hL, by
                rcases hR with h | h | h <;>
                  [exact absurd h hne; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]⟩
              rw [hprev, List.mem_cons, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, _⟩ | hrest <;> [omega; exact Or.inr hrest]
        · rw [ite_eq_right hc]
          have hsep : n = 0 ∨ blockAt a w n = (false, true) ∨ isBlockSpot01 a w (n + 1) := by
            by_contra! h
            obtain ⟨_, _, hcons⟩ := stringsPrefix_head_eq a w (Nat.pos_of_ne_zero h.1) h.2.1
            rw [hprev] at hcons
            exact hc ⟨(Prod.mk.inj (List.cons.inj hcons).1).1, h.2.2⟩
          rw [show (n + 1, n + 1) :: (u₀, v₀) :: rest =
            (n + 1, n + 1) :: stringsPrefix a w n by rw [hprev]]
          exact hnew_iff hsep u v

private lemma stringsPrefix_covers (a : Fin 2) (w : List Bool) (n : ℕ) :
    ∀ k, 1 ≤ k → k ≤ n → blockAt a w k ≠ (false, true) →
      ∃ uv ∈ stringsPrefix a w n, uv.2 ≤ k ∧ k ≤ uv.1 := by
  induction n with
  | zero => intro k hk1 hk2; omega
  | succ n ih =>
    intro k hk1 hk2 hblk
    rcases eq_or_ne k (n + 1) with rfl | hne
    · obtain ⟨v, _, hcons⟩ := stringsPrefix_head_eq a w hk1 hblk
      have hb := stringsPrefix_bounds a w (n + 1) (n + 1, v) (by rw [hcons]; simp)
      exact ⟨(n + 1, v), by rw [hcons]; simp, hb.2.1, le_rfl⟩
    · obtain ⟨⟨u, v⟩, huv, hv, hu⟩ := ih k hk1 (by omega) hblk
      rw [stringsPrefix_succ]; dsimp only
      by_cases hbn : blockAt a w (n + 1) = (false, true)
      · rw [ite_eq_left hbn]; exact ⟨(u, v), huv, hv, hu⟩
      · rw [ite_eq_right hbn]
        cases hprev : stringsPrefix a w n with
        | nil => simp [hprev] at huv
        | cons p rest =>
          rcases p with ⟨u₀, v₀⟩; dsimp only; split_ifs
          · rw [hprev, List.mem_cons] at huv
            rcases huv with h | h
            · exact ⟨(n + 1, v₀), List.mem_cons_self, (Prod.mk.inj h).2 ▸ hv, by omega⟩
            · exact ⟨(u, v), List.mem_cons_of_mem _ h, hv, hu⟩
          · exact ⟨(u, v), List.mem_cons_of_mem _ (by rw [← hprev]; exact huv), hv, hu⟩

theorem mem_stringsOfWord_iff {a : Fin 2} {w : List Bool} {u v : ℕ} :
    (u, v) ∈ stringsOfWord a w ↔ IsString a w u v := by
  rw [stringsOfWord_def, mem_stringsPrefix_iff, isString_iff_boundaries, IsPrefixString]

theorem stringsOfWord_pairwise (a : Fin 2) (w : List Bool) :
    (stringsOfWord a w).Pairwise (fun uv₁ uv₂ ↦ uv₂.1 < uv₁.2) :=
  stringsPrefix_pairwise a w (w.length / 2)

theorem stringsOfWord_bounds (a : Fin 2) (w : List Bool) :
    ∀ uv ∈ stringsOfWord a w, 1 ≤ uv.2 ∧ uv.2 ≤ uv.1 ∧ uv.1 ≤ w.length / 2 :=
  stringsPrefix_bounds a w (w.length / 2)

theorem blockAt_eq_zero_one_of_not_in_strings {a : Fin 2} {w : List Bool} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ w.length / 2) :
    (¬ ∃ uv ∈ stringsOfWord a w, uv.2 ≤ k ∧ k ≤ uv.1) ↔ blockAt a w k = (false, true) := by
  refine ⟨fun hnot ↦ by_contra fun hne ↦
      hnot (stringsPrefix_covers a w (w.length / 2) k hk1 hk2 hne),
    fun hblk ⟨⟨u, v⟩, huv, hv, hu⟩ ↦
      ((isString_def a w u v).mp (mem_stringsOfWord_iff.mp huv)).2.2.2.1 k hv hu hblk⟩

private lemma stringLeftEnergy_step {a : Fin 2} {w : List Bool} {n v : ℕ}
    (hv : 1 ≤ v) (hvn : v ≤ n + 1) :
    stringLeftEnergy a w (n + 2) v = stringLeftEnergy a w (n + 1) v +
      ((2 * (n + 1) : ℤ) * ((hLeft (bitAt a w (2 * (n + 1) + 1)) (bitAt a w (2 * (n + 1))) : ℤ) -
        (hLeft (groundBit 0 (2 * (n + 1) + 1)) (groundBit 0 (2 * (n + 1))) : ℤ)) +
       ((2 * (n + 1) + 1 : ℤ) * ((hLeft (bitAt a w (2 * (n + 1) + 2))
         (bitAt a w (2 * (n + 1) + 1)) : ℤ) -
         (hLeft (groundBit 0 (2 * (n + 1) + 2)) (groundBit 0 (2 * (n + 1) + 1)) : ℤ)))) := by
  rw [stringLeftEnergy_def, stringLeftEnergy_def,
    show 2 * (n + 2) = 2 * (n + 1) + 1 + 1 by omega,
    sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
  push_cast; ring

private lemma sum_stringsPrefix_eq (a : Fin 2) (w : List Bool) (n : ℕ) :
    ((stringsPrefix a w n).map fun uv ↦ stringLeftEnergy a w uv.1 uv.2).sum =
      ∑ j ∈ Ico 1 (2 * n), (j : ℤ) *
        ((hLeft (bitAt a w (j + 1)) (bitAt a w j) : ℤ) -
          (hLeft (groundBit 0 (j + 1)) (groundBit 0 j) : ℤ)) := by
  let f : ℕ → ℤ := fun j ↦ (j : ℤ) *
    ((hLeft (bitAt a w (j + 1)) (bitAt a w j) : ℤ) -
      (hLeft (groundBit 0 (j + 1)) (groundBit 0 j) : ℤ))
  change _ = ∑ j ∈ Ico 1 (2 * n), f j
  induction n with
  | zero => simp
  | succ n _ =>
    rcases n with _ | n
    · rw [stringsPrefix_succ, stringsPrefix_zero, show 2 * (0 + 1) = 1 + 1 by omega,
        Nat.Ico_succ_singleton, sum_singleton]; dsimp only
      by_cases hblk : blockAt a w 1 = (false, true)
      · rw [ite_eq_left hblk]; rw [blockAt_def, Prod.mk.injEq] at hblk; dsimp only [f]
        simp [show (1 + 1 : ℕ) = 2 by rfl, hblk.1, hblk.2, hLeft_groundBit_zero_odd 1 le_rfl]
      · rw [ite_eq_right hblk]; simp [stringLeftEnergy_def, Nat.Ico_succ_singleton, f]
    · rename_i ih
      rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by omega,
        sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ← ih, stringsPrefix_succ]
      dsimp only
      have hg_odd : blockAt a w (n + 2) = (false, true) → f (2 * (n + 1) + 1) = 0 := fun h ↦ by
        rw [blockAt_def, Prod.mk.injEq] at h; dsimp only [f]
        rw [show 2 * (n + 1) + 1 + 1 = 2 * (n + 2) by omega,
          show 2 * (n + 1) + 1 = 2 * (n + 2) - 1 by omega,
          h.1, h.2, hLeft_false_true, hLeft_groundBit_zero_odd (n + 2) (by omega)]; simp
      have h_even : (bitAt a w (2 * (n + 1) + 1) = true ∨ bitAt a w (2 * (n + 1)) = false) →
          f (2 * (n + 1)) = 0 := fun h1 ↦ by
        dsimp only [f]
        have hl : hLeft (bitAt a w (2 * (n + 1) + 1)) (bitAt a w (2 * (n + 1))) = 1 := by
          rcases h1 with h | h <;> rw [h] <;> cases bitAt a w _ <;> simp
        rw [hl, show 2 * (n + 1) + 1 = 2 * (n + 2) - 1 by omega,
          show 2 * (n + 1) = 2 * (n + 2) - 2 by omega,
          hLeft_groundBit_zero_even (n + 2) (by omega)]; simp
      have hsingle : stringLeftEnergy a w (n + 1 + 1) (n + 1 + 1) = f (2 * (n + 1) + 1) := by
        rw [stringLeftEnergy_def, show 2 * (n + 1 + 1) - 1 = 2 * (n + 1) + 1 by omega,
          show 2 * (n + 1 + 1) = (2 * (n + 1) + 1) + 1 by omega,
          Nat.Ico_succ_singleton, sum_singleton]
      by_cases hblk : blockAt a w (n + 2) = (false, true)
      · rw [ite_eq_left hblk, hg_odd hblk, h_even (Or.inl <| by
          rw [blockAt_def, Prod.mk.injEq] at hblk
          rw [show 2 * (n + 1) + 1 = 2 * (n + 2) - 1 by omega]; exact hblk.2), add_zero, add_zero]
      · rw [ite_eq_right hblk]
        cases hprev : stringsPrefix a w (n + 1) with
        | nil =>
          have hbn : blockAt a w (n + 1) = (false, true) := by
            by_contra hne; obtain ⟨_, _, hcons⟩ := stringsPrefix_head_eq a w (by omega) hne
            simp [hprev] at hcons
          have h2 := h_even (Or.inr (by rw [blockAt_def, Prod.mk.injEq] at hbn; exact hbn.1))
          simp [hsingle, h2]
        | cons p rest =>
          rcases p with ⟨u₀, v₀⟩; dsimp only; split_ifs with hc
          · rcases hc with ⟨rfl, _⟩
            have hb := stringsPrefix_bounds a w (n + 1) (n + 1, v₀) (by rw [hprev]; simp)
            simp only [List.map_cons, List.sum_cons]
            have hstep := stringLeftEnergy_step (a := a) (w := w) hb.1 hb.2.1
            dsimp only [f]; push_cast at hstep ⊢; linarith
          · have hsep : blockAt a w (n + 1) = (false, true) ∨ isBlockSpot01 a w (n + 2) := by
              by_contra! h
              obtain ⟨_, _, hcons⟩ := stringsPrefix_head_eq a w (by omega) h.1
              rw [hprev] at hcons; exact hc ⟨(Prod.mk.inj (List.cons.inj hcons).1).1, h.2⟩
            have h2 := h_even <| by
              rcases hsep with hbn | hsp
              · rw [blockAt_def, Prod.mk.injEq] at hbn; exact Or.inr hbn.1
              · rw [isBlockSpot01_def] at hsp
                simpa [show 2 * (n + 2) - 1 = 2 * (n + 1) + 1 by omega,
                  show 2 * (n + 2) - 2 = 2 * (n + 1) by omega] using hsp.2.2
            simp only [List.map_cons, List.sum_cons]; rw [hsingle, h2, add_zero, add_comm (f _)]

private lemma sum_stringsOfWord_eq_sum_stringLeftEnergy (a : Fin 2) (w : List Bool) :
    ((stringsOfWord a w).map fun uv ↦ (uv.1 : ℤ) + uv.2 - 1).sum =
      ((stringsOfWord a w).map fun uv ↦ stringLeftEnergy a w uv.1 uv.2).sum :=
  congrArg List.sum (List.map_congr_left fun _ huv ↦
    (stringLeftEnergy_eq (mem_stringsOfWord_iff.mp huv)).symm)

private lemma leftEnergyWord_zero_eq_sum_prefix (a : Fin 2) (w : List Bool) {m : ℕ}
    (hlen : w.length = 2 * m + a.val) (hcanon : a = 0 ∨ ¬ ([false, true] <+: w)) :
    leftEnergyWord 0 w = ((stringsOfWord a w).map fun uv ↦ (uv.1 : ℤ) + uv.2 - 1).sum := by
  rw [sum_stringsOfWord_eq_sum_stringLeftEnergy, stringsOfWord_def,
    show w.length / 2 = m by rw [hlen]; fin_cases a <;> omega, sum_stringsPrefix_eq]
  rcases m with _ | m
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen); subst hw0; simp
    · rcases w with _ | ⟨x, _ | _⟩ <;> simp_all
  · have hcong : ∀ j ∈ Ico 1 (2 * (m + 1)),
        (j : ℤ) * ((hLeft (w[w.length - 1 - j]!) (w[w.length - j]!) : ℤ) -
          (hLeft (groundBit 0 (j + 1)) (groundBit 0 j) : ℤ)) =
        (j : ℤ) * ((hLeft (bitAt a w (j + 1)) (bitAt a w j) : ℤ) -
          (hLeft (groundBit 0 (j + 1)) (groundBit 0 j) : ℤ)) := fun j hj ↦ by
      rw [mem_Ico] at hj; have ha := a.2
      rw [bitAt_eq_getElem! a w (by omega) (by omega), bitAt_eq_getElem! a w hj.1 (by omega),
        show w.length - (j + 1) = w.length - 1 - j by omega]
    rw [leftEnergyWord_def]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · exact sum_congr (by rw [show w.length = 2 * (m + 1) by simpa using hlen]) hcong
    · have hlen1 : w.length = 2 * (m + 1) + 1 := by simpa using hlen
      rw [show Ico 1 w.length = Ico 1 (2 * (m + 1) + 1) by rw [hlen1],
        sum_Ico_succ_top (by omega : 1 ≤ 2 * (m + 1))]
      have htop : ((2 * (m + 1) : ℕ) : ℤ) *
          ((hLeft (w[w.length - 1 - 2 * (m + 1)]!) (w[w.length - 2 * (m + 1)]!) : ℤ) -
            (hLeft (groundBit 0 (2 * (m + 1) + 1)) (groundBit 0 (2 * (m + 1))) : ℤ)) = 0 := by
        rw [hlen1, show (2 * (m + 1) + 1) - 1 - 2 * (m + 1) = 0 by omega,
          show (2 * (m + 1) + 1) - 2 * (m + 1) = 1 by omega]
        rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
        · simp at hlen1
        · simp at hlen1
        · have hno : ¬ ([false, true] <+: x :: y :: u) := hcanon.resolve_left (by decide)
          have hxy : (x, y) ≠ (false, true) := fun h ↦ by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hno ⟨u, rfl⟩
          rw [show (x :: y :: u)[0]! = x from rfl, show (x :: y :: u)[1]! = y from rfl,
            hLeft_ne_zero_one hxy, groundBit_pos 0 (by omega), groundBit_pos 0 (by omega),
            decide_eq_true (by omega), hLeft_true]; simp
      rw [htop, add_zero]; exact sum_congr rfl hcong

theorem leftEnergyWord_zero_eq_sum_strings {w : List Bool} (hw : w.length % 2 = 0) :
    leftEnergyWord 0 w = ((stringsOfWord 0 w).map fun uv ↦ (uv.1 : ℤ) + uv.2 - 1).sum :=
  leftEnergyWord_zero_eq_sum_prefix 0 w (m := w.length / 2) (by simp; omega) (Or.inl rfl)

theorem leftEnergyWord_one_eq_sum_strings {w : List Bool} (hw : IsCanonWord 1 w) :
    leftEnergyWord 1 w =
      ((stringsOfWord 1 w).map fun uv ↦ (uv.1 : ℤ) + uv.2 - 1).sum + (w.length / 2 : ℤ) := by
  obtain ⟨hmod, hno⟩ := (isCanonWord_iff 1 w).mp hw; simp only [Fin.val_one] at hmod
  have hlen : w.length = 2 * (w.length / 2) + 1 := by omega
  rw [leftEnergyWord_one_eq_zero_add hlen,
    leftEnergyWord_zero_eq_sum_prefix 1 w (by rw [Fin.val_one]; exact hlen) (Or.inr hno)]
  omega

private lemma count_false_sub_count_true_eq_sum_range (w : List Bool) :
    (w.count false : ℤ) - (w.count true : ℤ) =
      ∑ i ∈ range w.length, (if w[i]! then (-1 : ℤ) else 1) := by
  induction w with
  | nil => simp
  | cons b u ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, ← ih]
    cases b <;> simp <;> ring

private lemma count_false_sub_count_true_eq_sum_Ico (a : Fin 2) (w : List Bool) :
    (w.count false : ℤ) - (w.count true : ℤ) =
      ∑ j ∈ Ico 1 (w.length + 1), (if bitAt a w j then (-1 : ℤ) else 1) := by
  rw [count_false_sub_count_true_eq_sum_range]
  refine sum_bij' (fun i _ ↦ w.length - i) (fun j _ ↦ w.length - j)
    (fun _ hi ↦ mem_Ico.mpr (by rw [mem_range] at hi; omega))
    (fun _ hj ↦ mem_range.mpr (by rw [mem_Ico] at hj; omega))
    (fun _ hi ↦ by rw [mem_range] at hi; omega) (fun _ hj ↦ by rw [mem_Ico] at hj; omega)
    fun i hi ↦ ?_
  rw [mem_range] at hi; rw [bitAt_of_mem a w (by omega) (by omega)]
  simp only [show w.length - (w.length - i) = i by omega, getElem!_pos w i hi]

private lemma sum_Ico_sgn_eq_stringsPrefix (a : Fin 2) (w : List Bool) (n : ℕ) :
    ∑ j ∈ Ico 1 (2 * n + 1), (if bitAt a w j then (-1 : ℤ) else 1) =
      ((stringsPrefix a w n).map fun uv ↦
        (if bitAt a w (2 * uv.1) then (-1 : ℤ) else 1) +
          (if bitAt a w (2 * uv.2 - 1) then (-1 : ℤ) else 1)).sum := by
  let sgn : Bool → ℤ := fun b ↦ if b then -1 else 1
  change ∑ j ∈ Ico 1 (2 * n + 1), sgn (bitAt a w j) =
    ((stringsPrefix a w n).map fun uv ↦
      sgn (bitAt a w (2 * uv.1)) + sgn (bitAt a w (2 * uv.2 - 1))).sum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih, stringsPrefix_succ,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega]; dsimp only
    by_cases hblk : blockAt a w (n + 1) = (false, true)
    · rw [ite_eq_left hblk]; rw [blockAt_def, Prod.mk.injEq] at hblk
      rw [show 2 * n + 1 = 2 * (n + 1) - 1 by omega, hblk.1, hblk.2]; simp [sgn]
    · rw [ite_eq_right hblk]
      cases hprev : stringsPrefix a w n with
      | nil => simp [sgn, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring
      | cons p rest =>
        rcases p with ⟨u₀, v₀⟩; dsimp only; split_ifs with hc
        · rcases hc with ⟨rfl, hns⟩
          have hbits := bits_of_no_spot01 (by omega : 1 ≤ u₀ + 1) hblk hns
          rw [show 2 * (u₀ + 1) - 1 = 2 * u₀ + 1 by omega,
            show 2 * (u₀ + 1) - 2 = 2 * u₀ by omega] at hbits
          simp only [List.map_cons, List.sum_cons]; rw [hbits.1, hbits.2]; simp [sgn]; ring
        · simp [sgn, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring

theorem count_false_sub_count_true_eq_spinons {a : Fin 2} {w : List Bool} {m : ℕ}
    (hw : w.length = 2 * m + a.val) :
    (w.count false : ℤ) - w.count true =
      (if a = 1 then if bitAt 1 w (2 * m + 1) then -1 else 1 else 0) +
        ((stringsOfWord a w).map fun uv ↦
          (if bitAt a w (2 * uv.1) then (-1 : ℤ) else 1) +
            (if bitAt a w (2 * uv.2 - 1) then (-1 : ℤ) else 1)).sum := by
  rw [count_false_sub_count_true_eq_sum_Ico a w, stringsOfWord_def,
    show w.length / 2 = m by rw [hw]; fin_cases a <;> omega]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · rw [show w.length = 2 * m by simpa using hw, sum_Ico_sgn_eq_stringsPrefix]; simp
  · rw [show w.length = 2 * m + 1 by simpa using hw,
      show 2 * m + 1 + 1 = (2 * m + 1) + 1 by omega,
      sum_Ico_succ_top (by omega), sum_Ico_sgn_eq_stringsPrefix]
    simp; ring


end Papers.arxiv_2605_30806
