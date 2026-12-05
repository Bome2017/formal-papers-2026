module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_18356.Defs

import Papers.arxiv_2608_18356.DiophantinePairs
import Papers.arxiv_2608_18356.MeanValue
import Papers.arxiv_2608_18356.WaringFloor
import Papers.arxiv_2608_18356.WaringInequality

/-!
# Diophantine Pair Conjecture and Conditional Mean Value Improvements

Formalizes Section 4 (Concluding Remarks, `\label{conj:dioph}`, lines 724--743) of Ataleshvara
Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*
(`arXiv:2608.18356`, `MeanValEstimates.tex`), under standard Lean
axioms.

## Main declarations

- **Canonical conjecture predicates**:
  `Papers.«arxiv-2608.18356».DiophantinePairThreeTermBound`,
  `Papers.«arxiv-2608.18356».diophantinePairThreeTermBound_def`,
  `Papers.«arxiv-2608.18356».diophantinePairThreeTermBound_iff`,
  `Papers.«arxiv-2608.18356».DiophantinePairConjecture`,
  `Papers.«arxiv-2608.18356».diophantinePairConjecture_def`,
  `Papers.«arxiv-2608.18356».diophantinePairConjecture_iff`,
  `Papers.«arxiv-2608.18356».diopairDeltaSolFinset`.
- **Unconditional base cases**:
  `Papers.«arxiv-2608.18356».diophantinePairThreeTermBound_of_isAdmissible`,
  `Papers.«arxiv-2608.18356».diophantinePairThreeTermBound_zero`,
  `Papers.«arxiv-2608.18356».diophantinePairThreeTermBound_two`,
  `Papers.«arxiv-2608.18356».diophantinePairThreeTermBound_two_three`,
  `Papers.«arxiv-2608.18356».diophantinePairThreeTermBound_of_vinogradov`.
- **Admissibility implication**:
  `Papers.«arxiv-2608.18356».isAdmissibleDiophantinePair_of_threeTermBound`,
  `Papers.«arxiv-2608.18356».isAdmissibleDiophantinePair_of_conjecture`.
- **Conditional Section 4 improvements**:
  `Papers.«arxiv-2608.18356».conjDiopairSeq`,
  `Papers.«arxiv-2608.18356».conjDiopairSeq_def`,
  `Papers.«arxiv-2608.18356».conjDiopairSeq_admissible`,
  `Papers.«arxiv-2608.18356».conjDiopairSeq_threshold_le`,
  `Papers.«arxiv-2608.18356».sharp_conj_add_two_le_eight_bound`,
  `Papers.«arxiv-2608.18356».meanValue_sharp_of_conjecture`,
  `Papers.«arxiv-2608.18356».meanValue_main_of_conjecture`,
  `Papers.«arxiv-2608.18356».meanValue_main_full_of_ge_of_conjecture`,
  `Papers.«arxiv-2608.18356».hasIneqWaringAsymptotic_of_conjecture`,
  `Papers.«arxiv-2608.18356».minVarsIneqWaring_le_of_conjecture`,
  `Papers.«arxiv-2608.18356».hasFloorWaringAsymptotic_of_conjecture`,
  `Papers.«arxiv-2608.18356».minVarsFloorWaring_le_of_conjecture`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:conc}`, lines 724--743) of
`MeanValEstimates.tex` (`arXiv:2608.18356`):
- `\label{conj:dioph}` (lines 729--736): `DiophantinePairThreeTermBound`,
  `DiophantinePairConjecture`, `isAdmissibleDiophantinePair_of_threeTermBound`,
  `isAdmissibleDiophantinePair_of_conjecture`.
- Generalized $\delta$-system (lines 738--740): `diopairDeltaSolFinset`.
- Conditional improvements $2r \ge \theta^2 + C\theta^{3/2}$ and
  $\widetilde{G}_0(\theta), \widetilde{G}_1(\theta) \le \theta^2 + C\theta^{3/2} + 1$ with
  $C = 8 < 9$ (lines 742--743):
  `conjDiopairSeq`, `sharp_conj_add_two_le_eight_bound`, `meanValue_sharp_of_conjecture`,
  `meanValue_main_of_conjecture`, `meanValue_main_full_of_ge_of_conjecture`,
  `hasIneqWaringAsymptotic_of_conjecture`, `minVarsIneqWaring_le_of_conjecture`,
  `hasFloorWaringAsymptotic_of_conjecture`, `minVarsFloorWaring_le_of_conjecture`.

## Formalization notes

Two printed typos appear in `\label{conj:dioph}` (lines 730--735) and line 739 of
`MeanValEstimates.tex`:
- Lines 730, 734, and 735 write `\mathcal{C}_{m,k}(X)` for `\mathcal{C}_{m,k}(Y)` while the
  constraints and upper bounds are in `Y`.
- Lines 731 and 739 write `- x_k^i - \cdots - x_{2m}^i` for
  `- x_{m+1}^i - \cdots - x_{2m}^i`, matching `\label{def:diopair}` (lines 109--114).
Both are formalized using the intended system `Papers.«arxiv-2608.18356».diopairSolFinset`.
-/

public section

namespace Papers.arxiv_2608_18356

open CircleMethod MeasureTheory
open scoped BigOperators

/-! ### 1. Canonical conjecture predicates and generalized δ-system -/

/-- The conjectured three-term bound for `diopairSolFinset m k C₀ C Y`: for `2 ≤ k`, positive
constants `C₀` and `C : Fin (k - 1) → ℝ`, and `ε > 0`,
`|\mathcal{C}_{m,k}(Y)| \ll_{C_0,\ldots,C_{k-1},\varepsilon}
Y^\varepsilon (Y^m + Y^{2m(1 - 1/k)} + Y^{2m - (k-1)/2})` for all `Y ≥ 1`. -/
def DiophantinePairThreeTermBound (m k : ℕ) : Prop :=
  2 ≤ k ∧ ∀ (C₀ : ℝ) (C : Fin (k - 1) → ℝ), 0 < C₀ → (∀ i, 0 < C i) → ∀ {ε : ℝ}, 0 < ε →
    ∃ A > 0, ∀ Y : ℝ, 1 ≤ Y →
      ((diopairSolFinset m k C₀ C Y).card : ℝ) ≤
        A * Y ^ ε *
          (Y ^ (m : ℝ) + Y ^ (2 * (m : ℝ) * (1 - (k : ℝ)⁻¹)) +
            Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2)))

/-- Definitional equality for `Papers.«arxiv-2608.18356».DiophantinePairThreeTermBound`. -/
theorem diophantinePairThreeTermBound_def (m k : ℕ) :
    DiophantinePairThreeTermBound m k =
      (2 ≤ k ∧ ∀ (C₀ : ℝ) (C : Fin (k - 1) → ℝ), 0 < C₀ → (∀ i, 0 < C i) →
        ∀ {ε : ℝ}, 0 < ε → ∃ A > 0, ∀ Y : ℝ, 1 ≤ Y →
          ((diopairSolFinset m k C₀ C Y).card : ℝ) ≤
            A * Y ^ ε *
              (Y ^ (m : ℝ) + Y ^ (2 * (m : ℝ) * (1 - (k : ℝ)⁻¹)) +
                Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2)))) := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2608.18356».DiophantinePairThreeTermBound`. -/
theorem diophantinePairThreeTermBound_iff (m k : ℕ) :
    DiophantinePairThreeTermBound m k ↔
      2 ≤ k ∧ ∀ (C₀ : ℝ) (C : Fin (k - 1) → ℝ), 0 < C₀ → (∀ i, 0 < C i) →
        ∀ {ε : ℝ}, 0 < ε → ∃ A > 0, ∀ Y : ℝ, 1 ≤ Y →
          ((diopairSolFinset m k C₀ C Y).card : ℝ) ≤
            A * Y ^ ε *
              (Y ^ (m : ℝ) + Y ^ (2 * (m : ℝ) * (1 - (k : ℝ)⁻¹)) +
                Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2))) := by
  rw [diophantinePairThreeTermBound_def]

/-- The conjectured universal Diophantine pair estimate: `DiophantinePairThreeTermBound m k`
holds for every `m : ℕ` and `k ≥ 2`. -/
def DiophantinePairConjecture : Prop :=
  ∀ (m k : ℕ), 2 ≤ k → DiophantinePairThreeTermBound m k

/-- Definitional equality for `Papers.«arxiv-2608.18356».DiophantinePairConjecture`. -/
theorem diophantinePairConjecture_def :
    DiophantinePairConjecture =
      ∀ (m k : ℕ), 2 ≤ k → DiophantinePairThreeTermBound m k := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2608.18356».DiophantinePairConjecture`. -/
theorem diophantinePairConjecture_iff :
    DiophantinePairConjecture ↔
      ∀ (m k : ℕ), 2 ≤ k → DiophantinePairThreeTermBound m k := by
  rw [diophantinePairConjecture_def]

private lemma abs_intCast_le_iff_mem_Icc_floor {x : ℤ} {R : ℝ} :
    |(x : ℝ)| ≤ R ↔ x ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
  rw [abs_le, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith)),
    Int.le_floor.mpr h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have h1' : ((-x : ℤ) : ℝ) ≤ R := Int.le_floor.mp (neg_le.mp h1)
  push_cast at h1'
  exact ⟨by linarith, Int.le_floor.mp h2⟩

private lemma abs_intCast_le_iff_mem_Icc_natFloor {x : ℤ} {R : ℝ} (hR : 0 ≤ R) :
    |(x : ℝ)| ≤ R ↔ x ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ) := by
  rw [abs_intCast_le_iff_mem_Icc_floor, Int.natCast_floor_eq_floor hR]

private lemma card_Icc_neg_natFloor_le {R C S : ℝ} (hR : 0 ≤ R) (hS : 1 ≤ S) (hRS : R ≤ C * S) :
    ((Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)).card : ℝ) ≤ (2 * C + 1) * S := by
  have hc : (Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)).card = 2 * ⌊R⌋₊ + 1 := by
    rw [Int.card_Icc]; omega
  rw [hc]; push_cast; nlinarith [Nat.floor_le hR]

/-- Generalized `δ`-system of integer pairs `(x, y)` with coordinates bounded by `C₀ * Y` and
power-sum differences `|∑ j, (x j ^ (i + 1) - y j ^ (i + 1))| ≤ C i * Y ^ (δ * (i + 1))` for all
`i : Fin (k - 1)`. -/
noncomputable def diopairDeltaSolFinset (m k : ℕ) (C₀ : ℝ) (C : Fin (k - 1) → ℝ)
    (δ Y : ℝ) : Finset ((Fin m → ℤ) × (Fin m → ℤ)) :=
  let box := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-⌊C₀ * Y⌋) ⌊C₀ * Y⌋
  (box ×ˢ box).filter fun p ↦ ∀ i : Fin (k - 1),
    |((∑ j : Fin m, (p.1 j ^ (i.val + 1) - p.2 j ^ (i.val + 1)) : ℤ) : ℝ)| ≤
      C i * Y ^ (δ * (i.val + 1 : ℝ))

/-- Definitional equality for `Papers.«arxiv-2608.18356».diopairDeltaSolFinset`. -/
theorem diopairDeltaSolFinset_def (m k : ℕ) (C₀ : ℝ) (C : Fin (k - 1) → ℝ) (δ Y : ℝ) :
    diopairDeltaSolFinset m k C₀ C δ Y =
      ((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-⌊C₀ * Y⌋) ⌊C₀ * Y⌋) ×ˢ
        (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-⌊C₀ * Y⌋) ⌊C₀ * Y⌋)).filter fun p ↦
          ∀ i : Fin (k - 1),
            |((∑ j : Fin m, (p.1 j ^ (i.val + 1) - p.2 j ^ (i.val + 1)) : ℤ) : ℝ)| ≤
              C i * Y ^ (δ * (i.val + 1 : ℝ)) := by
  rfl

/-- Membership characterization for `Papers.«arxiv-2608.18356».diopairDeltaSolFinset`. -/
@[simp, grind =]
theorem mem_diopairDeltaSolFinset {m k : ℕ} {C₀ : ℝ} {C : Fin (k - 1) → ℝ} {δ Y : ℝ}
    {p : (Fin m → ℤ) × (Fin m → ℤ)} :
    p ∈ diopairDeltaSolFinset m k C₀ C δ Y ↔
      (∀ j : Fin m, |(p.1 j : ℝ)| ≤ C₀ * Y) ∧ (∀ j : Fin m, |(p.2 j : ℝ)| ≤ C₀ * Y) ∧
        ∀ i : Fin (k - 1),
          |((∑ j : Fin m, (p.1 j ^ (i.val + 1) - p.2 j ^ (i.val + 1)) : ℤ) : ℝ)| ≤
            C i * Y ^ (δ * (i.val + 1 : ℝ)) := by
  simp only [diopairDeltaSolFinset_def, Finset.mem_filter, Finset.mem_product,
    Fintype.mem_piFinset, ← abs_intCast_le_iff_mem_Icc_floor]
  tauto

/-- At `δ = 1 - (k : ℝ)⁻¹`, `diopairDeltaSolFinset` coincides with `diopairSolFinset`. -/
theorem diopairDeltaSolFinset_one_sub_inv_eq (m k : ℕ) (C₀ : ℝ) (C : Fin (k - 1) → ℝ) (Y : ℝ) :
    diopairDeltaSolFinset m k C₀ C (1 - (k : ℝ)⁻¹) Y = diopairSolFinset m k C₀ C Y := by
  ext p
  simp only [mem_diopairDeltaSolFinset, mem_diopairSolFinset, mul_comm (1 - (k : ℝ)⁻¹)]

/-! ### 2. Unconditional base cases -/

/-- Any admissible Diophantine pair satisfies `DiophantinePairThreeTermBound`. -/
theorem diophantinePairThreeTermBound_of_isAdmissible {m k : ℕ}
    (h : IsAdmissibleDiophantinePair m k) : DiophantinePairThreeTermBound m k := by
  rw [isAdmissibleDiophantinePair_def] at h
  rw [diophantinePairThreeTermBound_def]
  refine ⟨h.1, fun C₀ C hC₀ hC ε hε ↦ ?_⟩
  obtain ⟨A, hA_pos, hA⟩ := h.2 C₀ C hC₀ hC hε
  refine ⟨A, hA_pos, fun Y hY ↦ ?_⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hsum_le : Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2)) ≤
      Y ^ (m : ℝ) + Y ^ (2 * (m : ℝ) * (1 - (k : ℝ)⁻¹)) +
        Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2)) := by
    have h1 : 0 ≤ Y ^ (m : ℝ) := Real.rpow_nonneg hY_pos.le _
    have h2 : 0 ≤ Y ^ (2 * (m : ℝ) * (1 - (k : ℝ)⁻¹)) := Real.rpow_nonneg hY_pos.le _
    linarith
  have hexp : (2 * m : ℝ) - ((k - 1 : ℝ) / 2) + ε =
      ε + (2 * (m : ℝ) - ((k - 1 : ℝ) / 2)) := by ring
  calc ((diopairSolFinset m k C₀ C Y).card : ℝ)
      ≤ A * Y ^ ((2 * m : ℝ) - ((k - 1 : ℝ) / 2) + ε) := hA Y hY
    _ = A * Y ^ ε * Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2)) := by
        rw [hexp, Real.rpow_add hY_pos, mul_assoc]
    _ ≤ A * Y ^ ε *
          (Y ^ (m : ℝ) + Y ^ (2 * (m : ℝ) * (1 - (k : ℝ)⁻¹)) +
            Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hA_pos.le (Real.rpow_nonneg hY_pos.le _))

/-- Unconditional base case `m = 0`: `DiophantinePairThreeTermBound 0 k` holds for all
`k ≥ 2`. -/
theorem diophantinePairThreeTermBound_zero (k : ℕ) (hk : 2 ≤ k) :
    DiophantinePairThreeTermBound 0 k := by
  rw [diophantinePairThreeTermBound_def]
  refine ⟨hk, fun C₀ C hC₀ hC ε hε ↦ ⟨1, one_pos, fun Y hY ↦ ?_⟩⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hcardR : ((diopairSolFinset 0 k C₀ C Y).card : ℝ) ≤ 1 := by
    exact_mod_cast Finset.card_le_one.mpr fun p _ q _ ↦ Subsingleton.elim p q
  have hY_eps : 1 ≤ Y ^ ε := Real.one_le_rpow hY hε.le
  have hterm : 1 ≤ Y ^ (0 : ℝ) + Y ^ (2 * (0 : ℝ) * (1 - (k : ℝ)⁻¹)) +
      Y ^ (2 * (0 : ℝ) - ((k - 1 : ℝ) / 2)) := by
    rw [Real.rpow_zero]
    have h1 : 0 ≤ Y ^ (2 * (0 : ℝ) * (1 - (k : ℝ)⁻¹)) := Real.rpow_nonneg hY_pos.le _
    have h2 : 0 ≤ Y ^ (2 * (0 : ℝ) - ((k - 1 : ℝ) / 2)) := Real.rpow_nonneg hY_pos.le _
    linarith
  calc ((diopairSolFinset 0 k C₀ C Y).card : ℝ)
      ≤ 1 := hcardR
    _ = 1 * 1 * 1 := by ring
    _ ≤ 1 * Y ^ ε *
          (Y ^ ((0 : ℕ) : ℝ) + Y ^ (2 * ((0 : ℕ) : ℝ) * (1 - (k : ℝ)⁻¹)) +
            Y ^ (2 * ((0 : ℕ) : ℝ) - ((k - 1 : ℝ) / 2))) := by
        simpa using mul_le_mul (mul_le_mul_of_nonneg_left hY_eps zero_le_one) hterm
          zero_le_one (mul_nonneg zero_le_one (Real.rpow_nonneg hY_pos.le _))

/-- Unconditional infinite family `k = 2`: `DiophantinePairThreeTermBound m 2` holds for every
`m : ℕ`. -/
theorem diophantinePairThreeTermBound_two (m : ℕ) : DiophantinePairThreeTermBound m 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact diophantinePairThreeTermBound_zero 2 le_rfl
  rw [diophantinePairThreeTermBound_def]
  refine ⟨le_rfl, fun C₀ C hC₀ hC ε hε ↦ ?_⟩
  have hC0 : 0 < C 0 := hC 0
  refine ⟨(2 * C₀ + 1) ^ (2 * m - 1) * (2 * C 0 + 1), by positivity, fun Y hY ↦ ?_⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  let R₁ : ℝ := C₀ * Y
  let R₂ : ℝ := C 0 * Y ^ (1 / 2 : ℝ)
  have hR₁ : 0 ≤ R₁ := mul_nonneg hC₀.le hY_pos.le
  have hR₂ : 0 ≤ R₂ := mul_nonneg hC0.le (Real.rpow_nonneg hY_pos.le _)
  let box₁ : Finset ℤ := Finset.Icc (-(⌊R₁⌋₊ : ℤ)) (⌊R₁⌋₊ : ℤ)
  let box₂ : Finset ℤ := Finset.Icc (-(⌊R₂⌋₊ : ℤ)) (⌊R₂⌋₊ : ℤ)
  let target : Finset (((Fin m → ℤ) × (Fin (m - 1) → ℤ)) × ℤ) :=
    ((Fintype.piFinset fun _ : Fin m ↦ box₁) ×ˢ
      (Fintype.piFinset fun _ : Fin (m - 1) ↦ box₁)) ×ˢ box₂
  let proj : (Fin m → ℤ) × (Fin m → ℤ) → ((Fin m → ℤ) × (Fin (m - 1) → ℤ)) × ℤ :=
    fun p ↦ ((p.1, fun i : Fin (m - 1) ↦ p.2 ⟨i.val, by omega⟩), ∑ j : Fin m, (p.1 j - p.2 j))
  have hcard_nat : (diopairSolFinset m 2 C₀ C Y).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn proj ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, mem_diopairSolFinset] at hp
      simp only [Finset.mem_coe, target, Finset.mem_product, Fintype.mem_piFinset, proj]
      refine ⟨⟨fun j ↦ (abs_intCast_le_iff_mem_Icc_natFloor hR₁).mp (hp.1 j),
        fun i ↦ (abs_intCast_le_iff_mem_Icc_natFloor hR₁).mp (hp.2.1 _)⟩, ?_⟩
      have h0 := hp.2.2 0
      simp only [Fin.val_zero, zero_add, pow_one, Nat.cast_ofNat] at h0
      rw [show ((0 : ℕ) + 1 : ℝ) * (1 - (2 : ℝ)⁻¹) = 1 / 2 by norm_num] at h0
      exact (abs_intCast_le_iff_mem_Icc_natFloor hR₂).mp h0
    · intro p _ q _ hpq
      have hp1 : p.1 = q.1 := congr_arg (fun w ↦ w.1.1) hpq
      have hp2_init : (fun i : Fin (m - 1) ↦ p.2 ⟨i.val, by omega⟩) =
          fun i : Fin (m - 1) ↦ q.2 ⟨i.val, by omega⟩ :=
        congr_arg (fun w ↦ w.1.2) hpq
      have hsum : ∑ j : Fin m, (p.1 j - p.2 j) = ∑ j : Fin m, (q.1 j - q.2 j) :=
        congr_arg Prod.snd hpq
      simp only [Finset.sum_sub_distrib, hp1] at hsum
      have hsum2 : ∑ j : Fin m, p.2 j = ∑ j : Fin m, q.2 j := by linarith
      let last : Fin m := ⟨m - 1, by omega⟩
      have hsum_er : ∑ j ∈ Finset.univ.erase last, p.2 j =
          ∑ j ∈ Finset.univ.erase last, q.2 j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hlt : j.val < m - 1 := by
            have hne := (Finset.mem_erase.mp hj).1
            have : j.val ≠ m - 1 := fun hval ↦ hne (Fin.ext hval)
            omega
          exact congr_fun hp2_init ⟨j.val, hlt⟩
      have hsplit_p := Finset.add_sum_erase Finset.univ p.2 (Finset.mem_univ last)
      have hsplit_q := Finset.add_sum_erase Finset.univ q.2 (Finset.mem_univ last)
      have hlast : p.2 last = q.2 last := by linarith
      refine Prod.ext hp1 (funext fun j ↦ ?_)
      by_cases hj : j = last
      · simpa [hj] using hlast
      · have hlt : j.val < m - 1 := by
          have : j.val ≠ m - 1 := fun hval ↦ hj (Fin.ext hval)
          omega
        exact congr_fun hp2_init ⟨j.val, hlt⟩
  have htarget_eq : (target.card : ℝ) = (box₁.card : ℝ) ^ (2 * m - 1) * (box₂.card : ℝ) := by
    have hm_exp : m + (m - 1) = 2 * m - 1 := by omega
    simp only [target, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast; rw [← pow_add, hm_exp]
  have hbox₁_bd : (box₁.card : ℝ) ≤ (2 * C₀ + 1) * Y :=
    card_Icc_neg_natFloor_le hR₁ hY le_rfl
  have hbox₂_bd : (box₂.card : ℝ) ≤ (2 * C 0 + 1) * Y ^ (1 / 2 : ℝ) :=
    card_Icc_neg_natFloor_le hR₂ (Real.one_le_rpow hY (by norm_num)) le_rfl
  have hpow₁_bd : (box₁.card : ℝ) ^ (2 * m - 1) ≤ ((2 * C₀ + 1) * Y) ^ (2 * m - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hbox₁_bd _
  have hY_exp : Y ^ (2 * m - 1) * Y ^ (1 / 2 : ℝ) =
      Y ^ (2 * (m : ℝ) - (((2 : ℕ) - 1 : ℝ) / 2)) := by
    rw [← Real.rpow_natCast Y (2 * m - 1), ← Real.rpow_add hY_pos]
    congr 1
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      exact_mod_cast (by omega : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1)
    rw [hcast]; norm_num; ring
  have hY_eps : 1 ≤ Y ^ ε := Real.one_le_rpow hY hε.le
  have hsum_ge : Y ^ (2 * (m : ℝ) - (((2 : ℕ) - 1 : ℝ) / 2)) ≤
      Y ^ (m : ℝ) + Y ^ (2 * (m : ℝ) * (1 - ((2 : ℕ) : ℝ)⁻¹)) +
        Y ^ (2 * (m : ℝ) - (((2 : ℕ) - 1 : ℝ) / 2)) := by
    have h1 : 0 ≤ Y ^ (m : ℝ) := Real.rpow_nonneg hY_pos.le _
    have h2 : 0 ≤ Y ^ (2 * (m : ℝ) * (1 - ((2 : ℕ) : ℝ)⁻¹)) := Real.rpow_nonneg hY_pos.le _
    exact le_add_of_nonneg_left (add_nonneg h1 h2)
  calc ((diopairSolFinset m 2 C₀ C Y).card : ℝ)
      ≤ (target.card : ℝ) := Nat.cast_le.mpr hcard_nat
    _ = (box₁.card : ℝ) ^ (2 * m - 1) * (box₂.card : ℝ) := htarget_eq
    _ ≤ ((2 * C₀ + 1) * Y) ^ (2 * m - 1) * ((2 * C 0 + 1) * Y ^ (1 / 2 : ℝ)) :=
        mul_le_mul hpow₁_bd hbox₂_bd (Nat.cast_nonneg _) (by positivity)
    _ = ((2 * C₀ + 1) ^ (2 * m - 1) * (2 * C 0 + 1)) * (Y ^ (2 * m - 1) * Y ^ (1 / 2 : ℝ)) := by
        rw [mul_pow]; ring
    _ = ((2 * C₀ + 1) ^ (2 * m - 1) * (2 * C 0 + 1)) * 1 *
          Y ^ (2 * (m : ℝ) - (((2 : ℕ) - 1 : ℝ) / 2)) := by
        rw [hY_exp, mul_one]
    _ ≤ ((2 * C₀ + 1) ^ (2 * m - 1) * (2 * C 0 + 1)) * Y ^ ε *
          (Y ^ (m : ℝ) + Y ^ (2 * (m : ℝ) * (1 - ((2 : ℕ) : ℝ)⁻¹)) +
            Y ^ (2 * (m : ℝ) - (((2 : ℕ) - 1 : ℝ) / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hY_eps (by positivity)) hsum_ge
          (Real.rpow_nonneg hY_pos.le _) (by positivity)

/-- Unconditional concrete witness `(m, k) = (2, 3)`: `DiophantinePairThreeTermBound 2 3`. -/
theorem diophantinePairThreeTermBound_two_three : DiophantinePairThreeTermBound 2 3 :=
  diophantinePairThreeTermBound_of_isAdmissible isAdmissibleDiophantinePair_two_three

/-- Unconditional Vinogradov regime: `DiophantinePairThreeTermBound m k` holds whenever `3 ≤ k`
and `k * (k - 1) / 2 ≤ m`. -/
theorem diophantinePairThreeTermBound_of_vinogradov {m k : ℕ} (hk : 3 ≤ k)
    (hm : k * (k - 1) / 2 ≤ m) : DiophantinePairThreeTermBound m k :=
  diophantinePairThreeTermBound_of_isAdmissible (isAdmissibleDiophantinePair_of_vinogradov hk hm)

/-! ### 3. Admissibility implication from the Diophantine pair conjecture -/

/-- If `(m, k)` with `2 ≤ k` and `k * (k - 1) ≤ 4 * m` satisfies
`DiophantinePairThreeTermBound m k`, then `(m, k)` is an admissible Diophantine pair. -/
theorem isAdmissibleDiophantinePair_of_threeTermBound {m k : ℕ} (hk : 2 ≤ k)
    (hm : k * (k - 1) ≤ 4 * m) (hconj : DiophantinePairThreeTermBound m k) :
    IsAdmissibleDiophantinePair m k := by
  rw [diophantinePairThreeTermBound_def] at hconj
  rw [isAdmissibleDiophantinePair_def]
  refine ⟨hk, fun C₀ C hC₀ hC ε hε ↦ ?_⟩
  obtain ⟨A, hA_pos, hA⟩ := hconj.2 C₀ C hC₀ hC hε
  refine ⟨3 * A, by positivity, fun Y hY ↦ ?_⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hm_real : (k : ℝ) * ((k : ℝ) - 1) ≤ 4 * (m : ℝ) := by
    have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hm
  have hexp1 : (m : ℝ) ≤ 2 * (m : ℝ) - ((k - 1 : ℝ) / 2) := by
    have hk2 : 2 * ((k : ℝ) - 1) ≤ (k : ℝ) * ((k : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hk_real (by linarith)
    linarith
  have hexp2 : 2 * (m : ℝ) * (1 - (k : ℝ)⁻¹) ≤ 2 * (m : ℝ) - ((k - 1 : ℝ) / 2) := by
    have hdiv : (k - 1 : ℝ) / 2 ≤ 2 * (m : ℝ) * (k : ℝ)⁻¹ := by
      rw [le_mul_inv_iff₀ hk_pos]; linarith
    linarith [show 2 * (m : ℝ) * (1 - (k : ℝ)⁻¹) = 2 * (m : ℝ) - 2 * (m : ℝ) * (k : ℝ)⁻¹ by ring]
  have hY1 : Y ^ (m : ℝ) ≤ Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hY hexp1
  have hY2 : Y ^ (2 * (m : ℝ) * (1 - (k : ℝ)⁻¹)) ≤ Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hY hexp2
  have hexp_eq : ε + (2 * (m : ℝ) - ((k - 1 : ℝ) / 2)) =
      (2 * m : ℝ) - ((k - 1 : ℝ) / 2) + ε := by ring
  calc ((diopairSolFinset m k C₀ C Y).card : ℝ)
      ≤ A * Y ^ ε *
          (Y ^ (m : ℝ) + Y ^ (2 * (m : ℝ) * (1 - (k : ℝ)⁻¹)) +
            Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2))) := hA Y hY
    _ ≤ A * Y ^ ε * (3 * Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2))) := by gcongr; linarith
    _ = 3 * A * (Y ^ ε * Y ^ (2 * (m : ℝ) - ((k - 1 : ℝ) / 2))) := by ring
    _ = 3 * A * Y ^ ((2 * m : ℝ) - ((k - 1 : ℝ) / 2) + ε) := by
        rw [← Real.rpow_add hY_pos, hexp_eq]

/-- Under `DiophantinePairConjecture`, every pair `(m, k)` with `2 ≤ k` and `k * (k - 1) ≤ 4 * m`
is an admissible Diophantine pair. -/
theorem isAdmissibleDiophantinePair_of_conjecture (hconj : DiophantinePairConjecture)
    {m k : ℕ} (hk : 2 ≤ k) (hm : k * (k - 1) ≤ 4 * m) :
    IsAdmissibleDiophantinePair m k :=
  isAdmissibleDiophantinePair_of_threeTermBound hk hm
    ((diophantinePairConjecture_iff.mp hconj) m k hk)

/-! ### 4. Conditional Section 4 improvements to mean value bounds -/

/-- Optimal Diophantine-pair variable sequence `m_k = ⌈k(k-1)/4⌉` under
`DiophantinePairConjecture`, defined as `(k * (k - 1) / 2 + 1) / 2`. -/
def conjDiopairSeq (k : ℕ) : ℕ := (k * (k - 1) / 2 + 1) / 2

/-- Definitional equality for `Papers.«arxiv-2608.18356».conjDiopairSeq`. -/
theorem conjDiopairSeq_def (k : ℕ) : conjDiopairSeq k = (k * (k - 1) / 2 + 1) / 2 := by rfl

private lemma four_mul_conjDiopairSeq_ge (k : ℕ) : k * (k - 1) ≤ 4 * conjDiopairSeq k := by
  rw [conjDiopairSeq_def]
  have hdvd : 2 ∣ k * (k - 1) := by
    cases k with
    | zero => simp
    | succ k =>
      simpa [Nat.succ_sub_one, Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
  have hmul : k * (k - 1) = 2 * (k * (k - 1) / 2) := (Nat.mul_div_cancel' hdvd).symm
  omega

private lemma two_mul_conjDiopairSeq_le (k : ℕ) : 2 * conjDiopairSeq k ≤ k * (k - 1) / 2 + 1 := by
  rw [conjDiopairSeq_def]
  exact Nat.mul_div_le (k * (k - 1) / 2 + 1) 2

/-- Under `DiophantinePairConjecture`, `(conjDiopairSeq k, k)` is an admissible Diophantine pair
for every `k ≥ 2`. -/
theorem conjDiopairSeq_admissible (hconj : DiophantinePairConjecture) {k : ℕ} (hk : 2 ≤ k) :
    IsAdmissibleDiophantinePair (conjDiopairSeq k) k :=
  isAdmissibleDiophantinePair_of_conjecture hconj hk (four_mul_conjDiopairSeq_ge k)

private lemma sum_Icc_three_tri_add_one (n : ℕ) (hn3 : 3 ≤ n) :
    ((∑ k ∈ Finset.Icc 3 n, (k * (k - 1) / 2 + 1) : ℕ) : ℝ) =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 6 - 1 + ((n : ℝ) - 2) := by
  induction n, hn3 using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 3 3 = {3} := rfl
    rw [hIcc, Finset.sum_singleton]; norm_num
  | succ n hn3 ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih]
    have hdvd : 2 ∣ (n + 1) * n := by
      rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
    have hdiv_cast : (((n + 1) * n / 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) / 2 := by
      have hmulR : (2 : ℝ) * (((n + 1) * n / 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      linarith
    simp only [Nat.add_sub_cancel]
    rw [Nat.cast_add, Nat.cast_one, hdiv_cast]
    push_cast; ring

private lemma two_mul_sum_conjDiopairSeq_le {n : ℕ} (hn3 : 3 ≤ n) :
    2 * ((∑ k ∈ Finset.Icc 3 n, conjDiopairSeq k : ℕ) : ℝ) ≤
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 6 - 1 + ((n : ℝ) - 2) := by
  have hnat_le : 2 * ∑ k ∈ Finset.Icc 3 n, conjDiopairSeq k ≤
      ∑ k ∈ Finset.Icc 3 n, (k * (k - 1) / 2 + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ two_mul_conjDiopairSeq_le k
  have hreal_le : 2 * ((∑ k ∈ Finset.Icc 3 n, conjDiopairSeq k : ℕ) : ℝ) ≤
      ((∑ k ∈ Finset.Icc 3 n, (k * (k - 1) / 2 + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat_le
  exact hreal_le.trans_eq (sum_Icc_three_tri_add_one n hn3)

private lemma floor_sqrt_add_two_le_floor_conj {θ : ℝ} (hθ : 3 < θ) :
    ⌊θ ^ (1 / 2 : ℝ)⌋₊ + 2 ≤ ⌊θ⌋₊ := by
  have hθ_pos : 0 < θ := by linarith
  set u : ℝ := θ ^ (1 / 2 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hθ_pos _
  have hu_sq : u ^ 2 = θ := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  rcases lt_or_ge θ 4 with hθ4 | hθ4
  · have hu_lt2 : u < 2 := by nlinarith [hu_sq]
    have hf_le1 : ⌊u⌋₊ ≤ 1 := by
      by_contra hnot
      have h2 : (2 : ℝ) ≤ u := (by exact_mod_cast lt_of_not_ge hnot : (2 : ℝ) ≤ ⌊u⌋₊).trans
        (Nat.floor_le hu_pos.le)
      linarith
    have hfl_ge3 : 3 ≤ ⌊θ⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  · have hu_ge2 : 2 ≤ u := by nlinarith [hu_sq]
    have hu2_le : u + 2 ≤ θ := by nlinarith [hu_sq]
    have hfl_u : (⌊u⌋₊ + 2 : ℝ) ≤ θ := by linarith [Nat.floor_le hu_pos.le]
    exact Nat.le_floor (by exact_mod_cast hfl_u)

/-- For every real `θ > 3` and `n = ⌊θ ^ (1 / 2 : ℝ)⌋₊ + 2`, we have `3 ≤ n`, `(n : ℝ) ≤ θ`,
and the `meanValue_general` variable threshold for `conjDiopairSeq` is at most
`θ ^ 2 + (13 / 6) * θ ^ (3 / 2) + 5 * θ + (35 / 6) * θ ^ (1 / 2) + 2`. -/
theorem conjDiopairSeq_threshold_le {θ : ℝ} (hθ : 3 < θ) :
    let n : ℕ := ⌊θ ^ (1 / 2 : ℝ)⌋₊ + 2
    3 ≤ n ∧ (n : ℝ) ≤ θ ∧
      (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
          ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) +
          2 * ((∑ k ∈ Finset.Icc 3 n, conjDiopairSeq k : ℕ) : ℝ) ≤
        θ ^ 2 + (13 / 6 : ℝ) * θ ^ (3 / 2 : ℝ) + 5 * θ +
          (35 / 6 : ℝ) * θ ^ (1 / 2 : ℝ) + 2 := by
  have hθ_pos : 0 < θ := by linarith
  set u : ℝ := θ ^ (1 / 2 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hθ_pos _
  have hu_gt1 : 1 < u := Real.one_lt_rpow (by linarith) (by norm_num)
  have hu_sq : u ^ 2 = θ := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have hu_cube : u ^ 3 = θ ^ (3 / 2 : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  set f : ℕ := ⌊u⌋₊
  let n : ℕ := f + 2
  have hf_le : (f : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hu_lt_f1 : u < (f : ℝ) + 1 := Nat.lt_floor_add_one u
  have hn3 : 3 ≤ n := by
    have hf1 : 1 ≤ f := Nat.le_floor (by rw [Nat.cast_one]; exact hu_gt1.le)
    dsimp [n]; omega
  have hn_real_le : (n : ℝ) ≤ θ :=
    (by exact_mod_cast floor_sqrt_add_two_le_floor_conj hθ :
      (n : ℝ) ≤ (⌊θ⌋₊ : ℝ)).trans (Nat.floor_le hθ_pos.le)
  have hn_cast : (n : ℝ) = (f : ℝ) + 2 := by dsimp [n]; push_cast; rfl
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn1_pos : 0 < (f : ℝ) + 1 := by positivity
  have hceil_le : (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) ≤ θ + u + 1 := by
    have hval : θ * (1 - (n : ℝ)⁻¹)⁻¹ = θ + θ / ((f : ℝ) + 1) := by
      have h1mn : 1 - (n : ℝ)⁻¹ = ((f : ℝ) + 1) / (n : ℝ) := by
        rw [hn_cast]; field_simp [hn_pos.ne']; ring
      rw [h1mn, inv_div]; field_simp [hn1_pos.ne', hn_pos.ne']; rw [hn_cast]; ring
    have hdiv_le : θ / ((f : ℝ) + 1) ≤ u := by
      have h1 := div_le_div_of_nonneg_left hθ_pos.le hu_pos hu_lt_f1.le
      refine h1.trans_eq ?_
      rw [← hu_sq]; field_simp [hu_pos.ne']
    have hnn_arg : 0 ≤ θ * (1 - (n : ℝ)⁻¹)⁻¹ := by rw [hval]; positivity
    linarith [Nat.ceil_lt_add_one hnn_arg]
  have hk_prod_le :
      (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
          ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) ≤
        (θ + u + 1) * (θ + u + 2) :=
    mul_le_mul hceil_le (by linarith) (by positivity) (by positivity)
  have h2M_le : 2 * ((∑ k ∈ Finset.Icc 3 n, conjDiopairSeq k : ℕ) : ℝ) ≤
      ((u + 1) * (u + 2) * (u + 3)) / 6 - 1 + u := by
    have hsum := two_mul_sum_conjDiopairSeq_le hn3
    rw [hn_cast] at hsum
    have h12 : ((f : ℝ) + 1) * ((f : ℝ) + 2) ≤ (u + 1) * (u + 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hprod_le := mul_le_mul h12 (by linarith : (f : ℝ) + 3 ≤ u + 3) (by positivity)
      (by positivity)
    linarith
  refine ⟨hn3, hn_real_le, ?_⟩
  have hsum_le := add_le_add hk_prod_le h2M_le
  refine hsum_le.trans_eq ?_
  rw [← hu_cube, ← hu_sq]; ring

/-- For every real `θ > 3`, the conditional `c = 1` threshold has strictly more than `2` slack
below `θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ)`. -/
theorem sharp_conj_add_two_le_eight_bound {θ : ℝ} (hθ : 3 < θ) :
    θ ^ 2 + (13 / 6 : ℝ) * θ ^ (3 / 2 : ℝ) + 5 * θ + (35 / 6 : ℝ) * θ ^ (1 / 2 : ℝ) + 4 ≤
      θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ) := by
  have hθ_pos : 0 < θ := by linarith
  set u : ℝ := θ ^ (1 / 2 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hθ_pos _
  have hu_sq : u ^ 2 = θ := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have hu_cube : u ^ 3 = θ ^ (3 / 2 : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have hu2_gt3 : 3 < u ^ 2 := by linarith
  have hu_gt : (173 / 100 : ℝ) < u := by
    by_contra hnot
    have hle : u ≤ 173 / 100 := le_of_not_gt hnot
    have hsq : u ^ 2 ≤ (173 / 100 : ℝ) ^ 2 := by nlinarith [hu_pos.le]
    norm_num at hsq; linarith
  rw [← hu_cube, ← hu_sq]
  have hid : (35 / 6 : ℝ) * u ^ 3 - 5 * u ^ 2 - (35 / 6 : ℝ) * u - 4 =
      (u ^ 2 - 3) * ((35 / 6 : ℝ) * u - 5) + ((35 / 3 : ℝ) * u - 19) := by ring
  have hterm1 : 0 < (u ^ 2 - 3) * ((35 / 6 : ℝ) * u - 5) :=
    mul_pos (by linarith) (by linarith)
  have hterm2 : 0 < (35 / 3 : ℝ) * u - 19 := by linarith
  linarith

/-- Conditional sharper mean value bound (`κ ≥ c`) under `DiophantinePairConjecture`. -/
theorem meanValue_sharp_of_ge_of_conjecture (hconj : DiophantinePairConjecture) {θ c : ℝ}
    (hθ : 3 < θ) (hc : 0 < c) {r : ℕ}
    (hr : θ ^ 2 + (13 / 6 : ℝ) * θ ^ (3 / 2 : ℝ) + 5 * θ +
      (35 / 6 : ℝ) * θ ^ (1 / 2 : ℝ) + 2 ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) := by
  obtain ⟨hn3, hnθ, hthresh⟩ := conjDiopairSeq_threshold_le hθ
  exact meanValue_general_of_ge hθ hc hn3 hnθ conjDiopairSeq
    (fun k hk ↦ conjDiopairSeq_admissible hconj (by have := (Finset.mem_Icc.mp hk).1; omega))
    (hthresh.trans hr) hε

/-- **Conditional sharper mean value bound**: under `DiophantinePairConjecture`, for any real
`θ > 3`, integer `r` satisfying
`θ ^ 2 + (13 / 6) * θ ^ (3 / 2) + 5 * θ + (35 / 6) * θ ^ (1 / 2) + 2 ≤ 2 * r`, and `ε > 0`,
there exists `C > 0` such that for all `X ≥ 1` and `κ ≥ 1`,
$$\int_{-\kappa}^{\kappa} |g(\alpha; X)|^{2r}\,\mathrm{d}\alpha
  \le C \kappa X^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_sharp_of_conjecture (hconj : DiophantinePairConjecture) {θ : ℝ} (hθ : 3 < θ)
    {r : ℕ}
    (hr : θ ^ 2 + (13 / 6 : ℝ) * θ ^ (3 / 2 : ℝ) + 5 * θ +
      (35 / 6 : ℝ) * θ ^ (1 / 2 : ℝ) + 2 ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) :=
  meanValue_sharp_of_ge_of_conjecture hconj hθ one_pos hr hε

/-- **Conditional main mean value bound (`C = 8 < 9`)**: under `DiophantinePairConjecture`,
for any real `θ > 3`, integer `r` satisfying `θ ^ 2 + 8 * θ ^ (3 / 2) ≤ 2 * r`, and `ε > 0`,
there exists `C > 0` such that for all `X ≥ 1` and `κ ≥ 1`,
$$\int_{-\kappa}^{\kappa} |g(\alpha; X)|^{2r}\,\mathrm{d}\alpha
  \le C \kappa X^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_main_of_conjecture (hconj : DiophantinePairConjecture) {θ : ℝ} (hθ : 3 < θ)
    {r : ℕ} (hr : θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ) ≤ 2 * (r : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) :=
  meanValue_sharp_of_conjecture hconj hθ
    ((by linarith [sharp_conj_add_two_le_eight_bound hθ] :
      θ ^ 2 + (13 / 6 : ℝ) * θ ^ (3 / 2 : ℝ) + 5 * θ +
        (35 / 6 : ℝ) * θ ^ (1 / 2 : ℝ) + 2 ≤ θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ)).trans hr) hε

/-- Conditional full-prefix sharper mean value bound (`κ ≥ c`) under
`DiophantinePairConjecture`. -/
theorem meanValue_sharp_full_of_ge_of_conjecture (hconj : DiophantinePairConjecture) {θ c : ℝ}
    (hθ : 3 < θ) (hc : 0 < c) {r : ℕ}
    (hr : θ ^ 2 + (13 / 6 : ℝ) * θ ^ (3 / 2 : ℝ) + 5 * θ +
      (35 / 6 : ℝ) * θ ^ (1 / 2 : ℝ) + 2 ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε) := by
  obtain ⟨hn3, hnθ, hthresh⟩ := conjDiopairSeq_threshold_le hθ
  exact meanValue_general_full_of_ge hθ hc hn3 hnθ conjDiopairSeq
    (fun k hk ↦ conjDiopairSeq_admissible hconj (by have := (Finset.mem_Icc.mp hk).1; omega))
    (hthresh.trans hr) hε

/-- **Conditional full-prefix main mean value bound (`C = 8 < 9`)**: under
`DiophantinePairConjecture`, for any real `θ > 3`, `c > 0`, integer `r` satisfying
`θ ^ 2 + 8 * θ ^ (3 / 2) ≤ 2 * r`, and `ε > 0`, there exists `C > 0` such that for all `P ≥ 1`
and `κ ≥ c`,
$$\int_{-\kappa}^{\kappa} \left|\sum_{1 \le x \le P} e(\alpha x^\theta)\right|^{2r}\,
  \mathrm{d}\alpha \le C \kappa P^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_main_full_of_ge_of_conjecture (hconj : DiophantinePairConjecture) {θ c : ℝ}
    (hθ : 3 < θ) (hc : 0 < c) {r : ℕ} (hr : θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε) :=
  meanValue_sharp_full_of_ge_of_conjecture hconj hθ hc
    ((by linarith [sharp_conj_add_two_le_eight_bound hθ] :
      θ ^ 2 + (13 / 6 : ℝ) * θ ^ (3 / 2 : ℝ) + 5 * θ +
        (35 / 6 : ℝ) * θ ^ (1 / 2 : ℝ) + 2 ≤ θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ)).trans hr) hε

/-- **Conditional Waring inequality asymptotic (`C = 8 < 9`)**: under `DiophantinePairConjecture`,
for any non-integer real `θ > 3` and integer `s ≥ θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ)`,
`HasIneqWaringAsymptotic s θ` holds. -/
theorem hasIneqWaringAsymptotic_of_conjecture (hconj : DiophantinePairConjecture) {θ : ℝ}
    (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) {s : ℕ}
    (hs : θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ) ≤ (s : ℝ)) :
    HasIneqWaringAsymptotic s θ := by
  obtain ⟨hn3, hnθ, hthresh⟩ := conjDiopairSeq_threshold_le hθ
  have hs10 : 10 ≤ s := by
    by_contra hlt; have : (s : ℝ) ≤ 9 := by exact_mod_cast (by omega : s ≤ 9)
    nlinarith [show 0 < 8 * θ ^ (3 / 2 : ℝ) by positivity]
  let r : ℕ := (s - 1) / 2
  have hs_sub2 : (s : ℝ) - 2 ≤ 2 * (r : ℝ) := by
    have hcast : ((s - 2 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast (by dsimp [r]; omega : s - 2 ≤ 2 * r)
    rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat] at hcast
    exact hcast
  have hr_bd : (Nat.ceil (θ * (1 - ((⌊θ ^ (1 / 2 : ℝ)⌋₊ + 2 : ℕ) : ℝ)⁻¹)⁻¹) : ℝ) *
      ((Nat.ceil (θ * (1 - ((⌊θ ^ (1 / 2 : ℝ)⌋₊ + 2 : ℕ) : ℝ)⁻¹)⁻¹) : ℝ) + 1) +
      2 * ((∑ k ∈ Finset.Icc 3 (⌊θ ^ (1 / 2 : ℝ)⌋₊ + 2), conjDiopairSeq k : ℕ) : ℝ) ≤
        2 * (r : ℝ) := by
    linarith [hthresh, sharp_conj_add_two_le_eight_bound hθ]
  exact hasIneqWaringAsymptotic_of_general hθ hθ_nint hn3 hnθ conjDiopairSeq
    (fun k hk ↦ conjDiopairSeq_admissible hconj (by have := (Finset.mem_Icc.mp hk).1; omega))
    hr_bd (by dsimp [r]; omega)

/-- **Conditional bound on `minVarsIneqWaring` (`C = 8 < 9`, line 742)**: under
`DiophantinePairConjecture`, for every non-integer real `θ > 3`,
`(minVarsIneqWaring θ : ℝ) ≤ θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ) + 1`. -/
theorem minVarsIneqWaring_le_of_conjecture (hconj : DiophantinePairConjecture) {θ : ℝ}
    (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) :
    (minVarsIneqWaring θ : ℝ) ≤ θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ) + 1 := by
  let B : ℝ := θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ)
  refine minVarsIneqWaring_le_of_forall ⟨⌊B⌋₊ + 1, ?_, fun s hs ↦ ?_⟩
  · push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ B)]
  · have hs' : (⌊B⌋₊ : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
    exact hasIneqWaringAsymptotic_of_conjecture hconj hθ hθ_nint
      (by linarith [Nat.lt_floor_add_one B])

/-- **Conditional floored Waring asymptotic (`C = 8 < 9`)**: under `DiophantinePairConjecture`,
for any non-integer real `θ > 3` and integer `s ≥ θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ)`,
`HasFloorWaringAsymptotic s θ` holds. -/
theorem hasFloorWaringAsymptotic_of_conjecture (hconj : DiophantinePairConjecture) {θ : ℝ}
    (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) {s : ℕ}
    (hs : θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ) ≤ (s : ℝ)) :
    HasFloorWaringAsymptotic s θ := by
  obtain ⟨hn3, hnθ, hthresh⟩ := conjDiopairSeq_threshold_le hθ
  have hs10 : 10 ≤ s := by
    by_contra hlt; have : (s : ℝ) ≤ 9 := by exact_mod_cast (by omega : s ≤ 9)
    nlinarith [show 0 < 8 * θ ^ (3 / 2 : ℝ) by positivity]
  let r : ℕ := (s - 1) / 2
  have hs_sub2 : (s : ℝ) - 2 ≤ 2 * (r : ℝ) := by
    have hcast : ((s - 2 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast (by dsimp [r]; omega : s - 2 ≤ 2 * r)
    rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat] at hcast
    exact hcast
  have hr_bd : (Nat.ceil (θ * (1 - ((⌊θ ^ (1 / 2 : ℝ)⌋₊ + 2 : ℕ) : ℝ)⁻¹)⁻¹) : ℝ) *
      ((Nat.ceil (θ * (1 - ((⌊θ ^ (1 / 2 : ℝ)⌋₊ + 2 : ℕ) : ℝ)⁻¹)⁻¹) : ℝ) + 1) +
      2 * ((∑ k ∈ Finset.Icc 3 (⌊θ ^ (1 / 2 : ℝ)⌋₊ + 2), conjDiopairSeq k : ℕ) : ℝ) ≤
        2 * (r : ℝ) := by
    linarith [hthresh, sharp_conj_add_two_le_eight_bound hθ]
  exact hasFloorWaringAsymptotic_of_general hθ hθ_nint hn3 hnθ conjDiopairSeq
    (fun k hk ↦ conjDiopairSeq_admissible hconj (by have := (Finset.mem_Icc.mp hk).1; omega))
    hr_bd (by dsimp [r]; omega)

/-- **Conditional bound on `minVarsFloorWaring` (`C = 8 < 9`, line 742)**: under
`DiophantinePairConjecture`, for every non-integer real `θ > 3`,
`(minVarsFloorWaring θ : ℝ) ≤ θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ) + 1`. -/
theorem minVarsFloorWaring_le_of_conjecture (hconj : DiophantinePairConjecture) {θ : ℝ}
    (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) :
    (minVarsFloorWaring θ : ℝ) ≤ θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ) + 1 := by
  let B : ℝ := θ ^ 2 + 8 * θ ^ (3 / 2 : ℝ)
  refine minVarsFloorWaring_le_of_forall ⟨⌊B⌋₊ + 1, ?_, fun s hs ↦ ?_⟩
  · push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ B)]
  · have hs' : (⌊B⌋₊ : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
    exact hasFloorWaringAsymptotic_of_conjecture hconj hθ hθ_nint
      (by linarith [Nat.lt_floor_add_one B])

end Papers.arxiv_2608_18356
