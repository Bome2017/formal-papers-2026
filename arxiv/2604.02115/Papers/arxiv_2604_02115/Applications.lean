module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Yaping Mao, "Complete Resolution
   of the Butler-Costello-Graham Conjecture on Monochromatic Constellations", arXiv:2604.02115,
   https://arxiv.org/abs/2604.02115. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Even
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2604_02115.MainTheorem
public import Papers.arxiv_2604_02115.Preliminaries
public import Papers.arxiv_2604_02115.Transfer

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic

/-!
# Applications: Uncommon Translation-Invariant Linear Systems and Hypergraph Spin Systems

This module formalizes Section 6 (`Applications`) of Gang Yang and Yaping Mao,
*Complete Resolution of the Butler--Costello--Graham Conjecture on Monochromatic Constellations*
(`arXiv:2604.02115`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_02115.IsLinearSystemSol`,
  `Papers.arxiv_2604_02115.isLinearSystemSol_iff_interior`,
  `Papers.arxiv_2604_02115.isLinearSystemSol_iff_rat`: the translation-invariant linear system
  `\mathcal L_Q` (`D x_i = (D - a_i) x_0 + a_i x_k`), its interior-index reduction
  (`1 ≤ i ≤ k - 1`), and its rational endpoint form `x_i = x_0 + q_i (x_k - x_0)`.
* `Papers.arxiv_2604_02115.linearSystemNonconstSols`,
  `Papers.arxiv_2604_02115.linearSystemNonconstSols_eq_orderedConstellations`: identification of
  nonconstant indexed solutions in `[n]^{k + 1}` with `orderedConstellations Q n`.
* `Papers.arxiv_2604_02115.linearSystemMonoCount`, `Papers.arxiv_2604_02115.reversalFactor`,
  `Papers.arxiv_2604_02115.linearSystemMonoCount_eq_reversalFactor_mul`,
  `Papers.arxiv_2604_02115.linearSystemGammaRand`,
  `Papers.arxiv_2604_02115.linearSystemGammaRand_eq_reversalFactor_mul`: indexed monochromatic
  solution count `M_{\mathcal L_Q}^{\mathrm{ind}}(\chi)`, reversal factor `ν_Q`, and
  random-coloring coefficient `\Gamma_{\mathrm{rand}}(\mathcal L_Q) = 1 / (2^k D)`.
* `Papers.arxiv_2604_02115.intervalSystem_uncommon_linear_err`,
  `Papers.arxiv_2604_02115.intervalSystem_uncommon`: quantitative and asymptotic interval
  uncommonness of `\mathcal L_Q` for `k ≥ 2` (`cor:interval-system-uncommon`).
* `Papers.arxiv_2604_02115.SpinConfig`,
  `Papers.arxiv_2604_02115.spinHyperedgeIndicator`,
  `Papers.arxiv_2604_02115.spinEnergy`, `Papers.arxiv_2604_02115.spinEnergy_eq_monoCount`,
  `Papers.arxiv_2604_02115.centeredSpinEnergy`: hypergraph spin formulation `E_{Q,n}(\sigma)` and
  centered Hamiltonian `E_{Q,n}^{\mathrm{cent}}(\sigma)` on `{-1, +1}^{[n]}`.
* `Papers.arxiv_2604_02115.spinGroundState_min`,
  `Papers.arxiv_2604_02115.spinGroundState_bound_linear_err`,
  `Papers.arxiv_2604_02115.spinGroundState_bound`: ground-state energy upper bounds
  (`prop:spin-ground-state`).
* `Papers.arxiv_2604_02115.spinHyperedgeIndicator_eq_prod`,
  `Papers.arxiv_2604_02115.spinHyperedgeIndicator_eq_even_spin`,
  `Papers.arxiv_2604_02115.centeredSpinEnergy_eq_even_spin`: even multi-spin expansion of the
  hyperedge indicator and centered Hamiltonian.

## Source correspondence

* `Ramsey_Minimal_Graphs.tex` (`arXiv:2604.02115`, Section 6):
  * `\label{subsec:linear-system}` — `IsLinearSystemSol`, `linearSystemNonconstSols`,
    `linearSystemMonoCount`, `reversalFactor`, `linearSystemGammaRand`.
  * `\label{cor:interval-system-uncommon}` — `intervalSystem_uncommon_linear_err`,
    `intervalSystem_uncommon`.
  * `\label{subsec:spin-system}` — `SpinConfig`, `spinHyperedgeIndicator`, `spinEnergy`,
    `centeredSpinEnergy`, `spinHyperedgeIndicator_eq_prod`, `spinHyperedgeIndicator_eq_even_spin`,
    `centeredSpinEnergy_eq_even_spin`.
  * `\label{prop:spin-ground-state}` — `spinGroundState_min`,
    `spinGroundState_bound_linear_err`, `spinGroundState_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02115

open Filter Finset

/-! ### Translation-Invariant Linear Systems (`subsec:linear-system`) -/

section LinearSystem

/-- The translation-invariant linear system `\mathcal{L}_Q`:
`D x_i = (D - a_i) x_0 + a_i x_k` for all `0 ≤ i ≤ k`, where `D = Q.lcd` and `a_i = Q.coeff i`.
Note that the endpoint equations (`i = 0` and `i = k`) hold identically. -/
def IsLinearSystemSol {k : ℕ} (Q : ConstellationPattern k) (x : Fin (k + 1) → ℕ) : Prop :=
  ∀ i : Fin (k + 1),
    (Q.lcd : ℤ) * (x i : ℤ) =
      ((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * (x 0 : ℤ) +
        (Q.coeff i : ℤ) * (x (Fin.last k) : ℤ)

theorem isLinearSystemSol_def {k : ℕ} (Q : ConstellationPattern k) (x : Fin (k + 1) → ℕ) :
    IsLinearSystemSol Q x ↔
      ∀ i : Fin (k + 1),
        (Q.lcd : ℤ) * (x i : ℤ) =
          ((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * (x 0 : ℤ) +
            (Q.coeff i : ℤ) * (x (Fin.last k) : ℤ) := Iff.rfl

/-- Decidability of `IsLinearSystemSol Q`. -/
instance {k : ℕ} (Q : ConstellationPattern k) : DecidablePred (IsLinearSystemSol Q) :=
  fun x ↦ decidable_of_iff' _ (isLinearSystemSol_def Q x)

/-- Equivalence of `IsLinearSystemSol Q x` with the system restricted to interior indices
`0 < i < Fin.last k` (i.e. `1 ≤ i ≤ k - 1`). -/
theorem isLinearSystemSol_iff_interior {k : ℕ} (Q : ConstellationPattern k)
    (x : Fin (k + 1) → ℕ) :
    IsLinearSystemSol Q x ↔
      ∀ i : Fin (k + 1), 0 < i → i < Fin.last k →
        (Q.lcd : ℤ) * (x i : ℤ) =
          ((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * (x 0 : ℤ) +
            (Q.coeff i : ℤ) * (x (Fin.last k) : ℤ) := by
  refine ⟨fun h i _ _ ↦ h i, fun h i ↦ ?_⟩
  by_cases h0 : i = 0
  · subst h0
    simp [ConstellationPattern.coeff_zero]
  · by_cases hl : i = Fin.last k
    · subst hl
      simp [ConstellationPattern.coeff_last]
    · exact h i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm h0))
        (lt_of_le_of_ne (Fin.le_last i) hl)

/-- Rational endpoint characterization of `IsLinearSystemSol Q x`:
`(x i : ℚ) = x 0 + Q i * (x (Fin.last k) - x 0)` for all `i`. -/
theorem isLinearSystemSol_iff_rat {k : ℕ} (Q : ConstellationPattern k)
    (x : Fin (k + 1) → ℕ) :
    IsLinearSystemSol Q x ↔
      ∀ i : Fin (k + 1),
        (x i : ℚ) = (x 0 : ℚ) + Q i * ((x (Fin.last k) : ℚ) - (x 0 : ℚ)) := by
  have hD : (Q.lcd : ℚ) ≠ 0 := by exact_mod_cast Q.lcd_ne_zero
  refine forall_congr' fun i ↦ ?_
  have hmul :
      ((Q.lcd : ℤ) * (x i : ℤ) =
          ((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * (x 0 : ℤ) +
            (Q.coeff i : ℤ) * (x (Fin.last k) : ℤ)) ↔
        (Q.lcd : ℚ) * (x i : ℚ) =
          (Q.lcd : ℚ) * ((x 0 : ℚ) + Q i * ((x (Fin.last k) : ℚ) - (x 0 : ℚ))) := by
    have hcast :
        (((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * (x 0 : ℤ) +
            (Q.coeff i : ℤ) * (x (Fin.last k) : ℤ) : ℚ) =
          (Q.lcd : ℚ) * ((x 0 : ℚ) + Q i * ((x (Fin.last k) : ℚ) - (x 0 : ℚ))) := by
      push_cast
      rw [Q.coeff_cast_rat]
      ring
    constructor
    · intro h
      have hq : ((Q.lcd : ℤ) * (x i : ℤ) : ℚ) =
          (((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * (x 0 : ℤ) +
            (Q.coeff i : ℤ) * (x (Fin.last k) : ℤ) : ℚ) := by
        exact_mod_cast h
      rw [hcast] at hq
      simpa using hq
    · intro h
      exact_mod_cast (by
        push_cast
        rw [Q.coeff_cast_rat]
        linear_combination h :
        ((Q.lcd : ℤ) * (x i : ℤ) : ℚ) =
          (((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * (x 0 : ℤ) +
            (Q.coeff i : ℤ) * (x (Fin.last k) : ℤ) : ℚ))
  exact hmul.trans (mul_right_inj' hD)

/-- Nonconstant indexed solutions `(x_0, ..., x_k) ∈ [n]^{k + 1}` of `\mathcal{L}_Q`, where
nonconstant means `x_0 ≠ x_k`. -/
def linearSystemNonconstSols {k : ℕ} (Q : ConstellationPattern k) (n : ℕ) :
    Finset (Fin (k + 1) → Finset.Icc 1 n) :=
  Finset.univ.filter (fun x ↦ IsLinearSystemSol Q (fun i ↦ (x i).1) ∧ x 0 ≠ x (Fin.last k))

@[simp]
theorem mem_linearSystemNonconstSols {k n : ℕ} (Q : ConstellationPattern k)
    (x : Fin (k + 1) → Finset.Icc 1 n) :
    x ∈ linearSystemNonconstSols Q n ↔
      IsLinearSystemSol Q (fun i ↦ (x i).1) ∧ x 0 ≠ x (Fin.last k) := by
  simp [linearSystemNonconstSols]

/-- Nonconstant indexed solutions of `\mathcal{L}_Q` in `[n]^{k + 1}` coincide identically with
`orderedConstellations Q n`. -/
theorem linearSystemNonconstSols_eq_orderedConstellations {k : ℕ}
    (Q : ConstellationPattern k) (n : ℕ) :
    linearSystemNonconstSols Q n = orderedConstellations Q n := by
  ext x
  rw [mem_linearSystemNonconstSols, mem_orderedConstellations_iff]
  constructor
  · rintro ⟨hx_sol, hx_ne⟩
    let p : ℕ := (x 0).1
    let q : ℕ := (x (Fin.last k)).1
    have hp_mem : p ∈ Finset.Icc 1 n := (x 0).2
    have hq_mem : q ∈ Finset.Icc 1 n := (x (Fin.last k)).2
    have hpq_ne : p ≠ q := fun heq ↦ hx_ne (Subtype.ext heq)
    have hdvd_coeff :
        ∀ i : Fin (k + 1), (Q.lcd : ℤ) ∣ (Q.coeff i : ℤ) * ((q : ℤ) - (p : ℤ)) := by
      intro i
      have hi := hx_sol i
      have hsub : (Q.coeff i : ℤ) * ((q : ℤ) - (p : ℤ)) =
          (Q.lcd : ℤ) * ((x i).1 : ℤ) - (Q.lcd : ℤ) * (p : ℤ) := by
        dsimp [p, q]
        linarith
      rw [hsub, ← mul_sub]
      exact dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Q.exists_bezout_coeff
    have hdvd_qp : (Q.lcd : ℤ) ∣ (q : ℤ) - (p : ℤ) := by
      have hsum : (q : ℤ) - (p : ℤ) =
          ∑ i : Fin (k + 1), c i * ((Q.coeff i : ℤ) * ((q : ℤ) - (p : ℤ))) := by
        calc
          (q : ℤ) - (p : ℤ)
            = (∑ i : Fin (k + 1), c i * (Q.coeff i : ℤ)) * ((q : ℤ) - (p : ℤ)) := by
                rw [hc, one_mul]
          _ = ∑ i : Fin (k + 1), c i * ((Q.coeff i : ℤ) * ((q : ℤ) - (p : ℤ))) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hdvd_coeff i) (c i)
    have hpq : (p, q) ∈ endpointPairs Q n :=
      (mem_endpointPairs Q).mpr ⟨hp_mem, hq_mem, hpq_ne, Int.modEq_iff_dvd.mpr hdvd_qp⟩
    refine ⟨p, q, hpq, funext fun i ↦ Subtype.ext ?_⟩
    rw [val_orderedConstellation]
    have hZ : (orderedCoord Q p q i : ℤ) = ((x i).1 : ℤ) := by
      have hD0 : (Q.lcd : ℤ) ≠ 0 := by exact_mod_cast Q.lcd_ne_zero
      rw [orderedCoord_cast_int Q hpq i]
      refine mul_right_cancel₀ hD0 ?_
      rw [endpointCoord_mul_lcd Q hdvd_qp i]
      have hi := hx_sol i
      dsimp [p, q]
      linarith
    exact Nat.cast_injective (R := ℤ) hZ
  · rintro ⟨p, q, hpq, rfl⟩
    have hpq_mem := (mem_endpointPairs Q).mp hpq
    have hdvd : (Q.lcd : ℤ) ∣ (q : ℤ) - (p : ℤ) := Int.modEq_iff_dvd.mp hpq_mem.2.2.2
    refine ⟨fun i ↦ ?_, fun heq ↦ hpq_mem.2.2.1 ?_⟩
    · dsimp only
      rw [val_orderedConstellation, val_orderedConstellation, val_orderedConstellation,
        orderedCoord_zero, orderedCoord_last, orderedCoord_cast_int Q hpq i, mul_comm]
      exact endpointCoord_mul_lcd Q hdvd i
    · have h0 := congrArg Subtype.val heq
      simpa only [val_orderedConstellation, orderedCoord_zero, orderedCoord_last] using h0

/-- The number `M_{\mathcal{L}_Q}^{\mathrm{ind}}(\chi)` of monochromatic nonconstant indexed
solutions to `\mathcal{L}_Q` in `[n]` under a two-coloring `\chi`. -/
def linearSystemMonoCount {k n : ℕ} (Q : ConstellationPattern k) (χ : TwoColoring n) : ℕ :=
  ((linearSystemNonconstSols Q n).filter (IsMonoTuple χ)).card

theorem linearSystemMonoCount_def {k n : ℕ} (Q : ConstellationPattern k) (χ : TwoColoring n) :
    linearSystemMonoCount Q χ = ((linearSystemNonconstSols Q n).filter (IsMonoTuple χ)).card := rfl

/-- Monochromatic nonconstant indexed solutions equal monochromatic ordered constellations. -/
theorem linearSystemMonoCount_eq_monoOrderedCount {k n : ℕ} (Q : ConstellationPattern k)
    (χ : TwoColoring n) :
    linearSystemMonoCount Q χ = monoOrderedCount Q χ := by
  rw [linearSystemMonoCount_def, monoOrderedCount_def,
    linearSystemNonconstSols_eq_orderedConstellations]

/-- The reversal factor `ν_Q`: `2` if `Q` is symmetric and `1` if `Q` is nonsymmetric. -/
noncomputable def reversalFactor {k : ℕ} (Q : ConstellationPattern k) : ℕ := by
  classical
  exact if Q.IsSymmetric then 2 else 1

/-- Formula for `reversalFactor Q` when `Q` is symmetric. -/
theorem reversalFactor_of_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hsym : Q.IsSymmetric) :
    reversalFactor Q = 2 := by
  classical
  change (if Q.IsSymmetric then 2 else 1) = 2
  split_ifs
  rfl

/-- Formula for `reversalFactor Q` when `Q` is nonsymmetric. -/
theorem reversalFactor_of_not_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hns : ¬ Q.IsSymmetric) :
    reversalFactor Q = 1 := by
  classical
  change (if Q.IsSymmetric then 2 else 1) = 1
  split_ifs
  rfl

/-- The reversal factor `ν_Q` is at least `1`. -/
theorem one_le_reversalFactor {k : ℕ} (Q : ConstellationPattern k) : 1 ≤ reversalFactor Q := by
  classical
  by_cases hsym : Q.IsSymmetric
  · rw [reversalFactor_of_isSymmetric Q hsym]
    omega
  · rw [reversalFactor_of_not_isSymmetric Q hsym]

/-- The reversal factor `ν_Q` is strictly positive. -/
theorem reversalFactor_pos {k : ℕ} (Q : ConstellationPattern k) : 0 < reversalFactor Q :=
  one_le_reversalFactor Q

/-- Indexed versus constellation monochromatic count identity:
`M_{\mathcal{L}_Q}^{\mathrm{ind}}(\chi) = ν_Q M_Q(\chi)`. -/
theorem linearSystemMonoCount_eq_reversalFactor_mul {k n : ℕ} (Q : ConstellationPattern k)
    (χ : TwoColoring n) :
    linearSystemMonoCount Q χ = reversalFactor Q * monoCount Q χ := by
  rw [linearSystemMonoCount_eq_monoOrderedCount]
  classical
  by_cases hsym : Q.IsSymmetric
  · rw [reversalFactor_of_isSymmetric Q hsym, two_mul_monoCount_of_isSymmetric Q hsym χ]
  · rw [reversalFactor_of_not_isSymmetric Q hsym, one_mul, monoCount_of_not_isSymmetric Q hsym χ]

/-- The random-coloring coefficient `\Gamma_{\mathrm{rand}}(\mathcal{L}_Q) = 1 / (2^k D)` for
indexed nonconstant solutions of `\mathcal{L}_Q`. -/
noncomputable def linearSystemGammaRand {k : ℕ} (Q : ConstellationPattern k) : ℝ :=
  1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ))

theorem linearSystemGammaRand_def {k : ℕ} (Q : ConstellationPattern k) :
    linearSystemGammaRand Q = 1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) := rfl

/-- Positivity of `\Gamma_{\mathrm{rand}}(\mathcal{L}_Q)`. -/
theorem linearSystemGammaRand_pos {k : ℕ} (Q : ConstellationPattern k) :
    0 < linearSystemGammaRand Q := by
  have hD : (0 : ℝ) < (Q.lcd : ℝ) := by exact_mod_cast Q.lcd_pos
  rw [linearSystemGammaRand_def]
  positivity

/-- Identity `\Gamma_{\mathrm{rand}}(\mathcal{L}_Q) = ν_Q \gamma_{\mathrm{rand}}(Q)`. -/
theorem linearSystemGammaRand_eq_reversalFactor_mul {k : ℕ} (Q : ConstellationPattern k) :
    linearSystemGammaRand Q = (reversalFactor Q : ℝ) * gammaRand Q := by
  classical
  by_cases hsym : Q.IsSymmetric
  · rw [linearSystemGammaRand_def, reversalFactor_of_isSymmetric Q hsym,
      gammaRand_of_isSymmetric Q hsym, pow_succ]
    push_cast
    have hD : (Q.lcd : ℝ) ≠ 0 := by exact_mod_cast Q.lcd_ne_zero
    field_simp [hD]
  · rw [linearSystemGammaRand_def, reversalFactor_of_not_isSymmetric Q hsym,
      gammaRand_of_not_isSymmetric Q hsym]
    simp

/-- Quantitative interval uncommonness of `\mathcal{L}_Q` for `k ≥ 2`: there exist `δ' > 0`,
`C ≥ 0`, and colorings `\chi_n : [n] → {±1}` satisfying
`M_{\mathcal{L}_Q}^{\mathrm{ind}}(\chi_n) ≤ (\Gamma_{\mathrm{rand}}(\mathcal{L}_Q) - δ') n^2 + C n`.
-/
theorem intervalSystem_uncommon_linear_err {k : ℕ} (hk : 2 ≤ k)
    (Q : ConstellationPattern k) :
    ∃ δ' > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ χ : ∀ n, TwoColoring n, ∀ n : ℕ,
      (linearSystemMonoCount Q (χ n) : ℝ) ≤
        (linearSystemGammaRand Q - δ') * (n : ℝ) ^ 2 + C * (n : ℝ) := by
  obtain ⟨δ, hδ, C₀, hC₀, χ, hχ⟩ := exists_coloring_monoCount_le_linear_err hk Q
  let ν : ℝ := (reversalFactor Q : ℝ)
  have hν_pos : 0 < ν := by
    dsimp [ν]
    exact_mod_cast reversalFactor_pos Q
  refine ⟨ν * δ, mul_pos hν_pos hδ, ν * C₀, mul_nonneg hν_pos.le hC₀, χ, fun n ↦ ?_⟩
  have hcount : (linearSystemMonoCount Q (χ n) : ℝ) = ν * (monoCount Q (χ n) : ℝ) := by
    dsimp [ν]
    exact_mod_cast linearSystemMonoCount_eq_reversalFactor_mul Q (χ n)
  have hmul : ν * (monoCount Q (χ n) : ℝ) ≤
      ν * ((gammaRand Q - δ) * (n : ℝ) ^ 2 + C₀ * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hχ n) hν_pos.le
  rw [hcount]
  calc
    ν * (monoCount Q (χ n) : ℝ)
      ≤ ν * ((gammaRand Q - δ) * (n : ℝ) ^ 2 + C₀ * (n : ℝ)) := hmul
    _ = (ν * gammaRand Q - ν * δ) * (n : ℝ) ^ 2 + (ν * C₀) * (n : ℝ) := by ring
    _ = (linearSystemGammaRand Q - ν * δ) * (n : ℝ) ^ 2 + (ν * C₀) * (n : ℝ) := by
        rw [← linearSystemGammaRand_eq_reversalFactor_mul Q]

/-- Asymptotic interval uncommonness of `\mathcal{L}_Q` for `k ≥ 2`: there exist `δ' > 0` and
colorings `\chi_n : [n] → {±1}` such that
`M_{\mathcal{L}_Q}^{\mathrm{ind}}(\chi_n) ≤`
`(\Gamma_{\mathrm{rand}}(\mathcal{L}_Q) - δ') n^2 + O(n)`. -/
theorem intervalSystem_uncommon {k : ℕ} (hk : 2 ≤ k) (Q : ConstellationPattern k) :
    ∃ δ' > 0, ∃ χ : ∀ n, TwoColoring n, ∃ err : ℕ → ℝ,
      err =O[atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (linearSystemMonoCount Q (χ n) : ℝ) ≤
        (linearSystemGammaRand Q - δ') * (n : ℝ) ^ 2 + err n := by
  obtain ⟨δ', hδ', C, hC, χ, hχ⟩ := intervalSystem_uncommon_linear_err hk Q
  refine ⟨δ', hδ', χ, fun n ↦ C * (n : ℝ), ?_, hχ⟩
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards with n
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), le_rfl]

end LinearSystem

/-! ### Hypergraph Spin Systems and Even-Spin Expansion (`subsec:spin-system`) -/

section SpinSystem

/-- A spin configuration `\sigma ∈ {-1, +1}^{[n]}` identified with `TwoColoring n`. -/
abbrev SpinConfig (n : ℕ) := TwoColoring n

/-- The monochromatic hyperedge indicator `\delta_e(\sigma)` equal to `1` when `\sigma` is
constant on `e` and `0` otherwise. -/
noncomputable def spinHyperedgeIndicator {n : ℕ} (e : Finset (Finset.Icc 1 n))
    (σ : SpinConfig n) : ℝ :=
  if IsMonoSet σ e then 1 else 0

theorem spinHyperedgeIndicator_def {n : ℕ} (e : Finset (Finset.Icc 1 n)) (σ : SpinConfig n) :
    spinHyperedgeIndicator e σ = if IsMonoSet σ e then 1 else 0 := rfl

/-- The deterministic hypergraph spin energy
`E_{Q,n}(\sigma) = ∑_{e ∈ \mathcal{C}_Q(n)} \delta_e(\sigma)`. -/
noncomputable def spinEnergy {k n : ℕ} (Q : ConstellationPattern k) (σ : SpinConfig n) : ℝ :=
  ∑ e ∈ (constellationHypergraph Q n).edges, spinHyperedgeIndicator e σ

theorem spinEnergy_def {k n : ℕ} (Q : ConstellationPattern k) (σ : SpinConfig n) :
    spinEnergy Q σ =
      ∑ e ∈ (constellationHypergraph Q n).edges, spinHyperedgeIndicator e σ := rfl

/-- Identification of the spin Hamiltonian with the monochromatic constellation count:
`E_{Q,n}(\sigma) = M_Q(\sigma)`. -/
theorem spinEnergy_eq_monoCount {k n : ℕ} (Q : ConstellationPattern k) (σ : SpinConfig n) :
    spinEnergy Q σ = (monoCount Q σ : ℝ) := by
  rw [spinEnergy_def, constellationHypergraph_edges, monoCount_def, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [spinHyperedgeIndicator_def]

/-- The centered spin energy
`E_{Q,n}^{\mathrm{cent}}(\sigma) = E_{Q,n}(\sigma) - 2^{-k} |\mathcal{C}_Q(n)|`. -/
noncomputable def centeredSpinEnergy {k n : ℕ} (Q : ConstellationPattern k)
    (σ : SpinConfig n) : ℝ :=
  spinEnergy Q σ - (1 / (2 : ℝ) ^ k) * ((constellationHypergraph Q n).edges.card : ℝ)

theorem centeredSpinEnergy_def {k n : ℕ} (Q : ConstellationPattern k) (σ : SpinConfig n) :
    centeredSpinEnergy Q σ =
      spinEnergy Q σ - (1 / (2 : ℝ) ^ k) * ((constellationHypergraph Q n).edges.card : ℝ) := rfl

/-- Random-coloring main term for the spin energy:
`|2^{-k} |\mathcal{C}_Q(n)| - \gamma_{\mathrm{rand}}(Q) n^2| ≤ (3 / 2^k) n`. -/
theorem abs_two_pow_neg_mul_card_constellations_sub_le {k : ℕ} (Q : ConstellationPattern k)
    (n : ℕ) :
    |(1 / (2 : ℝ) ^ k) * ((constellationHypergraph Q n).edges.card : ℝ) -
        gammaRand Q * (n : ℝ) ^ 2| ≤
      (3 / (2 : ℝ) ^ k) * (n : ℝ) := by
  rw [constellationHypergraph_edges]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  classical
  by_cases hsym : Q.IsSymmetric
  · rw [gammaRand_of_isSymmetric Q hsym,
      show (1 / (2 : ℝ) ^ k) * ((constellations Q n).card : ℝ) -
          1 / ((2 : ℝ) ^ (k + 1) * (Q.lcd : ℝ)) * (n : ℝ) ^ 2 =
        (((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (2 * (Q.lcd : ℝ))) / (2 : ℝ) ^ k from by
      rw [pow_succ]
      ring, abs_div, abs_of_pos h2k_pos, div_le_iff₀ h2k_pos]
    calc
      |((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (2 * (Q.lcd : ℝ))|
        ≤ (3 / 2 : ℝ) * (n : ℝ) := abs_card_constellations_sub_le_of_isSymmetric Q hsym n
      _ ≤ 3 * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = (3 / (2 : ℝ) ^ k) * (n : ℝ) * (2 : ℝ) ^ k := by field_simp [h2k_pos.ne']
  · rw [gammaRand_of_not_isSymmetric Q hsym,
      show (1 / (2 : ℝ) ^ k) * ((constellations Q n).card : ℝ) -
          1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) * (n : ℝ) ^ 2 =
        (((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (Q.lcd : ℝ)) / (2 : ℝ) ^ k from by ring,
      abs_div, abs_of_pos h2k_pos, div_le_iff₀ h2k_pos]
    calc
      |((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (Q.lcd : ℝ)|
        ≤ 3 * (n : ℝ) := abs_card_constellations_sub_le_of_not_isSymmetric Q hsym n
      _ = (3 / (2 : ℝ) ^ k) * (n : ℝ) * (2 : ℝ) ^ k := by field_simp [h2k_pos.ne']

/-- Existence of a ground-state configuration `\sigma_0 ∈ {-1, +1}^{[n]}` simultaneously
attaining the minimum of `E_{Q,n}` and `E_{Q,n}^{\mathrm{cent}}`. -/
theorem spinGroundState_min {k : ℕ} (Q : ConstellationPattern k) (n : ℕ) :
    ∃ σ₀ : SpinConfig n,
      (∀ σ : SpinConfig n, spinEnergy Q σ₀ ≤ spinEnergy Q σ) ∧
      (∀ σ : SpinConfig n, centeredSpinEnergy Q σ₀ ≤ centeredSpinEnergy Q σ) := by
  have huniv : (Finset.univ : Finset (SpinConfig n)).Nonempty := ⟨fun _ ↦ 1, Finset.mem_univ _⟩
  obtain ⟨σ₀, -, hσ₀⟩ := Finset.exists_min_image (Finset.univ : Finset (SpinConfig n))
    (spinEnergy Q) huniv
  refine ⟨σ₀, fun σ ↦ hσ₀ σ (Finset.mem_univ σ), fun σ ↦ ?_⟩
  rw [centeredSpinEnergy_def, centeredSpinEnergy_def]
  linarith [hσ₀ σ (Finset.mem_univ σ)]

/-- Quantitative ground-state bound for `k ≥ 2`: there exist `δ > 0` and `C ≥ 0` such that
the minimum of `E_{Q,n}^{\mathrm{cent}}` is at most `-δ n^2 + C n`, and the minimum of `E_{Q,n}` is
at most `(\gamma_{\mathrm{rand}}(Q) - δ) n^2 + C n`. -/
theorem spinGroundState_bound_linear_err {k : ℕ} (hk : 2 ≤ k) (Q : ConstellationPattern k) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ σ₀ : SpinConfig n,
      (∀ σ : SpinConfig n, spinEnergy Q σ₀ ≤ spinEnergy Q σ) ∧
      (∀ σ : SpinConfig n, centeredSpinEnergy Q σ₀ ≤ centeredSpinEnergy Q σ) ∧
      centeredSpinEnergy Q σ₀ ≤ -δ * (n : ℝ) ^ 2 + C * (n : ℝ) ∧
      spinEnergy Q σ₀ ≤ (gammaRand Q - δ) * (n : ℝ) ^ 2 + C * (n : ℝ) := by
  obtain ⟨δ, hδ, C₀, hC₀, χ, hχ⟩ := exists_coloring_monoCount_le_linear_err hk Q
  let C : ℝ := C₀ + 3 / (2 : ℝ) ^ k
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨δ, hδ, C, hC_nonneg, fun n ↦ ?_⟩
  obtain ⟨σ₀, hmin_E, hmin_cent⟩ := spinGroundState_min Q n
  have hE_χ : spinEnergy Q (χ n) ≤ (gammaRand Q - δ) * (n : ℝ) ^ 2 + C₀ * (n : ℝ) := by
    rw [spinEnergy_eq_monoCount]
    exact hχ n
  have hcent_err :=
    (abs_le.mp (abs_two_pow_neg_mul_card_constellations_sub_le Q n)).1
  rw [constellationHypergraph_edges] at hcent_err
  have hcent_χ : centeredSpinEnergy Q (χ n) ≤ -δ * (n : ℝ) ^ 2 + C * (n : ℝ) := by
    rw [centeredSpinEnergy_def, constellationHypergraph_edges]
    dsimp [C]
    linarith
  have hC₀_le : C₀ * (n : ℝ) ≤ C * (n : ℝ) := by
    have hle : C₀ ≤ C := by
      dsimp [C]
      linarith [show (0 : ℝ) ≤ 3 / (2 : ℝ) ^ k by positivity]
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)
  exact ⟨σ₀, hmin_E, hmin_cent,
    (hmin_cent (χ n)).trans hcent_χ,
    (hmin_E (χ n)).trans (hE_χ.trans (by linarith))⟩

/-- Asymptotic ground-state bound (`prop:spin-ground-state`) for `k ≥ 2`: there exist `δ > 0` and
`err = O(n)` such that the ground-state energies satisfy
`min_{\sigma} E_{Q,n}^{\mathrm{cent}}(\sigma) ≤ -δ n^2 + err(n)` and
`min_{\sigma} E_{Q,n}(\sigma) ≤ (\gamma_{\mathrm{rand}}(Q) - δ) n^2 + err(n)`. -/
theorem spinGroundState_bound {k : ℕ} (hk : 2 ≤ k) (Q : ConstellationPattern k) :
    ∃ δ > 0, ∃ err : ℕ → ℝ,
      err =O[atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ n : ℕ, ∃ σ₀ : SpinConfig n,
        (∀ σ : SpinConfig n, spinEnergy Q σ₀ ≤ spinEnergy Q σ) ∧
        (∀ σ : SpinConfig n, centeredSpinEnergy Q σ₀ ≤ centeredSpinEnergy Q σ) ∧
        centeredSpinEnergy Q σ₀ ≤ -δ * (n : ℝ) ^ 2 + err n ∧
        spinEnergy Q σ₀ ≤ (gammaRand Q - δ) * (n : ℝ) ^ 2 + err n := by
  obtain ⟨δ, hδ, C, hC, hbound⟩ := spinGroundState_bound_linear_err hk Q
  refine ⟨δ, hδ, fun n ↦ C * (n : ℝ), ?_, hbound⟩
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards with n
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), le_rfl]

/-- Product representation of the hyperedge indicator `\delta_e(\sigma)` for nonempty `e`:
`\delta_e(\sigma) = ∏_{i ∈ e} (1 + \sigma_i) / 2 + ∏_{i ∈ e} (1 - \sigma_i) / 2`. -/
theorem spinHyperedgeIndicator_eq_prod {n : ℕ} {e : Finset (Finset.Icc 1 n)}
    (he : e.Nonempty) (σ : SpinConfig n) :
    spinHyperedgeIndicator e σ =
      (∏ i ∈ e, (1 + ((σ i : ℤ) : ℝ)) / 2) +
        ∏ i ∈ e, (1 - ((σ i : ℤ) : ℝ)) / 2 := by
  rw [spinHyperedgeIndicator_def]
  classical
  split_ifs with hmono
  · rcases (isMonoSet_iff σ e).mp hmono with h1 | hm1
    · have hp1 : ∏ i ∈ e, (1 + ((σ i : ℤ) : ℝ)) / 2 = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [h1 i hi]
      obtain ⟨i₀, hi₀⟩ := he
      have hp2 : ∏ i ∈ e, (1 - ((σ i : ℤ) : ℝ)) / 2 = 0 :=
        Finset.prod_eq_zero hi₀ (by simp [h1 i₀ hi₀])
      rw [hp1, hp2, add_zero]
    · obtain ⟨i₀, hi₀⟩ := he
      have hp1 : ∏ i ∈ e, (1 + ((σ i : ℤ) : ℝ)) / 2 = 0 :=
        Finset.prod_eq_zero hi₀ (by simp [hm1 i₀ hi₀])
      have hp2 : ∏ i ∈ e, (1 - ((σ i : ℤ) : ℝ)) / 2 = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [hm1 i hi]
      rw [hp1, hp2, zero_add]
  · rw [isMonoSet_iff] at hmono
    push Not at hmono
    obtain ⟨⟨i₁, hi₁, hne1⟩, ⟨i₂, hi₂, hnem1⟩⟩ := hmono
    have hσ1 : σ i₁ = -1 := (Int.units_eq_one_or (σ i₁)).resolve_left hne1
    have hσ2 : σ i₂ = 1 := (Int.units_eq_one_or (σ i₂)).resolve_right hnem1
    have hp1 : ∏ i ∈ e, (1 + ((σ i : ℤ) : ℝ)) / 2 = 0 :=
      Finset.prod_eq_zero hi₁ (by simp [hσ1])
    have hp2 : ∏ i ∈ e, (1 - ((σ i : ℤ) : ℝ)) / 2 = 0 :=
      Finset.prod_eq_zero hi₂ (by simp [hσ2])
    rw [hp1, hp2, add_zero]

/-- Even-spin expansion of the hyperedge indicator for any `e ∈ \mathcal{C}_Q(n)`:
`\delta_e(\sigma) = 2^{-k} ∑_{S ⊆ e, Even |S|} ∏_{i ∈ S} \sigma_i`. -/
theorem spinHyperedgeIndicator_eq_even_spin {k n : ℕ} (Q : ConstellationPattern k)
    {e : Finset (Finset.Icc 1 n)} (he : e ∈ (constellationHypergraph Q n).edges)
    (σ : SpinConfig n) :
    spinHyperedgeIndicator e σ =
      (1 / (2 : ℝ) ^ k) *
        ∑ S ∈ e.powerset.filter (fun S ↦ Even S.card), ∏ i ∈ S, ((σ i : ℤ) : ℝ) := by
  have hcard : e.card = k + 1 := (constellationHypergraph Q n).edge_card e he
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  have hhalf1 :
      ∏ i ∈ e, (1 + ((σ i : ℤ) : ℝ)) / 2 =
        (1 / (2 : ℝ) ^ (k + 1)) * ∏ i ∈ e, (1 + ((σ i : ℤ) : ℝ)) := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard, inv_pow]
    ring
  have hhalf2 :
      ∏ i ∈ e, (1 - ((σ i : ℤ) : ℝ)) / 2 =
        (1 / (2 : ℝ) ^ (k + 1)) * ∏ i ∈ e, (1 - ((σ i : ℤ) : ℝ)) := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard, inv_pow]
    ring
  rw [spinHyperedgeIndicator_eq_prod hne σ, hhalf1, hhalf2, ← mul_add,
    prod_one_add_add_prod_one_sub]
  have hpref : (1 / (2 : ℝ) ^ (k + 1)) * (2 : ℝ) = 1 / (2 : ℝ) ^ k := by
    rw [pow_succ]
    ring
  rw [← mul_assoc, hpref]

/-- Even-spin Hamiltonian expansion of the centered spin energy:
`E_{Q,n}^{\mathrm{cent}}(\sigma) =`
`2^{-k} ∑_{e ∈ \mathcal{C}_Q(n)} ∑_{S ⊆ e, Even |S|, 2 ≤ |S|} ∏_{i ∈ S} \sigma_i`. -/
theorem centeredSpinEnergy_eq_even_spin {k n : ℕ} (Q : ConstellationPattern k)
    (σ : SpinConfig n) :
    centeredSpinEnergy Q σ =
      (1 / (2 : ℝ) ^ k) *
        ∑ e ∈ (constellationHypergraph Q n).edges,
          ∑ S ∈ e.powerset.filter (fun S ↦ Even S.card ∧ 2 ≤ S.card),
            ∏ i ∈ S, ((σ i : ℤ) : ℝ) := by
  have hper : ∀ e ∈ (constellationHypergraph Q n).edges,
      spinHyperedgeIndicator e σ =
        (1 / (2 : ℝ) ^ k) *
          (1 + ∑ S ∈ e.powerset.filter (fun S ↦ Even S.card ∧ 2 ≤ S.card),
            ∏ i ∈ S, ((σ i : ℤ) : ℝ)) := by
    intro e he
    rw [spinHyperedgeIndicator_eq_even_spin Q he σ]
    congr 1
    let evenAll := e.powerset.filter (fun S ↦ Even S.card)
    rw [← Finset.sum_filter_add_sum_filter_not evenAll (fun S ↦ S.card = 0)]
    congr 1
    · have hzero : evenAll.filter (fun S ↦ S.card = 0) = {∅} := by
        ext S
        simp only [evenAll, Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro rfl; simp⟩
      rw [hzero, Finset.sum_singleton, Finset.prod_empty]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext S
      simp only [evenAll, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hsub, hEv⟩, hne0⟩
        exact ⟨hsub, hEv, by rcases hEv with ⟨r, hr⟩; omega⟩
      · rintro ⟨hsub, hEv, hge2⟩
        exact ⟨⟨hsub, hEv⟩, by omega⟩
  rw [centeredSpinEnergy_def, spinEnergy_def, Finset.sum_congr rfl hper, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

end SpinSystem

end Papers.arxiv_2604_02115
