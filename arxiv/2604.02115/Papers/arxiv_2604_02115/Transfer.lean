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

public import Mathlib.Algebra.Group.Even
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2604_02115.CosineIntegrals
public import Papers.arxiv_2604_02115.Preliminaries
public import Papers.arxiv_2604_02115.RiemannSum

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Continuous Bias Functional, Discrete-to-Continuous Transfer, and Second Variation

This module formalizes Section 3 (Subsections 3.2 and 3.3) of Gang Yang and Yaping Mao,
*Complete Resolution of the Butler--Costello--Graham Conjecture on Monochromatic Constellations*
(`arXiv:2604.02115`), under standard Lean axioms.

## Main declarations

* `affineForm`, `affineForm_eq_affineBlend`, `affineForm_mem_Icc`, `affineForm_orderedCoord_div`:
  normalized affine forms `L_i(x, y) = (1 - q_i) x + q_i y` on `[0, 1]^2`.
* `integrandPhi`, `phiFunctional`: the integrand `H_b(x, y)` and continuous monochromatic
  probability functional `Φ_Q(b)` on `[0, 1]^2`.
* `coordColorPMF`, `prodColoringPMF`: the biased product distribution `χ_{n,b}` on `[n] → {±1}`.
* `expectedMonoOrdered`, `expectedMono`, `expectedMonoOrdered_eq_sum_endpointPairs`: expected
  monochromatic ordered and unordered constellation counts under `χ_{n,b}`.
* `abs_expectedMonoOrdered_sub_le`, `abs_expectedMono_sub_le_of_not_isSymmetric`,
  `abs_expectedMono_sub_le_of_isSymmetric`, `expectedMonoOrdered_isBigO`,
  `expectedMono_isBigO_of_not_isSymmetric`, `expectedMono_isBigO_of_isSymmetric`: quantitative and
  asymptotic discrete-to-continuous transfer estimates.
* `quadFormT2`, `quadFormT2_smul`, `abs_quadFormT2_le`: the second-variation quadratic form
  `T_2(g)`.
* `prod_one_add_add_prod_one_sub`, `phiFunctional_smul_eq`, `abs_phiFunctional_smul_sub_le`,
  `phiFunctional_smul_isBigO_Icc`, `phiFunctional_smul_isBigO`: even-degree expansion of
  `Φ_Q(λ g)` around `0`.

## Source correspondence

* Affine forms and continuous functional (`eq:Phi`): Section 3 of
  `Ramsey_Minimal_Graphs.tex` (`affineForm`, `integrandPhi`,
  `phiFunctional`).
* Discrete-to-continuous transfer (`prop:transfer`, `eq:transfer-ord`, `eq:transfer-act-nonsym`,
  `eq:transfer-act-sym`): Subsection 3.2 (`abs_expectedMonoOrdered_sub_le`,
  `expectedMonoOrdered_isBigO`, `expectedMono_isBigO_of_not_isSymmetric`,
  `expectedMono_isBigO_of_isSymmetric`).
* Second variation (`eq:T2`, `lem:even-expansion`, `eq:Phi-expansion`): Subsection 3.3
  (`quadFormT2`, `abs_phiFunctional_smul_sub_le`, `phiFunctional_smul_isBigO`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_02115

open MeasureTheory Filter

/-! ### Affine Forms, Integrand `H_b`, and Continuous Functional `Φ_Q` -/

section ContinuousFunctional

/-- Normalized affine form `L_i(x, y) = (1 - q_i) x + q_i y` associated with the `i`-th coordinate
of a constellation pattern `Q`. -/
@[expose] noncomputable def affineForm {k : ℕ} (Q : ConstellationPattern k) (i : Fin (k + 1))
    (x y : ℝ) : ℝ :=
  (1 - (Q i : ℝ)) * x + (Q i : ℝ) * y

theorem affineForm_def {k : ℕ} (Q : ConstellationPattern k) (i : Fin (k + 1)) (x y : ℝ) :
    affineForm Q i x y = (1 - (Q i : ℝ)) * x + (Q i : ℝ) * y := rfl

@[simp]
theorem affineForm_zero {k : ℕ} (Q : ConstellationPattern k) (x y : ℝ) :
    affineForm Q 0 x y = x := by
  simp [affineForm_def]

@[simp]
theorem affineForm_last {k : ℕ} (Q : ConstellationPattern k) (x y : ℝ) :
    affineForm Q (Fin.last k) x y = y := by
  simp [affineForm_def]

/-- `affineForm Q i` coincides with `affineBlend Q.lcd (Q.coeff i)`. -/
theorem affineForm_eq_affineBlend {k : ℕ} (Q : ConstellationPattern k) (i : Fin (k + 1))
    (x y : ℝ) :
    affineForm Q i x y = affineBlend Q.lcd (Q.coeff i) x y := by
  have hq : ((Q.coeff i : ℝ) / (Q.lcd : ℝ)) = (Q i : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg ((↑) : ℚ → ℝ) (Q.coeff_div_lcd i)
  rw [affineForm_def, affineBlend_def, hq]

/-- For `x, y ∈ [0, 1]`, each `affineForm Q i x y` stays in `[0, 1]`. -/
theorem affineForm_mem_Icc {k : ℕ} (Q : ConstellationPattern k) (i : Fin (k + 1))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    affineForm Q i x y ∈ Set.Icc (0 : ℝ) 1 := by
  have hq : (Q i : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast Q.nonneg i, by exact_mod_cast Q.le_one i⟩
  exact convexComb_mem_Icc hq hx hy

/-- Normalized constellation coordinates equal `affineForm` evaluated at the normalized
endpoints: `x_i(p, q) / n = L_i(p / n, q / n)`. -/
theorem affineForm_orderedCoord_div {k n p q : ℕ} (Q : ConstellationPattern k)
    (hpq : (p, q) ∈ endpointPairs Q n) (i : Fin (k + 1)) :
    (orderedCoord Q p q i : ℝ) / n = affineForm Q i ((p : ℝ) / n) ((q : ℝ) / n) := by
  have hcoord : (orderedCoord Q p q i : ℝ) = (p : ℝ) + (Q i : ℝ) * ((q : ℝ) - (p : ℝ)) := by
    exact_mod_cast orderedCoord_cast_rat Q hpq i
  rw [affineForm_def, hcoord]
  ring

/-- The map `(x, y) ↦ affineForm Q i x y` is `1`-Lipschitz on `ℝ × ℝ`. -/
theorem lipschitzWith_affineForm {k : ℕ} (Q : ConstellationPattern k) (i : Fin (k + 1)) :
    LipschitzWith 1 (fun p : ℝ × ℝ ↦ affineForm Q i p.1 p.2) := by
  have hq : (Q i : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast Q.nonneg i, by exact_mod_cast Q.le_one i⟩
  simpa only [affineForm_def] using lipschitzWith_convexComb hq

/-- Continuity of `(x, y) ↦ affineForm Q i x y` on `ℝ × ℝ`. -/
theorem continuous_affineForm {k : ℕ} (Q : ConstellationPattern k) (i : Fin (k + 1)) :
    Continuous (fun p : ℝ × ℝ ↦ affineForm Q i p.1 p.2) :=
  (lipschitzWith_affineForm Q i).continuous

/-- Measurability of `(x, y) ↦ affineForm Q i x y` on `ℝ × ℝ`. -/
theorem measurable_affineForm {k : ℕ} (Q : ConstellationPattern k) (i : Fin (k + 1)) :
    Measurable (fun p : ℝ × ℝ ↦ affineForm Q i p.1 p.2) :=
  (continuous_affineForm Q i).measurable

/-- The integrand `H_b(x, y)` of the continuous monochromatic probability functional `Φ_Q(b)`. -/
@[expose] noncomputable def integrandPhi {k : ℕ} (Q : ConstellationPattern k) (b : ℝ → ℝ)
    (x y : ℝ) : ℝ :=
  (∏ i : Fin (k + 1), (1 + b (affineForm Q i x y)) / 2) +
    ∏ i : Fin (k + 1), (1 - b (affineForm Q i x y)) / 2

theorem integrandPhi_def {k : ℕ} (Q : ConstellationPattern k) (b : ℝ → ℝ) (x y : ℝ) :
    integrandPhi Q b x y =
      (∏ i : Fin (k + 1), (1 + b (affineForm Q i x y)) / 2) +
        ∏ i : Fin (k + 1), (1 - b (affineForm Q i x y)) / 2 := rfl

/-- Nonnegativity of `integrandPhi Q b x y` on `[0, 1]^2` for `b : [0, 1] → [-1, 1]`. -/
theorem integrandPhi_nonneg {k : ℕ} (Q : ConstellationPattern k) {b : ℝ → ℝ}
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, b z ∈ Set.Icc (-1 : ℝ) 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ integrandPhi Q b x y := by
  rw [integrandPhi_def]
  have hplus : ∀ i : Fin (k + 1), 0 ≤ (1 + b (affineForm Q i x y)) / 2 := fun i ↦ by
    have hmem := hb _ (affineForm_mem_Icc Q i hx hy)
    linarith [hmem.1]
  have hminus : ∀ i : Fin (k + 1), 0 ≤ (1 - b (affineForm Q i x y)) / 2 := fun i ↦ by
    have hmem := hb _ (affineForm_mem_Icc Q i hx hy)
    linarith [hmem.2]
  exact add_nonneg (Finset.prod_nonneg fun i _ ↦ hplus i)
    (Finset.prod_nonneg fun i _ ↦ hminus i)

/-- Upper bound `integrandPhi Q b x y ≤ 1` on `[0, 1]^2` for `b : [0, 1] → [-1, 1]`. -/
theorem integrandPhi_le_one {k : ℕ} (Q : ConstellationPattern k) {b : ℝ → ℝ}
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, b z ∈ Set.Icc (-1 : ℝ) 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    integrandPhi Q b x y ≤ 1 := by
  rw [integrandPhi_def]
  let u : Fin (k + 1) → ℝ := fun i ↦ (1 + b (affineForm Q i x y)) / 2
  have hu0 : ∀ i, 0 ≤ u i := fun i ↦ by
    have hmem := hb _ (affineForm_mem_Icc Q i hx hy)
    dsimp [u]
    linarith [hmem.1]
  have hu1 : ∀ i, u i ≤ 1 := fun i ↦ by
    have hmem := hb _ (affineForm_mem_Icc Q i hx hy)
    dsimp [u]
    linarith [hmem.2]
  have hminus_eq : ∀ i, (1 - b (affineForm Q i x y)) / 2 = 1 - u i := fun i ↦ by
    dsimp [u]
    ring
  have hp1 : ∏ i : Fin (k + 1), u i ≤ u 0 := by
    rw [Fin.prod_univ_succ]
    have hrest : ∏ i : Fin k, u i.succ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ hu0 i.succ) (fun i _ ↦ hu1 i.succ)
    calc
      u 0 * ∏ i : Fin k, u i.succ ≤ u 0 * 1 := mul_le_mul_of_nonneg_left hrest (hu0 0)
      _ = u 0 := mul_one _
  have hp2 : ∏ i : Fin (k + 1), (1 - u i) ≤ 1 - u 0 := by
    rw [Fin.prod_univ_succ]
    have hrest : ∏ i : Fin k, (1 - u i.succ) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hu1 i.succ))
        (fun i _ ↦ sub_le_self 1 (hu0 i.succ))
    calc
      (1 - u 0) * ∏ i : Fin k, (1 - u i.succ) ≤ (1 - u 0) * 1 :=
        mul_le_mul_of_nonneg_left hrest (sub_nonneg.mpr (hu1 0))
      _ = 1 - u 0 := mul_one _
  have hsum : (∏ i : Fin (k + 1), (1 + b (affineForm Q i x y)) / 2) +
      ∏ i : Fin (k + 1), (1 - b (affineForm Q i x y)) / 2 =
      (∏ i : Fin (k + 1), u i) + ∏ i : Fin (k + 1), (1 - u i) := by
    simp only [hminus_eq, u]
  rw [hsum]
  linarith

/-- Absolute-value unit bound `|integrandPhi Q b x y| ≤ 1` on `[0, 1]^2`. -/
theorem abs_integrandPhi_le_one {k : ℕ} (Q : ConstellationPattern k) {b : ℝ → ℝ}
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, b z ∈ Set.Icc (-1 : ℝ) 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |integrandPhi Q b x y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [integrandPhi_nonneg Q hb hx hy], integrandPhi_le_one Q hb hx hy⟩

/-- At the zero bias `b = 0`, `H_0(x, y) = 2⁻ᵏ`. -/
@[simp]
theorem integrandPhi_zero {k : ℕ} (Q : ConstellationPattern k) (x y : ℝ) :
    integrandPhi Q 0 x y = 1 / (2 : ℝ) ^ k := by
  rw [integrandPhi_def]
  simp only [Pi.zero_apply, add_zero, sub_zero, Finset.prod_const, Finset.card_fin]
  rw [one_div_pow, pow_succ]
  ring

/-- Lipschitz estimate for `(x, y) ↦ integrandPhi Q b x y` on `[0, 1]^2` with constant
`(k + 1) * L`. -/
theorem lipschitzOnWith_integrandPhi {k : ℕ} (Q : ConstellationPattern k) {L : NNReal}
    {b : ℝ → ℝ} (hb_lip : LipschitzOnWith L b (Set.Icc 0 1))
    (hb_range : ∀ z ∈ Set.Icc (0 : ℝ) 1, b z ∈ Set.Icc (-1 : ℝ) 1) :
    LipschitzOnWith ((k + 1 : ℕ) * L) (fun p : ℝ × ℝ ↦ integrandPhi Q b p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hcomp : ∀ i : Fin (k + 1),
      LipschitzOnWith L (fun p : ℝ × ℝ ↦ b (affineForm Q i p.1 p.2))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := fun i ↦ by
    have hq : (Q i : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by exact_mod_cast Q.nonneg i, by exact_mod_cast Q.le_one i⟩
    simpa only [affineForm_def] using lipschitzOnWith_comp_convexComb hb_lip hq
  have hplus_lip : ∀ i : Fin (k + 1),
      LipschitzOnWith (‖(2 : ℝ)⁻¹‖₊ * L)
        (fun p : ℝ × ℝ ↦ (1 + b (affineForm Q i p.1 p.2)) / 2)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := fun i ↦
    lipschitzOnWith_div_const 2 (lipschitzOnWith_const_add 1 (hcomp i))
  have hminus_lip : ∀ i : Fin (k + 1),
      LipschitzOnWith (‖(2 : ℝ)⁻¹‖₊ * L)
        (fun p : ℝ × ℝ ↦ (1 - b (affineForm Q i p.1 p.2)) / 2)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := fun i ↦
    lipschitzOnWith_div_const 2 (lipschitzOnWith_const_sub 1 (hcomp i))
  have hplus_rng : ∀ i : Fin (k + 1), ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      (1 + b (affineForm Q i p.1 p.2)) / 2 ∈ Set.Icc (-1 : ℝ) 1 := fun i p hp ↦ by
    have hm := hb_range _ (affineForm_mem_Icc Q i (Set.mem_prod.1 hp).1 (Set.mem_prod.1 hp).2)
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hminus_rng : ∀ i : Fin (k + 1), ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      (1 - b (affineForm Q i p.1 p.2)) / 2 ∈ Set.Icc (-1 : ℝ) 1 := fun i p hp ↦ by
    have hm := hb_range _ (affineForm_mem_Icc Q i (Set.mem_prod.1 hp).1 (Set.mem_prod.1 hp).2)
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hprod1 := lipschitzOnWith_prod_finset (Finset.univ : Finset (Fin (k + 1)))
    (fun i _ ↦ hplus_lip i) (fun i _ ↦ hplus_rng i)
  have hprod2 := lipschitzOnWith_prod_finset (Finset.univ : Finset (Fin (k + 1)))
    (fun i _ ↦ hminus_lip i) (fun i _ ↦ hminus_rng i)
  have hadd := hprod1.add hprod2
  have hconst : (∑ _i : Fin (k + 1), ‖(2 : ℝ)⁻¹‖₊ * L) +
      (∑ _i : Fin (k + 1), ‖(2 : ℝ)⁻¹‖₊ * L) = (k + 1 : ℕ) * L := by
    have hinv : ‖(2 : ℝ)⁻¹‖₊ = (2⁻¹ : NNReal) := by
      ext
      simp
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hinv]
    ext
    push_cast
    ring
  rw [hconst] at hadd
  simpa only [integrandPhi_def] using hadd

/-- The continuous monochromatic probability functional
`Φ_Q(b) = ∫₀¹ ∫₀¹ H_b(x, y) dy dx`. -/
@[expose] noncomputable def phiFunctional {k : ℕ} (Q : ConstellationPattern k) (b : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, integrandPhi Q b x y

theorem phiFunctional_def {k : ℕ} (Q : ConstellationPattern k) (b : ℝ → ℝ) :
    phiFunctional Q b = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, integrandPhi Q b x y := rfl

/-- At the zero bias `b = 0`, `Φ_Q(0) = 2⁻ᵏ`. -/
@[simp]
theorem phiFunctional_zero {k : ℕ} (Q : ConstellationPattern k) :
    phiFunctional Q 0 = 1 / (2 : ℝ) ^ k := by
  simp [phiFunctional_def, integrandPhi_zero]

/-- Nonnegativity of `phiFunctional Q b` for `b : [0, 1] → [-1, 1]`. -/
theorem phiFunctional_nonneg {k : ℕ} (Q : ConstellationPattern k) {b : ℝ → ℝ}
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, b z ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ phiFunctional Q b := by
  rw [phiFunctional_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ ?_
  exact intervalIntegral.integral_nonneg zero_le_one fun y hy ↦
    integrandPhi_nonneg Q hb hx hy

/-- Upper bound `phiFunctional Q b ≤ 1` for `b : [0, 1] → [-1, 1]`. -/
theorem phiFunctional_le_one {k : ℕ} (Q : ConstellationPattern k) {b : ℝ → ℝ}
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, b z ∈ Set.Icc (-1 : ℝ) 1) :
    phiFunctional Q b ≤ 1 := by
  rw [phiFunctional_def]
  by_cases houter : IntervalIntegrable
      (fun x ↦ ∫ y in (0 : ℝ)..1, integrandPhi Q b x y) volume 0 1
  · calc
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, integrandPhi Q b x y
        ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on zero_le_one houter intervalIntegrable_const
            fun x hx ↦ ?_
          by_cases hinner : IntervalIntegrable (fun y ↦ integrandPhi Q b x y) volume 0 1
          · calc
              ∫ y in (0 : ℝ)..1, integrandPhi Q b x y ≤ ∫ _y in (0 : ℝ)..1, (1 : ℝ) :=
                intervalIntegral.integral_mono_on zero_le_one hinner intervalIntegrable_const
                  fun y hy ↦ integrandPhi_le_one Q hb hx hy
              _ = 1 := by simp
          · rw [intervalIntegral.integral_undef hinner]
            exact zero_le_one
      _ = 1 := by simp
  · rw [intervalIntegral.integral_undef houter]
    exact zero_le_one

end ContinuousFunctional

/-! ### Biased Product Colorings `χ_{n,b}` and Monochromatic Expectations -/

section ProductColoring

private theorem mem_Icc_div_mem_Icc {n : ℕ} (m : Finset.Icc 1 n) :
    ((m.1 : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := Finset.mem_Icc.mp m.2
  have hn : (0 : ℝ) < n := by exact_mod_cast hm.1.trans hm.2
  exact ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast hm.2)⟩

/-- Coordinate color distribution `χ_{n,b}(m) ∈ {±1}` at `m ∈ [n]`, assigning probability
`(1 + b(m/n)) / 2` to `+1` and `(1 - b(m/n)) / 2` to `-1`. -/
@[expose] noncomputable def coordColorPMF (b : ℝ → ℝ) (n : ℕ) (m : Finset.Icc 1 n)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) : PMF ℤˣ :=
  PMF.ofFintype
    (fun c : ℤˣ ↦ ENNReal.ofReal ((1 + ((c : ℤ) : ℝ) * b ((m.1 : ℝ) / n)) / 2))
    (by
      have hm := hb _ (mem_Icc_div_mem_Icc m)
      have hw1 : 0 ≤ (1 + ((1 : ℤˣ) : ℤ) * b ((m.1 : ℝ) / n)) / 2 := by
        simp only [Units.val_one, Int.cast_one, one_mul]
        linarith [hm.1]
      have hwm1 : 0 ≤ (1 + (((-1 : ℤˣ) : ℤ) : ℝ) * b ((m.1 : ℝ) / n)) / 2 := by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        linarith [hm.2]
      have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
        ext c
        simp [Int.units_eq_one_or c]
      have hne : (1 : ℤˣ) ≠ -1 := by decide
      rw [huniv, Finset.sum_pair hne, ← ENNReal.ofReal_add hw1 hwm1]
      have hsum1 : (1 + ((1 : ℤˣ) : ℤ) * b ((m.1 : ℝ) / n)) / 2 +
          (1 + (((-1 : ℤˣ) : ℤ) : ℝ) * b ((m.1 : ℝ) / n)) / 2 = 1 := by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        ring
      rw [hsum1, ENNReal.ofReal_one])

theorem coordColorPMF_apply (b : ℝ → ℝ) (n : ℕ) (m : Finset.Icc 1 n)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) (c : ℤˣ) :
    coordColorPMF b n m hb c =
      ENNReal.ofReal ((1 + ((c : ℤ) : ℝ) * b ((m.1 : ℝ) / n)) / 2) := rfl

/-- Real-valued probability mass of `coordColorPMF b n m hb c`. -/
theorem coordColorPMF_apply_toReal (b : ℝ → ℝ) (n : ℕ) (m : Finset.Icc 1 n)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) (c : ℤˣ) :
    (coordColorPMF b n m hb c).toReal = (1 + ((c : ℤ) : ℝ) * b ((m.1 : ℝ) / n)) / 2 := by
  have hm := hb _ (mem_Icc_div_mem_Icc m)
  have hnn : 0 ≤ (1 + ((c : ℤ) : ℝ) * b ((m.1 : ℝ) / n)) / 2 := by
    rcases Int.units_eq_one_or c with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul]
      linarith [hm.1]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      linarith [hm.2]
  rw [coordColorPMF_apply, ENNReal.toReal_ofReal hnn]

@[simp]
theorem coordColorPMF_apply_one_toReal (b : ℝ → ℝ) (n : ℕ) (m : Finset.Icc 1 n)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    (coordColorPMF b n m hb 1).toReal = (1 + b ((m.1 : ℝ) / n)) / 2 := by
  rw [coordColorPMF_apply_toReal]
  simp

@[simp]
theorem coordColorPMF_apply_neg_one_toReal (b : ℝ → ℝ) (n : ℕ) (m : Finset.Icc 1 n)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    (coordColorPMF b n m hb (-1)).toReal = (1 - b ((m.1 : ℝ) / n)) / 2 := by
  rw [coordColorPMF_apply_toReal]
  simp [sub_eq_add_neg]

theorem sum_coordColorPMF_toReal (b : ℝ → ℝ) (n : ℕ) (m : Finset.Icc 1 n)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ c : ℤˣ, (coordColorPMF b n m hb c).toReal = 1 := by
  have htsum : ∑ c : ℤˣ, coordColorPMF b n m hb c = 1 := by
    simpa [tsum_fintype] using (coordColorPMF b n m hb).tsum_coe
  rw [← ENNReal.toReal_sum (fun c _ ↦ (coordColorPMF b n m hb).apply_ne_top c), htsum,
    ENNReal.toReal_one]

/-- The biased product two-coloring `χ_{n,b}` on `[n]`. -/
@[expose] noncomputable def prodColoringPMF (n : ℕ) (b : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) : PMF (TwoColoring n) :=
  PMF.ofFintype
    (fun χ : TwoColoring n ↦ ∏ m : Finset.Icc 1 n, coordColorPMF b n m hb (χ m))
    (by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun m _ ↦ ?_
      simpa [tsum_fintype] using (coordColorPMF b n m hb).tsum_coe)

theorem prodColoringPMF_apply (n : ℕ) (b : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) (χ : TwoColoring n) :
    prodColoringPMF n b hb χ =
      ∏ m : Finset.Icc 1 n, coordColorPMF b n m hb (χ m) := rfl

/-- Real-valued probability of a coloring `χ` under the biased product coloring `χ_{n,b}`. -/
theorem prodColoringPMF_apply_toReal (n : ℕ) (b : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) (χ : TwoColoring n) :
    (prodColoringPMF n b hb χ).toReal =
      ∏ m : Finset.Icc 1 n, (coordColorPMF b n m hb (χ m)).toReal := by
  rw [prodColoringPMF_apply, ENNReal.toReal_prod]

/-- Expanded real-valued probability of `χ` under `prodColoringPMF n b hb`. -/
theorem prodColoringPMF_apply_toReal_eq (n : ℕ) (b : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) (χ : TwoColoring n) :
    (prodColoringPMF n b hb χ).toReal =
      ∏ m : Finset.Icc 1 n, (1 + ((χ m : ℤ) : ℝ) * b ((m.1 : ℝ) / n)) / 2 := by
  rw [prodColoringPMF_apply_toReal]
  exact Finset.prod_congr rfl fun m _ ↦ coordColorPMF_apply_toReal b n m hb (χ m)

/-- Expected number `M_Q^ord(n; b) = E[M_Q^ord(χ_{n,b})]` of monochromatic ordered
`Q`-constellations in `[n]` under the biased product coloring `χ_{n,b}`. -/
@[expose] noncomputable def expectedMonoOrdered {k : ℕ} (Q : ConstellationPattern k) (n : ℕ)
    (b : ℝ → ℝ) (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) : ℝ :=
  ∑ χ : TwoColoring n, (prodColoringPMF n b hb χ).toReal * (monoOrderedCount Q χ : ℝ)

theorem expectedMonoOrdered_def {k : ℕ} (Q : ConstellationPattern k) (n : ℕ)
    (b : ℝ → ℝ) (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    expectedMonoOrdered Q n b hb =
      ∑ χ : TwoColoring n, (prodColoringPMF n b hb χ).toReal * (monoOrderedCount Q χ : ℝ) := rfl

/-- Expected number `M_Q(n; b) = E[M_Q(χ_{n,b})]` of monochromatic `Q`-constellations in `[n]`
under the biased product coloring `χ_{n,b}`. -/
@[expose] noncomputable def expectedMono {k : ℕ} (Q : ConstellationPattern k) (n : ℕ)
    (b : ℝ → ℝ) (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) : ℝ :=
  expectedMonoCount Q (prodColoringPMF n b hb)

theorem expectedMono_def {k : ℕ} (Q : ConstellationPattern k) (n : ℕ)
    (b : ℝ → ℝ) (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    expectedMono Q n b hb = expectedMonoCount Q (prodColoringPMF n b hb) := rfl

/-- Product-probability expansion of `expectedMono` matching `exists_Icc_coloring_le_sum_prod`. -/
theorem expectedMono_eq_sum_prod_coordColorPMF {k : ℕ} (Q : ConstellationPattern k) (n : ℕ)
    (b : ℝ → ℝ) (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    expectedMono Q n b hb =
      ∑ χ : TwoColoring n,
        (∏ m : Finset.Icc 1 n, (coordColorPMF b n m hb (χ m)).toReal) *
          (monoCount Q χ : ℝ) := by
  rw [expectedMono_def]
  change ∑ χ : TwoColoring n, (prodColoringPMF n b hb χ).toReal * (monoCount Q χ : ℝ) = _
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [prodColoringPMF_apply_toReal]

/-- When `Q` is nonsymmetric, `M_Q(n; b) = M_Q^ord(n; b)`. -/
theorem expectedMono_of_not_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hns : ¬ Q.IsSymmetric) (n : ℕ) (b : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    expectedMono Q n b hb = expectedMonoOrdered Q n b hb := by
  rw [expectedMono_def, expectedMonoOrdered_def]
  change ∑ χ : TwoColoring n, (prodColoringPMF n b hb χ).toReal * (monoCount Q χ : ℝ) = _
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [monoCount_of_not_isSymmetric Q hns χ]

/-- When `Q` is symmetric, `2 * M_Q(n; b) = M_Q^ord(n; b)`. -/
theorem two_mul_expectedMono_of_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hsym : Q.IsSymmetric) (n : ℕ) (b : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    2 * expectedMono Q n b hb = expectedMonoOrdered Q n b hb := by
  rw [expectedMono_def, expectedMonoOrdered_def]
  change 2 * ∑ χ : TwoColoring n, (prodColoringPMF n b hb χ).toReal * (monoCount Q χ : ℝ) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have htwo : (2 : ℝ) * (monoCount Q χ : ℝ) = (monoOrderedCount Q χ : ℝ) := by
    exact_mod_cast two_mul_monoCount_of_isSymmetric Q hsym χ
  calc
    2 * ((prodColoringPMF n b hb χ).toReal * (monoCount Q χ : ℝ))
      = (prodColoringPMF n b hb χ).toReal * (2 * (monoCount Q χ : ℝ)) := by ring
    _ = (prodColoringPMF n b hb χ).toReal * (monoOrderedCount Q χ : ℝ) := by rw [htwo]

/-- When `Q` is symmetric, `M_Q(n; b) = M_Q^ord(n; b) / 2`. -/
theorem expectedMono_of_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hsym : Q.IsSymmetric) (n : ℕ) (b : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    expectedMono Q n b hb = expectedMonoOrdered Q n b hb / 2 := by
  linarith [two_mul_expectedMono_of_isSymmetric Q hsym n b hb]

/-- Under the biased product distribution `prodColoringPMF`, the probability that an injective
tuple `t : Fin (k + 1) → [n]` takes constant color `c` equals the product of the coordinate
probabilities at `t i`. -/
theorem sum_prodColoringPMF_filter_eq {k n : ℕ} (b : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1)
    {t : Fin (k + 1) → Finset.Icc 1 n} (ht : Function.Injective t) (c : ℤˣ) :
    ∑ χ ∈ Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ i, χ (t i) = c),
        (prodColoringPMF n b hb χ).toReal =
      ∏ i : Fin (k + 1), (coordColorPMF b n (t i) hb c).toReal := by
  classical
  let S : Finset (Finset.Icc 1 n) := Finset.univ.image t
  let embed : ({m : Finset.Icc 1 n // m ∉ S} → ℤˣ) → TwoColoring n :=
    fun ψ m ↦ if hm : m ∈ S then c else ψ ⟨m, hm⟩
  have hbij :
      ∑ χ ∈ Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ i, χ (t i) = c),
          (prodColoringPMF n b hb χ).toReal =
        ∑ ψ : ({m : Finset.Icc 1 n // m ∉ S} → ℤˣ),
          (prodColoringPMF n b hb (embed ψ)).toReal := by
    symm
    refine Finset.sum_bij (fun ψ _ ↦ embed ψ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ψ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      have hmem : t i ∈ S := Finset.mem_image_of_mem t (Finset.mem_univ i)
      simp [embed, hmem]
    · intro ψ₁ _ ψ₂ _ heq
      funext ⟨m, hm⟩
      have hcongr := congrFun heq m
      simpa [embed, hm] using hcongr
    · intro χ hχ
      have hχ' := (Finset.mem_filter.mp hχ).2
      refine ⟨fun m ↦ χ m.1, Finset.mem_univ _, funext fun m ↦ ?_⟩
      by_cases hm : m ∈ S
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
        simp [embed, hm, (hχ' i).symm]
      · simp [embed, hm]
  rw [hbij]
  have hterm : ∀ ψ : ({m : Finset.Icc 1 n // m ∉ S} → ℤˣ),
      (prodColoringPMF n b hb (embed ψ)).toReal =
        (∏ i : Fin (k + 1), (coordColorPMF b n (t i) hb c).toReal) *
          ∏ m : {m : Finset.Icc 1 n // m ∉ S}, (coordColorPMF b n m.1 hb (ψ m)).toReal := by
    intro ψ
    rw [prodColoringPMF_apply_toReal,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m : Finset.Icc 1 n ↦ m ∈ S)]
    congr 1
    · have hfiltS : Finset.univ.filter (fun m : Finset.Icc 1 n ↦ m ∈ S) = S := by
        ext m; simp
      have hprodS : (∏ m ∈ S, (coordColorPMF b n m hb (embed ψ m)).toReal) =
          ∏ m ∈ S, (coordColorPMF b n m hb c).toReal :=
        Finset.prod_congr rfl fun m hm ↦ by simp [embed, hm]
      rw [hfiltS, hprodS]
      exact Finset.prod_image (fun a _ b _ h ↦ ht h)
    · refine Finset.prod_bij (fun m hm ↦ (⟨m, (Finset.mem_filter.mp hm).2⟩ :
          {m : Finset.Icc 1 n // m ∉ S}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun m _ ↦ ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩)
        (fun m hm ↦ by
          have hnot : m ∉ S := (Finset.mem_filter.mp hm).2
          simp [embed, hnot])
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hsum1 :
      ∑ ψ : ({m : Finset.Icc 1 n // m ∉ S} → ℤˣ),
          ∏ m : {m : Finset.Icc 1 n // m ∉ S}, (coordColorPMF b n m.1 hb (ψ m)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun (m : {m : Finset.Icc 1 n // m ∉ S}) (d : ℤˣ) ↦
      (coordColorPMF b n m.1 hb d).toReal)]
    exact Finset.prod_eq_one fun m _ ↦ sum_coordColorPMF_toReal b n m.1 hb
  rw [hsum1, mul_one]

/-- For `(p, q) ∈ endpointPairs Q n`, the probability that `orderedConstellation Q p q hpq` is
monochromatic under `prodColoringPMF n b hb` equals `integrandPhi Q b (p / n) (q / n)`. -/
theorem prob_isMonoTuple_prodColoringPMF {k n p q : ℕ} (Q : ConstellationPattern k)
    (hpq : (p, q) ∈ endpointPairs Q n) (b : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ χ ∈ Finset.univ.filter
        (fun χ : TwoColoring n ↦ IsMonoTuple χ (orderedConstellation Q p q hpq)),
        (prodColoringPMF n b hb χ).toReal) =
      integrandPhi Q b ((p : ℝ) / n) ((q : ℝ) / n) := by
  classical
  let t := orderedConstellation Q p q hpq
  have ht : Function.Injective t := orderedConstellation_injective Q hpq
  have hdisj : Disjoint
      (Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ i, χ (t i) = 1))
      (Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ i, χ (t i) = -1)) :=
    Finset.disjoint_left.mpr fun χ h1 hm1 ↦ by
      rw [Finset.mem_filter] at h1 hm1
      exact absurd ((h1.2 0).symm.trans (hm1.2 0)) (by decide)
  have hunion :
      Finset.univ.filter (fun χ : TwoColoring n ↦ IsMonoTuple χ t) =
        Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ i, χ (t i) = 1) ∪
          Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ i, χ (t i) = -1) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, isMonoTuple_iff]
  rw [hunion, Finset.sum_union hdisj,
    sum_prodColoringPMF_filter_eq b hb ht 1, sum_prodColoringPMF_filter_eq b hb ht (-1),
    integrandPhi_def]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [coordColorPMF_apply_one_toReal, val_orderedConstellation,
      affineForm_orderedCoord_div Q hpq i]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [coordColorPMF_apply_neg_one_toReal, val_orderedConstellation,
      affineForm_orderedCoord_div Q hpq i]

/-- Exact formula for `expectedMonoOrdered`:
`M_Q^ord(n; b) = ∑_{(p, q) ∈ endpointPairs Q n} H_b(p / n, q / n)`. -/
theorem expectedMonoOrdered_eq_sum_endpointPairs {k : ℕ} (Q : ConstellationPattern k) (n : ℕ)
    (b : ℝ → ℝ) (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    expectedMonoOrdered Q n b hb =
      ∑ pq ∈ endpointPairs Q n, integrandPhi Q b ((pq.1 : ℝ) / n) ((pq.2 : ℝ) / n) := by
  classical
  rw [expectedMonoOrdered_def]
  have hcast : ∀ χ : TwoColoring n,
      (monoOrderedCount Q χ : ℝ) =
        ∑ pq ∈ (endpointPairs Q n).attach,
          if IsMonoTuple χ (orderedConstellation Q pq.1.1 pq.1.2 pq.2) then (1 : ℝ) else 0 := by
    intro χ
    rw [monoOrderedCount_eq_sum_attach]
    push_cast
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hper : ∀ pq ∈ (endpointPairs Q n).attach,
      (∑ χ : TwoColoring n, (prodColoringPMF n b hb χ).toReal *
          if IsMonoTuple χ (orderedConstellation Q pq.1.1 pq.1.2 pq.2) then (1 : ℝ) else 0) =
        integrandPhi Q b ((pq.1.1 : ℝ) / n) ((pq.1.2 : ℝ) / n) := by
    intro pq _
    rw [← prob_isMonoTuple_prodColoringPMF Q pq.2 b hb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hper]
  exact Finset.sum_attach (endpointPairs Q n)
    (fun pq ↦ integrandPhi Q b ((pq.1 : ℝ) / n) ((pq.2 : ℝ) / n))

end ProductColoring

/-! ### Discrete-to-Continuous Transfer (`prop:transfer`) -/

section TransferProposition

private theorem sum_card_residueSampleIndices {D n : ℕ} (hD : 0 < D) :
    ∑ r ∈ Finset.range D, (residueSampleIndices D n r).card = n := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun m : ℕ ↦ m % D) (s := Finset.Icc 1 n) (t := Finset.range D)
    (fun m _ ↦ Finset.mem_range.mpr (Nat.mod_lt m hD))
  have hcard : (Finset.Icc 1 n).card = n := by simp
  rw [hcard] at h
  exact h.symm

private theorem sum_endpointPairs_eq_sum_residue_sub_diag {k n : ℕ}
    (Q : ConstellationPattern k) (f : ℕ → ℕ → ℝ) :
    (∑ pq ∈ endpointPairs Q n, f pq.1 pq.2) =
      (∑ r ∈ Finset.range Q.lcd,
          ∑ p ∈ residueSampleIndices Q.lcd n r,
            ∑ q ∈ residueSampleIndices Q.lcd n r, f p q) -
        ∑ p ∈ Finset.Icc 1 n, f p p := by
  let allCong : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun pq ↦ (pq.1 : ℤ) ≡ (pq.2 : ℤ) [ZMOD (Q.lcd : ℤ)])
  have hsplit :
      (∑ pq ∈ allCong, f pq.1 pq.2) =
        (∑ pq ∈ endpointPairs Q n, f pq.1 pq.2) + ∑ p ∈ Finset.Icc 1 n, f p p := by
    rw [← Finset.sum_filter_add_sum_filter_not allCong (fun pq : ℕ × ℕ ↦ pq.1 ≠ pq.2)]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext ⟨p, q⟩
      simp only [allCong, Finset.mem_filter, Finset.mem_product, mem_endpointPairs]
      tauto
    · refine Finset.sum_bij (fun pq _ ↦ pq.1) ?_ ?_ ?_ (fun pq hpq ↦ ?_)
      · intro pq hpq
        have hpq' := Finset.mem_filter.mp hpq
        have hmem := (Finset.mem_filter.mp hpq'.1).1
        exact (Finset.mem_product.mp hmem).1
      · intro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
        have h1' : p₁ = q₁ := by
          have := (Finset.mem_filter.mp h₁).2
          simpa using this
        have h2' : p₂ = q₂ := by
          have := (Finset.mem_filter.mp h₂).2
          simpa using this
        dsimp only at heq
        ext <;> omega
      · intro p hp
        refine ⟨(p, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp, hp⟩, Int.ModEq.refl _⟩, by simp⟩, rfl⟩
      · have heq : pq.1 = pq.2 := by
          have := (Finset.mem_filter.mp hpq).2
          simpa using this
        rw [heq]
  have hfib :
      (∑ pq ∈ allCong, f pq.1 pq.2) =
        ∑ r ∈ Finset.range Q.lcd,
          ∑ p ∈ residueSampleIndices Q.lcd n r,
            ∑ q ∈ residueSampleIndices Q.lcd n r, f p q := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun pq : ℕ × ℕ ↦ pq.1 % Q.lcd)
      (s := allCong) (t := Finset.range Q.lcd)
      (fun pq _ ↦ Finset.mem_range.mpr (Nat.mod_lt pq.1 Q.lcd_pos))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_product']
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext ⟨p, q⟩
    simp only [allCong, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      mem_residueSampleIndices_iff, Int.natCast_modEq_iff]
    constructor
    · rintro ⟨⟨⟨hp, hq⟩, hmod⟩, hpr⟩
      exact ⟨⟨hp.1, hp.2, hpr⟩, ⟨hq.1, hq.2, hpr ▸ hmod.symm⟩⟩
    · rintro ⟨⟨hp1, hp2, hpr⟩, ⟨hq1, hq2, hqr⟩⟩
      exact ⟨⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩, hpr.trans hqr.symm⟩, hpr⟩
  linarith

/-- Quantitative discrete-to-continuous transfer for ordered monochromatic constellations
(`prop:transfer`, ordered case): for any `L`-Lipschitz bias `b : [0, 1] → [-1, 1]`,
`|M_Q^ord(n; b) - (n^2 / D) Φ_Q(b)| ≤ (2 (k + 1) L + 3) n`. -/
theorem abs_expectedMonoOrdered_sub_le {k : ℕ} (Q : ConstellationPattern k) (n : ℕ)
    {L : NNReal} {b : ℝ → ℝ} (hb_lip : LipschitzOnWith L b (Set.Icc 0 1))
    (hb_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    |expectedMonoOrdered Q n b hb_range - (n : ℝ) ^ 2 / (Q.lcd : ℝ) * phiFunctional Q b| ≤
      (2 * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) + 3) * (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : endpointPairs Q 0 = ∅ := by
      ext ⟨p, q⟩
      simp only [mem_endpointPairs, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [expectedMonoOrdered_eq_sum_endpointPairs, hempty]
    simp
  · let D : ℕ := Q.lcd
    have hD : 0 < D := Q.lcd_pos
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
    let C_H : NNReal := (k + 1 : ℕ) * L
    let H : ℝ × ℝ → ℝ := fun p ↦ integrandPhi Q b p.1 p.2
    let G : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..1, H (x, y)
    have hH_lip : LipschitzOnWith C_H H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      lipschitzOnWith_integrandPhi Q hb_lip hb_range
    have hH_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |H (x, y)| ≤ 1 :=
      fun x hx y hy ↦ abs_integrandPhi_le_one Q hb_range hx hy
    have hG_lip : LipschitzOnWith C_H G (Set.Icc 0 1) :=
      lipschitzOnWith_integral_snd hH_lip
    have hG_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |G x| ≤ 1 := fun x hx ↦ by
      have hc : ContinuousOn (fun y ↦ H (x, y)) (Set.Icc 0 1) :=
        (lipschitzOnWith_snd_section hH_lip hx).continuousOn
      have hi : IntervalIntegrable (fun y ↦ |H (x, y)|) volume 0 1 :=
        hc.abs.intervalIntegrable_of_Icc zero_le_one
      calc
        |G x| ≤ ∫ y in (0 : ℝ)..1, |H (x, y)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _y in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
            fun y hy ↦ hH_bound x hx y hy
        _ = 1 := by simp
    have hphi_eq : phiFunctional Q b = ∫ x in (0 : ℝ)..1, G x := rfl
    rw [expectedMonoOrdered_eq_sum_endpointPairs,
      sum_endpointPairs_eq_sum_residue_sub_diag Q
        (fun p q ↦ integrandPhi Q b ((p : ℝ) / n) ((q : ℝ) / n))]
    have hdiag : |∑ p ∈ Finset.Icc 1 n, integrandPhi Q b ((p : ℝ) / n) ((p : ℝ) / n)| ≤ n := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      calc
        |∑ p ∈ Finset.Icc 1 n, integrandPhi Q b ((p : ℝ) / n) ((p : ℝ) / n)|
          ≤ ∑ p ∈ Finset.Icc 1 n, |integrandPhi Q b ((p : ℝ) / n) ((p : ℝ) / n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Finset.Icc 1 n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp' := Finset.mem_Icc.mp hp
            have hpIcc : ((p : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hp'.2)⟩
            exact hH_bound _ hpIcc _ hpIcc
        _ = (n : ℝ) := by simp
    let S : ℕ → ℝ := fun r ↦
      ∑ p ∈ residueSampleIndices D n r, ∑ q ∈ residueSampleIndices D n r,
        H ((p : ℝ) / n, (q : ℝ) / n)
    have hS_bound : ∀ r ∈ Finset.range D,
        |S r - ((n : ℝ) / D) ^ 2 * phiFunctional Q b| ≤
          ((residueSampleIndices D n r).card : ℝ) * ((C_H : ℝ) + 1) +
            ((n : ℝ) / D) * ((C_H : ℝ) + 1) := by
      intro r hr
      have hrD : r < D := Finset.mem_range.mp hr
      have hinner :
          |S r - ((n : ℝ) / D) * residueRiemannSum D n r G| ≤
            ((residueSampleIndices D n r).card : ℝ) * ((C_H : ℝ) + 1) := by
        have hid :
            S r - ((n : ℝ) / D) * residueRiemannSum D n r G =
              ∑ p ∈ residueSampleIndices D n r,
                (residueRiemannSum D n r (fun y ↦ H ((p : ℝ) / n, y)) -
                  ((n : ℝ) / D) * G ((p : ℝ) / n)) := by
          simp only [S, residueRiemannSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [hid]
        calc
          |∑ p ∈ residueSampleIndices D n r,
              (residueRiemannSum D n r (fun y ↦ H ((p : ℝ) / n, y)) -
                ((n : ℝ) / D) * G ((p : ℝ) / n))|
            ≤ ∑ p ∈ residueSampleIndices D n r,
                |residueRiemannSum D n r (fun y ↦ H ((p : ℝ) / n, y)) -
                  ((n : ℝ) / D) * G ((p : ℝ) / n)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ residueSampleIndices D n r, ((C_H : ℝ) + 1) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hx := div_mem_Icc_of_mem_residueSampleIndices hp
              exact abs_residueRiemannSum_sub_div_mul_integral_le_of_bound hD hn hrD
                (lipschitzOnWith_snd_section hH_lip hx) (fun y hy ↦ hH_bound _ hx y hy)
          _ = ((residueSampleIndices D n r).card : ℝ) * ((C_H : ℝ) + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have houter :
          |((n : ℝ) / D) * residueRiemannSum D n r G - ((n : ℝ) / D) ^ 2 * phiFunctional Q b| ≤
            ((n : ℝ) / D) * ((C_H : ℝ) + 1) := by
        have hnn : 0 ≤ (n : ℝ) / D := by positivity
        rw [show ((n : ℝ) / D) * residueRiemannSum D n r G -
            ((n : ℝ) / D) ^ 2 * phiFunctional Q b =
              ((n : ℝ) / D) * (residueRiemannSum D n r G -
                ((n : ℝ) / D) * ∫ x in (0 : ℝ)..1, G x) by rw [hphi_eq]; ring,
          abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left
          (abs_residueRiemannSum_sub_div_mul_integral_le_of_bound hD hn hrD hG_lip hG_bound) hnn
      have hsplit : S r - ((n : ℝ) / D) ^ 2 * phiFunctional Q b =
          (S r - ((n : ℝ) / D) * residueRiemannSum D n r G) +
            (((n : ℝ) / D) * residueRiemannSum D n r G -
              ((n : ℝ) / D) ^ 2 * phiFunctional Q b) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hinner houter)
    have hsum_target :
        ∑ _r ∈ Finset.range D, ((n : ℝ) / D) ^ 2 * phiFunctional Q b =
          (n : ℝ) ^ 2 / D * phiFunctional Q b := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hD_ne]
    have hsum_card :
        ∑ r ∈ Finset.range D, ((residueSampleIndices D n r).card : ℝ) = n := by
      exact_mod_cast sum_card_residueSampleIndices hD
    have hsum_S :
        |∑ r ∈ Finset.range D, S r - (n : ℝ) ^ 2 / D * phiFunctional Q b| ≤
          2 * ((C_H : ℝ) + 1) * (n : ℝ) := by
      rw [← hsum_target, ← Finset.sum_sub_distrib]
      calc
        |∑ r ∈ Finset.range D, (S r - ((n : ℝ) / D) ^ 2 * phiFunctional Q b)|
          ≤ ∑ r ∈ Finset.range D, |S r - ((n : ℝ) / D) ^ 2 * phiFunctional Q b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range D,
              (((residueSampleIndices D n r).card : ℝ) * ((C_H : ℝ) + 1) +
                ((n : ℝ) / D) * ((C_H : ℝ) + 1)) :=
            Finset.sum_le_sum hS_bound
        _ = 2 * ((C_H : ℝ) + 1) * (n : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_card, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hD_ne]
            ring
    have htotal :
        ((∑ r ∈ Finset.range D, S r) -
            ∑ p ∈ Finset.Icc 1 n, integrandPhi Q b ((p : ℝ) / n) ((p : ℝ) / n)) -
          (n : ℝ) ^ 2 / D * phiFunctional Q b =
            (∑ r ∈ Finset.range D, S r - (n : ℝ) ^ 2 / D * phiFunctional Q b) -
              ∑ p ∈ Finset.Icc 1 n, integrandPhi Q b ((p : ℝ) / n) ((p : ℝ) / n) := by
      ring
    change |((∑ r ∈ Finset.range D, S r) -
        ∑ p ∈ Finset.Icc 1 n, integrandPhi Q b ((p : ℝ) / n) ((p : ℝ) / n)) -
      (n : ℝ) ^ 2 / D * phiFunctional Q b| ≤ _
    rw [htotal]
    have hCH : (C_H : ℝ) = ((k + 1 : ℕ) : ℝ) * (L : ℝ) := by simp [C_H]
    calc
      |(∑ r ∈ Finset.range D, S r - (n : ℝ) ^ 2 / D * phiFunctional Q b) -
          ∑ p ∈ Finset.Icc 1 n, integrandPhi Q b ((p : ℝ) / n) ((p : ℝ) / n)|
        ≤ |∑ r ∈ Finset.range D, S r - (n : ℝ) ^ 2 / D * phiFunctional Q b| +
            |∑ p ∈ Finset.Icc 1 n, integrandPhi Q b ((p : ℝ) / n) ((p : ℝ) / n)| :=
          abs_sub _ _
      _ ≤ 2 * ((C_H : ℝ) + 1) * (n : ℝ) + (n : ℝ) := add_le_add hsum_S hdiag
      _ = (2 * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) + 3) * (n : ℝ) := by rw [hCH]; ring

/-- Quantitative discrete-to-continuous transfer for nonsymmetric patterns (`prop:transfer`). -/
theorem abs_expectedMono_sub_le_of_not_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hns : ¬ Q.IsSymmetric) (n : ℕ) {L : NNReal} {b : ℝ → ℝ}
    (hb_lip : LipschitzOnWith L b (Set.Icc 0 1))
    (hb_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    |expectedMono Q n b hb_range - (n : ℝ) ^ 2 / (Q.lcd : ℝ) * phiFunctional Q b| ≤
      (2 * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) + 3) * (n : ℝ) := by
  rw [expectedMono_of_not_isSymmetric Q hns n b hb_range]
  exact abs_expectedMonoOrdered_sub_le Q n hb_lip hb_range

/-- Quantitative discrete-to-continuous transfer for symmetric patterns (`prop:transfer`). -/
theorem abs_expectedMono_sub_le_of_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hsym : Q.IsSymmetric) (n : ℕ) {L : NNReal} {b : ℝ → ℝ}
    (hb_lip : LipschitzOnWith L b (Set.Icc 0 1))
    (hb_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    |expectedMono Q n b hb_range - (n : ℝ) ^ 2 / (2 * (Q.lcd : ℝ)) * phiFunctional Q b| ≤
      ((2 * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) + 3) / 2) * (n : ℝ) := by
  have hhalf : expectedMono Q n b hb_range - (n : ℝ) ^ 2 / (2 * (Q.lcd : ℝ)) * phiFunctional Q b =
      (expectedMonoOrdered Q n b hb_range - (n : ℝ) ^ 2 / (Q.lcd : ℝ) * phiFunctional Q b) / 2 := by
    rw [expectedMono_of_isSymmetric Q hsym n b hb_range]
    ring
  rw [hhalf, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_expectedMonoOrdered_sub_le Q n hb_lip hb_range]

/-- Asymptotic `IsBigO` discrete-to-continuous transfer for ordered monochromatic constellations
(`eq:transfer-ord`). -/
theorem expectedMonoOrdered_isBigO {k : ℕ} (Q : ConstellationPattern k) {L : NNReal}
    {b : ℝ → ℝ} (hb_lip : LipschitzOnWith L b (Set.Icc 0 1))
    (hb_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    (fun n : ℕ ↦
        expectedMonoOrdered Q n b hb_range - (n : ℝ) ^ 2 / (Q.lcd : ℝ) * phiFunctional Q b)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2 * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) + 3, ?_⟩
  filter_upwards with n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
    abs_expectedMonoOrdered_sub_le Q n hb_lip hb_range

/-- Asymptotic `IsBigO` discrete-to-continuous transfer for nonsymmetric patterns
(`eq:transfer-act-nonsym`). -/
theorem expectedMono_isBigO_of_not_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hns : ¬ Q.IsSymmetric) {L : NNReal} {b : ℝ → ℝ}
    (hb_lip : LipschitzOnWith L b (Set.Icc 0 1))
    (hb_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    (fun n : ℕ ↦
        expectedMono Q n b hb_range - (n : ℝ) ^ 2 / (Q.lcd : ℝ) * phiFunctional Q b)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2 * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) + 3, ?_⟩
  filter_upwards with n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
    abs_expectedMono_sub_le_of_not_isSymmetric Q hns n hb_lip hb_range

/-- Asymptotic `IsBigO` discrete-to-continuous transfer for symmetric patterns
(`eq:transfer-act-sym`). -/
theorem expectedMono_isBigO_of_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hsym : Q.IsSymmetric) {L : NNReal} {b : ℝ → ℝ}
    (hb_lip : LipschitzOnWith L b (Set.Icc 0 1))
    (hb_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) :
    (fun n : ℕ ↦
        expectedMono Q n b hb_range - (n : ℝ) ^ 2 / (2 * (Q.lcd : ℝ)) * phiFunctional Q b)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(2 * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) + 3) / 2, ?_⟩
  filter_upwards with n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
    abs_expectedMono_sub_le_of_isSymmetric Q hsym n hb_lip hb_range

end TransferProposition

/-! ### Quadratic Form `T_2` and Second Variation (`lem:even-expansion`) -/

section SecondVariation

/-- The second-variation quadratic form
`T_2(g) = ∑_{0 ≤ i < j ≤ k} ∫₀¹ ∫₀¹ g(L_i(x, y)) g(L_j(x, y)) dy dx`. -/
@[expose] noncomputable def quadFormT2 {k : ℕ} (Q : ConstellationPattern k) (g : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (affineForm Q i x y) * g (affineForm Q j x y)

theorem quadFormT2_def {k : ℕ} (Q : ConstellationPattern k) (g : ℝ → ℝ) :
    quadFormT2 Q g =
      ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          g (affineForm Q i x y) * g (affineForm Q j x y) := rfl

/-- Degree-2 homogeneity of `quadFormT2` under scalar multiplication. -/
theorem quadFormT2_smul {k : ℕ} (Q : ConstellationPattern k) (c : ℝ) (g : ℝ → ℝ) :
    quadFormT2 Q (fun x ↦ c * g x) = c ^ 2 * quadFormT2 Q g := by
  rw [quadFormT2_def, quadFormT2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : ∀ x y : ℝ,
      (c * g (affineForm Q i x y)) * (c * g (affineForm Q j x y)) =
        c ^ 2 * (g (affineForm Q i x y) * g (affineForm Q j x y)) := fun x y ↦ by ring
  simp_rw [hmul, intervalIntegral.integral_const_mul]

private theorem sum_powersetCard_two_eq_sum_Ioi {m : ℕ} (h : Fin m → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, (∏ i ∈ S, h i) =
      ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, h i * h j := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    have hij : i < j := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij.ne⟩
  · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
    have hij₁ : i₁ < j₁ := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp₁).2
    have hij₂ : i₂ < j₂ := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp₂).2
    have hi₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin m)) := by rw [← heq]; simp
    have hi₂ : i₂ ∈ ({i₁, j₁} : Finset (Fin m)) := by rw [heq]; simp
    have hj₁ : j₁ ∈ ({i₂, j₂} : Finset (Fin m)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hi₂ hj₁
    have hi : i₁ = i₂ := by omega
    subst hi
    have hj : j₁ = j₂ := by omega
    subst hj
    rfl
  · intro S hS
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hlt⟩, rfl⟩
    · refine ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hlt⟩, ?_⟩
      exact Finset.pair_comm b a
  · rintro ⟨i, j⟩ hp
    have hij : i < j := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2
    exact (Finset.prod_pair hij.ne).symm

private theorem abs_double_integral_le_one (F : ℝ → ℝ → ℝ)
    (hF : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |F x y| ≤ 1) :
    |∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y| ≤ 1 := by
  by_cases houter : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, F x y) volume 0 1
  · have hinner_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, |∫ y in (0 : ℝ)..1, F x y| ≤ 1 := fun x hx ↦ by
      by_cases hinner : IntervalIntegrable (fun y ↦ F x y) volume 0 1
      · calc
          |∫ y in (0 : ℝ)..1, F x y| ≤ ∫ y in (0 : ℝ)..1, |F x y| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _y in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one hinner.abs intervalIntegrable_const
              fun y hy ↦ hF x hx y hy
          _ = 1 := by simp
      · rw [intervalIntegral.integral_undef hinner, abs_zero]
        exact zero_le_one
    calc
      |∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y|
        ≤ ∫ x in (0 : ℝ)..1, |∫ y in (0 : ℝ)..1, F x y| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one houter.abs intervalIntegrable_const
            hinner_le
      _ = 1 := by simp
  · rw [intervalIntegral.integral_undef houter, abs_zero]
    exact zero_le_one

/-- Bound `|T_2(g)| ≤ (k + 1).choose 2` whenever `|g(z)| ≤ 1` for all `z ∈ [0, 1]`. -/
theorem abs_quadFormT2_le {k : ℕ} (Q : ConstellationPattern k) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 1) :
    |quadFormT2 Q g| ≤ ((k + 1).choose 2 : ℝ) := by
  rw [quadFormT2_def]
  have hcount :
      ∑ i : Fin (k + 1), ∑ _j ∈ Finset.Ioi i, (1 : ℝ) = ((k + 1).choose 2 : ℝ) := by
    have h := sum_powersetCard_two_eq_sum_Ioi (fun _ : Fin (k + 1) ↦ (1 : ℝ))
    simp only [mul_one, Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact h.symm
  calc
    |∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (affineForm Q i x y) * g (affineForm Q j x y)|
      ≤ ∑ i : Fin (k + 1), |∑ j ∈ Finset.Ioi i,
          ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (affineForm Q i x y) * g (affineForm Q j x y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
          |∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            g (affineForm Q i x y) * g (affineForm Q j x y)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ _j ∈ Finset.Ioi i, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine abs_double_integral_le_one
          (fun x y ↦ g (affineForm Q i x y) * g (affineForm Q j x y)) fun x hx y hy ↦ ?_
        rw [abs_mul]
        exact (mul_le_mul (hg _ (affineForm_mem_Icc Q i hx hy))
          (hg _ (affineForm_mem_Icc Q j hx hy)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = ((k + 1).choose 2 : ℝ) := hcount

/-- Even-subset expansion of `∏ (1 + f i) + ∏ (1 - f i)` over any finite index set. -/
theorem prod_one_add_add_prod_one_sub {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ t, (1 + f i)) + (∏ i ∈ t, (1 - f i)) =
      2 * ∑ S ∈ t.powerset.filter (fun S ↦ Even S.card), ∏ i ∈ S, f i := by
  classical
  have hplus : ∏ i ∈ t, (1 + f i) = ∑ S ∈ t.powerset, ∏ i ∈ S, f i := Finset.prod_one_add t
  have hminus :
      ∏ i ∈ t, (1 - f i) = ∑ S ∈ t.powerset, (-1 : ℝ) ^ S.card * ∏ i ∈ S, f i := by
    have hsub : ∏ i ∈ t, (1 - f i) = ∏ i ∈ t, (1 + (-f i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ sub_eq_add_neg 1 (f i)
    rw [hsub, Finset.prod_one_add t]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_neg]
  rw [hplus, hminus, ← Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not t.powerset (fun S ↦ Even S.card)]
  have heven :
      (∑ S ∈ t.powerset.filter (fun S ↦ Even S.card),
          ((∏ i ∈ S, f i) + (-1 : ℝ) ^ S.card * ∏ i ∈ S, f i)) =
        2 * ∑ S ∈ t.powerset.filter (fun S ↦ Even S.card), ∏ i ∈ S, f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hEv : Even S.card := (Finset.mem_filter.mp hS).2
    rw [hEv.neg_one_pow, one_mul, two_mul]
  have hodd :
      (∑ S ∈ t.powerset.filter (fun S ↦ ¬ Even S.card),
          ((∏ i ∈ S, f i) + (-1 : ℝ) ^ S.card * ∏ i ∈ S, f i)) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hOd : Odd S.card := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2
    rw [hOd.neg_one_pow, neg_one_mul, add_neg_cancel]
  rw [heven, hodd, add_zero]

private lemma integrandPhi_smul_eq {k : ℕ} (Q : ConstellationPattern k) (g : ℝ → ℝ)
    (lam x y : ℝ) :
    integrandPhi Q (fun z ↦ lam * g z) x y =
      1 / (2 : ℝ) ^ k +
        (1 / (2 : ℝ) ^ k) * lam ^ 2 *
          (∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
            g (affineForm Q i x y) * g (affineForm Q j x y)) +
        (1 / (2 : ℝ) ^ k) *
          ∑ S ∈ (Finset.univ : Finset (Fin (k + 1))).powerset.filter
              (fun S ↦ Even S.card ∧ 4 ≤ S.card),
            lam ^ S.card * ∏ i ∈ S, g (affineForm Q i x y) := by
  let U : Finset (Fin (k + 1)) := Finset.univ
  let evenAll := U.powerset.filter (fun S ↦ Even S.card)
  let rem := U.powerset.filter (fun S ↦ Even S.card ∧ 4 ≤ S.card)
  let pairSum := ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
    g (affineForm Q i x y) * g (affineForm Q j x y)
  have hhalf1 :
      ∏ i : Fin (k + 1), (1 + lam * g (affineForm Q i x y)) / 2 =
        (1 / (2 : ℝ) ^ (k + 1)) * ∏ i : Fin (k + 1), (1 + lam * g (affineForm Q i x y)) := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      inv_pow]
    ring
  have hhalf2 :
      ∏ i : Fin (k + 1), (1 - lam * g (affineForm Q i x y)) / 2 =
        (1 / (2 : ℝ) ^ (k + 1)) * ∏ i : Fin (k + 1), (1 - lam * g (affineForm Q i x y)) := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      inv_pow]
    ring
  rw [integrandPhi_def, hhalf1, hhalf2, ← mul_add, prod_one_add_add_prod_one_sub]
  have hpref : (1 / (2 : ℝ) ^ (k + 1)) * (2 : ℝ) = 1 / (2 : ℝ) ^ k := by
    rw [pow_succ]
    ring
  rw [← mul_assoc, hpref]
  have hprod_smul : ∀ S : Finset (Fin (k + 1)),
      (∏ i ∈ S, lam * g (affineForm Q i x y)) = lam ^ S.card * ∏ i ∈ S, g (affineForm Q i x y) :=
    fun S ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hsplit_zero :
      (∑ S ∈ evenAll, ∏ i ∈ S, lam * g (affineForm Q i x y)) =
        1 + ∑ S ∈ evenAll.filter (fun S ↦ S.card ≠ 0),
          lam ^ S.card * ∏ i ∈ S, g (affineForm Q i x y) := by
    rw [← Finset.sum_filter_add_sum_filter_not evenAll (fun S ↦ S.card = 0)]
    congr 1
    · have hzero_filt : evenAll.filter (fun S ↦ S.card = 0) = {∅} := by
        ext S
        simp only [evenAll, U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          true_and, Finset.card_eq_zero, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro rfl; simp⟩
      rw [hzero_filt, Finset.sum_singleton, Finset.prod_empty]
    · exact Finset.sum_congr rfl fun S _ ↦ hprod_smul S
  have hsplit_two :
      (∑ S ∈ evenAll.filter (fun S ↦ S.card ≠ 0),
          lam ^ S.card * ∏ i ∈ S, g (affineForm Q i x y)) =
        lam ^ 2 * pairSum +
          ∑ S ∈ rem, lam ^ S.card * ∏ i ∈ S, g (affineForm Q i x y) := by
    rw [← Finset.sum_filter_add_sum_filter_not (evenAll.filter (fun S ↦ S.card ≠ 0))
      (fun S ↦ S.card = 2)]
    congr 1
    · have htwo_filt : (evenAll.filter (fun S ↦ S.card ≠ 0)).filter (fun S ↦ S.card = 2) =
          U.powersetCard 2 := by
        ext S
        simp only [evenAll, U, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        constructor
        · rintro ⟨⟨_, hc⟩, hc2⟩; exact hc2
        · intro hc2
          refine ⟨⟨?_, by omega⟩, hc2⟩
          rw [hc2]
          exact even_iff_two_dvd.mpr dvd_rfl
      rw [htwo_filt]
      have hterm2 : ∀ S ∈ U.powersetCard 2,
          lam ^ S.card * ∏ i ∈ S, g (affineForm Q i x y) =
            lam ^ 2 * ∏ i ∈ S, g (affineForm Q i x y) := fun S hS ↦ by
        rw [(Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum,
        sum_powersetCard_two_eq_sum_Ioi (fun i ↦ g (affineForm Q i x y))]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext S
      simp only [evenAll, rem, U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
      constructor
      · rintro ⟨⟨hEv, hne0⟩, hne2⟩
        refine ⟨hEv, ?_⟩
        obtain ⟨r, hr⟩ := hEv
        omega
      · rintro ⟨hEv, hge4⟩
        exact ⟨⟨hEv, by omega⟩, by omega⟩
  rw [hsplit_zero, hsplit_two]
  ring

private theorem card_evenSubsets_fin_succ (k : ℕ) :
    ((Finset.univ : Finset (Fin (k + 1))).powerset.filter (fun S ↦ Even S.card)).card = 2 ^ k := by
  let U : Finset (Fin (k + 1)) := Finset.univ
  let evenS := U.powerset.filter (fun S ↦ Even S.card)
  let oddS := U.powerset.filter (fun S ↦ ¬ Even S.card)
  let flip : Finset (Fin (k + 1)) → Finset (Fin (k + 1)) :=
    fun S ↦ if 0 ∈ S then S.erase 0 else insert 0 S
  have hflip : ∀ S, flip (flip S) = S := fun S ↦ by
    dsimp [flip]
    split_ifs with h0 h1 h2
    · exact absurd h1 (Finset.notMem_erase 0 S)
    · exact Finset.insert_erase h0
    · exact Finset.erase_insert h0
    · exact absurd (Finset.mem_insert_self 0 S) h2
  have hparity : ∀ S, Even (flip S).card ↔ ¬ Even S.card := fun S ↦ by
    dsimp [flip]
    split_ifs with h0
    · rw [← Finset.card_erase_add_one h0, Nat.even_add_one, not_not]
    · rw [Finset.card_insert_of_notMem h0, Nat.even_add_one]
  have hcard_eq : evenS.card = oddS.card :=
    Finset.card_bij (fun S _ ↦ flip S)
      (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        fun hEv' ↦ (hparity S).mp hEv' (Finset.mem_filter.mp hS).2⟩)
      (fun S₁ _ S₂ _ h ↦ by
        calc S₁ = flip (flip S₁) := (hflip S₁).symm
          _ = flip (flip S₂) := congrArg flip h
          _ = S₂ := hflip S₂)
      (fun T hT ↦ ⟨flip T, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          (hparity T).mpr (Finset.mem_filter.mp hT).2⟩, hflip T⟩)
  have hunion : evenS.card + oddS.card = 2 ^ (k + 1) := by
    have hdisj : Disjoint evenS oddS := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hu : evenS ∪ oddS = U.powerset := by
      ext S; simp only [evenS, oddS, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_powerset, Finset.card_univ,
      Fintype.card_fin]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  change evenS.card + oddS.card = 2 ^ (k + 1) at hunion
  rw [← hcard_eq, hpow] at hunion
  change evenS.card = 2 ^ k
  omega

private theorem intervalIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume 0 1 := by
  have heq : (∑ i ∈ s, f i) = fun x ↦ ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_apply x s f
  rw [← heq]
  exact IntervalIntegrable.sum s h

private theorem intervalIntegrable_Icc_of_measurable_bounded {F : ℝ × ℝ → ℝ}
    (hF_meas : Measurable F) {M : ℝ} (_hM : 0 ≤ M)
    (hF_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |F (x, y)| ≤ M) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun y ↦ F (x, y)) volume 0 1) ∧
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y)) volume 0 1 := by
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun y ↦ F (x, y)) volume 0 1 := by
    intro x hx
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have hm : AEStronglyMeasurable (fun y ↦ F (x, y)) (volume.restrict (Set.Icc 0 1)) :=
      (hF_meas.comp measurable_prodMk_left).aestronglyMeasurable
    have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Set.Icc 0 1) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hconst.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simpa [Real.norm_eq_abs] using hF_bound x hx y hy
  refine ⟨hinner, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  have houter_eq : (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y)) =
      fun x ↦ ∫ y, F (x, y) ∂(volume.restrict (Set.Ioc 0 1)) := by
    funext x
    exact intervalIntegral.integral_of_le zero_le_one
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hsm : StronglyMeasurable (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y)) := by
    rw [houter_eq]
    exact hF_meas.stronglyMeasurable.integral_prod_right'
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Set.Icc 0 1) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine hconst.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hi : IntervalIntegrable (fun y ↦ F (x, y)) volume 0 1 := hinner x hx
  have hbd : |∫ y in (0 : ℝ)..1, F (x, y)| ≤ M := by
    calc
      |∫ y in (0 : ℝ)..1, F (x, y)| ≤ ∫ y in (0 : ℝ)..1, |F (x, y)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _y in (0 : ℝ)..1, M :=
        intervalIntegral.integral_mono_on zero_le_one hi.abs intervalIntegrable_const
          fun y hy ↦ hF_bound x hx y hy
      _ = M := by simp
  simpa [Real.norm_eq_abs] using hbd

/-- Exact finite-sum expansion of `Φ_Q(λ g)` separating degrees `0`, `2`, and even degrees `≥ 4`.
-/
theorem phiFunctional_smul_eq {k : ℕ} (Q : ConstellationPattern k) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 1) (lam : ℝ) :
    phiFunctional Q (fun x ↦ lam * g x) =
      1 / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * lam ^ 2 * quadFormT2 Q g +
        (1 / (2 : ℝ) ^ k) *
          ∑ S ∈ (Finset.univ : Finset (Fin (k + 1))).powerset.filter
              (fun S ↦ Even S.card ∧ 4 ≤ S.card),
            lam ^ S.card *
              ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∏ i ∈ S, g (affineForm Q i x y) := by
  let rem := (Finset.univ : Finset (Fin (k + 1))).powerset.filter
    (fun S ↦ Even S.card ∧ 4 ≤ S.card)
  let termS : Finset (Fin (k + 1)) → ℝ → ℝ → ℝ :=
    fun S x y ↦ ∏ i ∈ S, g (affineForm Q i x y)
  have hS_int : ∀ S : Finset (Fin (k + 1)),
      (∀ x ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun y ↦ termS S x y) volume 0 1) ∧
        IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, termS S x y) volume 0 1 := by
    intro S
    refine intervalIntegrable_Icc_of_measurable_bounded
      (F := fun p : ℝ × ℝ ↦ termS S p.1 p.2) ?_ zero_le_one ?_
    · refine Finset.measurable_prod S fun i _ ↦ ?_
      exact hg_meas.comp (measurable_affineForm Q i)
    · intro x hx y hy
      exact abs_finset_prod_le_one S (fun i _ _ _ ↦ hg_bound _ (affineForm_mem_Icc Q i hx hy))
        (Set.mem_univ (0 : ℝ))
  have hpair_int : ∀ i : Fin (k + 1), ∀ j : Fin (k + 1),
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
          IntervalIntegrable (fun y ↦ g (affineForm Q i x y) * g (affineForm Q j x y))
            volume 0 1) ∧
        IntervalIntegrable
          (fun x ↦ ∫ y in (0 : ℝ)..1, g (affineForm Q i x y) * g (affineForm Q j x y))
          volume 0 1 := by
    intro i j
    refine intervalIntegrable_Icc_of_measurable_bounded
      (F := fun p : ℝ × ℝ ↦ g (affineForm Q i p.1 p.2) * g (affineForm Q j p.1 p.2))
      ?_ zero_le_one ?_
    · exact (hg_meas.comp (measurable_affineForm Q i)).mul
        (hg_meas.comp (measurable_affineForm Q j))
    · intro x hx y hy
      rw [abs_mul]
      exact (mul_le_mul (hg_bound _ (affineForm_mem_Icc Q i hx hy))
        (hg_bound _ (affineForm_mem_Icc Q j hx hy)) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
  have hinner_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, integrandPhi Q (fun z ↦ lam * g z) x y) =
        1 / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * lam ^ 2 *
            (∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
              ∫ y in (0 : ℝ)..1, g (affineForm Q i x y) * g (affineForm Q j x y)) +
          (1 / (2 : ℝ) ^ k) *
            ∑ S ∈ rem, lam ^ S.card * ∫ y in (0 : ℝ)..1, termS S x y := by
    intro x hx
    simp_rw [integrandPhi_smul_eq Q g lam x]
    have hint_pair_sum :
        IntervalIntegrable
          (fun y ↦ ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
            g (affineForm Q i x y) * g (affineForm Q j x y)) volume 0 1 :=
      intervalIntegrable_finsetSum Finset.univ fun i _ ↦
        intervalIntegrable_finsetSum (Finset.Ioi i) fun j _ ↦ (hpair_int i j).1 x hx
    have hint_rem_sum :
        IntervalIntegrable (fun y ↦ ∑ S ∈ rem, lam ^ S.card * termS S x y) volume 0 1 :=
      intervalIntegrable_finsetSum rem fun S _ ↦ ((hS_int S).1 x hx).const_mul _
    rw [intervalIntegral.integral_add
        (intervalIntegrable_const.add (hint_pair_sum.const_mul _))
        (hint_rem_sum.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hint_pair_sum.const_mul _)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      intervalIntegral.integral_const_mul]
    have h1 :
        (∫ y in (0 : ℝ)..1,
            ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
              g (affineForm Q i x y) * g (affineForm Q j x y)) =
          ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
            ∫ y in (0 : ℝ)..1, g (affineForm Q i x y) * g (affineForm Q j x y) := by
      rw [intervalIntegral.integral_finsetSum (fun i _ ↦
        intervalIntegrable_finsetSum (Finset.Ioi i) fun j _ ↦ (hpair_int i j).1 x hx)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hpair_int i j).1 x hx)]
    have h2 :
        (∫ y in (0 : ℝ)..1, ∑ S ∈ rem, lam ^ S.card * termS S x y) =
          ∑ S ∈ rem, lam ^ S.card * ∫ y in (0 : ℝ)..1, termS S x y := by
      rw [intervalIntegral.integral_finsetSum (fun S _ ↦ ((hS_int S).1 x hx).const_mul _)]
      refine Finset.sum_congr rfl fun S _ ↦ intervalIntegral.integral_const_mul _ _
    rw [h1, h2]
  rw [phiFunctional_def]
  have hcongr :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, integrandPhi Q (fun z ↦ lam * g z) x y) =
        ∫ x in (0 : ℝ)..1,
          (1 / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * lam ^ 2 *
              (∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
                ∫ y in (0 : ℝ)..1, g (affineForm Q i x y) * g (affineForm Q j x y)) +
            (1 / (2 : ℝ) ^ k) *
              ∑ S ∈ rem, lam ^ S.card * ∫ y in (0 : ℝ)..1, termS S x y) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact hinner_eq x hx
  rw [hcongr]
  have hint_outer_pair :
      IntervalIntegrable
        (fun x ↦ ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
          ∫ y in (0 : ℝ)..1, g (affineForm Q i x y) * g (affineForm Q j x y)) volume 0 1 :=
    intervalIntegrable_finsetSum Finset.univ fun i _ ↦
      intervalIntegrable_finsetSum (Finset.Ioi i) fun j _ ↦ (hpair_int i j).2
  have hint_outer_rem :
      IntervalIntegrable
        (fun x ↦ ∑ S ∈ rem, lam ^ S.card * ∫ y in (0 : ℝ)..1, termS S x y) volume 0 1 :=
    intervalIntegrable_finsetSum rem fun S _ ↦ ((hS_int S).2).const_mul _
  rw [intervalIntegral.integral_add
      (intervalIntegrable_const.add (hint_outer_pair.const_mul _))
      (hint_outer_rem.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hint_outer_pair.const_mul _)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    intervalIntegral.integral_const_mul]
  have h1 :
      (∫ x in (0 : ℝ)..1,
          ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
            ∫ y in (0 : ℝ)..1, g (affineForm Q i x y) * g (affineForm Q j x y)) =
        quadFormT2 Q g := by
    rw [intervalIntegral.integral_finsetSum (fun i _ ↦
      intervalIntegrable_finsetSum (Finset.Ioi i) fun j _ ↦ (hpair_int i j).2),
      quadFormT2_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hpair_int i j).2)]
  have h2 :
      (∫ x in (0 : ℝ)..1, ∑ S ∈ rem, lam ^ S.card * ∫ y in (0 : ℝ)..1, termS S x y) =
        ∑ S ∈ rem, lam ^ S.card * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, termS S x y := by
    rw [intervalIntegral.integral_finsetSum (fun S _ ↦ ((hS_int S).2).const_mul _)]
    refine Finset.sum_congr rfl fun S _ ↦ intervalIntegral.integral_const_mul _ _
  rw [h1, h2]

/-- Quantitative second-variation expansion (`lem:even-expansion`): for any measurable
`g : [0, 1] → [-1, 1]` and `|λ| ≤ 1`,
`|Φ_Q(λ g) - (2⁻ᵏ + 2⁻ᵏ λ² T_2(g))| ≤ λ⁴`. -/
theorem abs_phiFunctional_smul_sub_le {k : ℕ} (Q : ConstellationPattern k) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 1)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    |phiFunctional Q (fun x ↦ lam * g x) -
        (1 / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * lam ^ 2 * quadFormT2 Q g)| ≤
      lam ^ 4 := by
  let U : Finset (Fin (k + 1)) := Finset.univ
  let rem := U.powerset.filter (fun S ↦ Even S.card ∧ 4 ≤ S.card)
  rw [phiFunctional_smul_eq Q hg_meas hg_bound lam, add_sub_cancel_left]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr h2k_pos)]
  have hterm : ∀ S ∈ rem,
      |lam ^ S.card * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          ∏ i ∈ S, g (affineForm Q i x y)| ≤ lam ^ 4 := by
    intro S hS
    have h4 : 4 ≤ S.card := (Finset.mem_filter.mp hS).2.2
    have hpow : |lam ^ S.card| ≤ lam ^ 4 := by
      rw [abs_pow]
      calc
        |lam| ^ S.card ≤ |lam| ^ 4 := pow_le_pow_of_le_one (abs_nonneg lam) hlam h4
        _ = lam ^ 4 := by
            have h4even : Even 4 := by decide
            rw [← abs_pow, abs_of_nonneg (h4even.pow_nonneg lam)]
    have hint : |∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∏ i ∈ S, g (affineForm Q i x y)| ≤ 1 :=
      abs_double_integral_le_one (fun x y ↦ ∏ i ∈ S, g (affineForm Q i x y)) fun x hx y hy ↦
        abs_finset_prod_le_one S (fun i _ _ _ ↦ hg_bound _ (affineForm_mem_Icc Q i hx hy))
          (Set.mem_univ (0 : ℝ))
    rw [abs_mul]
    calc
      |lam ^ S.card| *
          |∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∏ i ∈ S, g (affineForm Q i x y)|
        ≤ lam ^ 4 * 1 := mul_le_mul hpow hint (abs_nonneg _) (by positivity)
      _ = lam ^ 4 := mul_one _
  have hcard_le : rem.card ≤ 2 ^ k := by
    calc
      rem.card ≤ (U.powerset.filter (fun S ↦ Even S.card)).card :=
        Finset.card_le_card fun S hS ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.1⟩
      _ = 2 ^ k := card_evenSubsets_fin_succ k
  have hcard_real : (rem.card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hcard_le
  calc
    (1 / (2 : ℝ) ^ k) *
        |∑ S ∈ rem, lam ^ S.card *
          ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∏ i ∈ S, g (affineForm Q i x y)|
      ≤ (1 / (2 : ℝ) ^ k) *
          ∑ S ∈ rem, |lam ^ S.card *
            ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∏ i ∈ S, g (affineForm Q i x y)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ k) * ∑ _S ∈ rem, lam ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = ((rem.card : ℝ) / (2 : ℝ) ^ k) * lam ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 1 * lam ^ 4 := by
        refine mul_le_mul_of_nonneg_right ((div_le_one h2k_pos).mpr hcard_real) (by positivity)
    _ = lam ^ 4 := one_mul _

/-- Uniform `IsBigO` second-variation expansion on `Set.Icc (-1 : ℝ) 1` (`|λ| ≤ 1`). -/
theorem phiFunctional_smul_isBigO_Icc {k : ℕ} (Q : ConstellationPattern k) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 1) :
    (fun lam : ℝ ↦
        phiFunctional Q (fun x ↦ lam * g x) -
          (1 / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * lam ^ 2 * quadFormT2 Q g))
      =O[Filter.principal (Set.Icc (-1 : ℝ) 1)] (fun lam : ℝ ↦ lam ^ 4) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  rw [Filter.eventually_principal]
  intro lam hlam
  have h4 : 0 ≤ lam ^ 4 := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg h4, one_mul] using
    abs_phiFunctional_smul_sub_le Q hg_meas hg_bound (abs_le.mpr hlam)

/-- Asymptotic `IsBigO` second-variation expansion as `λ → 0` within `[-1, 1]`
(`lem:even-expansion`, `eq:Phi-expansion`). -/
theorem phiFunctional_smul_isBigO {k : ℕ} (Q : ConstellationPattern k) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 1) :
    (fun lam : ℝ ↦
        phiFunctional Q (fun x ↦ lam * g x) -
          (1 / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * lam ^ 2 * quadFormT2 Q g))
      =O[nhdsWithin 0 (Set.Icc (-1 : ℝ) 1)] (fun lam : ℝ ↦ lam ^ 4) :=
  (phiFunctional_smul_isBigO_Icc Q hg_meas hg_bound).mono inf_le_right

end SecondVariation

end Papers.arxiv_2604_02115
