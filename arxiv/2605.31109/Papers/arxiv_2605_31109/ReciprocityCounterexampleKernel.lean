module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2; prev. v1),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.SingleReflection
public import Papers.arxiv_2605_31109.Witnesses
public import Papers.arxiv_2605_31109.CounterexamplesCompositionKernel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-!
# Counterexample Local Kernel for Multi-Reflection Reciprocity (`n ≥ 2`)

Constructs the uniformly bounded, impermeable, normalized, pointwise-reciprocal local kernel
`recKernelImp` (and its all-velocity extension `recKernel`) with respect to the canonical
Maxwell-Boltzmann equilibrium `maxwellBoltzmann 100 1 1` and `arctanShadowingSystem c hc`,
via a symmetric self-loop pairing across four disjoint open velocity boxes `boxU1 ↔ boxC1` and
`boxU2 ↔ boxC2`.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 1924–2340):
  `\label{lemma:reciprocity_multi_refl}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set KineticTransport
open scoped Topology InnerProductSpace

noncomputable section

/-! ### 1. Maxwell-Boltzmann equilibrium weight and integrability bounds -/

/-- Canonical Maxwell-Boltzmann velocity weight `f₀(v)` at `T = 100, μ = 1, R = 1`. -/
def recEqWeight (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  maxwellBoltzmann 100 1 1 v

theorem recEqWeight_def (v : EuclideanSpace ℝ (Fin 3)) :
    recEqWeight v = maxwellBoltzmann 100 1 1 v := by
  rw [recEqWeight]

theorem recEqWeight_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < recEqWeight v :=
  maxwellBoltzmann_pos (by norm_num) one_pos one_pos v

@[simp] theorem recEqWeight_neg (v : EuclideanSpace ℝ (Fin 3)) :
    recEqWeight (-v) = recEqWeight v :=
  maxwellBoltzmann_neg 100 1 1 v

@[simp] theorem recEqWeight_map_isometry
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    recEqWeight (e v) = recEqWeight v :=
  maxwellBoltzmann_map_isometry 100 1 1 e v

private def recMBCoeff : ℝ := (1 / (2 * Real.pi * 1 * 100)) ^ ((3 : ℝ) / 2)

private theorem recMBCoeff_pos : 0 < recMBCoeff := by
  rw [recMBCoeff]; positivity

private theorem recEqWeight_eq_mul_exp (v : EuclideanSpace ℝ (Fin 3)) :
    recEqWeight v = recMBCoeff * Real.exp (-‖v‖ ^ 2 / 200) := by
  rw [recEqWeight_def, maxwellBoltzmann_def, recMBCoeff]
  congr 2; ring

theorem measurable_recEqWeight : Measurable recEqWeight := by
  have heq : recEqWeight = fun v ↦ recMBCoeff * Real.exp (-‖v‖ ^ 2 / 200) :=
    funext recEqWeight_eq_mul_exp
  rw [heq]
  exact (continuous_const.mul (Real.continuous_exp.comp
    (((continuous_norm.pow 2).neg).div_const 200))).measurable

private theorem recEqWeight_lower_of_norm_sq_le {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ ^ 2 ≤ 27) : (4 / 5 : ℝ) * recMBCoeff ≤ recEqWeight v := by
  rw [recEqWeight_eq_mul_exp]
  have hexp_ge : 4 / 5 ≤ Real.exp (-‖v‖ ^ 2 / 200) := by
    have h1 : (173 / 200 : ℝ) ≤ -‖v‖ ^ 2 / 200 + 1 := by linarith
    exact le_trans (by norm_num) (h1.trans (Real.add_one_le_exp _))
  nlinarith [recMBCoeff_pos]

private theorem abs_coord2_mul_exp_le_ten (v : EuclideanSpace ℝ (Fin 3)) :
    |v 2| * Real.exp (-‖v‖ ^ 2 / 200) ≤ 10 := by
  have hv_le : |v 2| ≤ 10 * Real.exp (v 2 ^ 2 / 400) := by
    have hq : |v 2| ≤ 10 * (1 + v 2 ^ 2 / 400) := by
      have hsq : 0 ≤ (|v 2| - 20) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (v 2)]
    exact hq.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (v 2 ^ 2 / 400)])
      (by norm_num))
  have hnorm_ge : v 2 ^ 2 / 400 ≤ ‖v‖ ^ 2 / 200 := by
    have hv2 : v 2 ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : |v 2| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v 2
      exact (sq_abs (v 2)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h1 2)
    nlinarith
  calc |v 2| * Real.exp (-‖v‖ ^ 2 / 200)
      ≤ 10 * Real.exp (v 2 ^ 2 / 400) * Real.exp (-‖v‖ ^ 2 / 200) :=
        mul_le_mul_of_nonneg_right hv_le (Real.exp_pos _).le
    _ ≤ 10 * Real.exp (‖v‖ ^ 2 / 200) * Real.exp (-‖v‖ ^ 2 / 200) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (Real.exp_pos _).le
        exact Real.exp_le_exp.mpr hnorm_ge
    _ = 10 := by
        rw [mul_assoc, ← Real.exp_add, show ‖v‖ ^ 2 / 200 + -‖v‖ ^ 2 / 200 = 0 by ring,
          Real.exp_zero, mul_one]

private theorem integrable_abs_coord2_mul_recEqWeight :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v 2| * recEqWeight v) := by
  let b : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    (10 * recMBCoeff) * (Real.exp (-(1 / 200 : ℝ) * v 0 ^ 2) *
      Real.exp (-(1 / 200 : ℝ) * v 1 ^ 2) * Real.exp (-(1 / 400 : ℝ) * v 2 ^ 2))
  have hb : Integrable b :=
    ((integral_euclid_sep (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 200))
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 200))
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 400))).1).const_mul _
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v 2| * recEqWeight v) :=
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)).measurable.mul
      measurable_recEqWeight
  refine hb.mono' hm.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (recEqWeight_pos v).le),
    recEqWeight_eq_mul_exp]
  have hnorm_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hexp_split : Real.exp (-‖v‖ ^ 2 / 200) =
      Real.exp (-(1 / 200 : ℝ) * v 0 ^ 2) * Real.exp (-(1 / 200 : ℝ) * v 1 ^ 2) *
        Real.exp (-(1 / 200 : ℝ) * v 2 ^ 2) := by
    rw [hnorm_sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hz : |v 2| ≤ 10 * Real.exp ((1 / 400 : ℝ) * v 2 ^ 2) := by
    have hq : |v 2| ≤ 10 * (1 + (1 / 400 : ℝ) * v 2 ^ 2) := by
      have hsq : 0 ≤ (|v 2| - 20) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (v 2)]
    exact hq.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp ((1 / 400 : ℝ) * v 2 ^ 2)]) (by norm_num))
  have hexp2 : |v 2| * Real.exp (-(1 / 200 : ℝ) * v 2 ^ 2) ≤
      10 * Real.exp (-(1 / 400 : ℝ) * v 2 ^ 2) := by
    calc |v 2| * Real.exp (-(1 / 200 : ℝ) * v 2 ^ 2)
        ≤ 10 * Real.exp ((1 / 400 : ℝ) * v 2 ^ 2) * Real.exp (-(1 / 200 : ℝ) * v 2 ^ 2) :=
          mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      _ = 10 * Real.exp (-(1 / 400 : ℝ) * v 2 ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hexp_split]
  have hmul : 0 ≤ recMBCoeff * Real.exp (-(1 / 200 : ℝ) * v 0 ^ 2) *
      Real.exp (-(1 / 200 : ℝ) * v 1 ^ 2) := by positivity [recMBCoeff_pos]
  calc |v 2| * (recMBCoeff * (Real.exp (-(1 / 200 : ℝ) * v 0 ^ 2) *
          Real.exp (-(1 / 200 : ℝ) * v 1 ^ 2) * Real.exp (-(1 / 200 : ℝ) * v 2 ^ 2)))
      = recMBCoeff * Real.exp (-(1 / 200 : ℝ) * v 0 ^ 2) *
          Real.exp (-(1 / 200 : ℝ) * v 1 ^ 2) *
          (|v 2| * Real.exp (-(1 / 200 : ℝ) * v 2 ^ 2)) := by ring
    _ ≤ recMBCoeff * Real.exp (-(1 / 200 : ℝ) * v 0 ^ 2) *
          Real.exp (-(1 / 200 : ℝ) * v 1 ^ 2) *
          (10 * Real.exp (-(1 / 400 : ℝ) * v 2 ^ 2)) := mul_le_mul_of_nonneg_left hexp2 hmul
    _ = b v := by dsimp only [b]; ring

/-! ### 2. Disjoint open velocity boxes and weighted flux integrals -/

/-- Open box around `( -21/29, 0, 20/29 )` (`-(tf n (-stdE2))` for `n ∈ collarSet`). -/
def boxU1 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ∈ Set.Ioo (-(21 / 29 : ℝ) - 1 / 20) (-(21 / 29 : ℝ) + 1 / 20) ∧
    v 1 ∈ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20) ∧
    v 2 ∈ Set.Ioo ((20 / 29 : ℝ) - 1 / 20) ((20 / 29 : ℝ) + 1 / 20)}

/-- Open box around `(0, 0, 9/2)` containing `tf n_a ((9/2) • n_a)`. -/
def boxC1 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧ v 1 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧
    v 2 ∈ Set.Ioo (17 / 4 : ℝ) (19 / 4)}

/-- Open box around `(3780/841, 0, 369/1682)` containing `-tf n_b ((9/2) • n_a)`. -/
def boxU2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ∈ Set.Ioo (4 : ℝ) 5 ∧ v 1 ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
    v 2 ∈ Set.Ioo (0 : ℝ) 1}

/-- Open box around `(-147/116, 0, 140/116)` (`tf n ((7/4) • stdE2)` for `n ∈ collarSet`). -/
def boxC2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ∈ Set.Ioo (-(147 / 116 : ℝ) - 1 / 20) (-(147 / 116 : ℝ) + 1 / 20) ∧
    v 1 ∈ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20) ∧
    v 2 ∈ Set.Ioo ((140 / 116 : ℝ) - 1 / 20) ((140 / 116 : ℝ) + 1 / 20)}

theorem mem_boxU1_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ boxU1 ↔ v 0 ∈ Set.Ioo (-(21 / 29 : ℝ) - 1 / 20) (-(21 / 29 : ℝ) + 1 / 20) ∧
      v 1 ∈ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20) ∧
      v 2 ∈ Set.Ioo ((20 / 29 : ℝ) - 1 / 20) ((20 / 29 : ℝ) + 1 / 20) := by
  rw [boxU1]; rfl

theorem mem_boxC1_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ boxC1 ↔ v 0 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧ v 1 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧
      v 2 ∈ Set.Ioo (17 / 4 : ℝ) (19 / 4) := by
  rw [boxC1]; rfl

theorem mem_boxU2_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ boxU2 ↔ v 0 ∈ Set.Ioo (4 : ℝ) 5 ∧ v 1 ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
      v 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [boxU2]; rfl

theorem mem_boxC2_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ boxC2 ↔ v 0 ∈ Set.Ioo (-(147 / 116 : ℝ) - 1 / 20) (-(147 / 116 : ℝ) + 1 / 20) ∧
      v 1 ∈ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20) ∧
      v 2 ∈ Set.Ioo ((140 / 116 : ℝ) - 1 / 20) ((140 / 116 : ℝ) + 1 / 20) := by
  rw [boxC2]; rfl

private theorem isOpen_box3 {a0 b0 a1 b1 a2 b2 : ℝ} :
    IsOpen {v : EuclideanSpace ℝ (Fin 3) |
      v 0 ∈ Set.Ioo a0 b0 ∧ v 1 ∈ Set.Ioo a1 b1 ∧ v 2 ∈ Set.Ioo a2 b2} := by
  have heq : {v : EuclideanSpace ℝ (Fin 3) |
        v 0 ∈ Set.Ioo a0 b0 ∧ v 1 ∈ Set.Ioo a1 b1 ∧ v 2 ∈ Set.Ioo a2 b2} =
      (((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ⁻¹' Set.Ioo a0 b0) ∩
        ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ⁻¹' Set.Ioo a1 b1) ∩
        ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ⁻¹' Set.Ioo a2 b2)) := by
    ext v; simp [and_assoc]
  rw [heq]
  exact ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1))).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))

theorem isOpen_boxU1 : IsOpen boxU1 := by rw [boxU1]; exact isOpen_box3
theorem isOpen_boxC1 : IsOpen boxC1 := by rw [boxC1]; exact isOpen_box3
theorem isOpen_boxU2 : IsOpen boxU2 := by rw [boxU2]; exact isOpen_box3
theorem isOpen_boxC2 : IsOpen boxC2 := by rw [boxC2]; exact isOpen_box3

private theorem boxU1_disjoint_boxC1 : Disjoint boxU1 boxC1 :=
  Set.disjoint_iff_forall_ne.mpr fun u hu v hv h ↦ by
    rw [← h] at hv; linarith [hu.2.2.2, hv.2.2.1]

private theorem boxU1_disjoint_boxU2 : Disjoint boxU1 boxU2 :=
  Set.disjoint_iff_forall_ne.mpr fun u hu v hv h ↦ by
    rw [← h] at hv; linarith [hu.1.2, hv.1.1]

private theorem boxU1_disjoint_boxC2 : Disjoint boxU1 boxC2 :=
  Set.disjoint_iff_forall_ne.mpr fun u hu v hv h ↦ by
    rw [← h] at hv; linarith [hu.2.2.2, hv.2.2.1]

private theorem boxC1_disjoint_boxU2 : Disjoint boxC1 boxU2 :=
  Set.disjoint_iff_forall_ne.mpr fun u hu v hv h ↦ by
    rw [← h] at hv; linarith [hu.1.2, hv.1.1]

private theorem boxC1_disjoint_boxC2 : Disjoint boxC1 boxC2 :=
  Set.disjoint_iff_forall_ne.mpr fun u hu v hv h ↦ by
    rw [← h] at hv; linarith [hu.1.1, hv.1.2]

private theorem boxU2_disjoint_boxC2 : Disjoint boxU2 boxC2 :=
  Set.disjoint_iff_forall_ne.mpr fun u hu v hv h ↦ by
    rw [← h] at hv; linarith [hu.1.1, hv.1.2]

private def boxRemPosR : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | 0 < v 2} \ (boxU1 ∪ boxC1 ∪ boxU2 ∪ boxC2)

private theorem measurableSet_boxRemPosR : MeasurableSet boxRemPosR :=
  (measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable).diff
    (((isOpen_boxU1.measurableSet.union isOpen_boxC1.measurableSet).union
      isOpen_boxU2.measurableSet).union isOpen_boxC2.measurableSet)

private theorem boxU1_pos_z {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ boxU1) : 0 < v 2 := by
  linarith [hv.2.2.1]

private theorem boxC1_pos_z {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ boxC1) : 0 < v 2 := by
  linarith [hv.2.2.1]

private theorem boxU2_pos_z {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ boxU2) : 0 < v 2 :=
  hv.2.2.1

private theorem boxC2_pos_z {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ boxC2) : 0 < v 2 := by
  linarith [hv.2.2.1]

private def recFluxMass (E : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), E.indicator (fun v ↦ v 2 * recEqWeight v) v

private theorem integrable_recFlux (E : Set (EuclideanSpace ℝ (Fin 3))) (hE : MeasurableSet E)
    (hpos : ∀ v ∈ E, 0 < v 2) :
    Integrable (E.indicator (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2 * recEqWeight v)) := by
  have hm : Measurable (E.indicator (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2 * recEqWeight v)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable.mul
      measurable_recEqWeight).indicator hE
  refine integrable_abs_coord2_mul_recEqWeight.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  by_cases hv : v ∈ E
  · rw [Set.indicator_of_mem hv,
      Real.norm_of_nonneg (mul_nonneg (hpos v hv).le (recEqWeight_pos v).le)]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (recEqWeight_pos v).le
  · rw [Set.indicator_of_notMem hv, norm_zero]
    exact mul_nonneg (abs_nonneg _) (recEqWeight_pos v).le

private theorem setIntegral_Ioo_const_one {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) ∧
      ∫ x : ℝ, (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x = b - a := by
  have hint : Integrable ((Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  refine ⟨hint, ?_⟩
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem setIntegral_Ioo_id {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ (Set.Ioo a b).indicator id x) ∧
      ∫ x : ℝ, (Set.Ioo a b).indicator id x = (b ^ 2 - a ^ 2) / 2 := by
  have hint : Integrable ((Set.Ioo a b).indicator id) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  refine ⟨hint, ?_⟩
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  exact integral_id

private theorem volume_box3 {a0 b0 a1 b1 a2 b2 : ℝ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    let E : Set (EuclideanSpace ℝ (Fin 3)) :=
      {v | v 0 ∈ Set.Ioo a0 b0 ∧ v 1 ∈ Set.Ioo a1 b1 ∧ v 2 ∈ Set.Ioo a2 b2}
    Integrable (E.indicator (fun _ ↦ (1 : ℝ))) ∧
      (∫ v : EuclideanSpace ℝ (Fin 3), E.indicator (fun _ ↦ (1 : ℝ)) v) =
        (b0 - a0) * (b1 - a1) * (b2 - a2) := by
  intro E
  let f0 := (Set.Ioo a0 b0).indicator (fun _ ↦ (1 : ℝ))
  let f1 := (Set.Ioo a1 b1).indicator (fun _ ↦ (1 : ℝ))
  let f2 := (Set.Ioo a2 b2).indicator (fun _ ↦ (1 : ℝ))
  obtain ⟨h0i, h0v⟩ := setIntegral_Ioo_const_one h0
  obtain ⟨h1i, h1v⟩ := setIntegral_Ioo_const_one h1
  obtain ⟨h2i, h2v⟩ := setIntegral_Ioo_const_one h2
  obtain ⟨hi, hv⟩ := integral_euclid_sep h0i h1i h2i
  have heq : E.indicator (fun _ ↦ (1 : ℝ)) = fun v ↦ f0 (v 0) * f1 (v 1) * f2 (v 2) := by
    ext v
    by_cases hmem : v ∈ E
    · rw [Set.indicator_of_mem hmem]; simp [f0, f1, f2, hmem.1, hmem.2.1, hmem.2.2]
    · rw [Set.indicator_of_notMem hmem]
      simp only [E, Set.mem_ofPred_eq, not_and] at hmem
      by_cases hm0 : v 0 ∈ Set.Ioo a0 b0
      · by_cases hm1 : v 1 ∈ Set.Ioo a1 b1
        · simp [f2, hmem hm0 hm1]
        · simp [f1, hm1]
      · simp [f0, hm0]
  rw [heq]; refine ⟨hi, ?_⟩; rw [hv, h0v, h1v, h2v]

private theorem recFluxMass_boxU1_bounds :
    0 < recFluxMass boxU1 ∧ recFluxMass boxU1 ≤ recMBCoeff / 1000 := by
  have hint_u := integrable_recFlux boxU1 isOpen_boxU1.measurableSet (fun _ h ↦ boxU1_pos_z h)
  obtain ⟨hi1, hv1⟩ := volume_box3
    (by norm_num : -(21 / 29 : ℝ) - 1 / 20 ≤ -(21 / 29 : ℝ) + 1 / 20)
    (by norm_num : -(1 / 20 : ℝ) ≤ 1 / 20)
    (by norm_num : (20 / 29 : ℝ) - 1 / 20 ≤ (20 / 29 : ℝ) + 1 / 20)
  have hi1' : Integrable (boxU1.indicator (fun _ ↦ (1 : ℝ))) := by
    rw [boxU1]; exact hi1
  have hv1' : ∫ v : EuclideanSpace ℝ (Fin 3),
      boxU1.indicator (fun _ ↦ (1 : ℝ)) v = 1 / 1000 := by
    rw [boxU1, hv1]; norm_num
  have hpos : 0 < recFluxMass boxU1 := by
    let c : ℝ := (1 / 2 : ℝ) * (4 / 5 * recMBCoeff)
    have hc_pos : 0 < c := by dsimp [c]; positivity [recMBCoeff_pos]
    have hvol_pos : 0 < ∫ v : EuclideanSpace ℝ (Fin 3),
        boxU1.indicator (fun _ ↦ (1 : ℝ)) v := by linarith [hv1']
    have hle : ∀ v, c * boxU1.indicator (fun _ ↦ (1 : ℝ)) v ≤
        boxU1.indicator (fun v ↦ v 2 * recEqWeight v) v := fun v ↦ by
      by_cases hv : v ∈ boxU1
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, mul_one]
        have hz : 1 / 2 ≤ v 2 := by linarith [hv.2.2.1]
        have hsq : ‖v‖ ^ 2 ≤ 27 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          have h0 : v 0 ^ 2 ≤ 1 := by nlinarith [hv.1.1, hv.1.2]
          have h1 : v 1 ^ 2 ≤ 1 := by nlinarith [hv.2.1.1, hv.2.1.2]
          have h2 : v 2 ^ 2 ≤ 1 := by nlinarith [hv.2.2.1, hv.2.2.2]
          linarith
        dsimp [c]
        nlinarith [recEqWeight_lower_of_norm_sq_le hsq, recMBCoeff_pos]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
    have hmono := integral_mono (hi1'.const_mul c) hint_u hle
    rw [integral_const_mul, ← recFluxMass] at hmono
    exact lt_of_lt_of_le (mul_pos hc_pos hvol_pos) hmono
  have hle_ub : recFluxMass boxU1 ≤ recMBCoeff / 1000 := by
    have hle : ∀ v, boxU1.indicator (fun v ↦ v 2 * recEqWeight v) v ≤
        recMBCoeff * boxU1.indicator (fun _ ↦ (1 : ℝ)) v := fun v ↦ by
      by_cases hv : v ∈ boxU1
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, mul_one, recEqWeight_eq_mul_exp]
        have hz : v 2 ≤ 1 := by linarith [hv.2.2.2]
        have hexp : Real.exp (-‖v‖ ^ 2 / 200) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
        have hposw : 0 ≤ recMBCoeff * Real.exp (-‖v‖ ^ 2 / 200) := by
          positivity [recMBCoeff_pos]
        nlinarith [recMBCoeff_pos, hv.2.2.1]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
    have hmono := integral_mono hint_u (hi1'.const_mul recMBCoeff) hle
    rw [integral_const_mul, hv1', ← recFluxMass] at hmono
    linarith
  exact ⟨hpos, hle_ub⟩

private theorem recFluxMass_boxC1_bounds :
    (2 / 5 : ℝ) * recMBCoeff ≤ recFluxMass boxC1 := by
  have hint_c := integrable_recFlux boxC1 isOpen_boxC1.measurableSet (fun _ h ↦ boxC1_pos_z h)
  obtain ⟨hi1, hv1⟩ := volume_box3
    (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4) (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4)
    (by norm_num : (17 / 4 : ℝ) ≤ 19 / 4)
  have hi1' : Integrable (boxC1.indicator (fun _ ↦ (1 : ℝ))) := by
    rw [boxC1]; exact hi1
  have hv1' : ∫ v : EuclideanSpace ℝ (Fin 3),
      boxC1.indicator (fun _ ↦ (1 : ℝ)) v = 1 / 8 := by
    rw [boxC1, hv1]; norm_num
  let c : ℝ := (16 / 5 : ℝ) * recMBCoeff
  have hle : ∀ v, c * boxC1.indicator (fun _ ↦ (1 : ℝ)) v ≤
      boxC1.indicator (fun v ↦ v 2 * recEqWeight v) v := fun v ↦ by
    by_cases hv : v ∈ boxC1
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, mul_one]
      have hz : 4 ≤ v 2 := by linarith [hv.2.2.1]
      have hsq : ‖v‖ ^ 2 ≤ 27 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : v 0 ^ 2 ≤ 1 / 16 := by nlinarith [hv.1.1, hv.1.2]
        have h1 : v 1 ^ 2 ≤ 1 / 16 := by nlinarith [hv.2.1.1, hv.2.1.2]
        have h2 : v 2 ^ 2 ≤ 361 / 16 := by nlinarith [hv.2.2.1, hv.2.2.2]
        linarith
      dsimp [c]
      nlinarith [recEqWeight_lower_of_norm_sq_le hsq, recMBCoeff_pos]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
  have hmono := integral_mono (hi1'.const_mul c) hint_c hle
  rw [integral_const_mul, hv1', ← recFluxMass] at hmono
  dsimp [c] at hmono
  linarith

private theorem recFluxMass_boxC2_bounds :
    0 < recFluxMass boxC2 ∧ recFluxMass boxC2 ≤ recMBCoeff / 500 := by
  have hint_c := integrable_recFlux boxC2 isOpen_boxC2.measurableSet (fun _ h ↦ boxC2_pos_z h)
  obtain ⟨hi1, hv1⟩ := volume_box3
    (by norm_num : -(147 / 116 : ℝ) - 1 / 20 ≤ -(147 / 116 : ℝ) + 1 / 20)
    (by norm_num : -(1 / 20 : ℝ) ≤ 1 / 20)
    (by norm_num : (140 / 116 : ℝ) - 1 / 20 ≤ (140 / 116 : ℝ) + 1 / 20)
  have hi1' : Integrable (boxC2.indicator (fun _ ↦ (1 : ℝ))) := by
    rw [boxC2]; exact hi1
  have hv1' : ∫ v : EuclideanSpace ℝ (Fin 3),
      boxC2.indicator (fun _ ↦ (1 : ℝ)) v = 1 / 1000 := by
    rw [boxC2, hv1]; norm_num
  have hpos : 0 < recFluxMass boxC2 := by
    let c : ℝ := 1 * (4 / 5 * recMBCoeff)
    have hc_pos : 0 < c := by dsimp [c]; positivity [recMBCoeff_pos]
    have hvol_pos : 0 < ∫ v : EuclideanSpace ℝ (Fin 3),
        boxC2.indicator (fun _ ↦ (1 : ℝ)) v := by linarith [hv1']
    have hle : ∀ v, c * boxC2.indicator (fun _ ↦ (1 : ℝ)) v ≤
        boxC2.indicator (fun v ↦ v 2 * recEqWeight v) v := fun v ↦ by
      by_cases hv : v ∈ boxC2
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, mul_one]
        have hz : 1 ≤ v 2 := by linarith [hv.2.2.1]
        have hsq : ‖v‖ ^ 2 ≤ 27 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          have h0 : v 0 ^ 2 ≤ 4 := by nlinarith [hv.1.1, hv.1.2]
          have h1 : v 1 ^ 2 ≤ 1 := by nlinarith [hv.2.1.1, hv.2.1.2]
          have h2 : v 2 ^ 2 ≤ 4 := by nlinarith [hv.2.2.1, hv.2.2.2]
          linarith
        dsimp [c]
        nlinarith [recEqWeight_lower_of_norm_sq_le hsq, recMBCoeff_pos]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
    have hmono := integral_mono (hi1'.const_mul c) hint_c hle
    rw [integral_const_mul, ← recFluxMass] at hmono
    exact lt_of_lt_of_le (mul_pos hc_pos hvol_pos) hmono
  have hle_ub : recFluxMass boxC2 ≤ recMBCoeff / 500 := by
    have hle : ∀ v, boxC2.indicator (fun v ↦ v 2 * recEqWeight v) v ≤
        (2 * recMBCoeff) * boxC2.indicator (fun _ ↦ (1 : ℝ)) v := fun v ↦ by
      by_cases hv : v ∈ boxC2
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, mul_one, recEqWeight_eq_mul_exp]
        have hz : v 2 ≤ 2 := by linarith [hv.2.2.2]
        have hexp : Real.exp (-‖v‖ ^ 2 / 200) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
        have hposw : 0 ≤ recMBCoeff * Real.exp (-‖v‖ ^ 2 / 200) := by
          positivity [recMBCoeff_pos]
        nlinarith [recMBCoeff_pos, hv.2.2.1]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
    have hmono := integral_mono hint_c (hi1'.const_mul (2 * recMBCoeff)) hle
    rw [integral_const_mul, hv1', ← recFluxMass] at hmono
    linarith
  exact ⟨hpos, hle_ub⟩

private theorem recFluxMass_boxU2_bounds :
    (2 / 5 : ℝ) * recMBCoeff ≤ recFluxMass boxU2 := by
  have hint_u := integrable_recFlux boxU2 isOpen_boxU2.measurableSet (fun _ h ↦ boxU2_pos_z h)
  let f0 := (Set.Ioo (4 : ℝ) 5).indicator (fun _ ↦ (1 : ℝ))
  let f1 := (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
  let f2 := (Set.Ioo (0 : ℝ) 1).indicator id
  obtain ⟨h0i, h0v⟩ := setIntegral_Ioo_const_one (by norm_num : (4 : ℝ) ≤ 5)
  obtain ⟨h1i, h1v⟩ := setIntegral_Ioo_const_one (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)
  obtain ⟨h2i, h2v⟩ := setIntegral_Ioo_id (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨hi, hv⟩ := integral_euclid_sep h0i h1i h2i
  let c : ℝ := (4 / 5 : ℝ) * recMBCoeff
  have hle : ∀ v : EuclideanSpace ℝ (Fin 3),
      c * (f0 (v 0) * f1 (v 1) * f2 (v 2)) ≤
        boxU2.indicator (fun v ↦ v 2 * recEqWeight v) v := fun v ↦ by
    by_cases hm : v ∈ boxU2
    · rw [Set.indicator_of_mem hm]
      simp only [f0, f1, f2, Set.indicator_of_mem hm.1, Set.indicator_of_mem hm.2.1,
        Set.indicator_of_mem hm.2.2, id_eq, mul_one, one_mul]
      have hsq : ‖v‖ ^ 2 ≤ 27 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : v 0 ^ 2 ≤ 25 := by nlinarith [hm.1.1, hm.1.2]
        have h1 : v 1 ^ 2 ≤ 1 / 4 := by nlinarith [hm.2.1.1, hm.2.1.2]
        have h2 : v 2 ^ 2 ≤ 1 := by nlinarith [hm.2.2.1, hm.2.2.2]
        linarith
      dsimp [c]
      nlinarith [recEqWeight_lower_of_norm_sq_le hsq, hm.2.2.1]
    · rw [Set.indicator_of_notMem hm]
      have h0p : f0 (v 0) * f1 (v 1) * f2 (v 2) = 0 := by
        simp only [boxU2, Set.mem_ofPred_eq, not_and] at hm
        dsimp only [f0, f1, f2]
        by_cases h0m : v 0 ∈ Set.Ioo (4 : ℝ) 5
        · by_cases h1m : v 1 ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
          · rw [Set.indicator_of_notMem (hm h0m h1m), mul_zero]
          · rw [Set.indicator_of_notMem h1m, mul_zero, zero_mul]
        · rw [Set.indicator_of_notMem h0m, zero_mul, zero_mul]
      rw [h0p, mul_zero]
  have hmono := integral_mono (hi.const_mul c) hint_u hle
  rw [integral_const_mul, hv, h0v, h1v, h2v, ← recFluxMass] at hmono
  dsimp [c] at hmono
  linarith

private theorem recFluxMass_boxC1_pos : 0 < recFluxMass boxC1 :=
  lt_of_lt_of_le (by positivity [recMBCoeff_pos]) recFluxMass_boxC1_bounds

private theorem recFluxMass_boxU2_pos : 0 < recFluxMass boxU2 :=
  lt_of_lt_of_le (by positivity [recMBCoeff_pos]) recFluxMass_boxU2_bounds

private theorem recFluxMass_boxRemPosR_pos : 0 < recFluxMass boxRemPosR := by
  have hint_r := integrable_recFlux boxRemPosR measurableSet_boxRemPosR (fun _ h ↦ h.1)
  let B : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | v 0 ∈ Set.Ioo (10 : ℝ) 11 ∧ v 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ v 2 ∈ Set.Ioo (1 : ℝ) 2}
  obtain ⟨hi1, hv1⟩ := volume_box3
    (by norm_num : (10 : ℝ) ≤ 11) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
  have hv1' : ∫ v : EuclideanSpace ℝ (Fin 3), B.indicator (fun _ ↦ (1 : ℝ)) v = 1 := by
    dsimp only [B]; rw [hv1]; norm_num
  let c : ℝ := recMBCoeff * Real.exp (-225 / 200)
  have hc_pos : 0 < c := by dsimp [c]; positivity [recMBCoeff_pos]
  have hle : ∀ v, c * B.indicator (fun _ ↦ (1 : ℝ)) v ≤
      boxRemPosR.indicator (fun v ↦ v 2 * recEqWeight v) v := fun v ↦ by
    by_cases hv : v ∈ B
    · have hrem : v ∈ boxRemPosR := by
        refine ⟨show (0 : ℝ) < v 2 by linarith [hv.2.2.1], ?_⟩
        rintro (((hu1 | hc1) | hu2) | hc2)
        · linarith [hv.1.1, hu1.1.2]
        · linarith [hv.1.1, hc1.1.2]
        · linarith [hv.1.1, hu2.1.2]
        · linarith [hv.1.1, hc2.1.2]
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem hrem, mul_one, recEqWeight_eq_mul_exp]
      have hsq : ‖v‖ ^ 2 ≤ 225 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : v 0 ^ 2 ≤ 121 := by nlinarith [hv.1.1, hv.1.2]
        have h1 : v 1 ^ 2 ≤ 1 := by nlinarith [hv.2.1.1, hv.2.1.2]
        have h2 : v 2 ^ 2 ≤ 4 := by nlinarith [hv.2.2.1, hv.2.2.2]
        linarith
      have hexp : Real.exp (-225 / 200) ≤ Real.exp (-‖v‖ ^ 2 / 200) :=
        Real.exp_le_exp.mpr (by linarith)
      have hcw : c ≤ recMBCoeff * Real.exp (-‖v‖ ^ 2 / 200) :=
        mul_le_mul_of_nonneg_left hexp recMBCoeff_pos.le
      nlinarith [hv.2.2.1]
    · rw [Set.indicator_of_notMem hv, mul_zero]
      exact Set.indicator_nonneg
        (fun w (hw : w ∈ boxRemPosR) ↦ mul_nonneg hw.1.le (recEqWeight_pos w).le) v
  have hmono := integral_mono (hi1.const_mul c) hint_r hle
  rw [integral_const_mul, hv1', mul_one, ← recFluxMass] at hmono
  linarith

private def recNegHalfMass : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), if v 2 < 0 then (-v 2) * recEqWeight v else 0

private theorem measurable_recNegHalf :
    Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      if v 2 < 0 then (-v 2) * recEqWeight v else 0) :=
  Measurable.ite
    (measurableSet_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable)
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable.neg.mul measurable_recEqWeight)
    measurable_const

private theorem integrable_recNegHalf :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      if v 2 < 0 then (-v 2) * recEqWeight v else 0) := by
  refine integrable_abs_coord2_mul_recEqWeight.mono'
    measurable_recNegHalf.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  split_ifs with h
  · rw [Real.norm_of_nonneg (mul_nonneg (neg_pos.mpr h).le (recEqWeight_pos v).le), ← abs_of_neg h]
  · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (recEqWeight_pos v).le

private theorem recNegHalfMass_pos : 0 < recNegHalfMass := by
  have hint_rem := integrable_recFlux boxRemPosR measurableSet_boxRemPosR (fun _ h ↦ h.1)
  have hle : ∀ v : EuclideanSpace ℝ (Fin 3),
      boxRemPosR.indicator (fun v ↦ v 2 * recEqWeight v) v ≤
        if (-v) 2 < 0 then (-(-v) 2) * recEqWeight (-v) else 0 := fun v ↦ by
    by_cases h1 : v ∈ boxRemPosR
    · have h2 : (-v) 2 < 0 := by simp only [PiLp.neg_apply, neg_lt_zero]; exact h1.1
      rw [Set.indicator_of_mem h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      simp only [PiLp.neg_apply, neg_neg, recEqWeight_neg, le_rfl]
    · rw [Set.indicator_of_notMem h1]
      split_ifs with h2
      · simp only [PiLp.neg_apply, neg_neg, recEqWeight_neg]
        simp only [PiLp.neg_apply, neg_lt_zero] at h2
        exact mul_nonneg h2.le (recEqWeight_pos v).le
      · exact le_rfl
  have hint_neg : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      if (-v) 2 < 0 then (-(-v) 2) * recEqWeight (-v) else 0) :=
    integrable_recNegHalf.comp_neg
  have hmono := integral_mono hint_rem hint_neg hle
  rw [integral_neg_eq_self (fun v : EuclideanSpace ℝ (Fin 3) ↦
    if v 2 < 0 then (-v 2) * recEqWeight v else 0) volume] at hmono
  exact lt_of_lt_of_le recFluxMass_boxRemPosR_pos hmono

/-! ### 3. Symmetric self-loop pairing `recSym` and `recKernel` / `recKernelImp` -/

private def recSym (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (boxU1.indicator (fun _ ↦ (1 : ℝ)) u * boxC1.indicator (fun _ ↦ (1 : ℝ)) v +
   boxC1.indicator (fun _ ↦ (1 : ℝ)) u * boxU1.indicator (fun _ ↦ (1 : ℝ)) v) *
     (recFluxMass boxC1)⁻¹ +
  boxC1.indicator (fun _ ↦ (1 : ℝ)) u * boxC1.indicator (fun _ ↦ (1 : ℝ)) v *
    ((1 - recFluxMass boxU1 / recFluxMass boxC1) / recFluxMass boxC1) +
  (boxU2.indicator (fun _ ↦ (1 : ℝ)) u * boxC2.indicator (fun _ ↦ (1 : ℝ)) v +
   boxC2.indicator (fun _ ↦ (1 : ℝ)) u * boxU2.indicator (fun _ ↦ (1 : ℝ)) v) *
     (recFluxMass boxU2)⁻¹ +
  boxU2.indicator (fun _ ↦ (1 : ℝ)) u * boxU2.indicator (fun _ ↦ (1 : ℝ)) v *
    ((1 - recFluxMass boxC2 / recFluxMass boxU2) / recFluxMass boxU2) +
  boxRemPosR.indicator (fun _ ↦ (1 : ℝ)) u * boxRemPosR.indicator (fun _ ↦ (1 : ℝ)) v *
    (recFluxMass boxRemPosR)⁻¹

private theorem recSym_nonneg (u v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ recSym u v := by
  have h1 : 0 ≤ 1 - recFluxMass boxU1 / recFluxMass boxC1 :=
    sub_nonneg.mpr ((div_le_one recFluxMass_boxC1_pos).mpr
      (by linarith [recFluxMass_boxU1_bounds.2, recFluxMass_boxC1_bounds, recMBCoeff_pos]))
  have h2 : 0 ≤ 1 - recFluxMass boxC2 / recFluxMass boxU2 :=
    sub_nonneg.mpr ((div_le_one recFluxMass_boxU2_pos).mpr
      (by linarith [recFluxMass_boxC2_bounds.2, recFluxMass_boxU2_bounds, recMBCoeff_pos]))
  have hi : ∀ (E : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3)),
      0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) w := fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [recSym]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · exact mul_nonneg (add_nonneg (mul_nonneg (hi _ _) (hi _ _)) (mul_nonneg (hi _ _) (hi _ _)))
      (inv_nonneg.mpr recFluxMass_boxC1_pos.le)
  · exact mul_nonneg (mul_nonneg (hi _ _) (hi _ _)) (div_nonneg h1 recFluxMass_boxC1_pos.le)
  · exact mul_nonneg (add_nonneg (mul_nonneg (hi _ _) (hi _ _)) (mul_nonneg (hi _ _) (hi _ _)))
      (inv_nonneg.mpr recFluxMass_boxU2_pos.le)
  · exact mul_nonneg (mul_nonneg (hi _ _) (hi _ _)) (div_nonneg h2 recFluxMass_boxU2_pos.le)
  · exact mul_nonneg (mul_nonneg (hi _ _) (hi _ _))
      (inv_nonneg.mpr recFluxMass_boxRemPosR_pos.le)

private theorem recSym_symm (u v : EuclideanSpace ℝ (Fin 3)) : recSym u v = recSym v u := by
  rw [recSym, recSym]
  ring

private theorem recSym_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : EuclideanSpace ℝ (Fin 3), recSym u v ≤ M := by
  classical
  let M : ℝ := max (recFluxMass boxC1)⁻¹
    (max (recFluxMass boxU2)⁻¹ (recFluxMass boxRemPosR)⁻¹)
  have hM1 : (recFluxMass boxC1)⁻¹ ≤ M := le_max_left _ _
  have hM2 : (recFluxMass boxU2)⁻¹ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : (recFluxMass boxRemPosR)⁻¹ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_nn : 0 ≤ M := le_trans (inv_nonneg.mpr recFluxMass_boxC1_pos.le) hM1
  have h1 : (1 - recFluxMass boxU1 / recFluxMass boxC1) / recFluxMass boxC1 ≤
      (recFluxMass boxC1)⁻¹ := by
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.mpr recFluxMass_boxC1_pos.le) ?_
    linarith [div_nonneg recFluxMass_boxU1_bounds.1.le recFluxMass_boxC1_pos.le]
  have h2 : (1 - recFluxMass boxC2 / recFluxMass boxU2) / recFluxMass boxU2 ≤
      (recFluxMass boxU2)⁻¹ := by
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.mpr recFluxMass_boxU2_pos.le) ?_
    linarith [div_nonneg recFluxMass_boxC2_bounds.1.le recFluxMass_boxU2_pos.le]
  have hrem_disj : ∀ w : EuclideanSpace ℝ (Fin 3), w ∈ boxRemPosR →
      w ∉ boxU1 ∧ w ∉ boxC1 ∧ w ∉ boxU2 ∧ w ∉ boxC2 := fun w hw ↦
    ⟨fun h ↦ hw.2 (Or.inl (Or.inl (Or.inl h))), fun h ↦ hw.2 (Or.inl (Or.inl (Or.inr h))),
     fun h ↦ hw.2 (Or.inl (Or.inr h)), fun h ↦ hw.2 (Or.inr h)⟩
  refine ⟨M, hM_nn, fun u v ↦ ?_⟩
  rw [recSym]
  by_cases hu1 : u ∈ boxU1
  · have huc1 : u ∉ boxC1 := Set.disjoint_left.mp boxU1_disjoint_boxC1 hu1
    have huu2 : u ∉ boxU2 := Set.disjoint_left.mp boxU1_disjoint_boxU2 hu1
    have huc2 : u ∉ boxC2 := Set.disjoint_left.mp boxU1_disjoint_boxC2 hu1
    have hur : u ∉ boxRemPosR := fun hr ↦ (hrem_disj u hr).1 hu1
    simp only [Set.indicator_of_mem hu1, Set.indicator_of_notMem huc1,
      Set.indicator_of_notMem huu2, Set.indicator_of_notMem huc2, Set.indicator_of_notMem hur,
      one_mul, zero_mul, add_zero]
    by_cases hv : v ∈ boxC1
    · simpa [Set.indicator_of_mem hv] using hM1
    · simpa [Set.indicator_of_notMem hv] using hM_nn
  · by_cases hc1 : u ∈ boxC1
    · have huu2 : u ∉ boxU2 := Set.disjoint_left.mp boxC1_disjoint_boxU2 hc1
      have huc2 : u ∉ boxC2 := Set.disjoint_left.mp boxC1_disjoint_boxC2 hc1
      have hur : u ∉ boxRemPosR := fun hr ↦ (hrem_disj u hr).2.1 hc1
      simp only [Set.indicator_of_notMem hu1, Set.indicator_of_mem hc1,
        Set.indicator_of_notMem huu2, Set.indicator_of_notMem huc2, Set.indicator_of_notMem hur,
        one_mul, zero_mul, add_zero, zero_add]
      by_cases hvU : v ∈ boxU1
      · have hvC : v ∉ boxC1 := Set.disjoint_left.mp boxU1_disjoint_boxC1 hvU
        simpa [Set.indicator_of_mem hvU, Set.indicator_of_notMem hvC] using hM1
      · by_cases hvC : v ∈ boxC1
        · simpa [Set.indicator_of_notMem hvU, Set.indicator_of_mem hvC] using h1.trans hM1
        · simpa [Set.indicator_of_notMem hvU, Set.indicator_of_notMem hvC] using hM_nn
    · by_cases hu2 : u ∈ boxU2
      · have huc2 : u ∉ boxC2 := Set.disjoint_left.mp boxU2_disjoint_boxC2 hu2
        have hur : u ∉ boxRemPosR := fun hr ↦ (hrem_disj u hr).2.2.1 hu2
        simp only [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hc1,
          Set.indicator_of_mem hu2, Set.indicator_of_notMem huc2, Set.indicator_of_notMem hur,
          one_mul, zero_mul, add_zero, zero_add]
        by_cases hvC : v ∈ boxC2
        · have hvU : v ∉ boxU2 := Set.disjoint_right.mp boxU2_disjoint_boxC2 hvC
          simpa [Set.indicator_of_mem hvC, Set.indicator_of_notMem hvU] using hM2
        · by_cases hvU : v ∈ boxU2
          · simpa [Set.indicator_of_notMem hvC, Set.indicator_of_mem hvU] using h2.trans hM2
          · simpa [Set.indicator_of_notMem hvC, Set.indicator_of_notMem hvU] using hM_nn
      · by_cases hc2 : u ∈ boxC2
        · have hur : u ∉ boxRemPosR := fun hr ↦ (hrem_disj u hr).2.2.2 hc2
          simp only [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hc1,
            Set.indicator_of_notMem hu2, Set.indicator_of_mem hc2, Set.indicator_of_notMem hur,
            one_mul, zero_mul, add_zero, zero_add]
          by_cases hvU : v ∈ boxU2
          · simpa [Set.indicator_of_mem hvU] using hM2
          · simpa [Set.indicator_of_notMem hvU] using hM_nn
        · by_cases hur : u ∈ boxRemPosR
          · simp only [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hc1,
              Set.indicator_of_notMem hu2, Set.indicator_of_notMem hc2, Set.indicator_of_mem hur,
              one_mul, zero_mul, add_zero, zero_add]
            by_cases hvR : v ∈ boxRemPosR
            · simpa [Set.indicator_of_mem hvR] using hM3
            · simpa [Set.indicator_of_notMem hvR] using hM_nn
          · simp only [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hc1,
              Set.indicator_of_notMem hu2, Set.indicator_of_notMem hc2,
              Set.indicator_of_notMem hur, zero_mul, add_zero]
            exact hM_nn

private theorem integral_recSym_pos {u : EuclideanSpace ℝ (Fin 3)} (hu : 0 < u 2) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        if 0 < v 2 then v 2 * recEqWeight v * recSym u v else 0) ∧
      (∫ v : EuclideanSpace ℝ (Fin 3),
        if 0 < v 2 then v 2 * recEqWeight v * recSym u v else 0) = 1 := by
  classical
  have hintU1 := integrable_recFlux boxU1 isOpen_boxU1.measurableSet (fun _ h ↦ boxU1_pos_z h)
  have hintC1 := integrable_recFlux boxC1 isOpen_boxC1.measurableSet (fun _ h ↦ boxC1_pos_z h)
  have hintU2 := integrable_recFlux boxU2 isOpen_boxU2.measurableSet (fun _ h ↦ boxU2_pos_z h)
  have hintC2 := integrable_recFlux boxC2 isOpen_boxC2.measurableSet (fun _ h ↦ boxC2_pos_z h)
  have hintR := integrable_recFlux boxRemPosR measurableSet_boxRemPosR (fun _ h ↦ h.1)
  have hrem_disj : ∀ w : EuclideanSpace ℝ (Fin 3), w ∈ boxRemPosR →
      w ∉ boxU1 ∧ w ∉ boxC1 ∧ w ∉ boxU2 ∧ w ∉ boxC2 := fun w hw ↦
    ⟨fun h ↦ hw.2 (Or.inl (Or.inl (Or.inl h))), fun h ↦ hw.2 (Or.inl (Or.inl (Or.inr h))),
     fun h ↦ hw.2 (Or.inl (Or.inr h)), fun h ↦ hw.2 (Or.inr h)⟩
  by_cases hu1 : u ∈ boxU1
  · have huc1 : u ∉ boxC1 := Set.disjoint_left.mp boxU1_disjoint_boxC1 hu1
    have huu2 : u ∉ boxU2 := Set.disjoint_left.mp boxU1_disjoint_boxU2 hu1
    have huc2 : u ∉ boxC2 := Set.disjoint_left.mp boxU1_disjoint_boxC2 hu1
    have hur : u ∉ boxRemPosR := fun hr ↦ (hrem_disj u hr).1 hu1
    have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        if 0 < v 2 then v 2 * recEqWeight v * recSym u v else 0) =
        fun v ↦ boxC1.indicator (fun v ↦ v 2 * recEqWeight v) v / recFluxMass boxC1 := by
      ext v
      rw [recSym]
      simp only [Set.indicator_of_mem hu1, Set.indicator_of_notMem huc1,
        Set.indicator_of_notMem huu2, Set.indicator_of_notMem huc2, Set.indicator_of_notMem hur,
        one_mul, zero_mul, add_zero]
      by_cases hv : v ∈ boxC1
      · simp [hv, boxC1_pos_z hv, div_eq_mul_inv]
      · simp [hv]
    rw [heq]; refine ⟨hintC1.div_const _, ?_⟩
    rw [integral_div, ← recFluxMass, div_self recFluxMass_boxC1_pos.ne']
  · by_cases hc1 : u ∈ boxC1
    · have huu2 : u ∉ boxU2 := Set.disjoint_left.mp boxC1_disjoint_boxU2 hc1
      have huc2 : u ∉ boxC2 := Set.disjoint_left.mp boxC1_disjoint_boxC2 hc1
      have hur : u ∉ boxRemPosR := fun hr ↦ (hrem_disj u hr).2.1 hc1
      have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
            if 0 < v 2 then v 2 * recEqWeight v * recSym u v else 0) =
            fun v ↦ boxU1.indicator (fun v ↦ v 2 * recEqWeight v) v / recFluxMass boxC1 +
              boxC1.indicator (fun v ↦ v 2 * recEqWeight v) v *
                ((1 - recFluxMass boxU1 / recFluxMass boxC1) / recFluxMass boxC1) := by
        ext v
        rw [recSym]
        simp only [Set.indicator_of_notMem hu1, Set.indicator_of_mem hc1,
          Set.indicator_of_notMem huu2, Set.indicator_of_notMem huc2, Set.indicator_of_notMem hur,
          one_mul, zero_mul, add_zero, zero_add]
        by_cases hvU : v ∈ boxU1
        · have hvC : v ∉ boxC1 := Set.disjoint_left.mp boxU1_disjoint_boxC1 hvU
          simp [hvU, hvC, boxU1_pos_z hvU, div_eq_mul_inv]
        · by_cases hvC : v ∈ boxC1
          · simp [hvU, hvC, boxC1_pos_z hvC]
          · simp [hvU, hvC]
      rw [heq]
      refine ⟨(hintU1.div_const _).add (hintC1.mul_const _), ?_⟩
      rw [integral_add (hintU1.div_const _) (hintC1.mul_const _), integral_div,
        integral_mul_const, ← recFluxMass, ← recFluxMass]
      field_simp [recFluxMass_boxC1_pos.ne']
      ring
    · by_cases hu2 : u ∈ boxU2
      · have huc2 : u ∉ boxC2 := Set.disjoint_left.mp boxU2_disjoint_boxC2 hu2
        have hur : u ∉ boxRemPosR := fun hr ↦ (hrem_disj u hr).2.2.1 hu2
        have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
              if 0 < v 2 then v 2 * recEqWeight v * recSym u v else 0) =
              fun v ↦ boxC2.indicator (fun v ↦ v 2 * recEqWeight v) v / recFluxMass boxU2 +
                boxU2.indicator (fun v ↦ v 2 * recEqWeight v) v *
                  ((1 - recFluxMass boxC2 / recFluxMass boxU2) / recFluxMass boxU2) := by
          ext v
          rw [recSym]
          simp only [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hc1,
            Set.indicator_of_mem hu2, Set.indicator_of_notMem huc2, Set.indicator_of_notMem hur,
            one_mul, zero_mul, add_zero, zero_add]
          by_cases hvC : v ∈ boxC2
          · have hvU : v ∉ boxU2 := Set.disjoint_right.mp boxU2_disjoint_boxC2 hvC
            simp [hvC, hvU, boxC2_pos_z hvC, div_eq_mul_inv]
          · by_cases hvU : v ∈ boxU2
            · simp [hvC, hvU, boxU2_pos_z hvU]
            · simp [hvC, hvU]
        rw [heq]
        refine ⟨(hintC2.div_const _).add (hintU2.mul_const _), ?_⟩
        rw [integral_add (hintC2.div_const _) (hintU2.mul_const _), integral_div,
          integral_mul_const, ← recFluxMass, ← recFluxMass]
        field_simp [recFluxMass_boxU2_pos.ne']
        ring
      · by_cases hc2 : u ∈ boxC2
        · have hur : u ∉ boxRemPosR := fun hr ↦ (hrem_disj u hr).2.2.2 hc2
          have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
                if 0 < v 2 then v 2 * recEqWeight v * recSym u v else 0) =
                fun v ↦ boxU2.indicator (fun v ↦ v 2 * recEqWeight v) v / recFluxMass boxU2 := by
            ext v
            rw [recSym]
            simp only [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hc1,
              Set.indicator_of_notMem hu2, Set.indicator_of_mem hc2, Set.indicator_of_notMem hur,
              one_mul, zero_mul, add_zero, zero_add]
            by_cases hvU : v ∈ boxU2
            · simp [hvU, boxU2_pos_z hvU, div_eq_mul_inv]
            · simp [hvU]
          rw [heq]; refine ⟨hintU2.div_const _, ?_⟩
          rw [integral_div, ← recFluxMass, div_self recFluxMass_boxU2_pos.ne']
        · have hur : u ∈ boxRemPosR := ⟨hu, fun hm ↦ by
              rcases hm with (((h | h) | h) | h) <;> contradiction⟩
          have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
                if 0 < v 2 then v 2 * recEqWeight v * recSym u v else 0) =
                fun v ↦ boxRemPosR.indicator (fun v ↦ v 2 * recEqWeight v) v /
                  recFluxMass boxRemPosR := by
            ext v
            rw [recSym]
            simp only [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hc1,
              Set.indicator_of_notMem hu2, Set.indicator_of_notMem hc2, Set.indicator_of_mem hur,
              one_mul, zero_mul, add_zero, zero_add]
            by_cases hvR : v ∈ boxRemPosR
            · have hv2 : 0 < v 2 := hvR.1
              simp only [Set.indicator_of_mem hvR, one_mul, div_eq_mul_inv, mul_assoc]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hv2 h]
            · simp only [Set.indicator_of_notMem hvR, zero_mul, mul_zero, zero_div, ite_self]
          rw [heq]; refine ⟨hintR.div_const _, ?_⟩
          rw [integral_div, ← recFluxMass, div_self recFluxMass_boxRemPosR_pos.ne']

private def recVelFactor (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if u 2 < 0 then
    if 0 < v 2 then v 2 * recEqWeight v * recSym (-u) v else 0
  else if 0 < u 2 then
    if v 2 < 0 then (-v 2) * recEqWeight v * recSym u (-v) else 0
  else
    if v 2 < 0 then (-v 2) * recEqWeight v / recNegHalfMass else 0

private theorem measurable_recSym :
    Measurable (Function.uncurry recSym) := by
  have hm1 : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, MeasurableSet S →
      Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) q.1) :=
    fun hS ↦ (measurable_const.indicator hS).comp measurable_fst
  have hm2 : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, MeasurableSet S →
      Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) q.2) :=
    fun hS ↦ (measurable_const.indicator hS).comp measurable_snd
  have hU1 := isOpen_boxU1.measurableSet
  have hC1 := isOpen_boxC1.measurableSet
  have hU2 := isOpen_boxU2.measurableSet
  have hC2 := isOpen_boxC2.measurableSet
  have hR := measurableSet_boxRemPosR
  have heq : Function.uncurry recSym =
      fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (boxU1.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxC1.indicator (fun _ ↦ (1 : ℝ)) q.2 +
         boxC1.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxU1.indicator (fun _ ↦ (1 : ℝ)) q.2) *
           (recFluxMass boxC1)⁻¹ +
        boxC1.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxC1.indicator (fun _ ↦ (1 : ℝ)) q.2 *
          ((1 - recFluxMass boxU1 / recFluxMass boxC1) / recFluxMass boxC1) +
        (boxU2.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxC2.indicator (fun _ ↦ (1 : ℝ)) q.2 +
         boxC2.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxU2.indicator (fun _ ↦ (1 : ℝ)) q.2) *
           (recFluxMass boxU2)⁻¹ +
        boxU2.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxU2.indicator (fun _ ↦ (1 : ℝ)) q.2 *
          ((1 - recFluxMass boxC2 / recFluxMass boxU2) / recFluxMass boxU2) +
        boxRemPosR.indicator (fun _ ↦ (1 : ℝ)) q.1 *
          boxRemPosR.indicator (fun _ ↦ (1 : ℝ)) q.2 * (recFluxMass boxRemPosR)⁻¹ := by
    ext ⟨u, v⟩; rw [Function.uncurry_apply_pair, recSym]
  rw [heq]
  have t1 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (boxU1.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxC1.indicator (fun _ ↦ (1 : ℝ)) q.2 +
       boxC1.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxU1.indicator (fun _ ↦ (1 : ℝ)) q.2) *
         (recFluxMass boxC1)⁻¹) :=
    (((hm1 hU1).mul (hm2 hC1)).add ((hm1 hC1).mul (hm2 hU1))).mul_const _
  have t2 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      boxC1.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxC1.indicator (fun _ ↦ (1 : ℝ)) q.2 *
        ((1 - recFluxMass boxU1 / recFluxMass boxC1) / recFluxMass boxC1)) :=
    ((hm1 hC1).mul (hm2 hC1)).mul_const _
  have t3 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (boxU2.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxC2.indicator (fun _ ↦ (1 : ℝ)) q.2 +
       boxC2.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxU2.indicator (fun _ ↦ (1 : ℝ)) q.2) *
         (recFluxMass boxU2)⁻¹) :=
    (((hm1 hU2).mul (hm2 hC2)).add ((hm1 hC2).mul (hm2 hU2))).mul_const _
  have t4 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      boxU2.indicator (fun _ ↦ (1 : ℝ)) q.1 * boxU2.indicator (fun _ ↦ (1 : ℝ)) q.2 *
        ((1 - recFluxMass boxC2 / recFluxMass boxU2) / recFluxMass boxU2)) :=
    ((hm1 hU2).mul (hm2 hU2)).mul_const _
  have t5 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      boxRemPosR.indicator (fun _ ↦ (1 : ℝ)) q.1 *
        boxRemPosR.indicator (fun _ ↦ (1 : ℝ)) q.2 * (recFluxMass boxRemPosR)⁻¹) :=
    ((hm1 hR).mul (hm2 hR)).mul_const _
  exact (((t1.add t2).add t3).add t4).add t5

private theorem measurable_recSym_comp {α : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin 3)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ recSym (f a) (g a)) := by
  have heq : (fun a ↦ recSym (f a) (g a)) =
      Function.uncurry recSym ∘ (fun a ↦ (f a, g a)) := by
    ext a
    simp only [Function.comp_apply, Function.uncurry_apply_pair]
  rw [heq]
  exact measurable_recSym.comp (hf.prodMk hg)

private theorem measurable_recVelFactor :
    Measurable (Function.uncurry recVelFactor) := by
  have hc2 : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hm_u2 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      q.1 2) := hc2.measurable.comp measurable_fst
  have hm_v2 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      q.2 2) := hc2.measurable.comp measurable_snd
  have hm_neg_v2 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      -q.2 2) := by
    have h : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ -q.2 2) =
        Neg.neg ∘ (fun q ↦ q.2 2) := rfl
    rw [h]
    exact measurable_neg.comp hm_v2
  have hm_w2 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      recEqWeight q.2) := measurable_recEqWeight.comp measurable_snd
  have hm_q1 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      q.1) := measurable_fst
  have hm_q2 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      q.2) := measurable_snd
  have hm_nq1 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      -q.1) := (continuous_neg.comp continuous_fst).measurable
  have hm_nq2 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      -q.2) := (continuous_neg.comp continuous_snd).measurable
  have hm_s1 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      recSym (-q.1) q.2) := measurable_recSym_comp hm_nq1 hm_q2
  have hm_s2 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      recSym q.1 (-q.2)) := measurable_recSym_comp hm_q1 hm_nq2
  have hS_u_neg : MeasurableSet
      {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | q.1 2 < 0} :=
    measurableSet_Iio.preimage hm_u2
  have hS_u_pos : MeasurableSet
      {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | 0 < q.1 2} :=
    measurableSet_Ioi.preimage hm_u2
  have hS_v_pos : MeasurableSet
      {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | 0 < q.2 2} :=
    measurableSet_Ioi.preimage hm_v2
  have hS_v_neg : MeasurableSet
      {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | q.2 2 < 0} :=
    measurableSet_Iio.preimage hm_v2
  have heq : Function.uncurry recVelFactor =
      fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        if q.1 2 < 0 then
          if 0 < q.2 2 then q.2 2 * recEqWeight q.2 * recSym (-q.1) q.2 else 0
        else if 0 < q.1 2 then
          if q.2 2 < 0 then (-q.2 2) * recEqWeight q.2 * recSym q.1 (-q.2) else 0
        else
          if q.2 2 < 0 then (-q.2 2) * recEqWeight q.2 / recNegHalfMass else 0 := by
    ext ⟨u, v⟩
    rw [Function.uncurry_apply_pair, recVelFactor]
  rw [heq]
  exact Measurable.ite hS_u_neg
    (Measurable.ite hS_v_pos ((hm_v2.mul hm_w2).mul hm_s1) measurable_const)
    (Measurable.ite hS_u_pos
      (Measurable.ite hS_v_neg ((hm_neg_v2.mul hm_w2).mul hm_s2) measurable_const)
      (Measurable.ite hS_v_neg ((hm_neg_v2.mul hm_w2).div_const recNegHalfMass) measurable_const))

private theorem recVelFactor_nonneg (u v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ recVelFactor u v := by
  rw [recVelFactor]; split_ifs with h1 h2 h3 h4 h5
  · exact mul_nonneg (mul_nonneg h2.le (recEqWeight_pos v).le) (recSym_nonneg _ _)
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (neg_pos.mpr h4).le (recEqWeight_pos v).le) (recSym_nonneg _ _)
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (neg_pos.mpr h5).le (recEqWeight_pos v).le) recNegHalfMass_pos.le
  · exact le_rfl

private theorem recVelFactor_integral (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (recVelFactor u) ∧ ∫ v : EuclideanSpace ℝ (Fin 3), recVelFactor u v = 1 := by
  by_cases hneg : u 2 < 0
  · have hpos : 0 < (-u) 2 := by simp only [PiLp.neg_apply, neg_pos]; exact hneg
    have heq : recVelFactor u = fun v ↦
        if 0 < v 2 then v 2 * recEqWeight v * recSym (-u) v else 0 := by
      ext v; rw [recVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd hneg h]
    rw [heq]
    exact integral_recSym_pos hpos
  · by_cases hpos : 0 < u 2
    · obtain ⟨hi, hv⟩ := integral_recSym_pos hpos
      have heq : recVelFactor u = fun v ↦
          if 0 < (-v) 2 then (-v) 2 * recEqWeight (-v) * recSym u (-v) else 0 := by
        ext v; rw [recVelFactor, ite_eq_right_iff.mpr fun h ↦ absurd h hneg,
          ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
        simp only [PiLp.neg_apply, neg_pos, recEqWeight_neg]
      rw [heq]
      refine ⟨hi.comp_neg, ?_⟩
      rw [integral_neg_eq_self (fun v ↦ if 0 < v 2 then v 2 * recEqWeight v * recSym u v else 0)
        volume, hv]
    · have heq : recVelFactor u = fun v ↦
          (if v 2 < 0 then (-v 2) * recEqWeight v else 0) / recNegHalfMass := by
        ext v; rw [recVelFactor, ite_eq_right_iff.mpr fun h ↦ absurd h hneg,
          ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
        split_ifs <;> simp [zero_div]
      rw [heq]; refine ⟨integrable_recNegHalf.div_const _, ?_⟩
      rw [integral_div, ← recNegHalfMass, div_self recNegHalfMass_pos.ne']

private theorem recVelFactor_reciprocal (u v : EuclideanSpace ℝ (Fin 3)) :
    recVelFactor u v * visibleFluxSmooth u stdE2 * recEqWeight u =
      recVelFactor (-v) (-u) * visibleFluxSmooth (-v) stdE2 * recEqWeight v := by
  have hcoord : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪w, stdE2⟫_ℝ = w 2 := fun w ↦ by
    rw [stdE2_def, EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]
  rcases lt_or_ge (u 2) 0 with hu | hu <;> rcases lt_or_ge ((-v) 2) 0 with hv | hv
  · have hv_pos : 0 < v 2 := by simp only [PiLp.neg_apply, neg_lt_zero] at hv; exact hv
    have hu_neg : 0 < (-u) 2 := by simp only [PiLp.neg_apply, neg_pos]; exact hu
    have hvu : visibleFluxSmooth u stdE2 = -u 2 := by
      rw [visibleFluxSmooth_eq_neg_of_neg (by rw [hcoord]; exact hu), hcoord]
    have hvv : visibleFluxSmooth (-v) stdE2 = v 2 := by
      rw [visibleFluxSmooth_eq_neg_of_neg (by rw [hcoord]; exact hv), hcoord]
      simp
    rw [recVelFactor, recVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
      ite_eq_left_iff.mpr fun h ↦ absurd hv h, ite_eq_left_iff.mpr fun h ↦ absurd hv_pos h,
      ite_eq_left_iff.mpr fun h ↦ absurd hu_neg h, hvu, hvv, neg_neg, recEqWeight_neg,
      recSym_symm (-u) v]
    simp only [PiLp.neg_apply]
    ring
  · have hfr : visibleFluxSmooth (-v) stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg (by rw [hcoord]; exact hv)
    have hv_le : ¬ 0 < v 2 := by simp only [PiLp.neg_apply] at hv; linarith
    have hl : recVelFactor u v = 0 := by
      rw [recVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hv_le]
    rw [hl, hfr, zero_mul, zero_mul, mul_zero, zero_mul]
  · have hfi : visibleFluxSmooth u stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg (by rw [hcoord]; exact hu)
    have hu_le : ¬ 0 < (-u) 2 := by simp only [PiLp.neg_apply]; linarith
    have hr : recVelFactor (-v) (-u) = 0 := by
      rw [recVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd hv h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hu_le]
    rw [hfi, hr, mul_zero, zero_mul, zero_mul, zero_mul]
  · have hfi : visibleFluxSmooth u stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg (by rw [hcoord]; exact hu)
    have hfr : visibleFluxSmooth (-v) stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg (by rw [hcoord]; exact hv)
    rw [hfi, hfr, mul_zero, zero_mul, mul_zero, zero_mul]

/-- All-velocity normalized pointwise-reciprocal local kernel for `arXiv:2605.31109v2`
multi-reflection reciprocity counterexamples. -/
def recKernel (φi φr : PhaseState) : ℝ :=
  unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φr.1 - φi.1) *
    recVelFactor φi.2.1 φr.2.1 * cauchyTimeDensity φr.2.2

/-- Impermeable restriction of `recKernel` vanishing on grazing incidence `⟪v_i, e₂⟫ = 0`. -/
def recKernelImp (φi φr : PhaseState) : ℝ :=
  if ⟪φi.2.1, stdE2⟫_ℝ = 0 then 0 else recKernel φi φr

theorem recKernel_nonneg : IsNonneg recKernel := by
  rw [IsNonneg_iff]; intro φi φr; rw [recKernel]
  exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (recVelFactor_nonneg _ _)) (cauchyTimeDensity_nonneg _)

theorem recKernelImp_nonneg : IsNonneg recKernelImp := by
  rw [IsNonneg_iff]; intro φi φr; rw [recKernelImp]
  split_ifs
  · exact le_rfl
  · exact recKernel_nonneg.apply φi φr

theorem recKernel_normalised : IsNormalised recKernel := by
  rw [IsNormalised_iff]; intro φi
  let f1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun r ↦ unitCube3.indicator (fun _ ↦ (1 : ℝ)) (r - φi.1)
  let f2 : EuclideanSpace ℝ (Fin 3) → ℝ := recVelFactor φi.2.1
  let f3 : ℝ → ℝ := cauchyTimeDensity
  have hf1 := integrable_unitCube3_sub φi.1
  have hf2 := recVelFactor_integral φi.2.1
  have hf3 := integrable_cauchyTimeDensity
  have heqK : recKernel φi = fun φr : PhaseState ↦ f1 φr.1 * (f2 φr.2.1 * f3 φr.2.2) := by
    ext φr; rw [recKernel]; ring
  rw [heqK]
  refine ⟨?_, ?_⟩
  · rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
      Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) ℝ]
    exact hf1.1.mul_prod (hf2.1.mul_prod hf3.1)
  · rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
      Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) ℝ,
      integral_prod_mul (f := f1) (g := fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f2 q.1 * f3 q.2),
      integral_prod_mul (f := f2) (g := f3), hf1.2, hf2.2, hf3.2, mul_one, mul_one]

theorem recKernelImp_normalisedOn :
    IsNormalisedOn recKernelImp (fun φ ↦ ⟪φ.2.1, stdE2⟫_ℝ ≠ 0) := by
  rw [IsNormalisedOn_iff]; intro φi hi0
  have heq : recKernelImp φi = recKernel φi := by ext φr; simp [recKernelImp, hi0]
  rw [heq]
  exact ⟨recKernel_normalised.integrable φi, recKernel_normalised.integral_eq_one φi⟩

theorem recKernel_pointwiseReciprocal (c : ℝ) (hc : 0 < c) :
    IsPointwiseReciprocal recKernel (fun v ↦ visibleFluxSmooth v stdE2)
      (fun φ ↦ (arctanShadowingSystem c hc).hazard φ * recEqWeight φ.2.1) := by
  rw [IsPointwiseReciprocal_iff]; intro φi φr
  have hcube : unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φr.1 - φi.1) =
      unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) := by
    have hsub : φi.1 - φr.1 = -(φr.1 - φi.1) := by simp [sub_eq_add_neg]
    by_cases hm : φr.1 - φi.1 ∈ unitCube3
    · have hm' : φi.1 - φr.1 ∈ unitCube3 := by rw [hsub, unitCube3_neg_mem_iff]; exact hm
      simp [hm, hm']
    · have hm' : φi.1 - φr.1 ∉ unitCube3 := by rw [hsub, unitCube3_neg_mem_iff]; exact hm
      simp [hm, hm']
  have htime : cauchyTimeDensity φr.2.2 * (c / (1 + φi.2.2 ^ 2)) =
      cauchyTimeDensity (-φi.2.2) * (c / (1 + (-φr.2.2) ^ 2)) := by
    simp only [cauchyTimeDensity_apply, neg_sq]
    have h1 : 0 < 1 + φr.2.2 ^ 2 := by positivity
    have h2 : 0 < 1 + φi.2.2 ^ 2 := by positivity
    field_simp
  have hvel := recVelFactor_reciprocal φi.2.1 φr.2.1
  simp only [recKernel, timeReverseState_fst, timeReverseState_snd,
    arctanShadowingSystem_hazard_apply, recEqWeight_neg, hcube]
  calc unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
        recVelFactor φi.2.1 φr.2.1 * cauchyTimeDensity φr.2.2 *
        visibleFluxSmooth φi.2.1 stdE2 *
        (c / (1 + φi.2.2 ^ 2) * recEqWeight φi.2.1)
      = unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
          (recVelFactor φi.2.1 φr.2.1 * visibleFluxSmooth φi.2.1 stdE2 *
            recEqWeight φi.2.1) *
          (cauchyTimeDensity φr.2.2 * (c / (1 + φi.2.2 ^ 2))) := by ring
    _ = unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
          (recVelFactor (-φr.2.1) (-φi.2.1) * visibleFluxSmooth (-φr.2.1) stdE2 *
            recEqWeight φr.2.1) *
          (cauchyTimeDensity (-φi.2.2) * (c / (1 + (-φr.2.2) ^ 2))) := by rw [hvel, htime]
    _ = unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
          recVelFactor (-φr.2.1) (-φi.2.1) * cauchyTimeDensity (-φi.2.2) *
          visibleFluxSmooth (-φr.2.1) stdE2 *
          (c / (1 + (-φr.2.2) ^ 2) * recEqWeight φr.2.1) := by ring

theorem recKernelImp_impermeable : IsImpermeable recKernelImp stdE2 := by
  have hcoord : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪w, stdE2⟫_ℝ = w 2 := fun w ↦ by
    rw [stdE2_def, EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]
  rw [IsImpermeable_iff]; intro φi φr hsign
  rw [recKernelImp]
  split_ifs with hi0
  · rfl
  · rw [recKernel, recVelFactor]
    rcases lt_or_gt_of_ne hi0 with hlt | hgt
    · have hge : ¬ 0 < φr.2.1 2 := by
        intro hr
        apply hsign
        rw [Real.sign_of_neg hlt, Real.sign_of_neg (by
          rw [hcoord, PiLp.neg_apply]; exact neg_lt_zero.mpr hr)]
      have hlt2 : φi.2.1 2 < 0 := by rwa [← hcoord]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hge, mul_zero, zero_mul]
    · have hgt2 : 0 < φi.2.1 2 := by rwa [← hcoord]
      have hlt2 : ¬ φi.2.1 2 < 0 := not_lt_of_gt hgt2
      have hge : ¬ φr.2.1 2 < 0 := by
        intro hr
        apply hsign
        rw [Real.sign_of_pos hgt, Real.sign_of_pos (by
          rw [hcoord, PiLp.neg_apply]; exact neg_pos.mpr hr)]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt2,
        ite_eq_left_iff.mpr fun h ↦ absurd hgt2 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hge, mul_zero, zero_mul]

theorem recKernelImp_pointwiseReciprocal (c : ℝ) (hc : 0 < c) :
    IsPointwiseReciprocal recKernelImp (fun v ↦ visibleFluxSmooth v stdE2)
      (fun φ ↦ (arctanShadowingSystem c hc).hazard φ * recEqWeight φ.2.1) := by
  have hcoord : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪w, stdE2⟫_ℝ = w 2 := fun w ↦ by
    rw [stdE2_def, EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]
  have hrec := (IsPointwiseReciprocal_iff _ _ _).mp (recKernel_pointwiseReciprocal c hc)
  rw [IsPointwiseReciprocal_iff]; intro φi φr
  by_cases hi0 : ⟪φi.2.1, stdE2⟫_ℝ = 0
  · have hl : recKernelImp φi φr = 0 := by
      rw [recKernelImp, ite_eq_left_iff.mpr fun h ↦ absurd hi0 h]
    have hf1 : visibleFluxSmooth φi.2.1 stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg hi0.ge
    have hi2 : φi.2.1 2 = 0 := by rwa [← hcoord]
    have hvel0 : recVelFactor (-φr.2.1) (-φi.2.1) = 0 := by
      rw [recVelFactor]; simp [hi2]
    have hr_rec : recKernel (timeReverseState φr) (timeReverseState φi) = 0 := by
      rw [recKernel, timeReverseState_snd, timeReverseState_snd, hvel0, mul_zero, zero_mul]
    have hr_imp : recKernelImp (timeReverseState φr) (timeReverseState φi) = 0 := by
      rw [recKernelImp]; split_ifs <;> [rfl; exact hr_rec]
    rw [hl, hf1, hr_imp]; simp
  · by_cases hr0 : ⟪-φr.2.1, stdE2⟫_ℝ = 0
    · have hr_imp : recKernelImp (timeReverseState φr) (timeReverseState φi) = 0 := by
        rw [recKernelImp, timeReverseState_snd, ite_eq_left_iff.mpr fun h ↦ absurd hr0 h]
      have hf2 : visibleFluxSmooth (-φr.2.1) stdE2 = 0 :=
        visibleFluxSmooth_eq_zero_of_nonneg hr0.ge
      have hr2 : φr.2.1 2 = 0 := by
        have h := hr0; rw [hcoord, PiLp.neg_apply, neg_eq_zero] at h; exact h
      have hvel0 : recVelFactor φi.2.1 φr.2.1 = 0 := by
        rw [recVelFactor]; simp [hr2]
      have hl_rec : recKernel φi φr = 0 := by
        rw [recKernel, hvel0, mul_zero, zero_mul]
      have hl_imp : recKernelImp φi φr = 0 := by
        rw [recKernelImp]; split_ifs <;> [rfl; exact hl_rec]
      rw [hl_imp, hf2, hr_imp]; simp
    · have hl_imp : recKernelImp φi φr = recKernel φi φr := by
        rw [recKernelImp, ite_eq_right_iff]; exact fun h ↦ absurd h hi0
      have hr_imp : recKernelImp (timeReverseState φr) (timeReverseState φi) =
          recKernel (timeReverseState φr) (timeReverseState φi) := by
        rw [recKernelImp, timeReverseState_snd, ite_eq_right_iff]
        exact fun h ↦ absurd h hr0
      rw [hl_imp, hr_imp]
      exact hrec φi φr

theorem recKernel_mem_pointwise (c : ℝ) (hc : 0 < c) :
    recKernel ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2)
      (fun φ ↦ (arctanShadowingSystem c hc).hazard φ * recEqWeight φ.2.1) :=
  (mem_pointwiseScatteringKernelSet_iff _ _ _).mpr
    ⟨recKernel_pointwiseReciprocal c hc, recKernel_normalised, recKernel_nonneg⟩

theorem measurable_recKernel : Measurable (Function.uncurry recKernel) := by
  have hm_cube : Measurable (fun q : PhaseState × PhaseState ↦
      unitCube3.indicator (fun _ ↦ (1 : ℝ)) (q.2.1 - q.1.1)) :=
    (measurable_const.indicator measurableSet_unitCube3).comp
      ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))
  have hm_vel : Measurable (fun q : PhaseState × PhaseState ↦ recVelFactor q.1.2.1 q.2.2.1) :=
    measurable_recVelFactor.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have heq : Function.uncurry recKernel = fun q : PhaseState × PhaseState ↦
      unitCube3.indicator (fun _ ↦ (1 : ℝ)) (q.2.1 - q.1.1) *
        recVelFactor q.1.2.1 q.2.2.1 * cauchyTimeDensity q.2.2.2 := by
    ext ⟨a, b⟩; rw [Function.uncurry_apply_pair, recKernel]
  rw [heq]
  exact (hm_cube.mul hm_vel).mul
    (measurable_cauchyTimeDensity.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

theorem measurable_recKernelImp : Measurable (Function.uncurry recKernelImp) := by
  have hs : MeasurableSet {q : PhaseState × PhaseState | ⟪q.1.2.1, stdE2⟫_ℝ = 0} := by
    have hc : Continuous (fun q : PhaseState × PhaseState ↦ ⟪q.1.2.1, stdE2⟫_ℝ) :=
      (continuous_fst.comp (continuous_snd.comp continuous_fst)).inner continuous_const
    exact (measurableSet_singleton (0 : ℝ)).preimage hc.measurable
  have heq : Function.uncurry recKernelImp = fun q : PhaseState × PhaseState ↦
      if ⟪q.1.2.1, stdE2⟫_ℝ = 0 then 0 else Function.uncurry recKernel q := by
    ext ⟨a, b⟩; rw [Function.uncurry_apply_pair, recKernelImp]; rfl
  rw [heq]
  exact Measurable.ite hs measurable_const measurable_recKernel

theorem recKernel_integrand_eq_recKernelImp (pn : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (a b : PhaseState) (nL : UnitSphere 3) :
    singleReflectionIntegrand recKernelImp pn a b nL =
      singleReflectionIntegrand recKernel pn a b nL := by
  rw [singleReflectionIntegrand_def, singleReflectionIntegrand_def]
  rcases eq_or_ne ⟪(transformPhaseState (localFrameIsoOfNormal nL) a).2.1, stdE2⟫_ℝ 0 with
      h0 | hne
  · have ha0 : ⟪a.2.1, nL.1⟫_ℝ = 0 := by
      simpa [transformPhaseState_snd, localFrameIsoOfNormal_inner_stdE2] using h0
    simp [visibleFluxSmooth_eq_zero_of_nonneg ha0.ge]
  · rw [recKernelImp, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

theorem recKernel_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ a b : PhaseState, recKernel a b ≤ M := by
  obtain ⟨S_M, hSM_nn, hSM_le⟩ := recSym_bound
  let B : ℝ := max (10 * recMBCoeff * S_M) (10 * recMBCoeff / recNegHalfMass)
  have hB1 : 10 * recMBCoeff * S_M ≤ B := le_max_left _ _
  have hB2 : 10 * recMBCoeff / recNegHalfMass ≤ B := le_max_right _ _
  have hB_nn : 0 ≤ B := le_trans (by positivity [recMBCoeff_pos]) hB1
  refine ⟨B * Real.pi⁻¹, mul_nonneg hB_nn (inv_nonneg.mpr Real.pi_pos.le), fun a b ↦ ?_⟩
  have hflux_le : |b.2.1 2| * recEqWeight b.2.1 ≤ 10 * recMBCoeff := by
    rw [recEqWeight_eq_mul_exp]
    have h := abs_coord2_mul_exp_le_ten b.2.1
    nlinarith [recMBCoeff_pos]
  have hvel_le : recVelFactor a.2.1 b.2.1 ≤ B := by
    rw [recVelFactor]; split_ifs with h1 h2 h3 h4 h5
    · have hb : b.2.1 2 * recEqWeight b.2.1 = |b.2.1 2| * recEqWeight b.2.1 := by
        rw [abs_of_pos h2]
      calc b.2.1 2 * recEqWeight b.2.1 * recSym (-a.2.1) b.2.1
          ≤ (10 * recMBCoeff) * S_M :=
            mul_le_mul (hb ▸ hflux_le) (hSM_le _ _) (recSym_nonneg _ _)
              (by positivity [recMBCoeff_pos])
        _ ≤ B := hB1
    · exact hB_nn
    · have hb : (-b.2.1 2) * recEqWeight b.2.1 = |b.2.1 2| * recEqWeight b.2.1 := by
        rw [abs_of_neg h4]
      calc (-b.2.1 2) * recEqWeight b.2.1 * recSym a.2.1 (-b.2.1)
          ≤ (10 * recMBCoeff) * S_M :=
            mul_le_mul (hb ▸ hflux_le) (hSM_le _ _) (recSym_nonneg _ _)
              (by positivity [recMBCoeff_pos])
        _ ≤ B := hB1
    · exact hB_nn
    · have hb : (-b.2.1 2) * recEqWeight b.2.1 = |b.2.1 2| * recEqWeight b.2.1 := by
        rw [abs_of_neg h5]
      calc (-b.2.1 2) * recEqWeight b.2.1 / recNegHalfMass
          ≤ (10 * recMBCoeff) / recNegHalfMass :=
            div_le_div_of_nonneg_right (hb ▸ hflux_le) recNegHalfMass_pos.le
        _ ≤ B := hB2
    · exact hB_nn
  have hcube_le : unitCube3.indicator (fun _ ↦ (1 : ℝ)) (b.1 - a.1) ≤ 1 := by
    by_cases h : b.1 - a.1 ∈ unitCube3 <;> simp [h]
  have htime_le : cauchyTimeDensity b.2.2 ≤ Real.pi⁻¹ := by
    rw [cauchyTimeDensity_apply]
    have hinv : (1 + b.2.2 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg b.2.2])
    exact mul_le_of_le_one_right (inv_nonneg.mpr Real.pi_pos.le) hinv
  rw [recKernel]
  have h1 : unitCube3.indicator (fun _ ↦ (1 : ℝ)) (b.1 - a.1) * recVelFactor a.2.1 b.2.1 ≤ B := by
    calc unitCube3.indicator (fun _ ↦ (1 : ℝ)) (b.1 - a.1) * recVelFactor a.2.1 b.2.1
        ≤ 1 * B := mul_le_mul hcube_le hvel_le (recVelFactor_nonneg _ _) zero_le_one
      _ = B := one_mul B
  have h1_nn : 0 ≤ unitCube3.indicator (fun _ ↦ (1 : ℝ)) (b.1 - a.1) *
      recVelFactor a.2.1 b.2.1 :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (recVelFactor_nonneg _ _)
  exact mul_le_mul h1 htime_le (cauchyTimeDensity_nonneg _) hB_nn

theorem recKernelImp_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ a b : PhaseState, recKernelImp a b ≤ M := by
  obtain ⟨M, hM_nn, hM_le⟩ := recKernel_bound
  refine ⟨M, hM_nn, fun a b ↦ ?_⟩
  rw [recKernelImp]; split_ifs
  · exact hM_nn
  · exact hM_le a b

theorem recKernelImp_pos_lower_bound_1 :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ a b : PhaseState,
      b.1 - a.1 ∈ unitCube3 → -a.2.1 ∈ boxU1 → b.2.1 ∈ boxC1 → |b.2.2| ≤ 1 →
      δ₁ ≤ recKernelImp a b := by
  classical
  let δ₁ : ℝ := ((16 / 5 : ℝ) * recMBCoeff / recFluxMass boxC1) * (Real.pi⁻¹ / 2)
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]; positivity [recMBCoeff_pos, recFluxMass_boxC1_pos, Real.pi_pos]
  refine ⟨δ₁, hδ₁, fun a b hr ha hb ht ↦ ?_⟩
  have ha2 : a.2.1 2 < 0 := by
    have h0 : 0 < (-a.2.1) 2 := boxU1_pos_z ha
    simp only [PiLp.neg_apply, neg_pos] at h0; exact h0
  have ha_ne : ⟪a.2.1, stdE2⟫_ℝ ≠ 0 := by
    rw [stdE2_def, EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]; exact ha2.ne
  have hb2 : 0 < b.2.1 2 := boxC1_pos_z hb
  have hb_ge : 4 ≤ b.2.1 2 := by linarith [hb.2.2.1]
  have hsq : ‖b.2.1‖ ^ 2 ≤ 27 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : b.2.1 0 ^ 2 ≤ 1 / 16 := by nlinarith [hb.1.1, hb.1.2]
    have h1 : b.2.1 1 ^ 2 ≤ 1 / 16 := by nlinarith [hb.2.1.1, hb.2.1.2]
    have h2 : b.2.1 2 ^ 2 ≤ 361 / 16 := by nlinarith [hb.2.2.1, hb.2.2.2]
    linarith
  have hw_ge : (4 / 5 : ℝ) * recMBCoeff ≤ recEqWeight b.2.1 := recEqWeight_lower_of_norm_sq_le hsq
  have hvel_ge : (16 / 5 : ℝ) * recMBCoeff / recFluxMass boxC1 ≤ recVelFactor a.2.1 b.2.1 := by
    have hnc1 : -a.2.1 ∉ boxC1 := Set.disjoint_left.mp boxU1_disjoint_boxC1 ha
    have hnu2 : -a.2.1 ∉ boxU2 := Set.disjoint_left.mp boxU1_disjoint_boxU2 ha
    have hnc2 : -a.2.1 ∉ boxC2 := Set.disjoint_left.mp boxU1_disjoint_boxC2 ha
    have hnr : -a.2.1 ∉ boxRemPosR := fun hr' ↦ hr'.2 (Or.inl (Or.inl (Or.inl ha)))
    have hbu1 : b.2.1 ∉ boxU1 := Set.disjoint_right.mp boxU1_disjoint_boxC1 hb
    rw [recVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd ha2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb2 h, recSym,
      Set.indicator_of_mem ha, Set.indicator_of_mem hb, Set.indicator_of_notMem hnc1,
      Set.indicator_of_notMem hnu2, Set.indicator_of_notMem hnc2, Set.indicator_of_notMem hnr,
      Set.indicator_of_notMem hbu1]
    simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr recFluxMass_boxC1_pos.le)
    nlinarith [recMBCoeff_pos]
  have htime_ge : Real.pi⁻¹ / 2 ≤ cauchyTimeDensity b.2.2 := by
    rw [cauchyTimeDensity_apply, div_eq_mul_inv]
    have hsqt : b.2.2 ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
    have hinv : (2 : ℝ)⁻¹ ≤ (1 + b.2.2 ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr Real.pi_pos.le)
  rw [recKernelImp, ite_eq_right_iff.mpr fun h ↦ absurd h ha_ne, recKernel,
    Set.indicator_of_mem hr, one_mul]
  exact mul_le_mul hvel_ge htime_ge (by positivity [Real.pi_pos]) (recVelFactor_nonneg _ _)

theorem recKernelImp_pos_lower_bound_2 :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ a b : PhaseState,
      b.1 - a.1 ∈ unitCube3 → -a.2.1 ∈ boxU2 → b.2.1 ∈ boxC2 → b.2.2 = 0 →
      δ₂ ≤ recKernelImp a b := by
  classical
  let δ₂ : ℝ := ((4 / 5 : ℝ) * recMBCoeff / recFluxMass boxU2) * Real.pi⁻¹
  have hδ₂ : 0 < δ₂ := by
    dsimp [δ₂]; positivity [recMBCoeff_pos, recFluxMass_boxU2_pos, Real.pi_pos]
  refine ⟨δ₂, hδ₂, fun a b hr ha hb ht ↦ ?_⟩
  have ha2 : a.2.1 2 < 0 := by
    have h0 : 0 < (-a.2.1) 2 := boxU2_pos_z ha
    simp only [PiLp.neg_apply, neg_pos] at h0; exact h0
  have ha_ne : ⟪a.2.1, stdE2⟫_ℝ ≠ 0 := by
    rw [stdE2_def, EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]; exact ha2.ne
  have hb2 : 0 < b.2.1 2 := boxC2_pos_z hb
  have hb_ge : 1 ≤ b.2.1 2 := by linarith [hb.2.2.1]
  have hsq : ‖b.2.1‖ ^ 2 ≤ 27 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : b.2.1 0 ^ 2 ≤ 4 := by nlinarith [hb.1.1, hb.1.2]
    have h1 : b.2.1 1 ^ 2 ≤ 1 := by nlinarith [hb.2.1.1, hb.2.1.2]
    have h2 : b.2.1 2 ^ 2 ≤ 4 := by nlinarith [hb.2.2.1, hb.2.2.2]
    linarith
  have hw_ge : (4 / 5 : ℝ) * recMBCoeff ≤ recEqWeight b.2.1 := recEqWeight_lower_of_norm_sq_le hsq
  have hvel_ge : (4 / 5 : ℝ) * recMBCoeff / recFluxMass boxU2 ≤ recVelFactor a.2.1 b.2.1 := by
    have hnu1 : -a.2.1 ∉ boxU1 := Set.disjoint_right.mp boxU1_disjoint_boxU2 ha
    have hnc1 : -a.2.1 ∉ boxC1 := Set.disjoint_right.mp boxC1_disjoint_boxU2 ha
    have hnc2 : -a.2.1 ∉ boxC2 := Set.disjoint_left.mp boxU2_disjoint_boxC2 ha
    have hnr : -a.2.1 ∉ boxRemPosR := fun hr' ↦ hr'.2 (Or.inl (Or.inr ha))
    have hbu2 : b.2.1 ∉ boxU2 := Set.disjoint_right.mp boxU2_disjoint_boxC2 hb
    rw [recVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd ha2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb2 h, recSym,
      Set.indicator_of_mem ha, Set.indicator_of_mem hb, Set.indicator_of_notMem hnu1,
      Set.indicator_of_notMem hnc1, Set.indicator_of_notMem hnc2, Set.indicator_of_notMem hnr,
      Set.indicator_of_notMem hbu2]
    simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr recFluxMass_boxU2_pos.le)
    nlinarith [recMBCoeff_pos]
  have htime_eq : cauchyTimeDensity b.2.2 = Real.pi⁻¹ := by
    rw [ht, cauchyTimeDensity_apply]; norm_num
  rw [recKernelImp, ite_eq_right_iff.mpr fun h ↦ absurd h ha_ne, recKernel,
    Set.indicator_of_mem hr, one_mul, htime_eq]
  exact mul_le_mul_of_nonneg_right hvel_ge (inv_nonneg.mpr Real.pi_pos.le)

theorem recKernelImp_eq_zero_of_neg_fst_mem_boxC2 {a b : PhaseState}
    (ha : -a.2.1 ∈ boxC2) (hb : b.2.1 ∉ boxU2) : recKernelImp a b = 0 := by
  have ha2 : a.2.1 2 < 0 := by
    have h0 : 0 < (-a.2.1) 2 := boxC2_pos_z ha
    simp only [PiLp.neg_apply, neg_pos] at h0; exact h0
  have hnu1 : -a.2.1 ∉ boxU1 := Set.disjoint_right.mp boxU1_disjoint_boxC2 ha
  have hnc1 : -a.2.1 ∉ boxC1 := Set.disjoint_right.mp boxC1_disjoint_boxC2 ha
  have hnu2 : -a.2.1 ∉ boxU2 := Set.disjoint_right.mp boxU2_disjoint_boxC2 ha
  have hnr : -a.2.1 ∉ boxRemPosR := fun hr' ↦ hr'.2 (Or.inr ha)
  have hvel0 : recVelFactor a.2.1 b.2.1 = 0 := by
    rw [recVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd ha2 h]
    split_ifs with hb2
    · rw [recSym, Set.indicator_of_mem ha, Set.indicator_of_notMem hnu1,
        Set.indicator_of_notMem hnc1, Set.indicator_of_notMem hnu2, Set.indicator_of_notMem hnr,
        Set.indicator_of_notMem hb]
      simp
    · rfl
  rw [recKernelImp]; split_ifs
  · rfl
  · rw [recKernel, hvel0, mul_zero, zero_mul]

theorem recKernelImp_eq_zero_of_snd_mem_boxU1 {a b : PhaseState}
    (hb : b.2.1 ∈ boxU1) (ha : -a.2.1 ∉ boxC1) : recKernelImp a b = 0 := by
  have hb2 : 0 < b.2.1 2 := boxU1_pos_z hb
  have hge : ¬ b.2.1 2 < 0 := not_lt.mpr hb2.le
  have hbc1 : b.2.1 ∉ boxC1 := Set.disjoint_left.mp boxU1_disjoint_boxC1 hb
  have hbu2 : b.2.1 ∉ boxU2 := Set.disjoint_left.mp boxU1_disjoint_boxU2 hb
  have hbc2 : b.2.1 ∉ boxC2 := Set.disjoint_left.mp boxU1_disjoint_boxC2 hb
  have hbr : b.2.1 ∉ boxRemPosR := fun hr' ↦ hr'.2 (Or.inl (Or.inl (Or.inl hb)))
  have hvel0 : recVelFactor a.2.1 b.2.1 = 0 := by
    rw [recVelFactor]
    by_cases ha2 : a.2.1 2 < 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha2 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hb2 h,
        recSym, Set.indicator_of_mem hb, Set.indicator_of_notMem ha,
        Set.indicator_of_notMem hbc1, Set.indicator_of_notMem hbu2, Set.indicator_of_notMem hbc2,
        Set.indicator_of_notMem hbr]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha2]
      by_cases ha2' : 0 < a.2.1 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha2' h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hge]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha2',
          ite_eq_right_iff.mpr fun h ↦ absurd h hge]
  rw [recKernelImp]; split_ifs
  · rfl
  · rw [recKernel, hvel0, mul_zero, zero_mul]

end

end Papers.arxiv_2605_31109

end
