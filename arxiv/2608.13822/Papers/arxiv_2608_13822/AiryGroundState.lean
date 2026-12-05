module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.Defs

/-!
# Properties of the Airy Ground State and Second-Order Shrinkage Perturbation

Formalization of `prop:airy_solution_properties` and
`prop:second_order_perturbation_h_properties` from Section 6 of `arXiv:2608.13822`, establishing
positivity, parity, $C^2$ regularity, the Schrödinger differential equation, unit $L^2(0, \infty)$
normalization, Dirichlet energy identity, and stretched exponential tail decay for
`airyGroundState` ($\phi_A$), together with parity, positivity, $C^1$ regularity, Riccati ODE,
square-root growth and decay estimates, and global Lipschitz bounds for `airyShrinkage` ($h_A$).

## Source correspondence

* `main.tex`:
  - `prop:airy_solution_properties` (lines 652–703): `airyMinimaxConst_pos`,
    `airyGroundState_even`, `airyGroundState_eq_airyAi`, `airyGroundState_pos`,
    `contDiff_airyGroundState`, `airyGroundState_ode`, `integral_airyGroundState_sq_Ioi`,
    `integral_airyGroundState_energy_Ioi`, `exists_airyGroundState_stretched_decay`, plus
    integrability results on `ℝ` and `Set.Ioi 0`.
  - `prop:second_order_perturbation_h_properties` (lines 705–730): `airyShrinkage_odd`,
    `airyShrinkage_zero`, `airyShrinkage_eq_airyLogDeriv_of_nonneg`, `airyShrinkage_pos`,
    `airyShrinkage_nonneg`, `contDiff_airyShrinkage`, `airyShrinkage_ode`,
    `exists_airyShrinkage_bounds`, `exists_lipschitz_airyShrinkage_sq`,
    `exists_lipschitz_deriv_airyShrinkage`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2608_13822

/-! ### Algebraic and Scaling Helpers -/

private lemma rpow_one_third_inv :
    (1 / 4 : ℝ) ^ (1 / 3 : ℝ) = ((4 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
  rw [one_div, Real.inv_rpow (by norm_num)]

private lemma rpow_neg_one_third_eq :
    (4 : ℝ) ^ (-1 / 3 : ℝ) = ((4 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
  rw [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, Real.rpow_neg (by norm_num)]

private lemma rpow_neg_one_third_sq :
    (4 : ℝ) ^ (-1 / 3 : ℝ) * (4 : ℝ) ^ (-1 / 3 : ℝ) = (4 : ℝ) ^ (-2 / 3 : ℝ) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
  norm_num

private lemma four_mul_eigenvalue_eq_airyMinimaxConst :
    4 * Real.airySchrodingerEigenvalue (1 / 4) 1 = airyMinimaxConst := by
  rw [Real.airySchrodingerEigenvalue_def, airyMinimaxConst_def]
  have hzeta : Real.airySpectralZero 1 = Real.derivAiryAiNegZero 1 := by
    simpa using Real.airySpectralZero_two_mul_add_one 0
  have h4 : (4 : ℝ) * (1 / 4 : ℝ) ^ (2 / 3 : ℝ) = (4 : ℝ) ^ (1 / 3 : ℝ) := by
    calc (4 : ℝ) * (1 / 4 : ℝ) ^ (2 / 3 : ℝ)
        = (4 : ℝ) ^ (1 : ℝ) * (4 : ℝ) ^ (-2 / 3 : ℝ) := by
          rw [Real.rpow_one, one_div, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), show (-2 / 3 : ℝ) = -(2 / 3) by norm_num]
      _ = (4 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
          norm_num
  rw [hzeta, ← mul_assoc, h4]

private lemma arg_shift_eq {u : ℝ} :
    (u - airyMinimaxConst) / (4 : ℝ) ^ (1 / 3 : ℝ) =
      (4 : ℝ) ^ (-1 / 3 : ℝ) * u - Real.derivAiryAiNegZero 1 := by
  have h4ne : (4 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
  rw [airyMinimaxConst_def, sub_div, mul_div_cancel_left₀ _ h4ne, div_eq_mul_inv,
    ← rpow_neg_one_third_eq, mul_comm]

private lemma normConst_quarter_one_pos : 0 < Real.airySchrodingerNormConst (1 / 4) 1 :=
  Real.airySchrodingerNormConst_pos (by norm_num) le_rfl

private lemma airyGroundState_prefactor_pos :
    0 < Real.sqrt 2 * Real.airySchrodingerNormConst (1 / 4) 1 :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) normConst_quarter_one_pos

/-! ### Proposition 1: Properties of `airyGroundState` (`φ_A`) -/

/-- The second-order minimax constant `C_A = 4^{1/3} a_1'` is strictly positive. -/
theorem airyMinimaxConst_pos : 0 < airyMinimaxConst := by
  rw [airyMinimaxConst_def]
  exact mul_pos (by positivity) (Real.derivAiryAiNegZero_pos le_rfl)

/-- The Airy ground state `φ_A` is even: `φ_A(-t) = φ_A(t)`. -/
theorem airyGroundState_even (t : ℝ) : airyGroundState (-t) = airyGroundState t := by
  rw [airyGroundState_def, airyGroundState_def,
    Real.airySchrodingerEigenfun_even_of_odd (1 / 4) odd_one t]

/-- Explicit Airy function formula for `φ_A` on `ℝ`:
`φ_A(t) = (√2 * airySchrodingerNormConst (1/4) 1) * Ai((|t| - C_A) / 4^{1/3})`. -/
theorem airyGroundState_eq_airyAi (t : ℝ) :
    airyGroundState t =
      (Real.sqrt 2 * Real.airySchrodingerNormConst (1 / 4) 1) *
        Real.airyAi ((|t| - airyMinimaxConst) / (4 : ℝ) ^ (1 / 3 : ℝ)) := by
  have h_abs : airyGroundState t = airyGroundState |t| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, airyGroundState_even]
  rw [h_abs, airyGroundState_def,
    Real.airySchrodingerEigenfun_eq_of_nonneg (by norm_num) 1 (abs_nonneg t)]
  have harg :
      (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * |t| -
          (1 / 4 : ℝ) ^ (-2 / 3 : ℝ) * Real.airySchrodingerEigenvalue (1 / 4) 1 =
        (|t| - airyMinimaxConst) / (4 : ℝ) ^ (1 / 3 : ℝ) := by
    have heig :
        (1 / 4 : ℝ) ^ (-2 / 3 : ℝ) * Real.airySchrodingerEigenvalue (1 / 4) 1 =
          Real.derivAiryAiNegZero 1 := by
      rw [Real.airySchrodingerEigenvalue_def, ← mul_assoc, ← Real.rpow_add (by norm_num)]
      norm_num
      simpa using Real.airySpectralZero_two_mul_add_one 0
    rw [heig, arg_shift_eq, rpow_one_third_inv, rpow_neg_one_third_eq]
  rw [harg, mul_assoc]

/-- The Airy ground state `φ_A(t)` is strictly positive for all `t : ℝ`. -/
theorem airyGroundState_pos (t : ℝ) : 0 < airyGroundState t := by
  rw [airyGroundState_eq_airyAi t]
  refine mul_pos airyGroundState_prefactor_pos ?_
  refine Real.airyAi_pos_of_ge_neg_derivAiryAiNegZero_one ?_
  rw [arg_shift_eq]
  have hnonneg : 0 ≤ (4 : ℝ) ^ (-1 / 3 : ℝ) * |t| := mul_nonneg (by positivity) (abs_nonneg t)
  linarith

/-- The Airy ground state `φ_A` is `C^2` on `ℝ`. -/
theorem contDiff_airyGroundState : ContDiff ℝ 2 airyGroundState := by
  rw [show airyGroundState = fun t ↦ Real.sqrt 2 * Real.airySchrodingerEigenfun (1 / 4) 1 t
    from funext airyGroundState_def]
  exact contDiff_const.mul (Real.contDiff_airySchrodingerEigenfun (by norm_num) le_rfl)

/-- The Airy ground state `φ_A` is differentiable on `ℝ`. -/
theorem differentiable_airyGroundState : Differentiable ℝ airyGroundState :=
  contDiff_airyGroundState.differentiable (by simp)

/-- The Airy ground state `φ_A` is continuous on `ℝ`. -/
theorem continuous_airyGroundState : Continuous airyGroundState :=
  contDiff_airyGroundState.continuous

/-- The first derivative of `φ_A` is `C^1` on `ℝ`. -/
theorem contDiff_deriv_airyGroundState : ContDiff ℝ 1 (deriv airyGroundState) := by
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) airyGroundState := by
    norm_num
    exact contDiff_airyGroundState
  exact (contDiff_succ_iff_deriv.mp h2).2.2

/-- The first derivative of `φ_A` is differentiable on `ℝ`. -/
theorem differentiable_deriv_airyGroundState : Differentiable ℝ (deriv airyGroundState) :=
  contDiff_deriv_airyGroundState.differentiable (by simp)

/-- The first derivative of `φ_A` is continuous on `ℝ`. -/
theorem continuous_deriv_airyGroundState : Continuous (deriv airyGroundState) :=
  contDiff_deriv_airyGroundState.continuous

/-- Oddness of `φ_A'`: `φ_A'(-t) = -φ_A'(t)`. -/
theorem deriv_airyGroundState_neg (t : ℝ) :
    deriv airyGroundState (-t) = -deriv airyGroundState t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ airyGroundState (-x))
      (-deriv airyGroundState (-t)) t := by
    refine (((differentiable_airyGroundState (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have h2 : HasDerivAt (fun x : ℝ ↦ airyGroundState (-x)) (deriv airyGroundState t) t :=
    (differentiable_airyGroundState t).hasDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall airyGroundState_even)
  linarith [h1.unique h2]

/-- Vanishing of `φ_A'` at the origin: `φ_A'(0) = 0`. -/
theorem deriv_airyGroundState_zero : deriv airyGroundState 0 = 0 := by
  have h := deriv_airyGroundState_neg 0
  rw [neg_zero] at h
  linarith

private lemma deriv_airyGroundState_eq_sqrt_two_mul (t : ℝ) :
    deriv airyGroundState t =
      Real.sqrt 2 * deriv (Real.airySchrodingerEigenfun (1 / 4) 1) t := by
  have hd : HasDerivAt airyGroundState
      (Real.sqrt 2 * deriv (Real.airySchrodingerEigenfun (1 / 4) 1) t) t := by
    have hw := (Real.hasDerivAt_airySchrodingerEigenfun (1 / 4) le_rfl t).differentiableAt
    exact (hw.hasDerivAt.const_mul (Real.sqrt 2)).congr_of_eventuallyEq
      (Eventually.of_forall airyGroundState_def)
  exact hd.deriv

/-- Airy ground-state Schrödinger ODE: `-4 φ_A''(t) + |t| φ_A(t) = C_A φ_A(t)` for all `t : ℝ`. -/
theorem airyGroundState_ode (t : ℝ) :
    -4 * deriv (deriv airyGroundState) t + |t| * airyGroundState t =
      airyMinimaxConst * airyGroundState t := by
  have hd2 : deriv (deriv airyGroundState) t =
      Real.sqrt 2 * deriv (deriv (Real.airySchrodingerEigenfun (1 / 4) 1)) t := by
    have hw' := (Real.hasDerivAt_deriv_airySchrodingerEigenfun (by norm_num : (0 : ℝ) < 1 / 4)
      le_rfl t).differentiableAt
    exact ((hw'.hasDerivAt.const_mul (Real.sqrt 2)).congr_of_eventuallyEq
      (Eventually.of_forall deriv_airyGroundState_eq_sqrt_two_mul)).deriv
  have hode := Real.airySchrodingerEigenfun_ode (by norm_num : (0 : ℝ) < 1 / 4) le_rfl t
  rw [hd2, airyGroundState_def]
  have heig := four_mul_eigenvalue_eq_airyMinimaxConst
  linear_combination 4 * Real.sqrt 2 * hode +
    (Real.sqrt 2 * Real.airySchrodingerEigenfun (1 / 4) 1 t) * heig

/-- Square-integrability of `φ_A^2` on `ℝ`. -/
theorem integrable_airyGroundState_sq :
    Integrable (fun t : ℝ ↦ airyGroundState t ^ 2) := by
  have hw := Real.integrable_airySchrodingerEigenfun_mul (by norm_num : (0 : ℝ) < 1 / 4)
    le_rfl le_rfl
  have hpt : (fun t : ℝ ↦ airyGroundState t ^ 2) =
      fun t : ℝ ↦ 2 * (Real.airySchrodingerEigenfun (1 / 4) 1 t *
        Real.airySchrodingerEigenfun (1 / 4) 1 t) := by
    ext t
    rw [airyGroundState_def, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), pow_two]
  rw [hpt]
  exact hw.const_mul 2

/-- Square-integrability of `φ_A^2` on `(0, ∞)`. -/
theorem integrableOn_airyGroundState_sq_Ioi :
    IntegrableOn (fun t : ℝ ↦ airyGroundState t ^ 2) (Set.Ioi (0 : ℝ)) :=
  integrable_airyGroundState_sq.integrableOn

/-- Integrability of `|t| * φ_A(t)^2` on `ℝ`. -/
theorem integrable_abs_mul_airyGroundState_sq :
    Integrable (fun t : ℝ ↦ |t| * airyGroundState t ^ 2) := by
  have hw := Real.integrable_abs_pow_mul_airySchrodingerEigenfun_mul
    (by norm_num : (0 : ℝ) < 1 / 4) 1 le_rfl le_rfl
  have hpt : (fun t : ℝ ↦ |t| * airyGroundState t ^ 2) =
      fun t : ℝ ↦ 2 * (|t| ^ 1 * (Real.airySchrodingerEigenfun (1 / 4) 1 t *
        Real.airySchrodingerEigenfun (1 / 4) 1 t)) := by
    ext t
    rw [airyGroundState_def, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), pow_one, pow_two]
    ring
  rw [hpt]
  exact hw.const_mul 2

/-- Integrability of `t * φ_A(t)^2` on `(0, ∞)`. -/
theorem integrableOn_mul_airyGroundState_sq_Ioi :
    IntegrableOn (fun t : ℝ ↦ t * airyGroundState t ^ 2) (Set.Ioi (0 : ℝ)) := by
  refine integrable_abs_mul_airyGroundState_sq.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t (ht : 0 < t)
  dsimp only
  rw [abs_of_pos ht]

/-- Integrability of `φ_A'(t)^2` on `ℝ`. -/
theorem integrable_deriv_airyGroundState_sq :
    Integrable (fun t : ℝ ↦ deriv airyGroundState t ^ 2) := by
  have hw := Real.integrable_deriv_airySchrodingerEigenfun_sq
    (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  have hpt : (fun t : ℝ ↦ deriv airyGroundState t ^ 2) =
      fun t : ℝ ↦ 2 * deriv (Real.airySchrodingerEigenfun (1 / 4) 1) t ^ 2 := by
    ext t
    rw [deriv_airyGroundState_eq_sqrt_two_mul, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hpt]
  exact hw.const_mul 2

/-- Integrability of `φ_A'(t)^2` on `(0, ∞)`. -/
theorem integrableOn_deriv_airyGroundState_sq_Ioi :
    IntegrableOn (fun t : ℝ ↦ deriv airyGroundState t ^ 2) (Set.Ioi (0 : ℝ)) :=
  integrable_deriv_airyGroundState_sq.integrableOn

private lemma two_mul_setIntegral_Ioi_eq_integral_of_even {f : ℝ → ℝ}
    (hf : Integrable f) (heven : ∀ t : ℝ, f (-t) = f t) :
    2 * ∫ t in Set.Ioi (0 : ℝ), f t = ∫ t : ℝ, f t := by
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
  have h_iic_iio : ∫ t in (Set.Ioi (0 : ℝ))ᶜ, f t = ∫ t in Set.Iio (0 : ℝ), f t := by
    rw [hcompl]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic.symm
  have hpre : (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by
    ext t
    simp
  have h_neg : ∫ t in Set.Iio (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      measurableEmbedding_neg f (Set.Ioi (0 : ℝ))
    rw [hpre] at hmp
    calc ∫ t in Set.Iio (0 : ℝ), f t
        = ∫ t in Set.Iio (0 : ℝ), f (-t) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun t _ ↦ (heven t).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), f t := hmp
  linarith

/-- Half-line $L^2$-normalization of the Airy ground state: `∫_{0}^∞ φ_A(t)^2 dt = 1`. -/
theorem integral_airyGroundState_sq_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), airyGroundState t ^ 2 = 1 := by
  have heven : ∀ t : ℝ, airyGroundState (-t) ^ 2 = airyGroundState t ^ 2 := fun t ↦ by
    rw [airyGroundState_even]
  have h2 := two_mul_setIntegral_Ioi_eq_integral_of_even integrable_airyGroundState_sq heven
  have hfull : ∫ t : ℝ, airyGroundState t ^ 2 = 2 := by
    have hpt : (fun t : ℝ ↦ airyGroundState t ^ 2) =
        fun t : ℝ ↦ 2 * Real.airySchrodingerEigenfun (1 / 4) 1 t ^ 2 := by
      ext t
      rw [airyGroundState_def, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hpt, MeasureTheory.integral_const_mul,
      Real.integral_airySchrodingerEigenfun_sq (by norm_num : (0 : ℝ) < 1 / 4) le_rfl, mul_one]
  linarith

/-- Half-line Dirichlet energy identity: `∫_0^∞ (4 φ_A'(t)^2 + t φ_A(t)^2) dt = C_A`. -/
theorem integral_airyGroundState_energy_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), (4 * deriv airyGroundState t ^ 2 + t * airyGroundState t ^ 2) =
      airyMinimaxConst := by
  let g : ℝ → ℝ := fun t ↦ 4 * deriv airyGroundState t ^ 2 + |t| * airyGroundState t ^ 2
  have hg_int : Integrable g :=
    (integrable_deriv_airyGroundState_sq.const_mul 4).add integrable_abs_mul_airyGroundState_sq
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    dsimp only [g]
    rw [deriv_airyGroundState_neg, neg_sq, abs_neg, airyGroundState_even]
  have h2 := two_mul_setIntegral_Ioi_eq_integral_of_even hg_int hg_even
  have hw_kin := Real.integrable_deriv_airySchrodingerEigenfun_sq
    (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  have hw_pot : Integrable (fun t : ℝ ↦ |t| * Real.airySchrodingerEigenfun (1 / 4) 1 t ^ 2) := by
    simpa only [pow_one, pow_two] using
      Real.integrable_abs_pow_mul_airySchrodingerEigenfun_mul
        (by norm_num : (0 : ℝ) < 1 / 4) 1 le_rfl le_rfl
  have hfull : ∫ t : ℝ, g t = 2 * airyMinimaxConst := by
    have hg_eq : g = fun t : ℝ ↦
        8 * deriv (Real.airySchrodingerEigenfun (1 / 4) 1) t ^ 2 +
          8 * ((1 / 4 : ℝ) * (|t| * Real.airySchrodingerEigenfun (1 / 4) 1 t ^ 2)) := by
      ext t
      dsimp only [g]
      rw [airyGroundState_def, deriv_airyGroundState_eq_sqrt_two_mul, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hg_eq, MeasureTheory.integral_add (hw_kin.const_mul 8)
      ((hw_pot.const_mul (1 / 4)).const_mul 8), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hdir := Real.integral_deriv_airySchrodingerEigenfun_sq_add
      (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
    have heig := four_mul_eigenvalue_eq_airyMinimaxConst
    linear_combination 8 * hdir + 2 * heig
  have hioi : ∫ t in Set.Ioi (0 : ℝ),
      (4 * deriv airyGroundState t ^ 2 + t * airyGroundState t ^ 2) =
      ∫ t in Set.Ioi (0 : ℝ), g t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [g]
    rw [abs_of_pos ht]
  rw [hioi]
  linarith

/-- Stretched exponential decay of `Q(t) = φ_A(t)^2`, `|Q'(t)|`, and `Q'(t)^2 / Q(t)`. -/
theorem exists_airyGroundState_stretched_decay :
    ∃ C > 0, ∃ c > 0, ∀ t : ℝ,
      let Q := fun x ↦ airyGroundState x ^ 2
      Q t + |deriv Q t| + deriv Q t ^ 2 / Q t ≤ C * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by
  let A : ℝ := Real.sqrt 2 * Real.airySchrodingerNormConst (1 / 4) 1
  have hA_pos : 0 < A := airyGroundState_prefactor_pos
  let α : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := by positivity
  let R : ℝ := max 1 (2 * airyMinimaxConst + 2 * α)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨CAi, hCAi_pos, hAi_str⟩ := Real.exists_abs_airyAi_le_exp_stretched
  let c : ℝ := (2 / 3 : ℝ) * (2 * α) ^ (-3 / 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  let Q : ℝ → ℝ := fun x ↦ airyGroundState x ^ 2
  have hQ_pos : ∀ x : ℝ, 0 < Q x := fun x ↦ sq_pos_of_pos (airyGroundState_pos x)
  have hQ_deriv : ∀ x : ℝ, deriv Q x = 2 * airyGroundState x * deriv airyGroundState x :=
    fun x ↦ by
      have hd := ((differentiable_airyGroundState x).hasDerivAt.pow 2).deriv
      exact hd.trans (by simp)
  have hQ_cont : Continuous Q := continuous_airyGroundState.pow 2
  have hdQ_cont : Continuous (deriv Q) := by
    rw [show deriv Q = fun x ↦ 2 * airyGroundState x * deriv airyGroundState x
      from funext hQ_deriv]
    exact (continuous_const.mul continuous_airyGroundState).mul continuous_deriv_airyGroundState
  let F : ℝ → ℝ := fun x ↦ Q x + |deriv Q x| + deriv Q x ^ 2 / Q x
  have hF_cont : Continuous F :=
    (hQ_cont.add hdQ_cont.abs).add ((hdQ_cont.pow 2).div hQ_cont fun x ↦ (hQ_pos x).ne')
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.continuousOn (s := Set.Icc (-R) R))
  let C_small : ℝ := max M₀ 1 * Real.exp (c * R ^ (3 / 2 : ℝ))
  have hC_small_pos : 0 < C_small := by positivity
  let Ch : ℝ := 2 * α⁻¹ * (1 / Real.sqrt α + 1)
  have hCh_pos : 0 < Ch := by positivity
  let C_large : ℝ := (A * CAi) ^ 2 * ((1 + Ch + Ch ^ 2) / c)
  have hC_large_pos : 0 < C_large := by positivity
  refine ⟨max C_small C_large, lt_of_lt_of_le hC_small_pos (le_max_left _ _), c, hc_pos, ?_⟩
  intro t
  change F t ≤ max C_small C_large * Real.exp (-c * |t| ^ (3 / 2 : ℝ))
  rcases le_or_gt |t| R with ht_le | ht_gt
  · have ht_mem : t ∈ Set.Icc (-R) R := abs_le.mp ht_le
    have hFt_le : F t ≤ M₀ := by
      have h1 : 0 ≤ F t := by
        dsimp only [F]
        have h1' : 0 ≤ Q t := (hQ_pos t).le
        have h2' : 0 ≤ |deriv Q t| := abs_nonneg _
        have h3' : 0 ≤ deriv Q t ^ 2 / Q t := div_nonneg (sq_nonneg _) h1'
        linarith
      simpa [Real.norm_eq_abs, abs_of_nonneg h1] using hM₀ t ht_mem
    have hrpow_le : |t| ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg t) ht_le (by norm_num)
    have hexp_ge : 1 ≤ Real.exp (c * R ^ (3 / 2 : ℝ)) * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc F t ≤ max M₀ 1 := hFt_le.trans (le_max_left _ _)
      _ ≤ max M₀ 1 * (Real.exp (c * R ^ (3 / 2 : ℝ)) * Real.exp (-c * |t| ^ (3 / 2 : ℝ))) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = C_small * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by dsimp only [C_small]; ring
      _ ≤ max C_small C_large * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have ht1 : 1 ≤ |t| := ((le_max_left 1 (2 * airyMinimaxConst + 2 * α)).trans ht_gt.le)
    have ht_ge2 : 2 * airyMinimaxConst + 2 * α ≤ |t| :=
      (le_max_right 1 (2 * airyMinimaxConst + 2 * α)).trans ht_gt.le
    let z : ℝ := (|t| - airyMinimaxConst) / α
    have hz_ge_half : |t| / (2 * α) ≤ z := by
      dsimp only [z]
      rw [div_le_div_iff₀ (by positivity) hα_pos]
      have hC_nonneg : 0 ≤ airyMinimaxConst := airyMinimaxConst_pos.le
      nlinarith
    have hz1 : 1 ≤ z := by
      have h1 : 1 ≤ |t| / (2 * α) := by
        rw [one_le_div (by positivity)]
        linarith [airyMinimaxConst_pos]
      exact h1.trans hz_ge_half
    have hz_pos : 0 < z := zero_lt_one.trans_le hz1
    have hAi_bd : Real.airyAi z ≤ CAi * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by
      have h1 := hAi_str z hz1
      rw [abs_of_pos (Real.airyAi_pos_of_nonneg hz_pos.le)] at h1
      have hz_rpow_le : z ^ (-1 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num)
      have hz32 : (|t| / (2 * α)) ^ (3 / 2 : ℝ) ≤ z ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hz_ge_half (by norm_num)
      have harg_pow : (|t| / (2 * α)) ^ (3 / 2 : ℝ) =
          (2 * α) ^ (-3 / 2 : ℝ) * |t| ^ (3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg t) (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, mul_comm]
      have hexp_le : Real.exp (-(2 / 3) * z ^ (3 / 2 : ℝ)) ≤
          Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        dsimp only [c]
        rw [harg_pow] at hz32
        linarith
      calc Real.airyAi z
          ≤ CAi * z ^ (-1 / 4 : ℝ) * Real.exp (-(2 / 3) * z ^ (3 / 2 : ℝ)) := h1
        _ ≤ CAi * 1 * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz_rpow_le hCAi_pos.le) hexp_le
              (Real.exp_pos _).le (by positivity)
        _ = CAi * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by ring
    have hQ_bd : Q t ≤ (A * CAi) ^ 2 * Real.exp (-(2 * c) * |t| ^ (3 / 2 : ℝ)) := by
      have hphi : airyGroundState t = A * Real.airyAi z := airyGroundState_eq_airyAi t
      have hphi_le : airyGroundState t ≤ A * CAi * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by
        rw [hphi]
        exact (mul_le_mul_of_nonneg_left hAi_bd hA_pos.le).trans_eq (by ring)
      have hphi_sq : airyGroundState t ^ 2 ≤
          (A * CAi * Real.exp (-c * |t| ^ (3 / 2 : ℝ))) ^ 2 := by
        have h0 := (airyGroundState_pos t).le
        nlinarith
      calc Q t = airyGroundState t ^ 2 := rfl
        _ ≤ (A * CAi * Real.exp (-c * |t| ^ (3 / 2 : ℝ))) ^ 2 := hphi_sq
        _ = (A * CAi) ^ 2 * Real.exp (-(2 * c) * |t| ^ (3 / 2 : ℝ)) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            ring_nf
    have hd_abs : |deriv airyGroundState t| = A * α⁻¹ * |deriv Real.airyAi z| := by
      have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at ht1; linarith
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · have hev : airyGroundState =ᶠ[𝓝 t]
            fun x ↦ A * Real.airyAi ((-x - airyMinimaxConst) / α) := by
          filter_upwards [eventually_lt_nhds ht_neg] with x hx
          rw [airyGroundState_eq_airyAi x, abs_of_neg hx]
        have hlin : HasDerivAt (fun x : ℝ ↦ (-x - airyMinimaxConst) / α) (-α⁻¹) t := by
          have h1 := ((hasDerivAt_neg t).sub_const airyMinimaxConst).div_const α
          simpa [div_eq_mul_inv] using h1
        have hcomp := (((Real.differentiable_airyAi _).hasDerivAt.comp t hlin).const_mul A)
          |>.congr_of_eventuallyEq hev
        have hz_neg : (-t - airyMinimaxConst) / α = z := by
          dsimp only [z]; rw [abs_of_neg ht_neg]
        rw [hcomp.deriv, hz_neg, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), abs_of_pos normConst_quarter_one_pos,
          abs_of_pos (inv_pos.mpr hα_pos)]
        dsimp only [A]
        ring
      · have hev : airyGroundState =ᶠ[𝓝 t]
            fun x ↦ A * Real.airyAi ((x - airyMinimaxConst) / α) := by
          filter_upwards [eventually_gt_nhds ht_pos] with x hx
          rw [airyGroundState_eq_airyAi x, abs_of_pos hx]
        have hlin : HasDerivAt (fun x : ℝ ↦ (x - airyMinimaxConst) / α) α⁻¹ t := by
          have h1 := ((hasDerivAt_id t).sub_const airyMinimaxConst).div_const α
          simpa [div_eq_mul_inv] using h1
        have hcomp := (((Real.differentiable_airyAi _).hasDerivAt.comp t hlin).const_mul A)
          |>.congr_of_eventuallyEq hev
        have hz_pos_eq : (t - airyMinimaxConst) / α = z := by
          dsimp only [z]; rw [abs_of_pos ht_pos]
        rw [hcomp.deriv, hz_pos_eq, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), abs_of_pos normConst_quarter_one_pos,
          abs_of_pos (inv_pos.mpr hα_pos)]
        dsimp only [A]
        ring
    have hh_bd : |airyShrinkage t| ≤ Ch * |t| ^ (3 / 4 : ℝ) := by
      have hh_eq : |airyShrinkage t| =
          2 * α⁻¹ * (-deriv Real.airyAi z / Real.airyAi z) := by
        rw [airyShrinkage_def, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          hd_abs, airyGroundState_eq_airyAi t]
        change 2 * (A * α⁻¹ * |deriv Real.airyAi z|) / |A * Real.airyAi z| = _
        rw [abs_mul, abs_of_pos hA_pos, abs_of_pos (Real.airyAi_pos_of_nonneg hz_pos.le),
          abs_of_neg (Real.deriv_airyAi_neg_of_nonneg hz_pos.le)]
        field_simp [hA_pos.ne']
      have hratio := Real.neg_deriv_airyAi_div_airyAi_le_add_inv hz_pos
      have hinv_le : 1 / (2 * z) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hz_le : z ≤ |t| / α := by
        dsimp only [z]
        exact div_le_div_of_nonneg_right (by linarith [airyMinimaxConst_pos]) hα_pos.le
      have hsqrt_z : Real.sqrt z ≤ Real.sqrt |t| / Real.sqrt α := by
        calc Real.sqrt z ≤ Real.sqrt (|t| / α) := Real.sqrt_le_sqrt hz_le
          _ = Real.sqrt |t| / Real.sqrt α := Real.sqrt_div (abs_nonneg t) α
      have h1_le : 1 ≤ |t| ^ (3 / 4 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
      have hsqrt_le : Real.sqrt |t| ≤ |t| ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      have hbracket : -deriv Real.airyAi z / Real.airyAi z ≤
          (1 / Real.sqrt α + 1) * |t| ^ (3 / 4 : ℝ) := by
        calc -deriv Real.airyAi z / Real.airyAi z
            ≤ Real.sqrt z + 1 / (2 * z) := hratio
          _ ≤ Real.sqrt |t| / Real.sqrt α + 1 := by linarith
          _ = (1 / Real.sqrt α) * Real.sqrt |t| + 1 := by ring
          _ ≤ (1 / Real.sqrt α) * |t| ^ (3 / 4 : ℝ) + |t| ^ (3 / 4 : ℝ) := by
              have hsqrtα : 0 ≤ 1 / Real.sqrt α := by positivity
              nlinarith
          _ = (1 / Real.sqrt α + 1) * |t| ^ (3 / 4 : ℝ) := by ring
      rw [hh_eq]
      dsimp only [Ch]
      calc 2 * α⁻¹ * (-deriv Real.airyAi z / Real.airyAi z)
          ≤ 2 * α⁻¹ * ((1 / Real.sqrt α + 1) * |t| ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hbracket (by positivity)
        _ = 2 * α⁻¹ * (1 / Real.sqrt α + 1) * |t| ^ (3 / 4 : ℝ) := by ring
    have hF_eq : F t = (1 + |airyShrinkage t| + airyShrinkage t ^ 2) * Q t := by
      have hdQ_eq : deriv Q t = -airyShrinkage t * Q t := by
        rw [hQ_deriv, airyShrinkage_def]
        have hphi_ne : airyGroundState t ≠ 0 := (airyGroundState_pos t).ne'
        dsimp only [Q]
        field_simp [hphi_ne]
      have hdQ_abs : |deriv Q t| = |airyShrinkage t| * Q t := by
        rw [hdQ_eq, abs_mul, abs_neg, abs_of_pos (hQ_pos t)]
      have hdQ_div : deriv Q t ^ 2 / Q t = airyShrinkage t ^ 2 * Q t := by
        rw [hdQ_eq]
        have hQ_ne : Q t ≠ 0 := (hQ_pos t).ne'
        field_simp [hQ_ne]
      dsimp only [F]
      rw [hdQ_abs, hdQ_div]
      ring
    have hu32_ge1 : 1 ≤ |t| ^ (3 / 2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have hu34_le : |t| ^ (3 / 4 : ℝ) ≤ |t| ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hu34_sq : (|t| ^ (3 / 4 : ℝ)) ^ 2 = |t| ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg t)]
      norm_num
    have hpoly : 1 + |airyShrinkage t| + airyShrinkage t ^ 2 ≤
        (1 + Ch + Ch ^ 2) * |t| ^ (3 / 2 : ℝ) := by
      have hh_sq : airyShrinkage t ^ 2 ≤ Ch ^ 2 * |t| ^ (3 / 2 : ℝ) := by
        have h1 : |airyShrinkage t| ^ 2 ≤ (Ch * |t| ^ (3 / 4 : ℝ)) ^ 2 := by
          nlinarith [abs_nonneg (airyShrinkage t)]
        rw [sq_abs, mul_pow, hu34_sq] at h1
        exact h1
      calc 1 + |airyShrinkage t| + airyShrinkage t ^ 2
          ≤ |t| ^ (3 / 2 : ℝ) + Ch * |t| ^ (3 / 2 : ℝ) + Ch ^ 2 * |t| ^ (3 / 2 : ℝ) := by
            have h1 : Ch * |t| ^ (3 / 4 : ℝ) ≤ Ch * |t| ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hu34_le hCh_pos.le
            linarith
        _ = (1 + Ch + Ch ^ 2) * |t| ^ (3 / 2 : ℝ) := by ring
    have hexp_abs : |t| ^ (3 / 2 : ℝ) * Real.exp (-(2 * c) * |t| ^ (3 / 2 : ℝ)) ≤
        (1 / c) * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by
      have hc_lin : c * |t| ^ (3 / 2 : ℝ) ≤ Real.exp (c * |t| ^ (3 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (c * |t| ^ (3 / 2 : ℝ))]
      have hdiv : |t| ^ (3 / 2 : ℝ) ≤ (1 / c) * Real.exp (c * |t| ^ (3 / 2 : ℝ)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hc_pos]
        linarith
      calc |t| ^ (3 / 2 : ℝ) * Real.exp (-(2 * c) * |t| ^ (3 / 2 : ℝ))
          ≤ (1 / c) * Real.exp (c * |t| ^ (3 / 2 : ℝ)) *
              Real.exp (-(2 * c) * |t| ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
        _ = (1 / c) * (Real.exp (c * |t| ^ (3 / 2 : ℝ)) *
              Real.exp (-(2 * c) * |t| ^ (3 / 2 : ℝ))) := by ring
        _ = (1 / c) * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    calc F t = (1 + |airyShrinkage t| + airyShrinkage t ^ 2) * Q t := hF_eq
      _ ≤ ((1 + Ch + Ch ^ 2) * |t| ^ (3 / 2 : ℝ)) *
            ((A * CAi) ^ 2 * Real.exp (-(2 * c) * |t| ^ (3 / 2 : ℝ))) :=
          mul_le_mul hpoly hQ_bd (hQ_pos t).le (by positivity)
      _ = (A * CAi) ^ 2 * (1 + Ch + Ch ^ 2) *
            (|t| ^ (3 / 2 : ℝ) * Real.exp (-(2 * c) * |t| ^ (3 / 2 : ℝ))) := by ring
      _ ≤ (A * CAi) ^ 2 * (1 + Ch + Ch ^ 2) *
            ((1 / c) * Real.exp (-c * |t| ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_abs (by positivity)
      _ = C_large * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by dsimp only [C_large]; ring
      _ ≤ max C_small C_large * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ### Proposition 2: Properties of `airyShrinkage` (`h_A`) -/

/-- Oddness of `h_A`: `h_A(-t) = -h_A(t)`. -/
theorem airyShrinkage_odd (t : ℝ) : airyShrinkage (-t) = -airyShrinkage t := by
  rw [airyShrinkage_def, airyShrinkage_def, deriv_airyGroundState_neg, airyGroundState_even]
  ring

/-- Vanishing of `h_A` at the origin: `h_A(0) = 0`. -/
@[simp]
theorem airyShrinkage_zero : airyShrinkage 0 = 0 := by
  have h := airyShrinkage_odd 0
  rw [neg_zero] at h
  linarith

/-- Nonnegative half-line representation of `h_A` via `Real.airyLogDeriv`:
for `0 ≤ t`, `h_A(t) = -2 * 4^{-1/3} * airyLogDeriv ((t - C_A) / 4^{1/3})`. -/
theorem airyShrinkage_eq_airyLogDeriv_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    airyShrinkage t =
      -2 * (4 : ℝ) ^ (-1 / 3 : ℝ) *
        Real.airyLogDeriv ((t - airyMinimaxConst) / (4 : ℝ) ^ (1 / 3 : ℝ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have harg : (0 - airyMinimaxConst) / (4 : ℝ) ^ (1 / 3 : ℝ) = -Real.derivAiryAiNegZero 1 := by
      rw [arg_shift_eq, mul_zero, zero_sub]
    rw [airyShrinkage_zero, harg, Real.airyLogDeriv_neg_derivAiryAiNegZero_one, mul_zero]
  · let A : ℝ := Real.sqrt 2 * Real.airySchrodingerNormConst (1 / 4) 1
    let α : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
    have hA_ne : A ≠ 0 := airyGroundState_prefactor_pos.ne'
    have hev : airyGroundState =ᶠ[𝓝 t]
        fun x ↦ A * Real.airyAi ((x - airyMinimaxConst) / α) := by
      filter_upwards [eventually_gt_nhds ht_pos] with x hx
      rw [airyGroundState_eq_airyAi x, abs_of_pos hx]
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - airyMinimaxConst) / α) α⁻¹ t := by
      have h1 := ((hasDerivAt_id t).sub_const airyMinimaxConst).div_const α
      simpa [div_eq_mul_inv] using h1
    have hcomp := (((Real.differentiable_airyAi _).hasDerivAt.comp t hlin).const_mul A)
      |>.congr_of_eventuallyEq hev
    rw [airyShrinkage_def, hcomp.deriv, airyGroundState_eq_airyAi t, abs_of_pos ht_pos,
      Real.airyLogDeriv_def]
    dsimp only [A, α]
    rw [← rpow_neg_one_third_eq]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    have hnc : Real.airySchrodingerNormConst (1 / 4) 1 ≠ 0 := normConst_quarter_one_pos.ne'
    field_simp [hsq2, hnc]

/-- Strict positivity of `h_A(t)` for `0 < t`. -/
theorem airyShrinkage_pos {t : ℝ} (ht : 0 < t) : 0 < airyShrinkage t := by
  rw [airyShrinkage_eq_airyLogDeriv_of_nonneg ht.le]
  have hz : -Real.derivAiryAiNegZero 1 < (t - airyMinimaxConst) / (4 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [arg_shift_eq]
    have hpos : 0 < (4 : ℝ) ^ (-1 / 3 : ℝ) * t := mul_pos (by positivity) ht
    linarith
  have hlog_neg := Real.airyLogDeriv_neg_of_gt_neg_derivAiryAiNegZero_one hz
  have hc_neg : -2 * (4 : ℝ) ^ (-1 / 3 : ℝ) < 0 := by
    linarith [(by positivity : (0 : ℝ) < 2 * (4 : ℝ) ^ (-1 / 3 : ℝ))]
  exact mul_pos_of_neg_of_neg hc_neg hlog_neg

/-- Nonnegativity of `h_A(t)` for `0 ≤ t`. -/
theorem airyShrinkage_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ airyShrinkage t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact (airyShrinkage_pos ht_pos).le

/-- The shrinkage function `h_A` is `C^1` on `ℝ`. -/
theorem contDiff_airyShrinkage : ContDiff ℝ 1 airyShrinkage := by
  have hfn : airyShrinkage =
      (fun t : ℝ ↦ -2 * deriv airyGroundState t) / airyGroundState := by
    ext t
    rw [airyShrinkage_def]
    rfl
  rw [hfn]
  exact (contDiff_const.mul contDiff_deriv_airyGroundState).div
    (contDiff_airyGroundState.of_le (by norm_num))
    fun t ↦ (airyGroundState_pos t).ne'

/-- The shrinkage function `h_A` is differentiable on `ℝ`. -/
theorem differentiable_airyShrinkage : Differentiable ℝ airyShrinkage :=
  contDiff_airyShrinkage.differentiable (by simp)

/-- The shrinkage function `h_A` is continuous on `ℝ`. -/
theorem continuous_airyShrinkage : Continuous airyShrinkage :=
  contDiff_airyShrinkage.continuous

/-- The first derivative `h_A'` is continuous on `ℝ`. -/
theorem continuous_deriv_airyShrinkage : Continuous (deriv airyShrinkage) :=
  (contDiff_one_iff_deriv.mp contDiff_airyShrinkage).2

/-- Evenness of `h_A'`: `h_A'(-t) = h_A'(t)`. -/
theorem deriv_airyShrinkage_even (t : ℝ) :
    deriv airyShrinkage (-t) = deriv airyShrinkage t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ airyShrinkage (-x))
      (-deriv airyShrinkage (-t)) t := by
    refine (((differentiable_airyShrinkage (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have h2 : HasDerivAt (fun x : ℝ ↦ airyShrinkage (-x)) (-deriv airyShrinkage t) t := by
    have hd := (differentiable_airyShrinkage t).hasDerivAt.neg
    exact hd.congr_of_eventuallyEq (Eventually.of_forall airyShrinkage_odd)
  linarith [h1.unique h2]

/-- Riccati differential equation for `h_A`: `h_A(t)^2 - 2 h_A'(t) - |t| = -C_A` for all `t : ℝ`.
-/
theorem airyShrinkage_ode (t : ℝ) :
    airyShrinkage t ^ 2 - 2 * deriv airyShrinkage t - |t| = -airyMinimaxConst := by
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * deriv airyGroundState x)
      (-2 * deriv (deriv airyGroundState) t) t :=
    (differentiable_deriv_airyGroundState t).hasDerivAt.const_mul (-2)
  have hden : HasDerivAt airyGroundState (deriv airyGroundState t) t :=
    (differentiable_airyGroundState t).hasDerivAt
  have hphi_ne : airyGroundState t ≠ 0 := (airyGroundState_pos t).ne'
  have hquot := (hnum.div hden hphi_ne).congr_of_eventuallyEq
    (Eventually.of_forall airyShrinkage_def)
  have hd_eq : deriv airyShrinkage t =
      -2 * deriv (deriv airyGroundState) t / airyGroundState t +
        (1 / 2 : ℝ) * airyShrinkage t ^ 2 := by
    rw [hquot.deriv, airyShrinkage_def]
    field_simp [hphi_ne]
    ring
  have hode := airyGroundState_ode t
  have hfrac :
      4 * deriv (deriv airyGroundState) t / airyGroundState t = |t| - airyMinimaxConst := by
    rw [div_eq_iff hphi_ne]
    linarith
  have hdiff : airyShrinkage t ^ 2 - 2 * deriv airyShrinkage t =
      4 * deriv (deriv airyGroundState) t / airyGroundState t := by
    rw [hd_eq]
    ring
  linarith

private lemma deriv_airyShrinkage_eq_deriv_airyLogDeriv_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    deriv airyShrinkage t =
      -2 * (4 : ℝ) ^ (-2 / 3 : ℝ) *
        deriv Real.airyLogDeriv ((t - airyMinimaxConst) / (4 : ℝ) ^ (1 / 3 : ℝ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have harg : (0 - airyMinimaxConst) / (4 : ℝ) ^ (1 / 3 : ℝ) = -Real.derivAiryAiNegZero 1 := by
      rw [arg_shift_eq, mul_zero, zero_sub]
    have hAi_ne : Real.airyAi (-Real.derivAiryAiNegZero 1) ≠ 0 :=
      (Real.airyAi_pos_of_ge_neg_derivAiryAiNegZero_one le_rfl).ne'
    have hode0 := airyShrinkage_ode 0
    rw [airyShrinkage_zero, abs_zero] at hode0
    rw [harg, Real.deriv_airyLogDeriv hAi_ne, Real.airyLogDeriv_neg_derivAiryAiNegZero_one]
    have hc : (4 : ℝ) ^ (-2 / 3 : ℝ) * Real.derivAiryAiNegZero 1 =
        (4 : ℝ) ^ (-1 : ℝ) * airyMinimaxConst := by
      rw [airyMinimaxConst_def, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      norm_num
    rw [show -2 * (4 : ℝ) ^ (-2 / 3 : ℝ) * (-Real.derivAiryAiNegZero 1 - 0 ^ 2) =
        2 * ((4 : ℝ) ^ (-2 / 3 : ℝ) * Real.derivAiryAiNegZero 1) by ring, hc,
      Real.rpow_neg_one]
    linarith
  · let α : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
    let z : ℝ := (t - airyMinimaxConst) / α
    have hz : -Real.derivAiryAiNegZero 1 ≤ z := by
      dsimp only [z]
      rw [arg_shift_eq]
      linarith [mul_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ (-1 / 3 : ℝ)) ht_pos.le]
    have hAi_ne : Real.airyAi z ≠ 0 :=
      (Real.airyAi_pos_of_ge_neg_derivAiryAiNegZero_one hz).ne'
    have hlog := Real.hasDerivAt_airyLogDeriv hAi_ne
    have hlin :
        HasDerivAt (fun x : ℝ ↦ (x - airyMinimaxConst) / α) ((4 : ℝ) ^ (-1 / 3 : ℝ)) t := by
      have h1 := ((hasDerivAt_id t).sub_const airyMinimaxConst).div_const α
      refine h1.congr_deriv ?_
      dsimp only [α]
      rw [one_div, ← rpow_neg_one_third_eq]
    have hev : airyShrinkage =ᶠ[𝓝 t]
        fun x ↦ -2 * (4 : ℝ) ^ (-1 / 3 : ℝ) *
          Real.airyLogDeriv ((x - airyMinimaxConst) / α) := by
      filter_upwards [eventually_gt_nhds ht_pos] with x hx
      exact airyShrinkage_eq_airyLogDeriv_of_nonneg hx.le
    have hcomp := ((hlog.comp t hlin).const_mul (-2 * (4 : ℝ) ^ (-1 / 3 : ℝ)))
      |>.congr_of_eventuallyEq hev
    rw [hcomp.deriv, ← hlog.deriv]
    have hpow := rpow_neg_one_third_sq
    linear_combination (-2 * deriv Real.airyLogDeriv z) * hpow

/-- Uniform square-root growth bound for `h_A` and inverse-square-root decay bound for `h_A'`:
`∃ K > 0, ∀ t, |h_A(t)| ≤ K (1 + √|t|) ∧ |h_A'(t)| ≤ K / (1 + √|t|)`. -/
theorem exists_airyShrinkage_bounds :
    ∃ K > 0, ∀ t : ℝ,
      |airyShrinkage t| ≤ K * (1 + Real.sqrt |t|) ∧
        |deriv airyShrinkage t| ≤ K / (1 + Real.sqrt |t|) := by
  obtain ⟨K1, hK1_pos, hbd1⟩ := Real.exists_abs_airyLogDeriv_le_one_add_sqrt
  obtain ⟨K2, hK2_pos, hbd2⟩ := Real.exists_abs_deriv_airyLogDeriv_le_div_one_add_sqrt
  let α : ℝ := (4 : ℝ) ^ (-1 / 3 : ℝ)
  have hα_pos : 0 < α := by positivity
  let a1 : ℝ := Real.derivAiryAiNegZero 1
  have ha1_pos : 0 < a1 := Real.derivAiryAiNegZero_pos le_rfl
  let C_up : ℝ := max (1 + Real.sqrt a1) (Real.sqrt α)
  have hCup_pos : 0 < C_up := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_dn : ℝ := max (1 + Real.sqrt (2 * a1 / α)) (Real.sqrt (2 / α))
  have hCdn_pos : 0 < C_dn := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let K : ℝ := max (2 * α * K1 * C_up) (2 * (4 : ℝ) ^ (-2 / 3 : ℝ) * K2 * C_dn)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, fun t ↦ ?_⟩
  have h_nonneg : ∀ u ≥ (0 : ℝ),
      |airyShrinkage u| ≤ K * (1 + Real.sqrt u) ∧
        |deriv airyShrinkage u| ≤ K / (1 + Real.sqrt u) := fun u hu ↦ by
    let x : ℝ := (u - airyMinimaxConst) / (4 : ℝ) ^ (1 / 3 : ℝ)
    have hx_ge : -a1 ≤ x := by
      dsimp only [x, a1]; rw [arg_shift_eq]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (-1 / 3 : ℝ)) hu]
    have hx_eq : x = α * u - a1 := by dsimp only [x, α, a1]; rw [arg_shift_eq]
    have hsq_up : 1 + Real.sqrt |x| ≤ C_up * (1 + Real.sqrt u) := by
      have habsx : |x| ≤ α * u + a1 := by
        rw [hx_eq, abs_le]
        exact ⟨by linarith [mul_nonneg hα_pos.le hu], by linarith⟩
      have hsqrt_sum : Real.sqrt (α * u + a1) ≤ Real.sqrt α * Real.sqrt u + Real.sqrt a1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [add_pow_two, mul_pow, Real.sq_sqrt hα_pos.le,
          Real.sq_sqrt hu, Real.sq_sqrt ha1_pos.le]
        linarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg α) (Real.sqrt_nonneg u))
          (Real.sqrt_nonneg a1)]
      have hsqrt_x : Real.sqrt |x| ≤ Real.sqrt α * Real.sqrt u + Real.sqrt a1 :=
        (Real.sqrt_le_sqrt habsx).trans hsqrt_sum
      calc 1 + Real.sqrt |x| ≤ (1 + Real.sqrt a1) + Real.sqrt α * Real.sqrt u := by linarith
        _ ≤ C_up * 1 + C_up * Real.sqrt u :=
            add_le_add (by linarith [le_max_left (1 + Real.sqrt a1) (Real.sqrt α)])
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg u))
        _ = C_up * (1 + Real.sqrt u) := by ring
    have hsq_dn : 1 + Real.sqrt u ≤ C_dn * (1 + Real.sqrt |x|) := by
      rcases le_or_gt u (2 * a1 / α) with hu_small | hu_large
      · have h1 : 1 + Real.sqrt u ≤ 1 + Real.sqrt (2 * a1 / α) :=
          add_le_add_right (Real.sqrt_le_sqrt hu_small) 1
        have h2 : 1 ≤ 1 + Real.sqrt |x| := by linarith [Real.sqrt_nonneg |x|]
        calc 1 + Real.sqrt u ≤ C_dn * 1 :=
              h1.trans (by
                linarith [le_max_left (1 + Real.sqrt (2 * a1 / α)) (Real.sqrt (2 / α))])
          _ ≤ C_dn * (1 + Real.sqrt |x|) := mul_le_mul_of_nonneg_left h2 hCdn_pos.le
      · have hx_pos : (α / 2) * u ≤ |x| := by
          have h1 : a1 < (α / 2) * u := by
            rw [div_lt_iff₀ hα_pos] at hu_large
            linarith
          have h2 : (α / 2) * u ≤ x := by rw [hx_eq]; linarith
          exact h2.trans (le_abs_self x)
        have hsq_x : Real.sqrt (α / 2) * Real.sqrt u ≤ Real.sqrt |x| := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hx_pos
        have hsq_u : Real.sqrt u ≤ Real.sqrt (2 / α) * Real.sqrt |x| := by
          have hmul : Real.sqrt (2 / α) * Real.sqrt (α / 2) = 1 := by
            rw [← Real.sqrt_mul (by positivity),
              show (2 / α) * (α / 2) = 1 by field_simp [hα_pos.ne'], Real.sqrt_one]
          calc Real.sqrt u = Real.sqrt (2 / α) * (Real.sqrt (α / 2) * Real.sqrt u) := by
                rw [← mul_assoc, hmul, one_mul]
            _ ≤ Real.sqrt (2 / α) * Real.sqrt |x| :=
                mul_le_mul_of_nonneg_left hsq_x (Real.sqrt_nonneg _)
        have h1_le_Cdn : 1 ≤ C_dn :=
          (by linarith [Real.sqrt_nonneg (2 * a1 / α)] : 1 ≤ 1 + Real.sqrt (2 * a1 / α)).trans
            (le_max_left _ _)
        calc 1 + Real.sqrt u ≤ C_dn * 1 + C_dn * Real.sqrt |x| :=
              add_le_add (by linarith)
                (hsq_u.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
          _ = C_dn * (1 + Real.sqrt |x|) := by ring
    refine ⟨?_, ?_⟩
    · rw [airyShrinkage_eq_airyLogDeriv_of_nonneg hu, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hα_pos]
      calc 2 * α * |Real.airyLogDeriv x|
          ≤ 2 * α * (K1 * (1 + Real.sqrt |x|)) :=
            mul_le_mul_of_nonneg_left (hbd1 x hx_ge) (by positivity)
        _ ≤ 2 * α * (K1 * (C_up * (1 + Real.sqrt u))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq_up hK1_pos.le) (by positivity)
        _ = (2 * α * K1 * C_up) * (1 + Real.sqrt u) := by ring
        _ ≤ K * (1 + Real.sqrt u) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [deriv_airyShrinkage_eq_deriv_airyLogDeriv_of_nonneg hu, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (-2 / 3 : ℝ))]
      have hden_pos : 0 < 1 + Real.sqrt |x| := by positivity
      have hden_u_pos : 0 < 1 + Real.sqrt u := by positivity
      have hinv : 1 / (1 + Real.sqrt |x|) ≤ C_dn / (1 + Real.sqrt u) := by
        rw [div_le_div_iff₀ hden_pos hden_u_pos]
        linarith
      calc 2 * (4 : ℝ) ^ (-2 / 3 : ℝ) * |deriv Real.airyLogDeriv x|
          ≤ 2 * (4 : ℝ) ^ (-2 / 3 : ℝ) * (K2 / (1 + Real.sqrt |x|)) :=
            mul_le_mul_of_nonneg_left (hbd2 x hx_ge) (by positivity)
        _ = 2 * (4 : ℝ) ^ (-2 / 3 : ℝ) * K2 * (1 / (1 + Real.sqrt |x|)) := by ring
        _ ≤ 2 * (4 : ℝ) ^ (-2 / 3 : ℝ) * K2 * (C_dn / (1 + Real.sqrt u)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (2 * (4 : ℝ) ^ (-2 / 3 : ℝ) * K2 * C_dn) / (1 + Real.sqrt u) := by ring
        _ ≤ K / (1 + Real.sqrt u) :=
            div_le_div_of_nonneg_right (le_max_right _ _) hden_u_pos.le
  obtain ⟨hb1, hb2⟩ := h_nonneg |t| (abs_nonneg t)
  have heq1 : |airyShrinkage t| = |airyShrinkage (|t|)| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, airyShrinkage_odd, abs_neg]
  have heq2 : |deriv airyShrinkage t| = |deriv airyShrinkage (|t|)| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, deriv_airyShrinkage_even]
  rw [heq1, heq2]
  exact ⟨hb1, hb2⟩

/-- Global Lipschitz continuity of `t ↦ h_A(t)^2` on `ℝ`. -/
theorem exists_lipschitz_airyShrinkage_sq :
    ∃ L : NNReal, LipschitzWith L (fun t : ℝ ↦ airyShrinkage t ^ 2) := by
  obtain ⟨K, hK_pos, hbd⟩ := exists_airyShrinkage_bounds
  let L : NNReal := ⟨2 * K ^ 2, by positivity⟩
  refine ⟨L, lipschitzWith_of_nnNorm_deriv_le (differentiable_airyShrinkage.pow 2) fun t ↦ ?_⟩
  have hd : deriv (fun x : ℝ ↦ airyShrinkage x ^ 2) t =
      2 * airyShrinkage t * deriv airyShrinkage t := by
    have h := ((differentiable_airyShrinkage t).hasDerivAt.pow 2).deriv
    exact h.trans (by simp)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, hd]
  obtain ⟨hb1, hb2⟩ := hbd t
  have hden : 0 < 1 + Real.sqrt |t| := by positivity
  calc |2 * airyShrinkage t * deriv airyShrinkage t|
      = 2 * |airyShrinkage t| * |deriv airyShrinkage t| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * (K * (1 + Real.sqrt |t|)) * (K / (1 + Real.sqrt |t|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by norm_num))
          hb2 (abs_nonneg _) (by positivity)
    _ = 2 * K ^ 2 := by field_simp [hden.ne']
    _ = (L : ℝ) := rfl

/-- Global Lipschitz continuity of `deriv h_A` on `ℝ`. -/
theorem exists_lipschitz_deriv_airyShrinkage :
    ∃ L : NNReal, LipschitzWith L (deriv airyShrinkage) := by
  obtain ⟨K, hK_pos, hbd⟩ := exists_airyShrinkage_bounds
  let gPos : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (airyShrinkage u ^ 2 - u + airyMinimaxConst)
  have hgPos_diff : Differentiable ℝ gPos :=
    (((differentiable_airyShrinkage.pow 2).sub differentiable_id).add_const _).const_mul _
  let L : NNReal := ⟨K ^ 2 + 1 / 2, by positivity⟩
  have hgPos_lip : LipschitzWith L gPos := by
    refine lipschitzWith_of_nnNorm_deriv_le hgPos_diff fun u ↦ ?_
    have hd : deriv gPos u = airyShrinkage u * deriv airyShrinkage u - 1 / 2 := by
      have hsq := (differentiable_airyShrinkage u).hasDerivAt.pow 2
      have hsub := hsq.sub (hasDerivAt_id u)
      have hadd := hsub.add_const airyMinimaxConst
      have hmul := hadd.const_mul (1 / 2 : ℝ)
      simpa [gPos, Nat.cast_ofNat, pow_one] using hmul.deriv.trans (by ring)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, hd]
    obtain ⟨hb1, hb2⟩ := hbd u
    have hden : 0 < 1 + Real.sqrt |u| := by positivity
    have hprod : |airyShrinkage u * deriv airyShrinkage u| ≤ K ^ 2 := by
      rw [abs_mul]
      calc |airyShrinkage u| * |deriv airyShrinkage u|
          ≤ (K * (1 + Real.sqrt |u|)) * (K / (1 + Real.sqrt |u|)) :=
            mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
        _ = K ^ 2 := by field_simp [hden.ne']
    calc |airyShrinkage u * deriv airyShrinkage u - 1 / 2|
        ≤ |airyShrinkage u * deriv airyShrinkage u| + |1 / 2| := abs_sub _ _
      _ ≤ K ^ 2 + 1 / 2 := by norm_num at *; linarith
      _ = (L : ℝ) := rfl
  have hderiv_eq : ∀ t : ℝ, deriv airyShrinkage t = gPos |t| := fun t ↦ by
    have hode := airyShrinkage_ode t
    have hsq_abs : airyShrinkage |t| ^ 2 = airyShrinkage t ^ 2 := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, airyShrinkage_odd, neg_sq]
    dsimp only [gPos]
    rw [hsq_abs]
    linarith
  refine ⟨L, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  rw [hderiv_eq x, hderiv_eq y]
  calc dist (gPos |x|) (gPos |y|)
      ≤ (L : ℝ) * dist |x| |y| := hgPos_lip.dist_le_mul |x| |y|
    _ ≤ (L : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) L.coe_nonneg

end Papers.arxiv_2608_13822
