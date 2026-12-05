module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.ThermodynamicIdentities

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exact Zero-Coupling Ideal Paramagnet Functions and Validation Identities

Exact $J = 0$ partition factorization, homogeneous product Bernoulli Gibbs measure, closed-form
ideal-paramagnet thermodynamic functions (`idealParamagnetMag`, `idealParamagnetSusc`,
`idealParamagnetEnergy`, `idealParamagnetSpecHeat`), their parity and derivative identities, and
exact finite-volume validation theorems matching the zero-coupling Ising model
(`arXiv:2607.16735v1`, `manuscript_v6.0.tex`, Validation section, `lines 909–922`).

## Main declarations

- **Closed-form ideal-paramagnet functions & calculus**: `idealParamagnetMag`,
  `idealParamagnetSusc`, `idealParamagnetEnergy`, `idealParamagnetSpecHeat`,
  `idealParamagnetMag_neg_field`, `idealParamagnetSusc_neg_field`,
  `idealParamagnetEnergy_neg_field`, `idealParamagnetSpecHeat_neg_field`,
  `abs_idealParamagnetMag_lt_one`, `hasDerivAt_idealParamagnetMag_field`,
  `hasDerivAt_idealParamagnetEnergy_beta`, `neg_beta_sq_mul_deriv_idealParamagnetEnergy_beta`.
- **Exact $J = 0$ Ising-model factorization and Gibbs law**: `isingPartition_zero_coupling`,
  `isingGibbsMeasure_zero_coupling`, `isingFreeEnergyPerSpin_zero_coupling`,
  `isingExpect_meanSpin_zero_coupling`, `isingSusceptibilityPerSpin_zero_coupling`,
  `isingExpect_energyPerSpin_zero_coupling`, `isingSpecificHeatPerSpin_zero_coupling`.
- **Ideal-paramagnet validation bridges**:
  `isingExpect_meanSpin_zero_coupling_eq_idealParamagnetMag`,
  `isingSusceptibilityPerSpin_zero_coupling_eq_idealParamagnetSusc`,
  `isingExpect_energyPerSpin_zero_coupling_eq_idealParamagnetEnergy`,
  `isingSpecificHeatPerSpin_zero_coupling_eq_idealParamagnetSpecHeat`.

## Source correspondence

In `manuscript_v6.0.tex`:
- Validation Section (`lines 909–922`):
  - Magnetization $\mathcal{M}_{J=0} = \tanh(\beta H)$ (`line 911`): `idealParamagnetMag`,
    `isingExpect_meanSpin_zero_coupling`,
    `isingExpect_meanSpin_zero_coupling_eq_idealParamagnetMag`.
  - Susceptibility $\chi_{J=0} = \beta\,\mathrm{sech}^2(\beta H)$ (`line 914`):
    `idealParamagnetSusc`, `hasDerivAt_idealParamagnetMag_field`,
    `isingSusceptibilityPerSpin_zero_coupling`,
    `isingSusceptibilityPerSpin_zero_coupling_eq_idealParamagnetSusc`.
  - Internal energy $U_{J=0} = -H \tanh(\beta H)$ (`line 917`): `idealParamagnetEnergy`,
    `isingExpect_energyPerSpin_zero_coupling`,
    `isingExpect_energyPerSpin_zero_coupling_eq_idealParamagnetEnergy`.
  - Specific heat $C_{J=0} = (\beta H)^2\,\mathrm{sech}^2(\beta H)$ (`line 921`):
    `idealParamagnetSpecHeat`, `hasDerivAt_idealParamagnetEnergy_beta`,
    `isingSpecificHeatPerSpin_zero_coupling`,
    `isingSpecificHeatPerSpin_zero_coupling_eq_idealParamagnetSpecHeat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open ProbabilityTheory Finset Matrix MeasureTheory
open scoped ENNReal NNReal

/-! ### Closed-form ideal-paramagnet thermodynamic functions -/

section ClosedFormIdealParamagnet

/-- Ideal-paramagnet magnetization per spin $\mathcal{M}_{J=0}(\beta, H) = \tanh(\beta H)$. -/
noncomputable def idealParamagnetMag (β H : ℝ) : ℝ := Real.tanh (β * H)

/-- Definitional unfolding of `idealParamagnetMag`. -/
theorem idealParamagnetMag_def (β H : ℝ) :
    idealParamagnetMag β H = Real.tanh (β * H) := rfl

/-- Ideal-paramagnet magnetic susceptibility per spin
$\chi_{J=0}(\beta, H) = \beta\,\mathrm{sech}^2(\beta H) = \beta / \cosh^2(\beta H)$. -/
noncomputable def idealParamagnetSusc (β H : ℝ) : ℝ := β / Real.cosh (β * H) ^ 2

/-- Definitional unfolding of `idealParamagnetSusc`. -/
theorem idealParamagnetSusc_def (β H : ℝ) :
    idealParamagnetSusc β H = β / Real.cosh (β * H) ^ 2 := rfl

/-- Ideal-paramagnet internal energy per spin
$U_{J=0}(\beta, H) = -H \tanh(\beta H)$. -/
noncomputable def idealParamagnetEnergy (β H : ℝ) : ℝ := -H * Real.tanh (β * H)

/-- Definitional unfolding of `idealParamagnetEnergy`. -/
theorem idealParamagnetEnergy_def (β H : ℝ) :
    idealParamagnetEnergy β H = -H * Real.tanh (β * H) := rfl

/-- Ideal-paramagnet specific heat per spin
$C_{J=0}(\beta, H) = (\beta H)^2\,\mathrm{sech}^2(\beta H) = (\beta H)^2 / \cosh^2(\beta H)$. -/
noncomputable def idealParamagnetSpecHeat (β H : ℝ) : ℝ := (β * H) ^ 2 / Real.cosh (β * H) ^ 2

/-- Definitional unfolding of `idealParamagnetSpecHeat`. -/
theorem idealParamagnetSpecHeat_def (β H : ℝ) :
    idealParamagnetSpecHeat β H = (β * H) ^ 2 / Real.cosh (β * H) ^ 2 := rfl

@[simp, grind =]
theorem idealParamagnetMag_zero_field (β : ℝ) : idealParamagnetMag β 0 = 0 := by
  simp [idealParamagnetMag_def]

@[simp, grind =]
theorem idealParamagnetMag_zero_beta (H : ℝ) : idealParamagnetMag 0 H = 0 := by
  simp [idealParamagnetMag_def]

@[simp, grind =]
theorem idealParamagnetSusc_zero_field (β : ℝ) : idealParamagnetSusc β 0 = β := by
  simp [idealParamagnetSusc_def]

@[simp, grind =]
theorem idealParamagnetSusc_zero_beta (H : ℝ) : idealParamagnetSusc 0 H = 0 := by
  simp [idealParamagnetSusc_def]

@[simp, grind =]
theorem idealParamagnetEnergy_zero_field (β : ℝ) : idealParamagnetEnergy β 0 = 0 := by
  simp [idealParamagnetEnergy_def]

@[simp, grind =]
theorem idealParamagnetEnergy_zero_beta (H : ℝ) : idealParamagnetEnergy 0 H = 0 := by
  simp [idealParamagnetEnergy_def]

@[simp, grind =]
theorem idealParamagnetSpecHeat_zero_field (β : ℝ) : idealParamagnetSpecHeat β 0 = 0 := by
  simp [idealParamagnetSpecHeat_def]

@[simp, grind =]
theorem idealParamagnetSpecHeat_zero_beta (H : ℝ) : idealParamagnetSpecHeat 0 H = 0 := by
  simp [idealParamagnetSpecHeat_def]

/-- Odd field-inversion parity of ideal-paramagnet magnetization:
$\mathcal{M}_{J=0}(\beta, -H) = -\mathcal{M}_{J=0}(\beta, H)$. -/
theorem idealParamagnetMag_neg_field (β H : ℝ) :
    idealParamagnetMag β (-H) = -idealParamagnetMag β H := by
  rw [idealParamagnetMag_def, idealParamagnetMag_def, mul_neg, Real.tanh_neg]

/-- Even field-inversion parity of ideal-paramagnet susceptibility:
$\chi_{J=0}(\beta, -H) = \chi_{J=0}(\beta, H)$. -/
theorem idealParamagnetSusc_neg_field (β H : ℝ) :
    idealParamagnetSusc β (-H) = idealParamagnetSusc β H := by
  rw [idealParamagnetSusc_def, idealParamagnetSusc_def, mul_neg, Real.cosh_neg]

/-- Even field-inversion parity of ideal-paramagnet internal energy:
$U_{J=0}(\beta, -H) = U_{J=0}(\beta, H)$. -/
theorem idealParamagnetEnergy_neg_field (β H : ℝ) :
    idealParamagnetEnergy β (-H) = idealParamagnetEnergy β H := by
  rw [idealParamagnetEnergy_def, idealParamagnetEnergy_def, mul_neg, Real.tanh_neg]
  ring

/-- Even field-inversion parity of ideal-paramagnet specific heat:
$C_{J=0}(\beta, -H) = C_{J=0}(\beta, H)$. -/
theorem idealParamagnetSpecHeat_neg_field (β H : ℝ) :
    idealParamagnetSpecHeat β (-H) = idealParamagnetSpecHeat β H := by
  rw [idealParamagnetSpecHeat_def, idealParamagnetSpecHeat_def, mul_neg, neg_sq, Real.cosh_neg]

/-- Strict saturation bound $|\mathcal{M}_{J=0}(\beta, H)| < 1$. -/
theorem abs_idealParamagnetMag_lt_one (β H : ℝ) : |idealParamagnetMag β H| < 1 := by
  rw [idealParamagnetMag_def]
  exact Real.abs_tanh_lt_one (β * H)

/-- Nonnegativity of ideal-paramagnet susceptibility for $\beta \ge 0$. -/
theorem idealParamagnetSusc_nonneg {β : ℝ} (hβ : 0 ≤ β) (H : ℝ) :
    0 ≤ idealParamagnetSusc β H := by
  rw [idealParamagnetSusc_def]
  positivity

/-- Unconditional nonnegativity of ideal-paramagnet specific heat. -/
theorem idealParamagnetSpecHeat_nonneg (β H : ℝ) : 0 ≤ idealParamagnetSpecHeat β H := by
  rw [idealParamagnetSpecHeat_def]
  positivity

/-- Nonpositivity of ideal-paramagnet internal energy $U_{J=0}(\beta, H) \le 0$ for
$\beta \ge 0$. -/
theorem idealParamagnetEnergy_nonpos {β : ℝ} (hβ : 0 ≤ β) (H : ℝ) :
    idealParamagnetEnergy β H ≤ 0 := by
  rw [idealParamagnetEnergy_def]
  rcases le_total 0 H with hH | hH
  · have ht : 0 ≤ Real.tanh (β * H) := Real.tanh_nonneg (mul_nonneg hβ hH)
    nlinarith
  · have ht : Real.tanh (β * H) ≤ 0 := by
      have := Real.tanh_nonneg (mul_nonneg hβ (neg_nonneg.mpr hH))
      rw [mul_neg, Real.tanh_neg] at this
      linarith
    nlinarith

/-- Field derivative of ideal-paramagnet magnetization:
$\frac{\partial}{\partial H}\mathcal{M}_{J=0}(\beta, H) = \chi_{J=0}(\beta, H)$. -/
theorem hasDerivAt_idealParamagnetMag_field (β H : ℝ) :
    HasDerivAt (idealParamagnetMag β) (idealParamagnetSusc β H) H := by
  have hfun : idealParamagnetMag β = fun h ↦ Real.tanh (β * h) := funext (idealParamagnetMag_def β)
  have hlin : HasDerivAt (fun h ↦ β * h) β H := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id H).const_mul β
  rw [hfun, idealParamagnetSusc_def]
  refine ((Real.hasDerivAt_tanh (β * H)).comp H hlin).congr_deriv ?_
  ring

/-- Derivative form $\frac{\partial}{\partial H}\mathcal{M}_{J=0}(\beta, H) = \chi_{J=0}(\beta, H)$.
-/
theorem deriv_idealParamagnetMag_field (β H : ℝ) :
    deriv (idealParamagnetMag β) H = idealParamagnetSusc β H :=
  (hasDerivAt_idealParamagnetMag_field β H).deriv

/-- Inverse-temperature derivative of ideal-paramagnet internal energy:
$\frac{\partial}{\partial \beta}U_{J=0}(\beta, H) = -H^2\,\mathrm{sech}^2(\beta H)$. -/
theorem hasDerivAt_idealParamagnetEnergy_beta (β H : ℝ) :
    HasDerivAt (fun b ↦ idealParamagnetEnergy b H) (-H ^ 2 / Real.cosh (β * H) ^ 2) β := by
  have hfun : (fun b ↦ idealParamagnetEnergy b H) = fun b ↦ -H * Real.tanh (b * H) :=
    funext fun b ↦ idealParamagnetEnergy_def b H
  have hlin : HasDerivAt (fun b ↦ b * H) H β := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id β).mul_const H
  rw [hfun]
  refine (((Real.hasDerivAt_tanh (β * H)).comp β hlin).const_mul (-H)).congr_deriv ?_
  ring

/-- Exact thermodynamic identity
$-\beta^2 \frac{\partial}{\partial \beta}U_{J=0}(\beta, H) = C_{J=0}(\beta, H)$. -/
theorem neg_beta_sq_mul_deriv_idealParamagnetEnergy_beta (β H : ℝ) :
    -β ^ 2 * deriv (fun b ↦ idealParamagnetEnergy b H) β = idealParamagnetSpecHeat β H := by
  rw [(hasDerivAt_idealParamagnetEnergy_beta β H).deriv, idealParamagnetSpecHeat_def]
  ring

end ClosedFormIdealParamagnet

/-! ### Exact $J = 0$ ideal paramagnet validation -/

section IdealParamagnetValidation

/-- At zero coupling $J = 0$, the finite-volume Ising partition function factors across all sites
as $Z_V(\beta, 0, H) = (2 \cosh(\beta H))^{|V|}$. -/
theorem isingPartition_zero_coupling {V : Type*} [Fintype V] (β H : ℝ) :
    isingPartition β (0 : Matrix V V ℝ) (fun _ ↦ H) =
      (2 * Real.cosh (β * H)) ^ Fintype.card V := by
  have hint := integral_exp_sum_isingSpin_bernoulliHomMeasure (fun _ : V ↦ β * H)
  rw [Finset.prod_const, Finset.card_univ, bernoulliHomMeasure_def,
    integral_bernoulliProdMeasure_fintype] at hint
  have hterm : ∀ ω : V → Bool,
      (∏ _i : V, if ω _i then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) *
          Real.exp (∑ i : V, (β * H) * isingSpin (ω i)) =
        (1 / 2 : ℝ) ^ Fintype.card V * isingBoltzmannWeight β (0 : Matrix V V ℝ) (fun _ ↦ H) ω := by
    intro ω
    have hp : (∏ i : V, if ω i then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) ^ Fintype.card V := by
      have h1 : ∀ i : V, (if ω i then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) = 1 / 2 := fun i ↦ by
        cases ω i <;> norm_num
      simp_rw [h1, Finset.prod_const, Finset.card_univ]
    rw [hp, isingBoltzmannWeight_def, isingHamiltonian_def]
    congr 2
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub,
      neg_mul_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm] at hint
  rw [tsum_mul_left, ← isingPartition_eq_tsum] at hint
  have h2 : (2 : ℝ) ^ Fintype.card V * ((1 / 2 : ℝ) ^ Fintype.card V *
      isingPartition β (0 : Matrix V V ℝ) (fun _ ↦ H)) =
      isingPartition β (0 : Matrix V V ℝ) (fun _ ↦ H) := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [← h2, hint, mul_pow]

/-- At zero coupling $J = 0$, the Ising Gibbs measure `isingGibbsMeasure β 0 (fun _ ↦ H)` coincides
with the homogeneous product Bernoulli measure `bernoulliHomMeasure` with spin-up probability
$\sigma(2 \beta H)$. -/
theorem isingGibbsMeasure_zero_coupling (V : Type*) [Fintype V] (β H : ℝ) :
    isingGibbsMeasure β (0 : Matrix V V ℝ) (fun _ ↦ H) =
      bernoulliHomMeasure V ⟨Real.sigmoid (2 * β * H),
        Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩ := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  ext s hs
  have hsum (μ : Measure (V → Bool)) :
      μ s = ∑ ω : V → Bool, s.indicator (fun η ↦ μ {η}) ω := by
    have ht : s = ⋃ ω ∈ s.toFinset, ({ω} : Set (V → Bool)) := by ext ω; simp
    nth_rw 1 [ht]
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun ω _ ↦ measurableSet_singleton ω),
      ← Finset.sum_indicator_subset _ s.toFinset.subset_univ]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ s <;> simp [hω]
  rw [hsum, hsum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
    have hreal : (isingGibbsMeasure β (0 : Matrix V V ℝ) (fun _ ↦ H)).real {ω} =
        (bernoulliHomMeasure V ⟨Real.sigmoid (2 * β * H),
          Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩).real {ω} := by
      rw [isingGibbsMeasure_real_singleton, isingPartition_zero_coupling, bernoulliHomMeasure_def,
        bernoulliProdMeasure_real_singleton, isingBoltzmannWeight_def, isingHamiltonian_def]
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub,
        neg_mul_neg, Finset.mul_sum, Real.exp_sum]
      rw [show (2 * Real.cosh (β * H)) ^ Fintype.card V = ∏ _ : V, (2 * Real.cosh (β * H)) by
        rw [Finset.prod_const, Finset.card_univ], ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcosh : 2 * Real.cosh (β * H) ≠ 0 := (mul_pos two_pos (Real.cosh_pos _)).ne'
      have h2cosh : 2 * Real.cosh (β * H) =
          Real.exp (β * H) * (1 + Real.exp (-(2 * β * H))) := by
        rw [mul_add, mul_one, ← Real.exp_add, show β * H + -(2 * β * H) = -(β * H) by ring,
          Real.cosh_eq]
        ring
      have htrue : Real.exp (β * H) / (2 * Real.cosh (β * H)) = Real.sigmoid (2 * β * H) := by
        rw [h2cosh, Real.sigmoid, div_mul_eq_div_div, div_self (Real.exp_pos _).ne', one_div]
      cases ω i
      · rw [isingSpin_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change Real.exp (β * (H * -1)) / (2 * Real.cosh (β * H)) = 1 - Real.sigmoid (2 * β * H)
        rw [← htrue, show β * (H * -1) = -(β * H) by ring, eq_sub_iff_add_eq, ← add_div,
          div_eq_iff hcosh, Real.cosh_eq]
        ring
      · rw [isingSpin_true, mul_one]
        simp only [↓reduceIte]
        exact htrue
    rw [measureReal_def, measureReal_def] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ {ω}), hreal,
      ENNReal.ofReal_toReal (measure_ne_top _ {ω})]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]

private lemma isingPressure_zero_coupling {V : Type*} [Fintype V] (β H : ℝ) :
    isingPressure β (0 : Matrix V V ℝ) (fun _ ↦ H) =
      (Fintype.card V : ℝ) * Real.log (2 * Real.cosh (β * H)) := by
  rw [isingPressure_def, isingPartition_zero_coupling, Real.log_pow]

/-- At zero coupling $J = 0$ and $\beta \ne 0$, the per-spin free energy equals
$-\beta^{-1} \log(2 \cosh(\beta H))$. -/
theorem isingFreeEnergyPerSpin_zero_coupling (V : Type*) [Fintype V] [Nonempty V]
    {β : ℝ} (hβ : β ≠ 0) (H : ℝ) :
    isingFreeEnergyPerSpin V β 0 H = -β⁻¹ * Real.log (2 * Real.cosh (β * H)) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isingFreeEnergyPerSpin_def, isingPressure_zero_coupling]
  field_simp [hβ, hN]

private lemma hasDerivAt_log_two_mul_cosh (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (2 * Real.cosh y)) (Real.tanh x) x := by
  have hfn : (fun y : ℝ ↦ Real.log (2 * Real.cosh y)) =
      fun y ↦ Real.log 2 + Real.log (Real.cosh y) := by
    ext y; rw [Real.log_mul two_ne_zero (Real.cosh_pos y).ne']
  rw [hfn]
  simpa only [zero_add] using (Real.hasDerivAt_log_cosh x).const_add (Real.log 2)

/-- **Ideal paramagnet magnetization** (`J = 0`): for any nonempty finite vertex set $V$,
$\langle \mathcal{S} \rangle_{\beta, 0, H} = \tanh(\beta H)$. -/
theorem isingExpect_meanSpin_zero_coupling {V : Type*} [Fintype V] [Nonempty V] (β H : ℝ) :
    isingExpect β (0 : Matrix V V ℝ) (fun _ ↦ H) meanSpin = Real.tanh (β * H) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [zero_mul, Real.tanh_zero]
    have hbm : isingGibbsMeasure 0 (0 : Matrix V V ℝ) (fun _ ↦ H) =
        isingGibbsMeasure 0 (0 : Matrix V V ℝ) 0 := by
      change isingGibbsMeasure 0 (0 : Matrix V V ℝ) (fun _ ↦ H) =
        isingGibbsMeasure 0 (0 : Matrix V V ℝ) (fun _ ↦ 0)
      rw [isingGibbsMeasure_zero_coupling, isingGibbsMeasure_zero_coupling]
      simp only [mul_zero, zero_mul]
    rw [isingExpect_def, hbm]
    simp_rw [meanSpin_def, div_eq_mul_inv]
    rw [integral_mul_const, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have h0 : ∀ x : V, ∫ ω, isingSpin (ω x) ∂isingGibbsMeasure 0 (0 : Matrix V V ℝ) 0 = 0 :=
      fun x ↦ by
        simpa only [isingExpect_def, isingSpinProd_singleton] using
          isingExpect_isingSpinProd_zero_eq_zero_of_odd 0 (0 : Matrix V V ℝ)
            (A := {x}) (by simp)
    simp only [h0, Finset.sum_const_zero, zero_mul]
  · rw [← deriv_isingFreeEnergyPerSpin_field hβ (0 : Matrix V V ℝ) H]
    rw [funext fun h ↦ isingFreeEnergyPerSpin_zero_coupling V hβ h]
    have hd : HasDerivAt (fun h ↦ -β⁻¹ * Real.log (2 * Real.cosh (β * h)))
        (-Real.tanh (β * H)) H := by
      have hlin : HasDerivAt (fun h ↦ β * h) β H := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id H).const_mul β
      refine (((hasDerivAt_log_two_mul_cosh (β * H)).comp H hlin).const_mul (-β⁻¹)).congr_deriv ?_
      field_simp [hβ]
    rw [hd.deriv, neg_neg]

/-- Equivalence between `isingExpect` of `meanSpin` at $J = 0$ and `idealParamagnetMag`. -/
theorem isingExpect_meanSpin_zero_coupling_eq_idealParamagnetMag
    {V : Type*} [Fintype V] [Nonempty V] (β H : ℝ) :
    isingExpect β (0 : Matrix V V ℝ) (fun _ ↦ H) meanSpin = idealParamagnetMag β H :=
  (isingExpect_meanSpin_zero_coupling β H).trans (idealParamagnetMag_def β H).symm

/-- **Ideal paramagnet susceptibility** (`J = 0`): for any nonempty finite vertex set $V$,
$\chi_V(\beta, 0, H) = \beta\,\mathrm{sech}^2(\beta H)$. -/
theorem isingSusceptibilityPerSpin_zero_coupling (V : Type*) [Fintype V] [Nonempty V]
    (β H : ℝ) :
    isingSusceptibilityPerSpin V β 0 H = β * (Real.cosh (β * H))⁻¹ ^ 2 := by
  rw [isingSusceptibilityPerSpin_def,
    funext fun h ↦ isingExpect_meanSpin_zero_coupling (V := V) β h]
  have hlin : HasDerivAt (fun h ↦ β * h) β H := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id H).const_mul β
  refine ((Real.hasDerivAt_tanh (β * H)).comp H hlin).deriv.trans ?_
  ring

/-- Equivalence between `isingSusceptibilityPerSpin` at $J = 0$ and `idealParamagnetSusc`. -/
theorem isingSusceptibilityPerSpin_zero_coupling_eq_idealParamagnetSusc
    (V : Type*) [Fintype V] [Nonempty V] (β H : ℝ) :
    isingSusceptibilityPerSpin V β 0 H = idealParamagnetSusc β H := by
  rw [isingSusceptibilityPerSpin_zero_coupling, idealParamagnetSusc_def]
  ring

/-- **Ideal paramagnet internal energy** (`J = 0`): for any nonempty finite vertex set $V$,
$\langle \mathcal{E}_{0, H} \rangle_{\beta, 0, H} = -H \tanh(\beta H)$. -/
theorem isingExpect_energyPerSpin_zero_coupling {V : Type*} [Fintype V] [Nonempty V]
    (β H : ℝ) :
    isingExpect β (0 : Matrix V V ℝ) (fun _ ↦ H) (energyPerSpin 0 H) =
      -H * Real.tanh (β * H) := by
  have hfun : energyPerSpin (0 : Matrix V V ℝ) H = fun ω : V → Bool ↦ -H * meanSpin ω := by
    ext ω; exact energyPerSpin_zero H ω
  rw [hfun, isingExpect_def, integral_const_mul, ← isingExpect_def,
    isingExpect_meanSpin_zero_coupling]

/-- Equivalence between `isingExpect` of `energyPerSpin` at $J = 0$ and `idealParamagnetEnergy`. -/
theorem isingExpect_energyPerSpin_zero_coupling_eq_idealParamagnetEnergy
    {V : Type*} [Fintype V] [Nonempty V] (β H : ℝ) :
    isingExpect β (0 : Matrix V V ℝ) (fun _ ↦ H) (energyPerSpin 0 H) =
      idealParamagnetEnergy β H :=
  (isingExpect_energyPerSpin_zero_coupling β H).trans (idealParamagnetEnergy_def β H).symm

/-- **Ideal paramagnet specific heat** (`J = 0`): for any nonempty finite vertex set $V$,
$C_V(\beta, 0, H) = (\beta H)^2\,\mathrm{sech}^2(\beta H)$. -/
theorem isingSpecificHeatPerSpin_zero_coupling (V : Type*) [Fintype V] [Nonempty V]
    (β H : ℝ) :
    isingSpecificHeatPerSpin V β 0 H = (β * H) ^ 2 * (Real.cosh (β * H))⁻¹ ^ 2 := by
  rw [isingSpecificHeatPerSpin_def,
    funext fun b ↦ isingExpect_energyPerSpin_zero_coupling (V := V) b H]
  have hlin : HasDerivAt (fun b ↦ b * H) H β := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id β).mul_const H
  have hd : HasDerivAt (fun b ↦ -H * Real.tanh (b * H))
      (-H * ((1 / Real.cosh (β * H) ^ 2) * H)) β :=
    ((Real.hasDerivAt_tanh (β * H)).comp β hlin).const_mul (-H)
  rw [hd.deriv]
  ring

/-- Equivalence between `isingSpecificHeatPerSpin` at $J = 0$ and `idealParamagnetSpecHeat`. -/
theorem isingSpecificHeatPerSpin_zero_coupling_eq_idealParamagnetSpecHeat
    (V : Type*) [Fintype V] [Nonempty V] (β H : ℝ) :
    isingSpecificHeatPerSpin V β 0 H = idealParamagnetSpecHeat β H := by
  rw [isingSpecificHeatPerSpin_zero_coupling, idealParamagnetSpecHeat_def]
  ring

end IdealParamagnetValidation

end Papers.arxiv_2607_16735
