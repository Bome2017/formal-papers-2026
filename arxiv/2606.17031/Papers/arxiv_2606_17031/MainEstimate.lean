module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17031.EffectiveTransfer
public import Papers.arxiv_2606_17031.Equilibrium

/-!
# Effective Intrinsic Ergodicity on One-Sided $S$-Gap Shifts (Main Theorem)

Formalization of the no-atom effective transfer estimate (`\label{prop:no-atom-effective}`) and
Main Theorem (`\label{thm:main}`) of Farhod Haydarov, Shirali Kadyrov, Mirmukhsin Makhmudov, and
Khudoyor Mamayusupov, *Effective Intrinsic Ergodicity for renewal-type potentials on $S$-gap shifts*
(`arXiv:2606.17031`).

## Main declarations

- `effective_estimate_no_atom`: quantitative expectation-gap estimate for shift-invariant
  probability measures with $\mu(\{0^\infty\}) = 0$ (`\label{prop:no-atom-effective}`).
- `effective_intrinsic_ergodicity_estimate`: effective square-root expectation-gap estimate under
  $P > \phi(0^\infty)$ (`\label{thm:main}`).
- `effective_intrinsic_ergodicity`: full Theorem 1.1 (`\label{thm:main}`), combining pressure
  identity $P = P_{\mathrm{top}}(X_S, \sigma, \phi)$, unique equilibrium state $\mu_\phi$, and
  the uniform square-root effective intrinsic ergodicity inequality under
  `S.Finite → ϕ (zeroSeq S) < P`.

## Source correspondence

Corresponds to `main.tex`, Sections `\label{sec:transfer}`
(Subsections 5.4–5.5, lines 919–1028) and Theorem `\label{thm:main}` (lines 173–190).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_17031

/-! ### Effective estimate without the fixed-point atom (`\label{prop:no-atom-effective}`) -/

/-- **Effective estimate without the fixed-point atom (`\label{prop:no-atom-effective}`)**:
there exists a constant $C_0 > 0$, depending only on $S, \phi, \psi, P$, and $\theta$, such that
for every $\mu \in \mathcal{M}_\sigma(X_S)$ with $\mu(\{0^\infty\}) = 0$ and every
$f \in C^\theta(X_S)$,
$\bigl|\int f\,d\mu - \int f\,d\mu_\phi\bigr| \le C_0 \|f\|_\theta \sqrt{\Delta_\phi(\mu)}$. -/
theorem effective_estimate_no_atom {S : Set ℕ} (hS : S.Nonempty)
    {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    ∃ C₀ > 0,
      ∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
        MeasurePreserving (sGapShift S) μ μ →
        μ {zeroSeq S} = 0 →
        ∀ {f : SGapSpace S → ℝ}, IsSGapHolder S θ hθ f →
          |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
            C₀ * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) := by
  obtain ⟨δ₀, hδ₀_pos, Cτ, hCτ_pos, M₀, hM₀_pos, hroof⟩ :=
    returnTime_average_control hS hϕ hψ hP hsep
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hτbar_ge1 : 1 ≤ meanReturnTime ψ P hP := one_le_meanReturnTime hϕ hψ hP hsep
  have hτbar_pos : 0 < meanReturnTime ψ P hP := lt_of_lt_of_le zero_lt_one hτbar_ge1
  let C_small : ℝ :=
    (2 * (1 - θ)⁻¹ / (Real.sqrt 2 * (1 - θ))) * Real.sqrt M₀ +
      (1 - θ)⁻¹ * (Cτ / meanReturnTime ψ P hP)
  let C_large : ℝ := 2 / Real.sqrt δ₀
  let C₀ : ℝ := max C_small C_large
  have hC_large_pos : 0 < C_large := div_pos zero_lt_two (Real.sqrt_pos.mpr hδ₀_pos)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hC_large_pos (le_max_right _ _)
  have : IsProbabilityMeasure (equilibriumLiftMeasure ψ P hP) :=
    isProbabilityMeasure_equilibriumLiftMeasure hϕ hψ hP hsep
  refine ⟨C₀, hC₀_pos, fun {μ} _ hμ hzero {f} hf => ?_⟩
  have hnorm_nn := sGapHolderNorm_nonneg S θ hθ f
  have hsemi_le_norm := sGapHolderSeminorm_le_holderNorm S θ hθ f
  have hsup_le_norm := sGapSupNorm_le_holderNorm S θ hθ f
  by_cases hδ : δ₀ ≤ freeEnergyDefect P ϕ μ
  · have hsqrt_pos : 0 < Real.sqrt δ₀ := Real.sqrt_pos.mpr hδ₀_pos
    have hdiff_sup : |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
        2 * sGapHolderNorm S θ hθ f :=
      (abs_sub _ _).trans ((add_le_add (abs_integral_le_sGapSupNorm hf μ)
        (abs_integral_le_sGapSupNorm hf (equilibriumLiftMeasure ψ P hP))).trans
        (by linarith))
    have h1 : (1 : ℝ) ≤ (Real.sqrt δ₀)⁻¹ * Real.sqrt (freeEnergyDefect P ϕ μ) := by
      rw [← mul_inv_cancel₀ hsqrt_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) (inv_nonneg.mpr hsqrt_pos.le)
    have hC_ge : C_large ≤ C₀ := le_max_right _ _
    have hC_eq : C_large = 2 * (Real.sqrt δ₀)⁻¹ := div_eq_mul_inv 2 (Real.sqrt δ₀)
    calc
      |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)|
        ≤ (2 * sGapHolderNorm S θ hθ f) * 1 := by linarith
      _ ≤ (2 * sGapHolderNorm S θ hθ f) *
            ((Real.sqrt δ₀)⁻¹ * Real.sqrt (freeEnergyDefect P ϕ μ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_large * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) := by
          rw [hC_eq]; ring
      _ ≤ C₀ * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hnorm_nn)
            (Real.sqrt_nonneg _)
  · push Not at hδ
    obtain ⟨hroof_diff, hroof_M₀⟩ := hroof hμ hzero hδ.le
    let ν := inducedMeasure hS μ
    have : IsProbabilityMeasure ν := isProbabilityMeasure_inducedMeasure hS hμ hzero
    have hmp_ν : MeasurePreserving (renewalShift S) ν ν :=
      measurePreserving_renewalShift_inducedMeasure hS hμ hzero
    have ⟨hm_int, _⟩ := integrable_returnTime_inducedMeasure hS hμ hzero
    have hm_ge1 : 1 ≤ ∫ y, (returnTime S y : ℝ) ∂ν := one_le_integral_returnTime hm_int
    have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν := lt_of_lt_of_le zero_lt_one hm_ge1
    have hψ_int : Integrable (fun y => ψ (y 0)) ν :=
      integrable_psi_of_integrable_returnTime hϕ hψ hm_int
    have hratio1 := integral_eq_zeroSeq_add_inducedRemainder hS hμ hzero hf
    have hratio2 := integral_equilibrium_eq_zeroSeq_add_inducedRemainder hϕ hψ hP hsep hf
    have hdiff_split :
        |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
          (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
            |∫ y, inducedRemainder f y ∂ν -
              ∫ y, inducedRemainder f y ∂(renewalBernoulliMeasure ψ P hP)| +
          renewalSupNorm S (inducedRemainder f) *
            |(∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ - (meanReturnTime ψ P hP)⁻¹| := by
      have hid : ∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP) =
          (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
            (∫ y, inducedRemainder f y ∂ν -
              ∫ y, inducedRemainder f y ∂(renewalBernoulliMeasure ψ P hP)) +
          ((∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ - (meanReturnTime ψ P hP)⁻¹) *
            ∫ y, inducedRemainder f y ∂(renewalBernoulliMeasure ψ P hP) := by
        rw [hratio1, hratio2]; ring
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_integral_inducedRemainder_le hf (renewalBernoulliMeasure ψ P hP)) (abs_nonneg _)
    have hgap := induced_pressure_gap hS hϕ hψ hP (isRenewalHolder_inducedRemainder hf)
      hmp_ν hm_int
    rw [inducedDefect_eq_mul_freeEnergyDefect hS P hϕ hψ hμ hzero] at hgap
    have hdef_nn := freeEnergyDefect_nonneg_of_no_atom hS hϕ hψ hP hμ hzero
    have hterm1 : (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
        |∫ y, inducedRemainder f y ∂ν -
          ∫ y, inducedRemainder f y ∂(renewalBernoulliMeasure ψ P hP)| ≤
        ((2 * (1 - θ)⁻¹ / (Real.sqrt 2 * (1 - θ))) * Real.sqrt M₀) *
          sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) := by
      have hinv1 : (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
      have hG_semi := (inducedRemainder_holder_le hf).trans
        (mul_le_mul_of_nonneg_left hsemi_le_norm (by positivity))
      have hsqrt_m : Real.sqrt ((∫ y, (returnTime S y : ℝ) ∂ν) * freeEnergyDefect P ϕ μ) ≤
          Real.sqrt M₀ * Real.sqrt (freeEnergyDefect P ϕ μ) := by
        rw [Real.sqrt_mul hm_pos.le]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hroof_M₀) (Real.sqrt_nonneg _)
      have hstep := hgap.trans (mul_le_mul (div_le_div_of_nonneg_right hG_semi (by positivity))
        hsqrt_m (Real.sqrt_nonneg _) (by positivity))
      refine (mul_le_mul hinv1 hstep (abs_nonneg _) zero_le_one).trans_eq ?_
      ring
    have hterm2 : renewalSupNorm S (inducedRemainder f) *
        |(∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ - (meanReturnTime ψ P hP)⁻¹| ≤
        ((1 - θ)⁻¹ * (Cτ / meanReturnTime ψ P hP)) *
          sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) := by
      have hG_sup := (inducedRemainder_sup_le hf).trans
        (mul_le_mul_of_nonneg_left hsemi_le_norm (by positivity))
      have hinv_diff : |(∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ - (meanReturnTime ψ P hP)⁻¹| ≤
          (Cτ / meanReturnTime ψ P hP) * Real.sqrt (freeEnergyDefect P ϕ μ) := by
        have heq : (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ - (meanReturnTime ψ P hP)⁻¹ =
            (meanReturnTime ψ P hP - ∫ y, (returnTime S y : ℝ) ∂ν) /
              ((∫ y, (returnTime S y : ℝ) ∂ν) * meanReturnTime ψ P hP) := by
          field_simp [hm_pos.ne', hτbar_pos.ne']
        rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hm_pos hτbar_pos)]
        have hden : meanReturnTime ψ P hP ≤
            (∫ y, (returnTime S y : ℝ) ∂ν) * meanReturnTime ψ P hP :=
          le_mul_of_one_le_left hτbar_pos.le hm_ge1
        have h1 : |∫ y, (returnTime S y : ℝ) ∂ν - meanReturnTime ψ P hP| /
            ((∫ y, (returnTime S y : ℝ) ∂ν) * meanReturnTime ψ P hP) ≤
            |∫ y, (returnTime S y : ℝ) ∂ν - meanReturnTime ψ P hP| / meanReturnTime ψ P hP :=
          div_le_div_of_nonneg_left (abs_nonneg _) hτbar_pos hden
        refine h1.trans ((div_le_div_of_nonneg_right hroof_diff hτbar_pos.le).trans_eq ?_)
        ring
      refine (mul_le_mul hG_sup hinv_diff (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    have hC_ge : C_small ≤ C₀ := le_max_left _ _
    calc
      |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)|
        ≤ ((2 * (1 - θ)⁻¹ / (Real.sqrt 2 * (1 - θ))) * Real.sqrt M₀) *
              sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) +
            ((1 - θ)⁻¹ * (Cτ / meanReturnTime ψ P hP)) *
              sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) :=
          hdiff_split.trans (add_le_add hterm1 hterm2)
      _ = C_small * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) := by
          dsimp only [C_small]; ring
      _ ≤ C₀ * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hnorm_nn)
            (Real.sqrt_nonneg _)

/-! ### Quantitative effective intrinsic ergodicity estimate (`\label{thm:main}`) -/

/-- **Quantitative effective intrinsic ergodicity estimate (`\label{thm:main}`)**: under
$P > \phi(0^\infty)$, there exists $C > 0$, depending only on $S, \phi, \psi, P$, and $\theta$,
such that for every $\sigma$-invariant Borel probability measure $\mu$ on $X_S$ and every
$f \in C^\theta(X_S)$,
$\bigl|\int f\,d\mu - \int f\,d\mu_\phi\bigr| \le C \|f\|_\theta \sqrt{\Delta_\phi(\mu)}$. -/
theorem effective_intrinsic_ergodicity_estimate {S : Set ℕ} (hS : S.Nonempty)
    {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    ∃ C > 0,
      ∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
        MeasurePreserving (sGapShift S) μ μ →
        ∀ {f : SGapSpace S → ℝ}, IsSGapHolder S θ hθ f →
          |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
            C * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) := by
  obtain ⟨C₀, hC₀_pos, hno_atom⟩ := effective_estimate_no_atom hS hϕ hψ hP hsep
  let γ : ℝ := P - ϕ (zeroSeq S)
  have hγ_pos : 0 < γ := sub_pos.mpr hsep
  let Dmax : ℝ := max (P + sGapSupNorm S ϕ) 1
  have hDmax_pos : 0 < Dmax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := max (2 / Real.sqrt γ) (C₀ + 2 * Real.sqrt Dmax / γ)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (div_pos zero_lt_two (Real.sqrt_pos.mpr hγ_pos)) (le_max_left _ _)
  have : IsProbabilityMeasure (equilibriumLiftMeasure ψ P hP) :=
    isProbabilityMeasure_equilibriumLiftMeasure hϕ hψ hP hsep
  refine ⟨C, hC_pos, fun {μ} _ hμ {f} hf => ?_⟩
  have hnorm_nn := sGapHolderNorm_nonneg S θ hθ f
  have hsup_le := sGapSupNorm_le_holderNorm S θ hθ f
  have hdef_nn := freeEnergyDefect_nonneg_aux hS hϕ hψ hP hsep hμ
  by_cases hβ : 0 < nonAtomWeight μ
  · obtain ⟨hprob_t, hmp_t, hzero_t, hdecomp, _⟩ := atom_splitting hμ hβ hϕ.continuous
    have : IsProbabilityMeasure (splitOffZeroSeq μ) := hprob_t
    have hf_int_dirac : Integrable f (Measure.dirac (zeroSeq S)) := integrable_dirac (by simp)
    have hf_int_t : Integrable f (splitOffZeroSeq μ) :=
      Integrable.of_bound hf.continuous.measurable.aestronglyMeasurable (sGapSupNorm S f)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_sGapSupNorm hf x)
    have ha_nn : 0 ≤ atomWeight μ := atomWeight_nonneg μ
    have hab : atomWeight μ + nonAtomWeight μ = 1 := by
      rw [nonAtomWeight_def]; ring
    have hint_split : ∫ x, f x ∂μ =
        atomWeight μ * f (zeroSeq S) + nonAtomWeight μ * ∫ x, f x ∂(splitOffZeroSeq μ) := by
      have h1 : ∫ x, f x ∂μ =
          ∫ x, f x ∂(ENNReal.ofReal (atomWeight μ) • Measure.dirac (zeroSeq S) +
            ENNReal.ofReal (nonAtomWeight μ) • splitOffZeroSeq μ) :=
        congrArg (fun m => ∫ x, f x ∂m) hdecomp
      rw [h1, integral_add_measure (hf_int_dirac.smul_measure ENNReal.ofReal_ne_top)
          (hf_int_t.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha_nn,
        ENNReal.toReal_ofReal hβ.le,
        integral_dirac' f (zeroSeq S) hf.continuous.measurable.stronglyMeasurable,
        smul_eq_mul, smul_eq_mul]
    have hdiff_split :
        |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
          nonAtomWeight μ *
            |∫ x, f x ∂(splitOffZeroSeq μ) - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| +
          atomWeight μ * |f (zeroSeq S) - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| := by
      have hid : ∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP) =
          nonAtomWeight μ *
            (∫ x, f x ∂(splitOffZeroSeq μ) - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)) +
          atomWeight μ * (f (zeroSeq S) - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)) := by
        rw [hint_split]
        linear_combination (∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)) * hab
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hβ.le]
      · rw [abs_mul, abs_of_nonneg ha_nn]
    have hdef_split := defect_splitting P hϕ.continuous hμ hβ
    have hdef_t_nn := freeEnergyDefect_nonneg_of_no_atom hS hϕ hψ hP hmp_t hzero_t
    have ha_le : atomWeight μ ≤ freeEnergyDefect P ϕ μ / γ := by
      have hterm2_nn : 0 ≤ nonAtomWeight μ * freeEnergyDefect P ϕ (splitOffZeroSeq μ) :=
        mul_nonneg hβ.le hdef_t_nn
      exact (le_div_iff₀ hγ_pos).mpr (by linarith)
    have hβ_sqrt : nonAtomWeight μ * Real.sqrt (freeEnergyDefect P ϕ (splitOffZeroSeq μ)) ≤
        Real.sqrt (freeEnergyDefect P ϕ μ) := by
      have hsq : nonAtomWeight μ ^ 2 * freeEnergyDefect P ϕ (splitOffZeroSeq μ) ≤
          freeEnergyDefect P ϕ μ := by
        have hle1 : nonAtomWeight μ ≤ 1 := by linarith
        have hprod :
            nonAtomWeight μ * (nonAtomWeight μ * freeEnergyDefect P ϕ (splitOffZeroSeq μ)) ≤
              1 * (nonAtomWeight μ * freeEnergyDefect P ϕ (splitOffZeroSeq μ)) :=
          mul_le_mul_of_nonneg_right hle1 (mul_nonneg hβ.le hdef_t_nn)
        have hterm1_nn : 0 ≤ atomWeight μ * γ := mul_nonneg ha_nn hγ_pos.le
        nlinarith
      calc
        nonAtomWeight μ * Real.sqrt (freeEnergyDefect P ϕ (splitOffZeroSeq μ))
          = Real.sqrt (nonAtomWeight μ ^ 2) *
              Real.sqrt (freeEnergyDefect P ϕ (splitOffZeroSeq μ)) := by
            rw [Real.sqrt_sq hβ.le]
        _ = Real.sqrt (nonAtomWeight μ ^ 2 * freeEnergyDefect P ϕ (splitOffZeroSeq μ)) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ ≤ Real.sqrt (freeEnergyDefect P ϕ μ) := Real.sqrt_le_sqrt hsq
    have hdef_le_Dmax : freeEnergyDefect P ϕ μ ≤ Dmax := by
      have hks_nn : 0 ≤ (kolmogorovSinaiEntropy (sGapShift S) μ).toReal := ENNReal.toReal_nonneg
      have hϕ_int : -sGapSupNorm S ϕ ≤ ∫ x, ϕ x ∂μ := by
        have h1 := abs_integral_le_sGapSupNorm hϕ μ
        linarith [(abs_le.mp h1).1]
      rw [freeEnergyDefect_def]
      exact (by linarith : P - ((kolmogorovSinaiEntropy (sGapShift S) μ).toReal +
        ∫ x, ϕ x ∂μ) ≤ P + sGapSupNorm S ϕ).trans (le_max_left _ _)
    have hdef_sqrt_le : freeEnergyDefect P ϕ μ ≤
        Real.sqrt Dmax * Real.sqrt (freeEnergyDefect P ϕ μ) := by
      calc
        freeEnergyDefect P ϕ μ = Real.sqrt (freeEnergyDefect P ϕ μ) *
            Real.sqrt (freeEnergyDefect P ϕ μ) := (Real.mul_self_sqrt hdef_nn).symm
        _ ≤ Real.sqrt Dmax * Real.sqrt (freeEnergyDefect P ϕ μ) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdef_le_Dmax) (Real.sqrt_nonneg _)
    have hno_t := hno_atom hmp_t hzero_t hf
    have h1_est : nonAtomWeight μ *
        |∫ x, f x ∂(splitOffZeroSeq μ) - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
        C₀ * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) := by
      calc
        nonAtomWeight μ *
            |∫ x, f x ∂(splitOffZeroSeq μ) - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)|
          ≤ nonAtomWeight μ * (C₀ * sGapHolderNorm S θ hθ f *
              Real.sqrt (freeEnergyDefect P ϕ (splitOffZeroSeq μ))) :=
            mul_le_mul_of_nonneg_left hno_t hβ.le
        _ = C₀ * sGapHolderNorm S θ hθ f *
              (nonAtomWeight μ * Real.sqrt (freeEnergyDefect P ϕ (splitOffZeroSeq μ))) := by ring
        _ ≤ C₀ * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) :=
            mul_le_mul_of_nonneg_left hβ_sqrt (mul_nonneg hC₀_pos.le hnorm_nn)
    have hdiff_f0 : |f (zeroSeq S) - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
        2 * sGapHolderNorm S θ hθ f :=
      (abs_sub _ _).trans ((add_le_add (abs_le_sGapSupNorm hf (zeroSeq S))
        (abs_integral_le_sGapSupNorm hf (equilibriumLiftMeasure ψ P hP))).trans (by linarith))
    have h2_est : atomWeight μ * |f (zeroSeq S) - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
        (2 * Real.sqrt Dmax / γ) * sGapHolderNorm S θ hθ f *
          Real.sqrt (freeEnergyDefect P ϕ μ) := by
      calc
        atomWeight μ * |f (zeroSeq S) - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)|
          ≤ (freeEnergyDefect P ϕ μ / γ) * (2 * sGapHolderNorm S θ hθ f) :=
            mul_le_mul ha_le hdiff_f0 (abs_nonneg _) (div_nonneg hdef_nn hγ_pos.le)
        _ ≤ (Real.sqrt Dmax * Real.sqrt (freeEnergyDefect P ϕ μ) / γ) *
              (2 * sGapHolderNorm S θ hθ f) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdef_sqrt_le hγ_pos.le)
              (by positivity)
        _ = (2 * Real.sqrt Dmax / γ) * sGapHolderNorm S θ hθ f *
              Real.sqrt (freeEnergyDefect P ϕ μ) := by ring
    calc
      |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)|
        ≤ C₀ * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) +
            (2 * Real.sqrt Dmax / γ) * sGapHolderNorm S θ hθ f *
              Real.sqrt (freeEnergyDefect P ϕ μ) :=
          hdiff_split.trans (add_le_add h1_est h2_est)
      _ = (C₀ + 2 * Real.sqrt Dmax / γ) * sGapHolderNorm S θ hθ f *
            Real.sqrt (freeEnergyDefect P ϕ μ) := by ring
      _ ≤ C * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hnorm_nn) (Real.sqrt_nonneg _)
  · have hμ_eq := eq_dirac_zeroSeq_of_nonAtomWeight_le_zero (le_of_not_gt hβ)
    have hdef_eq : freeEnergyDefect P ϕ μ = γ := by
      rw [hμ_eq, freeEnergyDefect_def, kolmogorovSinaiEntropy_dirac, ENNReal.toReal_zero,
        zero_add, integral_dirac' ϕ (zeroSeq S) hϕ.continuous.measurable.stronglyMeasurable]
    have hdiff_sup : |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
        2 * sGapHolderNorm S θ hθ f :=
      (abs_sub _ _).trans ((add_le_add (abs_integral_le_sGapSupNorm hf μ)
        (abs_integral_le_sGapSupNorm hf (equilibriumLiftMeasure ψ P hP))).trans (by linarith))
    have hsqrt_eq : (2 / Real.sqrt γ) * sGapHolderNorm S θ hθ f *
        Real.sqrt (freeEnergyDefect P ϕ μ) = 2 * sGapHolderNorm S θ hθ f := by
      rw [hdef_eq]
      have hne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ_pos).ne'
      field_simp [hne]
    calc
      |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)|
        ≤ 2 * sGapHolderNorm S θ hθ f := hdiff_sup
      _ = (2 / Real.sqrt γ) * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) :=
          hsqrt_eq.symm
      _ ≤ C * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hnorm_nn) (Real.sqrt_nonneg _)

/-- **Theorem 1.1 (`\label{thm:main}`) — full statement**: let $S \subset \mathbb{N}_0$ be
nonempty, $\theta \in (0, 1)$, and let $\phi \in C^\theta(X_S)$ be a renewal-type potential with
induced one-symbol potential $\psi : S \to \mathbb{R}$. Then the renewal equation
$\sum_{n \in S} \exp(\psi(n) - P(n+1)) = 1$ has a unique real solution $P$. Moreover, assuming
the pressure separation condition $P > \phi(0^\infty)$ when $S$ is finite (automatic when $S$ is
infinite), we have:
1. $P = P_{\mathrm{top}}(X_S, \sigma, \phi)$,
2. $\phi$ has a unique equilibrium state $\mu_\phi = L(\nu_\phi)$ on $(X_S, \sigma)$, and
3. there exists a constant $C > 0$, depending only on $S, \phi, \psi, P$, and $\theta$, such that
   for every $\mu \in \mathcal{M}_\sigma(X_S)$ and every $f \in C^\theta(X_S)$,
   $$\left|\int f\,d\mu - \int f\,d\mu_\phi\right|
     \le C \|f\|_\theta \sqrt{P - \left(h_\mu(\sigma) + \int \phi\,d\mu\right)}.$$ -/
theorem effective_intrinsic_ergodicity {S : Set ℕ} (hS : S.Nonempty)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {ϕ : SGapSpace S → ℝ} (hϕ : IsSGapHolder S θ hθ ϕ)
    (hrenew : IsRenewalType ϕ)
    (hsep_fin : S.Finite → ∀ P : ℝ, ∀ ψ : ↥S → ℝ,
      (∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) →
      HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1 →
      ϕ (zeroSeq S) < P) :
    ∃ ψ : ↥S → ℝ, ∃ P : ℝ,
      (∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) ∧
      (∃! P' : ℝ, HasSum (fun n : ↥S => Real.exp (ψ n - P' * ((n : ℕ) + 1 : ℝ))) 1) ∧
      ∃ hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1,
        let μϕ := equilibriumLiftMeasure ψ P hP
        IsProbabilityMeasure μϕ ∧
        MeasurePreserving (sGapShift S) μϕ μϕ ∧
        Dynamics.topologicalPressure (sGapShift S) ϕ Set.univ = (P : EReal) ∧
        (kolmogorovSinaiEntropy (sGapShift S) μϕ).toReal + ∫ x, ϕ x ∂μϕ = P ∧
        (∀ (μ : Measure (SGapSpace S)) [IsProbabilityMeasure μ],
          MeasurePreserving (sGapShift S) μ μ →
          (kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ ≤ P ∧
          (((kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ = P) ↔ μ = μϕ)) ∧
        (∃ C > 0,
          ∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
            MeasurePreserving (sGapShift S) μ μ →
            ∀ {f : SGapSpace S → ℝ}, IsSGapHolder S θ hθ f →
              |∫ x, f x ∂μ - ∫ x, f x ∂μϕ| ≤
                C * sGapHolderNorm S θ hθ f *
                  Real.sqrt (P - ((kolmogorovSinaiEntropy (sGapShift S) μ).toReal +
                    ∫ x, ϕ x ∂μ))) := by
  obtain ⟨ψ, hψ⟩ := hrenew
  obtain ⟨P, hP, hP_uniq⟩ := existsUnique_renewal_solution hS hϕ hψ
  have hsep : ϕ (zeroSeq S) < P := by
    by_cases hfin : S.Finite
    · exact hsep_fin hfin P ψ hψ hP
    · exact renewal_pressure_gt_zeroSeq hfin hϕ hψ hP
  obtain ⟨hprob, hmp, hpress, hfe, huniq⟩ := equilibrium_state_and_pressure hS hϕ hψ hP hsep
  obtain ⟨C, hC_pos, heff⟩ := effective_intrinsic_ergodicity_estimate hS hϕ hψ hP hsep
  refine ⟨ψ, P, hψ, ⟨P, hP, hP_uniq⟩, hP, hprob, hmp, hpress, hfe, huniq, C, hC_pos, ?_⟩
  intro μ _ hμ f hf
  simpa only [freeEnergyDefect_def] using heff hμ hf

end Papers.arxiv_2606_17031

end
