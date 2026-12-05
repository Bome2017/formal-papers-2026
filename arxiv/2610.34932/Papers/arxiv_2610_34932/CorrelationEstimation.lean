module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.Consistency
public import Papers.arxiv_2610_34932.AsymptoticNormality
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

import PaperLib.Statistics.Survival.GiniMeanDiff
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Variance of $|X_1 - X_2|$ and Correlation Estimation ($\widehat{\mathrm{CMCor}}$)

Analysis and repair of the degree-$4$ $U$-statistic estimator of $\mathrm{Var}(|X_1 - X_2|)$ and
the normalized categorical correlation estimator $\widehat{\mathrm{CMCor}}$ from Section 3 of
Suresh, Kattumannil, and Ghosh (`arXiv:2610.34932v1`), proved under standard Lean axioms.

In `main.tex` (Section 3, lines 389–406, Erratum 4), the paper expands
$\mathrm{Var}(|X_1 - X_2|) = \mathbb{E}[(X_1 - X_2)^2] - (\mathbb{E}|X_1 - X_2|)^2$ into the
asymmetric degree-$4$ kernel `varAbsDiffAsymKernel` (`h*`), replacing the final $-4 X_3 X_4$ term
by $-4 X_1 X_2 \mathbf{1}\{X_1 < X_2\}$. We prove both continuous (`Uniform(0, 1)`, satisfying
`NullSingletonClass`) and two-point discrete counterexamples showing that literal
`varAbsDiffAsymKernel`, `varAbsDiffSymKernel`, and `dHat` are biased and inconsistent, and
establish unbiasedness and weak consistency for the corrected estimators `dHatCorrected` and
`cmCorHatCorrected`.

## Main declarations

- `varAbsDiffAsymKernelCorrected`, `varAbsDiffSymKernelCorrected`, `dHatCorrected`,
  `cmCorHatCorrected`: corrected degree-$4$ kernels, variance estimator
  $\widehat{D}^{\mathrm{corr}}$, and correlation estimator
  $\widehat{\mathrm{CMCor}}^{\mathrm{corr}}$.
- `isSymmetricKernel_varAbsDiffSymKernelCorrected`,
  `memLp_two_varAbsDiffSymKernelCorrected_of_memLp_four`,
  `integral_varAbsDiffSymKernelCorrected_eq_variance`, `integral_dHatCorrected_eq_variance`,
  `tendsto_measureReal_abs_dHatCorrected_sub_ge`,
  `tendsto_measureReal_abs_cmCorHatCorrected_sub_ge`: symmetry, $L^2(\mu^{\otimes 4})$ regularity,
  finite-sample unbiasedness for $4 \le n$, and weak consistency of $\widehat{D}^{\mathrm{corr}}$
  and $\widehat{\mathrm{CMCor}}^{\mathrm{corr}}$.
- `exists_nullSingleton_dHat_biased_and_inconsistent`,
  `exists_discrete_dHat_biased_and_inconsistent`: continuous and discrete counterexamples to
  unbiasedness and consistency of literal `varAbsDiffAsymKernel` and `dHat` (Erratum 4).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_34932

/-! ### 1. Corrected Variance and Correlation Estimators -/

section RepairedDefinitions

/-- Corrected asymmetric degree-$4$ kernel for $\mathrm{Var}(|X_1 - X_2|)$ replacing the erroneous
term $-4 x_0 x_1 \mathbf{1}\{x_0 < x_1\}$ in `varAbsDiffAsymKernel` by $-4 x_2 x_3$. -/
@[expose] noncomputable def varAbsDiffAsymKernelCorrected (x : Fin 4 → ℝ) : ℝ :=
  (x 0 - x 1) ^ 2 + 8 * max (x 0) (x 1) * x 2 -
    4 * max (x 0) (x 1) * max (x 2) (x 3) - 4 * x 2 * x 3

/-- Defining formula for `varAbsDiffAsymKernelCorrected`. -/
lemma varAbsDiffAsymKernelCorrected_def (x : Fin 4 → ℝ) :
    varAbsDiffAsymKernelCorrected x =
      (x 0 - x 1) ^ 2 + 8 * max (x 0) (x 1) * x 2 -
        4 * max (x 0) (x 1) * max (x 2) (x 3) - 4 * x 2 * x 3 := rfl

/-- Corrected symmetrized degree-$4$ kernel obtained by averaging `varAbsDiffAsymKernelCorrected`
over all $4! = 24$ coordinate permutations of `Fin 4`. -/
@[expose] noncomputable def varAbsDiffSymKernelCorrected (x : Fin 4 → ℝ) : ℝ :=
  (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), varAbsDiffAsymKernelCorrected (x ∘ σ)

/-- Defining formula for `varAbsDiffSymKernelCorrected`. -/
lemma varAbsDiffSymKernelCorrected_def (x : Fin 4 → ℝ) :
    varAbsDiffSymKernelCorrected x =
      (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), varAbsDiffAsymKernelCorrected (x ∘ σ) := rfl

/-- Corrected degree-$4$ $U$-statistic estimator $\widehat{D}^{\mathrm{corr}}$ of
$\mathrm{Var}(|X_1 - X_2|)$. -/
@[expose] noncomputable def dHatCorrected {n R : ℕ} (z : Fin n → ℝ × Fin R) : ℝ :=
  orderedUStatistic (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernelCorrected fun j ↦ (w j).1) z

/-- Defining formula for `dHatCorrected`. -/
lemma dHatCorrected_def {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    dHatCorrected z =
      orderedUStatistic
        (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernelCorrected fun j ↦ (w j).1) z := rfl

/-- Corrected non-parametric estimator
$\widehat{\mathrm{CMCor}}^{\mathrm{corr}} = \frac{\widehat{\mathrm{CM}}}
{\sqrt{\widehat{D}^{\mathrm{corr}} (R - 1)}}$ of `cmCorUnivariate`. -/
@[expose] noncomputable def cmCorHatCorrected {n R : ℕ} (z : Fin n → ℝ × Fin R) : ℝ :=
  cmHat z / √(dHatCorrected z * ((R : ℝ) - 1))

/-- Defining formula for `cmCorHatCorrected`. -/
lemma cmCorHatCorrected_def {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    cmCorHatCorrected z = cmHat z / √(dHatCorrected z * ((R : ℝ) - 1)) := rfl

end RepairedDefinitions

/-! ### 2. Symmetry, $L^2$ Regularity, Unbiasedness, and Consistency of Repaired Estimators -/

section RepairedProperties

private lemma perm_symm_avg_eq {f : (Fin 4 → ℝ) → ℝ} (e : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), f ((x ∘ e) ∘ σ) = ∑ τ : Equiv.Perm (Fin 4), f (x ∘ τ) := by
  refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun σ ↦ ?_
  rfl

/-- The corrected symmetrized kernel `varAbsDiffSymKernelCorrected` is symmetric. -/
theorem isSymmetricKernel_varAbsDiffSymKernelCorrected :
    IsSymmetricKernel varAbsDiffSymKernelCorrected := by
  intro e x
  rw [varAbsDiffSymKernelCorrected_def, varAbsDiffSymKernelCorrected_def, perm_symm_avg_eq e x]

/-- The literal symmetrized kernel `varAbsDiffSymKernel` is symmetric. -/
theorem isSymmetricKernel_varAbsDiffSymKernel : IsSymmetricKernel varAbsDiffSymKernel := by
  intro e x
  rw [varAbsDiffSymKernel_def, varAbsDiffSymKernel_def, perm_symm_avg_eq e x]

private lemma memLp_max {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {p : ℝ≥0∞}
    {f g : Ω → ℝ} (hf : MemLp f p ν) (hg : MemLp g p ν) :
    MemLp (fun ω ↦ max (f ω) (g ω)) p ν := by
  have heq : (fun ω ↦ max (f ω) (g ω)) = fun ω ↦ (2 : ℝ)⁻¹ * ((f ω + g ω) + ‖f ω - g ω‖) := by
    ext ω; rw [Real.norm_eq_abs]
    rcases le_total (f ω) (g ω) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [heq]
  exact ((hf.add hg).add (hf.sub hg).norm).const_mul _

private lemma memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 ν) (hg : MemLp g 4 ν) :
    MemLp (fun ω ↦ f ω * g ω) 2 ν := by
  have haes : AEStronglyMeasurable (fun ω ↦ f ω * g ω) ν :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hf4 : Integrable (fun ω ↦ (f ω) ^ 4) ν := by
    simpa only [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast,
      show ∀ r : ℝ, |r| ^ 4 = r ^ 4 from fun r ↦ by rw [show (4 : ℕ) = 2 * 2 by norm_num,
        pow_mul, sq_abs, ← pow_mul]] using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have hg4 : Integrable (fun ω ↦ (g ω) ^ 4) ν := by
    simpa only [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast,
      show ∀ r : ℝ, |r| ^ 4 = r ^ 4 from fun r ↦ by rw [show (4 : ℕ) = 2 * 2 by norm_num,
        pow_mul, sq_abs, ← pow_mul]] using hg.integrable_norm_rpow (by norm_num) (by norm_num)
  refine (memLp_two_iff_integrable_sq haes).mpr <|
    ((hf4.add hg4).const_mul (2 : ℝ)⁻¹).mono' (haes.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  have hsq : 2 * (f ω) ^ 2 * (g ω) ^ 2 ≤ (f ω) ^ 4 + (g ω) ^ 4 := by
    nlinarith [sq_nonneg ((f ω) ^ 2 - (g ω) ^ 2)]
  linarith

private lemma measurePreserving_permComp {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (fun (x : Fin 4 → α) ↦ x ∘ σ)
      (Measure.pi fun _ : Fin 4 ↦ ν) (Measure.pi fun _ : Fin 4 ↦ ν) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ ν) σ.symm
  have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ α) σ.symm) =
      fun x : Fin 4 → α ↦ x ∘ σ := by
    ext x j
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rwa [heq] at hmp

private lemma memLp_two_varAbsDiffAsymKernelCorrected_of_memLp_four {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 4 μ) :
    MemLp (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffAsymKernelCorrected fun j ↦ (w j).1)
      2 (Measure.pi fun _ : Fin 4 ↦ μ) := by
  let π4 : Measure (Fin 4 → ℝ × Fin R) := Measure.pi fun _ : Fin 4 ↦ μ
  have hc (j : Fin 4) : MemLp (fun w : Fin 4 → ℝ × Fin R ↦ (w j).1) 4 π4 :=
    hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 4 ↦ μ) j)
  have hsq01 : MemLp (fun w : Fin 4 → ℝ × Fin R ↦ ((w 0).1 - (w 1).1) ^ 2) 2 π4 := by
    simpa only [sq, Pi.sub_apply] using
      memLp_two_mul_of_memLp_four ((hc 0).sub (hc 1)) ((hc 0).sub (hc 1))
  have hm01 : MemLp (fun w : Fin 4 → ℝ × Fin R ↦ max (w 0).1 (w 1).1) 4 π4 :=
    memLp_max (hc 0) (hc 1)
  have hm23 : MemLp (fun w : Fin 4 → ℝ × Fin R ↦ max (w 2).1 (w 3).1) 4 π4 :=
    memLp_max (hc 2) (hc 3)
  have h1 : MemLp (fun w : Fin 4 → ℝ × Fin R ↦ 8 * max (w 0).1 (w 1).1 * (w 2).1) 2 π4 := by
    simpa only [mul_assoc] using (memLp_two_mul_of_memLp_four hm01 (hc 2)).const_mul 8
  have h2 : MemLp (fun w : Fin 4 → ℝ × Fin R ↦
      4 * max (w 0).1 (w 1).1 * max (w 2).1 (w 3).1) 2 π4 := by
    simpa only [mul_assoc] using (memLp_two_mul_of_memLp_four hm01 hm23).const_mul 4
  have h3 : MemLp (fun w : Fin 4 → ℝ × Fin R ↦ 4 * (w 2).1 * (w 3).1) 2 π4 := by
    simpa only [mul_assoc] using (memLp_two_mul_of_memLp_four (hc 2) (hc 3)).const_mul 4
  have heq : (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffAsymKernelCorrected fun j ↦ (w j).1) =
      fun w ↦ (((w 0).1 - (w 1).1) ^ 2 + 8 * max (w 0).1 (w 1).1 * (w 2).1) -
        4 * max (w 0).1 (w 1).1 * max (w 2).1 (w 3).1 - 4 * (w 2).1 * (w 3).1 := by
    ext w; exact varAbsDiffAsymKernelCorrected_def _
  rw [heq]
  exact (((hsq01.add h1).sub h2).sub h3)

/-- If $X \in L^4(\mu)$, then the corrected symmetrized kernel lies in $L^2(\mu^{\otimes 4})$. -/
theorem memLp_two_varAbsDiffSymKernelCorrected_of_memLp_four {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 4 μ) :
    MemLp (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernelCorrected fun j ↦ (w j).1)
      2 (Measure.pi fun _ : Fin 4 ↦ μ) := by
  have hasym := memLp_two_varAbsDiffAsymKernelCorrected_of_memLp_four μ hX
  have hperm (σ : Equiv.Perm (Fin 4)) :=
    hasym.comp_measurePreserving (measurePreserving_permComp μ σ)
  have heq : (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernelCorrected fun j ↦ (w j).1) =
      fun w ↦ (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
        ((fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffAsymKernelCorrected fun j ↦ (w j).1) ∘
          fun x ↦ x ∘ ⇑σ) w := by
    ext w; exact varAbsDiffSymKernelCorrected_def _
  rw [heq]
  exact (memLp_finsetSum Finset.univ fun σ _ ↦ hperm σ).const_mul _

private noncomputable def finFourArrowPairs (α : Type*) [MeasurableSpace α] :
    (Fin 4 → α) ≃ᵐ (α × α) × (α × α) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ α) (Equiv.swap 1 2)).trans
    TauCeti.finFourArrowPairPair

private lemma finFourArrowPairs_apply {α : Type*} [MeasurableSpace α] (x : Fin 4 → α) :
    finFourArrowPairs α x = ((x 0, x 1), (x 2, x 3)) := by
  dsimp [finFourArrowPairs]
  rw [MeasurableEquiv.trans_apply, TauCeti.finFourArrowPairPair_apply]
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.swap_apply_def]

private lemma measurePreserving_finFourArrowPairs {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (finFourArrowPairs α) (Measure.pi fun _ : Fin 4 ↦ μ)
      ((μ.prod μ).prod (μ.prod μ)) :=
  (TauCeti.measurePreserving_finFourArrowPairPair μ).comp
    (measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ μ) (Equiv.swap 1 2))

private lemma integrable_varAbsDiffAsymKernelCorrected_pi {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) :
    Integrable varAbsDiffAsymKernelCorrected (Measure.pi fun _ : Fin 4 ↦ ν) := by
  let π4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  have hc (j : Fin 4) : MemLp (fun x : Fin 4 → ℝ ↦ x j) 2 π4 :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 4 ↦ ν) j)
  have h01_mem : MemLp (fun x : Fin 4 → ℝ ↦ x 0 - x 1) 2 π4 := (hc 0).sub (hc 1)
  have hm01_mem : MemLp (fun x : Fin 4 → ℝ ↦ max (x 0) (x 1)) 2 π4 := memLp_max (hc 0) (hc 1)
  have hm23_mem : MemLp (fun x : Fin 4 → ℝ ↦ max (x 2) (x 3)) 2 π4 := memLp_max (hc 2) (hc 3)
  have hi_sq : Integrable (fun x : Fin 4 → ℝ ↦ (x 0 - x 1) ^ 2) π4 := h01_mem.integrable_sq
  have hi_m2 : Integrable (fun x : Fin 4 → ℝ ↦ 8 * max (x 0) (x 1) * x 2) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using (hm01_mem.integrable_mul (hc 2)).const_mul 8
  have hi_mm : Integrable (fun x : Fin 4 → ℝ ↦ 4 * max (x 0) (x 1) * max (x 2) (x 3)) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using (hm01_mem.integrable_mul hm23_mem).const_mul 4
  have hi_23 : Integrable (fun x : Fin 4 → ℝ ↦ 4 * x 2 * x 3) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using ((hc 2).integrable_mul (hc 3)).const_mul 4
  have heq : varAbsDiffAsymKernelCorrected = fun x : Fin 4 → ℝ ↦
      ((x 0 - x 1) ^ 2 + 8 * max (x 0) (x 1) * x 2) -
        4 * max (x 0) (x 1) * max (x 2) (x 3) - 4 * x 2 * x 3 := by
    ext x; exact varAbsDiffAsymKernelCorrected_def x
  rw [heq]
  exact ((hi_sq.add hi_m2).sub hi_mm).sub hi_23

private lemma integral_varAbsDiffAsymKernelCorrected_pi {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) :
    ∫ x : Fin 4 → ℝ, varAbsDiffAsymKernelCorrected x ∂(Measure.pi fun _ : Fin 4 ↦ ν) =
      Var[fun z : ℝ × ℝ ↦ |z.1 - z.2|; ν.prod ν] := by
  let π4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  let π2 : Measure (ℝ × ℝ) := ν.prod ν
  have hc (j : Fin 4) : MemLp (fun x : Fin 4 → ℝ ↦ x j) 2 π4 :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 4 ↦ ν) j)
  have h01_mem : MemLp (fun x : Fin 4 → ℝ ↦ x 0 - x 1) 2 π4 := (hc 0).sub (hc 1)
  have hm01_mem : MemLp (fun x : Fin 4 → ℝ ↦ max (x 0) (x 1)) 2 π4 := memLp_max (hc 0) (hc 1)
  have hm23_mem : MemLp (fun x : Fin 4 → ℝ ↦ max (x 2) (x 3)) 2 π4 := memLp_max (hc 2) (hc 3)
  have hi_sq : Integrable (fun x : Fin 4 → ℝ ↦ (x 0 - x 1) ^ 2) π4 := h01_mem.integrable_sq
  have hi_m2 : Integrable (fun x : Fin 4 → ℝ ↦ 8 * max (x 0) (x 1) * x 2) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using (hm01_mem.integrable_mul (hc 2)).const_mul 8
  have hi_mm : Integrable (fun x : Fin 4 → ℝ ↦ 4 * max (x 0) (x 1) * max (x 2) (x 3)) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using (hm01_mem.integrable_mul hm23_mem).const_mul 4
  have hi_23 : Integrable (fun x : Fin 4 → ℝ ↦ 4 * x 2 * x 3) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using ((hc 2).integrable_mul (hc 3)).const_mul 4
  have hi_add : Integrable (fun x : Fin 4 → ℝ ↦
      (x 0 - x 1) ^ 2 + 8 * max (x 0) (x 1) * x 2) π4 := hi_sq.add hi_m2
  have hi_sub : Integrable (fun x : Fin 4 → ℝ ↦
      (x 0 - x 1) ^ 2 + 8 * max (x 0) (x 1) * x 2 -
        4 * max (x 0) (x 1) * max (x 2) (x 3)) π4 := hi_add.sub hi_mm
  have hsplit : ∫ x : Fin 4 → ℝ, varAbsDiffAsymKernelCorrected x ∂π4 =
      ((∫ x, (x 0 - x 1) ^ 2 ∂π4) + 8 * ∫ x, max (x 0) (x 1) * x 2 ∂π4) -
        4 * (∫ x, max (x 0) (x 1) * max (x 2) (x 3) ∂π4) -
        4 * ∫ x, x 2 * x 3 ∂π4 := by
    simp_rw [varAbsDiffAsymKernelCorrected_def]
    rw [integral_sub hi_sub hi_23, integral_sub hi_add hi_mm, integral_add hi_sq hi_m2]
    simp_rw [mul_assoc, integral_const_mul]
  let m : ℝ := ∫ x : ℝ, x ∂ν
  let M : ℝ := ∫ p : ℝ × ℝ, max p.1 p.2 ∂π2
  let S₂ : ℝ := ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂π2
  have hmp4 := measurePreserving_finFourArrowPairs ν
  have hint_sq : ∫ x : Fin 4 → ℝ, (x 0 - x 1) ^ 2 ∂π4 = S₂ := by
    have hcomp := hmp4.integral_comp'
      (g := fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 - q.1.2) ^ 2)
    simp_rw [finFourArrowPairs_apply] at hcomp
    rw [hcomp, integral_fun_fst (f := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2), probReal_univ, one_smul]
  have hint_m2 : ∫ x : Fin 4 → ℝ, max (x 0) (x 1) * x 2 ∂π4 = M * m := by
    have hcomp := hmp4.integral_comp'
      (g := fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ max q.1.1 q.1.2 * q.2.1)
    simp_rw [finFourArrowPairs_apply] at hcomp
    rw [hcomp, integral_prod_mul (fun p : ℝ × ℝ ↦ max p.1 p.2) (fun q : ℝ × ℝ ↦ q.1),
      integral_fun_fst (f := fun x : ℝ ↦ x), probReal_univ, one_smul]
  have hint_mm : ∫ x : Fin 4 → ℝ, max (x 0) (x 1) * max (x 2) (x 3) ∂π4 = M * M := by
    have hcomp := hmp4.integral_comp'
      (g := fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ max q.1.1 q.1.2 * max q.2.1 q.2.2)
    simp_rw [finFourArrowPairs_apply] at hcomp
    rw [hcomp, integral_prod_mul (fun p : ℝ × ℝ ↦ max p.1 p.2) (fun q : ℝ × ℝ ↦ max q.1 q.2)]
  have hint_23 : ∫ x : Fin 4 → ℝ, x 2 * x 3 ∂π4 = m * m := by
    have hcomp := hmp4.integral_comp'
      (g := fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.2.1 * q.2.2)
    simp_rw [finFourArrowPairs_apply] at hcomp
    rw [hcomp, integral_fun_snd (f := fun q : ℝ × ℝ ↦ q.1 * q.2), probReal_univ, one_smul,
      integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
  have hp_fst : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 π2 := hν.comp_measurePreserving measurePreserving_fst
  have hp_snd : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 π2 := hν.comp_measurePreserving measurePreserving_snd
  have hdiff_mem : MemLp (fun p : ℝ × ℝ ↦ |p.1 - p.2|) 2 π2 := (hp_fst.sub hp_snd).norm
  have hvar : Var[fun z : ℝ × ℝ ↦ |z.1 - z.2|; π2] =
      S₂ - (∫ p : ℝ × ℝ, |p.1 - p.2| ∂π2) ^ 2 := by
    rw [variance_eq_sub hdiff_mem]
    congr 1; exact integral_congr_ae (ae_of_all _ fun p ↦ sq_abs _)
  have habs_int : ∫ p : ℝ × ℝ, |p.1 - p.2| ∂π2 = 2 * M - 2 * m := by
    have hpt (p : ℝ × ℝ) : |p.1 - p.2| = 2 * max p.1 p.2 - (p.1 + p.2) := by
      rcases le_total p.1 p.2 with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; ring
    simp_rw [hpt]
    have hm_prod : Integrable (fun p : ℝ × ℝ ↦ max p.1 p.2) π2 :=
      (memLp_max hp_fst hp_snd).integrable one_le_two
    have hp_sum : Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) π2 :=
      (hp_fst.integrable one_le_two).add (hp_snd.integrable one_le_two)
    rw [integral_sub (hm_prod.const_mul 2) hp_sum, integral_const_mul,
      integral_add (hp_fst.integrable one_le_two) (hp_snd.integrable one_le_two),
      integral_fun_fst (f := fun x : ℝ ↦ x), integral_fun_snd (f := fun y : ℝ ↦ y),
      probReal_univ, one_smul]
    dsimp [M, m]; ring
  rw [hsplit, hint_sq, hint_m2, hint_mm, hint_23, hvar, habs_int]
  ring

private lemma integral_perm_symm_pi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : (Fin 4 → α) → ℝ}
    (hf_int : Integrable f (Measure.pi fun _ : Fin 4 ↦ ν)) :
    ∫ x : Fin 4 → α, ((24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), f (x ∘ σ))
      ∂(Measure.pi fun _ : Fin 4 ↦ ν) =
      ∫ x : Fin 4 → α, f x ∂(Measure.pi fun _ : Fin 4 ↦ ν) := by
  let π4 : Measure (Fin 4 → α) := Measure.pi fun _ : Fin 4 ↦ ν
  have hperm (σ : Equiv.Perm (Fin 4)) : Integrable (fun x : Fin 4 → α ↦ f (x ∘ σ)) π4 :=
    (measurePreserving_permComp ν σ).integrable_comp_of_integrable hf_int
  have hmean (σ : Equiv.Perm (Fin 4)) : ∫ x : Fin 4 → α, f (x ∘ σ) ∂π4 = ∫ x, f x ∂π4 := by
    have hmp := measurePreserving_permComp ν σ
    have hf_map : AEStronglyMeasurable f (Measure.map (fun x : Fin 4 → α ↦ x ∘ σ) π4) :=
      hmp.map_eq.symm ▸ hf_int.aestronglyMeasurable
    conv_rhs => dsimp only [π4]; rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable hf_map).symm
  rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hperm σ]
  simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  dsimp only [π4]; ring

private lemma measurePreserving_pi_fst {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (w : Fin 4 → ℝ × Fin R) (j : Fin 4) ↦ (w j).1)
      (Measure.pi fun _ : Fin 4 ↦ μ) (Measure.pi fun _ : Fin 4 ↦ μ.map Prod.fst) :=
  measurePreserving_pi (fun _ : Fin 4 ↦ μ) (fun _ ↦ μ.map Prod.fst)
    fun _ ↦ ⟨measurable_fst, rfl⟩

private lemma variance_absDiff_eq_variance_map_fst {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] :
    Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; μ.prod μ] =
      Var[fun p : ℝ × ℝ ↦ |p.1 - p.2|; (μ.map Prod.fst).prod (μ.map Prod.fst)] := by
  have hmp : MeasurePreserving (Prod.map (Prod.fst : ℝ × Fin R → ℝ) Prod.fst)
      (μ.prod μ) ((μ.map Prod.fst).prod (μ.map Prod.fst)) :=
    (⟨measurable_fst, rfl⟩ : MeasurePreserving Prod.fst μ (μ.map Prod.fst)).prod
      ⟨measurable_fst, rfl⟩
  have hX_meas : AEMeasurable (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
      (Measure.map (Prod.map (Prod.fst : ℝ × Fin R → ℝ) Prod.fst) (μ.prod μ)) :=
    (continuous_fst.sub continuous_snd).abs.measurable.aemeasurable
  rw [← hmp.map_eq, variance_map hX_meas hmp.measurable.aemeasurable]
  rfl

private lemma integrable_varAbsDiffSymKernelCorrected_pi {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    Integrable (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernelCorrected fun j ↦ (w j).1)
      (Measure.pi fun _ : Fin 4 ↦ μ) := by
  have hν : MemLp id 2 (μ.map Prod.fst) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hX
  have hasym : Integrable (fun w : Fin 4 → ℝ × Fin R ↦
      varAbsDiffAsymKernelCorrected fun j ↦ (w j).1) (Measure.pi fun _ : Fin 4 ↦ μ) :=
    (measurePreserving_pi_fst μ).integrable_comp_of_integrable
      (integrable_varAbsDiffAsymKernelCorrected_pi hν)
  have hperm (σ : Equiv.Perm (Fin 4)) :
      Integrable (fun w : Fin 4 → ℝ × Fin R ↦
        varAbsDiffAsymKernelCorrected (fun j ↦ (w (σ j)).1)) (Measure.pi fun _ : Fin 4 ↦ μ) :=
    (measurePreserving_permComp μ σ).integrable_comp_of_integrable hasym
  have heq : (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernelCorrected fun j ↦ (w j).1) =
      fun w ↦ (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
        varAbsDiffAsymKernelCorrected (fun j ↦ (w (σ j)).1) := by
    ext w; exact varAbsDiffSymKernelCorrected_def _
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun σ _ ↦ hperm σ).const_mul _

/-- Population expectation of `varAbsDiffSymKernelCorrected` under $\mu^{\otimes 4}$ equals
$\mathrm{Var}(|X_1 - X_2|)$ whenever $X \in L^2(\mu)$. -/
theorem integral_varAbsDiffSymKernelCorrected_eq_variance {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    uStatMean μ (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernelCorrected fun j ↦ (w j).1) =
      Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; μ.prod μ] := by
  let ν : Measure ℝ := μ.map Prod.fst
  have hν : MemLp id 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hX
  have hmp := measurePreserving_pi_fst μ
  have hasym_int : Integrable varAbsDiffAsymKernelCorrected (Measure.pi fun _ : Fin 4 ↦ ν) :=
    integrable_varAbsDiffAsymKernelCorrected_pi hν
  have hsym_int : Integrable varAbsDiffSymKernelCorrected (Measure.pi fun _ : Fin 4 ↦ ν) := by
    have hperm (σ : Equiv.Perm (Fin 4)) :
        Integrable (fun x : Fin 4 → ℝ ↦ varAbsDiffAsymKernelCorrected (x ∘ σ))
          (Measure.pi fun _ : Fin 4 ↦ ν) :=
      (measurePreserving_permComp ν σ).integrable_comp_of_integrable hasym_int
    have heq : varAbsDiffSymKernelCorrected =
        fun x : Fin 4 → ℝ ↦ (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
          varAbsDiffAsymKernelCorrected (x ∘ σ) := by
      ext x; exact varAbsDiffSymKernelCorrected_def x
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun σ _ ↦ hperm σ).const_mul _
  rw [uStatMean_def]
  have hcomp :
      ∫ w : Fin 4 → ℝ × Fin R, varAbsDiffSymKernelCorrected (fun j ↦ (w j).1)
        ∂(Measure.pi fun _ : Fin 4 ↦ μ) =
      ∫ x : Fin 4 → ℝ, varAbsDiffSymKernelCorrected x ∂(Measure.pi fun _ : Fin 4 ↦ ν) := by
    have hsym_map : AEStronglyMeasurable varAbsDiffSymKernelCorrected
        (Measure.map (fun (w : Fin 4 → ℝ × Fin R) (j : Fin 4) ↦ (w j).1)
          (Measure.pi fun _ : Fin 4 ↦ μ)) :=
      hmp.map_eq.symm ▸ hsym_int.aestronglyMeasurable
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hsym_map]
  rw [hcomp]
  simp_rw [varAbsDiffSymKernelCorrected_def]
  rw [integral_perm_symm_pi ν hasym_int, integral_varAbsDiffAsymKernelCorrected_pi hν,
    variance_absDiff_eq_variance_map_fst μ]

/-- Finite-sample unbiasedness of `dHatCorrected` for all $4 \le n$ when $X \in L^2(\mu)$. -/
theorem integral_dHatCorrected_eq_variance {n R : ℕ} (hn : 4 ≤ n) (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    ∫ z : Fin n → ℝ × Fin R, dHatCorrected z ∂(Measure.pi fun _ : Fin n ↦ μ) =
      Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; μ.prod μ] := by
  simp_rw [dHatCorrected_def]
  rw [integral_orderedUStatistic_pi ⟨Fin.castLEEmb hn⟩ μ
    (integrable_varAbsDiffSymKernelCorrected_pi μ hX)]
  exact integral_varAbsDiffSymKernelCorrected_eq_variance μ hX

/-- Weak consistency $\widehat{D}^{\mathrm{corr}} \xrightarrow{p} \mathrm{Var}(|X_1 - X_2|)$
when $X \in L^4(\mu)$. -/
theorem tendsto_measureReal_abs_dHatCorrected_sub_ge {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 4 μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R |
          ε ≤ |dHatCorrected z -
            Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; μ.prod μ]|})
      atTop (𝓝 0) := by
  have hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ := hX.mono_exponent (by norm_num)
  have hsym : IsSymmetricKernel
      (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernelCorrected fun j ↦ (w j).1) :=
    fun e w ↦ isSymmetricKernel_varAbsDiffSymKernelCorrected e (fun j ↦ (w j).1)
  simp_rw [dHatCorrected_def, ← integral_varAbsDiffSymKernelCorrected_eq_variance μ hX2]
  exact tendsto_measureReal_abs_orderedUStatistic_sub_ge (r := 3) μ hsym
    (memLp_two_varAbsDiffSymKernelCorrected_of_memLp_four μ hX) hε

private lemma tendsto_measureReal_abs_sqrt_sub_ge {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {S : (n : ℕ) → Ω n → ℝ} {c : ℝ} (hc : 0 < c)
    (hS : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |S n ω - c|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |√(S n ω) - √c|}) atTop (𝓝 0) := by
  let δ : ℝ := min (c / 2) (ε * √c)
  have hδ : 0 < δ := lt_min (half_pos hc) (mul_pos hε (Real.sqrt_pos.mpr hc))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hS δ hδ)
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hS_pos : 0 < S n ω := by linarith [(abs_lt.mp (hlt.trans_le (min_le_left _ _))).1]
  have hden_pos : 0 < √(S n ω) + √c := add_pos (Real.sqrt_pos.mpr hS_pos) (Real.sqrt_pos.mpr hc)
  have hid : |√(S n ω) - √c| * (√(S n ω) + √c) = |S n ω - c| := by
    rw [← abs_of_pos hden_pos, ← abs_mul]
    congr 1
    calc (√(S n ω) - √c) * (√(S n ω) + √c) = (√(S n ω)) ^ 2 - (√c) ^ 2 := by ring
      _ = S n ω - c := by rw [Real.sq_sqrt hS_pos.le, Real.sq_sqrt hc.le]
  have habs : |√(S n ω) - √c| < ε := by
    have hlt2 := hlt.trans_le (min_le_right _ _)
    have hle_den : √c ≤ √(S n ω) + √c := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    calc |√(S n ω) - √c| = |S n ω - c| / (√(S n ω) + √c) := (eq_div_iff hden_pos.ne').mpr hid
      _ ≤ |S n ω - c| / √c := div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hc)
          hle_den
      _ < ε := (div_lt_iff₀ (Real.sqrt_pos.mpr hc)).mpr hlt2
  exact not_le_of_gt habs hω

/-- Weak consistency $\widehat{\mathrm{CMCor}}^{\mathrm{corr}} \xrightarrow{p} \mathrm{CMCor}$
when $X \in L^4(\mu)$, $2 \le R$, $p_k > 0$ for all $k$, and $\mathrm{Var}(|X_1 - X_2|) > 0$. -/
theorem tendsto_measureReal_abs_cmCorHatCorrected_sub_ge {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 4 μ)
    (hR : 2 ≤ R) (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hV : 0 < Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; μ.prod μ])
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R | ε ≤ |cmCorHatCorrected z - cmCorUnivariate μ|})
      atTop (𝓝 0) := by
  let V : ℝ := Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; μ.prod μ]
  have hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ := hX.mono_exponent (by norm_num)
  have hR1 : 0 < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
    linarith
  have hc_pos : 0 < V * ((R : ℝ) - 1) := mul_pos hV hR1
  have hden_pos : 0 < √(V * ((R : ℝ) - 1)) := Real.sqrt_pos.mpr hc_pos
  have hprod_conv : ∀ δ > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {z : Fin n → ℝ × Fin R | δ ≤ |dHatCorrected z * ((R : ℝ) - 1) - V * ((R : ℝ) - 1)|})
      atTop (𝓝 0) := by
    intro δ hδ
    have heq (n : ℕ) (z : Fin n → ℝ × Fin R) :
        |dHatCorrected z * ((R : ℝ) - 1) - V * ((R : ℝ) - 1)| =
          |dHatCorrected z - V| * ((R : ℝ) - 1) := by
      rw [← sub_mul, abs_mul, abs_of_pos hR1]
    simpa only [heq, ← div_le_iff₀ hR1] using
      tendsto_measureReal_abs_dHatCorrected_sub_ge μ hX (div_pos hδ hR1)
  have hsqrt_conv : ∀ δ > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {z : Fin n → ℝ × Fin R |
        δ ≤ |√(dHatCorrected z * ((R : ℝ) - 1)) - √(V * ((R : ℝ) - 1))|})
      atTop (𝓝 0) := fun δ hδ ↦ tendsto_measureReal_abs_sqrt_sub_ge hc_pos hprod_conv hδ
  have hinv_conv : ∀ δ > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {z : Fin n → ℝ × Fin R |
        δ ≤ |(√(dHatCorrected z * ((R : ℝ) - 1)))⁻¹ - (√(V * ((R : ℝ) - 1)))⁻¹|})
      atTop (𝓝 0) := fun δ hδ ↦ tendsto_measureReal_abs_inv_sub_ge hden_pos hsqrt_conv hδ
  have heq_est (n : ℕ) (z : Fin n → ℝ × Fin R) :
      cmCorHatCorrected z = cmHat z * (√(dHatCorrected z * ((R : ℝ) - 1)))⁻¹ := by
    rw [cmCorHatCorrected_def, div_eq_mul_inv]
  have heq_pop : cmCorUnivariate μ = cmUnivariate μ * (√(V * ((R : ℝ) - 1)))⁻¹ := by
    rw [cmCorUnivariate_def, Real.sqrt_mul hV.le, div_eq_mul_inv]
  simp_rw [heq_est, heq_pop]
  exact tendsto_measureReal_abs_mul_tendsto_zero
    (fun δ hδ ↦ tendsto_measureReal_abs_cmHat_sub_ge μ hX2 hp hδ) hinv_conv hε

end RepairedProperties

/-! ### 3. Continuous and Discrete Counterexamples to Literal `dHat` (Erratum 4) -/

section Counterexamples

private lemma varAbsDiffAsymKernel_eq_corrected_add (x : Fin 4 → ℝ) :
    varAbsDiffAsymKernel x =
      varAbsDiffAsymKernelCorrected x + 4 * x 2 * x 3 -
        4 * x 0 * x 1 * if x 0 < x 1 then 1 else 0 := by
  rw [varAbsDiffAsymKernel_def, varAbsDiffAsymKernelCorrected_def]; ring

private lemma memLp_two_varAbsDiffAsymKernel_pi {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 4 ν) :
    MemLp varAbsDiffAsymKernel 2 (Measure.pi fun _ : Fin 4 ↦ ν) := by
  let π4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  have hc (j : Fin 4) : MemLp (fun x : Fin 4 → ℝ ↦ x j) 4 π4 :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 4 ↦ ν) j)
  have hsq01 : MemLp (fun x : Fin 4 → ℝ ↦ (x 0 - x 1) ^ 2) 2 π4 := by
    simpa only [sq, Pi.sub_apply] using
      memLp_two_mul_of_memLp_four ((hc 0).sub (hc 1)) ((hc 0).sub (hc 1))
  have hm01 : MemLp (fun x : Fin 4 → ℝ ↦ max (x 0) (x 1)) 4 π4 := memLp_max (hc 0) (hc 1)
  have hm23 : MemLp (fun x : Fin 4 → ℝ ↦ max (x 2) (x 3)) 4 π4 := memLp_max (hc 2) (hc 3)
  have h1 : MemLp (fun x : Fin 4 → ℝ ↦ 8 * max (x 0) (x 1) * x 2) 2 π4 := by
    simpa only [mul_assoc] using (memLp_two_mul_of_memLp_four hm01 (hc 2)).const_mul 8
  have h2 : MemLp (fun x : Fin 4 → ℝ ↦ 4 * max (x 0) (x 1) * max (x 2) (x 3)) 2 π4 := by
    simpa only [mul_assoc] using (memLp_two_mul_of_memLp_four hm01 hm23).const_mul 4
  have hind_meas : Measurable (fun x : Fin 4 → ℝ ↦ if x 0 < x 1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1))
      measurable_const measurable_const
  have h3_base : MemLp (fun x : Fin 4 → ℝ ↦ 4 * x 0 * x 1) 2 π4 := by
    simpa only [mul_assoc] using (memLp_two_mul_of_memLp_four (hc 0) (hc 1)).const_mul 4
  have h3_aes : AEStronglyMeasurable
      (fun x : Fin 4 → ℝ ↦ 4 * x 0 * x 1 * if x 0 < x 1 then 1 else 0) π4 :=
    h3_base.aestronglyMeasurable.mul hind_meas.aestronglyMeasurable
  have h3 : MemLp (fun x : Fin 4 → ℝ ↦ 4 * x 0 * x 1 * if x 0 < x 1 then 1 else 0) 2 π4 := by
    refine (memLp_two_iff_integrable_sq h3_aes).mpr <|
      h3_base.integrable_sq.mono' (h3_aes.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    split_ifs <;> simp [sq_nonneg]
  have heq : varAbsDiffAsymKernel = fun x : Fin 4 → ℝ ↦
      (8 * max (x 0) (x 1) * x 2 + (x 0 - x 1) ^ 2) -
        4 * max (x 0) (x 1) * max (x 2) (x 3) -
        4 * x 0 * x 1 * if x 0 < x 1 then 1 else 0 := by
    ext x; exact varAbsDiffAsymKernel_def x
  rw [heq]
  exact ((h1.add hsq01).sub h2).sub h3

private lemma integrable_varAbsDiffAsymKernel_pi {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) :
    Integrable varAbsDiffAsymKernel (Measure.pi fun _ : Fin 4 ↦ ν) := by
  let π4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  have hc (j : Fin 4) : MemLp (fun x : Fin 4 → ℝ ↦ x j) 2 π4 :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 4 ↦ ν) j)
  have hcorr := integrable_varAbsDiffAsymKernelCorrected_pi hν
  have hi_23 : Integrable (fun x : Fin 4 → ℝ ↦ 4 * x 2 * x 3) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using ((hc 2).integrable_mul (hc 3)).const_mul 4
  have h01 : Integrable (fun x : Fin 4 → ℝ ↦ 4 * x 0 * x 1) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using ((hc 0).integrable_mul (hc 1)).const_mul 4
  have hind_meas : Measurable (fun x : Fin 4 → ℝ ↦ if x 0 < x 1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1))
      measurable_const measurable_const
  have hi_ind : Integrable (fun x : Fin 4 → ℝ ↦ 4 * x 0 * x 1 * if x 0 < x 1 then 1 else 0) π4 :=
    h01.mono (h01.aestronglyMeasurable.mul hind_meas.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        split_ifs
        · rw [mul_one]
        · rw [mul_zero, norm_zero]; exact norm_nonneg _)
  have heq : varAbsDiffAsymKernel = fun x : Fin 4 → ℝ ↦
      varAbsDiffAsymKernelCorrected x + 4 * x 2 * x 3 -
        4 * x 0 * x 1 * if x 0 < x 1 then 1 else 0 := by
    ext x; exact varAbsDiffAsymKernel_eq_corrected_add x
  rw [heq]
  exact (hcorr.add hi_23).sub hi_ind

private lemma integral_varAbsDiffAsymKernel_pi {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) :
    ∫ x : Fin 4 → ℝ, varAbsDiffAsymKernel x ∂(Measure.pi fun _ : Fin 4 ↦ ν) =
      Var[fun z : ℝ × ℝ ↦ |z.1 - z.2|; ν.prod ν] + 4 * (∫ x : ℝ, x ∂ν) ^ 2 -
        4 * ∫ p : ℝ × ℝ, (if p.1 < p.2 then p.1 * p.2 else 0) ∂(ν.prod ν) := by
  let π4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ν
  have hc (j : Fin 4) : MemLp (fun x : Fin 4 → ℝ ↦ x j) 2 π4 :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 4 ↦ ν) j)
  have hcorr := integrable_varAbsDiffAsymKernelCorrected_pi hν
  have hi_23 : Integrable (fun x : Fin 4 → ℝ ↦ 4 * x 2 * x 3) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using ((hc 2).integrable_mul (hc 3)).const_mul 4
  have h01 : Integrable (fun x : Fin 4 → ℝ ↦ 4 * x 0 * x 1) π4 := by
    simpa only [mul_assoc, Pi.mul_apply] using ((hc 0).integrable_mul (hc 1)).const_mul 4
  have hind_meas : Measurable (fun x : Fin 4 → ℝ ↦ if x 0 < x 1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1))
      measurable_const measurable_const
  have hi_ind : Integrable (fun x : Fin 4 → ℝ ↦ 4 * x 0 * x 1 * if x 0 < x 1 then 1 else 0) π4 :=
    h01.mono (h01.aestronglyMeasurable.mul hind_meas.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        split_ifs
        · rw [mul_one]
        · rw [mul_zero, norm_zero]; exact norm_nonneg _)
  have hmp4 := measurePreserving_finFourArrowPairs ν
  have hint_23 : ∫ x : Fin 4 → ℝ, 4 * x 2 * x 3 ∂π4 = 4 * (∫ x : ℝ, x ∂ν) ^ 2 := by
    have hcomp := hmp4.integral_comp'
      (g := fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ 4 * q.2.1 * q.2.2)
    simp_rw [finFourArrowPairs_apply] at hcomp
    rw [hcomp, integral_fun_snd (f := fun q : ℝ × ℝ ↦ 4 * q.1 * q.2), probReal_univ, one_smul]
    simp_rw [mul_assoc, integral_const_mul]
    rw [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), sq]
  have hint_ind : ∫ x : Fin 4 → ℝ, 4 * x 0 * x 1 * (if x 0 < x 1 then 1 else 0) ∂π4 =
      4 * ∫ p : ℝ × ℝ, (if p.1 < p.2 then p.1 * p.2 else 0) ∂(ν.prod ν) := by
    have hcomp := hmp4.integral_comp'
      (g := fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ if q.1.1 < q.1.2 then 4 * q.1.1 * q.1.2 else 0)
    simp_rw [finFourArrowPairs_apply] at hcomp
    have hpt (x : Fin 4 → ℝ) : 4 * x 0 * x 1 * (if x 0 < x 1 then (1 : ℝ) else 0) =
        if x 0 < x 1 then 4 * x 0 * x 1 else 0 := by split_ifs <;> ring
    simp_rw [hpt]
    rw [hcomp,
      integral_fun_fst (f := fun p : ℝ × ℝ ↦ if p.1 < p.2 then 4 * p.1 * p.2 else 0),
      probReal_univ, one_smul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only; split_ifs <;> ring
  have hadd : Integrable (fun x : Fin 4 → ℝ ↦
      varAbsDiffAsymKernelCorrected x + 4 * x 2 * x 3) π4 := hcorr.add hi_23
  simp_rw [varAbsDiffAsymKernel_eq_corrected_add]
  rw [integral_sub hadd hi_ind, integral_add hcorr hi_23,
    integral_varAbsDiffAsymKernelCorrected_pi hν, hint_23, hint_ind]

private lemma memLp_two_varAbsDiffSymKernel_of_memLp_four {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 4 μ) :
    MemLp (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernel fun j ↦ (w j).1)
      2 (Measure.pi fun _ : Fin 4 ↦ μ) := by
  have hν : MemLp id 4 (μ.map Prod.fst) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hX
  have hasym : MemLp (fun w : Fin 4 → ℝ × Fin R ↦
      varAbsDiffAsymKernel fun j ↦ (w j).1) 2 (Measure.pi fun _ : Fin 4 ↦ μ) :=
    (memLp_two_varAbsDiffAsymKernel_pi hν).comp_measurePreserving (measurePreserving_pi_fst μ)
  have hperm (σ : Equiv.Perm (Fin 4)) :=
    hasym.comp_measurePreserving (measurePreserving_permComp μ σ)
  have heq : (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernel fun j ↦ (w j).1) =
      fun w ↦ (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
        ((fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffAsymKernel fun j ↦ (w j).1) ∘
          fun x ↦ x ∘ ⇑σ) w := by
    ext w; exact varAbsDiffSymKernel_def _
  rw [heq]
  exact (memLp_finsetSum Finset.univ fun σ _ ↦ hperm σ).const_mul _

private lemma uStatMean_varAbsDiffSymKernel {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    uStatMean μ (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernel fun j ↦ (w j).1) =
      ∫ x : Fin 4 → ℝ, varAbsDiffAsymKernel x ∂(Measure.pi fun _ : Fin 4 ↦ μ.map Prod.fst) := by
  let ν : Measure ℝ := μ.map Prod.fst
  have hν : MemLp id 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hX
  have hasym_int := integrable_varAbsDiffAsymKernel_pi hν
  have hsym_int : Integrable varAbsDiffSymKernel (Measure.pi fun _ : Fin 4 ↦ ν) := by
    have hperm (σ : Equiv.Perm (Fin 4)) :
        Integrable (fun x : Fin 4 → ℝ ↦ varAbsDiffAsymKernel (x ∘ σ))
          (Measure.pi fun _ : Fin 4 ↦ ν) :=
      (measurePreserving_permComp ν σ).integrable_comp_of_integrable hasym_int
    have heq : varAbsDiffSymKernel = fun x : Fin 4 → ℝ ↦
        (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), varAbsDiffAsymKernel (x ∘ σ) := by
      ext x; exact varAbsDiffSymKernel_def x
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun σ _ ↦ hperm σ).const_mul _
  have hmp := measurePreserving_pi_fst μ
  have hcomp :
      ∫ w : Fin 4 → ℝ × Fin R, varAbsDiffSymKernel (fun j ↦ (w j).1)
        ∂(Measure.pi fun _ : Fin 4 ↦ μ) =
      ∫ x : Fin 4 → ℝ, varAbsDiffSymKernel x ∂(Measure.pi fun _ : Fin 4 ↦ ν) := by
    have hsym_map : AEStronglyMeasurable varAbsDiffSymKernel
        (Measure.map (fun (w : Fin 4 → ℝ × Fin R) (j : Fin 4) ↦ (w j).1)
          (Measure.pi fun _ : Fin 4 ↦ μ)) :=
      hmp.map_eq.symm ▸ hsym_int.aestronglyMeasurable
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hsym_map]
  rw [uStatMean_def, hcomp]
  simp_rw [varAbsDiffSymKernel_def]
  exact integral_perm_symm_pi ν hasym_int

private lemma integral_dHat_eq_integral_varAbsDiffAsymKernel {n R : ℕ} (hn : 4 ≤ n)
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    ∫ z : Fin n → ℝ × Fin R, dHat z ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ x : Fin 4 → ℝ, varAbsDiffAsymKernel x ∂(Measure.pi fun _ : Fin 4 ↦ μ.map Prod.fst) := by
  let ν : Measure ℝ := μ.map Prod.fst
  have hν : MemLp id 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hX
  have hasym_int : Integrable (fun w : Fin 4 → ℝ × Fin R ↦
      varAbsDiffAsymKernel fun j ↦ (w j).1) (Measure.pi fun _ : Fin 4 ↦ μ) :=
    (measurePreserving_pi_fst μ).integrable_comp_of_integrable
      (integrable_varAbsDiffAsymKernel_pi hν)
  have hperm (σ : Equiv.Perm (Fin 4)) :
      Integrable (fun w : Fin 4 → ℝ × Fin R ↦
        varAbsDiffAsymKernel (fun j ↦ (w (σ j)).1)) (Measure.pi fun _ : Fin 4 ↦ μ) :=
    (measurePreserving_permComp μ σ).integrable_comp_of_integrable hasym_int
  have hsym_int : Integrable (fun w : Fin 4 → ℝ × Fin R ↦
      varAbsDiffSymKernel fun j ↦ (w j).1) (Measure.pi fun _ : Fin 4 ↦ μ) := by
    have heq : (fun w : Fin 4 → ℝ × Fin R ↦ varAbsDiffSymKernel fun j ↦ (w j).1) =
        fun w ↦ (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
          varAbsDiffAsymKernel (fun j ↦ (w (σ j)).1) := by
      ext w; exact varAbsDiffSymKernel_def _
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun σ _ ↦ hperm σ).const_mul _
  simp_rw [dHat_def]
  rw [integral_orderedUStatistic_pi ⟨Fin.castLEEmb hn⟩ μ hsym_int]
  exact uStatMean_varAbsDiffSymKernel μ hX

private lemma not_tendsto_in_prob_of_tendsto_in_prob_ne {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → ℝ} {a b δ : ℝ} (hsep : 2 * δ ≤ |a - b|)
    (hX : Tendsto (fun n ↦ (P n).real {ω | δ ≤ |X n ω - a|}) atTop (𝓝 0)) :
    ¬ Tendsto (fun n ↦ (P n).real {ω | δ ≤ |X n ω - b|}) atTop (𝓝 0) := by
  intro hbad
  have hsum : Tendsto (fun n ↦ (P n).real {ω | δ ≤ |X n ω - a|} +
      (P n).real {ω | δ ≤ |X n ω - b|}) atTop (𝓝 0) := by
    simpa only [add_zero] using hX.add hbad
  have hge1 (n : ℕ) : (1 : ℝ) ≤ (P n).real {ω | δ ≤ |X n ω - a|} +
      (P n).real {ω | δ ≤ |X n ω - b|} := by
    have huniv : {ω : Ω n | δ ≤ |X n ω - a|} ∪ {ω : Ω n | δ ≤ |X n ω - b|} = Set.univ := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_contra! hlt
      have htri : |a - b| ≤ |X n ω - a| + |X n ω - b| := by
        rw [show a - b = (X n ω - b) - (X n ω - a) by ring]
        exact (abs_sub _ _).trans_eq (add_comm _ _)
      linarith
    calc (1 : ℝ) = (P n).real Set.univ := probReal_univ.symm
      _ = (P n).real ({ω | δ ≤ |X n ω - a|} ∪ {ω | δ ≤ |X n ω - b|}) := by rw [huniv]
      _ ≤ (P n).real {ω | δ ≤ |X n ω - a|} + (P n).real {ω | δ ≤ |X n ω - b|} :=
          measureReal_union_le _ _
  have hlim_ge : (1 : ℝ) ≤ 0 := ge_of_tendsto hsum (Eventually.of_forall hge1)
  linarith

/-- **Erratum 4 (Continuous atomless counterexample to literal `varAbsDiffAsymKernel` and `dHat`)**:
under the uniform law $\nu = \mathrm{Uniform}(0, 1)$ (satisfying `NullSingletonClass`) and
$\mu = \nu \otimes \delta_0$ on $\mathbb{R} \times \mathrm{Fin}\,2$, the true variance is
$\mathrm{Var}(|X_1 - X_2|) = 1/18$, whereas `varAbsDiffAsymKernel` and `dHat` have expectation
$5/9 \ne 1/18$ for all $n \ge 4$ and fail consistency in probability. -/
theorem exists_nullSingleton_dHat_biased_and_inconsistent :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      NullSingletonClass (μ.map Prod.fst) ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 4 μ ∧
      Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μ.prod μ] = 1 / 18 ∧
      (∫ x : Fin 4 → ℝ, varAbsDiffAsymKernel x ∂(Measure.pi fun _ ↦ μ.map Prod.fst)) = 5 / 9 ∧
      (∀ n : ℕ, 4 ≤ n →
        ∫ z : Fin n → ℝ × Fin 2, dHat z ∂(Measure.pi fun _ : Fin n ↦ μ) = 5 / 9) ∧
      (∀ n : ℕ, 4 ≤ n →
        ∫ z : Fin n → ℝ × Fin 2, dHat z ∂(Measure.pi fun _ : Fin n ↦ μ) ≠
          Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μ.prod μ]) ∧
      ¬ Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × Fin 2 |
            (1 / 4 : ℝ) ≤ |dHat z -
              Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μ.prod μ]|})
        atTop (𝓝 0) := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  let μ : Measure (ℝ × Fin 2) := ν.prod (Measure.dirac (0 : Fin 2))
  have hν_null : NullSingletonClass ν := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have h0 : volume ({x} ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
      measure_mono_null Set.inter_subset_left Real.volume_singleton
    simp [h0]⟩
  have hmap : μ.map Prod.fst = ν := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hν_mem4 : MemLp id 4 ν := by
    refine memLp_of_bounded (a := 0) (b := 1) ?_ aestronglyMeasurable_id 4
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)] with
      x hx
    exact ⟨hx.1.le, hx.2⟩
  have hX4 : MemLp (fun w : ℝ × Fin 2 ↦ w.1) 4 μ :=
    hν_mem4.comp_measurePreserving ⟨measurable_fst, hmap⟩
  have hX2 : MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ := hX4.mono_exponent (by norm_num)
  have hν_mem2 : MemLp id 2 ν := hν_mem4.mono_exponent (by norm_num)
  have hm : ∫ x : ℝ, x ∂ν = 1 / 2 := by
    simpa using TauCeti.Probability.integral_id_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hv_id : Var[id; ν] = 1 / 12 := by
    simpa using TauCeti.Probability.variance_id_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hx2 : ∫ x : ℝ, x ^ 2 ∂ν = 1 / 3 := by
    rw [variance_eq_sub hν_mem2] at hv_id
    change ∫ x : ℝ, x ^ 2 ∂ν - (∫ x : ℝ, x ∂ν) ^ 2 = 1 / 12 at hv_id
    rw [hm] at hv_id
    linarith
  have habs : ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ν.prod ν) = 1 / 3 := by
    rw [integral_abs_sub_prod_self ν, giniMeanDiff_uniformMeasure (a := (0 : ℝ)) (b := 1)
      zero_lt_one]
    norm_num
  have hsq_prod : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(ν.prod ν) = 1 / 6 := by
    have hp1 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (ν.prod ν) :=
      hν_mem2.comp_measurePreserving measurePreserving_fst
    have hp2 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (ν.prod ν) :=
      hν_mem2.comp_measurePreserving measurePreserving_snd
    have h1_sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (ν.prod ν) := hp1.integrable_sq
    have h2_sq : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (ν.prod ν) := hp2.integrable_sq
    have h12 : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (ν.prod ν) := by
      simpa only [Pi.mul_apply] using (hp1.integrable_mul hp2).const_mul 2
    have hdiff_sub : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * (p.1 * p.2)) (ν.prod ν) :=
      h1_sq.sub h12
    have hpt (p : ℝ × ℝ) : (p.1 - p.2) ^ 2 = p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2 := by ring
    simp_rw [hpt]
    rw [integral_add hdiff_sub h2_sq, integral_sub h1_sq h12, integral_const_mul,
      integral_fun_fst (f := fun x : ℝ ↦ x ^ 2),
      integral_fun_snd (f := fun y : ℝ ↦ y ^ 2),
      probReal_univ, one_smul, integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), hm, hx2]
    ring
  have hvar_ν : Var[fun p : ℝ × ℝ ↦ |p.1 - p.2|; ν.prod ν] = 1 / 18 := by
    have hp1 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (ν.prod ν) :=
      hν_mem2.comp_measurePreserving measurePreserving_fst
    have hp2 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (ν.prod ν) :=
      hν_mem2.comp_measurePreserving measurePreserving_snd
    have hdiff_mem : MemLp (fun p : ℝ × ℝ ↦ |p.1 - p.2|) 2 (ν.prod ν) := (hp1.sub hp2).norm
    rw [variance_eq_sub hdiff_mem]
    have hsq_eq : (∫ p : ℝ × ℝ, (|p.1 - p.2|) ^ 2 ∂(ν.prod ν)) =
        ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(ν.prod ν) :=
      integral_congr_ae (ae_of_all _ fun p ↦ sq_abs _)
    change (∫ p : ℝ × ℝ, (|p.1 - p.2|) ^ 2 ∂(ν.prod ν)) -
        (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ν.prod ν)) ^ 2 = 1 / 18
    rw [hsq_eq, hsq_prod, habs]
    norm_num
  have hvar_μ : Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μ.prod μ] = 1 / 18 := by
    rw [variance_absDiff_eq_variance_map_fst μ, hmap, hvar_ν]
  have hdiag : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hslice (x : ℝ) : ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      have hset : (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {x} := by
        ext y; simp [eq_comm]
      rw [hset, measure_singleton]
    simp_rw [hslice, lintegral_zero]
  have hlt_int : ∫ p : ℝ × ℝ, (if p.1 < p.2 then p.1 * p.2 else 0) ∂(ν.prod ν) = 1 / 8 := by
    let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then p.1 * p.2 else 0
    let g : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then p.1 * p.2 else 0
    have hswap : ∫ p : ℝ × ℝ, f p ∂(ν.prod ν) = ∫ p : ℝ × ℝ, g p ∂(ν.prod ν) := by
      have hc := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).integral_comp
        (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding g
      have heq : (fun p : ℝ × ℝ ↦ g p.swap) = f := by
        ext p; dsimp [f, g, Prod.swap]; split_ifs <;> ring
      rw [heq] at hc
      exact hc
    have hp1 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (ν.prod ν) :=
      hν_mem2.comp_measurePreserving measurePreserving_fst
    have hp2 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (ν.prod ν) :=
      hν_mem2.comp_measurePreserving measurePreserving_snd
    have hp_mul : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (ν.prod ν) := hp1.integrable_mul hp2
    have hf_int : Integrable f (ν.prod ν) := by
      refine hp_mul.mono
        (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          (measurable_fst.mul measurable_snd) measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      dsimp [f]; split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    have hg_int : Integrable g (ν.prod ν) := by
      refine hp_mul.mono
        (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          (measurable_fst.mul measurable_snd) measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      dsimp [g]; split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    have hae : ∀ᵐ p ∂(ν.prod ν), p.1 ≠ p.2 :=
      ae_iff.mpr (by simpa only [Set.compl_ofPred, not_not] using hdiag)
    have hadd_ae : (fun p : ℝ × ℝ ↦ f p + g p) =ᵐ[ν.prod ν] fun p : ℝ × ℝ ↦ p.1 * p.2 := by
      filter_upwards [hae] with p (hp : p.1 ≠ p.2)
      dsimp [f, g]
      rcases lt_trichotomy p.1 p.2 with h1 | h1 | h1
      · simp [h1, h1.asymm]
      · exact absurd h1 hp
      · simp [h1, h1.asymm]
    have hsum : 2 * ∫ p : ℝ × ℝ, f p ∂(ν.prod ν) = 1 / 4 := by
      calc 2 * ∫ p : ℝ × ℝ, f p ∂(ν.prod ν)
          = (∫ p : ℝ × ℝ, f p ∂(ν.prod ν)) + ∫ p : ℝ × ℝ, g p ∂(ν.prod ν) := by
            rw [hswap]; ring
        _ = ∫ p : ℝ × ℝ, (f p + g p) ∂(ν.prod ν) := (integral_add hf_int hg_int).symm
        _ = ∫ p : ℝ × ℝ, p.1 * p.2 ∂(ν.prod ν) := integral_congr_ae hadd_ae
        _ = (∫ x : ℝ, x ∂ν) * (∫ y : ℝ, y ∂ν) :=
            integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
        _ = 1 / 4 := by rw [hm]; norm_num
    linarith
  have hasym_int :
      ∫ x : Fin 4 → ℝ, varAbsDiffAsymKernel x ∂(Measure.pi fun _ ↦ μ.map Prod.fst) = 5 / 9 := by
    rw [hmap, integral_varAbsDiffAsymKernel_pi hν_mem2, hvar_ν, hm, hlt_int]
    norm_num
  have hdHat_exp (n : ℕ) (hn : 4 ≤ n) :
      ∫ z : Fin n → ℝ × Fin 2, dHat z ∂(Measure.pi fun _ : Fin n ↦ μ) = 5 / 9 := by
    rw [integral_dHat_eq_integral_varAbsDiffAsymKernel hn μ hX2, hasym_int]
  have hcons_asym :
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × Fin 2 | (1 / 4 : ℝ) ≤ |dHat z - 5 / 9|})
        atTop (𝓝 0) := by
    have hmean : uStatMean μ (fun w : Fin 4 → ℝ × Fin 2 ↦ varAbsDiffSymKernel fun j ↦ (w j).1) =
        5 / 9 := by
      rw [uStatMean_varAbsDiffSymKernel μ hX2, hasym_int]
    have hsym : IsSymmetricKernel
        (fun w : Fin 4 → ℝ × Fin 2 ↦ varAbsDiffSymKernel fun j ↦ (w j).1) :=
      fun e w ↦ isSymmetricKernel_varAbsDiffSymKernel e (fun j ↦ (w j).1)
    simp_rw [dHat_def, ← hmean]
    exact tendsto_measureReal_abs_orderedUStatistic_sub_ge (r := 3) μ hsym
      (memLp_two_varAbsDiffSymKernel_of_memLp_four μ hX4) (by norm_num)
  refine ⟨μ, inferInstance, hmap.symm ▸ hν_null, hX4, hvar_μ, hasym_int, hdHat_exp,
    fun n hn ↦ ?_, ?_⟩
  · rw [hdHat_exp n hn, hvar_μ]; norm_num
  · rw [hvar_μ]
    exact not_tendsto_in_prob_of_tendsto_in_prob_ne (by norm_num) hcons_asym

private lemma integral_twoDirac (f : ℝ → ℝ) :
    ∫ x, f x ∂((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℝ) + Measure.dirac (2 : ℝ))) =
      2⁻¹ * (f 1 + f 2) := by
  rw [integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
    (integrable_dirac eNorm_lt_top), integral_dirac f 1, integral_dirac f 2]
  simp [smul_eq_mul]

/-- **Erratum 4 (Discrete two-point counterexample to literal `varAbsDiffAsymKernel` and
`dHat`)**: under the symmetric two-point distribution $\nu_d = \frac{1}{2}(\delta_1 + \delta_2)$
and $\mu_d = \nu_d \otimes \delta_0$, the true variance is $\mathrm{Var}(|X_1 - X_2|) = 1/4$,
whereas `varAbsDiffAsymKernel` and `dHat` have expectation $29/4 \ne 1/4$ for all $n \ge 4$ and
fail consistency in probability. -/
theorem exists_discrete_dHat_biased_and_inconsistent :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 4 μ ∧
      Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μ.prod μ] = 1 / 4 ∧
      (∫ x : Fin 4 → ℝ, varAbsDiffAsymKernel x ∂(Measure.pi fun _ ↦ μ.map Prod.fst)) =
        29 / 4 ∧
      (∀ n : ℕ, 4 ≤ n →
        ∫ z : Fin n → ℝ × Fin 2, dHat z ∂(Measure.pi fun _ : Fin n ↦ μ) = 29 / 4) ∧
      (∀ n : ℕ, 4 ≤ n →
        ∫ z : Fin n → ℝ × Fin 2, dHat z ∂(Measure.pi fun _ : Fin n ↦ μ) ≠
          Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μ.prod μ]) ∧
      ¬ Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × Fin 2 |
            (1 : ℝ) ≤ |dHat z -
              Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μ.prod μ]|})
        atTop (𝓝 0) := by
  let νd : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℝ) + Measure.dirac (2 : ℝ))
  let μd : Measure (ℝ × Fin 2) := νd.prod (Measure.dirac (0 : Fin 2))
  have hνd_prob : IsProbabilityMeasure νd := by
    refine ⟨?_⟩
    simp only [νd, smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply]
    have h2 : (1 : ℝ≥0∞) + 1 = 2 := one_add_one_eq_two
    rw [h2, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hmap : μd.map Prod.fst = νd := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hνd_mem4 : MemLp id 4 νd :=
    ((memLp_dirac eNorm_lt_top).add_measure (memLp_dirac eNorm_lt_top)).smul_measure
      (ENNReal.inv_ne_top.mpr (by norm_num))
  have hX4 : MemLp (fun w : ℝ × Fin 2 ↦ w.1) 4 μd :=
    hνd_mem4.comp_measurePreserving ⟨measurable_fst, hmap⟩
  have hX2 : MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μd := hX4.mono_exponent (by norm_num)
  have hνd_mem2 : MemLp id 2 νd := hνd_mem4.mono_exponent (by norm_num)
  have hm : ∫ x : ℝ, x ∂νd = 3 / 2 := by
    rw [integral_twoDirac]; norm_num
  have hprod_eval (g : ℝ × ℝ → ℝ) (hg : Integrable g (νd.prod νd)) :
      ∫ p : ℝ × ℝ, g p ∂(νd.prod νd) =
        2⁻¹ * ((2⁻¹ * (g (1, 1) + g (1, 2))) + (2⁻¹ * (g (2, 1) + g (2, 2)))) := by
    rw [integral_prod _ hg]
    have hin (x : ℝ) : ∫ y : ℝ, g (x, y) ∂νd = 2⁻¹ * (g (x, 1) + g (x, 2)) := integral_twoDirac _
    simp_rw [hin]
    exact integral_twoDirac fun x ↦ 2⁻¹ * (g (x, 1) + g (x, 2))
  have hp1 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (νd.prod νd) :=
    hνd_mem2.comp_measurePreserving measurePreserving_fst
  have hp2 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (νd.prod νd) :=
    hνd_mem2.comp_measurePreserving measurePreserving_snd
  have habs_int : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (νd.prod νd) :=
    (hp1.sub hp2).norm.integrable one_le_two
  have habs : ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(νd.prod νd) = 1 / 2 := by
    rw [hprod_eval _ habs_int]
    norm_num
  have hsq_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (νd.prod νd) := by
    simpa only [sq, Pi.sub_apply] using (hp1.sub hp2).integrable_sq
  have hsq_prod : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(νd.prod νd) = 1 / 2 := by
    rw [hprod_eval _ hsq_int]
    norm_num
  have hvar_νd : Var[fun p : ℝ × ℝ ↦ |p.1 - p.2|; νd.prod νd] = 1 / 4 := by
    have hdiff_mem : MemLp (fun p : ℝ × ℝ ↦ |p.1 - p.2|) 2 (νd.prod νd) := (hp1.sub hp2).norm
    rw [variance_eq_sub hdiff_mem]
    have hsq_eq : (∫ p : ℝ × ℝ, (|p.1 - p.2|) ^ 2 ∂(νd.prod νd)) =
        ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(νd.prod νd) :=
      integral_congr_ae (ae_of_all _ fun p ↦ sq_abs _)
    change (∫ p : ℝ × ℝ, (|p.1 - p.2|) ^ 2 ∂(νd.prod νd)) -
        (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(νd.prod νd)) ^ 2 = 1 / 4
    rw [hsq_eq, hsq_prod, habs]
    norm_num
  have hvar_μd : Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μd.prod μd] = 1 / 4 := by
    rw [variance_absDiff_eq_variance_map_fst μd, hmap, hvar_νd]
  have hlt_int : ∫ p : ℝ × ℝ, (if p.1 < p.2 then p.1 * p.2 else 0) ∂(νd.prod νd) = 1 / 2 := by
    have hp_mul : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (νd.prod νd) := hp1.integrable_mul hp2
    have hind : Integrable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then p.1 * p.2 else 0) (νd.prod νd) :=
      hp_mul.mono
        (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          (measurable_fst.mul measurable_snd) measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          split_ifs
          · exact le_rfl
          · exact norm_zero.trans_le (norm_nonneg _))
    rw [hprod_eval _ hind]
    norm_num
  have hasym_int :
      ∫ x : Fin 4 → ℝ, varAbsDiffAsymKernel x ∂(Measure.pi fun _ ↦ μd.map Prod.fst) =
        29 / 4 := by
    rw [hmap, integral_varAbsDiffAsymKernel_pi hνd_mem2, hvar_νd, hm, hlt_int]
    norm_num
  have hdHat_exp (n : ℕ) (hn : 4 ≤ n) :
      ∫ z : Fin n → ℝ × Fin 2, dHat z ∂(Measure.pi fun _ : Fin n ↦ μd) = 29 / 4 := by
    rw [integral_dHat_eq_integral_varAbsDiffAsymKernel hn μd hX2, hasym_int]
  have hcons_asym :
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μd).real
          {z : Fin n → ℝ × Fin 2 | (1 : ℝ) ≤ |dHat z - 29 / 4|})
        atTop (𝓝 0) := by
    have hmean : uStatMean μd
        (fun w : Fin 4 → ℝ × Fin 2 ↦ varAbsDiffSymKernel fun j ↦ (w j).1) = 29 / 4 := by
      rw [uStatMean_varAbsDiffSymKernel μd hX2, hasym_int]
    have hsym : IsSymmetricKernel
        (fun w : Fin 4 → ℝ × Fin 2 ↦ varAbsDiffSymKernel fun j ↦ (w j).1) :=
      fun e w ↦ isSymmetricKernel_varAbsDiffSymKernel e (fun j ↦ (w j).1)
    simp_rw [dHat_def, ← hmean]
    exact tendsto_measureReal_abs_orderedUStatistic_sub_ge (r := 3) μd hsym
      (memLp_two_varAbsDiffSymKernel_of_memLp_four μd hX4) (by norm_num)
  refine ⟨μd, inferInstance, hX4, hvar_μd, hasym_int, hdHat_exp, fun n hn ↦ ?_, ?_⟩
  · rw [hdHat_exp n hn, hvar_μd]; norm_num
  · rw [hvar_μd]
    exact not_tendsto_in_prob_of_tendsto_in_prob_ne (by norm_num) hcons_asym

end Counterexamples

end Papers.arxiv_2610_34932
