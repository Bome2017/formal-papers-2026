module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.FokkerPlanckOps

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Stationary Fokker–Planck Equation and Continuous-Time Switching Minorization

Section 2 stationary Fokker–Planck equation $\mathcal{A}^* \rho = 0$ and continuous-time
three-stage switching semigroup minorization for A. Sharma, *Switching Hamiltonian Monte Carlo
for sampling from mixture distributions* (`arXiv:2606.13234v1`).

## Main declarations

* `Papers.arxiv_2606_13234.opRStar_gaussian_eq_self`,
  `opBStar_add_opEStar_boltzmannUnnorm_eq_zero`,
  `opAStar_boltzmannUnnorm_eq_zero`, `opAStar_boltzmannDensity_eq_zero`.
* `Papers.arxiv_2606_13234.switchingMixtureMeasure`,
  `Papers.arxiv_2606_13234.switching_semigroup_minorization`,
  `Papers.arxiv_2606_13234.switching_semigroup_minorization_witness`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 2 (lines 190–206): `A^* ρ = 0` under `IsStationarySwitching` and
  `SatisfiesDetailedBalance`.
* Section 2 (lines 226–272): three-stage minorization (`eq:CK_bound`, `eq:bound3`, `eq:bound1`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace MatrixOrder ContDiff Gradient ENNReal
namespace Papers.arxiv_2606_13234

/-! ### 3. Stationary Fokker–Planck Equation `A^* ρ = 0` -/

section StationaryFokkerPlanck
variable {d m : ℕ}

private lemma gaussian_normalization_integral :
    (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-‖z‖ ^ 2 / 2) = 1 := by
  have h1 : (∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂(stdGaussian _)) = 1 := by
    simp [integral_const]
  rw [show stdGaussian (EuclideanSpace ℝ (Fin d)) = volume.withDensity fun z ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) from by
        simpa only [Fintype.card_fin] using
          (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d)),
    TauCeti.Probability.integral_withDensity_ofReal
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ _).aemeasurable
      (ae_of_all _ fun _ ↦ by positivity)] at h1
  simpa only [smul_eq_mul, mul_one, integral_const_mul] using h1

/-- `opRStar` fixes every function of the form `(p, i) ↦ c p.1 i * exp (-‖p.2‖^2 / 2)` for
`0 < φ ≤ π / 2`. -/
theorem opRStar_gaussian_eq_self {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    (c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opRStar φ (fun z ↦ c z.1.1 z.2 * Real.exp (-‖z.1.2‖ ^ 2 / 2)) (p, i) =
      c p.1 i * Real.exp (-‖p.2‖ ^ 2 / 2) := by
  have hsp : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (lt_of_le_of_lt hφpi (by linarith [Real.pi_pos]))
  have hsn : Real.sin φ ≠ 0 := hsp.ne'
  have hsq : ∀ w : EuclideanSpace ℝ (Fin d),
      -‖w‖ ^ 2 / 2 + -‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2) =
        -‖p.2‖ ^ 2 / 2 + -‖w - Real.cos φ • p.2‖ ^ 2 / (2 * Real.sin φ ^ 2) := fun w ↦ by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, real_inner_smul_right, real_inner_smul_right, real_inner_comm w p.2]
    have hs2 : 2 * Real.sin φ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hsn)
    field_simp [hs2]; linear_combination -(‖w‖ ^ 2 - ‖p.2‖ ^ 2) * Real.sin_sq_add_cos_sq φ
  have hint_eval : ∫ w : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖w - Real.cos φ • p.2‖ ^ 2 / (2 * Real.sin φ ^ 2)) =
      (Real.sin φ) ^ d * ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) := by
    have hs := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun y ↦ Real.exp (-‖y‖ ^ 2 / (2 * Real.sin φ ^ 2))) (Real.sin φ)
    rw [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_of_pos (pow_pos hsp d),
      show (fun u : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-‖Real.sin φ • u‖ ^ 2 / (2 * Real.sin φ ^ 2))) =
        fun u ↦ Real.exp (-‖u‖ ^ 2 / 2) from funext fun u ↦ by
          rw [norm_smul, Real.norm_of_nonneg hsp.le, mul_pow, show -(Real.sin φ ^ 2 * ‖u‖ ^ 2) /
            (2 * Real.sin φ ^ 2) = -‖u‖ ^ 2 / 2 by field_simp [hsn]]] at hs
    rw [integral_sub_right_eq_self
        (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖y‖ ^ 2 / (2 * Real.sin φ ^ 2)))
        (Real.cos φ • p.2),
      ← one_mul (∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-‖y‖ ^ 2 / (2 * Real.sin φ ^ 2))),
      ← mul_inv_cancel₀ (pow_pos hsp d).ne', mul_assoc, ← hs]
  have hnorm : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sin φ) ^ (-(d : ℝ)) * (Real.sin φ) ^ d *
      ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) = 1 := by
    rw [← Real.rpow_natCast (Real.sin φ) d, mul_assoc ((2 * Real.pi) ^ (-(d : ℝ) / 2)),
      ← Real.rpow_add hsp, neg_add_cancel, Real.rpow_zero, mul_one]
    exact gaussian_normalization_integral (d := d)
  rw [opRStar_apply, show (fun w : EuclideanSpace ℝ (Fin d) ↦ c p.1 i * Real.exp (-‖w‖ ^ 2 / 2) *
      Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) = fun w ↦
      (c p.1 i * Real.exp (-‖p.2‖ ^ 2 / 2)) * Real.exp (-‖w - Real.cos φ • p.2‖ ^ 2 /
        (2 * Real.sin φ ^ 2)) from funext fun w ↦ by
      rw [mul_assoc, ← Real.exp_add, hsq w, Real.exp_add, mul_assoc],
    integral_const_mul, hint_eval, show (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      (Real.sin φ) ^ (-(d : ℝ)) * (c p.1 i * Real.exp (-‖p.2‖ ^ 2 / 2) * ((Real.sin φ) ^ d *
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2))) =
      (c p.1 i * Real.exp (-‖p.2‖ ^ 2 / 2)) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (Real.sin φ) ^ (-(d : ℝ)) * (Real.sin φ) ^ d *
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2)) by ring, hnorm, mul_one]

/-- Exact cancellation `B^* ρ + E^* ρ = 0` on `boltzmannUnnorm U w`. -/
theorem opBStar_add_opEStar_boltzmannUnnorm_eq_zero
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hU : ∀ i, ContDiff ℝ 1 (U i))
    (w : Fin m → ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) (lam : ℝ)
    (z : RegimeState d m) :
    opBStar U (boltzmannUnnorm U w) z + opEStar φ lam (boltzmannUnnorm U w) z = 0 := by
  rcases z with ⟨⟨x, v⟩, i⟩
  have hR_fix : opRStar φ (boltzmannUnnorm U w) ((x, v), i) = boltzmannUnnorm U w ((x, v), i) := by
    rw [show boltzmannUnnorm U w = fun z : RegimeState d m ↦ (w z.2 * Real.exp (-U z.2 z.1.1)) *
        Real.exp (-‖z.1.2‖ ^ 2 / 2) from funext fun ⟨⟨x', v'⟩, j⟩ ↦ by
      simp only [boltzmannUnnorm_apply]
      rw [show -U j x' - ‖v'‖ ^ 2 / 2 = -U j x' + -‖v'‖ ^ 2 / 2 by ring, Real.exp_add]; ring]
    exact opRStar_gaussian_eq_self hφ0 hφpi (fun x' j ↦ w j * Real.exp (-U j x')) (x, v) i
  have hv_grad : gradient (fun v' ↦ boltzmannUnnorm U w ((x, v'), i)) v =
      (-boltzmannUnnorm U w ((x, v), i)) • v := by
    have hexp := (Real.hasDerivAt_exp _).comp_hasGradientAt
      (TauCeti.hasGradientAt_mul_norm_sq_add (-1 : ℝ) 0 v)
    rw [show (fun v' ↦ boltzmannUnnorm U w ((x, v'), i)) = (w i * Real.exp (-U i x)) •
        (Real.exp ∘ fun v' : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) / 2 * ‖v'‖ ^ 2 + 0) from
      funext fun v' ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, boltzmannUnnorm_apply, add_zero]
        rw [show -U i x - ‖v'‖ ^ 2 / 2 = -U i x + -1 / 2 * ‖v'‖ ^ 2 by ring, Real.exp_add]; ring,
      TauCeti.gradient_const_smul, RCLike.conj_to_real, hexp.gradient, smul_smul, smul_smul,
      add_zero, boltzmannUnnorm_apply]
    dsimp only; rw [show -U i x - ‖v‖ ^ 2 / 2 = -U i x + -1 / 2 * ‖v‖ ^ 2 by ring, Real.exp_add]
    congr 1; ring
  have hx_grad : gradient (fun y ↦ boltzmannUnnorm U w ((y, v), i)) x =
      (-boltzmannUnnorm U w ((x, v), i)) • gradient (U i) x := by
    have hneg : HasGradientAt (fun y ↦ -U i y) (-gradient (U i) x) x :=
      hasGradientAt_iff_hasFDerivAt.mpr (by
        rw [map_neg]
        exact ((hU i).differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.neg)
    have hexp := (Real.hasDerivAt_exp _).comp_hasGradientAt hneg
    rw [show (fun y ↦ boltzmannUnnorm U w ((y, v), i)) =
        (w i * Real.exp (-‖v‖ ^ 2 / 2)) • (Real.exp ∘ fun y ↦ -U i y) from funext fun y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, boltzmannUnnorm_apply]
      rw [show -U i y - ‖v‖ ^ 2 / 2 = -‖v‖ ^ 2 / 2 + -U i y by ring, Real.exp_add]; ring,
      TauCeti.gradient_const_smul, RCLike.conj_to_real, hexp.gradient, smul_smul, smul_neg,
      ← neg_smul, boltzmannUnnorm_apply]
    dsimp only; rw [show -U i x - ‖v‖ ^ 2 / 2 = -‖v‖ ^ 2 / 2 + -U i x by ring, Real.exp_add]
    congr 1; ring
  rw [opBStar_apply, opEStar_apply]; dsimp only
  rw [hv_grad, hx_grad, hR_fix, sub_self, mul_zero, add_zero, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (gradient (U i) x) v]; ring

/-- **Stationary Fokker–Planck equation** (`opAStar` on unnormalized Boltzmann density):
under `IsStationarySwitching U w Q`, `A^* (boltzmannUnnorm U w) = 0` everywhere. -/
theorem opAStar_boltzmannUnnorm_eq_zero {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} (hU : ∀ i, ContDiff ℝ 1 (U i))
    (w : Fin m → ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) (lam : ℝ)
    (hstat : IsStationarySwitching U w Q) (z : RegimeState d m) :
    opAStar U Q φ lam (boltzmannUnnorm U w) z = 0 := by
  rcases z with ⟨⟨x, v⟩, i⟩
  rw [opAStar_apply, opBStar_add_opEStar_boltzmannUnnorm_eq_zero hU w hφ0 hφpi lam ((x, v), i),
    zero_add, opSStar_apply]
  exact (isStationarySwitching_iff_boltzmannUnnorm.mp hstat) x v i

/-- **Stationary Fokker–Planck equation** (`opAStar` on normalized Boltzmann density):
under `IsStationarySwitching U w Q`, `A^* (boltzmannDensity U w) = 0` everywhere. -/
theorem opAStar_boltzmannDensity_eq_zero {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} (hU : ∀ i, ContDiff ℝ 1 (U i))
    (w : Fin m → ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) (lam : ℝ)
    (hstat : IsStationarySwitching U w Q) (z : RegimeState d m) :
    opAStar U Q φ lam (boltzmannDensity U w) z = 0 := by
  rcases z with ⟨p, i⟩
  rw [show boltzmannDensity U w = (partitionZ U w)⁻¹ • boltzmannUnnorm U w from
      funext fun q ↦ by simp [boltzmannDensity_apply, div_eq_inv_mul],
    opAStar_apply, opBStar_smul, opEStar_smul, opSStar_smul, ← mul_add, ← mul_add,
    ← opAStar_apply U Q φ lam (boltzmannUnnorm U w) p i,
    opAStar_boltzmannUnnorm_eq_zero hU w hφ0 hφpi lam hstat (p, i), mul_zero]

/-- Stationary Fokker–Planck equation for `boltzmannUnnorm` under detailed balance. -/
theorem opAStar_boltzmannUnnorm_eq_zero_of_detailedBalance
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ i, ContDiff ℝ 1 (U i)) (hQ : IsMarkovSwitchingMatrix Q)
    (w : Fin m → ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) (lam : ℝ)
    (hdb : SatisfiesDetailedBalance U w Q) (z : RegimeState d m) :
    opAStar U Q φ lam (boltzmannUnnorm U w) z = 0 :=
  opAStar_boltzmannUnnorm_eq_zero hU w hφ0 hφpi lam (hdb.isStationarySwitching hQ) z

/-- Stationary Fokker–Planck equation for `boltzmannDensity` under detailed balance. -/
theorem opAStar_boltzmannDensity_eq_zero_of_detailedBalance
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ i, ContDiff ℝ 1 (U i)) (hQ : IsMarkovSwitchingMatrix Q)
    (w : Fin m → ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) (lam : ℝ)
    (hdb : SatisfiesDetailedBalance U w Q) (z : RegimeState d m) :
    opAStar U Q φ lam (boltzmannDensity U w) z = 0 :=
  opAStar_boltzmannDensity_eq_zero hU w hφ0 hφpi lam (hdb.isStationarySwitching hQ) z

end StationaryFokkerPlanck

/-! ### 4. Section 2 Continuous-Time Switching Minorization -/

section SwitchingMinorization
variable {d m : ℕ}

/-- Uniform regime mixture `(1 / m) ∑ l, ν_l ⊗ δ_l` on `RegimeState d m`. -/
def switchingMixtureMeasure (ν : Fin m → Measure (PhaseSpace d)) : Measure (RegimeState d m) :=
  (m : ℝ≥0∞)⁻¹ • Measure.sum fun l : Fin m ↦ (ν l).prod (Measure.dirac l)
/-- Definitional unfolding of `switchingMixtureMeasure`. -/
theorem switchingMixtureMeasure_def (ν : Fin m → Measure (PhaseSpace d)) :
    switchingMixtureMeasure ν =
      (m : ℝ≥0∞)⁻¹ • Measure.sum fun l : Fin m ↦ (ν l).prod (Measure.dirac l) := rfl
/-- Evaluation of `switchingMixtureMeasure` on a measurable set `A ⊆ RegimeState d m`. -/
@[simp, grind =] theorem switchingMixtureMeasure_apply (ν : Fin m → Measure (PhaseSpace d))
    [∀ l, SFinite (ν l)] {A : Set (RegimeState d m)} (hA : MeasurableSet A) :
    switchingMixtureMeasure ν A =
      (m : ℝ≥0∞)⁻¹ * ∑ l : Fin m, ν l {x : PhaseSpace d | (x, l) ∈ A} := by
  rw [switchingMixtureMeasure_def, _root_.smul_apply, smul_eq_mul, Measure.sum_apply _ hA,
    tsum_fintype]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Measure.prod_apply_symm hA, lintegral_dirac]; rfl

/-- `switchingMixtureMeasure ν` is a probability measure whenever `[NeZero m]` and every `ν l` is
a probability measure. -/
instance isProbabilityMeasure_switchingMixtureMeasure [NeZero m]
    (ν : Fin m → Measure (PhaseSpace d)) [∀ l, IsProbabilityMeasure (ν l)] :
    IsProbabilityMeasure (switchingMixtureMeasure ν) := ⟨by
  rw [switchingMixtureMeasure_apply ν MeasurableSet.univ]
  simp only [Set.mem_univ, Set.ofPred_true, measure_univ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)⟩

/-- **Continuous-time switching semigroup minorization** via the three-stage Chapman–Kolmogorov
decomposition at `t* = t₁ + t₂ + t₃`. -/
theorem switching_semigroup_minorization [NeZero m]
    {P : ℝ → Kernel (RegimeState d m) (RegimeState d m)} (hP : IsMarkovSemigroup P)
    {C : Set (PhaseSpace d)} (hC : IsCompact C)
    {t₁ t₂ t₃ qMax : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₃ : 0 < t₃) (_hqMax : 0 ≤ qMax)
    {eps : Fin m → ℝ} (heps : ∀ k, 0 < eps k)
    {ν : Fin m → Measure (PhaseSpace d)} (hν : ∀ k, IsProbabilityMeasure (ν k))
    {B : Fin m → Set (PhaseSpace d)} (hBm : ∀ k, MeasurableSet (B k))
    (_hBC : ∀ k, B k ⊆ interior C) (hνB : ∀ k, 0 < ν k (B k))
    (hbound1 : ∀ y₀ ∈ C, ∀ k : Fin m, ∀ ⦃E : Set (PhaseSpace d)⦄, MeasurableSet E →
      ENNReal.ofReal (Real.exp (-qMax * t₁) * eps k) * ν k E ≤ P t₁ (y₀, k) (E ×ˢ {k}))
    (hbound3 : ∀ z ∈ C, ∀ l : Fin m, ∀ ⦃O : Set (PhaseSpace d)⦄, MeasurableSet O →
      ENNReal.ofReal (Real.exp (-qMax * t₃) * eps l) * ν l O ≤ P t₃ (z, l) (O ×ˢ {l}))
    (hswitch : ∀ k l : Fin m, ∀ y ∈ B k, 0 < P t₂ (y, k) (C ×ˢ {l})) :
    ∃ ε > 0, ∃ α > 0,
      (∀ y₀ ∈ C, ∀ k l : Fin m, ∀ ⦃O : Set (PhaseSpace d)⦄, MeasurableSet O →
        ENNReal.ofReal ε * ν l O ≤ P (t₁ + t₂ + t₃) (y₀, k) (O ×ˢ {l})) ∧
      IsSmallSetDoeblinMinorized (P (t₁ + t₂ + t₃)) (C ×ˢ Set.univ) α
        (switchingMixtureMeasure ν) := by
  classical
  have hCm := hC.isClosed.measurableSet; have := hP.isMarkovKernel ht₁.le
  have := hP.isMarkovKernel ht₂.le; have := hP.isMarkovKernel ht₃.le
  let sw : Fin m → Fin m → ℝ≥0∞ := fun k l ↦ ∫⁻ y in B k, P t₂ (y, k) (C ×ˢ {l}) ∂(ν k)
  have hsw_p : ∀ k l, 0 < sw k l := fun k l ↦ by
    dsimp only [sw]
    have hm : Measurable (fun y : PhaseSpace d ↦ P t₂ (y, k) (C ×ˢ {l})) :=
      ((P t₂).measurable_coe (hCm.prod (measurableSet_singleton l))).comp
        (measurable_id.prodMk measurable_const)
    rw [setLIntegral_pos_iff hm]
    exact (hνB k).trans_le (measure_mono fun y hy ↦ ⟨(hswitch k l y hy).ne', hy⟩)
  have hsw_t : ∀ k l, sw k l ≠ ⊤ := fun k l ↦ by
    have := hν k; exact ((setLIntegral_mono' (hBm k) fun _ _ ↦ prob_le_one).trans
      ((setLIntegral_one (B k)).le.trans prob_le_one) |>.trans_lt ENNReal.one_lt_top).ne
  let epsKL := fun k l ↦ Real.exp (-qMax * (t₁ + t₃)) * eps k * eps l * (sw k l).toReal
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : Fin m × Fin m ↦ epsKL p.1 p.2)
  have hε_p : 0 < ε := (Finset.lt_inf'_iff _).mpr fun p _ ↦ mul_pos (mul_pos
    (mul_pos (Real.exp_pos _) (heps p.1)) (heps p.2))
    (ENNReal.toReal_pos (hsw_p p.1 p.2).ne' (hsw_t p.1 p.2))
  have hsb : ∀ y₀ ∈ C, ∀ k l : Fin m, ∀ ⦃O : Set (PhaseSpace d)⦄, MeasurableSet O →
      ENNReal.ofReal ε * ν l O ≤ P (t₁ + t₂ + t₃) (y₀, k) (O ×ˢ {l}) := by
    intro y₀ hy₀ k l O hO
    have hOm := hO.prod (measurableSet_singleton l)
    have hCp := hCm.prod (measurableSet_singleton l)
    let c₃ := ENNReal.ofReal (Real.exp (-qMax * t₃) * eps l) * ν l O
    let μ_k := ENNReal.ofReal (Real.exp (-qMax * t₁) * eps k) • (ν k).prod (Measure.dirac k)
    have hμk : μ_k ≤ P t₁ (y₀, k) := Measure.le_iff.mpr fun A hA ↦ by
      have := hν k
      rw [show μ_k A = ENNReal.ofReal (Real.exp (-qMax * t₁) * eps k) *
          ν k {y : PhaseSpace d | (y, k) ∈ A} by
        dsimp only [μ_k]
        rw [_root_.smul_apply, smul_eq_mul, Measure.prod_apply_symm hA, lintegral_dirac]; rfl]
      exact (hbound1 y₀ hy₀ k (hA.preimage (measurable_id.prodMk measurable_const))).trans
        (measure_mono fun z ⟨hy, hj⟩ ↦ by rcases z with ⟨_, _⟩; cases hj; exact hy)
    have houter : ENNReal.ofReal (Real.exp (-qMax * t₁) * eps k) * sw k l ≤
        ∫⁻ y_st, P t₂ y_st (C ×ˢ {l}) ∂(P t₁ (y₀, k)) := by
      have := hν k; refine (mul_le_mul_right (setLIntegral_le_lintegral _ _) _).trans ?_
      rw [show ENNReal.ofReal (Real.exp (-qMax * t₁) * eps k) * ∫⁻ y, P t₂ (y, k) (C ×ˢ {l}) ∂(ν k)
          = ∫⁻ y_st, P t₂ y_st (C ×ˢ {l}) ∂μ_k from by
        dsimp only [μ_k]; rw [lintegral_smul_measure, smul_eq_mul,
          lintegral_prod_symm _ ((P t₂).measurable_coe hCp).aemeasurable, lintegral_dirac]]
      exact lintegral_mono' hμk le_rfl
    have hε_enn : ENNReal.ofReal ε ≤ ENNReal.ofReal (Real.exp (-qMax * t₃) * eps l) *
        (ENNReal.ofReal (Real.exp (-qMax * t₁) * eps k) * sw k l) := by
      refine (ENNReal.ofReal_le_ofReal (Finset.inf'_le (fun p : Fin m × Fin m ↦ epsKL p.1 p.2)
        (Finset.mem_univ (k, l)))).trans_eq ?_
      rw [show epsKL k l = ((Real.exp (-qMax * t₃) * eps l) * (Real.exp (-qMax * t₁) * eps k)) *
          (sw k l).toReal by dsimp only [epsKL]; rw [show -qMax * (t₁ + t₃) = -qMax * t₃ +
          -qMax * t₁ by ring, Real.exp_add]; ring,
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (heps l).le)
          (mul_nonneg (Real.exp_pos _).le (heps k).le)), ENNReal.ofReal_mul (mul_nonneg
          (Real.exp_pos _).le (heps l).le), ENNReal.ofReal_toReal (hsw_t k l), mul_assoc]
    calc ENNReal.ofReal ε * ν l O
        ≤ (ENNReal.ofReal (Real.exp (-qMax * t₃) * eps l) *
            (ENNReal.ofReal (Real.exp (-qMax * t₁) * eps k) * sw k l)) * ν l O := by gcongr
      _ = c₃ * (ENNReal.ofReal (Real.exp (-qMax * t₁) * eps k) * sw k l) := by dsimp [c₃]; ring
      _ ≤ c₃ * ∫⁻ y_st, P t₂ y_st (C ×ˢ {l}) ∂(P t₁ (y₀, k)) := mul_le_mul_right houter c₃
      _ = ∫⁻ y_st, c₃ * P t₂ y_st (C ×ˢ {l}) ∂(P t₁ (y₀, k)) :=
          (lintegral_const_mul _ ((P t₂).measurable_coe hCp)).symm
      _ ≤ ∫⁻ y_st, (∫⁻ z_st, P t₃ z_st (O ×ˢ {l}) ∂(P t₂ y_st)) ∂(P t₁ (y₀, k)) :=
          lintegral_mono fun _ ↦ (setLIntegral_const (C ×ˢ {l}) c₃).symm ▸ (setLIntegral_mono' hCp
            fun z_st ⟨hzC, hl⟩ ↦ by subst hl; exact hbound3 z_st.1 hzC _ hO).trans
              (setLIntegral_le_lintegral _ _)
      _ = P (t₁ + t₂ + t₃) (y₀, k) (O ×ˢ {l}) := by
          rw [hP.comp_apply (by linarith) ht₃.le, Measure.bind_apply hOm (P t₃).aemeasurable,
            hP.comp_apply ht₁.le ht₂.le, Measure.lintegral_bind (P t₂).aemeasurable
              ((P t₃).measurable_coe hOm).aemeasurable]
  let α : ℝ := (m : ℝ) * ε; have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨ε, hε_p, α, mul_pos hm hε_p, hsb, ?_⟩
  rw [isSmallSetDoeblinMinorized_iff]
  refine ⟨(mul_pos hm hε_p).le, isProbabilityMeasure_switchingMixtureMeasure ν, ?_⟩
  intro ⟨y₀, k⟩ hy₀_mem A hA
  let A_s : Fin m → Set (PhaseSpace d) := fun l ↦ {x : PhaseSpace d | (x, l) ∈ A}
  have hAm : ∀ l, MeasurableSet (A_s l) :=
    fun l ↦ hA.preimage (measurable_id.prodMk measurable_const)
  have hUnion : A = ⋃ l : Fin m, (A_s l ×ˢ ({l} : Set (Fin m))) := by
    ext ⟨_, _⟩; simp [A_s]
  have hDisj : Pairwise (fun i j : Fin m ↦ Disjoint (A_s i ×ˢ ({i} : Set (Fin m)))
      (A_s j ×ˢ ({j} : Set (Fin m)))) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.2.symm.trans h2.2)
  have hsum : P (t₁ + t₂ + t₃) (y₀, k) A =
      ∑ l : Fin m, P (t₁ + t₂ + t₃) (y₀, k) (A_s l ×ˢ {l}) := by
    rw [hUnion, measure_iUnion hDisj fun l ↦ (hAm l).prod (measurableSet_singleton l), tsum_fintype]
  rw [switchingMixtureMeasure_apply ν hA, ← mul_assoc, show ENNReal.ofReal α * (m : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal ε by rw [show α = (m : ℝ) * ε from rfl, ENNReal.ofReal_mul hm.le,
        ENNReal.ofReal_natCast, mul_right_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr
          (NeZero.ne m)) (ENNReal.natCast_ne_top m), one_mul], Finset.mul_sum, hsum]
  exact Finset.sum_le_sum fun l _ ↦ hsb y₀ hy₀_mem.1 k l (hAm l)

/-- Non-vacuous witness verifying joint satisfiability of all hypotheses of
`switching_semigroup_minorization` via `ProbabilityTheory.resetSemigroup` on `RegimeState 1 2`. -/
theorem switching_semigroup_minorization_witness :
    ∃ (P : ℝ → Kernel (RegimeState 1 2) (RegimeState 1 2))
      (C : Set (PhaseSpace 1)) (ν : Fin 2 → Measure (PhaseSpace 1)) (ε α : ℝ),
      IsMarkovSemigroup P ∧ IsCompact C ∧ 0 < ε ∧ 0 < α ∧
      (∀ y₀ ∈ C, ∀ k l : Fin 2, ∀ ⦃O : Set (PhaseSpace 1)⦄, MeasurableSet O →
        ENNReal.ofReal ε * ν l O ≤ P (1 + 1 + 1) (y₀, k) (O ×ˢ {l})) ∧
      IsSmallSetDoeblinMinorized (P (1 + 1 + 1)) (C ×ˢ Set.univ) α
        (switchingMixtureMeasure ν) := by
  let δ₀ : Measure (PhaseSpace 1) := Measure.dirac 0
  let π₀ : Measure (RegimeState 1 2) :=
    (2 : ℝ≥0∞)⁻¹ • (δ₀.prod (Measure.dirac 0) + δ₀.prod (Measure.dirac 1))
  have hπ₀_prob : IsProbabilityMeasure π₀ := ⟨by
    simp only [π₀, δ₀, _root_.smul_apply, add_apply, smul_eq_mul, measure_univ]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  let P := resetSemigroup π₀; have hP := isMarkovSemigroup_resetSemigroup π₀
  let C : Set (PhaseSpace 1) := Metric.closedBall 0 1
  have hC : IsCompact C := isCompact_closedBall 0 1
  let ν : Fin 2 → Measure (PhaseSpace 1) := fun _ ↦ δ₀
  let c₁ : ℝ := 1 - Real.exp (-1)
  have hc₁ : 0 < c₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let eps : Fin 2 → ℝ := fun _ ↦ c₁ / 2
  have hπ₀_slice : ∀ k : Fin 2, ∀ ⦃E : Set (PhaseSpace 1)⦄, MeasurableSet E →
      (2 : ℝ≥0∞)⁻¹ * δ₀ E ≤ π₀ (E ×ˢ {k}) := fun k E hE ↦ by
    have hpre (a b : Fin 2) : (fun x ↦ (x, b)) ⁻¹' (E ×ˢ {a}) = if b = a then E else ∅ := by
      ext x; simp [and_comm]
    rw [_root_.smul_apply, smul_eq_mul, add_apply,
      Measure.prod_apply_symm (hE.prod (measurableSet_singleton k)), lintegral_dirac,
      Measure.prod_apply_symm (hE.prod (measurableSet_singleton k)), lintegral_dirac]
    fin_cases k <;> [simp only [hpre]; simp only [hpre]] <;> gcongr <;>
      [exact le_self_add; exact le_add_self]
  have hP_ge : ∀ (y : PhaseSpace 1) (k l : Fin 2) ⦃S : Set (PhaseSpace 1)⦄, MeasurableSet S →
      ENNReal.ofReal c₁ * ((2 : ℝ≥0∞)⁻¹ * δ₀ S) ≤ P 1 (y, k) (S ×ˢ {l}) := fun y k l S hS ↦
    (show ENNReal.ofReal c₁ * ((2 : ℝ≥0∞)⁻¹ * δ₀ S) ≤ ENNReal.ofReal c₁ * π₀ (S ×ˢ {l}) by
      gcongr; exact hπ₀_slice l hS).trans (by
      rw [resetSemigroup_apply, add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
        smul_eq_mul]; exact le_add_self)
  have hbound : ∀ y₀ : PhaseSpace 1, ∀ k : Fin 2, ∀ ⦃E : Set (PhaseSpace 1)⦄, MeasurableSet E →
      ENNReal.ofReal (Real.exp (-1 * 1) * eps k) * ν k E ≤ P 1 (y₀, k) (E ×ˢ {k}) := by
    intro y₀ k E hE
    calc ENNReal.ofReal (Real.exp (-1 * 1) * eps k) * ν k E
        ≤ ENNReal.ofReal (1 * eps k) * ν k E := by
          gcongr
          exact Real.exp_le_one_iff.mpr (by norm_num)
      _ = ENNReal.ofReal c₁ * ((2 : ℝ≥0∞)⁻¹ * δ₀ E) := by
          rw [one_mul, show ν k E = δ₀ E from rfl]
          dsimp only [eps]
          rw [div_eq_mul_inv, ENNReal.ofReal_mul hc₁.le, ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat, mul_assoc]
      _ ≤ P 1 (y₀, k) (E ×ˢ {k}) := hP_ge y₀ k k hE
  obtain ⟨ε, hε, α, hα, hslice, hminor⟩ := switching_semigroup_minorization hP hC
    zero_lt_one zero_lt_one zero_lt_one zero_le_one (fun _ ↦ half_pos hc₁) (fun _ ↦ inferInstance)
    (fun _ ↦ measurableSet_ball)
    (fun _ ↦ Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
    (fun _ ↦ by dsimp only [ν, δ₀]; simp [Measure.dirac_apply' _ measurableSet_ball])
    (fun y₀ _ k E hE ↦ hbound y₀ k hE) (fun z _ l O hO ↦ hbound z l hO)
    fun k l y _ ↦ (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₁).ne'
      (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num))
        (by simp [δ₀, C, Metric.mem_closedBall_self zero_le_one])).ne').trans_le
      (hP_ge y k l hC.isClosed.measurableSet)
  exact ⟨P, C, ν, ε, α, hP, hC, hε, hα, hslice, hminor⟩

end SwitchingMinorization
end Papers.arxiv_2606_13234
