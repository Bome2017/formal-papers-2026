module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916, https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.TorusPerturbedMaps

import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import all Papers.arxiv_2610_13916.TorusExamples

/-!
# Torus Expanding Iterates and Drift--Noise Factorization

This module formalizes the iterate analysis for noisy expanding maps and the drift--noise operator
factorization from Appendix B.4 (`fourier.tex:259-318`) of Kachaiev, Brogat-Motte, Villa, and
Rosasco (`arXiv:2610.13916v1`):

1. **Iterate mode formulas (`fourier.tex:260-271`)**:
   `integral_mFourier_torusLinearNoiseKernel_pow` for arbitrary torus linear-noise Markov kernels on
   `UnitAddTorus ι`, and `integral_mFourier_noisyExpanding_pow` for wrapped Gaussian expanding maps
   on `UnitAddTorus (Fin 1)` with exact geometric-sum phase and attenuation factors.
2. **Power-space iterate operator, exact norm, and unconditional convergence
   (`fourier.tex:272-286`)**:
   `evalFun_fourierPowerMarkovOp_pow`, Fourier-preimage iterate formulas, exact iterate operator
   norm `norm_fourierPowerMarkovOp_pow_noisyExpanding` without assuming one-step contraction
   $\rho_\alpha < 1$, vanishing limit `tendsto_norm_fourierPowerMarkovOp_pow_noisyExpanding_zero`,
   and the unconditional iterate MMD bound `mmd_sobolevExpanding_pow_comp_iterates_le`.
3. **Drift--noise factorization (`rem:drift-noise`, `fourier.tex:288-318`)**:
   deterministic Koopman operator `torusKoopmanOp` and additive noise operator `torusNoiseOp` on
   `CenteredPowerSpace`, pointwise realizations `evalFun_torusKoopmanOp` and
   `evalFun_torusNoiseOp`, factorization `torusKoopmanOp_comp_torusNoiseOp_eq`, submultiplicative
   bound `opNorm_torusKoopmanOp_comp_torusNoiseOp_le`, Hilbert-scale contraction criterion
   `isHilbertScaleContracted_of_torusKoopmanOp_torusNoiseOp`, rotation isometry and spectral radius
   identification (`isometry_torusKoopmanOp_rotation`, `norm_torusKoopmanOp_rotation`,
   `norm_torusNoiseOp_eq_markovSpectralRadius`), and sharpness for the noisy expanding map.

## Source correspondence

- `fourier.tex:259-286`:
  `integral_mFourier_torusLinearNoiseKernel_pow`, `integral_mFourier_noisyExpanding_pow`,
  `evalFun_fourierPowerMarkovOp_pow`, `mFourierCoeff_fourierPowerMarkovOp_pow_preimage_nsmul`,
  `mFourierCoeff_fourierPowerMarkovOp_pow_preimage_of_notMem_range`,
  `norm_fourierPowerMarkovOp_pow`, `norm_fourierPowerMarkovOp_pow_noisyExpanding`,
  `tendsto_norm_fourierPowerMarkovOp_pow_noisyExpanding_zero`,
  `mmd_sobolevExpanding_pow_comp_iterates_le`,
  `tendsto_mmd_sobolevExpanding_pow_comp_iterates_zero`.
- `fourier.tex:288-318` (`\label{rem:drift-noise}`):
  `torusKoopmanOp`, `torusNoiseOp`, `evalFun_torusKoopmanOp`, `evalFun_torusNoiseOp`,
  `torusKoopmanOp_comp_torusNoiseOp_eq`, `opNorm_torusKoopmanOp_comp_torusNoiseOp_le`,
  `norm_fourierPowerMarkovOp_le_mul`, `norm_adjoint_fourierPowerMarkovOp_le_mul`,
  `isHilbertScaleContracted_of_torusKoopmanOp_torusNoiseOp`, `isometry_torusKoopmanOp_rotation`,
  `norm_torusKoopmanOp_rotation`, `norm_torusNoiseOp_eq_markovSpectralRadius`,
  `norm_torusKoopmanOp_sobolevExpanding`, `norm_torusNoiseOp_sobolevExpanding`,
  `norm_fourierPowerMarkovOp_noisyExpanding_eq_mul`.

-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
  Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_13916

/-! ### 0. Internal Fourier and Lp helpers -/

section InternalHelpers

private lemma mFourier_nsmul {ι : Type*} [Fintype ι] (ℓ : ℕ) (m : ι → ℤ) (x : UnitAddTorus ι) :
    UnitAddTorus.mFourier m (ℓ • x) = UnitAddTorus.mFourier (ℓ • m) x := by
  induction ℓ with
  | zero => rw [zero_smul, zero_smul, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
      mFourier_apply_zero]
  | succ ℓ ih =>
    rw [succ_nsmul, succ_nsmul, UnitAddTorus.mFourier_apply_add, UnitAddTorus.mFourier_add, ih]

private lemma nsmul_ne_zero_of_ne_zero {ι : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {m : ι → ℤ}
    (hm : m ≠ 0) : ℓ • m ≠ 0 := fun h0 ↦ hm <| funext fun i ↦
  (mul_eq_zero.mp (by simpa using congrFun h0 i)).resolve_left
    (Int.natCast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hℓ))

private lemma nsmul_strict_injective {ι : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Function.Injective (fun m : ι → ℤ ↦ ℓ • m) := fun _ _ h ↦ funext fun i ↦
  mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hℓ))
    (by simpa using congrFun h i)

private lemma mFourierCoeff_ofReal_neg {ι : Type*} [Fintype ι] (g : UnitAddTorus ι → ℝ)
    (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u ↦ (g u : ℂ)) (-m) =
      conj (UnitAddTorus.mFourierCoeff (fun u ↦ (g u : ℂ)) m) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg, ← integral_conj]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change UnitAddTorus.mFourier m z * (g z : ℂ) = conj (UnitAddTorus.mFourier (-m) z * (g z : ℂ))
  rw [map_mul, UnitAddTorus.mFourier_neg, RCLike.conj_conj, Complex.conj_ofReal]

private lemma mFourierCoeff_lp_zero_of_mem_centeredL2 {ι : Type*} [Fintype ι]
    (u : centeredL2 (volume : Measure (UnitAddTorus ι))) :
    UnitAddTorus.mFourierCoeff (fun x ↦ ((u.1 : UnitAddTorus ι → ℝ) x : ℂ)) 0 = 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, UnitAddTorus.mFourier_zero]
  change ∫ x, (1 : ℂ) • Complex.ofRealCLM ((u.1 : UnitAddTorus ι → ℝ) x) ∂volume = 0
  simp_rw [one_smul]
  rw [Complex.ofRealCLM.integral_comp_comm ((Lp.memLp u.1).integrable one_le_two),
    mem_centeredL2_iff.mp u.2, map_zero]

private lemma mFourierCoeff_lp_ext {ι : Type*} [Fintype ι]
    {u v : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))}
    (h : ∀ m : ι → ℤ,
      UnitAddTorus.mFourierCoeff (fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ)) m =
        UnitAddTorus.mFourierCoeff (fun x ↦ ((v : UnitAddTorus ι → ℝ) x : ℂ)) m) :
    u = v := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  let hpi := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
  let w : Lp ℂ 2 (Measure.pi fun _ : ι ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    hpi ▸ Complex.ofRealCLM.compLp (u - v)
  have hcast : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂) (z : Lp ℂ 2 μ₁),
      ((heq ▸ z : Lp ℂ 2 μ₂) : UnitAddTorus ι → ℂ) =ᵐ[μ₁] (z : UnitAddTorus ι → ℂ) := by
    intro μ₁ μ₂ heq z; subst heq; rfl
  have hw_ae : (w : UnitAddTorus ι → ℂ) =ᵐ[volume]
      fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ) - ((v : UnitAddTorus ι → ℝ) x : ℂ) := by
    refine (hcast hpi (Complex.ofRealCLM.compLp (u - v))).trans ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (u - v), Lp.coeFn_sub u v] with x hx1 hx2
    change (((Complex.ofRealCLM.compLp (u - v) : Lp ℂ 2 volume) : UnitAddTorus ι → ℂ) x) = _ at hx1
    rw [hx1, hx2, Pi.sub_apply]
    exact Complex.ofReal_sub _ _
  have hw_zero (m : ι → ℤ) : UnitAddTorus.mFourierCoeff (w : UnitAddTorus ι → ℂ) m = 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      integral_congr_ae (ae_eq_rfl.smul hw_ae)]
    have hiu : Integrable
        (fun x ↦ UnitAddTorus.mFourier (-m) x • ((u : UnitAddTorus ι → ℝ) x : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp ((Lp.memLp u).integrable one_le_two)).bdd_mul
        (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (.of_forall fun z ↦ by rw [UnitAddTorus.norm_mFourier_apply])
    have hiv : Integrable
        (fun x ↦ UnitAddTorus.mFourier (-m) x • ((v : UnitAddTorus ι → ℝ) x : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp ((Lp.memLp v).integrable one_le_two)).bdd_mul
        (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (.of_forall fun z ↦ by rw [UnitAddTorus.norm_mFourier_apply])
    simp_rw [smul_sub]
    rw [integral_sub hiu hiv, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, h m, sub_self]
  have hw_parseval : (∫ t : UnitAddTorus ι, ‖(w : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
      (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) = 0 :=
    ((UnitAddTorus.hasSum_sq_mFourierCoeff w).congr_fun fun m ↦ by
      rw [hw_zero m, norm_zero, zero_pow two_ne_zero]).unique hasSum_zero
  have hpi_norm : (∫ t : UnitAddTorus ι, ‖(w : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
      (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) = ‖u - v‖ ^ 2 := by
    have haeCast : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂)
        {g₁ g₂ : UnitAddTorus ι → ℝ}, g₁ =ᵐ[μ₁] g₂ → g₁ =ᵐ[μ₂] g₂ := by
      intro μ₁ μ₂ heq g₁ g₂ hg; subst heq; exact hg
    have hsq_ae : (fun t : UnitAddTorus ι ↦ ‖(w : UnitAddTorus ι → ℂ) t‖ ^ 2) =ᵐ[volume]
        fun t ↦ ⟪((u - v : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) t,
          ((u - v : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) t⟫_ℝ := by
      filter_upwards [hcast hpi (Complex.ofRealCLM.compLp (u - v)),
        Complex.ofRealCLM.coeFn_compLp (u - v)] with x hx1 hx2
      rw [hx1, hx2]; simp [sq]
    rw [integral_congr_ae (haeCast hpi hsq_ae), ← hpi, ← L2.inner_def,
      real_inner_self_eq_norm_sq]
  exact hpi_norm ▸ hw_parseval

private lemma hasSum_sq_mFourierCoeff_ofReal_lp {ι : Type*} [Fintype ι]
    (u : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) :
    HasSum (fun m : ι → ℤ ↦
        ‖UnitAddTorus.mFourierCoeff (fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ)) m‖ ^ 2)
      (‖u‖ ^ 2) := by
  let hpi := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
  let uC : Lp ℂ 2 (Measure.pi fun _ : ι ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    hpi ▸ Complex.ofRealCLM.compLp u
  have hcast : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂) (z : Lp ℂ 2 μ₁),
      ((heq ▸ z : Lp ℂ 2 μ₂) : UnitAddTorus ι → ℂ) =ᵐ[μ₁] (z : UnitAddTorus ι → ℂ) := by
    intro μ₁ μ₂ heq z; subst heq; rfl
  have huC_ae : (uC : UnitAddTorus ι → ℂ) =ᵐ[volume] fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ) :=
    (hcast hpi (Complex.ofRealCLM.compLp u)).trans (Complex.ofRealCLM.coeFn_compLp u)
  have hcoeff (m : ι → ℤ) :
      UnitAddTorus.mFourierCoeff (uC : UnitAddTorus ι → ℂ) m =
        UnitAddTorus.mFourierCoeff (fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ)) m := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (ae_eq_rfl.smul huC_ae)
  have hnorm : (∫ t : UnitAddTorus ι, ‖(uC : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
      (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) = ‖u‖ ^ 2 := by
    have haeCast : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂)
        {g₁ g₂ : UnitAddTorus ι → ℝ}, g₁ =ᵐ[μ₁] g₂ → g₁ =ᵐ[μ₂] g₂ := by
      intro μ₁ μ₂ heq g₁ g₂ hg; subst heq; exact hg
    have hsq_ae : (fun t : UnitAddTorus ι ↦ ‖(uC : UnitAddTorus ι → ℂ) t‖ ^ 2) =ᵐ[volume]
        fun t ↦ ⟪(u : UnitAddTorus ι → ℝ) t, (u : UnitAddTorus ι → ℝ) t⟫_ℝ := by
      filter_upwards [huC_ae] with x hx
      rw [hx]; simp [sq]
    rw [integral_congr_ae (haeCast hpi hsq_ae), ← hpi, ← L2.inner_def,
      real_inner_self_eq_norm_sq]
  have hp := UnitAddTorus.hasSum_sq_mFourierCoeff uC
  change HasSum (fun m : ι → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (uC : UnitAddTorus ι → ℂ) m‖ ^ 2)
    (∫ t : UnitAddTorus ι, ‖(uC : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
      (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) at hp
  rw [hnorm] at hp
  exact hp.congr_fun fun m ↦ by rw [hcoeff m]

private lemma hasSum_mFourier_series_evalFun {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (x : UnitAddTorus ι) :
    HasSum
      (fun m : ι → ℤ ↦
        UnitAddTorus.mFourierCoeff
            (fun z ↦ (((fourierScalePowerRealization ha hα hκ).evalFun f z : ℝ) : ℂ)) m *
          UnitAddTorus.mFourier m x)
      (((fourierScalePowerRealization ha hα hκ).evalFun f x : ℝ) : ℂ) := by
  let R := fourierScalePowerRealization ha hα hκ
  let fC : C(UnitAddTorus ι, ℂ) :=
    ⟨fun z ↦ (R.evalFun f z : ℂ),
      Complex.continuous_ofReal.comp (continuous_fourierScalePowerRealization_evalFun ha hα hκ f)⟩
  have hcoeff (m : ι → ℤ) :
      UnitAddTorus.mFourierCoeff fC m =
        UnitAddTorus.mFourierCoeff
          (fun z ↦ ((f.toCenteredL2.1 : UnitAddTorus ι → ℝ) z : ℂ)) m := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (ae_eq_rfl.smul
      ((R.coeFn_toCenteredL2_ae_eq f).symm.mono fun z hx ↦ by
        change ((R.evalFun f z : ℝ) : ℂ) = _; rw [hx]))
  have hf0 : UnitAddTorus.mFourierCoeff fC 0 = 0 := by
    rw [hcoeff, CenteredPowerSpace.toCenteredL2_def, CenteredPowerSpace.toEffectiveSubspace_def,
      mFourierCoeff_centeredEffectiveScaleOp]
    simp
  have hf_sum : Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦
      a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff fC m.1‖ ^ 2) := by
    have hu := (hasSum_sq_mFourierCoeff_ofReal_lp f.preimage.1.1).summable.comp_injective
      (Subtype.val_injective (p := fun m : ι → ℤ ↦ m ≠ 0))
    refine hu.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [hcoeff, CenteredPowerSpace.toCenteredL2_def, CenteredPowerSpace.toEffectiveSubspace_def,
      mFourierCoeff_centeredEffectiveScaleOp, ite_eq_right_iff.mpr fun h ↦ (m.2 h).elim,
      max_eq_left hα, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (ha.pos m.2).le _), mul_pow,
      ← Real.rpow_natCast (a m.1 ^ (α / 2)) 2, Nat.cast_two,
      ← Real.rpow_mul (ha.pos m.2).le, div_mul_cancel₀ _ two_ne_zero,
      ← mul_assoc, ← Real.rpow_add (ha.pos m.2), neg_add_cancel, Real.rpow_zero, one_mul]
  obtain ⟨hsum_sub, -⟩ := tsum_norm_mFourierCoeff_le (fun _ ↦ ha.pos) hκ hf_sum
  have hall : Summable (fun m : ι → ℤ ↦ ‖UnitAddTorus.mFourierCoeff fC m‖) :=
    (Subtype.val_injective.summable_iff fun m hm ↦ by
      have hm0 : m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
      subst hm0; simp [hf0]).mp hsum_sub
  have hres := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hall.of_norm x
  exact hres.congr_fun fun m ↦ smul_eq_mul _ _

private lemma fin1_ne_zero_iff (m : Fin 1 → ℤ) : m ≠ 0 ↔ m 0 ≠ 0 :=
  not_congr ⟨fun h ↦ by simp [h], fun h ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ h⟩

private lemma sobolevExpandingWeight_ratio (s : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {m : Fin 1 → ℤ}
    (hm : m ≠ 0) (α : ℝ) :
    (sobolevExpandingWeight s m / sobolevExpandingWeight s (ℓ • m)) ^ (α / 2) =
      (ℓ : ℝ) ^ (s * α) := by
  have hm0 : m 0 ≠ 0 := (fin1_ne_zero_iff m).mp hm
  have hlm : ℓ • m ≠ 0 := nsmul_ne_zero_of_ne_zero hℓ hm
  have hmR : (m 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  rw [sobolevExpandingWeight_def, sobolevExpandingWeight_def,
    ite_eq_right_iff.mpr fun h ↦ (hm h).elim, ite_eq_right_iff.mpr fun h ↦ (hlm h).elim]
  have hsq : (((ℓ • m) 0 : ℝ) ^ 2) = (ℓ : ℝ) ^ 2 * (m 0 : ℝ) ^ 2 := by
    change (((ℓ : ℤ) * m 0 : ℤ) : ℝ) ^ 2 = _
    push_cast; ring
  rw [hsq, Real.mul_rpow (sq_nonneg _) (sq_nonneg _), div_mul_eq_div_div,
    div_eq_mul_inv (((m 0 : ℝ) ^ 2) ^ (-s)) (((ℓ : ℝ) ^ 2) ^ (-s)),
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hmR) (-s)).ne',
    ← Real.rpow_neg (sq_nonneg (ℓ : ℝ)), neg_neg, ← Real.rpow_natCast (ℓ : ℝ) 2,
    ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_mul hℓ_pos.le, Nat.cast_two]
  congr 1; ring

private lemma one_le_sq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  nlinarith [sq_abs (z : ℝ)]

private lemma mFourierCoeff_fourierShiftMultiplierOp_preimage_of_notMem_range
    {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ}
    (hc_sym : ∀ m, c (-m) = conj (c m))
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) {n : ι → ℤ}
    (hn : n ∉ Set.range (fun m : ι → ℤ ↦ ℓ • m)) :
    UnitAddTorus.mFourierCoeff
        (fun x ↦ (((fourierShiftMultiplierOp ha α hℓ hc_sym hbdd f).preimage.1.1 :
          UnitAddTorus ι → ℝ) x : ℂ)) n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; exact mFourierCoeff_lp_zero_of_mem_centeredL2 _
  · have hL2 := mFourierCoeff_fourierShiftMultiplierOp_toCenteredL2 ha hα hℓ hc_sym hbdd f n
    have hzero : (∑' m : ι → ℤ, if ℓ • m = n then
        c m * UnitAddTorus.mFourierCoeff
          (fun x ↦ ((f.toCenteredL2.1 : UnitAddTorus ι → ℝ) x : ℂ)) m else 0) = 0 :=
      (tsum_congr fun m ↦ ite_eq_right_iff.mpr fun h ↦ (hn ⟨m, h⟩).elim).trans tsum_zero
    rw [hzero, CenteredPowerSpace.toCenteredL2_def, CenteredPowerSpace.toEffectiveSubspace_def,
      mFourierCoeff_centeredEffectiveScaleOp, ite_eq_right_iff.mpr fun h ↦ (hn0 h).elim] at hL2
    exact (mul_eq_zero.mp hL2).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (ha.pos hn0) _).ne')

private lemma fourierPowerMarkovOp_eq_shift {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    fourierPowerMarkovOp ha hα hℓ ω hυ hbdd =
      fourierShiftMultiplierOp ha α hℓ (c := fun m ↦
          UnitAddTorus.mFourier m ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m))
        (fun m ↦ by simp [mFourierCoeff_ofReal_neg, UnitAddTorus.mFourier_neg])
        (by
          convert hbdd using 2; ext m
          rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, mFourierCoeff_ofReal_neg,
            RCLike.norm_conj]) := by rfl

end InternalHelpers

/-! ### 1. Iterate mode formulas (`fourier.tex:260-271`) -/

section IterateModes

/-- Exact $n$-step Fourier-mode expectation for `torusLinearNoiseKernel ℓ ω hυ` on
`UnitAddTorus ι`:
$\int e_m(y)\,P^n(x, \mathrm{d}y) =
  \bigl(\prod_{k=0}^{n-1} e_{\ell^k m}(\omega)\,\widehat{\upsilon}(-\ell^k m)\bigr)
  e_{\ell^n m}(x)$. -/
theorem integral_mFourier_torusLinearNoiseKernel_pow {ι : Type*} [Fintype ι] (ℓ : ℕ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (m : ι → ℤ) (n : ℕ) (x : UnitAddTorus ι) :
    ∫ y, UnitAddTorus.mFourier m y ∂(((torusLinearNoiseKernel ℓ ω hυ) ^ n : Kernel _ _) x) =
      (∏ k ∈ Finset.range n,
        (UnitAddTorus.mFourier (ℓ ^ k • m) ω *
          UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ k • m)))) *
        UnitAddTorus.mFourier (ℓ ^ n • m) x := by
  let P := torusLinearNoiseKernel ℓ ω hυ
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hiter : ∀ k : ℕ, (markovBochnerFun P)^[k] (UnitAddTorus.mFourier m) =
      fun z ↦ (∏ j ∈ Finset.range k,
        (UnitAddTorus.mFourier (ℓ ^ j • m) ω *
          UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ j • m)))) *
        UnitAddTorus.mFourier (ℓ ^ k • m) z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      ext z
      rw [Function.iterate_succ_apply', ih, markovBochnerFun_apply, integral_const_mul,
        integral_mFourier_torusLinearNoiseKernel ℓ ω hυ (ℓ ^ k • m) z, Finset.prod_range_succ,
        pow_succ', mul_smul]
      ring
  have hpow := markovBochnerFun_pow P (UnitAddTorus.mFourier m).continuous.stronglyMeasurable
    ⟨1, fun z ↦ (UnitAddTorus.norm_mFourier_apply m z).le⟩ n
  exact (congrFun hpow x).trans (congrFun (hiter n) x)

/-- Exact $n$-step Fourier-mode expectation (`fourier.tex:261-271`) for the noisy expanding map on
`UnitAddTorus (Fin 1)` ($\ell \ge 2$, wrapped Gaussian noise of scale $\eta > 0$):
$\int e_m(y)\,P^n(x, \mathrm{d}y) =
  \exp\bigl(2\pi i m \omega \frac{\ell^n - 1}{\ell - 1}\bigr)
  \exp\bigl(-2\pi^2 \eta^2 m^2 \frac{\ell^{2n} - 1}{\ell^2 - 1}\bigr)
  e_{\ell^n m}(x)$. -/
theorem integral_mFourier_noisyExpanding_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (ω : UnitAddTorus (Fin 1))
    {η : ℝ} (hη : 0 < η) (m : Fin 1 → ℤ) (n : ℕ) (x : UnitAddTorus (Fin 1)) :
    ∫ y, UnitAddTorus.mFourier m y ∂(((torusLinearNoiseKernel ℓ ω
        (isTorusProbDensity_wrappedGaussianTorusDensity hη)) ^ n : Kernel _ _) x) =
      Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) *
          ((unitAddTorusFin1EquivIcoZeroOne ω : ℝ) : ℂ) *
          (((ℓ : ℂ) ^ n - 1) / ((ℓ : ℂ) - 1))) *
        Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (η : ℂ) ^ 2 * (m 0 : ℂ) ^ 2 *
          (((ℓ : ℂ) ^ (2 * n) - 1) / ((ℓ : ℂ) ^ 2 - 1))) *
        UnitAddTorus.mFourier (ℓ ^ n • m) x := by
  rw [integral_mFourier_torusLinearNoiseKernel_pow ℓ ω
    (isTorusProbDensity_wrappedGaussianTorusDensity hη) m n x, Finset.prod_mul_distrib]
  have hω_eq : (fun _ : Fin 1 ↦ (((unitAddTorusFin1EquivIcoZeroOne ω : ℝ) : UnitAddCircle))) = ω :=
    funext fun i ↦ by
      rw [Fin.fin_one_eq_zero i, unitAddTorusFin1EquivIcoZeroOne_apply,
        ← unitAddCircleEquivIcoZeroOne_symm_apply]
      exact unitAddCircleEquivIcoZeroOne.symm_apply_apply (ω 0)
  have hphase_term (k : ℕ) :
      UnitAddTorus.mFourier (ℓ ^ k • m) ω =
        Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) *
          ((unitAddTorusFin1EquivIcoZeroOne ω : ℝ) : ℂ) * (ℓ : ℂ) ^ k) := by
    conv_lhs => rw [← hω_eq, TauCeti.UnitAddTorus.mFourier_coe_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
      nsmul_eq_mul]
    congr 1; push_cast; ring
  have hℓ_ne1 : (ℓ : ℂ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
    exact sub_ne_zero.mpr (by exact_mod_cast hgt.ne')
  have hℓ2_ne1 : (ℓ : ℂ) ^ 2 - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (ℓ : ℝ) ^ 2 := by
      have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    exact sub_ne_zero.mpr (by exact_mod_cast hgt.ne')
  have hphase_prod :
      (∏ k ∈ Finset.range n, UnitAddTorus.mFourier (ℓ ^ k • m) ω) =
        Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) *
          ((unitAddTorusFin1EquivIcoZeroOne ω : ℝ) : ℂ) *
          (((ℓ : ℂ) ^ n - 1) / ((ℓ : ℂ) - 1))) := by
    simp_rw [hphase_term, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    exact eq_div_of_mul_eq hℓ_ne1 (geom_sum_mul (ℓ : ℂ) n)
  have hnoise_term (k : ℕ) :
      UnitAddTorus.mFourierCoeff (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) (-(ℓ ^ k • m)) =
        Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (η : ℂ) ^ 2 * (m 0 : ℂ) ^ 2 *
          ((ℓ : ℂ) ^ 2) ^ k) := by
    rw [mFourierCoeff_wrappedGaussianTorusDensity hη, Complex.ofReal_exp]
    congr 1
    simp only [Pi.neg_apply, Pi.smul_apply, Int.cast_neg, neg_sq]
    rw [nsmul_eq_mul]; push_cast; ring
  have hnoise_prod :
      (∏ k ∈ Finset.range n, UnitAddTorus.mFourierCoeff
          (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) (-(ℓ ^ k • m))) =
        Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (η : ℂ) ^ 2 * (m 0 : ℂ) ^ 2 *
          (((ℓ : ℂ) ^ (2 * n) - 1) / ((ℓ : ℂ) ^ 2 - 1))) := by
    simp_rw [hnoise_term, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [eq_div_iff hℓ2_ne1, geom_sum_mul ((ℓ : ℂ) ^ 2) n, ← pow_mul]
  rw [hphase_prod, hnoise_prod]

end IterateModes

/-! ### 2. Power-space iterate operator, exact norm, and MMD bound (`fourier.tex:272-286`) -/

section IterateOperators

/-- Pointwise Markov action of `(fourierPowerMarkovOp ha hα hℓ ω hυ hbdd) ^ n` on
`fourierScalePowerRealization ha hα hκ`. -/
theorem evalFun_fourierPowerMarkovOp_pow {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (n : ℕ) (x : UnitAddTorus ι) :
    (fourierScalePowerRealization ha hα hκ).evalFun
        (((fourierPowerMarkovOp ha hα hℓ ω hυ hbdd) ^ n) f) x =
      ∫ y, (fourierScalePowerRealization ha hα hκ).evalFun f y ∂
        (((torusLinearNoiseKernel ℓ ω hυ) ^ n : Kernel _ _) x) := by
  let R := fourierScalePowerRealization ha hα hκ
  let P := torusLinearNoiseKernel ℓ ω hυ
  let Pα := fourierPowerMarkovOp ha hα hℓ ω hυ hbdd
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hiter : ∀ k : ℕ, R.evalFun ((Pα ^ k) f) = (markovBochnerFun P)^[k] (R.evalFun f) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      ext z
      rw [pow_succ', mul_apply_eq_comp,
        evalFun_fourierPowerMarkovOp ha hα hκ hℓ ω hυ hbdd ((Pα ^ k) f) z,
        ← markovBochnerFun_apply, ih, Function.iterate_succ_apply']
  have hpow := markovBochnerFun_pow P (R.stronglyMeasurable_evalFun f)
    ⟨fourierScaleConst a α * ‖f‖, fun z ↦ (R.abs_evalFun_le f z).trans
      ((mul_le_mul_of_nonneg_left (norm_fourierScalePowerRealization_representer ha hα hκ z).le
        (norm_nonneg f)).trans_eq (mul_comm _ _))⟩ n
  exact (congrFun (hiter n) x).trans (congrFun hpow.symm x)

/-- Fourier-preimage formula on the image modes $\ell^n m$ for
`(fourierPowerMarkovOp ha hα hℓ ω hυ hbdd) ^ n`. -/
theorem mFourierCoeff_fourierPowerMarkovOp_pow_preimage_nsmul {ι : Type*} [Fintype ι]
    {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (n : ℕ) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun x ↦ (((((fourierPowerMarkovOp ha hα hℓ ω hυ hbdd) ^ n) f).preimage.1.1 :
          UnitAddTorus ι → ℝ) x : ℂ)) (ℓ ^ n • m) =
      if m = 0 then 0
      else
        (∏ k ∈ Finset.range n,
          (UnitAddTorus.mFourier (ℓ ^ k • m) ω *
            UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ k • m)))) *
          (((a m / a (ℓ ^ n • m)) ^ (α / 2) : ℝ) : ℂ) *
          UnitAddTorus.mFourierCoeff (fun x ↦ ((f.preimage.1.1 : UnitAddTorus ι → ℝ) x : ℂ)) m := by
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self, pow_zero, one_smul]
    by_cases hm : m = 0
    · subst hm; simp [mFourierCoeff_lp_zero_of_mem_centeredL2]
    · simp [hm, div_self (ha.pos hm).ne']
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_smul]
    nth_rw 1 [fourierPowerMarkovOp_eq_shift]
    rw [mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul]
    by_cases hm : m = 0
    · subst hm; simp
    · have hlm : ℓ ^ n • m ≠ 0 := nsmul_ne_zero_of_ne_zero (Nat.one_le_pow n ℓ hℓ) hm
      have hl1m : ℓ • (ℓ ^ n • m) ≠ 0 := nsmul_ne_zero_of_ne_zero hℓ hlm
      simp only [hm, hlm, ↓reduceIte, ih, Finset.prod_range_succ]
      have hpow :
          (((a (ℓ ^ n • m) / a (ℓ • (ℓ ^ n • m))) ^ (α / 2) : ℝ) : ℂ) *
            (((a m / a (ℓ ^ n • m)) ^ (α / 2) : ℝ) : ℂ) =
          (((a m / a (ℓ • (ℓ ^ n • m))) ^ (α / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_comm,
          ← Real.mul_rpow (div_pos (ha.pos hm) (ha.pos hlm)).le
            (div_pos (ha.pos hlm) (ha.pos hl1m)).le,
          div_mul_div_cancel₀ (ha.pos hlm).ne']
      calc (UnitAddTorus.mFourier (ℓ ^ n • m) ω *
              UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ n • m))) *
            (((a (ℓ ^ n • m) / a (ℓ • (ℓ ^ n • m))) ^ (α / 2) : ℝ) : ℂ) *
            ((∏ x ∈ Finset.range n,
                UnitAddTorus.mFourier (ℓ ^ x • m) ω *
                  UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ x • m))) *
              (((a m / a (ℓ ^ n • m)) ^ (α / 2) : ℝ) : ℂ) *
              UnitAddTorus.mFourierCoeff (fun x ↦ ((f.preimage.1.1 : UnitAddTorus ι → ℝ) x : ℂ)) m)
          = (∏ x ∈ Finset.range n,
                UnitAddTorus.mFourier (ℓ ^ x • m) ω *
                  UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ x • m))) *
              (UnitAddTorus.mFourier (ℓ ^ n • m) ω *
                UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ n • m))) *
              ((((a (ℓ ^ n • m) / a (ℓ • (ℓ ^ n • m))) ^ (α / 2) : ℝ) : ℂ) *
                (((a m / a (ℓ ^ n • m)) ^ (α / 2) : ℝ) : ℂ)) *
              UnitAddTorus.mFourierCoeff
                (fun x ↦ ((f.preimage.1.1 : UnitAddTorus ι → ℝ) x : ℂ)) m := by ring
        _ = _ := by rw [hpow]

/-- Fourier-preimage vanishing off the image sublattice $\ell^n \mathbb{Z}^\iota$ for
`(fourierPowerMarkovOp ha hα hℓ ω hυ hbdd) ^ n`. -/
theorem mFourierCoeff_fourierPowerMarkovOp_pow_preimage_of_notMem_range {ι : Type*} [Fintype ι]
    {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (n : ℕ) {k : ι → ℤ}
    (hk : k ∉ Set.range (fun m : ι → ℤ ↦ ℓ ^ n • m)) :
    UnitAddTorus.mFourierCoeff
        (fun x ↦ (((((fourierPowerMarkovOp ha hα hℓ ω hυ hbdd) ^ n) f).preimage.1.1 :
          UnitAddTorus ι → ℝ) x : ℂ)) k = 0 := by
  induction n generalizing k with
  | zero =>
    exfalso; apply hk; refine ⟨k, ?_⟩; dsimp only; rw [pow_zero, one_smul]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    by_cases h1 : ∃ j : ι → ℤ, ℓ • j = k
    · obtain ⟨j, rfl⟩ := h1
      nth_rw 1 [fourierPowerMarkovOp_eq_shift]
      rw [mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul]
      have hj : j ∉ Set.range (fun m : ι → ℤ ↦ ℓ ^ n • m) := by
        rintro ⟨m, rfl⟩; apply hk; exact ⟨m, by dsimp only; rw [pow_succ', mul_smul]⟩
      rw [ih hj]; simp
    · rw [fourierPowerMarkovOp_eq_shift]
      exact mFourierCoeff_fourierShiftMultiplierOp_preimage_of_notMem_range ha hα hℓ _ _ _ h1

private lemma bddAbove_fourierPowerMarkovOp_pow {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (n : ℕ) :
    BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖∏ k ∈ Finset.range n,
          (UnitAddTorus.mFourier (ℓ ^ k • m.1) ω *
            UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ k • m.1)))‖ *
        (a m.1 / a (ℓ ^ n • m.1)) ^ (α / 2)) := by
  let R : ℝ := ⨆ m : {m : ι → ℤ // m ≠ 0},
    ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)
  have hR0 : 0 ≤ R := Real.iSup_nonneg fun m ↦ mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (div_pos (ha.pos m.2) (ha.pos (nsmul_ne_zero_of_ne_zero hℓ m.2))).le _)
  refine ⟨R ^ n, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  have htele : ∀ k : ℕ,
      (∏ j ∈ Finset.range k,
        ‖UnitAddTorus.mFourier (ℓ ^ j • m.1) ω *
          UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ j • m.1))‖) *
        (a m.1 / a (ℓ ^ k • m.1)) ^ (α / 2) ≤ R ^ k := by
    intro k
    induction k with
    | zero => simp [div_self (ha.pos m.2).ne']
    | succ k ih =>
      have hkm : ℓ ^ k • m.1 ≠ 0 := nsmul_ne_zero_of_ne_zero (Nat.one_le_pow k ℓ hℓ) m.2
      have hk1m : ℓ • (ℓ ^ k • m.1) ≠ 0 := nsmul_ne_zero_of_ne_zero hℓ hkm
      have hstep :
          ‖UnitAddTorus.mFourier (ℓ ^ k • m.1) ω *
              UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ k • m.1))‖ *
            (a (ℓ ^ k • m.1) / a (ℓ • (ℓ ^ k • m.1))) ^ (α / 2) ≤ R := by
        rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, mFourierCoeff_ofReal_neg,
          RCLike.norm_conj]
        exact le_ciSup hbdd ⟨ℓ ^ k • m.1, hkm⟩
      have hpow : (a m.1 / a (ℓ ^ k • m.1)) ^ (α / 2) *
          (a (ℓ ^ k • m.1) / a (ℓ • (ℓ ^ k • m.1))) ^ (α / 2) =
          (a m.1 / a (ℓ ^ (k + 1) • m.1)) ^ (α / 2) := by
        rw [← Real.mul_rpow (div_pos (ha.pos m.2) (ha.pos hkm)).le
          (div_pos (ha.pos hkm) (ha.pos hk1m)).le,
          div_mul_div_cancel₀ (ha.pos hkm).ne', pow_succ', mul_smul]
      calc (∏ j ∈ Finset.range (k + 1),
              ‖UnitAddTorus.mFourier (ℓ ^ j • m.1) ω *
                UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ j • m.1))‖) *
            (a m.1 / a (ℓ ^ (k + 1) • m.1)) ^ (α / 2)
          = ((∏ j ∈ Finset.range k,
                ‖UnitAddTorus.mFourier (ℓ ^ j • m.1) ω *
                  UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ j • m.1))‖) *
              (a m.1 / a (ℓ ^ k • m.1)) ^ (α / 2)) *
            (‖UnitAddTorus.mFourier (ℓ ^ k • m.1) ω *
                UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ k • m.1))‖ *
              (a (ℓ ^ k • m.1) / a (ℓ • (ℓ ^ k • m.1))) ^ (α / 2)) := by
            rw [Finset.prod_range_succ, ← hpow]; ring
        _ ≤ R ^ k * R := mul_le_mul ih hstep
            (mul_nonneg (norm_nonneg _)
              (Real.rpow_nonneg (div_pos (ha.pos hkm) (ha.pos hk1m)).le _))
            (pow_nonneg hR0 k)
        _ = R ^ (k + 1) := (pow_succ R k).symm
  simpa only [norm_prod] using htele n

/-- Exact operator norm of `(fourierPowerMarkovOp ha hα hℓ ω hυ hbdd) ^ n` on
`CenteredPowerSpace (memLp_torusFourierFeature ha) α`. -/
theorem norm_fourierPowerMarkovOp_pow {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (n : ℕ) :
    ‖(fourierPowerMarkovOp ha hα hℓ ω hυ hbdd) ^ n‖ =
      ⨆ m : {m : ι → ℤ // m ≠ 0},
        (∏ k ∈ Finset.range n,
          ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (ℓ ^ k • m.1)‖) *
          (a m.1 / a (ℓ ^ n • m.1)) ^ (α / 2) := by
  let c : (ι → ℤ) → ℂ := fun m ↦ ∏ k ∈ Finset.range n,
    (UnitAddTorus.mFourier (ℓ ^ k • m) ω *
      UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-(ℓ ^ k • m)))
  have hc_sym (m : ι → ℤ) : c (-m) = conj (c m) := by
    dsimp only [c]; rw [map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [smul_neg, map_mul, UnitAddTorus.mFourier_neg, neg_neg, mFourierCoeff_ofReal_neg,
      RCLike.conj_conj]
  have hbdd_n := bddAbove_fourierPowerMarkovOp_pow ha hℓ ω hbdd n
  have hop_eq : (fourierPowerMarkovOp ha hα hℓ ω hυ hbdd) ^ n =
      fourierShiftMultiplierOp ha α (Nat.one_le_pow n ℓ hℓ) hc_sym hbdd_n := by
    ext1 f; apply CenteredPowerSpace.ext; apply Subtype.ext; apply Subtype.ext
    apply mFourierCoeff_lp_ext; intro k
    by_cases hk : ∃ m : ι → ℤ, ℓ ^ n • m = k
    · obtain ⟨m, rfl⟩ := hk
      rw [mFourierCoeff_fourierPowerMarkovOp_pow_preimage_nsmul ha hα hℓ ω hυ hbdd f n m,
        mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul]
    · rw [mFourierCoeff_fourierPowerMarkovOp_pow_preimage_of_notMem_range ha hα hℓ ω hυ hbdd f n hk]
      exact (mFourierCoeff_fourierShiftMultiplierOp_preimage_of_notMem_range ha hα
        (Nat.one_le_pow n ℓ hℓ) hc_sym hbdd_n f hk).symm
  rw [hop_eq, norm_fourierShiftMultiplierOp]
  congr 1; ext m; dsimp only [c]
  rw [norm_prod]
  simp_rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, mFourierCoeff_ofReal_neg,
    RCLike.norm_conj]

/-- Exact iterate operator norm (`fourier.tex:273-280`) for the noisy expanding map on
`UnitAddTorus (Fin 1)` ($\ell \ge 2$, $\eta > 0$, $s > 1 / 2$, $\alpha \ge 0$), without assuming
one-step contraction $\rho_\alpha < 1$:
$\|P_\alpha^n\|_{\mathcal{E}_\alpha} =
  \ell^{n s \alpha} \exp\bigl(-2\pi^2 \eta^2 \frac{\ell^{2n} - 1}{\ell^2 - 1}\bigr)$. -/
theorem norm_fourierPowerMarkovOp_pow_noisyExpanding {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (ω : UnitAddTorus (Fin 1)) {η s α : ℝ} (hη : 0 < η) (hs : 1 / 2 < s) (hα0 : 0 ≤ α)
    (n : ℕ) :
    let ha := isSymmetricFourierWeight_sobolevExpandingWeight hs
    let hυ := isTorusProbDensity_wrappedGaussianTorusDensity hη
    ‖(fourierPowerMarkovOp ha hα0 ((Nat.le_succ 1).trans hℓ) ω hυ
        (bddAbove_sobolevExpanding_contraction s α ((Nat.le_succ 1).trans hℓ) hη)) ^ n‖ =
      (ℓ : ℝ) ^ ((n : ℝ) * s * α) *
        Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1))) := by
  intro ha hυ
  have hℓ1 : 1 ≤ ℓ := (Nat.le_succ 1).trans hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ2_ne1 : (ℓ : ℝ) ^ 2 - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    nlinarith
  have hℓ2_pos : 0 < (ℓ : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    nlinarith
  have hgeom_nn : 0 ≤ ((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1) := by
    refine div_nonneg (sub_nonneg.mpr ?_) hℓ2_pos.le
    exact one_le_pow₀ (by exact_mod_cast hℓ1)
  have hterm (m : {m : Fin 1 → ℤ // m ≠ 0}) :
      (∏ k ∈ Finset.range n, ‖UnitAddTorus.mFourierCoeff
          (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) (ℓ ^ k • m.1)‖) *
          (sobolevExpandingWeight s m.1 / sobolevExpandingWeight s (ℓ ^ n • m.1)) ^ (α / 2) =
        (ℓ : ℝ) ^ ((n : ℝ) * s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2 *
          (m.1 0 : ℝ) ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1))) := by
    have hprod_eq :
        (∏ k ∈ Finset.range n, ‖UnitAddTorus.mFourierCoeff
            (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) (ℓ ^ k • m.1)‖) =
          Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (m.1 0 : ℝ) ^ 2 *
            (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1))) := by
      have hk_eq (k : ℕ) :
          ‖UnitAddTorus.mFourierCoeff
              (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) (ℓ ^ k • m.1)‖ =
            Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (m.1 0 : ℝ) ^ 2 * ((ℓ : ℝ) ^ 2) ^ k) := by
        rw [mFourierCoeff_wrappedGaussianTorusDensity hη, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        congr 1
        simp only [Pi.smul_apply]
        rw [nsmul_eq_mul]; push_cast; ring
      simp_rw [hk_eq, ← Real.exp_sum, ← Finset.mul_sum]
      congr 2
      rw [eq_div_iff hℓ2_ne1, geom_sum_mul ((ℓ : ℝ) ^ 2) n, ← pow_mul]
    have hrat_eq :
        (sobolevExpandingWeight s m.1 / sobolevExpandingWeight s (ℓ ^ n • m.1)) ^ (α / 2) =
          (ℓ : ℝ) ^ ((n : ℝ) * s * α) := by
      rw [sobolevExpandingWeight_ratio s (Nat.one_le_pow n ℓ hℓ1) m.2 α, Nat.cast_pow,
        ← Real.rpow_natCast (ℓ : ℝ) n, ← Real.rpow_mul hℓ_pos.le]
      congr 1; ring
    rw [hprod_eq, hrat_eq, mul_comm]
  rw [norm_fourierPowerMarkovOp_pow, iSup_congr hterm]
  let m₁ : {m : Fin 1 → ℤ // m ≠ 0} := ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩
  have : Nonempty {m : Fin 1 → ℤ // m ≠ 0} := ⟨m₁⟩
  have hle (m : {m : Fin 1 → ℤ // m ≠ 0}) :
      (ℓ : ℝ) ^ ((n : ℝ) * s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2 *
          (m.1 0 : ℝ) ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1))) ≤
        (ℓ : ℝ) ^ ((n : ℝ) * s * α) *
          Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1))) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hℓ_pos.le _)
    have hm1 := one_le_sq_of_ne_zero ((fin1_ne_zero_iff m.1).mp m.2)
    have hcoeff : 0 ≤ 2 * Real.pi ^ 2 * η ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1)) :=
      by positivity
    nlinarith
  have hm₁_eq :
      (ℓ : ℝ) ^ ((n : ℝ) * s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2 *
          (m₁.1 0 : ℝ) ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1))) =
        (ℓ : ℝ) ^ ((n : ℝ) * s * α) *
          Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1))) := by
    simp [m₁]
  have hbdd_rhs : BddAbove (Set.range fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦
      (ℓ : ℝ) ^ ((n : ℝ) * s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2 *
        (m.1 0 : ℝ) ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1)))) :=
    ⟨_, by rintro _ ⟨m, rfl⟩; exact hle m⟩
  exact le_antisymm (ciSup_le hle) (hm₁_eq ▸ le_ciSup hbdd_rhs m₁)

private lemma tendsto_noisyExpanding_norm_bound_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {η : ℝ} (hη : 0 < η)
    (s α : ℝ) :
    Tendsto (fun n : ℕ ↦ (ℓ : ℝ) ^ ((n : ℝ) * s * α) *
      Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1))))
      atTop (𝓝 0) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ2_pos : 0 < (ℓ : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    nlinarith
  let c : ℝ := 2 * Real.pi ^ 2 * η ^ 2 / ((ℓ : ℝ) ^ 2 - 1)
  let A : ℝ := s * α * Real.log (ℓ : ℝ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hexp_eq (n : ℕ) :
      (ℓ : ℝ) ^ ((n : ℝ) * s * α) *
          Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1))) =
        Real.exp ((n : ℝ) * A - c * (ℓ : ℝ) ^ (2 * n) + c) := by
    rw [Real.rpow_def_of_pos hℓ_pos, ← Real.exp_add]
    congr 1
    dsimp [A, c]
    ring
  have hle_exp (n : ℕ) :
      (n : ℝ) * A - c * (ℓ : ℝ) ^ (2 * n) + c ≤ -((n : ℝ) * (c * (n : ℝ) - A)) + c := by
    have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h4 : (n : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ (2 * n) := by
      have hsq : (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_lt 2
      have hℓ4 : (4 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        nlinarith
      have h4pow : (4 : ℝ) ^ n ≤ ((ℓ : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (by norm_num) hℓ4 n
      calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := hsq
        _ = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
        _ ≤ ((ℓ : ℝ) ^ 2) ^ n := h4pow
        _ = (ℓ : ℝ) ^ (2 * n) := (pow_mul (ℓ : ℝ) 2 n).symm
    nlinarith
  have ht_mul : Tendsto (fun n : ℕ ↦ -((n : ℝ) * (c * (n : ℝ) - A)) + c) atTop atBot := by
    have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun n : ℕ ↦ c * (n : ℝ) - A) atTop atTop :=
      (ht1.const_mul_atTop hc_pos).atTop_add tendsto_const_nhds
    have ht3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (c * (n : ℝ) - A)) atTop atTop :=
      ht1.atTop_mul_atTop₀ ht2
    exact tendsto_neg_atTop_atBot.comp ht3 |>.atBot_add tendsto_const_nhds
  have ht_arg : Tendsto (fun n : ℕ ↦ (n : ℝ) * A - c * (ℓ : ℝ) ^ (2 * n) + c) atTop atBot :=
    tendsto_atBot_mono hle_exp ht_mul
  exact (Real.tendsto_exp_atBot.comp ht_arg).congr (fun n ↦ (hexp_eq n).symm)

/-- For every $\eta > 0$, $\ell \ge 2$, $s > 1 / 2$, and $\alpha \ge 0$, the iterate operator norm
$\|P_\alpha^n\|_{\mathcal{E}_\alpha} \to 0$ as $n \to \infty$ (`fourier.tex:280-281`), even when
one-step contraction fails ($\rho_\alpha \ge 1$). -/
theorem tendsto_norm_fourierPowerMarkovOp_pow_noisyExpanding_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (ω : UnitAddTorus (Fin 1)) {η s α : ℝ} (hη : 0 < η) (hs : 1 / 2 < s) (hα0 : 0 ≤ α) :
    let ha := isSymmetricFourierWeight_sobolevExpandingWeight hs
    let hυ := isTorusProbDensity_wrappedGaussianTorusDensity hη
    Tendsto (fun n : ℕ ↦
      ‖(fourierPowerMarkovOp ha hα0 ((Nat.le_succ 1).trans hℓ) ω hυ
          (bddAbove_sobolevExpanding_contraction s α ((Nat.le_succ 1).trans hℓ) hη)) ^ n‖)
      atTop (𝓝 0) := by
  intro ha hυ
  simp_rw [norm_fourierPowerMarkovOp_pow_noisyExpanding hℓ ω hη hs hα0]
  exact tendsto_noisyExpanding_norm_bound_zero hℓ hη s α

/-- Unconditional iterate $\mathrm{MMD}_\alpha$ bound (`fourier.tex:281-285`) for the noisy
expanding map whenever $s \alpha > 1 / 2$, $s > 1 / 2$, $\eta > 0$, $\ell \ge 2$, without assuming
one-step contraction $\rho_\alpha < 1$:
$\mathrm{MMD}_\alpha(\mu P^n, \pi) \le
  \kappa_\alpha \ell^{n s \alpha}
  \exp\bigl(-2\pi^2 \eta^2 \frac{\ell^{2n} - 1}{\ell^2 - 1}\bigr)$. -/
theorem mmd_sobolevExpanding_pow_comp_iterates_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (ω : UnitAddTorus (Fin 1)) {η s α : ℝ} (hη : 0 < η) (hs : 1 / 2 < s) (hsα : 1 / 2 < s * α)
    (μ : Measure (UnitAddTorus (Fin 1))) [IsProbabilityMeasure μ] (n : ℕ) :
    let ha := isSymmetricFourierWeight_sobolevExpandingWeight hs
    let hκ : Summable fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦ sobolevExpandingWeight s m.1 ^ α :=
      (summable_sobolevExpandingWeight_rpow_iff s α).mpr hsα
    let hα0 : 0 ≤ α := by nlinarith
    let hυ := isTorusProbDensity_wrappedGaussianTorusDensity hη
    mmd (fourierScalePowerRealization ha hα0 hκ).representer
        (((torusLinearNoiseKernel ℓ ω hυ) ^ n : Kernel _ _) ∘ₘ μ) volume ≤
      fourierScaleConst (sobolevExpandingWeight s) α *
        ((ℓ : ℝ) ^ ((n : ℝ) * s * α) *
          Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1)))) := by
  intro ha hκ hα0 hυ
  let R := fourierScalePowerRealization ha hα0 hκ
  let P := torusLinearNoiseKernel ℓ ω hυ
  let Pα := fourierPowerMarkovOp ha hα0 ((Nat.le_succ 1).trans hℓ) ω hυ
    (bddAbove_sobolevExpanding_contraction s α ((Nat.le_succ 1).trans hℓ) hη)
  have : IsProbabilityMeasure (torusNoiseMeasure (wrappedGaussianTorusDensity η)) :=
    isProbabilityMeasure_torusNoiseMeasure hυ
  have hbddR : ∀ x, ‖R.representer x‖ ≤ fourierScaleConst (sobolevExpandingWeight s) α := fun x ↦
    (norm_fourierScalePowerRealization_representer ha hα0 hκ x).le
  have hμ : Integrable R.representer μ := R.integrable_representer_of_norm_le hbddR
  have hπ : Integrable R.representer volume := R.integrable_representer_of_norm_le hbddR
  have hPμ : Integrable R.representer (((P ^ n : Kernel _ _) ∘ₘ μ)) :=
    R.integrable_representer_of_norm_le hbddR
  have hmean_le :
      ‖meanEmbedding R.representer μ‖ ≤ fourierScaleConst (sobolevExpandingWeight s) α := by
    rw [meanEmbedding_def]
    calc ‖∫ x, R.representer x ∂μ‖
        ≤ ∫ x, ‖R.representer x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, fourierScaleConst (sobolevExpandingWeight s) α ∂μ :=
          integral_mono hμ.norm (integrable_const _) hbddR
      _ = fourierScaleConst (sobolevExpandingWeight s) α := by simp
  rw [mmd_eq_norm_meanEmbedding_sub hPμ hπ, R.meanEmbedding_representer_pi hπ, sub_zero,
    ← R.adjoint_meanEmbedding (P ^ n) (Pα ^ n) (fun f x ↦
      evalFun_fourierPowerMarkovOp_pow ha hα0 hκ ((Nat.le_succ 1).trans hℓ) ω hυ _ f n x)
      hμ hPμ]
  calc ‖(Pα ^ n).adjoint (meanEmbedding R.representer μ)‖
      ≤ ‖(Pα ^ n).adjoint‖ * ‖meanEmbedding R.representer μ‖ := (Pα ^ n).adjoint.le_opNorm _
    _ = ‖Pα ^ n‖ * ‖meanEmbedding R.representer μ‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ ‖Pα ^ n‖ * fourierScaleConst (sobolevExpandingWeight s) α :=
        mul_le_mul_of_nonneg_left hmean_le (norm_nonneg _)
    _ = fourierScaleConst (sobolevExpandingWeight s) α * ‖Pα ^ n‖ := mul_comm _ _
    _ = fourierScaleConst (sobolevExpandingWeight s) α *
          ((ℓ : ℝ) ^ ((n : ℝ) * s * α) *
            Real.exp (-2 * Real.pi ^ 2 * η ^ 2 *
              (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1)))) := by
        rw [norm_fourierPowerMarkovOp_pow_noisyExpanding hℓ ω hη hs hα0 n]

/-- Unconditional convergence $\mathrm{MMD}_\alpha(\mu P^n, \pi) \to 0$ as $n \to \infty$ for
the noisy expanding map (`fourier.tex:281-286`), even when $\rho_\alpha \ge 1$. -/
theorem tendsto_mmd_sobolevExpanding_pow_comp_iterates_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (ω : UnitAddTorus (Fin 1)) {η s α : ℝ} (hη : 0 < η) (hs : 1 / 2 < s) (hsα : 1 / 2 < s * α)
    (μ : Measure (UnitAddTorus (Fin 1))) [IsProbabilityMeasure μ] :
    let ha := isSymmetricFourierWeight_sobolevExpandingWeight hs
    let hκ : Summable fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦ sobolevExpandingWeight s m.1 ^ α :=
      (summable_sobolevExpandingWeight_rpow_iff s α).mpr hsα
    let hα0 : 0 ≤ α := by nlinarith
    let hυ := isTorusProbDensity_wrappedGaussianTorusDensity hη
    Tendsto (fun n : ℕ ↦ mmd (fourierScalePowerRealization ha hα0 hκ).representer
      (((torusLinearNoiseKernel ℓ ω hυ) ^ n : Kernel _ _) ∘ₘ μ) volume) atTop (𝓝 0) := by
  intro ha hκ hα0 hυ
  have hlim : Tendsto (fun n : ℕ ↦ fourierScaleConst (sobolevExpandingWeight s) α *
      ((ℓ : ℝ) ^ ((n : ℝ) * s * α) *
        Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (((ℓ : ℝ) ^ (2 * n) - 1) / ((ℓ : ℝ) ^ 2 - 1)))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_noisyExpanding_norm_bound_zero hℓ hη s α).const_mul _
  exact squeeze_zero (fun n ↦ mmd_nonneg _ _ _)
    (fun n ↦ mmd_sobolevExpanding_pow_comp_iterates_le hℓ ω hη hs hsα μ n) hlim

end IterateOperators

/-! ### 3. Drift--noise factorization (`rem:drift-noise`, `fourier.tex:288-318`) -/

section DriftNoiseOperators

/-- Deterministic Koopman operator $U_F : \mathcal{E}_\alpha \toL[\mathbb{R}] \mathcal{E}_\alpha$
associated with the torus drift $F(x) = \ell \cdot x + \omega$, acting on Fourier modes by
$e_m \mapsto e_m(\omega) e_{\ell m}$. -/
def torusKoopmanOp {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    CenteredPowerSpace (memLp_torusFourierFeature ha) α →L[ℝ]
      CenteredPowerSpace (memLp_torusFourierFeature ha) α :=
  fourierShiftMultiplierOp ha α hℓ (c := fun m ↦ UnitAddTorus.mFourier m ω)
    (fun m ↦ UnitAddTorus.mFourier_neg)
    (by simpa only [UnitAddTorus.norm_mFourier_apply, one_mul] using hbdd)

theorem torusKoopmanOp_def {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    torusKoopmanOp ha α hℓ ω hbdd =
      fourierShiftMultiplierOp ha α hℓ (c := fun m ↦ UnitAddTorus.mFourier m ω)
        (fun m ↦ UnitAddTorus.mFourier_neg)
        (by simpa only [UnitAddTorus.norm_mFourier_apply, one_mul] using hbdd) := by rfl

/-- Exact operator norm of the deterministic torus Koopman operator:
$\|U_F\|_{\mathcal{E}_\alpha} = \sup_{m \ne 0} (a_m / a_{\ell m})^{\alpha / 2}$. -/
theorem norm_torusKoopmanOp {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    ‖torusKoopmanOp ha α hℓ ω hbdd‖ =
      ⨆ m : {m : ι → ℤ // m ≠ 0}, (a m.1 / a (ℓ • m.1)) ^ (α / 2) := by
  rw [torusKoopmanOp_def, norm_fourierShiftMultiplierOp]
  simp only [UnitAddTorus.norm_mFourier_apply, one_mul]

/-- Pointwise Koopman realization (`rem:drift-noise`):
$(U_F f)(x) = f(\ell \cdot x + \omega)$ for every $f \in \mathcal{E}_\alpha$ and
$x \in \mathbb{T}^\iota$. -/
theorem evalFun_torusKoopmanOp {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (x : UnitAddTorus ι) :
    (fourierScalePowerRealization ha hα hκ).evalFun (torusKoopmanOp ha α hℓ ω hbdd f) x =
      koopmanFun (fun z ↦ ℓ • z + ω)
        ((fourierScalePowerRealization ha hα hκ).evalFun f) x := by
  let R := fourierScalePowerRealization ha hα hκ
  let U := torusKoopmanOp ha α hℓ ω hbdd
  have hsum_Uf := (hasSum_mFourier_series_evalFun ha hα hκ (U f) x).tsum_eq
  have hsum_f := (hasSum_mFourier_series_evalFun ha hα hκ f (ℓ • x + ω)).tsum_eq
  have hcoeff_f (m : ι → ℤ) :
      UnitAddTorus.mFourierCoeff (fun z ↦ ((R.evalFun f z : ℝ) : ℂ)) m =
        UnitAddTorus.mFourierCoeff
          (fun z ↦ ((f.toCenteredL2.1 : UnitAddTorus ι → ℝ) z : ℂ)) m := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (ae_eq_rfl.smul
      ((R.coeFn_toCenteredL2_ae_eq f).symm.mono fun z hx ↦ by
        change ((R.evalFun f z : ℝ) : ℂ) = _; rw [hx]))
  have hcoeff_Uf (n : ι → ℤ) :
      UnitAddTorus.mFourierCoeff (fun z ↦ ((R.evalFun (U f) z : ℝ) : ℂ)) n =
        ∑' m : ι → ℤ, if ℓ • m = n then
          UnitAddTorus.mFourier m ω *
            UnitAddTorus.mFourierCoeff (fun z ↦ ((R.evalFun f z : ℝ) : ℂ)) m
        else 0 := by
    have hae : UnitAddTorus.mFourierCoeff (fun z ↦ ((R.evalFun (U f) z : ℝ) : ℂ)) n =
        UnitAddTorus.mFourierCoeff
          (fun z ↦ (((U f).toCenteredL2.1 : UnitAddTorus ι → ℝ) z : ℂ)) n := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      exact integral_congr_ae (ae_eq_rfl.smul
        ((R.coeFn_toCenteredL2_ae_eq (U f)).symm.mono fun z hx ↦ by
          change ((R.evalFun (U f) z : ℝ) : ℂ) = _; rw [hx]))
    rw [hae, show U = fourierShiftMultiplierOp ha α hℓ (c := fun m ↦ UnitAddTorus.mFourier m ω)
        (fun m ↦ UnitAddTorus.mFourier_neg) _ from rfl,
      mFourierCoeff_fourierShiftMultiplierOp_toCenteredL2 ha hα hℓ]
    exact tsum_congr fun m ↦ by split_ifs <;> simp [hcoeff_f m]
  have hcoeff_nsmul (m : ι → ℤ) :
      UnitAddTorus.mFourierCoeff (fun z ↦ ((R.evalFun (U f) z : ℝ) : ℂ)) (ℓ • m) =
        UnitAddTorus.mFourier m ω *
          UnitAddTorus.mFourierCoeff (fun z ↦ ((R.evalFun f z : ℝ) : ℂ)) m := by
    rw [hcoeff_Uf (ℓ • m)]
    refine (tsum_eq_single m (L := SummationFilter.unconditional _) fun m' hm' ↦ ?_).trans
      (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    exact ite_eq_right_iff.mpr fun h ↦ (hm' (nsmul_strict_injective hℓ h)).elim
  have hcoeff_notMem {n : ι → ℤ} (hn : n ∉ Set.range (fun m : ι → ℤ ↦ ℓ • m)) :
      UnitAddTorus.mFourierCoeff (fun z ↦ ((R.evalFun (U f) z : ℝ) : ℂ)) n = 0 := by
    rw [hcoeff_Uf n]
    exact (tsum_congr fun m ↦ ite_eq_right_iff.mpr fun h ↦ (hn ⟨m, h⟩).elim).trans tsum_zero
  have hC : ((R.evalFun (U f) x : ℝ) : ℂ) = ((R.evalFun f (ℓ • x + ω) : ℝ) : ℂ) := by
    rw [← hsum_Uf, ← hsum_f]
    have htsum_eq :
        (∑' n : ι → ℤ,
          UnitAddTorus.mFourierCoeff (fun z ↦ ((R.evalFun (U f) z : ℝ) : ℂ)) n *
            UnitAddTorus.mFourier n x) =
          ∑' m : ι → ℤ,
            UnitAddTorus.mFourierCoeff (fun z ↦ ((R.evalFun (U f) z : ℝ) : ℂ)) (ℓ • m) *
              UnitAddTorus.mFourier (ℓ • m) x :=
      ((nsmul_strict_injective hℓ).tsum_eq fun n hn ↦ by
        by_contra hmem; apply hn; simp [hcoeff_notMem hmem]).symm
    rw [htsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [hcoeff_nsmul m, ← mFourier_nsmul ℓ m x, UnitAddTorus.mFourier_apply_add]
    ring
  rw [koopmanFun_apply]
  exact Complex.ofReal_injective hC

/-- Automatic `BddAbove` certificate for `torusNoiseOp` for any torus probability density. -/
theorem bddAbove_torusNoiseOp {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) :
    BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m.1)‖ *
        (a m.1 / a ((1 : ℕ) • m.1)) ^ (α / 2)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  rw [one_smul, div_self (ha.pos m.2).ne', Real.one_rpow, mul_one]
  exact (norm_mFourierCoeff_lt_one_of_isTorusProbDensity hυ (neg_ne_zero.mpr m.2)).le

/-- Additive noise convolution operator
$Q_\xi : \mathcal{E}_\alpha \toL[\mathbb{R}] \mathcal{E}_\alpha$ associated with a torus
probability density $\upsilon$, acting on Fourier modes by
$e_m \mapsto \widehat{\upsilon}(-m) e_m$. -/
def torusNoiseOp {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) :
    CenteredPowerSpace (memLp_torusFourierFeature ha) α →L[ℝ]
      CenteredPowerSpace (memLp_torusFourierFeature ha) α :=
  fourierShiftMultiplierOp ha α le_rfl
    (c := fun m ↦ UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m))
    (fun m ↦ by simp [mFourierCoeff_ofReal_neg])
    (bddAbove_torusNoiseOp ha α hυ)

theorem torusNoiseOp_def {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) :
    torusNoiseOp ha α hυ =
      fourierShiftMultiplierOp ha α le_rfl
        (c := fun m ↦ UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m))
        (fun m ↦ by simp [mFourierCoeff_ofReal_neg])
        (bddAbove_torusNoiseOp ha α hυ) := by rfl

/-- Exact operator norm of `torusNoiseOp`:
$\|Q_\xi\|_{\mathcal{E}_\alpha} = \sup_{m \ne 0} |\widehat{\upsilon}(m)|$. -/
theorem norm_torusNoiseOp {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) :
    ‖torusNoiseOp ha α hυ‖ =
      ⨆ m : {m : ι → ℤ // m ≠ 0},
        ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ := by
  rw [torusNoiseOp_def, norm_fourierShiftMultiplierOp]
  congr 1; ext m
  rw [one_smul, div_self (ha.pos m.2).ne', Real.one_rpow, mul_one, mFourierCoeff_ofReal_neg,
    RCLike.norm_conj]

/-- `torusNoiseOp` coincides with `fourierPowerMarkovOp` at $\ell = 1$ and $\omega = 0$. -/
theorem torusNoiseOp_eq_fourierPowerMarkovOp {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a ((1 : ℕ) • m.1)) ^ (α / 2))) :
    torusNoiseOp ha α hυ = fourierPowerMarkovOp ha hα le_rfl (0 : UnitAddTorus ι) hυ hbdd := by
  ext1 f; apply CenteredPowerSpace.ext; apply Subtype.ext; apply Subtype.ext
  apply mFourierCoeff_lp_ext; intro m
  conv_lhs => rw [← one_smul ℕ m]
  conv_rhs => rw [← one_smul ℕ m]
  rw [torusNoiseOp_def, fourierPowerMarkovOp_eq_shift,
    mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul,
    mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, mFourier_apply_zero]

/-- Pointwise noise-convolution realization (`rem:drift-noise`):
$(Q_\xi f)(x) = \int f(x + u)\,\xi(\mathrm{d}u)$ for every $f \in \mathcal{E}_\alpha$ and
$x \in \mathbb{T}^\iota$. -/
theorem evalFun_torusNoiseOp {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (x : UnitAddTorus ι) :
    (fourierScalePowerRealization ha hα hκ).evalFun (torusNoiseOp ha α hυ f) x =
      noiseConvFun (torusNoiseMeasure υ)
        ((fourierScalePowerRealization ha hα hκ).evalFun f) x := by
  have hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a ((1 : ℕ) • m.1)) ^ (α / 2)) := by
    convert bddAbove_torusNoiseOp ha α hυ using 2; ext m
    rw [mFourierCoeff_ofReal_neg, RCLike.norm_conj]
  rw [torusNoiseOp_eq_fourierPowerMarkovOp ha hα hυ hbdd,
    evalFun_fourierPowerMarkovOp ha hα hκ le_rfl (0 : UnitAddTorus ι) hυ hbdd f x]
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hm_drift : Measurable (fun z : UnitAddTorus ι ↦ (1 : ℕ) • z + (0 : UnitAddTorus ι)) :=
    ((continuous_nsmul 1).add continuous_const).measurable
  rw [torusLinearNoiseKernel_def, driftNoiseKernel_apply hm_drift,
    integral_map (measurable_const_add _).aemeasurable
      ((fourierScalePowerRealization ha hα hκ).stronglyMeasurable_evalFun f).aestronglyMeasurable]
  simp [noiseConvFun_apply]

/-- Automatic `BddAbove` certificate for `fourierPowerMarkovOp` whenever the Koopman multiplier
$(a_m / a_{\ell m})^{\alpha / 2}$ is bounded above. -/
theorem bddAbove_fourierScaleContraction_of_koopman {ι : Type*} [Fintype ι]
    {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) {α : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbddK : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)) := by
  obtain ⟨M, hM⟩ := hbddK
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  have h1 : ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ≤ 1 :=
    (norm_mFourierCoeff_lt_one_of_isTorusProbDensity hυ m.2).le
  have hr_nn : 0 ≤ (a m.1 / a (ℓ • m.1)) ^ (α / 2) :=
    Real.rpow_nonneg (div_pos (ha.pos m.2) (ha.pos (nsmul_ne_zero_of_ne_zero hℓ m.2))).le _
  have hm_le : (a m.1 / a (ℓ • m.1)) ^ (α / 2) ≤ max M 0 :=
    (hM ⟨m, rfl⟩).trans (le_max_left M 0)
  exact (mul_le_of_le_one_left hr_nn h1).trans hm_le

/-- Drift--noise operator factorization (`rem:drift-noise`, `fourier.tex:300-304`):
$P_\alpha = U_F \circ Q_\xi$ on `CenteredPowerSpace`. -/
theorem torusKoopmanOp_comp_torusNoiseOp_eq {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbddK : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (hbddP : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    (torusKoopmanOp ha α hℓ ω hbddK).comp (torusNoiseOp ha α hυ) =
      fourierPowerMarkovOp ha hα hℓ ω hυ hbddP := by
  ext1 f; apply CenteredPowerSpace.ext; apply Subtype.ext; apply Subtype.ext
  apply mFourierCoeff_lp_ext; intro n
  by_cases hn : ∃ m : ι → ℤ, ℓ • m = n
  · obtain ⟨m, rfl⟩ := hn
    rw [comp_apply, torusKoopmanOp_def, fourierPowerMarkovOp_eq_shift,
      mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul,
      mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte]
      have hnoise :
          UnitAddTorus.mFourierCoeff (fun x ↦
              (((torusNoiseOp ha α hυ f).preimage.1.1 : UnitAddTorus ι → ℝ) x : ℂ)) m =
            UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m) *
              UnitAddTorus.mFourierCoeff
                (fun x ↦ ((f.preimage.1.1 : UnitAddTorus ι → ℝ) x : ℂ)) m := by
        rw [torusNoiseOp_def]
        nth_rw 1 [← one_smul ℕ m]
        rw [mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul]
        simp [hm, div_self (ha.pos hm).ne']
      rw [hnoise]; ring
  · rw [comp_apply, torusKoopmanOp_def, fourierPowerMarkovOp_eq_shift,
      mFourierCoeff_fourierShiftMultiplierOp_preimage_of_notMem_range ha hα hℓ _ _ _ hn,
      mFourierCoeff_fourierShiftMultiplierOp_preimage_of_notMem_range ha hα hℓ _ _ _ hn]

/-- Submultiplicativity of operator norms (`rem:drift-noise`, `fourier.tex:306-313`):
$\|U_F \circ Q_\xi\|_{\mathcal{E}_\alpha} \le
  \|U_F\|_{\mathcal{E}_\alpha} \|Q_\xi\|_{\mathcal{E}_\alpha}$. -/
theorem opNorm_torusKoopmanOp_comp_torusNoiseOp_le {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbddK : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    ‖(torusKoopmanOp ha α hℓ ω hbddK).comp (torusNoiseOp ha α hυ)‖ ≤
      ‖torusKoopmanOp ha α hℓ ω hbddK‖ * ‖torusNoiseOp ha α hυ‖ :=
  (torusKoopmanOp ha α hℓ ω hbddK).opNorm_comp_le (torusNoiseOp ha α hυ)

/-- Factorization bound for `fourierPowerMarkovOp`:
$\|P_\alpha\|_{\mathcal{E}_\alpha} \le
  \|U_F\|_{\mathcal{E}_\alpha} \|Q_\xi\|_{\mathcal{E}_\alpha}$. -/
theorem norm_fourierPowerMarkovOp_le_mul {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbddK : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (hbddP : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    ‖fourierPowerMarkovOp ha hα hℓ ω hυ hbddP‖ ≤
      ‖torusKoopmanOp ha α hℓ ω hbddK‖ * ‖torusNoiseOp ha α hυ‖ := by
  rw [← torusKoopmanOp_comp_torusNoiseOp_eq ha hα hℓ ω hυ hbddK hbddP]
  exact opNorm_torusKoopmanOp_comp_torusNoiseOp_le ha α hℓ ω hυ hbddK

/-- Dual push-forward submultiplicativity (`fourier.tex:314`):
$\|P_\alpha^\ast\| \le \|U_F^\ast\|\,\|Q_\xi^\ast\|$. -/
theorem norm_adjoint_fourierPowerMarkovOp_le_mul {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbddK : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (hbddP : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    ‖(fourierPowerMarkovOp ha hα hℓ ω hυ hbddP).adjoint‖ ≤
      ‖(torusKoopmanOp ha α hℓ ω hbddK).adjoint‖ * ‖(torusNoiseOp ha α hυ).adjoint‖ := by
  simpa only [ContinuousLinearMap.adjoint.norm_map] using
    norm_fourierPowerMarkovOp_le_mul ha hα hℓ ω hυ hbddK hbddP

/-- Sufficient Hilbert-scale contraction criterion (`rem:drift-noise`, `fourier.tex:314-315`):
whenever $\|U_F\|_{\mathcal{E}_\alpha}\,\|Q_\xi\|_{\mathcal{E}_\alpha} < 1$,
`IsHilbertScaleContracted` holds for `torusLinearNoiseKernel ℓ ω hυ` with contraction factor
$\|U_F\|_{\mathcal{E}_\alpha}\,\|Q_\xi\|_{\mathcal{E}_\alpha}$. -/
theorem isHilbertScaleContracted_of_torusKoopmanOp_torusNoiseOp {ι : Type*} [Fintype ι]
    {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbddK : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (hgap : ‖torusKoopmanOp ha α hℓ ω hbddK‖ * ‖torusNoiseOp ha α hυ‖ < 1) :
    IsHilbertScaleContracted (torusLinearNoiseKernel ℓ ω hυ) volume
      (memLp_torusFourierFeature ha) α (fourierScalePowerRealization ha hα hκ)
      (‖torusKoopmanOp ha α hℓ ω hbddK‖ * ‖torusNoiseOp ha α hυ‖)
      (fourierScaleConst a α) := by
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hF : Measurable (fun z : UnitAddTorus ι ↦ ℓ • z + ω) :=
    ((continuous_nsmul ℓ).add continuous_const).measurable
  let R := fourierScalePowerRealization ha hα hκ
  obtain ⟨hmarkov, hnorm⟩ := opNorm_koopman_comp_noiseConv_le hF (torusNoiseMeasure υ) R.evalFun
    (torusKoopmanOp ha α hℓ ω hbddK) (torusNoiseOp ha α hυ) R.stronglyMeasurable_evalFun
    (fun f ↦ funext fun x ↦ evalFun_torusKoopmanOp ha hα hκ hℓ ω hbddK f x)
    (fun f ↦ funext fun x ↦ evalFun_torusNoiseOp ha hα hκ hυ f x)
  refine ⟨hα, mul_nonneg (norm_nonneg _) (norm_nonneg _), hgap, fourierScaleConst_nonneg a α,
    fun x ↦ (norm_fourierScalePowerRealization_representer ha hα hκ x).le,
    (torusKoopmanOp ha α hℓ ω hbddK).comp (torusNoiseOp ha α hυ), hnorm, fun f x ↦ ?_⟩
  have hmx := congrFun (hmarkov f) x
  rwa [markovBochnerFun_apply, ← torusLinearNoiseKernel_def ℓ ω hυ] at hmx

/-- Automatic `BddAbove` certificate for `torusKoopmanOp` in the translation case $\ell = 1$. -/
theorem bddAbove_torusKoopmanOp_rotation {ι : Type*} {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) :
    BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      (a m.1 / a ((1 : ℕ) • m.1)) ^ (α / 2)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  rw [one_smul, div_self (ha.pos m.2).ne', Real.one_rpow]

/-- At $\ell = 1$, the deterministic translation Koopman operator $U_F$ ($F(x) = x + \omega$) is an
isometry on `CenteredPowerSpace` (`rem:drift-noise`, `fourier.tex:317-318`). -/
theorem isometry_torusKoopmanOp_rotation {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) (ω : UnitAddTorus ι) :
    Isometry (torusKoopmanOp ha α le_rfl ω (bddAbove_torusKoopmanOp_rotation ha α)) := by
  let U := torusKoopmanOp ha α le_rfl ω (bddAbove_torusKoopmanOp_rotation ha α)
  refine AddMonoidHomClass.isometry_of_norm U fun f ↦ ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 := hasSum_sq_mFourierCoeff_ofReal_lp (U f).preimage.1.1
  have h2 := hasSum_sq_mFourierCoeff_ofReal_lp f.preimage.1.1
  have hterm (m : ι → ℤ) :
      ‖UnitAddTorus.mFourierCoeff (fun x ↦ (((U f).preimage.1.1 : UnitAddTorus ι → ℝ) x : ℂ))
          m‖ ^ 2 =
        ‖UnitAddTorus.mFourierCoeff (fun x ↦ ((f.preimage.1.1 : UnitAddTorus ι → ℝ) x : ℂ))
          m‖ ^ 2 := by
    conv_lhs => rw [← one_smul ℕ m]
    rw [show U = torusKoopmanOp ha α le_rfl ω (bddAbove_torusKoopmanOp_rotation ha α) from rfl,
      torusKoopmanOp_def, mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul]
    by_cases hm : m = 0
    · subst hm; simp [mFourierCoeff_lp_zero_of_mem_centeredL2]
    · simp only [hm, ↓reduceIte, one_smul, div_self (ha.pos hm).ne', Real.one_rpow,
        Complex.ofReal_one, mul_one, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]
  change ‖(U f).preimage.1.1‖ ^ 2 = ‖f.preimage.1.1‖ ^ 2
  exact (h1.congr_fun fun m ↦ (hterm m).symm).unique h2

/-- At $\ell = 1$ on a nonempty torus, $\|U_F\|_{\mathcal{E}_\alpha} = 1$
(`fourier.tex:317-318`). -/
theorem norm_torusKoopmanOp_rotation {ι : Type*} [Fintype ι] [Nonempty ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) (ω : UnitAddTorus ι) :
    ‖torusKoopmanOp ha α le_rfl ω (bddAbove_torusKoopmanOp_rotation ha α)‖ = 1 := by
  have : Nonempty {m : ι → ℤ // m ≠ 0} :=
    ⟨⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary ι))⟩⟩
  rw [norm_torusKoopmanOp]
  have h1 : (fun m : {m : ι → ℤ // m ≠ 0} ↦ (a m.1 / a ((1 : ℕ) • m.1)) ^ (α / 2)) =
      fun _ ↦ (1 : ℝ) := funext fun m ↦ by
    rw [one_smul, div_self (ha.pos m.2).ne', Real.one_rpow]
  rw [h1, ciSup_const]

/-- For every noise density $\upsilon$, the noise-operator norm $\|Q_\xi\|_{\mathcal{E}_\alpha}$
equals the $L_0^2(\pi)$ spectral radius $\sup_{m \ne 0} |\widehat{\upsilon}(m)|$ of the noisy
rotation (`rem:drift-noise`, `fourier.tex:317-318`). -/
theorem norm_torusNoiseOp_eq_markovSpectralRadius {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) (α : ℝ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) :
    ‖torusNoiseOp ha α hυ‖ =
      markovSpectralRadius (torusLinearNoiseKernel 1 ω hυ)
        (invariant_torusLinearNoiseKernel le_rfl ω hυ) := by
  rw [norm_torusNoiseOp, markovSpectralRadius_torusLinearNoiseKernel le_rfl ω hυ]

/-- `BddAbove` certificate for `torusKoopmanOp` with `sobolevExpandingWeight s` and `1 ≤ ℓ`. -/
theorem bddAbove_sobolevExpanding_koopman (s α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    BddAbove (Set.range fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦
      (sobolevExpandingWeight s m.1 / sobolevExpandingWeight s (ℓ • m.1)) ^ (α / 2)) := by
  refine ⟨(ℓ : ℝ) ^ (s * α), ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (sobolevExpandingWeight_ratio s hℓ m.2 α).le

/-- Exact Koopman norm for the noisy expanding map (`rem:drift-noise`, `fourier.tex:316`):
$\|U_F\|_{\mathcal{E}_\alpha} = \ell^{s \alpha}$. -/
theorem norm_torusKoopmanOp_sobolevExpanding {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus (Fin 1))
    {s : ℝ} (hs : 1 / 2 < s) (α : ℝ) :
    ‖torusKoopmanOp (isSymmetricFourierWeight_sobolevExpandingWeight hs) α hℓ ω
        (bddAbove_sobolevExpanding_koopman s α hℓ)‖ =
      (ℓ : ℝ) ^ (s * α) := by
  have : Nonempty {m : Fin 1 → ℤ // m ≠ 0} :=
    ⟨⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩⟩
  rw [norm_torusKoopmanOp]
  have heq : (fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦
      (sobolevExpandingWeight s m.1 / sobolevExpandingWeight s (ℓ • m.1)) ^ (α / 2)) =
      fun _ ↦ (ℓ : ℝ) ^ (s * α) := funext fun m ↦ sobolevExpandingWeight_ratio s hℓ m.2 α
  rw [heq, ciSup_const]

/-- Exact noise-operator norm for the wrapped Gaussian noisy expanding map (`rem:drift-noise`,
`fourier.tex:316`): $\|Q_\xi\|_{\mathcal{E}_\alpha} = e^{-2\pi^2 \eta^2}$. -/
theorem norm_torusNoiseOp_sobolevExpanding {η s : ℝ} (hη : 0 < η) (hs : 1 / 2 < s) (α : ℝ) :
    ‖torusNoiseOp (isSymmetricFourierWeight_sobolevExpandingWeight hs) α
        (isTorusProbDensity_wrappedGaussianTorusDensity hη)‖ =
      Real.exp (-2 * Real.pi ^ 2 * η ^ 2) := by
  rw [norm_torusNoiseOp_eq_markovSpectralRadius (isSymmetricFourierWeight_sobolevExpandingWeight hs)
      α 0 (isTorusProbDensity_wrappedGaussianTorusDensity hη),
    markovSpectralRadius_noisyExpanding le_rfl 0 hη]

/-- Sharpness of the drift--noise factorization bound (`rem:drift-noise`, `fourier.tex:316`):
for the wrapped Gaussian noisy expanding map on `sobolevExpandingWeight s`,
$\|P_\alpha\|_{\mathcal{E}_\alpha} =
  \|U_F\|_{\mathcal{E}_\alpha}\,\|Q_\xi\|_{\mathcal{E}_\alpha}$. -/
theorem norm_fourierPowerMarkovOp_noisyExpanding_eq_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus (Fin 1)) {η s α : ℝ} (hη : 0 < η) (hs : 1 / 2 < s) (hα0 : 0 ≤ α) :
    ‖fourierPowerMarkovOp (isSymmetricFourierWeight_sobolevExpandingWeight hs) hα0 hℓ ω
        (isTorusProbDensity_wrappedGaussianTorusDensity hη)
        (bddAbove_sobolevExpanding_contraction s α hℓ hη)‖ =
      ‖torusKoopmanOp (isSymmetricFourierWeight_sobolevExpandingWeight hs) α hℓ ω
          (bddAbove_sobolevExpanding_koopman s α hℓ)‖ *
        ‖torusNoiseOp (isSymmetricFourierWeight_sobolevExpandingWeight hs) α
          (isTorusProbDensity_wrappedGaussianTorusDensity hη)‖ := by
  rw [norm_fourierPowerMarkovOp, fourierScaleContraction_sobolevExpandingWeight s α hℓ hη,
    norm_torusKoopmanOp_sobolevExpanding hℓ ω hs α, norm_torusNoiseOp_sobolevExpanding hη hs α]

end DriftNoiseOperators

end Papers.arxiv_2610_13916
