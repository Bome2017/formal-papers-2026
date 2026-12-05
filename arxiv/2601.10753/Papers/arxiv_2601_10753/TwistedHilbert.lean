module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Chakraborty, Varinder Kumar, "Fredholm
   Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to Half-Integer Fourier Modes",
   arXiv:2601.10753, https://arxiv.org/abs/2601.10753. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

/-!
# The Twisted Hilbert Space $H_{1/2}$

This module formalizes Section 2 of Chakraborty and Kumar,
*Fredholm Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to Half-Integer Fourier
Modes* (`arXiv:2601.10753v1`):

- The ambient Hilbert space $H = L^2([0,1], dx)$ (`unitIntervalMeasure`, `L2UnitInterval`).
- The unitary twist multiplication operator $(Uf)(x) = e^{\pi i x} f(x)$ and its inverse
  $(Vf)(x) = e^{-\pi i x} f(x)$ (`twistOp`, `twistInvOp`, `twistEquiv`).
- The standard integer Fourier orthonormal basis $\varphi_k(x) = e^{2\pi i k x}$
  (`stdFourierMode`, `stdFourierBasis`) and the twisted half-integer modes
  $\psi_k = U\varphi_k$, $\psi_k(x) = e^{2\pi i (k + 1/2) x}$ (`twistedMode`).
- The closed span $H_{1/2} = \overline{\mathrm{span}}\{\psi_k : k \in \mathbb{Z}\}$, its
  trivial orthogonal complement $H_{1/2}^\perp = \{0\}$, its orthonormal basis $\{\psi_k\}$, and
  the unitary Fourier coefficient isomorphism $\mathcal{F}_{1/2} : H_{1/2} \to \ell^2(\mathbb{Z})$
  (`TwistedHilbertSpace`, `twistedHilbertBasis`, `twistedFourierMap`). Since Mathlib's inner
  product is conjugate-linear in the first argument, $\langle f, \psi_k \rangle =
  \int_0^1 f(x)\overline{\psi_k(x)}\,dx$ is written `⟪twistedMode k, (f : L2UnitInterval)⟫_ℂ`.

## Main declarations

- `Papers.arxiv_2601_10753.unitIntervalMeasure`: Lebesgue measure restricted to `[0, 1]`.
- `Papers.arxiv_2601_10753.L2UnitInterval`: $L^2([0,1], dx)$ as `Lp ℂ 2 unitIntervalMeasure`.
- `Papers.arxiv_2601_10753.twistOp`, `Papers.arxiv_2601_10753.twistInvOp`,
  `Papers.arxiv_2601_10753.twistEquiv`: unitary twist operator $U$ and its inverse $U^{-1}$.
- `Papers.arxiv_2601_10753.stdFourierMode`, `Papers.arxiv_2601_10753.stdFourierBasis`:
  standard integer Fourier orthonormal basis of $L^2([0,1], dx)$.
- `Papers.arxiv_2601_10753.twistedMode`: half-integer Fourier modes $\psi_k = U\varphi_k$.
- `Papers.arxiv_2601_10753.TwistedHilbertSpace`: closed span $H_{1/2} \le L^2([0,1], dx)$.
- `Papers.arxiv_2601_10753.twistedHilbertBasis`: orthonormal basis $\{\psi_k\}_{k \in \mathbb{Z}}$
  of $H_{1/2}$.
- `Papers.arxiv_2601_10753.twistedFourierMap`: unitary Fourier coefficient isomorphism
  $\mathcal{F}_{1/2} : H_{1/2} \simeq_{\mathrm{li}} \ell^2(\mathbb{Z}, \mathbb{C})$.

## Source correspondence

Corresponds to `Main.tex`:
- Definition 2.1: `unitIntervalMeasure`, `L2UnitInterval`, `twistOp`, `twistInvOp`.
- Proposition 2.2: `twistOp_apply_ae`, `twistOp_inner`,
  `twistInvOp_twistOp`, `twistOp_twistInvOp`, `twistEquiv`.
- Proposition 2.3: `twistedMode_def`,
  `twistedMode_apply_ae`.
- Definition 2.4: `TwistedHilbertSpace`.
- Proposition 2.5:
  `twistedHilbertSpace_orthogonal_eq_bot`, `eq_zero_of_inner_twistedMode_eq_zero`,
  `twistedHilbertSpace_eq_top`.
- Proposition 2.6: `orthonormal_twistedMode`, `twistedHilbertBasis`.
- Proposition 2.7: `twistedFourierMap`,
  `twistedFourierMap_apply`, `twistedFourierMap_norm_sq`, `twistedFourierMap_surjective`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2601_10753

public section

open Complex MeasureTheory Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. The Ambient Hilbert Space $L^2([0,1], dx)$ and Twist Operator $U$ -/

/-- Lebesgue measure restricted to the compact unit interval `[0, 1]`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

instance instIsFiniteMeasureUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := by
  unfold unitIntervalMeasure
  infer_instance

/-- The ambient complex Hilbert space $H = L^2([0,1], dx)$. -/
abbrev L2UnitInterval : Type :=
  Lp ℂ 2 unitIntervalMeasure

private lemma unitIntervalMeasure_eq_Ioc :
    unitIntervalMeasure = volume.restrict (Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private noncomputable def twistPhase (x : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * x)

private noncomputable def twistInvPhase (x : ℝ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * x)

private lemma norm_twistPhase (x : ℝ) : ‖twistPhase x‖ = 1 := by
  rw [twistPhase, norm_exp]
  have hre : (Real.pi * Complex.I * (x : ℂ)).re = 0 := by
    rw [show (Real.pi * Complex.I * (x : ℂ)) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simp
  rw [hre, Real.exp_zero]

private lemma norm_twistInvPhase (x : ℝ) : ‖twistInvPhase x‖ = 1 := by
  rw [twistInvPhase, norm_exp]
  have hre : (-Real.pi * Complex.I * (x : ℂ)).re = 0 := by
    rw [show (-Real.pi * Complex.I * (x : ℂ)) = ((-Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simp
  rw [hre, Real.exp_zero]

private lemma twistInvPhase_mul_twistPhase (x : ℝ) :
    twistInvPhase x * twistPhase x = 1 := by
  rw [twistInvPhase, twistPhase, ← Complex.exp_add]
  have h : -Real.pi * Complex.I * (x : ℂ) + Real.pi * Complex.I * (x : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

private lemma twistPhase_mul_twistInvPhase (x : ℝ) :
    twistPhase x * twistInvPhase x = 1 := by
  rw [mul_comm, twistInvPhase_mul_twistPhase]

private lemma memLp_twistMul (f : L2UnitInterval) :
    MemLp (fun x : ℝ ↦ twistPhase x * f x) 2 unitIntervalMeasure := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ twistPhase x * f x) unitIntervalMeasure := by
    refine Continuous.aestronglyMeasurable ?_ |>.mul (Lp.aestronglyMeasurable f)
    unfold twistPhase
    fun_prop
  refine (Lp.memLp f).mono hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_twistPhase, one_mul]

private lemma memLp_twistInvMul (f : L2UnitInterval) :
    MemLp (fun x : ℝ ↦ twistInvPhase x * f x) 2 unitIntervalMeasure := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ twistInvPhase x * f x) unitIntervalMeasure := by
    refine Continuous.aestronglyMeasurable ?_ |>.mul (Lp.aestronglyMeasurable f)
    unfold twistInvPhase
    fun_prop
  refine (Lp.memLp f).mono hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_twistInvPhase, one_mul]

private noncomputable def twistLinearMap : L2UnitInterval →ₗ[ℂ] L2UnitInterval where
  toFun f := (memLp_twistMul f).toLp _
  map_add' f g := by
    ext
    filter_upwards [(memLp_twistMul (f + g)).coeFn_toLp, (memLp_twistMul f).coeFn_toLp,
      (memLp_twistMul g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_twistMul f).toLp _) ((memLp_twistMul g).toLp _)]
      with x hfg hf hg hadd hadd'
    simp only [Pi.add_apply] at hadd hadd' ⊢
    rw [hfg, hadd', hf, hg, hadd, mul_add]
  map_smul' c f := by
    ext
    filter_upwards [(memLp_twistMul (c • f)).coeFn_toLp, (memLp_twistMul f).coeFn_toLp,
      Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_twistMul f).toLp _)]
      with x hcf hf hsmul hsmul'
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsmul hsmul' ⊢
    rw [hcf, hsmul', hf, hsmul]
    ring

private noncomputable def twistInvLinearMap : L2UnitInterval →ₗ[ℂ] L2UnitInterval where
  toFun f := (memLp_twistInvMul f).toLp _
  map_add' f g := by
    ext
    filter_upwards [(memLp_twistInvMul (f + g)).coeFn_toLp, (memLp_twistInvMul f).coeFn_toLp,
      (memLp_twistInvMul g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_twistInvMul f).toLp _) ((memLp_twistInvMul g).toLp _)]
      with x hfg hf hg hadd hadd'
    simp only [Pi.add_apply] at hadd hadd' ⊢
    rw [hfg, hadd', hf, hg, hadd, mul_add]
  map_smul' c f := by
    ext
    filter_upwards [(memLp_twistInvMul (c • f)).coeFn_toLp, (memLp_twistInvMul f).coeFn_toLp,
      Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_twistInvMul f).toLp _)]
      with x hcf hf hsmul hsmul'
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsmul hsmul' ⊢
    rw [hcf, hsmul', hf, hsmul]
    ring

private lemma norm_Lp_L2_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  have hr : ((∫⁻ x, ‖(f : α → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹).toReal ^ 2 =
      (∫⁻ x, ‖(f : α → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hint := integral_norm_eq_lintegral_eNorm ((Lp.aestronglyMeasurable f).norm.pow 2)
  simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] at hint
  rw [hr, hint]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _)]
  norm_cast

/-- The unitary twist operator $(Uf)(x) = e^{\pi i x} f(x)$ on $H = L^2([0,1], dx)$. -/
noncomputable def twistOp : L2UnitInterval →ₗᵢ[ℂ] L2UnitInterval where
  toLinearMap := twistLinearMap
  norm_map' f := by
    have hnorm : ‖twistLinearMap f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_Lp_L2_sq, norm_Lp_L2_sq]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_twistMul f).coeFn_toLp] with x hx
      change ‖(memLp_twistMul f).toLp _ x‖ ^ 2 = ‖f x‖ ^ 2
      rw [hx, norm_mul, norm_twistPhase, one_mul]
    nlinarith [norm_nonneg (twistLinearMap f), norm_nonneg f]

/-- Pointwise almost-everywhere action `(Uf)(x) = e^{π i x} f(x)` of `twistOp`. -/
theorem twistOp_apply_ae (f : L2UnitInterval) :
    (twistOp f : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun x ↦ Complex.exp (Real.pi * Complex.I * x) * f x :=
  (memLp_twistMul f).coeFn_toLp

/-- The inverse twist operator $(Vf)(x) = e^{-\pi i x} f(x)$ on $H = L^2([0,1], dx)$. -/
noncomputable def twistInvOp : L2UnitInterval →ₗᵢ[ℂ] L2UnitInterval where
  toLinearMap := twistInvLinearMap
  norm_map' f := by
    have hnorm : ‖twistInvLinearMap f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_Lp_L2_sq, norm_Lp_L2_sq]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_twistInvMul f).coeFn_toLp] with x hx
      change ‖(memLp_twistInvMul f).toLp _ x‖ ^ 2 = ‖f x‖ ^ 2
      rw [hx, norm_mul, norm_twistInvPhase, one_mul]
    nlinarith [norm_nonneg (twistInvLinearMap f), norm_nonneg f]

/-- Pointwise almost-everywhere action `(Vf)(x) = e^{-π i x} f(x)` of `twistInvOp`. -/
theorem twistInvOp_apply_ae (f : L2UnitInterval) :
    (twistInvOp f : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun x ↦ Complex.exp (-Real.pi * Complex.I * x) * f x :=
  (memLp_twistInvMul f).coeFn_toLp

/-- `twistOp` preserves the $L^2([0,1])$ inner product. -/
theorem twistOp_inner (f g : L2UnitInterval) :
    ⟪twistOp f, twistOp g⟫_ℂ = ⟪f, g⟫_ℂ :=
  twistOp.inner_map_map f g

/-- `twistInvOp` is a left inverse of `twistOp`. -/
@[simp]
theorem twistInvOp_twistOp (f : L2UnitInterval) :
    twistInvOp (twistOp f) = f := by
  ext
  filter_upwards [twistInvOp_apply_ae (twistOp f), twistOp_apply_ae f] with x h1 h2
  rw [h1, h2]
  change twistInvPhase x * (twistPhase x * f x) = f x
  rw [← mul_assoc, twistInvPhase_mul_twistPhase, one_mul]

/-- `twistInvOp` is a right inverse of `twistOp`. -/
@[simp]
theorem twistOp_twistInvOp (f : L2UnitInterval) :
    twistOp (twistInvOp f) = f := by
  ext
  filter_upwards [twistOp_apply_ae (twistInvOp f), twistInvOp_apply_ae f] with x h1 h2
  rw [h1, h2]
  change twistPhase x * (twistInvPhase x * f x) = f x
  rw [← mul_assoc, twistPhase_mul_twistInvPhase, one_mul]

/-- The twist operator $U$ as a unitary isomorphism on $L^2([0,1], dx)$. -/
@[expose] noncomputable def twistEquiv : L2UnitInterval ≃ₗᵢ[ℂ] L2UnitInterval where
  toLinearEquiv :=
    { toFun := twistOp
      invFun := twistInvOp
      left_inv := twistInvOp_twistOp
      right_inv := twistOp_twistInvOp
      map_add' := map_add twistOp
      map_smul' := map_smul twistOp }
  norm_map' := twistOp.norm_map

@[simp]
theorem twistEquiv_apply (f : L2UnitInterval) :
    twistEquiv f = twistOp f :=
  rfl

@[simp]
theorem twistEquiv_symm_apply (f : L2UnitInterval) :
    twistEquiv.symm f = twistInvOp f :=
  rfl

/-! ### 2. Standard Integer Fourier Orthonormal Basis and Half-Integer Modes -/

private lemma haarAddCircle_one_eq_volume :
    (AddCircle.haarAddCircle (T := 1) : Measure (AddCircle (1 : ℝ))) = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1), ENNReal.ofReal_one, one_smul]

private lemma memLp_stdModeFn (k : ℤ) :
    MemLp (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * x)) 2 unitIntervalMeasure := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * x)) unitIntervalMeasure :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine MemLp.of_bound hmeas 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_exp]
  have hre : (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
    rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  rw [hre, Real.exp_zero]

/-- The $k$-th standard Fourier mode $\varphi_k(x) = e^{2\pi i k x}$ in $L^2([0,1], dx)$. -/
noncomputable def stdFourierMode (k : ℤ) : L2UnitInterval :=
  (memLp_stdModeFn k).toLp _

/-- Almost-everywhere evaluation $\varphi_k(x) = e^{2\pi i k x}$ on $[0, 1]$. -/
theorem stdFourierMode_apply_ae (k : ℤ) :
    (stdFourierMode k : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * k * x) :=
  (memLp_stdModeFn k).coeFn_toLp

private noncomputable def liftToAddCircleLp (f : L2UnitInterval) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  have h1 : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    rw [zero_add, ← unitIntervalMeasure_eq_Ioc]
    exact Lp.memLp f
  have h2 : MemLp (AddCircle.liftIoc (1 : ℝ) 0 (f : ℝ → ℂ)) 2 AddCircle.haarAddCircle := by
    rw [haarAddCircle_one_eq_volume]
    exact h1.memLp_liftIoc
  h2.toLp _

private lemma liftToAddCircleLp_apply_ae (f : L2UnitInterval) :
    (liftToAddCircleLp f : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      AddCircle.liftIoc (1 : ℝ) 0 (f : ℝ → ℂ) := by
  have h1 : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    rw [zero_add, ← unitIntervalMeasure_eq_Ioc]
    exact Lp.memLp f
  have h2 : MemLp (AddCircle.liftIoc (1 : ℝ) 0 (f : ℝ → ℂ)) 2 AddCircle.haarAddCircle := by
    rw [haarAddCircle_one_eq_volume]
    exact h1.memLp_liftIoc
  exact h2.coeFn_toLp

private lemma liftToAddCircleLp_norm (f : L2UnitInterval) :
    ‖liftToAddCircleLp f‖ = ‖f‖ := by
  have hsq : ‖liftToAddCircleLp f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_Lp_L2_sq, norm_Lp_L2_sq]
    have hint1 : ∫ z : AddCircle (1 : ℝ),
        ‖(liftToAddCircleLp f : AddCircle (1 : ℝ) → ℂ) z‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∫ z : AddCircle (1 : ℝ),
          ‖AddCircle.liftIoc (1 : ℝ) 0 (f : ℝ → ℂ) z‖ ^ 2 ∂volume := by
      have hc : ∫ z : AddCircle (1 : ℝ),
          ‖(liftToAddCircleLp f : AddCircle (1 : ℝ) → ℂ) z‖ ^ 2 ∂AddCircle.haarAddCircle =
          ∫ z : AddCircle (1 : ℝ),
            ‖AddCircle.liftIoc (1 : ℝ) 0 (f : ℝ → ℂ) z‖ ^ 2 ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae ?_
        filter_upwards [liftToAddCircleLp_apply_ae f] with z hz
        rw [hz]
      rw [hc]
      exact congrArg (fun ν : Measure (AddCircle (1 : ℝ)) ↦
        ∫ z, ‖AddCircle.liftIoc (1 : ℝ) 0 (f : ℝ → ℂ) z‖ ^ 2 ∂ν) haarAddCircle_one_eq_volume
    have hint2 : ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂unitIntervalMeasure =
        ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂volume.restrict (Ioc (0 : ℝ) 1) :=
      congrArg (fun ν : Measure ℝ ↦ ∫ x, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂ν) unitIntervalMeasure_eq_Ioc
    have hcomp : ((fun x : ℂ ↦ ‖x‖ ^ 2) ∘ AddCircle.liftIoc (1 : ℝ) 0 (f : ℝ → ℂ)) =
        AddCircle.liftIoc (1 : ℝ) 0 ((fun x : ℂ ↦ ‖x‖ ^ 2) ∘ (f : ℝ → ℂ)) := rfl
    rw [hint1, hint2, ← Function.comp_def (f := (‖·‖ ^ 2)), hcomp,
      AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add,
      intervalIntegral.integral_of_le zero_le_one]
    rfl
  nlinarith [norm_nonneg (liftToAddCircleLp f), norm_nonneg f]

private lemma liftToAddCircleLp_stdFourierMode (k : ℤ) :
    liftToAddCircleLp (stdFourierMode k) = _root_.fourierLp (T := 1) 2 k := by
  ext
  have h1 := liftToAddCircleLp_apply_ae (stdFourierMode k)
  have h2 := _root_.coeFn_fourierLp (T := 1) 2 k
  have hmp_sub : MeasurePreserving (Subtype.val : Ioc (0 : ℝ) (0 + 1) → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (Ioc (0 : ℝ) (0 + 1))) :=
    measurePreserving_subtype_coe measurableSet_Ioc
  have hmp_eq : MeasurePreserving (AddCircle.equivIoc (1 : ℝ) 0)
      volume (Measure.comap Subtype.val volume) :=
    AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)
  have hmp : MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0 : AddCircle (1 : ℝ) → ℝ)
      AddCircle.haarAddCircle unitIntervalMeasure := by
    have h := hmp_sub.comp hmp_eq
    have hm1 : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle :=
      haarAddCircle_one_eq_volume.symm
    have hm2 : volume.restrict (Ioc (0 : ℝ) (0 + 1)) = unitIntervalMeasure := by
      rw [zero_add, ← unitIntervalMeasure_eq_Ioc]
    exact hm1 ▸ hm2 ▸ h
  have h3 := hmp.quasiMeasurePreserving.ae (stdFourierMode_apply_ae k)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  have hfz : _root_.fourier (T := 1) k z =
      cexp (2 * ↑π * I * ↑k * ↑↑((AddCircle.equivIoc (1 : ℝ) 0) z)) := by
    conv_lhs => rw [← AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ)) (y := z)]
    rw [_root_.fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [hz1, hz2]
  change (stdFourierMode k : ℝ → ℂ) ((Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) z) = _
  rw [hz3, Function.comp_apply, hfz]

private lemma liftToAddCircleLp_inner (f g : L2UnitInterval) :
    ⟪liftToAddCircleLp f, liftToAddCircleLp g⟫_ℂ = ⟪f, g⟫_ℂ := by
  simp only [L2.inner_def]
  let fg : ℝ → ℂ := fun x : ℝ ↦ ⟪(f : ℝ → ℂ) x, (g : ℝ → ℂ) x⟫_ℂ
  have hint1 : ∫ z : AddCircle (1 : ℝ),
      ⟪(liftToAddCircleLp f : AddCircle (1 : ℝ) → ℂ) z,
        (liftToAddCircleLp g : AddCircle (1 : ℝ) → ℂ) z⟫_ℂ ∂AddCircle.haarAddCircle =
      ∫ z : AddCircle (1 : ℝ), AddCircle.liftIoc (1 : ℝ) 0 fg z ∂volume := by
    have hc : ∫ z : AddCircle (1 : ℝ),
        ⟪(liftToAddCircleLp f : AddCircle (1 : ℝ) → ℂ) z,
          (liftToAddCircleLp g : AddCircle (1 : ℝ) → ℂ) z⟫_ℂ ∂AddCircle.haarAddCircle =
        ∫ z : AddCircle (1 : ℝ),
          AddCircle.liftIoc (1 : ℝ) 0 fg z ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [liftToAddCircleLp_apply_ae f, liftToAddCircleLp_apply_ae g] with z hfz hgz
      rw [hfz, hgz]
      rfl
    rw [hc]
    exact congrArg (fun ν : Measure (AddCircle (1 : ℝ)) ↦
      ∫ z, AddCircle.liftIoc (1 : ℝ) 0 fg z ∂ν) haarAddCircle_one_eq_volume
  have hint2 : ∫ x : ℝ, fg x ∂unitIntervalMeasure =
      ∫ x : ℝ, fg x ∂volume.restrict (Ioc (0 : ℝ) 1) :=
    congrArg (fun ν : Measure ℝ ↦ ∫ x, fg x ∂ν) unitIntervalMeasure_eq_Ioc
  change ∫ z : AddCircle (1 : ℝ),
      ⟪(liftToAddCircleLp f : AddCircle (1 : ℝ) → ℂ) z,
        (liftToAddCircleLp g : AddCircle (1 : ℝ) → ℂ) z⟫_ℂ ∂AddCircle.haarAddCircle =
    ∫ x : ℝ, fg x ∂unitIntervalMeasure
  rw [hint1, hint2, AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add,
    intervalIntegral.integral_of_le zero_le_one]

/-- The standard integer Fourier orthonormal basis $\{\varphi_k\}_{k \in \mathbb{Z}}$
of $L^2([0,1], dx)$. -/
noncomputable def stdFourierBasis : HilbertBasis ℤ ℂ L2UnitInterval :=
  HilbertBasis.mk
    (v := stdFourierMode)
    (by
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      rw [orthonormal_iff_ite]
      intro j k
      rw [← liftToAddCircleLp_inner, liftToAddCircleLp_stdFourierMode,
        liftToAddCircleLp_stdFourierMode]
      exact orthonormal_iff_ite.mp (_root_.orthonormal_fourier (T := 1)) j k)
    (by
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      rw [top_le_iff]
      ext f
      simp only [Submodule.mem_top, iff_true]
      have horth : (Submodule.span ℂ (Set.range stdFourierMode)).topologicalClosureᗮ = ⊥ := by
        rw [eq_bot_iff]
        intro g hg
        rw [Submodule.mem_bot]
        have hcoeff : ∀ k : ℤ, (_root_.fourierBasis (T := 1)).repr (liftToAddCircleLp g) k = 0 := by
          intro k
          rw [HilbertBasis.repr_apply_apply, _root_.coe_fourierBasis,
            ← liftToAddCircleLp_stdFourierMode, liftToAddCircleLp_inner]
          rw [Submodule.mem_orthogonal] at hg
          exact hg (stdFourierMode k) (Submodule.le_topologicalClosure _ (subset_span ⟨k, rfl⟩))
        have hlift0 : liftToAddCircleLp g = 0 :=
          (_root_.fourierBasis (T := 1)).repr.injective (by ext k; simp [hcoeff k])
        have hnorm0 : ‖g‖ = 0 := by
          rw [← liftToAddCircleLp_norm, hlift0, norm_zero]
        exact norm_eq_zero.mp hnorm0
      let S := (Submodule.span ℂ (Set.range stdFourierMode)).topologicalClosure
      have hcl : IsClosed (S : Set L2UnitInterval) := Submodule.isClosed_topologicalClosure _
      have : CompleteSpace S := hcl.completeSpace_coe
      have hsub : f ∈ S := by
        rw [← Submodule.orthogonal_orthogonal S, horth, Submodule.bot_orthogonal_eq_top]
        exact Submodule.mem_top
      exact hsub)

@[simp]
theorem stdFourierBasis_apply (k : ℤ) :
    stdFourierBasis k = stdFourierMode k := by
  simp [stdFourierBasis]

/-- The twisted half-integer Fourier mode $\psi_k := U\varphi_k$ in $L^2([0,1], dx)$. -/
@[expose] noncomputable def twistedMode (k : ℤ) : L2UnitInterval :=
  twistOp (stdFourierMode k)

theorem twistedMode_def (k : ℤ) :
    twistedMode k = twistOp (stdFourierMode k) :=
  rfl

/-- Almost-everywhere evaluation $\psi_k(x) = e^{2\pi i (k + 1/2) x}$ on $[0, 1]$. -/
theorem twistedMode_apply_ae (k : ℤ) :
    (twistedMode k : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * x) := by
  filter_upwards [twistOp_apply_ae (stdFourierMode k), stdFourierMode_apply_ae k] with x hU hφ
  rw [twistedMode_def, hU, hφ, ← Complex.exp_add]
  congr 1
  ring

/-! ### 3. Closed Span $H_{1/2}$, Orthogonal Complement, Orthonormal Basis, and Fourier Map -/

/-- The twisted Hilbert space $H_{1/2} := \overline{\mathrm{span}}\{\psi_k : k \in \mathbb{Z}\}
\le L^2([0,1], dx)$. -/
noncomputable def TwistedHilbertSpace : Submodule ℂ L2UnitInterval :=
  (Submodule.span ℂ (Set.range twistedMode)).topologicalClosure

/-- The family $\{\psi_k\}_{k \in \mathbb{Z}}$ is orthonormal in $L^2([0,1], dx)$. -/
theorem orthonormal_twistedMode :
    Orthonormal ℂ twistedMode := by
  have h : twistedMode = fun k ↦ twistEquiv (stdFourierBasis k) := by
    ext k
    simp [twistedMode]
  rw [h]
  exact stdFourierBasis.orthonormal.comp_linearIsometry twistEquiv.toLinearIsometry

/-- Every twisted mode $\psi_k$ belongs to $H_{1/2}$. -/
theorem twistedMode_mem (k : ℤ) :
    twistedMode k ∈ TwistedHilbertSpace :=
  Submodule.le_topologicalClosure _ (subset_span ⟨k, rfl⟩)

/-- The twisted modes $\{\psi_k\}_{k \in \mathbb{Z}}$ span a dense subspace of $L^2([0,1], dx)$,
so $H_{1/2} = \top$. -/
theorem twistedHilbertSpace_eq_top :
    TwistedHilbertSpace = ⊤ := by
  have hrange : Set.range twistedMode =
      twistEquiv.toLinearMap '' Set.range stdFourierBasis := by
    ext f
    simp [twistedMode]
  rw [TwistedHilbertSpace, hrange, ← Submodule.map_span]
  have htop : (Submodule.span ℂ (Set.range stdFourierBasis)).topologicalClosure = ⊤ :=
    stdFourierBasis.dense_span
  have hcl : closure (Submodule.span ℂ (Set.range stdFourierBasis) : Set L2UnitInterval) =
      Set.univ := by
    rw [← Submodule.topologicalClosure_coe, htop]
    rfl
  ext x
  simp only [Submodule.mem_top, iff_true]
  change x ∈ closure (twistEquiv.toHomeomorph ''
    (Submodule.span ℂ (Set.range stdFourierBasis) : Set L2UnitInterval))
  rw [← twistEquiv.toHomeomorph.image_closure, hcl, Set.image_univ]
  exact ⟨twistEquiv.symm x, twistEquiv.apply_symm_apply x⟩

/-- The orthogonal complement of $H_{1/2}$ in $L^2([0,1], dx)$ is trivial (`⊥`). -/
theorem twistedHilbertSpace_orthogonal_eq_bot :
    TwistedHilbertSpaceᗮ = ⊥ := by
  rw [twistedHilbertSpace_eq_top, Submodule.top_orthogonal_eq_bot]

/-- If $f \in L^2([0,1], dx)$ is orthogonal to every twisted mode $\psi_k$, then $f = 0$. -/
theorem eq_zero_of_inner_twistedMode_eq_zero {f : L2UnitInterval}
    (hf : ∀ k : ℤ, ⟪f, twistedMode k⟫_ℂ = 0) :
    f = 0 := by
  have hmem : f ∈ TwistedHilbertSpaceᗮ := by
    rw [Submodule.mem_orthogonal]
    have hle : TwistedHilbertSpace ≤
        { carrier := { u : L2UnitInterval | ⟪u, f⟫_ℂ = 0 }
          add_mem' := fun {u v} hu hv ↦ by
            change ⟪u + v, f⟫_ℂ = 0
            rw [inner_add_left, hu, hv, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c {u} hu ↦ by
            change ⟪c • u, f⟫_ℂ = 0
            rw [inner_smul_left, hu, mul_zero] } := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact inner_eq_zero_symm.mp (hf k)
    intro u hu
    exact hle hu
  rw [twistedHilbertSpace_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  exact hmem

/-- The twisted mode $\psi_k$ viewed as an element of the closed subspace $H_{1/2}$. -/
@[expose] noncomputable def twistedBasisVec (k : ℤ) : TwistedHilbertSpace :=
  ⟨twistedMode k, twistedMode_mem k⟩

/-- The family $\{\psi_k\}_{k \in \mathbb{Z}}$ as an orthonormal basis of $H_{1/2}$. -/
noncomputable def twistedHilbertBasis : HilbertBasis ℤ ℂ TwistedHilbertSpace :=
  have hcl : IsClosed (TwistedHilbertSpace : Set L2UnitInterval) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace TwistedHilbertSpace := hcl.completeSpace_coe
  HilbertBasis.mk
    (v := twistedBasisVec)
    (by
      rw [orthonormal_iff_ite]
      intro j k
      change ⟪twistedMode j, twistedMode k⟫_ℂ = if j = k then 1 else 0
      exact orthonormal_iff_ite.mp orthonormal_twistedMode j k)
    (by
      rw [top_le_iff]
      ext ⟨f, hf⟩
      simp only [Submodule.mem_top, iff_true]
      have hspan : Submodule.span ℂ (Set.range twistedBasisVec) =
          (Submodule.span ℂ (Set.range twistedMode)).comap TwistedHilbertSpace.subtype := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact Submodule.subset_span ⟨k, rfl⟩
        · rintro ⟨x, hx⟩ hmem
          change x ∈ Submodule.span ℂ (Set.range twistedMode) at hmem
          induction hmem using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨k, rfl⟩
            exact Submodule.subset_span ⟨k, rfl⟩
          | zero => exact Submodule.zero_mem _
          | add y z hy hz ihy ihz =>
            have hy' : y ∈ TwistedHilbertSpace := Submodule.le_topologicalClosure _ hy
            have hz' : z ∈ TwistedHilbertSpace := Submodule.le_topologicalClosure _ hz
            exact Submodule.add_mem _ (ihy hy') (ihz hz')
          | smul c y hy ihy =>
            have hy' : y ∈ TwistedHilbertSpace := Submodule.le_topologicalClosure _ hy
            exact Submodule.smul_mem _ c (ihy hy')
      rw [hspan]
      have hcont : Continuous TwistedHilbertSpace.subtype := continuous_subtype_val
      have hpre : (TwistedHilbertSpace.subtype ⁻¹'
          (Submodule.span ℂ (Set.range twistedMode) : Set L2UnitInterval)) ⊆
          ((Submodule.span ℂ (Set.range twistedMode)).comap
            TwistedHilbertSpace.subtype).topologicalClosure :=
        fun x hx ↦ Submodule.le_topologicalClosure _ hx
      have hclosed : IsClosed (((Submodule.span ℂ (Set.range twistedMode)).comap
          TwistedHilbertSpace.subtype).topologicalClosure : Set TwistedHilbertSpace) :=
        Submodule.isClosed_topologicalClosure _
      have hclosure_pre : closure (TwistedHilbertSpace.subtype ⁻¹'
          (Submodule.span ℂ (Set.range twistedMode) : Set L2UnitInterval)) ⊆
          ((Submodule.span ℂ (Set.range twistedMode)).comap
            TwistedHilbertSpace.subtype).topologicalClosure :=
        hclosed.closure_subset_iff.mpr hpre
      apply hclosure_pre
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_induced] at hU
      rcases hU with ⟨V, hV, hVU⟩
      have hfcl : f ∈ closure (Submodule.span ℂ (Set.range twistedMode) : Set L2UnitInterval) := hf
      rw [mem_closure_iff_nhds] at hfcl
      rcases hfcl V hV with ⟨y, hyV, hyspan⟩
      have hyH : y ∈ TwistedHilbertSpace := Submodule.le_topologicalClosure _ hyspan
      exact ⟨⟨y, hyH⟩, hVU hyV, hyspan⟩)

@[simp]
theorem twistedHilbertBasis_apply (k : ℤ) :
    (twistedHilbertBasis k : L2UnitInterval) = twistedMode k := by
  simp [twistedHilbertBasis, twistedBasisVec]

/-- The unitary twisted Fourier coefficient isomorphism
$\mathcal{F}_{1/2} : H_{1/2} \simeq_{\mathrm{li}} \ell^2(\mathbb{Z}, \mathbb{C})$, sending $f$ to
the sequence $(\int_0^1 f(x)\overline{\psi_k(x)}\,dx)_{k \in \mathbb{Z}}$. -/
noncomputable def twistedFourierMap : TwistedHilbertSpace ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  twistedHilbertBasis.repr

/-- The $k$-th twisted Fourier coefficient is $\langle \psi_k, f \rangle_{L^2} =
\int_0^1 f(x)\overline{\psi_k(x)}\,dx$. -/
@[simp]
theorem twistedFourierMap_apply (f : TwistedHilbertSpace) (k : ℤ) :
    twistedFourierMap f k = ⟪twistedMode k, (f : L2UnitInterval)⟫_ℂ := by
  rw [twistedFourierMap, HilbertBasis.repr_apply_apply]
  change ⟪twistedHilbertBasis k, f⟫_ℂ = ⟪twistedMode k, (f : L2UnitInterval)⟫_ℂ
  rw [Submodule.coe_inner, twistedHilbertBasis_apply]

/-- Parseval's identity for $\mathcal{F}_{1/2}$: $\|f\|_{L^2}^2 =
\sum_{k \in \mathbb{Z}} |\langle \psi_k, f \rangle|^2$. -/
theorem twistedFourierMap_norm_sq (f : TwistedHilbertSpace) :
    ‖(f : L2UnitInterval)‖ ^ 2 = ∑' k : ℤ, ‖twistedFourierMap f k‖ ^ 2 := by
  have h1 : ‖twistedFourierMap f‖ ^ 2 = ‖f‖ ^ 2 := twistedFourierMap.norm_map f ▸ rfl
  have h2 : HasSum (fun k : ℤ ↦ ‖twistedFourierMap f k‖ ^ 2) (‖twistedFourierMap f‖ ^ 2) := by
    have hpos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm hpos (twistedFourierMap f)
  calc ‖(f : L2UnitInterval)‖ ^ 2 = ‖f‖ ^ 2 := rfl
    _ = ‖twistedFourierMap f‖ ^ 2 := h1.symm
    _ = ∑' k : ℤ, ‖twistedFourierMap f k‖ ^ 2 := h2.tsum_eq.symm

/-- Surjectivity of $\mathcal{F}_{1/2} : H_{1/2} \to \ell^2(\mathbb{Z})$. -/
theorem twistedFourierMap_surjective :
    Function.Surjective twistedFourierMap :=
  twistedFourierMap.surjective

/-- Reconstruction formula $\mathcal{F}_{1/2}^{-1}(a) = \sum_{k \in \mathbb{Z}} a_k \psi_k$
in $H_{1/2}$. -/
theorem twistedFourierMap_symm_hasSum (a : lp (fun _ : ℤ ↦ ℂ) 2) :
    HasSum (fun k : ℤ ↦ a k • twistedHilbertBasis k) (twistedFourierMap.symm a) := by
  simpa [twistedFourierMap] using twistedHilbertBasis.hasSum_repr (twistedFourierMap.symm a)

end

end Papers.arxiv_2601_10753
