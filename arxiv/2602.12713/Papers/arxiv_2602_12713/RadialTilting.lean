module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Letac, Mauro Piccioni, Jacek
   Wesołowski, "GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property",
   arXiv:2602.12713, https://arxiv.org/abs/2602.12713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12713.Defs
public import Papers.arxiv_2602_12713.JacobianAndDirect

import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2602_12713.UnivariateGIG
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv

/-!
# Radial Exponential Tilting and Log-Density Decomposition on the Symmetric Cone

This module formalizes Section 2.2 (`\eqref{finite}`–`\eqref{hy}`, lines 311–374) of Letac,
Piccioni, and Wesołowski (`arXiv:2602.12713`), proved under standard Lean axioms:

1. **Ray Fubini / polar integrability (`integrableOn_ray_direct_ae`, `integrableOn_ray_inv_ae`,
   `integrableOn_ray_inv_mul_det_ae`, `\eqref{finite}`)**: scaling congruence
   `v ↦ ξ • v` on `posDefCone r` has Jacobian determinant `ξ ^ ((r * (r + 1) : ℝ) / 2)`, so
   Fubini's theorem yields ray-wise integrability against univariate GIG weights for almost every
   `w ∈ posDefCone r` with respect to `TauCeti.symmetricLebesgue r`.
2. **Univariate exponential tilting (`ae_exists_radial_gig_params`, `\eqref{efs}`–`\eqref{hy}`)**:
   adding the log-densities of a fixed univariate GIG quadruple with parameters
   `(λ' = 0, γ₁ = 1, γ₂ = 1)` turns the radial sections `h_W^{(w)}` into integrable univariate
   `C^2` solutions of `\eqref{HYPSTR}` for almost every `w ∈ posDefCone r`, yielding GIG
   representations `\eqref{hu}`–`\eqref{hy}` for almost every `w ∈ posDefCone r`.
3. **Smooth extension (`radial_gig_log_density_decomposition`, line 373)**: solving the invertible
   `4 × 4` linear system at `τ ∈ {1, 2, 3, 4}` expresses the coefficient functions
   `a, b, l, cU, cV, cX, cY` as `ContDiffOn ℝ 2` combinations of the radial sections on
   `posDefCone r`, extending `\eqref{hu}`–`\eqref{hy}` from almost everywhere to all
   `w ∈ posDefCone r` by openness and strict positivity of `TauCeti.symmetricLebesgue r` on open
   sets.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

namespace Papers.arxiv_2602_12713

/-! ### Part 1: Ray Fubini and Polar Integrability (`\eqref{finite}`) -/

section RayIntegrability

private def scalarCongruenceGL (r : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    Matrix.GeneralLinearGroup (Fin r) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Real.sqrt ξ • (1 : Matrix (Fin r) (Fin r) ℝ))
    (by
      rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      exact pow_ne_zero r (Real.sqrt_pos.mpr hξ).ne')

private lemma coe_scalarCongruenceGL (r : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    (scalarCongruenceGL r hξ : Matrix (Fin r) (Fin r) ℝ) =
      Real.sqrt ξ • (1 : Matrix (Fin r) (Fin r) ℝ) :=
  rfl

private lemma symmetricCongruence_scalarCongruenceGL {r : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (v : SymMat r) :
    Matrix.GeneralLinearGroup.symmetricCongruence (scalarCongruenceGL r hξ) v = ξ • v := by
  apply Subtype.ext
  rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply, Submodule.coe_smul_of_tower,
    coe_scalarCongruenceGL, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc,
    Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hξ.le]

private lemma abs_det_scalarCongruenceGL_pow (r : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    |(scalarCongruenceGL r hξ : Matrix (Fin r) (Fin r) ℝ).det| ^ (r + 1) =
      ξ ^ ((r * (r + 1) : ℝ) / 2) := by
  rw [coe_scalarCongruenceGL, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    abs_of_pos (pow_pos (Real.sqrt_pos.mpr hξ) r), ← pow_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (ξ ^ ((1 : ℝ) / 2)) (r * (r + 1)), ← Real.rpow_mul hξ.le]
  congr 1
  push_cast
  ring

private lemma lintegral_gigWeight_Ioi_lt_top {p q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    ∫⁻ ξ : ℝ in Ioi 0, ENNReal.ofReal (ξ ^ (p - 1) * Real.exp (-q * ξ - s / ξ)) < ⊤ := by
  have hk := ProbabilityTheory.integrableOn_gigKernel_Ioi p (by positivity : 0 < 2 * q)
    (by positivity : 0 < 2 * s)
  have hcongr :
      ∫⁻ ξ : ℝ in Ioi 0, ENNReal.ofReal (ξ ^ (p - 1) * Real.exp (-q * ξ - s / ξ)) =
      ∫⁻ ξ : ℝ in Ioi 0, ‖ProbabilityTheory.gigKernel p (2 * q) (2 * s) ξ‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    rw [ProbabilityTheory.gigKernel_of_pos p (2 * q) (2 * s) hξ,
      Real.eNorm_eq_ofReal (by positivity)]
    congr 2
    ring
  rw [hcongr]
  exact hk.2

/-- Direct ray Fubini integrability: if `f` is measurable, nonnegative on `posDefCone r`, and
integrable on `posDefCone r` with respect to `TauCeti.symmetricLebesgue r`, then for any `p : ℝ`,
`q > 0`, and `s > 0`, the radial slice
`ξ ↦ ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) * Real.exp (-q * ξ - s / ξ) * f (ξ • v)` is
integrable on `(0, ∞)` for almost every `v ∈ posDefCone r`. -/
theorem integrableOn_ray_direct_ae {r : ℕ} {f : SymMat r → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x ∈ posDefCone r, 0 ≤ f x)
    (hf_int : IntegrableOn f (posDefCone r) (TauCeti.symmetricLebesgue r))
    {p q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    ∀ᵐ v ∂((TauCeti.symmetricLebesgue r).restrict (posDefCone r)),
      IntegrableOn
        (fun ξ : ℝ ↦
          ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) * Real.exp (-q * ξ - s / ξ) * f (ξ • v))
        (Ioi 0) := by
  set Λ := TauCeti.symmetricLebesgue r
  set C := posDefCone r
  have hC_meas : MeasurableSet C := TauCeti.measurableSet_posDefMatrix r
  let g : ℝ × SymMat r → ℝ := fun z ↦
    z.1 ^ (p + (r * (r + 1) : ℝ) / 2 - 1) * Real.exp (-q * z.1 - s / z.1) * f (z.1 • z.2)
  have hg_meas : Measurable g := by
    have h1 : Measurable fun z : ℝ × SymMat r ↦ z.1 ^ (p + (r * (r + 1) : ℝ) / 2 - 1) :=
      measurable_fst.pow_const _
    have h2 : Measurable fun z : ℝ × SymMat r ↦ Real.exp (-q * z.1 - s / z.1) :=
      ((measurable_const.mul measurable_fst).sub (measurable_const.div measurable_fst)).exp
    have h3 : Measurable fun z : ℝ × SymMat r ↦ f (z.1 • z.2) :=
      hf_meas.comp (continuous_fst.smul continuous_snd).measurable
    exact (h1.mul h2).mul h3
  have hprod_lt_top :
      ∫⁻ v in C, ∫⁻ ξ in Ioi 0, ENNReal.ofReal (g (ξ, v)) ∂volume ∂Λ < ⊤ := by
    rw [← setLIntegral_prod_symm (fun z ↦ ENNReal.ofReal (g z))
        hg_meas.ennreal_ofReal.aemeasurable,
      setLIntegral_prod (fun z ↦ ENNReal.ofReal (g z)) hg_meas.ennreal_ofReal.aemeasurable]
    have hinner :
        ∀ ξ ∈ Ioi (0 : ℝ),
          ∫⁻ v in C, ENNReal.ofReal (g (ξ, v)) ∂Λ =
            ENNReal.ofReal (ξ ^ (p - 1) * Real.exp (-q * ξ - s / ξ)) *
              ∫⁻ w in C, ENNReal.ofReal (f w) ∂Λ := by
      intro ξ (hξ : 0 < ξ)
      have hscale :
          ∫⁻ v in C,
              ENNReal.ofReal
                (f (Matrix.GeneralLinearGroup.symmetricCongruence (scalarCongruenceGL r hξ) v))
              ∂Λ =
            (ENNReal.ofReal
              |(scalarCongruenceGL r hξ : Matrix (Fin r) (Fin r) ℝ).det| ^ (r + 1))⁻¹ *
              ∫⁻ w in C, ENNReal.ofReal (f w) ∂Λ :=
        Matrix.GeneralLinearGroup.lintegral_posDef_symmetricCongruence (scalarCongruenceGL r hξ)
          (fun w : SymMat r ↦ ENNReal.ofReal (f w))
      simp_rw [symmetricCongruence_scalarCongruenceGL hξ] at hscale
      have hscale' :
          ∫⁻ v in C, ENNReal.ofReal (f (ξ • v)) ∂Λ =
            (ENNReal.ofReal (ξ ^ ((r * (r + 1) : ℝ) / 2)))⁻¹ *
              ∫⁻ w in C, ENNReal.ofReal (f w) ∂Λ := by
        convert hscale using 3
        rw [← ENNReal.ofReal_pow (abs_nonneg _)]
        exact congrArg ENNReal.ofReal (abs_det_scalarCongruenceGL_pow r hξ).symm
      have hpow_pos : 0 < ξ ^ ((r * (r + 1) : ℝ) / 2) := Real.rpow_pos_of_pos hξ _
      have hw_nonneg : 0 ≤ ξ ^ (p - 1) * Real.exp (-q * ξ - s / ξ) := by positivity
      have hslice_meas : Measurable fun v : SymMat r ↦ ENNReal.ofReal (f (ξ • v)) :=
        (hf_meas.comp (measurable_const_smul ξ)).ennreal_ofReal
      calc
        ∫⁻ v in C, ENNReal.ofReal (g (ξ, v)) ∂Λ
            = ∫⁻ v in C,
                ENNReal.ofReal ((ξ ^ (p - 1) * Real.exp (-q * ξ - s / ξ)) *
                  ξ ^ ((r * (r + 1) : ℝ) / 2)) *
                  ENNReal.ofReal (f (ξ • v)) ∂Λ := by
              refine setLIntegral_congr_fun hC_meas fun v _ ↦ ?_
              dsimp only [g]
              rw [← ENNReal.ofReal_mul (mul_nonneg hw_nonneg hpow_pos.le)]
              congr 1
              have hexp :
                  ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) =
                    ξ ^ (p - 1) * ξ ^ ((r * (r + 1) : ℝ) / 2) := by
                rw [← Real.rpow_add hξ]
                congr 1
                ring
              rw [hexp]
              ring
        _ = ENNReal.ofReal ((ξ ^ (p - 1) * Real.exp (-q * ξ - s / ξ)) *
              ξ ^ ((r * (r + 1) : ℝ) / 2)) *
              ∫⁻ v in C, ENNReal.ofReal (f (ξ • v)) ∂Λ :=
              lintegral_const_mul _ hslice_meas
        _ = ENNReal.ofReal (ξ ^ (p - 1) * Real.exp (-q * ξ - s / ξ)) *
              (ENNReal.ofReal (ξ ^ ((r * (r + 1) : ℝ) / 2)) *
                ((ENNReal.ofReal (ξ ^ ((r * (r + 1) : ℝ) / 2)))⁻¹ *
                  ∫⁻ w in C, ENNReal.ofReal (f w) ∂Λ)) := by
              rw [ENNReal.ofReal_mul hw_nonneg, hscale', mul_assoc]
        _ = ENNReal.ofReal (ξ ^ (p - 1) * Real.exp (-q * ξ - s / ξ)) *
              ∫⁻ w in C, ENNReal.ofReal (f w) ∂Λ := by
              rw [← mul_assoc (ENNReal.ofReal (ξ ^ ((r * (r + 1) : ℝ) / 2))),
                ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpow_pos).ne'
                  ENNReal.ofReal_ne_top,
                one_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_mul_const _ (by fun_prop)]
    have hf_lt_top : ∫⁻ w in C, ENNReal.ofReal (f w) ∂Λ < ⊤ := by
      have hcongr :
          ∫⁻ w in C, ENNReal.ofReal (f w) ∂Λ = ∫⁻ w in C, ‖f w‖ₑ ∂Λ :=
        setLIntegral_congr_fun hC_meas fun w hw ↦ (Real.eNorm_eq_ofReal (hf_nonneg w hw)).symm
      rw [hcongr]
      exact hf_int.2
    exact ENNReal.mul_lt_top (lintegral_gigWeight_Ioi_lt_top hq hs) hf_lt_top
  have houter_meas :
      Measurable fun v : SymMat r ↦ ∫⁻ ξ in Ioi 0, ENNReal.ofReal (g (ξ, v)) ∂volume :=
    ((hg_meas.comp measurable_swap).ennreal_ofReal).lintegral_prod_right'
  filter_upwards [ae_lt_top houter_meas hprod_lt_top.ne, ae_restrict_mem hC_meas] with v hv hvC
  refine ⟨(hg_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
  change ∫⁻ ξ in Ioi 0, ‖g (ξ, v)‖ₑ ∂volume < ⊤
  have hcongr :
      ∫⁻ ξ in Ioi 0, ‖g (ξ, v)‖ₑ ∂volume =
        ∫⁻ ξ in Ioi 0, ENNReal.ofReal (g (ξ, v)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    have hξv : ξ • v ∈ C := mem_posDefCone_iff.mpr ((mem_posDefCone_iff.mp hvC).smul hξ)
    have hgnn : 0 ≤ g (ξ, v) := mul_nonneg (by positivity) (hf_nonneg _ hξv)
    exact Real.eNorm_eq_ofReal hgnn
  rw [hcongr]
  exact hv

private lemma integrableOn_comp_symmetricInv_mul_det_rpow {r : ℕ} {f : SymMat r → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x ∈ posDefCone r, 0 ≤ f x)
    (hf_int : IntegrableOn f (posDefCone r) (TauCeti.symmetricLebesgue r)) :
    IntegrableOn
      (fun w : SymMat r ↦
        f (TauCeti.symmetricInv w) * (w : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)))
      (posDefCone r) (TauCeti.symmetricLebesgue r) := by
  set Λ := TauCeti.symmetricLebesgue r
  set C := posDefCone r
  have hC_meas : MeasurableSet C := TauCeti.measurableSet_posDefMatrix r
  let h : SymMat r → ℝ := fun w ↦
    f (TauCeti.symmetricInv w) * (w : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1))
  have hh_meas : Measurable h :=
    (hf_meas.comp TauCeti.measurable_symmetricInv).mul
      ((continuous_subtype_val.matrix_det.measurable).pow_const _)
  refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
  change ∫⁻ w in C, ‖h w‖ₑ ∂Λ < ⊤
  have hmap := TauCeti.map_symmetricInv_symmetricLebesgue r
  have hcongr1 :
      ∫⁻ w in C, ‖h w‖ₑ ∂Λ =
        ∫⁻ w in C,
          ((fun x : SymMat r ↦
              ENNReal.ofReal ((x : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)))) *
            (fun x : SymMat r ↦ ENNReal.ofReal ((f ∘ TauCeti.symmetricInv) x))) w ∂Λ := by
    refine setLIntegral_congr_fun hC_meas fun w hw ↦ ?_
    have hwinv : TauCeti.symmetricInv w ∈ C := by
      rw [mem_posDefCone_iff, TauCeti.coe_symmetricInv]
      exact (mem_posDefCone_iff.mp hw).inv
    have hdet_pos : 0 < (w : Matrix (Fin r) (Fin r) ℝ).det := (mem_posDefCone_iff.mp hw).det_pos
    have hpow_nn : 0 ≤ (w : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)) :=
      Real.rpow_nonneg hdet_pos.le _
    have hf_nn : 0 ≤ f (TauCeti.symmetricInv w) := hf_nonneg _ hwinv
    rw [Real.eNorm_eq_ofReal (mul_nonneg hf_nn hpow_nn), mul_comm, ENNReal.ofReal_mul hpow_nn]
    rfl
  rw [hcongr1,
    ← lintegral_withDensity_eq_lintegral_mul (Λ.restrict C)
      ((continuous_subtype_val.matrix_det.measurable.pow_const _).ennreal_ofReal)
      (hf_meas.comp TauCeti.measurable_symmetricInv).ennreal_ofReal]
  change
    ∫⁻ a, ENNReal.ofReal ((f ∘ TauCeti.symmetricInv) a)
      ∂(((TauCeti.symmetricLebesgue r).restrict
          {A : SymMat r | (A : Matrix (Fin r) (Fin r) ℝ).PosDef}).withDensity
        fun B ↦ ENNReal.ofReal ((B : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)))) < ⊤
  rw [← hmap,
    lintegral_map (hf_meas.comp TauCeti.measurable_symmetricInv).ennreal_ofReal
      TauCeti.measurable_symmetricInv]
  change
    ∫⁻ u in C, ENNReal.ofReal (f (TauCeti.symmetricInv (TauCeti.symmetricInv u))) ∂Λ < ⊤
  have hcongr2 :
      ∫⁻ u in C, ENNReal.ofReal (f (TauCeti.symmetricInv (TauCeti.symmetricInv u))) ∂Λ =
        ∫⁻ u in C, ‖f u‖ₑ ∂Λ := by
    refine setLIntegral_congr_fun hC_meas fun u hu ↦ ?_
    rw [TauCeti.symmetricInv_symmetricInv (mem_posDefCone_iff.mp hu).det_pos.ne',
      Real.eNorm_eq_ofReal (hf_nonneg u hu)]
  rw [hcongr2]
  exact hf_int.2

/-- Inverse-variable ray Fubini integrability for `fU`: for almost every `w ∈ posDefCone r`,
`ξ ↦ ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) * Real.exp (-q * ξ - s / ξ) *
fU (TauCeti.symmetricInv (ξ • w))` is integrable on `(0, ∞)`. -/
theorem integrableOn_ray_inv_ae {r : ℕ} {fU : SymMat r → ℝ}
    (hfU_meas : Measurable fU) (hfU_nonneg : ∀ u ∈ posDefCone r, 0 ≤ fU u)
    (hfU_int : IntegrableOn fU (posDefCone r) (TauCeti.symmetricLebesgue r))
    {p q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    ∀ᵐ w ∂((TauCeti.symmetricLebesgue r).restrict (posDefCone r)),
      IntegrableOn
        (fun ξ : ℝ ↦
          ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) * Real.exp (-q * ξ - s / ξ) *
            fU (TauCeti.symmetricInv (ξ • w)))
        (Ioi 0) := by
  have hC_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  have htil_meas :
      Measurable fun w : SymMat r ↦
        fU (TauCeti.symmetricInv w) * (w : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)) :=
    (hfU_meas.comp TauCeti.measurable_symmetricInv).mul
      ((continuous_subtype_val.matrix_det.measurable).pow_const _)
  have htil_nonneg :
      ∀ w ∈ posDefCone r,
        0 ≤ fU (TauCeti.symmetricInv w) *
          (w : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)) := by
    intro w hw
    have hwinv : TauCeti.symmetricInv w ∈ posDefCone r := by
      rw [mem_posDefCone_iff, TauCeti.coe_symmetricInv]
      exact (mem_posDefCone_iff.mp hw).inv
    exact mul_nonneg (hfU_nonneg _ hwinv)
      (Real.rpow_nonneg (mem_posDefCone_iff.mp hw).det_pos.le _)
  have htil_int := integrableOn_comp_symmetricInv_mul_det_rpow hfU_meas hfU_nonneg hfU_int
  have hae := integrableOn_ray_direct_ae (p := p + (r : ℝ) * ((r : ℝ) + 1)) htil_meas htil_nonneg
    htil_int hq hs
  filter_upwards [hae, ae_restrict_mem hC_meas] with w hw hwC
  have hw_det_pos : 0 < (w : Matrix (Fin r) (Fin r) ℝ).det := (mem_posDefCone_iff.mp hwC).det_pos
  have hc_pos : 0 < (w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1) :=
    Real.rpow_pos_of_pos hw_det_pos _
  refine IntegrableOn.congr_fun
    (hw.const_mul ((w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1)))
    (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
  rw [Submodule.coe_smul_of_tower, Matrix.det_smul, Fintype.card_fin,
    Real.mul_rpow (pow_nonneg hξ.le r) hw_det_pos.le,
    ← Real.rpow_natCast ξ r, ← Real.rpow_mul hξ.le,
    Real.rpow_neg hw_det_pos.le,
    mul_comm (ξ ^ ((r : ℝ) * (-((r : ℝ) + 1))))
      (((w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1))⁻¹)]
  have hdet_cancel :
      (w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1) *
        ((w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ hc_pos.ne'
  have hξ_pow :
      ξ ^ (p + (r : ℝ) * ((r : ℝ) + 1) + (r * (r + 1) : ℝ) / 2 - 1) *
        ξ ^ ((r : ℝ) * (-((r : ℝ) + 1))) =
      ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) := by
    rw [← Real.rpow_add hξ]
    congr 1
    ring
  calc
    (w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1) *
        (ξ ^ (p + (r : ℝ) * ((r : ℝ) + 1) + (r * (r + 1) : ℝ) / 2 - 1) *
          Real.exp (-q * ξ - s / ξ) *
          (fU (TauCeti.symmetricInv (ξ • w)) *
            (((w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1))⁻¹ *
              ξ ^ ((r : ℝ) * (-((r : ℝ) + 1))))))
        = ((w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1) *
            ((w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1))⁻¹) *
          (ξ ^ (p + (r : ℝ) * ((r : ℝ) + 1) + (r * (r + 1) : ℝ) / 2 - 1) *
            ξ ^ ((r : ℝ) * (-((r : ℝ) + 1)))) *
          Real.exp (-q * ξ - s / ξ) * fU (TauCeti.symmetricInv (ξ • w)) := by ring
    _ = ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) * Real.exp (-q * ξ - s / ξ) *
          fU (TauCeti.symmetricInv (ξ • w)) := by rw [hdet_cancel, one_mul, hξ_pow]

/-- Inverse-variable ray Fubini integrability with Jacobian factor for `fV`: for almost every
`w ∈ posDefCone r`, `ξ ↦ ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) * Real.exp (-q * ξ - s / ξ) *
fV (TauCeti.symmetricInv (ξ • w)) * (ξ * (w : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1)`
is integrable on `(0, ∞)`. -/
theorem integrableOn_ray_inv_mul_det_ae {r : ℕ} {fV : SymMat r → ℝ}
    (hfV_meas : Measurable fV) (hfV_nonneg : ∀ v ∈ posDefCone r, 0 ≤ fV v)
    (hfV_int : IntegrableOn fV (posDefCone r) (TauCeti.symmetricLebesgue r))
    {p q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    ∀ᵐ w ∂((TauCeti.symmetricLebesgue r).restrict (posDefCone r)),
      IntegrableOn
        (fun ξ : ℝ ↦
          ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) * Real.exp (-q * ξ - s / ξ) *
            fV (TauCeti.symmetricInv (ξ • w)) *
            (ξ * (w : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1))
        (Ioi 0) := by
  have hae := integrableOn_ray_inv_ae (p := p + ((r + 1 : ℕ) : ℝ)) hfV_meas hfV_nonneg hfV_int
    hq hs
  filter_upwards [hae] with w hw
  refine IntegrableOn.congr_fun
    (hw.const_mul ((w : Matrix (Fin r) (Fin r) ℝ).det ^ (r + 1)))
    (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
  rw [mul_pow, ← Real.rpow_natCast ξ (r + 1)]
  have hξ_pow :
      ξ ^ (p + ((r + 1 : ℕ) : ℝ) + (r * (r + 1) : ℝ) / 2 - 1) =
        ξ ^ (p + (r * (r + 1) : ℝ) / 2 - 1) * ξ ^ ((r + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_add hξ]
    congr 1
    ring
  rw [hξ_pow]
  ring

end RayIntegrability

/-! ### Part 2: Exponential Tilting with a Fixed Univariate GIG Quadruple -/

section ExponentialTilting

private def tiltLogU (α : ℝ) (ρ : ℝ) : ℝ :=
  -Real.log ρ - (α / 2) * ρ - (1 / 2) / ρ - Real.log (ProbabilityTheory.gigNormConst 0 α 1)

private def tiltLogV (β : ℝ) (ρ : ℝ) : ℝ :=
  Real.log ρ - (1 / 2) * ρ - (β / 2) / ρ - Real.log (ProbabilityTheory.gigNormConst 0 1 β)

private def tiltLogX (α : ℝ) (ρ : ℝ) : ℝ :=
  -Real.log ρ - (α / 2) * ρ - (1 / 2) / ρ - Real.log (ProbabilityTheory.gigNormConst 0 α 1)

private def tiltLogY (β : ℝ) (ρ : ℝ) : ℝ :=
  Real.log ρ - (1 / 2) * ρ - (β / 2) / ρ - Real.log (ProbabilityTheory.gigNormConst 0 1 β)

private lemma contDiffOn_log_Ioi {n : WithTop ℕ∞} : ContDiffOn ℝ n Real.log (Ioi 0) :=
  fun _ (hx : 0 < _) ↦ (Real.contDiffAt_log.mpr hx.ne').contDiffWithinAt

private lemma contDiffOn_inv_Ioi {n : WithTop ℕ∞} : ContDiffOn ℝ n (fun ρ : ℝ ↦ ρ⁻¹) (Ioi 0) :=
  fun _ (hx : 0 < _) ↦ (contDiffAt_id.inv hx.ne').contDiffWithinAt

private lemma tiltLogU_contDiffOn (α : ℝ) : ContDiffOn ℝ 2 (tiltLogU α) (Ioi 0) := by
  unfold tiltLogU
  simp_rw [div_eq_mul_inv]
  exact (((contDiffOn_log_Ioi.neg).sub (contDiffOn_const.mul contDiffOn_id)).sub
    (contDiffOn_const.mul contDiffOn_inv_Ioi)).sub contDiffOn_const

private lemma tiltLogV_contDiffOn (β : ℝ) : ContDiffOn ℝ 2 (tiltLogV β) (Ioi 0) := by
  unfold tiltLogV
  simp_rw [div_eq_mul_inv]
  exact ((contDiffOn_log_Ioi.sub (contDiffOn_const.mul contDiffOn_id)).sub
    (contDiffOn_const.mul contDiffOn_inv_Ioi)).sub contDiffOn_const

private lemma tiltLogX_contDiffOn (α : ℝ) : ContDiffOn ℝ 2 (tiltLogX α) (Ioi 0) :=
  tiltLogU_contDiffOn α

private lemma tiltLogY_contDiffOn (β : ℝ) : ContDiffOn ℝ 2 (tiltLogY β) (Ioi 0) :=
  tiltLogV_contDiffOn β

private lemma gig_log_functional_eq {α β l a b cU cV cX cY σ τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hτ : 0 < τ) (hc : cU + cV = cX + cY) :
    (-l * Real.log ((τ + β * σ) / (τ * (τ + α * σ))) -
        α * b * ((τ + β * σ) / (τ * (τ + α * σ))) -
        a / ((τ + β * σ) / (τ * (τ + α * σ))) + cU) +
      (l * Real.log ((τ + β * σ) / (σ * (τ + α * σ))) -
        b * ((τ + β * σ) / (σ * (τ + α * σ))) -
        β * a / ((τ + β * σ) / (σ * (τ + α * σ))) + cV) =
    (-l * Real.log σ - α * a * σ - b / σ + cX) +
      (l * Real.log τ - a * τ - β * b / τ + cY) := by
  set u := (τ + β * σ) / (τ * (τ + α * σ))
  set v := (τ + β * σ) / (σ * (τ + α * σ))
  have h1 : τ + α * σ ≠ 0 := by positivity
  have h2 : τ + β * σ ≠ 0 := by positivity
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hlog : Real.log v - Real.log u = Real.log τ - Real.log σ := by
    rw [← Real.log_div hv_pos.ne' hu_pos.ne', ← Real.log_div hτ.ne' hσ.ne']
    congr 1
    dsimp only [u, v]
    field_simp [h1, h2, hσ.ne', hτ.ne']
  have hlin : α * u + v = 1 / σ + β / τ := by
    dsimp only [u, v]
    field_simp [h1, h2, hσ.ne', hτ.ne']
    ring
  have hinv : 1 / u + β / v = α * σ + τ := by
    dsimp only [u, v]
    field_simp [h1, h2, hσ.ne', hτ.ne']
    ring
  calc
    (-l * Real.log u - α * b * u - a / u + cU) +
        (l * Real.log v - b * v - β * a / v + cV)
        = l * (Real.log v - Real.log u) - b * (α * u + v) - a * (1 / u + β / v) + (cU + cV) := by
          ring
    _ = l * (Real.log τ - Real.log σ) - b * (1 / σ + β / τ) - a * (α * σ + τ) + (cX + cY) := by
          rw [hlog, hlin, hinv, hc]
    _ = (-l * Real.log σ - α * a * σ - b / σ + cX) +
          (l * Real.log τ - a * τ - β * b / τ + cY) := by ring

private lemma tiltLog_functional_eq {α β σ τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 0 < σ) (hτ : 0 < τ) :
    tiltLogU α ((τ + β * σ) / (τ * (τ + α * σ))) +
      tiltLogV β ((τ + β * σ) / (σ * (τ + α * σ))) =
    tiltLogX α σ + tiltLogY β τ := by
  have h := gig_log_functional_eq (l := 1) (a := 1 / 2) (b := 1 / 2)
    (cU := -Real.log (ProbabilityTheory.gigNormConst 0 α 1))
    (cV := -Real.log (ProbabilityTheory.gigNormConst 0 1 β))
    (cX := -Real.log (ProbabilityTheory.gigNormConst 0 α 1))
    (cY := -Real.log (ProbabilityTheory.gigNormConst 0 1 β))
    hα hβ hσ hτ rfl
  convert h using 2 <;> dsimp only [tiltLogU, tiltLogV, tiltLogX, tiltLogY] <;> ring

private lemma contDiffOn_det_symMat {r : ℕ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun x : SymMat r ↦ (x : Matrix (Fin r) (Fin r) ℝ).det) (posDefCone r) := by
  have hcd : ContDiff ℝ n (fun x : SymMat r ↦ (x : Matrix (Fin r) (Fin r) ℝ).det) := by
    refine ContDiff.matrix_det fun i j ↦ ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin r) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin r) i).comp
        (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)).subtypeL)).contDiff
  exact hcd.contDiffOn

private lemma contDiffOn_logDensityG1 {r : ℕ} {f : SymMat r → ℝ}
    (hf_cd : ContDiffOn ℝ 2 f (posDefCone r)) (hf_pos : ∀ x ∈ posDefCone r, 0 < f x) :
    ContDiffOn ℝ 2 (logDensityG1 f) (posDefCone r) :=
  (contDiffOn_log_Ioi (n := 2)).comp hf_cd hf_pos

private lemma contDiffOn_logDensityG2 {r : ℕ} {f : SymMat r → ℝ}
    (hf_cd : ContDiffOn ℝ 2 f (posDefCone r)) (hf_pos : ∀ x ∈ posDefCone r, 0 < f x) :
    ContDiffOn ℝ 2 (logDensityG2 r f) (posDefCone r) := by
  have hlog_det :
      ContDiffOn ℝ 2 (fun x : SymMat r ↦ Real.log (x : Matrix (Fin r) (Fin r) ℝ).det)
        (posDefCone r) :=
    (contDiffOn_log_Ioi (n := 2)).comp contDiffOn_det_symMat fun x hx ↦
      (mem_posDefCone_iff.mp hx).det_pos
  exact (contDiffOn_logDensityG1 hf_cd hf_pos).add (contDiffOn_const.mul hlog_det)

private lemma contDiffOn_radialSectionDirect_rho {r : ℕ} {g : SymMat r → ℝ}
    (hg : ContDiffOn ℝ 2 g (posDefCone r)) {w : SymMat r} (hw : w ∈ posDefCone r) :
    ContDiffOn ℝ 2 (radialSectionDirect g w) (Ioi 0) := by
  have hray : ContDiff ℝ 2 (fun ρ : ℝ ↦ ρ • w) :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) w).contDiff
  exact hg.comp hray.contDiffOn fun ρ (hρ : 0 < ρ) ↦
    mem_posDefCone_iff.mpr ((mem_posDefCone_iff.mp hw).smul hρ)

private lemma contDiffOn_radialSectionInv_rho {r : ℕ} {g : SymMat r → ℝ}
    (hg : ContDiffOn ℝ 2 g (posDefCone r)) {w : SymMat r} (hw : w ∈ posDefCone r) :
    ContDiffOn ℝ 2 (radialSectionInv g w) (Ioi 0) := by
  have hwinv : TauCeti.symmetricInv w ∈ posDefCone r := by
    rw [mem_posDefCone_iff, TauCeti.coe_symmetricInv]
    exact (mem_posDefCone_iff.mp hw).inv
  exact contDiffOn_radialSectionDirect_rho hg hwinv

private lemma contDiffOn_radialSectionDirect_cone {r : ℕ} {g : SymMat r → ℝ}
    (hg : ContDiffOn ℝ 2 g (posDefCone r)) {τ : ℝ} (hτ : 0 < τ) :
    ContDiffOn ℝ 2 (fun w : SymMat r ↦ radialSectionDirect g w τ) (posDefCone r) := by
  have hsmul : ContDiff ℝ 2 (fun w : SymMat r ↦ τ • w) :=
    (τ • ContinuousLinearMap.id ℝ (SymMat r)).contDiff
  exact hg.comp hsmul.contDiffOn fun w hw ↦
    mem_posDefCone_iff.mpr ((mem_posDefCone_iff.mp hw).smul hτ)

private lemma contDiffOn_radialSectionInv_cone {r : ℕ} {g : SymMat r → ℝ}
    (hg : ContDiffOn ℝ 2 g (posDefCone r)) {τ : ℝ} (hτ : 0 < τ) :
    ContDiffOn ℝ 2 (fun w : SymMat r ↦ radialSectionInv g w τ) (posDefCone r) := by
  have hmap : MapsTo (TauCeti.symmetricInv (p := r)) (posDefCone r) (posDefCone r) :=
    fun w hw ↦ by
      rw [mem_posDefCone_iff, TauCeti.coe_symmetricInv]
      exact (mem_posDefCone_iff.mp hw).inv
  exact (contDiffOn_radialSectionDirect_cone hg hτ).comp (contDiffOn_symmetricInv r) hmap

/-- Almost-everywhere radial GIG parameter extraction: for almost every `w ∈ posDefCone r` with
respect to `TauCeti.symmetricLebesgue r`, there exist scalars `l, a, b, cU, cV, cX, cY`
representing the four radial sections on `(0, ∞)`. -/
theorem ae_exists_radial_gig_params {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {fX fY fU fV : SymMat r → ℝ}
    (hfX_cd : ContDiffOn ℝ 2 fX (posDefCone r)) (hfY_cd : ContDiffOn ℝ 2 fY (posDefCone r))
    (hfU_cd : ContDiffOn ℝ 2 fU (posDefCone r)) (hfV_cd : ContDiffOn ℝ 2 fV (posDefCone r))
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y)
    (hfU_pos : ∀ u ∈ posDefCone r, 0 < fU u) (hfV_pos : ∀ v ∈ posDefCone r, 0 < fV v)
    (hfX_int : IntegrableOn fX (posDefCone r) (TauCeti.symmetricLebesgue r))
    (hfY_int : IntegrableOn fY (posDefCone r) (TauCeti.symmetricLebesgue r))
    (hgs : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      logDensityG1 fU (symPsi α β x y).1 + logDensityG2 r fV (symPsi α β x y).2 =
        logDensityG1 fX x + logDensityG2 r fY y) :
    ∀ᵐ w ∂((TauCeti.symmetricLebesgue r).restrict (posDefCone r)),
      ∃ l a b cU cV cX cY : ℝ,
        (∀ τ : ℝ, 0 < τ →
          radialSectionInv (logDensityG1 fU) w τ =
            -l * Real.log τ - α * b * τ - a / τ + cU) ∧
        (∀ τ : ℝ, 0 < τ →
          radialSectionInv (logDensityG2 r fV) w τ =
            l * Real.log τ - b * τ - β * a / τ + cV) ∧
        (∀ τ : ℝ, 0 < τ →
          radialSectionDirect (logDensityG1 fX) w τ =
            -l * Real.log τ - α * a * τ - b / τ + cX) ∧
        (∀ τ : ℝ, 0 < τ →
          radialSectionDirect (logDensityG2 r fY) w τ =
            l * Real.log τ - a * τ - β * b / τ + cY) := by
  classical
  have hC_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  let fX0 : SymMat r → ℝ := (posDefCone r).piecewise fX 0
  let fY0 : SymMat r → ℝ := (posDefCone r).piecewise fY 0
  have hfX0_meas : Measurable fX0 :=
    hfX_cd.continuousOn.measurable_piecewise continuous_zero.continuousOn hC_meas
  have hfY0_meas : Measurable fY0 :=
    hfY_cd.continuousOn.measurable_piecewise continuous_zero.continuousOn hC_meas
  have hfX0_nonneg : ∀ x ∈ posDefCone r, 0 ≤ fX0 x := fun x hx ↦ by
    dsimp only [fX0]; rw [Set.piecewise_eq_of_mem _ _ _ hx]; exact (hfX_pos x hx).le
  have hfY0_nonneg : ∀ y ∈ posDefCone r, 0 ≤ fY0 y := fun y hy ↦ by
    dsimp only [fY0]; rw [Set.piecewise_eq_of_mem _ _ _ hy]; exact (hfY_pos y hy).le
  have hfX0_int : IntegrableOn fX0 (posDefCone r) (TauCeti.symmetricLebesgue r) :=
    hfX_int.congr_fun (fun x hx ↦ (Set.piecewise_eq_of_mem _ _ _ hx).symm) hC_meas
  have hfY0_int : IntegrableOn fY0 (posDefCone r) (TauCeti.symmetricLebesgue r) :=
    hfY_int.congr_fun (fun y hy ↦ (Set.piecewise_eq_of_mem _ _ _ hy).symm) hC_meas
  have haeX := integrableOn_ray_direct_ae (p := -((r * (r + 1) : ℝ) / 2))
    hfX0_meas hfX0_nonneg hfX0_int (by positivity : 0 < α / 2) (by positivity : 0 < (1 : ℝ) / 2)
  have haeY := integrableOn_ray_direct_ae (p := (r * (r + 1) : ℝ) / 2)
    hfY0_meas hfY0_nonneg hfY0_int (by positivity : 0 < (1 : ℝ) / 2) (by positivity : 0 < β / 2)
  have hgU_cd := contDiffOn_logDensityG1 hfU_cd hfU_pos
  have hgV_cd := contDiffOn_logDensityG2 hfV_cd hfV_pos
  have hgX_cd := contDiffOn_logDensityG1 hfX_cd hfX_pos
  have hgY_cd := contDiffOn_logDensityG2 hfY_cd hfY_pos
  filter_upwards [haeX, haeY, ae_restrict_mem hC_meas] with w hwX hwY hwC
  let HU : ℝ → ℝ := fun ρ ↦ tiltLogU α ρ + radialSectionInv (logDensityG1 fU) w ρ
  let HV : ℝ → ℝ := fun ρ ↦ tiltLogV β ρ + radialSectionInv (logDensityG2 r fV) w ρ
  let HX : ℝ → ℝ := fun ρ ↦ tiltLogX α ρ + radialSectionDirect (logDensityG1 fX) w ρ
  let HY : ℝ → ℝ := fun ρ ↦ tiltLogY β ρ + radialSectionDirect (logDensityG2 r fY) w ρ
  have hHU_cd : ContDiffOn ℝ 2 HU (Ioi 0) :=
    (tiltLogU_contDiffOn α).add (contDiffOn_radialSectionInv_rho hgU_cd hwC)
  have hHV_cd : ContDiffOn ℝ 2 HV (Ioi 0) :=
    (tiltLogV_contDiffOn β).add (contDiffOn_radialSectionInv_rho hgV_cd hwC)
  have hHX_cd : ContDiffOn ℝ 2 HX (Ioi 0) :=
    (tiltLogX_contDiffOn α).add (contDiffOn_radialSectionDirect_rho hgX_cd hwC)
  have hHY_cd : ContDiffOn ℝ 2 HY (Ioi 0) :=
    (tiltLogY_contDiffOn β).add (contDiffOn_radialSectionDirect_rho hgY_cd hwC)
  have hH_eq :
      ∀ σ τ : ℝ, 0 < σ → 0 < τ →
        HU ((τ + β * σ) / (τ * (τ + α * σ))) +
          HV ((τ + β * σ) / (σ * (τ + α * σ))) = HX σ + HY τ := by
    intro σ τ hσ hτ
    have ht1 := tiltLog_functional_eq hα hβ hσ hτ
    have ht2 := radial_log_density_functional_eq hα.le hβ.le hgs hwC hσ hτ
    dsimp only [HU, HV, HX, HY]
    linarith
  have hZX_pos : 0 < ProbabilityTheory.gigNormConst 0 α 1 :=
    ProbabilityTheory.gigNormConst_pos 0 hα zero_lt_one
  have hZY_pos : 0 < ProbabilityTheory.gigNormConst 0 1 β :=
    ProbabilityTheory.gigNormConst_pos 0 zero_lt_one hβ
  have hHX_int : IntegrableOn (fun τ ↦ Real.exp (HX τ)) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      (hwX.const_mul (ProbabilityTheory.gigNormConst 0 α 1)⁻¹)
      (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
    have hτw : τ • w ∈ posDefCone r := mem_posDefCone_iff.mpr ((mem_posDefCone_iff.mp hwC).smul hτ)
    dsimp only [HX, tiltLogX, radialSectionDirect_def, logDensityG1_def, fX0]
    rw [Set.piecewise_eq_of_mem _ _ _ hτw, Real.exp_add]
    have hexp_tilt :
        Real.exp (-Real.log τ - (α / 2) * τ - (1 / 2) / τ -
            Real.log (ProbabilityTheory.gigNormConst 0 α 1)) =
          (ProbabilityTheory.gigNormConst 0 α 1)⁻¹ * τ⁻¹ *
            Real.exp (-(α / 2) * τ - (1 / 2) / τ) := by
      have hsub :
          -Real.log τ - (α / 2) * τ - (1 / 2) / τ -
              Real.log (ProbabilityTheory.gigNormConst 0 α 1) =
            (-Real.log τ) + (-(α / 2) * τ - (1 / 2) / τ) +
              (-Real.log (ProbabilityTheory.gigNormConst 0 α 1)) := by ring
      rw [hsub, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log hτ, Real.exp_log hZX_pos]
      ring
    have hexp_pow :
        τ ^ (-((r * (r + 1) : ℝ) / 2) + (r * (r + 1) : ℝ) / 2 - 1) = τ⁻¹ := by
      have : -((r * (r + 1) : ℝ) / 2) + (r * (r + 1) : ℝ) / 2 - 1 = (-1 : ℝ) := by ring
      rw [this, Real.rpow_neg_one]
    rw [hexp_tilt, Real.exp_log (hfX_pos _ hτw), hexp_pow]
    ring
  have hHY_int : IntegrableOn (fun τ ↦ Real.exp (HY τ) * τ ^ (-2 : ℝ)) (Ioi 0) := by
    have hw_det_pos : 0 < (w : Matrix (Fin r) (Fin r) ℝ).det := (mem_posDefCone_iff.mp hwC).det_pos
    refine IntegrableOn.congr_fun
      (hwY.const_mul
        ((w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1) / ProbabilityTheory.gigNormConst 0 1 β))
      (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
    have hτw : τ • w ∈ posDefCone r := mem_posDefCone_iff.mpr ((mem_posDefCone_iff.mp hwC).smul hτ)
    have hτw_det :
        ((τ • w : SymMat r) : Matrix (Fin r) (Fin r) ℝ).det =
          τ ^ r * (w : Matrix (Fin r) (Fin r) ℝ).det := by
      rw [Submodule.coe_smul_of_tower, Matrix.det_smul, Fintype.card_fin]
    dsimp only [HY, tiltLogY, radialSectionDirect_def, logDensityG2_def, fY0]
    rw [Set.piecewise_eq_of_mem _ _ _ hτw, Real.exp_add, Real.exp_add]
    have hexp_tilt :
        Real.exp (Real.log τ - (1 / 2) * τ - (β / 2) / τ -
            Real.log (ProbabilityTheory.gigNormConst 0 1 β)) =
          τ * Real.exp (-(1 / 2) * τ - (β / 2) / τ) *
            (ProbabilityTheory.gigNormConst 0 1 β)⁻¹ := by
      have hsub :
          Real.log τ - (1 / 2) * τ - (β / 2) / τ -
              Real.log (ProbabilityTheory.gigNormConst 0 1 β) =
            Real.log τ + (-(1 / 2) * τ - (β / 2) / τ) +
              (-Real.log (ProbabilityTheory.gigNormConst 0 1 β)) := by ring
      rw [hsub, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hτ, Real.exp_log hZY_pos]
    have hexp_det :
        Real.exp (((r : ℝ) + 1) * Real.log ((τ • w : SymMat r) : Matrix (Fin r) (Fin r) ℝ).det) =
          τ ^ ((r : ℝ) * ((r : ℝ) + 1)) * (w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (mem_posDefCone_iff.mp hτw).det_pos, hτw_det,
        Real.mul_rpow (pow_nonneg hτ.le r) hw_det_pos.le, ← Real.rpow_natCast τ r,
        ← Real.rpow_mul hτ.le]
    rw [hexp_tilt, Real.exp_log (hfY_pos _ hτw), hexp_det]
    have hprod :
        τ * τ ^ ((r : ℝ) * ((r : ℝ) + 1)) * τ ^ (-2 : ℝ) =
          τ ^ ((r * (r + 1) : ℝ) / 2 + (r * (r + 1) : ℝ) / 2 - 1) := by
      conv_lhs =>
        lhs
        lhs
        rw [← Real.rpow_one τ]
      rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]
      congr 1
      ring
    calc
      (w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1) /
          ProbabilityTheory.gigNormConst 0 1 β *
        (τ ^ ((r * (r + 1) : ℝ) / 2 + (r * (r + 1) : ℝ) / 2 - 1) *
          Real.exp (-(1 / 2) * τ - (β / 2) / τ) * fY (τ • w))
          = ((w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1) /
              ProbabilityTheory.gigNormConst 0 1 β) *
            ((τ * τ ^ ((r : ℝ) * ((r : ℝ) + 1)) * τ ^ (-2 : ℝ)) *
              Real.exp (-(1 / 2) * τ - (β / 2) / τ) * fY (τ • w)) := by
            rw [hprod]
      _ = τ * Real.exp (-(1 / 2) * τ - (β / 2) / τ) * (ProbabilityTheory.gigNormConst 0 1 β)⁻¹ *
          (fY (τ • w) * (τ ^ ((r : ℝ) * ((r : ℝ) + 1)) *
            (w : Matrix (Fin r) (Fin r) ℝ).det ^ ((r : ℝ) + 1))) * τ ^ (-2 : ℝ) := by
            ring
  obtain ⟨l'', a'', b'', cU'', cV'', cX'', cY'', _, _, _, hHU_eq, hHV_eq, hHX_eq, hHY_eq⟩ :=
    univariate_gig_characterization hα hβ hαβ hHU_cd hHV_cd hHX_cd hHY_cd hH_eq hHX_int hHY_int
  refine ⟨l'' - 1, a'' - 1 / 2, b'' - 1 / 2,
    cU'' + Real.log (ProbabilityTheory.gigNormConst 0 α 1),
    cV'' + Real.log (ProbabilityTheory.gigNormConst 0 1 β),
    cX'' + Real.log (ProbabilityTheory.gigNormConst 0 α 1),
    cY'' + Real.log (ProbabilityTheory.gigNormConst 0 1 β),
    ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    have h1 := hHU_eq τ hτ
    dsimp only [HU, tiltLogU] at h1
    ring_nf at h1 ⊢
    linarith
  · intro τ hτ
    have h1 := hHV_eq τ hτ
    dsimp only [HV, tiltLogV] at h1
    ring_nf at h1 ⊢
    linarith
  · intro τ hτ
    have h1 := hHX_eq τ hτ
    dsimp only [HX, tiltLogX] at h1
    ring_nf at h1 ⊢
    linarith
  · intro τ hτ
    have h1 := hHY_eq τ hτ
    dsimp only [HY, tiltLogY] at h1
    ring_nf at h1 ⊢
    linarith

end ExponentialTilting

/-! ### Part 3: Smooth Extraction and Extension Across `posDefCone r` -/

section LinearExtractionAndExtension

private def det4System : ℝ := 9 * Real.log 3 - 14 * Real.log 2

private lemma det4System_pos : 0 < det4System := by
  dsimp only [det4System]
  have hpow : (2 : ℝ) ^ (14 : ℕ) < (3 : ℝ) ^ (9 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private def solveP1 (y1 y2 y3 y4 : ℝ) : ℝ :=
  4 * ((9 / 4) * ((y3 - y1) - 2 * (y2 - y1)) - ((y4 - y1) - 3 * (y2 - y1))) / det4System

private def solveP3 (y1 y2 y3 y4 : ℝ) : ℝ :=
  3 * (((y3 - y1) - 2 * (y2 - y1)) - solveP1 y1 y2 y3 y4 * (Real.log 3 - 2 * Real.log 2))

private def solveP2 (y1 y2 y3 y4 : ℝ) : ℝ :=
  (y2 - y1) - solveP1 y1 y2 y3 y4 * Real.log 2 + (1 / 2) * solveP3 y1 y2 y3 y4

private def solveP4 (y1 y2 y3 y4 : ℝ) : ℝ :=
  y1 - solveP2 y1 y2 y3 y4 - solveP3 y1 y2 y3 y4

private lemma solveP1_spec (p1 p2 p3 p4 : ℝ) :
    solveP1
      (p1 * Real.log 1 + p2 * 1 + p3 / 1 + p4)
      (p1 * Real.log 2 + p2 * 2 + p3 / 2 + p4)
      (p1 * Real.log 3 + p2 * 3 + p3 / 3 + p4)
      (p1 * Real.log 4 + p2 * 4 + p3 / 4 + p4) = p1 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hne : det4System ≠ 0 := det4System_pos.ne'
  dsimp only [solveP1]
  rw [Real.log_one, hlog4]
  calc
    4 * ((9 / 4) * ((p1 * Real.log 3 + p2 * 3 + p3 / 3 + p4 - (p1 * 0 + p2 * 1 + p3 / 1 + p4)) -
          2 * (p1 * Real.log 2 + p2 * 2 + p3 / 2 + p4 - (p1 * 0 + p2 * 1 + p3 / 1 + p4))) -
        ((p1 * (2 * Real.log 2) + p2 * 4 + p3 / 4 + p4 - (p1 * 0 + p2 * 1 + p3 / 1 + p4)) -
          3 * (p1 * Real.log 2 + p2 * 2 + p3 / 2 + p4 - (p1 * 0 + p2 * 1 + p3 / 1 + p4)))) /
        det4System
        = (p1 * det4System) / det4System := by dsimp only [det4System]; ring
    _ = p1 := mul_div_cancel_right₀ p1 hne

private lemma solveP3_spec (p1 p2 p3 p4 : ℝ) :
    solveP3
      (p1 * Real.log 1 + p2 * 1 + p3 / 1 + p4)
      (p1 * Real.log 2 + p2 * 2 + p3 / 2 + p4)
      (p1 * Real.log 3 + p2 * 3 + p3 / 3 + p4)
      (p1 * Real.log 4 + p2 * 4 + p3 / 4 + p4) = p3 := by
  dsimp only [solveP3]
  rw [solveP1_spec, Real.log_one]
  ring

private lemma solveP2_spec (p1 p2 p3 p4 : ℝ) :
    solveP2
      (p1 * Real.log 1 + p2 * 1 + p3 / 1 + p4)
      (p1 * Real.log 2 + p2 * 2 + p3 / 2 + p4)
      (p1 * Real.log 3 + p2 * 3 + p3 / 3 + p4)
      (p1 * Real.log 4 + p2 * 4 + p3 / 4 + p4) = p2 := by
  dsimp only [solveP2]
  rw [solveP1_spec, solveP3_spec, Real.log_one]
  ring

private lemma solveP4_spec (p1 p2 p3 p4 : ℝ) :
    solveP4
      (p1 * Real.log 1 + p2 * 1 + p3 / 1 + p4)
      (p1 * Real.log 2 + p2 * 2 + p3 / 2 + p4)
      (p1 * Real.log 3 + p2 * 3 + p3 / 3 + p4)
      (p1 * Real.log 4 + p2 * 4 + p3 / 4 + p4) = p4 := by
  dsimp only [solveP4]
  rw [solveP2_spec, solveP3_spec, Real.log_one]
  ring

private lemma solveP1_contDiffOn {E : Type*} {s : Set E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y1 y2 y3 y4 : E → ℝ}
    (h1 : ContDiffOn ℝ 2 y1 s) (h2 : ContDiffOn ℝ 2 y2 s)
    (h3 : ContDiffOn ℝ 2 y3 s) (h4 : ContDiffOn ℝ 2 y4 s) :
    ContDiffOn ℝ 2 (fun w ↦ solveP1 (y1 w) (y2 w) (y3 w) (y4 w)) s := by
  unfold solveP1
  exact (contDiffOn_const.mul ((contDiffOn_const.mul ((h3.sub h1).sub
    (contDiffOn_const.mul (h2.sub h1)))).sub ((h4.sub h1).sub
    (contDiffOn_const.mul (h2.sub h1))))).div_const _

private lemma solveP3_contDiffOn {E : Type*} {s : Set E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y1 y2 y3 y4 : E → ℝ}
    (h1 : ContDiffOn ℝ 2 y1 s) (h2 : ContDiffOn ℝ 2 y2 s)
    (h3 : ContDiffOn ℝ 2 y3 s) (h4 : ContDiffOn ℝ 2 y4 s) :
    ContDiffOn ℝ 2 (fun w ↦ solveP3 (y1 w) (y2 w) (y3 w) (y4 w)) s := by
  unfold solveP3
  exact contDiffOn_const.mul (((h3.sub h1).sub (contDiffOn_const.mul (h2.sub h1))).sub
    ((solveP1_contDiffOn h1 h2 h3 h4).mul contDiffOn_const))

private lemma solveP2_contDiffOn {E : Type*} {s : Set E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y1 y2 y3 y4 : E → ℝ}
    (h1 : ContDiffOn ℝ 2 y1 s) (h2 : ContDiffOn ℝ 2 y2 s)
    (h3 : ContDiffOn ℝ 2 y3 s) (h4 : ContDiffOn ℝ 2 y4 s) :
    ContDiffOn ℝ 2 (fun w ↦ solveP2 (y1 w) (y2 w) (y3 w) (y4 w)) s := by
  unfold solveP2
  exact ((h2.sub h1).sub ((solveP1_contDiffOn h1 h2 h3 h4).mul contDiffOn_const)).add
    (contDiffOn_const.mul (solveP3_contDiffOn h1 h2 h3 h4))

private lemma solveP4_contDiffOn {E : Type*} {s : Set E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y1 y2 y3 y4 : E → ℝ}
    (h1 : ContDiffOn ℝ 2 y1 s) (h2 : ContDiffOn ℝ 2 y2 s)
    (h3 : ContDiffOn ℝ 2 y3 s) (h4 : ContDiffOn ℝ 2 y4 s) :
    ContDiffOn ℝ 2 (fun w ↦ solveP4 (y1 w) (y2 w) (y3 w) (y4 w)) s := by
  unfold solveP4
  exact (h1.sub (solveP2_contDiffOn h1 h2 h3 h4)).sub (solveP3_contDiffOn h1 h2 h3 h4)

/-- Smooth radial GIG log-density decomposition: if `fX, fY, fU, fV` are `ContDiffOn ℝ 2`, strictly
positive, and integrable on `posDefCone r` satisfying the matrix log-density functional equation
for distinct `α, β > 0`, then there exist `ContDiffOn ℝ 2` coefficient functions
`a, b, l, cU, cV, cX, cY : SymMat r → ℝ` on `posDefCone r` representing the four radial sections
for all `w ∈ posDefCone r` and all `τ > 0`. -/
theorem radial_gig_log_density_decomposition
    {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {fX fY fU fV : SymMat r → ℝ}
    (hfX_cd : ContDiffOn ℝ 2 fX (posDefCone r)) (hfY_cd : ContDiffOn ℝ 2 fY (posDefCone r))
    (hfU_cd : ContDiffOn ℝ 2 fU (posDefCone r)) (hfV_cd : ContDiffOn ℝ 2 fV (posDefCone r))
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y)
    (hfU_pos : ∀ u ∈ posDefCone r, 0 < fU u) (hfV_pos : ∀ v ∈ posDefCone r, 0 < fV v)
    (hfX_int : IntegrableOn fX (posDefCone r) (TauCeti.symmetricLebesgue r))
    (hfY_int : IntegrableOn fY (posDefCone r) (TauCeti.symmetricLebesgue r))
    (hgs : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      logDensityG1 fU (symPsi α β x y).1 + logDensityG2 r fV (symPsi α β x y).2 =
        logDensityG1 fX x + logDensityG2 r fY y) :
    ∃ a b l cU cV cX cY : SymMat r → ℝ,
      ContDiffOn ℝ 2 a (posDefCone r) ∧
      ContDiffOn ℝ 2 b (posDefCone r) ∧
      ContDiffOn ℝ 2 l (posDefCone r) ∧
      ContDiffOn ℝ 2 cU (posDefCone r) ∧
      ContDiffOn ℝ 2 cV (posDefCone r) ∧
      ContDiffOn ℝ 2 cX (posDefCone r) ∧
      ContDiffOn ℝ 2 cY (posDefCone r) ∧
      (∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
        radialSectionInv (logDensityG1 fU) w τ =
          -l w * Real.log τ - α * b w * τ - a w / τ + cU w) ∧
      (∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
        radialSectionInv (logDensityG2 r fV) w τ =
          l w * Real.log τ - b w * τ - β * a w / τ + cV w) ∧
      (∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
        radialSectionDirect (logDensityG1 fX) w τ =
          -l w * Real.log τ - α * a w * τ - b w / τ + cX w) ∧
      (∀ w ∈ posDefCone r, ∀ τ : ℝ, 0 < τ →
        radialSectionDirect (logDensityG2 r fY) w τ =
          l w * Real.log τ - a w * τ - β * b w / τ + cY w) := by
  have hgU_cd := contDiffOn_logDensityG1 hfU_cd hfU_pos
  have hgV_cd := contDiffOn_logDensityG2 hfV_cd hfV_pos
  have hgX_cd := contDiffOn_logDensityG1 hfX_cd hfX_pos
  have hgY_cd := contDiffOn_logDensityG2 hfY_cd hfY_pos
  let y1 : SymMat r → ℝ := fun w ↦ radialSectionDirect (logDensityG1 fX) w 1
  let y2 : SymMat r → ℝ := fun w ↦ radialSectionDirect (logDensityG1 fX) w 2
  let y3 : SymMat r → ℝ := fun w ↦ radialSectionDirect (logDensityG1 fX) w 3
  let y4 : SymMat r → ℝ := fun w ↦ radialSectionDirect (logDensityG1 fX) w 4
  have hy1_cd : ContDiffOn ℝ 2 y1 (posDefCone r) :=
    contDiffOn_radialSectionDirect_cone hgX_cd (by norm_num)
  have hy2_cd : ContDiffOn ℝ 2 y2 (posDefCone r) :=
    contDiffOn_radialSectionDirect_cone hgX_cd (by norm_num)
  have hy3_cd : ContDiffOn ℝ 2 y3 (posDefCone r) :=
    contDiffOn_radialSectionDirect_cone hgX_cd (by norm_num)
  have hy4_cd : ContDiffOn ℝ 2 y4 (posDefCone r) :=
    contDiffOn_radialSectionDirect_cone hgX_cd (by norm_num)
  let l : SymMat r → ℝ := fun w ↦ -solveP1 (y1 w) (y2 w) (y3 w) (y4 w)
  let a : SymMat r → ℝ := fun w ↦ -(solveP2 (y1 w) (y2 w) (y3 w) (y4 w)) / α
  let b : SymMat r → ℝ := fun w ↦ -solveP3 (y1 w) (y2 w) (y3 w) (y4 w)
  let cX : SymMat r → ℝ := fun w ↦ solveP4 (y1 w) (y2 w) (y3 w) (y4 w)
  let cY : SymMat r → ℝ := fun w ↦
    radialSectionDirect (logDensityG2 r fY) w 1 + a w + β * b w
  let cU : SymMat r → ℝ := fun w ↦ radialSectionInv (logDensityG1 fU) w 1 + α * b w + a w
  let cV : SymMat r → ℝ := fun w ↦ radialSectionInv (logDensityG2 r fV) w 1 + b w + β * a w
  have hl_cd : ContDiffOn ℝ 2 l (posDefCone r) :=
    (solveP1_contDiffOn hy1_cd hy2_cd hy3_cd hy4_cd).neg
  have ha_cd : ContDiffOn ℝ 2 a (posDefCone r) :=
    (solveP2_contDiffOn hy1_cd hy2_cd hy3_cd hy4_cd).neg.div_const α
  have hb_cd : ContDiffOn ℝ 2 b (posDefCone r) :=
    (solveP3_contDiffOn hy1_cd hy2_cd hy3_cd hy4_cd).neg
  have hcX_cd : ContDiffOn ℝ 2 cX (posDefCone r) :=
    solveP4_contDiffOn hy1_cd hy2_cd hy3_cd hy4_cd
  have hcY_cd : ContDiffOn ℝ 2 cY (posDefCone r) :=
    ((contDiffOn_radialSectionDirect_cone hgY_cd (by norm_num)).add ha_cd).add
      (contDiffOn_const.mul hb_cd)
  have hcU_cd : ContDiffOn ℝ 2 cU (posDefCone r) :=
    ((contDiffOn_radialSectionInv_cone hgU_cd (by norm_num)).add (contDiffOn_const.mul hb_cd)).add
      ha_cd
  have hcV_cd : ContDiffOn ℝ 2 cV (posDefCone r) :=
    ((contDiffOn_radialSectionInv_cone hgV_cd (by norm_num)).add hb_cd).add
      (contDiffOn_const.mul ha_cd)
  have hae_raw := ae_exists_radial_gig_params hα hβ hαβ hfX_cd hfY_cd hfU_cd hfV_cd
    hfX_pos hfY_pos hfU_pos hfV_pos hfX_int hfY_int hgs
  have hae_eq :
      ∀ᵐ w ∂((TauCeti.symmetricLebesgue r).restrict (posDefCone r)),
        (∀ τ : ℝ, 0 < τ →
          radialSectionInv (logDensityG1 fU) w τ =
            -l w * Real.log τ - α * b w * τ - a w / τ + cU w) ∧
        (∀ τ : ℝ, 0 < τ →
          radialSectionInv (logDensityG2 r fV) w τ =
            l w * Real.log τ - b w * τ - β * a w / τ + cV w) ∧
        (∀ τ : ℝ, 0 < τ →
          radialSectionDirect (logDensityG1 fX) w τ =
            -l w * Real.log τ - α * a w * τ - b w / τ + cX w) ∧
        (∀ τ : ℝ, 0 < τ →
          radialSectionDirect (logDensityG2 r fY) w τ =
            l w * Real.log τ - a w * τ - β * b w / τ + cY w) := by
    filter_upwards [hae_raw] with w hw
    obtain ⟨l0, a0, b0, cU0, cV0, cX0, cY0, hU0, hV0, hX0, hY0⟩ := hw
    have hyk (k : ℝ) (hk : 0 < k) :
        radialSectionDirect (logDensityG1 fX) w k =
          (-l0) * Real.log k + (-α * a0) * k + (-b0) / k + cX0 := by
      rw [hX0 k hk]
      ring
    have hy1' : y1 w = (-l0) * Real.log 1 + (-α * a0) * 1 + (-b0) / 1 + cX0 := hyk 1 (by norm_num)
    have hy2' : y2 w = (-l0) * Real.log 2 + (-α * a0) * 2 + (-b0) / 2 + cX0 := hyk 2 (by norm_num)
    have hy3' : y3 w = (-l0) * Real.log 3 + (-α * a0) * 3 + (-b0) / 3 + cX0 := hyk 3 (by norm_num)
    have hy4' : y4 w = (-l0) * Real.log 4 + (-α * a0) * 4 + (-b0) / 4 + cX0 := hyk 4 (by norm_num)
    have hl_eq : l w = l0 := by
      dsimp only [l]
      rw [hy1', hy2', hy3', hy4', solveP1_spec]
      ring
    have ha_eq : a w = a0 := by
      dsimp only [a]
      rw [hy1', hy2', hy3', hy4', solveP2_spec]
      field_simp [hα.ne']
    have hb_eq : b w = b0 := by
      dsimp only [b]
      rw [hy1', hy2', hy3', hy4', solveP3_spec]
      ring
    have hcX_eq : cX w = cX0 := by
      dsimp only [cX]
      rw [hy1', hy2', hy3', hy4', solveP4_spec]
    have hcY_eq : cY w = cY0 := by
      dsimp only [cY]
      rw [hY0 1 zero_lt_one, Real.log_one, ha_eq, hb_eq]
      ring
    have hcU_eq : cU w = cU0 := by
      dsimp only [cU]
      rw [hU0 1 zero_lt_one, Real.log_one, ha_eq, hb_eq]
      ring
    have hcV_eq : cV w = cV0 := by
      dsimp only [cV]
      rw [hV0 1 zero_lt_one, Real.log_one, ha_eq, hb_eq]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ; rw [hl_eq, ha_eq, hb_eq, hcU_eq]; exact hU0 τ hτ
    · intro τ hτ; rw [hl_eq, ha_eq, hb_eq, hcV_eq]; exact hV0 τ hτ
    · intro τ hτ; rw [hl_eq, ha_eq, hb_eq, hcX_eq]; exact hX0 τ hτ
    · intro τ hτ; rw [hl_eq, ha_eq, hb_eq, hcY_eq]; exact hY0 τ hτ
  have hcone_open : IsOpen (posDefCone r) := TauCeti.isOpen_posDefMatrix r
  refine ⟨a, b, l, cU, cV, cX, cY, ha_cd, hb_cd, hl_cd, hcU_cd, hcV_cd, hcX_cd, hcY_cd,
    ?_, ?_, ?_, ?_⟩
  · intro w hw τ hτ
    have hL : ContinuousOn (fun z : SymMat r ↦ radialSectionInv (logDensityG1 fU) z τ)
        (posDefCone r) := (contDiffOn_radialSectionInv_cone hgU_cd hτ).continuousOn
    have hR : ContinuousOn (fun z : SymMat r ↦ -l z * Real.log τ - α * b z * τ - a z / τ + cU z)
        (posDefCone r) :=
      (((hl_cd.continuousOn.neg.mul continuousOn_const).sub
        ((continuousOn_const.mul hb_cd.continuousOn).mul continuousOn_const)).sub
        (ha_cd.continuousOn.div_const τ)).add hcU_cd.continuousOn
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq
      (hae_eq.mono fun z hz ↦ hz.1 τ hτ) hcone_open hL hR hw
  · intro w hw τ hτ
    have hL : ContinuousOn (fun z : SymMat r ↦ radialSectionInv (logDensityG2 r fV) z τ)
        (posDefCone r) := (contDiffOn_radialSectionInv_cone hgV_cd hτ).continuousOn
    have hR : ContinuousOn (fun z : SymMat r ↦ l z * Real.log τ - b z * τ - β * a z / τ + cV z)
        (posDefCone r) :=
      (((hl_cd.continuousOn.mul continuousOn_const).sub
        (hb_cd.continuousOn.mul continuousOn_const)).sub
        ((continuousOn_const.mul ha_cd.continuousOn).div_const τ)).add hcV_cd.continuousOn
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq
      (hae_eq.mono fun z hz ↦ hz.2.1 τ hτ) hcone_open hL hR hw
  · intro w hw τ hτ
    have hL : ContinuousOn (fun z : SymMat r ↦ radialSectionDirect (logDensityG1 fX) z τ)
        (posDefCone r) := (contDiffOn_radialSectionDirect_cone hgX_cd hτ).continuousOn
    have hR : ContinuousOn (fun z : SymMat r ↦ -l z * Real.log τ - α * a z * τ - b z / τ + cX z)
        (posDefCone r) :=
      (((hl_cd.continuousOn.neg.mul continuousOn_const).sub
        ((continuousOn_const.mul ha_cd.continuousOn).mul continuousOn_const)).sub
        (hb_cd.continuousOn.div_const τ)).add hcX_cd.continuousOn
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq
      (hae_eq.mono fun z hz ↦ hz.2.2.1 τ hτ) hcone_open hL hR hw
  · intro w hw τ hτ
    have hL : ContinuousOn (fun z : SymMat r ↦ radialSectionDirect (logDensityG2 r fY) z τ)
        (posDefCone r) := (contDiffOn_radialSectionDirect_cone hgY_cd hτ).continuousOn
    have hR : ContinuousOn (fun z : SymMat r ↦ l z * Real.log τ - a z * τ - β * b z / τ + cY z)
        (posDefCone r) :=
      (((hl_cd.continuousOn.mul continuousOn_const).sub
        (ha_cd.continuousOn.mul continuousOn_const)).sub
        ((continuousOn_const.mul hb_cd.continuousOn).div_const τ)).add hcY_cd.continuousOn
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq
      (hae_eq.mono fun z hz ↦ hz.2.2.2 τ hτ) hcone_open hL hR hw

end LinearExtractionAndExtension

end Papers.arxiv_2602_12713
