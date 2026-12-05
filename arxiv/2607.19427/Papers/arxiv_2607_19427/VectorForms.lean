module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.EtaPartition
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Papers.arxiv_2607_19427.Defs
public import Papers.arxiv_2607_19427.WeilTheta
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series

import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Vector-Valued Negative-Weight Forms for the Weil Representation $\rho_2$

Section 4 constructions of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM theta
lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`): the half-integral-weight Serre
derivative $\mathscr D_\kappa$, the explicit weight-$21/2$ forms $A_0, A_1, A_2$, the
weight-$-3/2$ weakly holomorphic vector-valued forms $\mathcal P_0, \mathcal P_2$ for $\rho_2$,
their convergent $q^{1/8}$-expansions, principal parts, $2$-integrality of all Fourier coefficients,
and the first positive coefficients $a_0(1,1) = -640$ and $a_2(1,1) = 64$, proved under standard
Lean axioms.

## Main declarations
- `serreHalf`, `serreHalf_transform`: componentwise half-integral-weight Serre derivative
  $\mathscr D_\kappa$ and its $\mathrm{SL}_2(\mathbb{Z})$ transformation law for $\rho_2$.
- `A0Vec`, `A1Vec`, `A2Vec`, `N0Vec`, `N2Vec`, `Pcal0Vec`, `Pcal2Vec`: the explicit weight-$21/2$
  forms, numerators, and weight-$-3/2$ weakly holomorphic forms $\mathcal P_0, \mathcal P_2$.
- `a0Coeff`, `a2Coeff`, `hasSum_q8_Pcal0Vec`, `hasSum_q8_Pcal2Vec`,
  `isBoundedAtImInfty_Pcal0Vec_sub`, `isBoundedAtImInfty_Pcal2Vec_sub`: convergent
  $q^{1/8}$-expansions and principal parts at $i\infty$.
- `a0Coeff_two_integral`, `a2Coeff_two_integral`, `a0Coeff_one_one`, `a2Coeff_one_one`:
  $2$-integrality of all Fourier coefficients and initial positive coefficients.

## Source correspondence
- `arXiv:2607.19427v1`: `\label{eq:serre}`, `\label{eq:A012}`, `\label{prop:Pexplicit}`,
  `\label{eq:P0}`, `\label{eq:P2}`, `\label{eq:principal-parts}`, `\label{eq:second-serre}`,
  `\label{eq:N0}`, `\label{eq:N2}`, `\label{lem:first-P-coeff}`, `\label{eq:first-P-coeff}`.

## Formalization notes
None.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset Real Set Topology UpperHalfPlane
open ModularForm ModularGroup Matrix.SpecialLinearGroup
open scoped BigOperators Manifold MatrixGroups ModularForm

public noncomputable section

/-! ### 1. Half-Integral-Weight Serre Derivative -/

/-- Half-integral-weight Serre derivative $\mathscr D_\kappa = D - \frac{\kappa}{12} E_2$ applied
componentwise to a vector-valued function on $\mathbb{H}$. -/
@[expose] def serreHalf (κ : ℂ) (f : ZMod 4 → ℍ → ℂ) (r : ZMod 4) (τ : ℍ) : ℂ :=
  Derivative.serreDerivative κ (f r) τ
/-- Explicit formula for `serreHalf`. -/
theorem serreHalf_def (κ : ℂ) (f : ZMod 4 → ℍ → ℂ) (r : ZMod 4) (τ : ℍ) :
    serreHalf κ f r τ = Derivative.serreDerivative κ (f r) τ := rfl
/-- Pointwise evaluation of `serreHalf`. -/
@[simp] theorem serreHalf_apply (κ : ℂ) (f : ZMod 4 → ℍ → ℂ) (r : ZMod 4) (τ : ℍ) :
    serreHalf κ f r τ = Derivative.serreDerivative κ (f r) τ := rfl
/-- Holomorphy of each component of `serreHalf κ f`. -/
theorem mdifferentiable_serreHalf (κ : ℂ) {f : ZMod 4 → ℍ → ℂ} (hf : ∀ r, MDiff (f r))
    (r : ZMod 4) : MDiff (serreHalf κ f r) :=
  Derivative.serreDerivative_mdifferentiable κ (hf r)
/-- Even symmetry of `serreHalf` inherited from even symmetry of the input vector. -/
theorem serreHalf_neg (κ : ℂ) {f : ZMod 4 → ℍ → ℂ} (hf : ∀ r τ, f (-r) τ = f r τ)
    (r : ZMod 4) (τ : ℍ) : serreHalf κ f (-r) τ = serreHalf κ f r τ := by
  have hfun : f (-r) = f r := funext (hf r); simp [serreHalf, hfun]

private lemma normalizedDeriv_denom_zpow_sqrt (γ : SL(2, ℤ)) (m : ℤ) (S : ℍ → ℂ)
    (hS : MDiff S) (τ : ℍ) :
    Derivative.normalizedDerivOfComplex
        (fun z : ℍ ↦ denom γ z ^ m * Complex.sqrt (denom γ z) * S z) τ =
      ((m : ℂ) + 1 / 2) * (2 * Real.pi * Complex.I)⁻¹ * ((γ 1 0 : ℂ) / denom γ τ) *
          (denom γ τ ^ m * Complex.sqrt (denom γ τ) * S τ) +
        denom γ τ ^ m * Complex.sqrt (denom γ τ) * Derivative.normalizedDerivOfComplex S τ := by
  set w : ℂ := denom γ τ; set c : ℂ := (γ 1 0 : ℂ); set d : ℂ := (γ 1 1 : ℂ)
  have hw0 : w ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hw_eq : c * (τ : ℂ) + d = w := by simpa [w, c, d] using (ModularGroup.denom_apply γ τ).symm
  have hS_at : HasDerivAt (S ∘ ofComplex) (deriv (S ∘ ofComplex) (τ : ℂ)) (τ : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (hS τ)).hasDerivAt
  have hmul : HasDerivAt (fun z : ℂ ↦ (c * z + d) ^ m * Complex.sqrt (c * z + d))
      (((m : ℂ) + 1 / 2) * (c / w) * (w ^ m * Complex.sqrt w)) (τ : ℂ) := by
    by_cases hc0 : γ 1 0 = 0
    · have hcz : c = 0 := by simp [c, hc0]
      have hwd : w = d := by simpa [hcz] using hw_eq.symm
      simp only [hcz, zero_mul, zero_add, zero_div, mul_zero, hwd]
      exact hasDerivAt_const (τ : ℂ) (d ^ m * Complex.sqrt d)
    · have hw_im : w.im ≠ 0 := by
        rw [← hw_eq]; simp only [Complex.add_im, Complex.mul_im, c, d, Complex.intCast_im,
          Complex.intCast_re, zero_mul, add_zero]
        exact mul_ne_zero (Int.cast_ne_zero.mpr hc0) τ.im_pos.ne'
      have hlin : HasDerivAt (fun z : ℂ ↦ c * z + d) c (τ : ℂ) := by
        simpa using ((hasDerivAt_id (τ : ℂ)).const_mul c).add_const d
      have hzpow : HasDerivAt (fun z : ℂ ↦ (c * z + d) ^ m)
          ((m : ℂ) * w ^ (m - 1) * c) (τ : ℂ) := by
        simpa [Function.comp_def, hw_eq] using
          (hasDerivAt_zpow m (c * (τ : ℂ) + d) (Or.inl (hw_eq.symm ▸ hw0))).comp (τ : ℂ) hlin
      have hsqrt : HasDerivAt (fun z : ℂ ↦ Complex.sqrt (c * z + d))
          ((w ^ (-1 / 2 : ℂ) / 2) * c) (τ : ℂ) := by
        simpa [Function.comp_def, hw_eq] using
          (Complex.hasDerivAt_sqrt
            (hw_eq.symm ▸ Complex.mem_slitPlane_iff.mpr (Or.inr hw_im))).comp (τ : ℂ) hlin
      refine (hzpow.mul hsqrt).congr_deriv ?_
      have hneg : w ^ (-1 / 2 : ℂ) = Complex.sqrt w / w := eq_div_of_mul_eq hw0 <| by
        calc w ^ (-1 / 2 : ℂ) * w = w ^ (-1 / 2 : ℂ) * w ^ (1 : ℂ) := by rw [Complex.cpow_one]
          _ = w ^ ((-1 / 2 : ℂ) + 1) := (Complex.cpow_add _ _ hw0).symm
          _ = Complex.sqrt w := by rw [Complex.sqrt]; congr 1; ring
      rw [hw_eq, hneg, zpow_sub_one₀ hw0]; field_simp [hw0]
  have hev : (fun z : ℍ ↦ denom γ z ^ m * Complex.sqrt (denom γ z) * S z) ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)]
      fun z : ℂ ↦ ((c * z + d) ^ m * Complex.sqrt (c * z + d)) * (S ∘ ofComplex) z := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have hd : denom (γ : GL (Fin 2) ℝ) (⟨z, hz⟩ : ℍ) = c * z + d := by
      change denom (mapGL ℝ γ) z = _; rw [UpperHalfPlane.denom, mapGL_coe_matrix]; simp [c, d]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz, hd]
  have hderiv := ((hmul.mul hS_at).congr_of_eventuallyEq hev).deriv
  simp only [Derivative.normalizedDerivOfComplex, hderiv, hw_eq, Function.comp_apply,
    UpperHalfPlane.ofComplex_apply]; ring

/-- The half-integral-weight Serre derivative preserves vector-valued modularity for $\rho_2$ and
raises the weight from $\kappa = m + 1/2$ to $\kappa + 2 = (m + 2) + 1/2$. -/
theorem serreHalf_transform {f : ZMod 4 → ℍ → ℂ} (hf : ∀ r, MDiff (f r))
    {γ : SL(2, ℤ)} {m : ℤ}
    (hf_trans : ∀ r τ, f r (γ • τ) = denom γ τ ^ m * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * f s τ)
    (r : ZMod 4) (τ : ℍ) :
    serreHalf ((m : ℂ) + 1 / 2) f r (γ • τ) =
      denom γ τ ^ (m + 2) * Complex.sqrt (denom γ τ) *
        ∑ s : ZMod 4, weilMatrix γ r s * serreHalf ((m : ℂ) + 1 / 2) f s τ := by
  set w : ℂ := denom γ τ; have hw0 : w ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  let S : ℍ → ℂ := ∑ s : ZMod 4, weilMatrix γ r s • f s
  have hS : MDiff S := MDifferentiable.sum fun s _ ↦ (hf s).const_smul _
  have hD_fγ : Derivative.normalizedDerivOfComplex (f r) (γ • τ) =
      w ^ (2 : ℤ) * Derivative.normalizedDerivOfComplex (fun z ↦ f r (γ • z)) τ := by
    have hD := congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k := 0) (hf r) (γ := γ)) τ
    have h0 : (f r ∣[(0 : ℤ)] γ) = fun z ↦ f r (γ • z) := by
      ext z; simp [ModularForm.SL_slash_apply]
    rw [h0] at hD; simp only [Pi.sub_apply, Int.cast_zero, zero_mul, sub_zero,
      ModularForm.SL_slash_apply, zpow_neg, show (0 : ℤ) + 2 = 2 by rfl] at hD
    change Derivative.normalizedDerivOfComplex (fun z ↦ f r (γ • z)) τ =
      Derivative.normalizedDerivOfComplex (f r) (γ • τ) * (w ^ (2 : ℤ))⁻¹ at hD
    rw [hD]; field_simp [hw0]
  have hfun_eq : (fun z ↦ f r (γ • z)) =
      fun z : ℍ ↦ denom γ z ^ m * Complex.sqrt (denom γ z) * S z := by
    ext z; rw [hf_trans r z]; simp [S, Finset.sum_apply, smul_eq_mul]
  have hD_rhs := hfun_eq ▸ normalizedDeriv_denom_zpow_sqrt γ m S hS τ
  have hE2_eq : EisensteinSeries.E2 (γ • τ) = w ^ (2 : ℤ) * (EisensteinSeries.E2 τ +
      12 * (2 * Real.pi * Complex.I)⁻¹ * ((γ 1 0 : ℂ) / w)) := by
    have hE := congrFun (EisensteinSeries.E2_slash_action γ) τ
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ModularForm.SL_slash_apply,
      EisensteinSeries.D2, riemannZeta_two, show denom γ τ = w from rfl] at hE
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 : EisensteinSeries.E2 (γ • τ) * (w ^ (2 : ℤ))⁻¹ =
        EisensteinSeries.E2 τ + 12 * (2 * Real.pi * Complex.I)⁻¹ * ((γ 1 0 : ℂ) / w) := by
      rw [← zpow_neg w 2, hE]; field_simp [hpi, Complex.I_ne_zero, hw0]; ring_nf
      rw [Complex.I_sq]; ring
    rw [← h1]; field_simp [hw0]
  have hDS : Derivative.normalizedDerivOfComplex S τ =
      ∑ s : ZMod 4, weilMatrix γ r s * Derivative.normalizedDerivOfComplex (f s) τ := by
    clear hfun_eq hD_rhs hD_fγ; dsimp only [S]
    induction (Finset.univ : Finset (ZMod 4)) using Finset.induction_on with
    | empty => simp [Derivative.normalizedDerivOfComplex]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Derivative.normalizedDerivOfComplex_add _ _ ((hf a).const_smul _)
          (MDifferentiable.sum fun b _ ↦ (hf b).const_smul _),
        Pi.add_apply, Derivative.normalizedDerivOfComplex_smul _ _ (hf a), Pi.smul_apply,
        smul_eq_mul, ih]
  rw [serreHalf_apply, Derivative.serreDerivative_apply, hD_fγ, hD_rhs, hE2_eq, hf_trans r τ, hDS]
  simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, serreHalf_apply,
    Derivative.serreDerivative_apply, Finset.mul_sum, show denom γ τ = w from rfl,
    show w ^ (m + 2) = w ^ (2 : ℤ) * w ^ m by rw [add_comm m 2, zpow_add₀ hw0],
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-! ### 2. Explicit Forms $A_0, A_1, A_2$, Numerators $N_0, N_2$, and $\mathcal P_0, \mathcal P_2$
-/

/-- The normalized level-one weight-$8$ Eisenstein series $E_8$. -/
abbrev E8Mod : ModularForm 𝒮ℒ 8 := ModularForm.E (by norm_num : 3 ≤ 8)
/-- The normalized level-one weight-$10$ Eisenstein series $E_{10}$. -/
abbrev E10Mod : ModularForm 𝒮ℒ 10 := ModularForm.E (by norm_num : 3 ≤ 10)
/-- Explicit definition of `E8Mod`. -/
theorem E8Mod_def : E8Mod = ModularForm.E (by norm_num : 3 ≤ 8) := rfl
/-- Explicit definition of `E10Mod`. -/
theorem E10Mod_def : E10Mod = ModularForm.E (by norm_num : 3 ≤ 10) := rfl

private lemma levelOne_eq_zero_of_coeff_zero {k : ℤ} (hk : k < 12) (f : ModularForm 𝒮ℒ k)
    (h0 : (UpperHalfPlane.qExpansion 1 f).coeff 0 = 0) : f = 0 := by
  ext τ
  have hd : CuspForm.discriminantEquiv (ModularForm.toCuspForm f h0) = 0 := by
    ext z; exact congrFun (ModularFormClass.levelOne_neg_weight_eq_zero (by omega) _) z
  have hm := ModularForm.discriminant_mul_discriminantEquiv_apply (ModularForm.toCuspForm f h0) τ
  rw [hd, zero_apply, mul_zero, ModularForm.toCuspForm_apply] at hm; exact hm.symm

/-- Level-one identity $E_8 = E_4^2$. -/
theorem E8Mod_eq_E4_sq (τ : ℍ) : E8Mod τ = E₄ τ ^ 2 := by
  let diff : ModularForm 𝒮ℒ 8 := E8Mod - ModularForm.mcast (by decide) (E₄.pow 2)
  have h0 : (UpperHalfPlane.qExpansion 1 diff).coeff 0 = 0 := by
    simp [diff, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, pow_two, PowerSeries.coeff_mul,
      -PowerSeries.coeff_zero_eq_constantCoeff,
      EisensteinSeries.E_qExpansion_coeff_zero _ ⟨4, rfl⟩,
      EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩]
  have hz := congrFun (congrArg DFunLike.coe
    (levelOne_eq_zero_of_coeff_zero (by norm_num) diff h0)) τ
  have hp : (E₄.pow 2) τ = E₄ τ ^ 2 := by simpa using congrFun (ModularForm.coe_pow E₄ 2) τ
  simpa [diff, sub_eq_zero, hp] using hz

/-- Level-one identity $E_{10} = E_4 E_6$. -/
theorem E10Mod_eq_E4_mul_E6 (τ : ℍ) : E10Mod τ = E₄ τ * E₆ τ := by
  let diff : ModularForm 𝒮ℒ 10 := E10Mod - ModularForm.mcast (by decide) (E₄.mul E₆)
  have h0 : (UpperHalfPlane.qExpansion 1 diff).coeff 0 = 0 := by
    simp [diff, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul,
      -PowerSeries.coeff_zero_eq_constantCoeff,
      EisensteinSeries.E_qExpansion_coeff_zero _ ⟨5, rfl⟩,
      EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
      EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  have hz := congrFun (congrArg DFunLike.coe
    (levelOne_eq_zero_of_coeff_zero (by norm_num) diff h0)) τ
  have hm : (E₄.mul E₆) τ = E₄ τ * E₆ τ := by simpa using congrFun (ModularForm.coe_mul E₄ E₆) τ
  simpa [diff, sub_eq_zero, hm] using hz

/-- The weight-$21/2$ vector-valued form $A_0 = E_{10} \boldsymbol\theta$. -/
@[expose] def A0Vec (r : ZMod 4) (τ : ℍ) : ℂ := E10Mod τ * thetaComp r τ
/-- The weight-$21/2$ vector-valued form $A_1 = E_8 \mathscr D_{1/2}\boldsymbol\theta$. -/
@[expose] def A1Vec (r : ZMod 4) (τ : ℍ) : ℂ := E8Mod τ * serreHalf (1 / 2) thetaComp r τ
/-- The weight-$21/2$ vector-valued form
$A_2 = E_6 \mathscr D_{5/2}\mathscr D_{1/2}\boldsymbol\theta$. -/
@[expose] def A2Vec (r : ZMod 4) (τ : ℍ) : ℂ :=
  E₆ τ * serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) r τ
/-- The weight-$21/2$ numerator $N_0 = \frac{11}{9} A_0 - 12 A_1 + 32 A_2$. -/
@[expose] def N0Vec (r : ZMod 4) (τ : ℍ) : ℂ :=
  (11 / 9 : ℂ) * A0Vec r τ - 12 * A1Vec r τ + 32 * A2Vec r τ
/-- The weight-$21/2$ numerator $N_2 = -\frac{1}{54} A_0 + \frac{2}{3} A_1 + \frac{16}{3} A_2$. -/
@[expose] def N2Vec (r : ZMod 4) (τ : ℍ) : ℂ :=
  (-1 / 54 : ℂ) * A0Vec r τ + (2 / 3 : ℂ) * A1Vec r τ + (16 / 3 : ℂ) * A2Vec r τ
/-- The weight-$-3/2$ weakly holomorphic vector-valued form $\mathcal P_0 = \Delta^{-1} N_0$. -/
@[expose] def Pcal0Vec (r : ZMod 4) (τ : ℍ) : ℂ := (CuspForm.discriminant τ)⁻¹ * N0Vec r τ
/-- The weight-$-3/2$ weakly holomorphic vector-valued form $\mathcal P_2 = \Delta^{-1} N_2$. -/
@[expose] def Pcal2Vec (r : ZMod 4) (τ : ℍ) : ℂ := (CuspForm.discriminant τ)⁻¹ * N2Vec r τ
/-- Explicit formula for `A0Vec`. -/
theorem A0Vec_def (r : ZMod 4) (τ : ℍ) : A0Vec r τ = E10Mod τ * thetaComp r τ := rfl
/-- Explicit formula for `A1Vec`. -/
theorem A1Vec_def (r : ZMod 4) (τ : ℍ) :
    A1Vec r τ = E8Mod τ * serreHalf (1 / 2) thetaComp r τ := rfl
/-- Explicit formula for `A2Vec`. -/
theorem A2Vec_def (r : ZMod 4) (τ : ℍ) :
    A2Vec r τ = E₆ τ * serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) r τ := rfl
/-- Explicit formula for `N0Vec`. -/
theorem N0Vec_def (r : ZMod 4) (τ : ℍ) :
    N0Vec r τ = (11 / 9 : ℂ) * A0Vec r τ - 12 * A1Vec r τ + 32 * A2Vec r τ := rfl
/-- Explicit formula for `N2Vec`. -/
theorem N2Vec_def (r : ZMod 4) (τ : ℍ) :
    N2Vec r τ = (-1 / 54 : ℂ) * A0Vec r τ + (2 / 3 : ℂ) * A1Vec r τ + (16 / 3 : ℂ) * A2Vec r τ :=
  rfl
/-- Explicit formula for `Pcal0Vec`. -/
theorem Pcal0Vec_def (r : ZMod 4) (τ : ℍ) :
    Pcal0Vec r τ = (CuspForm.discriminant τ)⁻¹ * N0Vec r τ := rfl
/-- Explicit formula for `Pcal2Vec`. -/
theorem Pcal2Vec_def (r : ZMod 4) (τ : ℍ) :
    Pcal2Vec r τ = (CuspForm.discriminant τ)⁻¹ * N2Vec r τ := rfl
/-- Identification $A_0 = E_4 E_6 \boldsymbol\theta$ via $E_{10} = E_4 E_6$. -/
theorem A0Vec_eq_E4_mul_E6 (r : ZMod 4) (τ : ℍ) :
    A0Vec r τ = E₄ τ * E₆ τ * thetaComp r τ := by rw [A0Vec, E10Mod_eq_E4_mul_E6]
/-- Identification $A_1 = E_4^2 \mathscr D_{1/2}\boldsymbol\theta$ via $E_8 = E_4^2$. -/
theorem A1Vec_eq_E4_sq (r : ZMod 4) (τ : ℍ) :
    A1Vec r τ = E₄ τ ^ 2 * serreHalf (1 / 2) thetaComp r τ := by rw [A1Vec, E8Mod_eq_E4_sq]
/-- Holomorphy of `A0Vec r` on $\mathbb{H}$. -/
theorem mdifferentiable_A0Vec (r : ZMod 4) : MDiff (A0Vec r) :=
  E10Mod.holo'.mul (mdifferentiable_thetaComp r)
/-- Holomorphy of `A1Vec r` on $\mathbb{H}$. -/
theorem mdifferentiable_A1Vec (r : ZMod 4) : MDiff (A1Vec r) :=
  E8Mod.holo'.mul (mdifferentiable_serreHalf (1 / 2) mdifferentiable_thetaComp r)
/-- Holomorphy of `A2Vec r` on $\mathbb{H}$. -/
theorem mdifferentiable_A2Vec (r : ZMod 4) : MDiff (A2Vec r) :=
  E₆.holo'.mul (mdifferentiable_serreHalf (5 / 2)
    (mdifferentiable_serreHalf (1 / 2) mdifferentiable_thetaComp) r)
/-- Holomorphy of `N0Vec r` on $\mathbb{H}$. -/
theorem mdifferentiable_N0Vec (r : ZMod 4) : MDiff (N0Vec r) :=
  ((mdifferentiable_const.mul (mdifferentiable_A0Vec r)).sub
    (mdifferentiable_const.mul (mdifferentiable_A1Vec r))).add
    (mdifferentiable_const.mul (mdifferentiable_A2Vec r))
/-- Holomorphy of `N2Vec r` on $\mathbb{H}$. -/
theorem mdifferentiable_N2Vec (r : ZMod 4) : MDiff (N2Vec r) :=
  ((mdifferentiable_const.mul (mdifferentiable_A0Vec r)).add
    (mdifferentiable_const.mul (mdifferentiable_A1Vec r))).add
    (mdifferentiable_const.mul (mdifferentiable_A2Vec r))

private lemma mdifferentiable_inv_discriminant :
    MDiff (fun τ : ℍ ↦ (CuspForm.discriminant τ)⁻¹) :=
  CuspForm.discriminant.holo'.inv fun τ ↦ by
    simpa [CuspForm.coe_discriminant] using ModularForm.discriminant_ne_zero τ

/-- Holomorphy of `Pcal0Vec r` on $\mathbb{H}$. -/
theorem mdifferentiable_Pcal0Vec (r : ZMod 4) : MDiff (Pcal0Vec r) :=
  mdifferentiable_inv_discriminant.mul (mdifferentiable_N0Vec r)
/-- Holomorphy of `Pcal2Vec r` on $\mathbb{H}$. -/
theorem mdifferentiable_Pcal2Vec (r : ZMod 4) : MDiff (Pcal2Vec r) :=
  mdifferentiable_inv_discriminant.mul (mdifferentiable_N2Vec r)

private lemma sl_smul_eq {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}
    [SlashInvariantFormClass F 𝒮ℒ k] (f : F) (γ : SL(2, ℤ)) (τ : ℍ) :
    f (γ • τ) = denom γ τ ^ k * f τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) f ⟨γ, rfl⟩ τ

private lemma serreHalf_one_half_transform (γ : SL(2, ℤ)) (r' : ZMod 4) (τ' : ℍ) :
    serreHalf (1 / 2) thetaComp r' (γ • τ') =
      denom γ τ' ^ (2 : ℤ) * Complex.sqrt (denom γ τ') *
        ∑ s : ZMod 4, weilMatrix γ r' s * serreHalf (1 / 2) thetaComp s τ' := by
  simpa [show ((0 : ℤ) : ℂ) + 1 / 2 = 1 / 2 by norm_num] using
    serreHalf_transform mdifferentiable_thetaComp (m := 0)
      (fun r₀ τ₀ ↦ by simpa using thetaComp_transform γ r₀ τ₀) r' τ'

/-- Weight-$21/2$ transformation of `A0Vec` under $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem A0Vec_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    A0Vec r (γ • τ) = denom γ τ ^ (10 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * A0Vec s τ := by
  simp only [A0Vec, sl_smul_eq E10Mod γ τ, thetaComp_transform, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by ring
/-- Weight-$21/2$ transformation of `A1Vec` under $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem A1Vec_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    A1Vec r (γ • τ) = denom γ τ ^ (10 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * A1Vec s τ := by
  simp only [A1Vec, sl_smul_eq E8Mod γ τ, serreHalf_one_half_transform, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [show (10 : ℤ) = 8 + 2 by rfl, zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ)]; ring
/-- Weight-$21/2$ transformation of `A2Vec` under $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem A2Vec_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    A2Vec r (γ • τ) = denom γ τ ^ (10 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * A2Vec s τ := by
  have h2 := serreHalf_transform (mdifferentiable_serreHalf (1 / 2) mdifferentiable_thetaComp)
    (m := 2) (serreHalf_one_half_transform γ) r τ
  rw [show ((2 : ℤ) : ℂ) + 1 / 2 = (5 / 2 : ℂ) by norm_num,
    show (2 : ℤ) + 2 = (4 : ℤ) by rfl] at h2
  simp only [A2Vec, sl_smul_eq E₆ γ τ, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [show (10 : ℤ) = 6 + 4 by rfl, zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ)]; ring

private lemma comb3_transform {c0 c1 c2 : ℂ} {f0 f1 f2 : ZMod 4 → ℍ → ℂ} {γ : SL(2, ℤ)}
    {m : ℤ} {r : ZMod 4} {τ : ℍ}
    (h0 : f0 r (γ • τ) = denom γ τ ^ m * Complex.sqrt (denom γ τ) * ∑ s, weilMatrix γ r s * f0 s τ)
    (h1 : f1 r (γ • τ) = denom γ τ ^ m * Complex.sqrt (denom γ τ) * ∑ s, weilMatrix γ r s * f1 s τ)
    (h2 : f2 r (γ • τ) = denom γ τ ^ m * Complex.sqrt (denom γ τ) *
      ∑ s, weilMatrix γ r s * f2 s τ) :
    c0 * f0 r (γ • τ) + c1 * f1 r (γ • τ) + c2 * f2 r (γ • τ) =
      denom γ τ ^ m * Complex.sqrt (denom γ τ) *
        ∑ s : ZMod 4, weilMatrix γ r s * (c0 * f0 s τ + c1 * f1 s τ + c2 * f2 s τ) := by
  rw [h0, h1, h2]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Weight-$21/2$ transformation of `N0Vec` under $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem N0Vec_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    N0Vec r (γ • τ) = denom γ τ ^ (10 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * N0Vec s τ := by
  simpa [N0Vec, sub_eq_add_neg] using comb3_transform (c0 := 11 / 9) (c1 := -12) (c2 := 32)
    (A0Vec_transform γ r τ) (A1Vec_transform γ r τ) (A2Vec_transform γ r τ)
/-- Weight-$21/2$ transformation of `N2Vec` under $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem N2Vec_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    N2Vec r (γ • τ) = denom γ τ ^ (10 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * N2Vec s τ :=
  comb3_transform (A0Vec_transform γ r τ) (A1Vec_transform γ r τ) (A2Vec_transform γ r τ)

private lemma div_disc_transform {N : ZMod 4 → ℍ → ℂ} {γ : SL(2, ℤ)} {r : ZMod 4} {τ : ℍ}
    (hN : N r (γ • τ) = denom γ τ ^ (10 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * N s τ) :
    (CuspForm.discriminant (γ • τ))⁻¹ * N r (γ • τ) =
      denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) *
        ∑ s : ZMod 4, weilMatrix γ r s * ((CuspForm.discriminant τ)⁻¹ * N s τ) := by
  rw [sl_smul_eq CuspForm.discriminant γ τ, mul_inv, ← zpow_neg (denom γ τ) 12, hN]
  simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
    rw [show (-2 : ℤ) = -12 + 10 by rfl, zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ)]; ring

/-- Weight-$-3/2$ transformation of `Pcal0Vec` under $\mathrm{SL}_2(\mathbb{Z})$ for $\rho_2$. -/
theorem Pcal0Vec_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    Pcal0Vec r (γ • τ) = denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * Pcal0Vec s τ :=
  div_disc_transform (N0Vec_transform γ r τ)
/-- Weight-$-3/2$ transformation of `Pcal2Vec` under $\mathrm{SL}_2(\mathbb{Z})$ for $\rho_2$. -/
theorem Pcal2Vec_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    Pcal2Vec r (γ • τ) = denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * Pcal2Vec s τ :=
  div_disc_transform (N2Vec_transform γ r τ)

private lemma A012_neg (r : ZMod 4) (τ : ℍ) :
    A0Vec (-r) τ = A0Vec r τ ∧ A1Vec (-r) τ = A1Vec r τ ∧ A2Vec (-r) τ = A2Vec r τ := by
  have h1 := serreHalf_neg (1 / 2) thetaComp_neg
  exact ⟨by rw [A0Vec, thetaComp_neg, A0Vec], by rw [A1Vec, h1 r τ, A1Vec],
    by rw [A2Vec, serreHalf_neg (5 / 2) h1 r τ, A2Vec]⟩

/-- Even symmetry $\mathcal P_0(-r) = \mathcal P_0(r)$. -/
theorem Pcal0Vec_neg (r : ZMod 4) : Pcal0Vec (-r) = Pcal0Vec r := by
  ext τ; obtain ⟨h0, h1, h2⟩ := A012_neg r τ; simp [Pcal0Vec, N0Vec, h0, h1, h2]
/-- Component equality $\mathcal P_0(3) = \mathcal P_0(1)$. -/
theorem Pcal0Vec_three : Pcal0Vec 3 = Pcal0Vec 1 := by
  simpa [show -(1 : ZMod 4) = 3 by decide] using Pcal0Vec_neg 1
/-- Even symmetry $\mathcal P_2(-r) = \mathcal P_2(r)$. -/
theorem Pcal2Vec_neg (r : ZMod 4) : Pcal2Vec (-r) = Pcal2Vec r := by
  ext τ; obtain ⟨h0, h1, h2⟩ := A012_neg r τ; simp [Pcal2Vec, N2Vec, h0, h1, h2]
/-- Component equality $\mathcal P_2(3) = \mathcal P_2(1)$. -/
theorem Pcal2Vec_three : Pcal2Vec 3 = Pcal2Vec 1 := by
  simpa [show -(1 : ZMod 4) = 3 by decide] using Pcal2Vec_neg 1

/-! ### 3. Formal $q^{1/8}$-Series and Convergent Expansions on $\mathbb{H}$ -/

/-- Formal $q^{1/8}$-Euler differential operator $D = q \frac{d}{dq}$:
$\bigl[q^{n/8}\bigr](D f) = \frac{n}{8} \bigl[q^{n/8}\bigr] f$. -/
@[expose] def D8Series (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ((n : ℚ) / 8) * f.coeff n
/-- Explicit formula for `D8Series`. -/
theorem D8Series_def (f : PowerSeries ℚ) :
    D8Series f = PowerSeries.mk fun n ↦ ((n : ℚ) / 8) * f.coeff n := rfl
/-- Coefficient formula for `D8Series`. -/
@[simp] theorem coeff_D8Series (f : PowerSeries ℚ) (n : ℕ) :
    (D8Series f).coeff n = ((n : ℚ) / 8) * f.coeff n := by rw [D8Series, PowerSeries.coeff_mk]

private lemma D8Series_eq_smul (f : PowerSeries ℚ) : D8Series f = (1 / 8 : ℚ) • DSeries f := by
  ext n; simp; ring
private lemma D8Series_sub (f g : PowerSeries ℚ) : D8Series (f - g) = D8Series f - D8Series g := by
  ext n; simp [mul_sub]
private lemma D8Series_smul (c : ℚ) (f : PowerSeries ℚ) : D8Series (c • f) = c • D8Series f := by
  ext n; simp [mul_left_comm]
private lemma D8Series_mul (f g : PowerSeries ℚ) :
    D8Series (f * g) = D8Series f * g + f * D8Series g := by
  simp only [D8Series_eq_smul, DSeries_mul, smul_add, smul_mul_assoc, mul_smul_comm]
private lemma D8Series_expand (g : PowerSeries ℚ) :
    D8Series (PowerSeries.expand 8 (by decide) g) =
      PowerSeries.expand 8 (by decide) (DSeries g) := by
  ext n; by_cases hn : 8 ∣ n
  · obtain ⟨m, rfl⟩ := hn; simp [PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd _ _ _ hn]

/-- Rational formal $q$-series for the weight-$2$ Eisenstein series $E_2$. -/
def E2SeriesRat : PowerSeries ℚ := 1 - 24 * TauCeti.divisorSumSeries 1
/-- Rational formal $q$-series for the weight-$4$ Eisenstein series $E_4$. -/
def E4SeriesRat : PowerSeries ℚ := 1 + 240 * TauCeti.divisorSumSeries 3
/-- Rational formal $q$-series for the weight-$6$ Eisenstein series $E_6$. -/
def E6SeriesRat : PowerSeries ℚ := 1 - 504 * TauCeti.divisorSumSeries 5
/-- Rational formal $q^{1/8}$-series for the $r$-th component $\theta_r$ of the unary theta
vector. -/
@[expose] def thetaSeriesRat (r : ZMod 4) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ if m = 0 then (if r = 0 then 1 else 0)
    else if Nat.sqrt m * Nat.sqrt m = m then (if (Nat.sqrt m : ZMod 4) = r then 1 else 0) +
      (if (-(Nat.sqrt m : ℤ) : ZMod 4) = r then 1 else 0) else 0
/-- Explicit formula for `thetaSeriesRat`. -/
theorem thetaSeriesRat_def (r : ZMod 4) : thetaSeriesRat r = PowerSeries.mk fun m ↦
    if m = 0 then (if r = 0 then 1 else 0) else if Nat.sqrt m * Nat.sqrt m = m then
      (if (Nat.sqrt m : ZMod 4) = r then 1 else 0) +
        (if (-(Nat.sqrt m : ℤ) : ZMod 4) = r then 1 else 0) else 0 := rfl
/-- Formal $q^{1/8}$-Serre derivative $\mathscr D_\kappa f = D f - \frac{\kappa}{12} E_2 f$. -/
def serreHalfSeriesRat (κ : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  D8Series f - (κ / 12) • (PowerSeries.expand 8 (by decide) E2SeriesRat * f)
/-- Rational formal $q^{1/8}$-series for the $r$-th component of
$A_0 = E_4 E_6 \boldsymbol\theta$. -/
def A0SeriesRat (r : ZMod 4) : PowerSeries ℚ :=
  PowerSeries.expand 8 (by decide) (E4SeriesRat * E6SeriesRat) * thetaSeriesRat r
/-- Rational formal $q^{1/8}$-series for the $r$-th component of
$A_1 = E_4^2 \mathscr D_{1/2}\boldsymbol\theta$. -/
def A1SeriesRat (r : ZMod 4) : PowerSeries ℚ :=
  PowerSeries.expand 8 (by decide) (E4SeriesRat ^ 2) *
    serreHalfSeriesRat (1 / 2) (thetaSeriesRat r)
/-- Rational formal $q^{1/8}$-series for the $r$-th component of
$A_2 = E_6 \mathscr D_{5/2}\mathscr D_{1/2}\boldsymbol\theta$. -/
def A2SeriesRat (r : ZMod 4) : PowerSeries ℚ :=
  PowerSeries.expand 8 (by decide) E6SeriesRat *
    serreHalfSeriesRat (5 / 2) (serreHalfSeriesRat (1 / 2) (thetaSeriesRat r))
/-- Rational formal $q^{1/8}$-series for the $r$-th component of the numerator $N_0$. -/
def N0SeriesRat (r : ZMod 4) : PowerSeries ℚ :=
  (11 / 9 : ℚ) • A0SeriesRat r - (12 : ℚ) • A1SeriesRat r + (32 : ℚ) • A2SeriesRat r
/-- Rational formal $q^{1/8}$-series for the $r$-th component of the numerator $N_2$. -/
def N2SeriesRat (r : ZMod 4) : PowerSeries ℚ :=
  (-1 / 54 : ℚ) • A0SeriesRat r + (2 / 3 : ℚ) • A1SeriesRat r + (16 / 3 : ℚ) • A2SeriesRat r
/-- Rational formal $q^{1/8}$-series for $q \mathcal P_{0, r} = (q / \Delta) N_{0, r}$. -/
def P0ShiftedSeriesRat (r : ZMod 4) : PowerSeries ℚ :=
  PowerSeries.expand 8 (by decide) ModularForm.yauZaslowSeries * N0SeriesRat r
/-- Rational formal $q^{1/8}$-series for $q \mathcal P_{2, r} = (q / \Delta) N_{2, r}$. -/
def P2ShiftedSeriesRat (r : ZMod 4) : PowerSeries ℚ :=
  PowerSeries.expand 8 (by decide) ModularForm.yauZaslowSeries * N2SeriesRat r
/-- The $q^{n/8}$-coefficient $a_0(n, r)$ of $\mathcal P_{0, r}$. -/
@[expose] def a0Coeff (n : ℤ) (r : ZMod 4) : ℚ :=
  if n < -8 then 0 else (P0ShiftedSeriesRat r).coeff (n + 8).toNat
/-- The $q^{n/8}$-coefficient $a_2(n, r)$ of $\mathcal P_{2, r}$. -/
@[expose] def a2Coeff (n : ℤ) (r : ZMod 4) : ℚ :=
  if n < -8 then 0 else (P2ShiftedSeriesRat r).coeff (n + 8).toNat
/-- Explicit formula for `a0Coeff`. -/
theorem a0Coeff_def (n : ℤ) (r : ZMod 4) :
    a0Coeff n r = if n < -8 then 0 else (P0ShiftedSeriesRat r).coeff (n + 8).toNat := rfl
/-- Explicit formula for `a2Coeff`. -/
theorem a2Coeff_def (n : ℤ) (r : ZMod 4) :
    a2Coeff n r = if n < -8 then 0 else (P2ShiftedSeriesRat r).coeff (n + 8).toNat := rfl

private structure IsNice (p : ℝ) (f : ℍ → ℂ) : Prop where
  per : Function.Periodic (f ∘ ofComplex) p
  holo : MDiff f
  bdd : IsBoundedAtImInfty f

private lemma IsNice.analyticAt {p : ℝ} {f : ℍ → ℂ} (hp : 0 < p) (hf : IsNice p f) :
    AnalyticAt ℂ (cuspFunction p f) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero hp hf.per hf.holo hf.bdd
private lemma IsNice.toEight {f : ℍ → ℂ} (hf : IsNice 1 f) : IsNice 8 f :=
  ⟨by simpa using hf.per.nat_mul 8, hf.holo, hf.bdd⟩
private lemma IsNice.of_mf {k : ℤ} (f : ModularForm 𝒮ℒ k) : IsNice 1 f :=
  ⟨by simpa using SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL,
    f.holo', ModularFormClass.bdd_at_infty f⟩
private lemma IsNice.mul {p : ℝ} {f g : ℍ → ℂ} (hf : IsNice p f) (hg : IsNice p g) :
    IsNice p (f * g) := ⟨hf.per.mul hg.per, hf.holo.mul hg.holo, hf.bdd.mul hg.bdd⟩
private lemma IsNice.add {p : ℝ} {f g : ℍ → ℂ} (hf : IsNice p f) (hg : IsNice p g) :
    IsNice p (f + g) := ⟨hf.per.add hg.per, hf.holo.add hg.holo, hf.bdd.add hg.bdd⟩
private lemma IsNice.sub {p : ℝ} {f g : ℍ → ℂ} (hf : IsNice p f) (hg : IsNice p g) :
    IsNice p (f - g) := ⟨hf.per.sub hg.per, hf.holo.sub hg.holo, hf.bdd.sub hg.bdd⟩
private lemma IsNice.smul {p : ℝ} (c : ℂ) {f : ℍ → ℂ} (hf : IsNice p f) : IsNice p (c • f) :=
  ⟨hf.per.smul c, mdifferentiable_const.mul hf.holo,
    (Filter.const_boundedAtFilter atImInfty c).mul hf.bdd⟩
private lemma isNice1_E2 : IsNice 1 EisensteinSeries.E2 :=
  ⟨by simpa using EisensteinSeries.E2_periodic, E2_mdifferentiable,
    EisensteinSeries.isBoundedAtImInfty_E2⟩

private lemma isNice8_normalizedDeriv {f : ℍ → ℂ} (hf : IsNice 8 f) :
    IsNice 8 (Derivative.normalizedDerivOfComplex f) := by
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_,
    Derivative.normalizedDerivOfComplex_mdifferentiable hf.holo,
    Derivative.isBoundedAtImInfty_normalizedDerivOfComplex hf.holo hf.bdd⟩
  have hper' : (fun z : ℂ ↦ (f ∘ ofComplex) (z + 8)) = f ∘ ofComplex := funext hf.per
  have hder : deriv (f ∘ ofComplex) ((τ : ℂ) + 8) = deriv (f ∘ ofComplex) (τ : ℂ) := by
    simpa only [deriv_comp_add_const] using congrArg (fun g : ℂ → ℂ ↦ deriv g (τ : ℂ)) hper'
  simp [Derivative.normalizedDerivOfComplex, UpperHalfPlane.coe_vadd, hder, add_comm]
private lemma isNice8_serre (κ : ℂ) {f : ℍ → ℂ} (hf : IsNice 8 f) :
    IsNice 8 (Derivative.serreDerivative κ f) := by
  have hfun : Derivative.serreDerivative κ f =
      Derivative.normalizedDerivOfComplex f - (κ * 12⁻¹) • (EisensteinSeries.E2 * f) := by
    ext z; simp [Derivative.serreDerivative_apply, mul_assoc]
  exact hfun ▸ (isNice8_normalizedDeriv hf).sub ((isNice1_E2.toEight.mul hf).smul _)
private lemma isNice1_invDeltaQ :
    IsNice 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ * (CuspForm.discriminant τ)⁻¹) := by
  refine ⟨fun z ↦ ?_,
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul
      mdifferentiable_inv_discriminant,
    UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos
      (c := fun m ↦ (AlgebraicGeometry.yauZaslowCount m : ℂ)) fun τ ↦ ?_⟩
  · simpa [Function.comp_apply, Complex.ofReal_one] using congrArg₂ (fun x y ↦ x * y⁻¹)
      (TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := 1) z)
      (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
        one_mem_strictPeriods_SL z)
  · have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
    refine ((ModularForm.hasSum_inv_discriminant_yauZaslow τ).mul_left _).congr_fun fun m ↦ ?_
    simp only [smul_eq_mul, zpow_sub₀ hq, zpow_natCast, zpow_one]; field_simp [hq]
private lemma qExpansion_eight_of_one {f : ℍ → ℂ} (hf : IsNice 1 f) :
    UpperHalfPlane.qExpansion 8 f =
      PowerSeries.expand 8 (by decide) (UpperHalfPlane.qExpansion 1 f) := by
  ext n; refine (TauCeti.UpperHalfPlane.qExpansion_coeff_unique (h := 8) (by norm_num)
    (hf.toEight.analyticAt (by norm_num))
    (c := fun m ↦ (PowerSeries.expand 8 (by decide) (UpperHalfPlane.qExpansion 1 f)).coeff m)
    (fun τ ↦ ?_) n).symm
  rw [← (mul_right_injective₀ (by decide : 8 ≠ 0)).hasSum_iff]
  · exact (UpperHalfPlane.hasSum_qExpansion one_pos hf.per hf.holo hf.bdd τ).congr_fun fun m ↦ by
      simp [Function.comp_apply, PowerSeries.coeff_expand_mul, ← q8_pow_eight, ← pow_mul, q8_def]
  · exact fun m hm ↦ by
      simp [PowerSeries.coeff_expand_of_not_dvd _ _ _ fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩]
private lemma qExpansion_eight_normalizedDeriv {f : ℍ → ℂ} (hf : IsNice 8 f) :
    UpperHalfPlane.qExpansion 8 (Derivative.normalizedDerivOfComplex f) =
      (1 / 8 : ℂ) • (PowerSeries.X * PowerSeries.derivative (UpperHalfPlane.qExpansion 8 f)) := by
  let s8 (τ : ℍ) : ℍ := TauCeti.scaleGL 8 • τ
  have hs8_coe (τ : ℍ) : (s8 τ : ℂ) = 8 * (τ : ℂ) := TauCeti.coe_scaleGL_smul τ
  have hs8_im (τ : ℍ) : (s8 τ).im = 8 * τ.im := by
    change (s8 τ : ℂ).im = 8 * τ.im; rw [hs8_coe]; simp [Complex.mul_im]
  have q8_to_q1 : ∀ {h : ℍ → ℂ}, IsNice 8 h → IsNice 1 (fun τ ↦ h (s8 τ)) ∧
      UpperHalfPlane.qExpansion 1 (fun τ ↦ h (s8 τ)) = UpperHalfPlane.qExpansion 8 h := by
    intro h hh; let g := fun τ : ℍ ↦ h (s8 τ)
    have hg : IsNice 1 g :=
      ⟨UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
          have him : 0 < ((s8 τ : ℂ) + 8).im := by simp [(s8 τ).im_pos]
          have h1 : s8 ((1 : ℝ) +ᵥ τ) = ofComplex ((s8 τ : ℂ) + 8) := by
            rw [ofComplex_apply_of_im_pos him]; ext
            change (s8 ((1 : ℝ) +ᵥ τ) : ℂ) = (s8 τ : ℂ) + 8
            rw [hs8_coe, hs8_coe, UpperHalfPlane.coe_vadd]; simp [mul_add, add_comm]
          change h (s8 ((1 : ℝ) +ᵥ τ)) = h (s8 τ); rw [h1, ← ofComplex_apply (s8 τ)]
          simpa [Function.comp_apply, Complex.ofReal_ofNat] using hh.per (s8 τ : ℂ),
        hh.holo.comp (mdifferentiable_smul (TauCeti.val_det_scaleGL_pos (d := 8))),
        hh.bdd.comp_tendsto <| Filter.tendsto_comap_iff.mpr <| by
          rw [UpperHalfPlane.atImInfty]; simpa [Function.comp_def, hs8_im] using
            (Filter.tendsto_comap (f := UpperHalfPlane.im)).const_mul_atTop
              (by norm_num : (0 : ℝ) < 8)⟩
    refine ⟨hg, ?_⟩; ext m
    refine (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos (hg.analyticAt one_pos)
      (c := fun k ↦ (UpperHalfPlane.qExpansion 8 h).coeff k) (fun τ ↦ ?_) m).symm
    refine (UpperHalfPlane.hasSum_qExpansion (by norm_num : (0 : ℝ) < 8) hh.per hh.holo hh.bdd
      (s8 τ)).congr_fun fun k ↦ ?_
    rw [show Function.Periodic.qParam 8 (s8 τ : ℂ) = Function.Periodic.qParam 1 (τ : ℂ) by
      simp [Function.Periodic.qParam, hs8_coe]; ring_nf]
  obtain ⟨hg, hq18⟩ := q8_to_q1 hf
  obtain ⟨hD, hqD⟩ := q8_to_q1 (isNice8_normalizedDeriv hf)
  have hDg : Derivative.normalizedDerivOfComplex (fun τ ↦ f (s8 τ)) =
      (8 : ℂ) • fun τ ↦ Derivative.normalizedDerivOfComplex f (s8 τ) := by
    ext τ
    have hev : ((fun τ ↦ f (s8 τ)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        fun w ↦ (f ∘ ofComplex) (8 * w) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw, ← hs8_coe ⟨w, hw⟩]
    have hf_at : HasDerivAt (f ∘ ofComplex)
        (deriv (f ∘ ofComplex) (8 * (τ : ℂ))) (8 * (τ : ℂ)) := by
      rw [← hs8_coe]; exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hf.holo (s8 τ))).hasDerivAt
    have hd := ((hf_at.comp (τ : ℂ)
      (by simpa using (hasDerivAt_id (τ : ℂ)).const_mul 8)).congr_of_eventuallyEq hev).deriv
    simp [Derivative.normalizedDerivOfComplex, hd, hs8_coe]; ring
  have hD1 := ModularForm.qExpansion_normalizedDerivOfComplex hg.per hg.holo hg.bdd
  rw [hq18, hDg, UpperHalfPlane.qExpansion_smul (hD.analyticAt one_pos)] at hD1
  rw [← hqD, ← hD1, smul_smul]; norm_num
private lemma map_E_seriesRat :
    E2SeriesRat.map (algebraMap ℚ ℂ) = UpperHalfPlane.qExpansion 1 EisensteinSeries.E2 ∧
    E4SeriesRat.map (algebraMap ℚ ℂ) = UpperHalfPlane.qExpansion 1 E₄ ∧
    E6SeriesRat.map (algebraMap ℚ ℂ) = UpperHalfPlane.qExpansion 1 E₆ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext n <;> rw [PowerSeries.coeff_map]
  · rw [E2SeriesRat, ModularForm.qExpansion_E2]
    simp [PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]; split_ifs <;> simp
  · rw [E4SeriesRat, TauCeti.ModularForm.qExpansion_E₄_eq, PowerSeries.coeff_map]
    simp [PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]; split_ifs <;> simp
  · rw [E6SeriesRat, TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map]
    simp [PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]; split_ifs <;> simp
private lemma map_thetaSeriesRat (r : ZMod 4) :
    (thetaSeriesRat r).map (algebraMap ℚ ℂ) = UpperHalfPlane.qExpansion 8 (thetaComp r) := by
  ext m; rw [PowerSeries.coeff_map, thetaSeriesRat, PowerSeries.coeff_mk,
    qExpansion_eight_thetaComp_coeff, thetaCoeff_def]; split_ifs <;> norm_num
private lemma map_D8Series (F : PowerSeries ℚ) : (D8Series F).map (algebraMap ℚ ℂ) =
    (1 / 8 : ℂ) • (PowerSeries.X * PowerSeries.derivative (F.map (algebraMap ℚ ℂ))) := by
  ext m; rcases m with _ | m
  · simp [PowerSeries.coeff_map]
  · simp [PowerSeries.coeff_map, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; ring
private lemma map_smul_rat_complex (c : ℚ) (F : PowerSeries ℚ) :
    (c • F).map (algebraMap ℚ ℂ) = (c : ℂ) • F.map (algebraMap ℚ ℂ) := by
  ext n; simp [PowerSeries.coeff_map]
private lemma qExpansion_eight_serreHalf {f : ℍ → ℂ} {F : PowerSeries ℚ} (hf : IsNice 8 f)
    (hq : UpperHalfPlane.qExpansion 8 f = F.map (algebraMap ℚ ℂ)) (κ : ℚ) :
    UpperHalfPlane.qExpansion 8 (Derivative.serreDerivative (κ : ℂ) f) =
      (serreHalfSeriesRat κ F).map (algebraMap ℚ ℂ) := by
  have hfun : Derivative.serreDerivative (κ : ℂ) f =
      Derivative.normalizedDerivOfComplex f - ((κ : ℂ) * 12⁻¹) • (EisensteinSeries.E2 * f) := by
    ext z; simp [Derivative.serreDerivative_apply, mul_assoc]
  rw [hfun, UpperHalfPlane.qExpansion_sub ((isNice8_normalizedDeriv hf).analyticAt (by norm_num))
      (((isNice1_E2.toEight.mul hf).smul _).analyticAt (by norm_num)),
    UpperHalfPlane.qExpansion_smul ((isNice1_E2.toEight.mul hf).analyticAt (by norm_num)),
    UpperHalfPlane.qExpansion_mul (isNice1_E2.toEight.analyticAt (by norm_num))
      (hf.analyticAt (by norm_num)),
    qExpansion_eight_normalizedDeriv hf, hq, qExpansion_eight_of_one isNice1_E2,
    ← map_E_seriesRat.1, ← map_D8Series F, serreHalfSeriesRat, map_sub, map_smul_rat_complex,
    map_mul, PowerSeries.map_expand]
  simp [Rat.cast_ofNat, div_eq_mul_inv]
private lemma serreHalf_theta_nice_and_qExp (r : ZMod 4) :
    (IsNice 8 (serreHalf (1 / 2) thetaComp r) ∧
      UpperHalfPlane.qExpansion 8 (serreHalf (1 / 2) thetaComp r) =
        (serreHalfSeriesRat (1 / 2) (thetaSeriesRat r)).map (algebraMap ℚ ℂ)) ∧
    (IsNice 8 (serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) r) ∧
      UpperHalfPlane.qExpansion 8 (serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) r) =
        (serreHalfSeriesRat (5 / 2) (serreHalfSeriesRat (1 / 2) (thetaSeriesRat r))).map
          (algebraMap ℚ ℂ)) := by
  have hth : IsNice 8 (thetaComp r) :=
    ⟨thetaComp_periodic_eight r, mdifferentiable_thetaComp r, isBoundedAtImInfty_thetaComp r⟩
  have he1 : serreHalf (1 / 2) thetaComp r =
      Derivative.serreDerivative ((1 / 2 : ℚ) : ℂ) (thetaComp r) := by
    ext z; rw [serreHalf_def]; norm_num
  have hs1n : IsNice 8 (serreHalf (1 / 2) thetaComp r) := he1 ▸ isNice8_serre _ hth
  have hs1 : UpperHalfPlane.qExpansion 8 (serreHalf (1 / 2) thetaComp r) =
      (serreHalfSeriesRat (1 / 2) (thetaSeriesRat r)).map (algebraMap ℚ ℂ) :=
    he1 ▸ qExpansion_eight_serreHalf hth (map_thetaSeriesRat r).symm (1 / 2)
  have he2 : serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) r =
      Derivative.serreDerivative ((5 / 2 : ℚ) : ℂ) (serreHalf (1 / 2) thetaComp r) := by
    ext z; rw [serreHalf_def]; norm_num
  exact ⟨⟨hs1n, hs1⟩, he2 ▸ isNice8_serre _ hs1n,
    he2 ▸ qExpansion_eight_serreHalf hs1n hs1 (5 / 2)⟩
private lemma map_A_series (r : ZMod 4) :
    (IsNice 8 (A0Vec r) ∧ UpperHalfPlane.qExpansion 8 (A0Vec r) =
      (A0SeriesRat r).map (algebraMap ℚ ℂ)) ∧
    (IsNice 8 (A1Vec r) ∧ UpperHalfPlane.qExpansion 8 (A1Vec r) =
      (A1SeriesRat r).map (algebraMap ℚ ℂ)) ∧
    (IsNice 8 (A2Vec r) ∧ UpperHalfPlane.qExpansion 8 (A2Vec r) =
      (A2SeriesRat r).map (algebraMap ℚ ℂ)) := by
  obtain ⟨-, hE4, hE6⟩ := map_E_seriesRat
  obtain ⟨⟨hs1n, hs1⟩, ⟨hs2n, hs2⟩⟩ := serreHalf_theta_nice_and_qExp r
  have h4n := (IsNice.of_mf E₄).toEight; have h6n := (IsNice.of_mf E₆).toEight
  have hth : IsNice 8 (thetaComp r) :=
    ⟨thetaComp_periodic_eight r, mdifferentiable_thetaComp r, isBoundedAtImInfty_thetaComp r⟩
  have hq4 : UpperHalfPlane.qExpansion 8 E₄ =
      (PowerSeries.expand 8 (by decide) E4SeriesRat).map (algebraMap ℚ ℂ) := by
    rw [qExpansion_eight_of_one (IsNice.of_mf E₄), ← hE4, PowerSeries.map_expand]
  have hq6 : UpperHalfPlane.qExpansion 8 E₆ =
      (PowerSeries.expand 8 (by decide) E6SeriesRat).map (algebraMap ℚ ℂ) := by
    rw [qExpansion_eight_of_one (IsNice.of_mf E₆), ← hE6, PowerSeries.map_expand]
  have hA0_eq : A0Vec r = (⇑E₄ * ⇑E₆) * thetaComp r := by ext z; simp [A0Vec_eq_E4_mul_E6]
  have hA1_eq : A1Vec r = (⇑E₄ * ⇑E₄) * serreHalf (1 / 2) thetaComp r := by
    ext z; simp [A1Vec_eq_E4_sq, pow_two]
  have hA2_eq : A2Vec r = ⇑E₆ * serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) r := by
    ext z; simp [A2Vec]
  refine ⟨⟨hA0_eq ▸ (h4n.mul h6n).mul hth, ?_⟩,
    ⟨hA1_eq ▸ (h4n.mul h4n).mul hs1n, ?_⟩, ⟨hA2_eq ▸ h6n.mul hs2n, ?_⟩⟩
  · rw [hA0_eq, UpperHalfPlane.qExpansion_mul ((h4n.mul h6n).analyticAt (by norm_num))
        (hth.analyticAt (by norm_num)),
      UpperHalfPlane.qExpansion_mul (h4n.analyticAt (by norm_num)) (h6n.analyticAt (by norm_num)),
      hq4, hq6, ← map_thetaSeriesRat r, A0SeriesRat, map_mul, map_mul, map_mul]
  · rw [hA1_eq, UpperHalfPlane.qExpansion_mul ((h4n.mul h4n).analyticAt (by norm_num))
        (hs1n.analyticAt (by norm_num)),
      UpperHalfPlane.qExpansion_mul (h4n.analyticAt (by norm_num)) (h4n.analyticAt (by norm_num)),
      hq4, hs1, A1SeriesRat, map_mul, pow_two, map_mul, map_mul]
  · rw [hA2_eq, UpperHalfPlane.qExpansion_mul (h6n.analyticAt (by norm_num))
        (hs2n.analyticAt (by norm_num)), hq6, hs2, A2SeriesRat, map_mul]
private lemma hasSum_q8_Pcal_of {c0 c1 c2 : ℚ} {Nvec Pvec : ℍ → ℂ}
    {Nser Pser : PowerSeries ℚ} (r : ZMod 4) (τ : ℍ)
    (hN : Nvec = (c0 : ℂ) • A0Vec r + (c1 : ℂ) • A1Vec r + (c2 : ℂ) • A2Vec r)
    (hNser : Nser = c0 • A0SeriesRat r + c1 • A1SeriesRat r + c2 • A2SeriesRat r)
    (hP : ∀ z, Pvec z = (CuspForm.discriminant z)⁻¹ * Nvec z)
    (hPser : Pser = PowerSeries.expand 8 (by decide) ModularForm.yauZaslowSeries * Nser) :
    HasSum (fun m : ℕ ↦ (Pser.coeff m : ℂ) * q8 τ ^ m) (Function.Periodic.qParam 1 τ * Pvec τ) := by
  obtain ⟨⟨hn0, hq0⟩, ⟨hn1, hq1⟩, ⟨hn2, hq2⟩⟩ := map_A_series r
  have hNn : IsNice 8 Nvec := hN ▸ ((hn0.smul _).add (hn1.smul _)).add (hn2.smul _)
  have hNq : UpperHalfPlane.qExpansion 8 Nvec = Nser.map (algebraMap ℚ ℂ) := by
    rw [hN, UpperHalfPlane.qExpansion_add (((hn0.smul _).add (hn1.smul _)).analyticAt (by norm_num))
        ((hn2.smul _).analyticAt (by norm_num)),
      UpperHalfPlane.qExpansion_add ((hn0.smul _).analyticAt (by norm_num))
        ((hn1.smul _).analyticAt (by norm_num)),
      UpperHalfPlane.qExpansion_smul (hn0.analyticAt (by norm_num)),
      UpperHalfPlane.qExpansion_smul (hn1.analyticAt (by norm_num)),
      UpperHalfPlane.qExpansion_smul (hn2.analyticAt (by norm_num)),
      hq0, hq1, hq2, hNser, map_add, map_add,
      map_smul_rat_complex, map_smul_rat_complex, map_smul_rat_complex]
  have hqYZ : UpperHalfPlane.qExpansion 8
      (fun z : ℍ ↦ Function.Periodic.qParam 1 z * (CuspForm.discriminant z)⁻¹) =
      (PowerSeries.expand 8 (by decide) ModularForm.yauZaslowSeries).map (algebraMap ℚ ℂ) := by
    rw [qExpansion_eight_of_one isNice1_invDeltaQ,
      show UpperHalfPlane.qExpansion 1 (fun z : ℍ ↦ Function.Periodic.qParam 1 z *
        (CuspForm.discriminant z)⁻¹) = ModularForm.yauZaslowSeriesComplex by
        simpa [CuspForm.coe_discriminant] using
          ModularForm.qExpansion_qParam_mul_inv_discriminant,
      ← ModularForm.map_yauZaslowSeries_eq_complex, PowerSeries.map_expand]
  have hfun : (fun z : ℍ ↦ Function.Periodic.qParam 1 z * Pvec z) =
      (fun z : ℍ ↦ Function.Periodic.qParam 1 z * (CuspForm.discriminant z)⁻¹) * Nvec := by
    ext z; simp [hP z, mul_assoc]
  have hnice : IsNice 8 (fun z : ℍ ↦ Function.Periodic.qParam 1 z * Pvec z) :=
    hfun ▸ isNice1_invDeltaQ.toEight.mul hNn
  have hqP : UpperHalfPlane.qExpansion 8 (fun z : ℍ ↦ Function.Periodic.qParam 1 z * Pvec z) =
      Pser.map (algebraMap ℚ ℂ) := by
    rw [hfun, UpperHalfPlane.qExpansion_mul (isNice1_invDeltaQ.toEight.analyticAt (by norm_num))
        (hNn.analyticAt (by norm_num)), hqYZ, hNq, ← map_mul, ← hPser]
  have hs := UpperHalfPlane.hasSum_qExpansion (by norm_num : (0 : ℝ) < 8)
    hnice.per hnice.holo hnice.bdd τ
  rw [hqP] at hs; exact hs.congr_fun fun m ↦ by simp [PowerSeries.coeff_map, smul_eq_mul, q8_def]
/-- Convergent $q^{1/8}$-expansion of $q \mathcal P_{0, r}(\tau)$ on $\mathbb{H}$. -/
theorem hasSum_q8_Pcal0Vec (r : ZMod 4) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (a0Coeff ((m : ℤ) - 8) r : ℂ) * q8 τ ^ m)
      (Function.Periodic.qParam 1 τ * Pcal0Vec r τ) :=
  (hasSum_q8_Pcal_of (c0 := 11 / 9) (c1 := -12) (c2 := 32)
    (Nser := N0SeriesRat r) (Pser := P0ShiftedSeriesRat r) r τ
    (by ext z; dsimp [N0Vec]; norm_num; ring)
    (by simp [N0SeriesRat, sub_eq_add_neg]) (fun _ ↦ rfl) rfl).congr_fun fun m ↦ by
    simp [a0Coeff, show ¬ ((m : ℤ) - 8 < -8) by omega]
/-- Convergent $q^{1/8}$-expansion of $q \mathcal P_{2, r}(\tau)$ on $\mathbb{H}$. -/
theorem hasSum_q8_Pcal2Vec (r : ZMod 4) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (a2Coeff ((m : ℤ) - 8) r : ℂ) * q8 τ ^ m)
      (Function.Periodic.qParam 1 τ * Pcal2Vec r τ) :=
  (hasSum_q8_Pcal_of (c0 := -1 / 54) (c1 := 2 / 3) (c2 := 16 / 3)
    (Nser := N2SeriesRat r) (Pser := P2ShiftedSeriesRat r) r τ
    (by ext z; dsimp [N2Vec]; norm_num) rfl (fun _ ↦ rfl) rfl).congr_fun fun m ↦ by
    simp [a2Coeff, show ¬ ((m : ℤ) - 8 < -8) by omega]
/-- Boundedness and convergent $q^{1/8}$-expansions for the first two Serre derivatives of
$\boldsymbol\theta$. -/
theorem hasSum_q8_serreHalf_thetaComp (r : ZMod 4) :
    IsBoundedAtImInfty (serreHalf (1 / 2) thetaComp r) ∧
    IsBoundedAtImInfty (serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) r) ∧
    (∀ τ : ℍ, HasSum (fun m : ℕ ↦
      ((serreHalfSeriesRat (1 / 2) (thetaSeriesRat r)).coeff m : ℂ) * q8 τ ^ m)
      (serreHalf (1 / 2) thetaComp r τ)) ∧
    (∀ τ : ℍ, HasSum (fun m : ℕ ↦
      ((serreHalfSeriesRat (5 / 2) (serreHalfSeriesRat (1 / 2) (thetaSeriesRat r))).coeff m : ℂ) *
        q8 τ ^ m)
      (serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) r τ)) := by
  obtain ⟨⟨hs1n, hs1⟩, ⟨hs2n, hs2⟩⟩ := serreHalf_theta_nice_and_qExp r
  refine ⟨hs1n.bdd, hs2n.bdd, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · have h := UpperHalfPlane.hasSum_qExpansion (by norm_num : (0 : ℝ) < 8)
      hs1n.per hs1n.holo hs1n.bdd τ
    rw [hs1] at h; exact h.congr_fun fun m ↦ by simp [PowerSeries.coeff_map, smul_eq_mul, q8_def]
  · have h := UpperHalfPlane.hasSum_qExpansion (by norm_num : (0 : ℝ) < 8)
      hs2n.per hs2n.holo hs2n.bdd τ
    rw [hs2] at h; exact h.congr_fun fun m ↦ by simp [PowerSeries.coeff_map, smul_eq_mul, q8_def]

/-! ### 4. Support Modulo $8$, Principal Parts, $2$-Integrality, and Initial Coefficients -/

private def SuppMod8 (c : ZMod 8) (f : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, (n : ZMod 8) ≠ c → f.coeff n = 0
private lemma suppMod8_expand (g : PowerSeries ℚ) :
    SuppMod8 0 (PowerSeries.expand 8 (by decide) g) := fun n hn ↦
  PowerSeries.coeff_expand_of_not_dvd 8 (by decide) g fun ⟨k, hk⟩ ↦
    hn (by simp [hk, show (8 : ZMod 8) = 0 by decide])
private lemma suppMod8_mul_zero {c : ZMod 8} {e f : PowerSeries ℚ}
    (he : SuppMod8 0 e) (hf : SuppMod8 c f) : SuppMod8 c (e * f) := fun n hn ↦ by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hi0 : (i : ZMod 8) = 0
  · have hni : ((n - i : ℕ) : ZMod 8) ≠ c := fun h ↦ hn <| by
      have ha := congrArg (fun x : ℕ ↦ (x : ZMod 8)) (Nat.add_sub_of_le hle)
      rw [Nat.cast_add, hi0, zero_add] at ha; exact ha ▸ h
    rw [hf (n - i) hni, mul_zero]
  · rw [he i hi0, zero_mul]

private lemma suppMod8_thetaSeriesRat (r : ZMod 4) :
    SuppMod8 ((r.val ^ 2 : ℕ) : ZMod 8) (thetaSeriesRat r) := by
  intro n hn; rw [thetaSeriesRat, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0; by_cases hr0 : r = 0 <;> simp_all
  · by_cases hsq : Nat.sqrt n * Nat.sqrt n = n
    · have hmod (z : ℤ) (hz : (z : ZMod 4) = r) :
          ((z ^ 2 : ℤ) : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8) := by
        obtain ⟨t, ht⟩ : ((4 : ℕ) : ℤ) ∣ (z - r.val) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hz]
        have hd : z ^ 2 = (r.val : ℤ) ^ 2 + 8 * (r.val * t + 2 * t ^ 2) := by
          rw [show z = r.val + 4 * t by push_cast at ht; omega]; ring
        apply_fun (Int.cast : ℤ → ZMod 8) at hd; push_cast at hd
        simpa [show (8 : ZMod 8) = 0 by decide] using hd
      have hsq8 : (((Nat.sqrt n : ℤ) ^ 2 : ℤ) : ZMod 8) = (n : ZMod 8) := by
        rw [sq, ← Nat.cast_mul, hsq, Int.cast_natCast]
      have hne1 : (Nat.sqrt n : ZMod 4) ≠ r := fun h ↦ hn <|
        hsq8 ▸ hmod (Nat.sqrt n) (by simpa using h)
      have hne2 : (-(Nat.sqrt n : ℤ) : ZMod 4) ≠ r := fun h ↦ hn <| by
        rw [← hsq8, ← neg_sq]; exact hmod (-(Nat.sqrt n : ℤ)) (by simpa using h)
      simp only [hn0, hsq, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne2, add_zero]
    · simp [hn0, hsq]

private lemma suppMod8_serre {c : ZMod 8} (κ : ℚ) {f : PowerSeries ℚ} (hf : SuppMod8 c f) :
    SuppMod8 c (serreHalfSeriesRat κ f) := fun n hn ↦ by
  simp [serreHalfSeriesRat, coeff_D8Series, hf n hn,
    suppMod8_mul_zero (suppMod8_expand E2SeriesRat) hf n hn]
private lemma suppMod8_linComb (c0 c1 c2 : ℚ) (r : ZMod 4) :
    SuppMod8 ((r.val ^ 2 : ℕ) : ZMod 8)
      (PowerSeries.expand 8 (by decide) ModularForm.yauZaslowSeries *
        (c0 • A0SeriesRat r + c1 • A1SeriesRat r + c2 • A2SeriesRat r)) := by
  have hth := suppMod8_thetaSeriesRat r
  have h0 : SuppMod8 ((r.val ^ 2 : ℕ) : ZMod 8) (A0SeriesRat r) :=
    suppMod8_mul_zero (suppMod8_expand _) hth
  have h1 : SuppMod8 ((r.val ^ 2 : ℕ) : ZMod 8) (A1SeriesRat r) :=
    suppMod8_mul_zero (suppMod8_expand _) (suppMod8_serre (1 / 2) hth)
  have h2 : SuppMod8 ((r.val ^ 2 : ℕ) : ZMod 8) (A2SeriesRat r) :=
    suppMod8_mul_zero (suppMod8_expand _) (suppMod8_serre (5 / 2) (suppMod8_serre (1 / 2) hth))
  exact suppMod8_mul_zero (suppMod8_expand _) fun n hn ↦ by simp [h0 n hn, h1 n hn, h2 n hn]
private lemma mod8_of_toNat {n : ℤ} {r : ZMod 4} (hn : ¬ n < -8)
    (h : ((n + 8).toNat : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8)) :
    (n : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8) := by
  have hz : (((n + 8).toNat : ℤ) : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8) := by
    simpa only [Int.cast_natCast] using h
  rwa [Int.toNat_of_nonneg (by omega), Int.cast_add, show ((8 : ℤ) : ZMod 8) = 0 by decide,
    add_zero] at hz
/-- Support modulo $8$: $a_0(n, r) = 0$ unless $n \equiv r^2 \pmod 8$. -/
theorem a0Coeff_eq_zero_of_mod_eight_ne {n : ℤ} {r : ZMod 4}
    (h : (n : ZMod 8) ≠ ((r.val ^ 2 : ℕ) : ZMod 8)) : a0Coeff n r = 0 := by
  by_cases hn : n < -8
  · simp [a0Coeff, hn]
  · simp only [a0Coeff, hn, ↓reduceIte]
    have hs := suppMod8_linComb (11 / 9) (-12) 32 r
    rw [show (11 / 9 : ℚ) • A0SeriesRat r + (-12 : ℚ) • A1SeriesRat r +
        (32 : ℚ) • A2SeriesRat r = N0SeriesRat r by simp [N0SeriesRat, sub_eq_add_neg]] at hs
    exact hs (n + 8).toNat fun hm ↦ h (mod8_of_toNat hn hm)
/-- Support modulo $8$: $a_2(n, r) = 0$ unless $n \equiv r^2 \pmod 8$. -/
theorem a2Coeff_eq_zero_of_mod_eight_ne {n : ℤ} {r : ZMod 4}
    (h : (n : ZMod 8) ≠ ((r.val ^ 2 : ℕ) : ZMod 8)) : a2Coeff n r = 0 := by
  by_cases hn : n < -8
  · simp [a2Coeff, hn]
  · simp only [a2Coeff, hn, ↓reduceIte]
    exact suppMod8_linComb (-1 / 54) (2 / 3) (16 / 3) r (n + 8).toNat fun hm ↦
      h (mod8_of_toNat hn hm)
private lemma coeff_expand_eight_mul_of_lt_eight (e f : PowerSeries ℚ) {m : ℕ} (hm : m < 8) :
    (PowerSeries.expand 8 (by decide) e * f).coeff m = e.coeff 0 * f.coeff m := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single 0 _ (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]
  · simp
  · intro i hi hi0
    have hnd : ¬ 8 ∣ i := fun ⟨k, hk⟩ ↦ by
      have := Finset.mem_range.mp hi; rcases k with _ | k <;> omega
    rw [PowerSeries.coeff_expand_of_not_dvd 8 (by decide) e hnd, zero_mul]
private lemma coeff_expand_eight_mul_nine (e f : PowerSeries ℚ) :
    (PowerSeries.expand 8 (by decide) e * f).coeff 9 =
      e.coeff 0 * f.coeff 9 + e.coeff 1 * f.coeff 1 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hnd (k : ℕ) (hk : ¬ 8 ∣ k) : (PowerSeries.expand 8 (by decide) e).coeff k = 0 :=
    PowerSeries.coeff_expand_of_not_dvd 8 (by decide) e hk
  rw [PowerSeries.coeff_expand_mul 8 (by decide) e 0,
    PowerSeries.coeff_expand_mul 8 (by decide) e 1, hnd 1 (by decide), hnd 2 (by decide),
    hnd 3 (by decide), hnd 4 (by decide), hnd 5 (by decide), hnd 6 (by decide),
    hnd 7 (by decide), hnd 9 (by decide)]; ring
private lemma E_rat_coeff_zero :
    E2SeriesRat.coeff 0 = 1 ∧ E4SeriesRat.coeff 0 = 1 ∧ E6SeriesRat.coeff 0 = 1 ∧
      (E4SeriesRat * E6SeriesRat).coeff 0 = 1 ∧ (E4SeriesRat ^ 2).coeff 0 = 1 ∧
      ModularForm.yauZaslowSeries.coeff 0 = 1 :=
  ⟨by simp [E2SeriesRat], by simp [E4SeriesRat], by simp [E6SeriesRat],
    by simp [PowerSeries.coeff_mul, E4SeriesRat, E6SeriesRat],
    by simp [pow_two, PowerSeries.coeff_mul, E4SeriesRat],
    by simp [ModularForm.coeff_yauZaslowSeries]⟩
/-- Leading coefficients ($m < 8$) of the first two Serre derivatives of $\boldsymbol\theta$. -/
theorem serreHalf_thetaSeriesRat_coeff_of_lt_eight (r : ZMod 4) {m : ℕ} (hm : m < 8) :
    (serreHalfSeriesRat (1 / 2) (thetaSeriesRat r)).coeff m =
      ((m : ℚ) / 8 - 1 / 24) * (thetaSeriesRat r).coeff m ∧
    (serreHalfSeriesRat (5 / 2) (serreHalfSeriesRat (1 / 2) (thetaSeriesRat r))).coeff m =
      (((m : ℚ) / 8 - 5 / 24) * ((m : ℚ) / 8 - 1 / 24)) * (thetaSeriesRat r).coeff m := by
  have hs1 : (serreHalfSeriesRat (1 / 2) (thetaSeriesRat r)).coeff m =
      ((m : ℚ) / 8 - 1 / 24) * (thetaSeriesRat r).coeff m := by
    rw [serreHalfSeriesRat, map_sub, map_smul, coeff_D8Series,
      coeff_expand_eight_mul_of_lt_eight _ _ hm, E_rat_coeff_zero.1, one_mul, smul_eq_mul]; ring
  exact ⟨hs1, by rw [serreHalfSeriesRat, map_sub, map_smul, coeff_D8Series,
    coeff_expand_eight_mul_of_lt_eight _ _ hm, E_rat_coeff_zero.1, one_mul, smul_eq_mul, hs1]; ring⟩
/-- Leading coefficients ($m < 8$) of `thetaSeriesRat r`. -/
theorem thetaSeriesRat_coeff_leading (r : ZMod 4) :
    (thetaSeriesRat r).coeff 0 = (if r = 0 then 1 else 0) ∧
    (thetaSeriesRat r).coeff 1 = (if r = 1 ∨ r = 3 then 1 else 0) ∧
    (thetaSeriesRat r).coeff 4 = (if r = 2 then 2 else 0) ∧
    (∀ m < 8, m ≠ 0 → m ≠ 1 → m ≠ 4 → (thetaSeriesRat r).coeff m = 0) := by
  have h4 : Nat.sqrt 4 = 2 := by rw [show 4 = 2 * 2 from rfl, Nat.sqrt_eq]
  refine ⟨by simp [thetaSeriesRat], ?_, ?_, fun m hm h0 h1 h4' ↦ ?_⟩
  · rw [thetaSeriesRat, PowerSeries.coeff_mk, Nat.sqrt_one]
    have h1 (r : ZMod 4) : ((if ((1 : ℤ) : ZMod 4) = r then 1 else 0) +
        if (-(1 : ℤ) : ZMod 4) = r then 1 else 0 : ℕ) = if r = 1 ∨ r = 3 then 1 else 0 := by
      revert r; decide
    exact_mod_cast h1 r
  · rw [thetaSeriesRat, PowerSeries.coeff_mk, h4]
    have h2 (r : ZMod 4) : ((if ((2 : ℤ) : ZMod 4) = r then 1 else 0) +
        if (-(2 : ℤ) : ZMod 4) = r then 1 else 0 : ℕ) = if r = 2 then 2 else 0 := by
      revert r; decide
    exact_mod_cast h2 r
  · have hnsq : Nat.sqrt m * Nat.sqrt m ≠ m := fun h ↦ by
      have hs : Nat.sqrt m < 3 := by nlinarith
      interval_cases (Nat.sqrt m) <;> omega
    simp [thetaSeriesRat, h0, hnsq]
private lemma N0_N2_coeff_of_lt_eight (r : ZMod 4) {m : ℕ} (hm : m < 8) :
    (P0ShiftedSeriesRat r).coeff m = ((11 / 9 : ℚ) - 12 * ((m : ℚ) / 8 - 1 / 24) +
      32 * (((m : ℚ) / 8 - 5 / 24) * ((m : ℚ) / 8 - 1 / 24))) * (thetaSeriesRat r).coeff m ∧
    (P2ShiftedSeriesRat r).coeff m = ((-1 / 54 : ℚ) + 2 / 3 * ((m : ℚ) / 8 - 1 / 24) +
      16 / 3 * (((m : ℚ) / 8 - 5 / 24) * ((m : ℚ) / 8 - 1 / 24))) *
        (thetaSeriesRat r).coeff m := by
  obtain ⟨_, _, hE6, hE46, hE4sq, hYZ⟩ := E_rat_coeff_zero
  obtain ⟨hs1, hs2⟩ := serreHalf_thetaSeriesRat_coeff_of_lt_eight r hm
  have hA0 : (A0SeriesRat r).coeff m = (thetaSeriesRat r).coeff m := by
    rw [A0SeriesRat, coeff_expand_eight_mul_of_lt_eight _ _ hm, hE46, one_mul]
  have hA1 : (A1SeriesRat r).coeff m = ((m : ℚ) / 8 - 1 / 24) * (thetaSeriesRat r).coeff m := by
    rw [A1SeriesRat, coeff_expand_eight_mul_of_lt_eight _ _ hm, hE4sq, one_mul, hs1]
  have hA2 : (A2SeriesRat r).coeff m =
      (((m : ℚ) / 8 - 5 / 24) * ((m : ℚ) / 8 - 1 / 24)) * (thetaSeriesRat r).coeff m := by
    rw [A2SeriesRat, coeff_expand_eight_mul_of_lt_eight _ _ hm, hE6, one_mul, hs2]
  exact ⟨by rw [P0ShiftedSeriesRat, coeff_expand_eight_mul_of_lt_eight _ _ hm, hYZ, one_mul,
      N0SeriesRat]; simp only [map_add, map_sub, map_smul, smul_eq_mul, hA0, hA1, hA2]; ring,
    by rw [P2ShiftedSeriesRat, coeff_expand_eight_mul_of_lt_eight _ _ hm, hYZ, one_mul,
      N2SeriesRat]; simp only [map_add, map_smul, smul_eq_mul, hA0, hA1, hA2]; ring⟩
private lemma lt_eight_mod_sq (r : ZMod 4) {m : ℕ} (hm : m < 8)
    (hmod : (m : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8)) : m = 0 ∨ m = 1 ∨ m = 4 := by
  fin_cases r <;> interval_cases m <;> revert hmod <;> decide
/-- Principal part coefficient of $\mathcal P_0$: $a_0(-8, 0) = 2$. -/
theorem a0Coeff_neg_eight_zero : a0Coeff (-8) 0 = 2 := by
  have h := (N0_N2_coeff_of_lt_eight 0 (by decide : 0 < 8)).1
  simp only [a0Coeff, show ¬ (-8 : ℤ) < -8 by decide, ↓reduceIte, neg_add_cancel, Int.toNat_zero,
    h, (thetaSeriesRat_coeff_leading 0).1, Nat.cast_zero]; norm_num
private lemma neg_deg_mod8_aux {n : ℤ} {r : ZMod 4} (hn : n < 0) (hlt : ¬ n < -8)
    (hmod : (n : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8)) :
    (n + 8).toNat < 8 ∧ ((n + 8).toNat : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8) := by
  refine ⟨by omega, ?_⟩
  have hz := congrArg (Int.cast : ℤ → ZMod 8) (Int.toNat_of_nonneg (a := n + 8) (by omega))
  rw [Int.cast_natCast, Int.cast_add, show ((8 : ℤ) : ZMod 8) = 0 by decide, add_zero] at hz
  exact hz.trans hmod
/-- Vanishing of all other negative-degree coefficients of $\mathcal P_0$. -/
theorem a0Coeff_eq_zero_of_neg {n : ℤ} {r : ZMod 4} (hn : n < 0) (hnr : ¬ (n = -8 ∧ r = 0)) :
    a0Coeff n r = 0 := by
  by_cases hlt : n < -8
  · simp [a0Coeff, hlt]
  · by_cases hmod : (n : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8)
    · obtain ⟨hm_lt, hm_mod⟩ := neg_deg_mod8_aux hn hlt hmod
      rw [show a0Coeff n r = (P0ShiftedSeriesRat r).coeff (n + 8).toNat by simp [a0Coeff, hlt],
        (N0_N2_coeff_of_lt_eight r hm_lt).1]
      rcases lt_eight_mod_sq r hm_lt hm_mod with hm0 | hm0 | hm0 <;> rw [hm0]
      · simp [(thetaSeriesRat_coeff_leading r).1, show r ≠ 0 from fun h ↦ hnr ⟨by omega, h⟩]
      · norm_num
      · norm_num
    · exact a0Coeff_eq_zero_of_mod_eight_ne hmod
/-- Principal part coefficient of $\mathcal P_2$: $a_2(-4, 2) = 2$. -/
theorem a2Coeff_neg_four_two : a2Coeff (-4) 2 = 2 := by
  have h := (N0_N2_coeff_of_lt_eight 2 (by decide : 4 < 8)).2
  simp only [a2Coeff, show ¬ (-4 : ℤ) < -8 by decide, ↓reduceIte,
    show (-4 + 8 : ℤ).toNat = 4 by decide, h, (thetaSeriesRat_coeff_leading 2).2.2.1]; norm_num
/-- Vanishing of all other negative-degree coefficients of $\mathcal P_2$. -/
theorem a2Coeff_eq_zero_of_neg {n : ℤ} {r : ZMod 4} (hn : n < 0) (hnr : ¬ (n = -4 ∧ r = 2)) :
    a2Coeff n r = 0 := by
  by_cases hlt : n < -8
  · simp [a2Coeff, hlt]
  · by_cases hmod : (n : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8)
    · obtain ⟨hm_lt, hm_mod⟩ := neg_deg_mod8_aux hn hlt hmod
      rw [show a2Coeff n r = (P2ShiftedSeriesRat r).coeff (n + 8).toNat by simp [a2Coeff, hlt],
        (N0_N2_coeff_of_lt_eight r hm_lt).2]
      rcases lt_eight_mod_sq r hm_lt hm_mod with hm0 | hm0 | hm0 <;> rw [hm0]
      · norm_num
      · norm_num
      · simp [(thetaSeriesRat_coeff_leading r).2.2.1, show r ≠ 2 from fun h ↦ hnr ⟨by omega, h⟩]
    · exact a2Coeff_eq_zero_of_mod_eight_ne hmod

private lemma isBoundedAtImInfty_sub_of_hasSum_q8 {P : ℍ → ℂ} {a : ℤ → ℚ} {k : ℕ} (hk : k < 8)
    {val : ℂ} (hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (a ((m : ℤ) - 8) : ℂ) * q8 τ ^ m)
      (Function.Periodic.qParam 1 τ * P τ))
    (hneg : ∀ i < 8, i ≠ k → a ((i : ℤ) - 8) = 0) (hkval : (a ((k : ℤ) - 8) : ℂ) = val) :
    IsBoundedAtImInfty (fun τ ↦ P τ - val * (q8 τ ^ (8 - k))⁻¹) := by
  refine UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion (by norm_num : (0 : ℝ) < 8)
    (c := fun m ↦ (a (m : ℤ) : ℂ)) fun τ ↦ ?_
  have hs := (hasSum_nat_add_iff' 8 (f := fun m : ℕ ↦ (a ((m : ℤ) - 8) : ℂ) * q8 τ ^ m)).mpr
    (hsum τ)
  have hfin : ∑ i ∈ Finset.range 8, (a ((i : ℤ) - 8) : ℂ) * q8 τ ^ i = val * q8 τ ^ k := by
    rw [Finset.sum_eq_single k (fun i hi hik ↦ by rw [hneg i (Finset.mem_range.mp hi) hik]; simp)
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h), hkval]
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hq8 : q8 τ ≠ 0 := by rw [q8_def]; exact Function.Periodic.qParam_ne_zero _
  have hrhs : (Function.Periodic.qParam 1 (τ : ℂ))⁻¹ *
      (Function.Periodic.qParam 1 (τ : ℂ) * P τ -
        ∑ i ∈ Finset.range 8, (a ((i : ℤ) - 8) : ℂ) * q8 τ ^ i) =
      P τ - val * (q8 τ ^ (8 - k))⁻¹ := by
    rw [hfin, mul_sub, show Function.Periodic.qParam 1 (τ : ℂ) = q8 τ ^ k * q8 τ ^ (8 - k) by
      rw [← q8_pow_eight, ← pow_add, Nat.add_sub_of_le hk.le]]; field_simp [hq, hq8]
  rw [← hrhs]; refine (hs.mul_left (Function.Periodic.qParam 1 (τ : ℂ))⁻¹).congr_fun fun m ↦ ?_
  rw [smul_eq_mul, pow_add, q8_pow_eight, q8_def,
    show ((m + 8 : ℕ) : ℤ) - 8 = (m : ℤ) by omega]; field_simp [hq]

/-- Boundedness of $\mathcal P_{0, r} - 2 \delta_{r, 0} q^{-1}$ at $i\infty$. -/
theorem isBoundedAtImInfty_Pcal0Vec_sub (r : ZMod 4) :
    IsBoundedAtImInfty (fun τ ↦ Pcal0Vec r τ -
      if r = 0 then 2 * (Function.Periodic.qParam 1 τ)⁻¹ else 0) := by
  by_cases hr : r = 0
  · subst hr
    have h0 : (a0Coeff ((0 : ℕ) - 8) 0 : ℂ) = 2 := by
      rw [show ((0 : ℕ) : ℤ) - 8 = -8 by omega, a0Coeff_neg_eight_zero]; norm_num
    simpa only [Nat.sub_zero, q8_pow_eight, ↓reduceIte] using
      isBoundedAtImInfty_sub_of_hasSum_q8 (P := Pcal0Vec 0) (a := fun n ↦ a0Coeff n 0)
        (k := 0) (by decide) (val := 2) (hasSum_q8_Pcal0Vec 0)
        (fun i hi hi0 ↦ a0Coeff_eq_zero_of_neg (by omega) fun ⟨h, _⟩ ↦ hi0 (by omega)) h0
  · have h0 : (a0Coeff ((0 : ℕ) - 8) r : ℂ) = 0 := by
      rw [a0Coeff_eq_zero_of_neg (by omega) fun ⟨_, h⟩ ↦ hr h]; simp
    simpa only [hr, zero_mul, ↓reduceIte] using
      isBoundedAtImInfty_sub_of_hasSum_q8 (P := Pcal0Vec r) (a := fun n ↦ a0Coeff n r)
        (k := 0) (by decide) (val := 0) (hasSum_q8_Pcal0Vec r)
        (fun i hi _ ↦ a0Coeff_eq_zero_of_neg (by omega) fun ⟨_, h⟩ ↦ hr h) h0
/-- Boundedness of $\mathcal P_{2, r} - 2 \delta_{r, 2} q^{-1/2}$ at $i\infty$. -/
theorem isBoundedAtImInfty_Pcal2Vec_sub (r : ZMod 4) :
    IsBoundedAtImInfty (fun τ ↦ Pcal2Vec r τ - if r = 2 then 2 * (q8 τ ^ 4)⁻¹ else 0) := by
  by_cases hr : r = 2
  · subst hr
    have h4 : (a2Coeff ((4 : ℕ) - 8) 2 : ℂ) = 2 := by
      rw [show ((4 : ℕ) : ℤ) - 8 = -4 by omega, a2Coeff_neg_four_two]; norm_num
    simpa only [show 8 - 4 = 4 from rfl, ↓reduceIte] using
      isBoundedAtImInfty_sub_of_hasSum_q8 (P := Pcal2Vec 2) (a := fun n ↦ a2Coeff n 2)
        (k := 4) (by decide) (val := 2) (hasSum_q8_Pcal2Vec 2)
        (fun i hi hi4 ↦ a2Coeff_eq_zero_of_neg (by omega) fun ⟨h, _⟩ ↦ hi4 (by omega)) h4
  · have h4 : (a2Coeff ((4 : ℕ) - 8) r : ℂ) = 0 := by
      rw [a2Coeff_eq_zero_of_neg (by omega) fun ⟨_, h⟩ ↦ hr h]; simp
    simpa only [hr, zero_mul, ↓reduceIte] using
      isBoundedAtImInfty_sub_of_hasSum_q8 (P := Pcal2Vec r) (a := fun n ↦ a2Coeff n r)
        (k := 4) (by decide) (val := 0) (hasSum_q8_Pcal2Vec r)
        (fun i hi _ ↦ a2Coeff_eq_zero_of_neg (by omega) fun ⟨_, h⟩ ↦ hr h) h4

private lemma map_DSeries_rat_complex (F : PowerSeries ℚ) : (DSeries F).map (algebraMap ℚ ℂ) =
    PowerSeries.X * PowerSeries.derivative (F.map (algebraMap ℚ ℂ)) := by
  ext m; rcases m with _ | m
  · simp [PowerSeries.coeff_map]
  · simp [PowerSeries.coeff_map, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; ring
private lemma DSeries_E2SeriesRat :
    DSeries E2SeriesRat = (1 / 12 : ℚ) • (E2SeriesRat ^ 2 - E4SeriesRat) := by
  have h1 := isNice1_E2; have h4 := IsNice.of_mf E₄
  have hq := ModularForm.qExpansion_normalizedDerivOfComplex h1.per h1.holo h1.bdd
  rw [Derivative.normalizedDerivOfComplex_E₂, show (EisensteinSeries.E2 ^ 2 - ⇑E₄) =
      (EisensteinSeries.E2 * EisensteinSeries.E2 - ⇑E₄) by ext z; simp [pow_two],
    UpperHalfPlane.qExpansion_smul (((h1.mul h1).sub h4).analyticAt one_pos),
    UpperHalfPlane.qExpansion_sub ((h1.mul h1).analyticAt one_pos) (h4.analyticAt one_pos),
    UpperHalfPlane.qExpansion_mul (h1.analyticAt one_pos) (h1.analyticAt one_pos), ← pow_two,
    ← map_E_seriesRat.1, ← map_E_seriesRat.2.1, ← map_DSeries_rat_complex] at hq
  refine PowerSeries.map_injective (algebraMap ℚ ℂ) (RingHom.injective _) ?_
  rw [map_smul_rat_complex, map_sub, map_pow, ← hq]; congr 1; norm_num
private lemma DSeries_E6SeriesRat :
    DSeries E6SeriesRat = (1 / 2 : ℚ) • (E2SeriesRat * E6SeriesRat - E4SeriesRat ^ 2) := by
  have h1 := isNice1_E2; have h4 := IsNice.of_mf E₄; have h6 := IsNice.of_mf E₆
  have hq := ModularForm.qExpansion_normalizedDerivOfComplex h6.per h6.holo h6.bdd
  rw [Derivative.normalizedDerivOfComplex_E₆, show (EisensteinSeries.E2 * ⇑E₆ - ⇑E₄ ^ 2) =
      (EisensteinSeries.E2 * ⇑E₆ - ⇑E₄ * ⇑E₄) by ext z; simp [pow_two],
    UpperHalfPlane.qExpansion_smul (((h1.mul h6).sub (h4.mul h4)).analyticAt one_pos),
    UpperHalfPlane.qExpansion_sub ((h1.mul h6).analyticAt one_pos)
      ((h4.mul h4).analyticAt one_pos),
    UpperHalfPlane.qExpansion_mul (h1.analyticAt one_pos) (h6.analyticAt one_pos),
    UpperHalfPlane.qExpansion_mul (h4.analyticAt one_pos) (h4.analyticAt one_pos), ← pow_two,
    ← map_E_seriesRat.1, ← map_E_seriesRat.2.1, ← map_E_seriesRat.2.2,
    ← map_DSeries_rat_complex] at hq
  refine PowerSeries.map_injective (algebraMap ℚ ℂ) (RingHom.injective _) ?_
  rw [map_smul_rat_complex, map_sub, map_mul, map_pow, ← hq]; congr 1; norm_num
private lemma smul_cancel_rat {c : ℚ} (hc : c ≠ 0) {x y : PowerSeries ℚ} (h : c • x = c • y) :
    x = y := by simpa [smul_smul, hc] using congrArg (c⁻¹ • ·) h

/-- Second Serre-derivative expansion in formal $q^{1/8}$-series:
$\mathscr D_{5/2}\mathscr D_{1/2} f = D^2 f - \frac{1}{4} E_2 D f + \frac{3 E_2^2 + 2 E_4}{576} f$.
-/
theorem serreHalf_second_series (f : PowerSeries ℚ) :
    serreHalfSeriesRat (5 / 2) (serreHalfSeriesRat (1 / 2) f) = D8Series (D8Series f) -
      (1 / 4 : ℚ) • (PowerSeries.expand 8 (by decide) E2SeriesRat * D8Series f) +
      (1 / 576 : ℚ) • ((3 • PowerSeries.expand 8 (by decide) E2SeriesRat ^ 2 +
        2 • PowerSeries.expand 8 (by decide) E4SeriesRat) * f) := by
  have hDe2 : D8Series (PowerSeries.expand 8 (by decide) E2SeriesRat) =
      (1 / 12 : ℚ) • (PowerSeries.expand 8 (by decide) E2SeriesRat ^ 2 -
        PowerSeries.expand 8 (by decide) E4SeriesRat) := by
    simp only [D8Series_expand, DSeries_E2SeriesRat, map_smul, map_sub, map_pow]
  rw [serreHalfSeriesRat, serreHalfSeriesRat, D8Series_sub, D8Series_smul, D8Series_mul, hDe2]
  apply smul_cancel_rat (by norm_num : (576 : ℚ) ≠ 0)
  simp only [add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  norm_num; simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
/-- Explicit expansion of `N0SeriesRat r` in terms of $D\boldsymbol\theta$ and
$D^2\boldsymbol\theta$. -/
theorem N0SeriesRat_eq (r : ZMod 4) :
    let e2 := PowerSeries.expand 8 (by decide) E2SeriesRat
    let e4 := PowerSeries.expand 8 (by decide) E4SeriesRat
    let e6 := PowerSeries.expand 8 (by decide) E6SeriesRat
    let th := thetaSeriesRat r
    N0SeriesRat r = (32 : ℚ) • (e6 * D8Series (D8Series th)) -
      ((12 : ℚ) • e4 ^ 2 + (8 : ℚ) • (e6 * e2)) * D8Series th +
      ((4 / 3 : ℚ) • (e4 * e6) + (1 / 2 : ℚ) • (e4 ^ 2 * e2) +
        (1 / 6 : ℚ) • (e6 * e2 ^ 2)) * th := by
  dsimp only; rw [N0SeriesRat, A0SeriesRat, A1SeriesRat, A2SeriesRat, serreHalf_second_series,
    serreHalfSeriesRat, map_mul, map_pow]
  apply smul_cancel_rat (by norm_num : (576 : ℚ) ≠ 0)
  simp only [mul_add, add_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  norm_num; simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
/-- Explicit expansion of `N2SeriesRat r` in terms of $D\boldsymbol\theta$, $D^2\boldsymbol\theta$,
and $E_6 E_2 - E_4^2$. -/
theorem N2SeriesRat_eq (r : ZMod 4) :
    let e2 := PowerSeries.expand 8 (by decide) E2SeriesRat
    let e4 := PowerSeries.expand 8 (by decide) E4SeriesRat
    let e6 := PowerSeries.expand 8 (by decide) E6SeriesRat
    let th := thetaSeriesRat r
    N2SeriesRat r = (1 / 3 : ℚ) • ((16 : ℚ) • (e6 * D8Series (D8Series th)) +
      ((2 : ℚ) • e4 ^ 2 - (4 : ℚ) • (e6 * e2)) * D8Series th +
      (1 / 12 : ℚ) • (e2 * (e6 * e2 - e4 ^ 2)) * th) := by
  dsimp only; rw [N2SeriesRat, A0SeriesRat, A1SeriesRat, A2SeriesRat, serreHalf_second_series,
    serreHalfSeriesRat, map_mul, map_pow]
  apply smul_cancel_rat (by norm_num : (1728 : ℚ) ≠ 0)
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  norm_num; simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring

/-- Predicate asserting that a rational number lies in $\mathbb{Z}[1/2]$. -/
@[expose] def IsTwoIntegral (x : ℚ) : Prop := ∃ (k : ℕ) (z : ℤ), x = z / 2 ^ k
/-- Defining characterization of `IsTwoIntegral`. -/
theorem isTwoIntegral_def (x : ℚ) : IsTwoIntegral x ↔ ∃ (k : ℕ) (z : ℤ), x = z / 2 ^ k := Iff.rfl
/-- Every $2$-integral rational number has no odd prime divisor in its reduced denominator. -/
theorem IsTwoIntegral.not_prime_dvd_den {x : ℚ} (hx : IsTwoIntegral x) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ x.den := by
  obtain ⟨k, z, hz⟩ := hx
  have hdvd : x.den ∣ 2 ^ k := (Rat.den_dvd_iff_exists_eq_intCast_div (by positivity)).mpr
    ⟨z, by simpa [Nat.cast_pow] using hz⟩
  exact fun hpd ↦ hp2 <| ((Nat.dvd_prime Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (hpd.trans hdvd))).resolve_left hp.ne_one

private def E2SeriesInt : PowerSeries ℤ := 1 - 24 * TauCeti.divisorSumSeries 1
private def E4SeriesInt : PowerSeries ℤ := 1 + 240 * TauCeti.divisorSumSeries 3
private def E6SeriesInt : PowerSeries ℤ := 1 - 504 * TauCeti.divisorSumSeries 5
private def thetaSeriesInt (r : ZMod 4) : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦
    if m = 0 then (if r = 0 then 1 else 0)
    else if Nat.sqrt m * Nat.sqrt m = m then
      (if (Nat.sqrt m : ZMod 4) = r then 1 else 0) +
        (if (-(Nat.sqrt m : ℤ) : ZMod 4) = r then 1 else 0)
    else 0
private lemma map_E_int_rat (r : ZMod 4) :
    E2SeriesInt.map (Int.castRingHom ℚ) = E2SeriesRat ∧
    E4SeriesInt.map (Int.castRingHom ℚ) = E4SeriesRat ∧
    E6SeriesInt.map (Int.castRingHom ℚ) = E6SeriesRat ∧
    (thetaSeriesInt r).map (Int.castRingHom ℚ) = thetaSeriesRat r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext n
  · rw [PowerSeries.coeff_map, E2SeriesInt, E2SeriesRat]
    simp [PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]
  · rw [PowerSeries.coeff_map, E4SeriesInt, E4SeriesRat]
    simp [PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]
  · rw [PowerSeries.coeff_map, E6SeriesInt, E6SeriesRat]
    simp [PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]
  · simp [thetaSeriesInt, thetaSeriesRat]
private lemma map_E_int_mod3 :
    E2SeriesInt.map (Int.castRingHom (ZMod 3)) = 1 ∧
    E4SeriesInt.map (Int.castRingHom (ZMod 3)) = 1 ∧
    E6SeriesInt.map (Int.castRingHom (ZMod 3)) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext n
  · rw [PowerSeries.coeff_map, E2SeriesInt, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_ofNat_mul, map_sub]; simp [show (24 : ZMod 3) = 0 by decide]
  · rw [PowerSeries.coeff_map, E4SeriesInt, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_ofNat_mul, map_add]; simp [show (240 : ZMod 3) = 0 by decide]
  · rw [PowerSeries.coeff_map, E6SeriesInt, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_ofNat_mul, map_sub]; simp [show (504 : ZMod 3) = 0 by decide]
private lemma div_three_powerSeries {f : PowerSeries ℤ}
    (hf : f.map (Int.castRingHom (ZMod 3)) = 0) : ∃ g : PowerSeries ℤ, 3 * g = f := by
  refine ⟨PowerSeries.mk fun n ↦ f.coeff n / 3, ?_⟩; ext n
  have hmod : ((f.coeff n : ℤ) : ZMod 3) = 0 := by
    simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hf
  rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_mk]
  exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff n) 3).mp hmod)
private lemma D8_theta_map (r : ZMod 4) :
    D8Series (thetaSeriesRat r) =
      (1 / 8 : ℚ) • (DSeries (thetaSeriesInt r)).map (Int.castRingHom ℚ) ∧
    D8Series (D8Series (thetaSeriesRat r)) =
      (1 / 64 : ℚ) • (DSeries (DSeries (thetaSeriesInt r))).map (Int.castRingHom ℚ) := by
  have h1 : D8Series (thetaSeriesRat r) =
      (1 / 8 : ℚ) • (DSeries (thetaSeriesInt r)).map (Int.castRingHom ℚ) := by
    rw [D8Series_eq_smul, ← (map_E_int_rat r).2.2.2, DSeries_map]
  exact ⟨h1, by rw [D8Series_eq_smul, h1, DSeries_smul, smul_smul, DSeries_map]; norm_num⟩
private lemma two_integral_of_int_lift {k : ℕ} (hk : (2 ^ k : ℚ) ≠ 0) {Nser : PowerSeries ℚ}
    {Nint : PowerSeries ℤ} (hN : (2 ^ k : ℚ) • Nser = Nint.map (Int.castRingHom ℚ)) (n : ℤ) :
    IsTwoIntegral (if n < -8 then 0 else
      (PowerSeries.expand 8 (by decide) ModularForm.yauZaslowSeries * Nser).coeff
        (n + 8).toNat) := by
  by_cases hn : n < -8
  · exact ⟨0, 0, by simp [hn]⟩
  let yzInt : PowerSeries ℤ := PowerSeries.mk fun g ↦ (ModularForm.yauZaslowNat g : ℤ)
  let Pint : PowerSeries ℤ := PowerSeries.expand 8 (by decide) yzInt * Nint
  have hP : (2 ^ k : ℚ) • (PowerSeries.expand 8 (by decide) ModularForm.yauZaslowSeries * Nser) =
      Pint.map (Int.castRingHom ℚ) := by
    rw [← mul_smul_comm, hN, show ModularForm.yauZaslowSeries = yzInt.map (Int.castRingHom ℚ) by
      ext g; simp [yzInt, ModularForm.coeff_yauZaslowSeries, ModularForm.coe_yauZaslowNat_rat],
      ← PowerSeries.map_expand, ← map_mul]
  refine ⟨k, Pint.coeff (n + 8).toNat, ?_⟩
  have hc := congrArg (PowerSeries.coeff (n + 8).toNat) hP
  simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_map, eq_intCast] at hc
  simp only [hn, ↓reduceIte]; exact eq_div_of_mul_eq hk (by rw [mul_comm, hc])

/-- Every Fourier coefficient $a_0(n, r)$ of $\mathcal P_0$ lies in $\mathbb{Z}[1/2]$. -/
theorem a0Coeff_two_integral (n : ℤ) (r : ZMod 4) : IsTwoIntegral (a0Coeff n r) := by
  obtain ⟨hE2q, hE4q, hE6q, hthq⟩ := map_E_int_rat r
  obtain ⟨hE2m, hE4m, hE6m⟩ := map_E_int_mod3
  let K0Int : PowerSeries ℤ := 8 * E4SeriesInt * E6SeriesInt + 3 * E4SeriesInt ^ 2 * E2SeriesInt +
    E6SeriesInt * E2SeriesInt ^ 2
  have hK0m : K0Int.map (Int.castRingHom (ZMod 3)) = 0 := by
    simp only [K0Int, map_add, map_mul, map_pow, map_ofNat, hE2m, hE4m, hE6m, one_pow, mul_one]
    rw [show (8 + 3 + 1 : PowerSeries (ZMod 3)) = 12 by norm_num,
      ← map_ofNat PowerSeries.C 12, show (12 : ZMod 3) = 0 by decide, map_zero]
  obtain ⟨K0Div3, hK0Div3⟩ := div_three_powerSeries hK0m
  let N0TwoInt : PowerSeries ℤ :=
    PowerSeries.expand 8 (by decide) E6SeriesInt * DSeries (DSeries (thetaSeriesInt r)) -
      (3 * PowerSeries.expand 8 (by decide) E4SeriesInt ^ 2 +
        2 * PowerSeries.expand 8 (by decide) E6SeriesInt *
          PowerSeries.expand 8 (by decide) E2SeriesInt) * DSeries (thetaSeriesInt r) +
      PowerSeries.expand 8 (by decide) K0Div3 * thetaSeriesInt r
  have hN0_rat : (2 ^ 1 : ℚ) • N0SeriesRat r = N0TwoInt.map (Int.castRingHom ℚ) := by
    obtain ⟨hD1, hD2⟩ := D8_theta_map r
    have hK0 : (PowerSeries.expand 8 (by decide) K0Div3).map (Int.castRingHom ℚ) =
        (1 / 3 : ℚ) • PowerSeries.expand 8 (by decide)
          (8 * E4SeriesRat * E6SeriesRat + 3 * E4SeriesRat ^ 2 * E2SeriesRat +
            E6SeriesRat * E2SeriesRat ^ 2) := by
      have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hK0Div3
      simp only [K0Int, map_add, map_mul, map_pow, map_ofNat, hE2q, hE4q, hE6q] at hm
      have hm' := congrArg (PowerSeries.expand 8 (by decide)) hm
      rw [map_mul, map_ofNat] at hm'
      rw [PowerSeries.map_expand, ← hm']; ext m; simp [PowerSeries.coeff_ofNat_mul]
    apply smul_cancel_rat (by norm_num : (192 : ℚ) ≠ 0)
    rw [pow_one, N0SeriesRat_eq r, hD2, hD1]
    simp only [N0TwoInt, map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_expand,
      hE2q, hE4q, hE6q, hthq, hK0, add_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    norm_num; simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  exact two_integral_of_int_lift (by norm_num) hN0_rat n
/-- Every Fourier coefficient $a_2(n, r)$ of $\mathcal P_2$ lies in $\mathbb{Z}[1/2]$. -/
theorem a2Coeff_two_integral (n : ℤ) (r : ZMod 4) : IsTwoIntegral (a2Coeff n r) := by
  obtain ⟨hE2q, hE4q, hE6q, hthq⟩ := map_E_int_rat r
  obtain ⟨hE2m, hE4m, hE6m⟩ := map_E_int_mod3
  have hE6E2_eq : E6SeriesInt * E2SeriesInt - E4SeriesInt ^ 2 =
      (-1008 : PowerSeries ℤ) * DSeries (TauCeti.divisorSumSeries (R := ℤ) 5) := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hm := congrArg ((2 : ℚ) • ·) DSeries_E6SeriesRat
    rw [smul_smul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul, mul_comm E2SeriesRat] at hm
    rw [map_sub, map_mul, map_pow, map_mul, map_neg, map_ofNat, hE2q, hE4q, hE6q, ← hm]
    ext m; simp [E6SeriesRat, DSeries_sub, PowerSeries.coeff_map, PowerSeries.coeff_ofNat_mul,
      TauCeti.coeff_divisorSumSeries]; ring
  let S5D : PowerSeries ℤ := (-336 : PowerSeries ℤ) * DSeries (TauCeti.divisorSumSeries (R := ℤ) 5)
  let M2Int : PowerSeries ℤ :=
    PowerSeries.expand 8 (by decide) E6SeriesInt * DSeries (DSeries (thetaSeriesInt r)) +
      (PowerSeries.expand 8 (by decide) E4SeriesInt ^ 2 -
        2 * PowerSeries.expand 8 (by decide) E6SeriesInt *
          PowerSeries.expand 8 (by decide) E2SeriesInt) * DSeries (thetaSeriesInt r) +
      PowerSeries.expand 8 (by decide) E2SeriesInt * PowerSeries.expand 8 (by decide) S5D *
        thetaSeriesInt r
  have hM2m : M2Int.map (Int.castRingHom (ZMod 3)) = 0 := by
    have hS5m : S5D.map (Int.castRingHom (ZMod 3)) = 0 := by
      dsimp only [S5D]; rw [map_mul, map_neg, map_ofNat, ← map_ofNat PowerSeries.C 336,
        show (336 : ZMod 3) = 0 by decide, map_zero, neg_zero, zero_mul]
    have hmod_th : (DSeries (DSeries (thetaSeriesInt r)) - DSeries (thetaSeriesInt r)).map
        (Int.castRingHom (ZMod 3)) = 0 := by
      ext m; simp only [map_sub, PowerSeries.coeff_map, coeff_DSeries, map_zero, map_mul,
        eq_intCast, Int.cast_natCast]
      by_cases hm0 : m = 0
      · simp [hm0]
      · by_cases hsq : Nat.sqrt m * Nat.sqrt m = m
        · have h3 : ∀ x : ZMod 3, (x * x) * (x * x) - (x * x) = 0 := by decide
          have hmq : (m : ZMod 3) = (Nat.sqrt m : ZMod 3) * (Nat.sqrt m : ZMod 3) := by
            conv_lhs => rw [← hsq, Nat.cast_mul]
          set c : ZMod 3 := ((thetaSeriesInt r).coeff m : ZMod 3)
          calc (m : ZMod 3) * ((m : ZMod 3) * c) - (m : ZMod 3) * c
              = ((m : ZMod 3) * (m : ZMod 3) - (m : ZMod 3)) * c := by ring
            _ = 0 := by rw [hmq, h3, zero_mul]
        · simp [thetaSeriesInt, hm0, hsq]
    simp only [M2Int, map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_expand,
      hE2m, hE4m, hE6m, hS5m, map_one, map_zero, mul_zero, zero_mul, add_zero]
    rw [map_sub] at hmod_th; linear_combination hmod_th
  obtain ⟨N2FourInt, hN2FourInt⟩ := div_three_powerSeries hM2m
  have hN2_rat : (2 ^ 2 : ℚ) • N2SeriesRat r = N2FourInt.map (Int.castRingHom ℚ) := by
    obtain ⟨hD1, hD2⟩ := D8_theta_map r
    have hS5q : PowerSeries.expand 8 (by decide) E6SeriesRat *
          PowerSeries.expand 8 (by decide) E2SeriesRat -
          PowerSeries.expand 8 (by decide) E4SeriesRat ^ 2 =
        (3 : ℚ) • (PowerSeries.expand 8 (by decide) S5D).map (Int.castRingHom ℚ) := by
      have hm := congrArg (PowerSeries.expand 8 (by decide))
        (congrArg (PowerSeries.map (Int.castRingHom ℚ)) hE6E2_eq)
      simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, hE2q, hE4q, hE6q] at hm
      rw [hm, PowerSeries.map_expand]; simp only [S5D, map_mul, map_neg, map_ofNat]
      ext m; simp [PowerSeries.coeff_ofNat_mul]; ring
    apply smul_cancel_rat (by norm_num : (48 : ℚ) ≠ 0)
    have hm' : (48 : ℚ) • N2FourInt.map (Int.castRingHom ℚ) =
        (16 : ℚ) • M2Int.map (Int.castRingHom ℚ) := by
      have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hN2FourInt
      rw [map_mul, map_ofNat] at hm; ext m; have := congrArg (PowerSeries.coeff m) hm
      simp only [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_smul, smul_eq_mul] at this ⊢
      linarith
    rw [show (2 ^ 2 : ℚ) = 4 by norm_num, smul_smul, show (48 : ℚ) * 4 = 192 by norm_num, hm',
      N2SeriesRat_eq r, hD2, hD1, hS5q]
    simp only [M2Int, map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_expand,
      hE2q, hE4q, hE6q, hthq, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    norm_num; simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  exact two_integral_of_int_lift (by norm_num) hN2_rat n
/-- Every odd prime does not divide the denominator of $a_0(n, r)$. -/
theorem a0Coeff_not_odd_prime_dvd_den (n : ℤ) (r : ZMod 4) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : ¬ p ∣ (a0Coeff n r).den := (a0Coeff_two_integral n r).not_prime_dvd_den hp hp2
/-- Every odd prime does not divide the denominator of $a_2(n, r)$. -/
theorem a2Coeff_not_odd_prime_dvd_den (n : ℤ) (r : ZMod 4) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : ¬ p ∣ (a2Coeff n r).den := (a2Coeff_two_integral n r).not_prime_dvd_den hp hp2

private lemma N0_N2_one_coeff_one_nine :
    (N0SeriesRat 1).coeff 1 = 0 ∧ (N2SeriesRat 1).coeff 1 = 0 ∧
    (N0SeriesRat 1).coeff 9 = -640 ∧ (N2SeriesRat 1).coeff 9 = 64 := by
  obtain ⟨hE2_0, hE4_0, hE6_0, hE46_0, hE4sq_0, _⟩ := E_rat_coeff_zero
  have hE1 : E2SeriesRat.coeff 1 = -24 ∧ E4SeriesRat.coeff 1 = 240 ∧ E6SeriesRat.coeff 1 = -504 :=
    ⟨by simp [E2SeriesRat, TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_apply],
     by simp [E4SeriesRat, TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_apply],
     by simp [E6SeriesRat, TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_apply]⟩
  have hE46_1 : (E4SeriesRat * E6SeriesRat).coeff 1 = -264 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, hE4_0, hE6_0, hE1.2.1, hE1.2.2]; norm_num
  have hE4sq_1 : (E4SeriesRat ^ 2).coeff 1 = 480 := by
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, hE4_0, hE1.2.1]; norm_num
  have hsq9 : Nat.sqrt 9 = 3 := by rw [show 9 = 3 * 3 from rfl, Nat.sqrt_eq]
  have hth1 : (thetaSeriesRat 1).coeff 1 = 1 := by simpa using (thetaSeriesRat_coeff_leading 1).2.1
  have hth9 : (thetaSeriesRat 1).coeff 9 = 1 := by
    simp [thetaSeriesRat, hsq9, show (3 : ZMod 4) ≠ 1 by decide, show (-3 : ZMod 4) = 1 by decide]
  obtain ⟨hs1_1, hs2_1⟩ := serreHalf_thetaSeriesRat_coeff_of_lt_eight 1 (by decide : 1 < 8)
  rw [hth1] at hs1_1 hs2_1
  have hs1_9 : (serreHalfSeriesRat (1 / 2) (thetaSeriesRat 1)).coeff 9 = 25 / 12 := by
    rw [serreHalfSeriesRat, map_sub, map_smul, coeff_D8Series,
      coeff_expand_eight_mul_nine, hE2_0, hE1.1, hth1, hth9]; norm_num
  have hs2_9 : (serreHalfSeriesRat (5 / 2)
      (serreHalfSeriesRat (1 / 2) (thetaSeriesRat 1))).coeff 9 = 335 / 144 := by
    rw [serreHalfSeriesRat, map_sub, map_smul, coeff_D8Series,
      coeff_expand_eight_mul_nine, hE2_0, hE1.1, hs1_1, hs1_9]; norm_num
  have hA1 : (A0SeriesRat 1).coeff 1 = 1 ∧ (A1SeriesRat 1).coeff 1 = 1 / 12 ∧
      (A2SeriesRat 1).coeff 1 = -1 / 144 :=
    ⟨by rw [A0SeriesRat, coeff_expand_eight_mul_of_lt_eight _ _ (by decide), hE46_0, hth1, one_mul],
     by rw [A1SeriesRat, coeff_expand_eight_mul_of_lt_eight _ _ (by decide), hE4sq_0, hs1_1]
        norm_num,
     by rw [A2SeriesRat, coeff_expand_eight_mul_of_lt_eight _ _ (by decide), hE6_0, hs2_1]
        norm_num⟩
  have hA9 : (A0SeriesRat 1).coeff 9 = -263 ∧ (A1SeriesRat 1).coeff 9 = 505 / 12 ∧
      (A2SeriesRat 1).coeff 9 = 839 / 144 :=
    ⟨by rw [A0SeriesRat, coeff_expand_eight_mul_nine, hE46_0, hE46_1, hth1, hth9]; norm_num,
     by rw [A1SeriesRat, coeff_expand_eight_mul_nine, hE4sq_0, hE4sq_1, hs1_1, hs1_9]; norm_num,
     by rw [A2SeriesRat, coeff_expand_eight_mul_nine, hE6_0, hE1.2.2, hs2_1, hs2_9]; norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    [rw [N0SeriesRat]; rw [N2SeriesRat]; rw [N0SeriesRat]; rw [N2SeriesRat]] <;>
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hA1.1, hA1.2.1, hA1.2.2, hA9.1, hA9.2.1,
      hA9.2.2] <;> norm_num
private lemma thetaSeriesRat_neg (r : ZMod 4) : thetaSeriesRat (-r) = thetaSeriesRat r := by
  ext m; simp only [thetaSeriesRat, PowerSeries.coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0; simp [neg_eq_zero]
  · simp only [hm0, ↓reduceIte]; by_cases hsq : Nat.sqrt m * Nat.sqrt m = m
    · simp only [hsq, ↓reduceIte]; set x : ZMod 4 := (Nat.sqrt m : ZMod 4)
      have hx : (-(Nat.sqrt m : ℤ) : ZMod 4) = -x := by simp [x]
      have h1 : (x = -r) ↔ (-x = r) :=
        ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
      have h2 : (-x = -r) ↔ (x = r) :=
        ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
      rw [hx, if_congr h1 rfl rfl, if_congr h2 rfl rfl]; ring
    · simp [hsq]

/-- First positive coefficient of $\mathcal P_0$ in component $r = 1$: $a_0(1, 1) = -640$. -/
theorem a0Coeff_one_one : a0Coeff 1 1 = -640 := by
  obtain ⟨hN0_1, -, hN0_9, -⟩ := N0_N2_one_coeff_one_nine
  simp only [a0Coeff, show ¬ (1 : ℤ) < -8 by decide, ↓reduceIte,
    show (1 + 8 : ℤ).toNat = 9 by decide, P0ShiftedSeriesRat, coeff_expand_eight_mul_nine,
    E_rat_coeff_zero.2.2.2.2.2, hN0_1, hN0_9, mul_zero, add_zero, one_mul]
/-- First positive coefficient of $\mathcal P_0$ in component $r = 3$: $a_0(1, 3) = -640$. -/
theorem a0Coeff_one_three : a0Coeff 1 3 = -640 := by
  have hP : P0ShiftedSeriesRat 3 = P0ShiftedSeriesRat 1 := by
    simp only [P0ShiftedSeriesRat, N0SeriesRat, A0SeriesRat, A1SeriesRat, A2SeriesRat,
      show (3 : ZMod 4) = -1 by decide, thetaSeriesRat_neg]
  simpa [a0Coeff, hP] using a0Coeff_one_one
/-- First positive coefficient of $\mathcal P_2$ in component $r = 1$: $a_2(1, 1) = 64$. -/
theorem a2Coeff_one_one : a2Coeff 1 1 = 64 := by
  obtain ⟨-, hN2_1, -, hN2_9⟩ := N0_N2_one_coeff_one_nine
  simp only [a2Coeff, show ¬ (1 : ℤ) < -8 by decide, ↓reduceIte,
    show (1 + 8 : ℤ).toNat = 9 by decide, P2ShiftedSeriesRat, coeff_expand_eight_mul_nine,
    E_rat_coeff_zero.2.2.2.2.2, hN2_1, hN2_9, mul_zero, add_zero, one_mul]
/-- First positive coefficient of $\mathcal P_2$ in component $r = 3$: $a_2(1, 3) = 64$. -/
theorem a2Coeff_one_three : a2Coeff 1 3 = 64 := by
  have hP : P2ShiftedSeriesRat 3 = P2ShiftedSeriesRat 1 := by
    simp only [P2ShiftedSeriesRat, N2SeriesRat, A0SeriesRat, A1SeriesRat, A2SeriesRat,
      show (3 : ZMod 4) = -1 by decide, thetaSeriesRat_neg]
  simpa [a2Coeff, hP] using a2Coeff_one_one

end
end Papers.arxiv_2607_19427
