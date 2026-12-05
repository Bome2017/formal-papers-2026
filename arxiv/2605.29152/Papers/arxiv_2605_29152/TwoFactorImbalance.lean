module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, and Tomaso Poggio,
"Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias",
arXiv:2605.29152 (v1), https://arxiv.org/abs/2605.29152v1. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2605_29152.Defs

import PaperLib.Analysis.Matrix.KroneckerGradient
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Two-Factor Linear Network Imbalance Dynamics (`arXiv:2605.29152`)

Formalization of the two-factor linear network imbalance results in Appendix G of Mohua Das,
Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, and Tomaso Poggio,
*"Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias"*
(`arXiv:2605.29152v1`, `arxiv.tex`).

## Main declarations

* **Chain-rule gradient identities**:
  `hasGradientAt_comp_mul_left`, `hasGradientAt_comp_mul_right`,
  `gradient_comp_mul_left`, `gradient_comp_mul_right`,
  `hasDerivAt_comp_mul_left`, `hasDerivAt_comp_mul_right`.
* **Two-factor imbalance matrix** (`D(U, V) = U^\top U - V V^\top`):
  `twoFactorImbalance`, `twoFactorImbalance_def`, `twoFactorImbalance_transpose`,
  `twoFactorImbalance_smul`, `twoFactorImbalance_zero`, `twoFactorImbalance_fin_one`.
* **Gradient flow conservation**:
  `twoFactorImbalance_hasDerivAt_zero`, `twoFactorImbalance_loss_hasDerivAt_zero`,
  `twoFactorImbalance_eq_of_gradientFlow`, `twoFactorImbalance_eq_of_gradientFlow_all`,
  `twoFactorImbalance_loss_eq_of_gradientFlow`.
* **Scalar factor norm determination**:
  `scalar_norm_sq_eq_of_imbalance`, `scalar_euclidean_norm_sq_eq_of_imbalance`,
  `scalar_gradientFlow_norm_sq`, `scalar_norm_sq_mono_abs_imbalance`,
  `scalar_norm_sq_strictMono_abs_imbalance`, `two_mul_abs_le_scalar_norm_sq`.
* **Continuous-time $L_2$ weight decay**:
  `twoFactorImbalance_decay_hasDerivAt`, `twoFactorImbalance_decay_loss_hasDerivAt`,
  `twoFactorImbalance_decay_eq`, `twoFactorImbalance_decay_eq_all`,
  `twoFactorImbalance_decay_loss_eq`, `norm_twoFactorImbalance_decay_eq`,
  `norm_twoFactorImbalance_decay_le`.
* **Coupled discrete weight decay and finite-step leakage**:
  `twoFactorImbalance_discreteWeightDecay_step`,
  `twoFactorImbalance_discreteWeightDecay_rollout`, `prod_one_sub_sq_le_exp`,
  `prod_one_sub_sq_le_exp_l2Clock`, `twoFactorImbalance_discrete_sub_eq`,
  `twoFactorImbalance_discrete_rollout`.

## Source correspondence

From `arxiv.tex` (`\label{app:toy_model}`, Appendix G):
* Chain-rule gradients (lines 1653–1662): `hasGradientAt_comp_mul_{left,right}`,
  `gradient_comp_mul_{left,right}`, `hasDerivAt_comp_mul_{left,right}`.
* Imbalance definition & basic properties (lines 1670–1675): `twoFactorImbalance`,
  `twoFactorImbalance_*`.
* Proposition 1 & Proposition 2 (lines 1677–1776): `twoFactorImbalance_hasDerivAt_zero`,
  `twoFactorImbalance_loss_hasDerivAt_zero`, `twoFactorImbalance_eq_of_gradientFlow*`,
  `twoFactorImbalance_loss_eq_of_gradientFlow`, `scalar_norm_sq_*`,
  `scalar_euclidean_norm_sq_*`, `scalar_gradientFlow_norm_sq`,
  `two_mul_abs_le_scalar_norm_sq`.
* Proposition 3, Proposition 4 & Proposition 5 (lines 1788–2012):
  `twoFactorImbalance_decay_*`, `norm_twoFactorImbalance_decay_*`,
  `twoFactorImbalance_discreteWeightDecay_*`, `prod_one_sub_sq_le_exp*`,
  `twoFactorImbalance_discrete_*`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29152

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Chain-rule gradient identities for matrix and scalar factorizations -/

section ChainRule

private def mulLeftCLM {dOut r dIn : ℕ} (V : Matrix (Fin r) (Fin dIn) ℝ) :
    Matrix (Fin dOut) (Fin r) ℝ →L[ℝ] Matrix (Fin dOut) (Fin dIn) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun U' ↦ U' * V
      map_add' := fun U₁ U₂ ↦ Matrix.add_mul U₁ U₂ V
      map_smul' := fun c U' ↦ Matrix.smul_mul c U' V }
    ‖V‖ fun U' ↦ (Matrix.frobenius_norm_mul U' V).trans_eq (mul_comm _ _)

private def mulRightCLM {dOut r dIn : ℕ} (U : Matrix (Fin dOut) (Fin r) ℝ) :
    Matrix (Fin r) (Fin dIn) ℝ →L[ℝ] Matrix (Fin dOut) (Fin dIn) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun V' ↦ U * V'
      map_add' := fun V₁ V₂ ↦ Matrix.mul_add U V₁ V₂
      map_smul' := fun c V' ↦ Matrix.mul_smul U c V' }
    ‖U‖ (Matrix.frobenius_norm_mul U)

private lemma frobenius_inner_mul_right {dOut r dIn : ℕ}
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) (H : Matrix (Fin dOut) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin dIn) ℝ) :
    ⟪G, H * V⟫_ℝ = ⟪G * Vᵀ, H⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
  ring

private lemma frobenius_inner_mul_left {dOut r dIn : ℕ}
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) (U : Matrix (Fin dOut) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin dIn) ℝ) :
    ⟪G, U * H⟫_ℝ = ⟪Uᵀ * G, H⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ i, G x y * (U x i * H i y)
      = ∑ y, ∑ x, ∑ i, G x y * (U x i * H i y) := Finset.sum_comm
    _ = ∑ y, ∑ i, ∑ x, G x y * (U x i * H i y) :=
      Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ y, ∑ x, G x y * (U x i * H i y) := Finset.sum_comm
    _ = ∑ x, ∑ j, ∑ i, U i x * G i j * H x j :=
      Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ Finset.sum_congr (M := ℝ) rfl fun _ _ ↦
        Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ by ring

/-- Left-factor Frobenius gradient chain rule: if `ϕ` has Frobenius gradient `G` at `U * V`,
then `U' ↦ ϕ (U' * V)` has Frobenius gradient `G * Vᵀ` at `U`. -/
theorem hasGradientAt_comp_mul_left {dOut r dIn : ℕ}
    {ϕ : Matrix (Fin dOut) (Fin dIn) ℝ → ℝ} {G : Matrix (Fin dOut) (Fin dIn) ℝ}
    {U : Matrix (Fin dOut) (Fin r) ℝ} {V : Matrix (Fin r) (Fin dIn) ℝ}
    (hϕ : HasGradientAt ϕ G (U * V)) :
    HasGradientAt (fun U' ↦ ϕ (U' * V)) (G * Vᵀ) U := by
  rw [Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM] at hϕ ⊢
  refine (hϕ.comp U (mulLeftCLM (dOut := dOut) V).hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro H
  change G.frobeniusInnerCLM (H * V) = (G * Vᵀ).frobeniusInnerCLM H
  rw [Matrix.frobeniusInnerCLM_apply, Matrix.frobeniusInnerCLM_apply]
  exact frobenius_inner_mul_right G H V

/-- Right-factor Frobenius gradient chain rule: if `ϕ` has Frobenius gradient `G` at `U * V`,
then `V' ↦ ϕ (U * V')` has Frobenius gradient `Uᵀ * G` at `V`. -/
theorem hasGradientAt_comp_mul_right {dOut r dIn : ℕ}
    {ϕ : Matrix (Fin dOut) (Fin dIn) ℝ → ℝ} {G : Matrix (Fin dOut) (Fin dIn) ℝ}
    {U : Matrix (Fin dOut) (Fin r) ℝ} {V : Matrix (Fin r) (Fin dIn) ℝ}
    (hϕ : HasGradientAt ϕ G (U * V)) :
    HasGradientAt (fun V' ↦ ϕ (U * V')) (Uᵀ * G) V := by
  rw [Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM] at hϕ ⊢
  refine (hϕ.comp V (mulRightCLM (dIn := dIn) U).hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro H
  change G.frobeniusInnerCLM (U * H) = (Uᵀ * G).frobeniusInnerCLM H
  rw [Matrix.frobeniusInnerCLM_apply, Matrix.frobeniusInnerCLM_apply]
  exact frobenius_inner_mul_left G U H

/-- Left-factor Frobenius `gradient` formula: if `ϕ` is differentiable at `U * V`, then
`gradient (fun U' ↦ ϕ (U' * V)) U = gradient ϕ (U * V) * Vᵀ`. -/
theorem gradient_comp_mul_left {dOut r dIn : ℕ}
    {ϕ : Matrix (Fin dOut) (Fin dIn) ℝ → ℝ}
    {U : Matrix (Fin dOut) (Fin r) ℝ} {V : Matrix (Fin r) (Fin dIn) ℝ}
    (hϕ : DifferentiableAt ℝ ϕ (U * V)) :
    gradient (fun U' ↦ ϕ (U' * V)) U = gradient ϕ (U * V) * Vᵀ :=
  (hasGradientAt_comp_mul_left (Matrix.hasGradientAt_of_differentiableAt hϕ)).gradient

/-- Right-factor Frobenius `gradient` formula: if `ϕ` is differentiable at `U * V`, then
`gradient (fun V' ↦ ϕ (U * V')) V = Uᵀ * gradient ϕ (U * V)`. -/
theorem gradient_comp_mul_right {dOut r dIn : ℕ}
    {ϕ : Matrix (Fin dOut) (Fin dIn) ℝ → ℝ}
    {U : Matrix (Fin dOut) (Fin r) ℝ} {V : Matrix (Fin r) (Fin dIn) ℝ}
    (hϕ : DifferentiableAt ℝ ϕ (U * V)) :
    gradient (fun V' ↦ ϕ (U * V')) V = Uᵀ * gradient ϕ (U * V) :=
  (hasGradientAt_comp_mul_right (Matrix.hasGradientAt_of_differentiableAt hϕ)).gradient

end ChainRule

/-- Scalar left-factor chain rule: if `ϕ` has derivative `g` at `a * b`, then `a' ↦ ϕ (a' * b)`
has derivative `g * b` at `a`. -/
theorem hasDerivAt_comp_mul_left {ϕ : ℝ → ℝ} {a b g : ℝ} (hϕ : HasDerivAt ϕ g (a * b)) :
    HasDerivAt (fun a' ↦ ϕ (a' * b)) (g * b) a := by
  have h := hϕ.comp a ((hasDerivAt_id a).mul_const b)
  rwa [one_mul] at h

/-- Scalar right-factor chain rule: if `ϕ` has derivative `g` at `a * b`, then `b' ↦ ϕ (a * b')`
has derivative `g * a` at `b`. -/
theorem hasDerivAt_comp_mul_right {ϕ : ℝ → ℝ} {a b g : ℝ} (hϕ : HasDerivAt ϕ g (a * b)) :
    HasDerivAt (fun b' ↦ ϕ (a * b')) (g * a) b := by
  have h := hϕ.comp b ((hasDerivAt_id b).const_mul a)
  rwa [mul_one] at h

/-! ### Two-factor imbalance matrix -/

/-- Two-factor imbalance matrix `D(U, V) = Uᵀ * U - V * Vᵀ`. -/
def twoFactorImbalance {dOut r dIn : ℕ}
    (U : Matrix (Fin dOut) (Fin r) ℝ) (V : Matrix (Fin r) (Fin dIn) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Uᵀ * U - V * Vᵀ

/-- Defining formula for `twoFactorImbalance`. -/
theorem twoFactorImbalance_def {dOut r dIn : ℕ}
    (U : Matrix (Fin dOut) (Fin r) ℝ) (V : Matrix (Fin r) (Fin dIn) ℝ) :
    twoFactorImbalance U V = Uᵀ * U - V * Vᵀ := rfl

@[simp, grind =]
theorem twoFactorImbalance_transpose {dOut r dIn : ℕ}
    (U : Matrix (Fin dOut) (Fin r) ℝ) (V : Matrix (Fin r) (Fin dIn) ℝ) :
    (twoFactorImbalance U V)ᵀ = twoFactorImbalance U V := by
  simp [twoFactorImbalance_def, Matrix.transpose_sub, Matrix.transpose_mul]

@[simp, grind =]
theorem twoFactorImbalance_smul {dOut r dIn : ℕ} (c : ℝ)
    (U : Matrix (Fin dOut) (Fin r) ℝ) (V : Matrix (Fin r) (Fin dIn) ℝ) :
    twoFactorImbalance (c • U) (c • V) = c ^ 2 • twoFactorImbalance U V := by
  rw [twoFactorImbalance_def, twoFactorImbalance_def]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, smul_sub]

@[simp, grind =]
theorem twoFactorImbalance_zero {dOut r dIn : ℕ} :
    twoFactorImbalance (0 : Matrix (Fin dOut) (Fin r) ℝ)
      (0 : Matrix (Fin r) (Fin dIn) ℝ) = 0 := by
  simp [twoFactorImbalance_def]

/-- In the `1 × 1` scalar case, the `(0, 0)` entry of `twoFactorImbalance U V` is
`U 0 0 ^ 2 - V 0 0 ^ 2`. -/
theorem twoFactorImbalance_fin_one (U V : Matrix (Fin 1) (Fin 1) ℝ) :
    twoFactorImbalance U V 0 0 = U 0 0 ^ 2 - V 0 0 ^ 2 := by
  simp [twoFactorImbalance_def, Matrix.mul_apply, sq]

/-! ### Continuous-time $L_2$ decay and gradient flow conservation -/

private lemma hasDerivAt_matrix_iff {m n : ℕ}
    {γ : ℝ → Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin m) (Fin n) ℝ} {t₀ : ℝ} :
    HasDerivAt γ V t₀ ↔ ∀ i j, HasDerivAt (fun t ↦ γ t i j) (V i j) t₀ := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (γ (t₀ + t) - γ t₀))
        (nhdsWithin 0 {0}ᶜ) (nhds ((ContinuousLinearMap.toSpanSingleton ℝ V) 1)) := by
      refine (h.hasFDerivAt.hasFDerivWithinAt (s := Set.univ)).lim
        (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)
        (Filter.Eventually.of_forall fun _ ↦ trivial) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (inv_mul_cancel₀ ht).symm
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hlim
    exact hasDerivAt_iff_tendsto_slope_zero.mpr
      (((continuous_id.matrix_elem i j).tendsto V).comp hlim)
  · let φ : ℝ → (Fin m → Fin n → ℝ) := fun t i j ↦ γ t i j
    let φ' : Fin m → Fin n → ℝ := fun i j ↦ V i j
    have hφ : HasDerivAt φ φ' t₀ := hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
    let toMat : (Fin m → Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_id.matrixOf }
    have hcomp := (toMat.hasFDerivAt.comp t₀ hφ.hasFDerivAt).hasDerivAt
    have hfn : ⇑toMat ∘ φ = γ := rfl
    have hval : (toMat ∘SL ContinuousLinearMap.toSpanSingleton ℝ φ') 1 = V := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, toMat, ContinuousLinearMap.coe_mk', φ']
      rfl
    rwa [hfn, hval] at hcomp

private lemma hasDerivAt_matrix_mul {l m n : ℕ}
    {A : ℝ → Matrix (Fin l) (Fin m) ℝ} {B : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {A' : Matrix (Fin l) (Fin m) ℝ} {B' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A t * B' + A' * B t) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  have hsum := HasDerivAt.sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_matrix_iff.mp hA i k).mul (hasDerivAt_matrix_iff.mp hB k j)
  convert hsum using 1
  · ext s
    simp [Finset.sum_apply]
  · simp only [Finset.sum_add_distrib, add_comm]

private lemma hasDerivAt_matrix_transpose {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s)ᵀ) A'ᵀ t :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_matrix_iff.mp hA j i

/-- Along coupled continuous-time $L_2$ weight decay `U' = -G * Vᵀ - lam • U` and
`V' = -Uᵀ * G - lam • V`, the imbalance satisfies `D'(t) = (-2 * lam) • D(t)`. -/
theorem twoFactorImbalance_decay_hasDerivAt {dOut r dIn : ℕ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ}
    {G : ℝ → Matrix (Fin dOut) (Fin dIn) ℝ} {lam t : ℝ}
    (hU : HasDerivAt U (-G t * (V t)ᵀ - lam • U t) t)
    (hV : HasDerivAt V (-(U t)ᵀ * G t - lam • V t) t) :
    HasDerivAt (fun s ↦ twoFactorImbalance (U s) (V s))
      ((-2 * lam) • twoFactorImbalance (U t) (V t)) t := by
  have h1 := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hU) hU
  have h2 := hasDerivAt_matrix_mul hV (hasDerivAt_matrix_transpose hV)
  have hsub : HasDerivAt (fun s ↦ twoFactorImbalance (U s) (V s))
      (((U t)ᵀ * (-G t * (V t)ᵀ - lam • U t) +
        (-G t * (V t)ᵀ - lam • U t)ᵀ * U t) -
       (V t * (-(U t)ᵀ * G t - lam • V t)ᵀ +
        (-(U t)ᵀ * G t - lam • V t) * (V t)ᵀ)) t :=
    hasDerivAt_matrix_iff.mpr fun i j ↦
      (hasDerivAt_matrix_iff.mp h1 i j).sub (hasDerivAt_matrix_iff.mp h2 i j)
  convert hsub using 2
  rw [twoFactorImbalance_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_neg,
    Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Along Euclidean gradient flow `U' = -G * Vᵀ` and `V' = -Uᵀ * G`, the imbalance has
zero derivative. -/
theorem twoFactorImbalance_hasDerivAt_zero {dOut r dIn : ℕ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ}
    {G : ℝ → Matrix (Fin dOut) (Fin dIn) ℝ} {t : ℝ}
    (hU : HasDerivAt U (-G t * (V t)ᵀ) t)
    (hV : HasDerivAt V (-(U t)ᵀ * G t) t) :
    HasDerivAt (fun s ↦ twoFactorImbalance (U s) (V s)) 0 t := by
  simpa using twoFactorImbalance_decay_hasDerivAt (lam := 0)
    (by simpa using hU) (by simpa using hV)

private lemma twoFactorImbalance_decay_eqOn {dOut r dIn : ℕ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ}
    {G : ℝ → Matrix (Fin dOut) (Fin dIn) ℝ} {lam : ℝ}
    (J : Set ℝ) (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J) {t : ℝ} (ht : t ∈ J)
    (hU : ∀ s ∈ J, HasDerivAt U (-G s * (V s)ᵀ - lam • U s) s)
    (hV : ∀ s ∈ J, HasDerivAt V (-(U s)ᵀ * G s - lam • V s) s) :
    twoFactorImbalance (U t) (V t) =
      Real.exp (-2 * lam * t) • twoFactorImbalance (U 0) (V 0) := by
  have hode := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    (J := J) hJ (g := fun _ ↦ -2 * lam) continuousOn_const
    (P := fun s ↦ twoFactorImbalance (U s) (V s))
    (fun s hs ↦ (twoFactorImbalance_decay_hasDerivAt (hU s hs) (hV s hs)).hasDerivWithinAt)
    h0 ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hode
  rwa [show (-2 : ℝ) * lam * t = t * (-2 * lam) by ring]

/-- Coupled continuous-time $L_2$ weight decay on `[0, t]` contracts imbalance exponentially:
`D(t) = Real.exp (-2 * lam * t) • D(0)`. -/
theorem twoFactorImbalance_decay_eq {dOut r dIn : ℕ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ}
    {G : ℝ → Matrix (Fin dOut) (Fin dIn) ℝ} {lam t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ s ∈ Set.Icc 0 t, HasDerivAt U (-G s * (V s)ᵀ - lam • U s) s)
    (hV : ∀ s ∈ Set.Icc 0 t, HasDerivAt V (-(U s)ᵀ * G s - lam • V s) s) :
    twoFactorImbalance (U t) (V t) =
      Real.exp (-2 * lam * t) • twoFactorImbalance (U 0) (V 0) :=
  twoFactorImbalance_decay_eqOn (Set.Icc 0 t) Set.ordConnected_Icc ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ hU hV

/-- Global version of `twoFactorImbalance_decay_eq` for all `t : ℝ`. -/
theorem twoFactorImbalance_decay_eq_all {dOut r dIn : ℕ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ}
    {G : ℝ → Matrix (Fin dOut) (Fin dIn) ℝ} {lam : ℝ}
    (hU : ∀ s : ℝ, HasDerivAt U (-G s * (V s)ᵀ - lam • U s) s)
    (hV : ∀ s : ℝ, HasDerivAt V (-(U s)ᵀ * G s - lam • V s) s) (t : ℝ) :
    twoFactorImbalance (U t) (V t) =
      Real.exp (-2 * lam * t) • twoFactorImbalance (U 0) (V 0) :=
  twoFactorImbalance_decay_eqOn Set.univ Set.ordConnected_univ (Set.mem_univ 0) (Set.mem_univ t)
    (fun s _ ↦ hU s) (fun s _ ↦ hV s)

/-- Frobenius norm identity under continuous-time $L_2$ decay on `[0, t]`. -/
theorem norm_twoFactorImbalance_decay_eq {dOut r dIn : ℕ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ}
    {G : ℝ → Matrix (Fin dOut) (Fin dIn) ℝ} {lam t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ s ∈ Set.Icc 0 t, HasDerivAt U (-G s * (V s)ᵀ - lam • U s) s)
    (hV : ∀ s ∈ Set.Icc 0 t, HasDerivAt V (-(U s)ᵀ * G s - lam • V s) s) :
    ‖twoFactorImbalance (U t) (V t)‖ =
      Real.exp (-2 * lam * t) * ‖twoFactorImbalance (U 0) (V 0)‖ := by
  rw [twoFactorImbalance_decay_eq ht hU hV, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Nonnegative continuous-time $L_2$ decay (`0 ≤ lam`) contracts the Frobenius norm of
imbalance on `[0, t]`. -/
theorem norm_twoFactorImbalance_decay_le {dOut r dIn : ℕ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ}
    {G : ℝ → Matrix (Fin dOut) (Fin dIn) ℝ} {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hU : ∀ s ∈ Set.Icc 0 t, HasDerivAt U (-G s * (V s)ᵀ - lam • U s) s)
    (hV : ∀ s ∈ Set.Icc 0 t, HasDerivAt V (-(U s)ᵀ * G s - lam • V s) s) :
    ‖twoFactorImbalance (U t) (V t)‖ ≤ ‖twoFactorImbalance (U 0) (V 0)‖ := by
  rw [norm_twoFactorImbalance_decay_eq ht hU hV]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Gradient flow on `[0, t]` (`0 ≤ t`) preserves the imbalance matrix:
`D(U(t), V(t)) = D(U(0), V(0))`. -/
theorem twoFactorImbalance_eq_of_gradientFlow {dOut r dIn : ℕ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ}
    {G : ℝ → Matrix (Fin dOut) (Fin dIn) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ s ∈ Set.Icc 0 t, HasDerivAt U (-G s * (V s)ᵀ) s)
    (hV : ∀ s ∈ Set.Icc 0 t, HasDerivAt V (-(U s)ᵀ * G s) s) :
    twoFactorImbalance (U t) (V t) = twoFactorImbalance (U 0) (V 0) := by
  simpa using twoFactorImbalance_decay_eq (lam := 0) ht
    (fun s hs ↦ by simpa using hU s hs) (fun s hs ↦ by simpa using hV s hs)

/-- Global gradient flow preserves the imbalance matrix for all `t : ℝ`. -/
theorem twoFactorImbalance_eq_of_gradientFlow_all {dOut r dIn : ℕ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ}
    {G : ℝ → Matrix (Fin dOut) (Fin dIn) ℝ}
    (hU : ∀ s : ℝ, HasDerivAt U (-G s * (V s)ᵀ) s)
    (hV : ∀ s : ℝ, HasDerivAt V (-(U s)ᵀ * G s) s) (t : ℝ) :
    twoFactorImbalance (U t) (V t) = twoFactorImbalance (U 0) (V 0) := by
  simpa using twoFactorImbalance_decay_eq_all (lam := 0)
    (fun s ↦ by simpa using hU s) (fun s ↦ by simpa using hV s) t

/-- Differentiable-loss form of coupled continuous-time $L_2$ weight decay: if `ϕ` is
differentiable at `U t * V t` and `U`, `V` evolve by negative Frobenius factor gradients of
`(U', V') ↦ ϕ (U' * V')` plus `-lam` weight decay, then `D'(t) = (-2 * lam) • D(t)`. -/
theorem twoFactorImbalance_decay_loss_hasDerivAt {dOut r dIn : ℕ}
    {ϕ : Matrix (Fin dOut) (Fin dIn) ℝ → ℝ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ} {lam t : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ (U t * V t))
    (hU : HasDerivAt U (-gradient (fun U' ↦ ϕ (U' * V t)) (U t) - lam • U t) t)
    (hV : HasDerivAt V (-gradient (fun V' ↦ ϕ (U t * V')) (V t) - lam • V t) t) :
    HasDerivAt (fun s ↦ twoFactorImbalance (U s) (V s))
      ((-2 * lam) • twoFactorImbalance (U t) (V t)) t := by
  rw [gradient_comp_mul_left hϕ, ← Matrix.neg_mul] at hU
  rw [gradient_comp_mul_right hϕ, ← Matrix.neg_mul] at hV
  exact twoFactorImbalance_decay_hasDerivAt (G := fun s ↦ gradient ϕ (U s * V s)) hU hV

/-- Differentiable-loss form of two-factor Euclidean gradient flow: if `ϕ` is differentiable at
`U t * V t` and `U' = -∇_U ϕ(UV)`, `V' = -∇_V ϕ(UV)`, then `D'(t) = 0`. -/
theorem twoFactorImbalance_loss_hasDerivAt_zero {dOut r dIn : ℕ}
    {ϕ : Matrix (Fin dOut) (Fin dIn) ℝ → ℝ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ} {t : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ (U t * V t))
    (hU : HasDerivAt U (-gradient (fun U' ↦ ϕ (U' * V t)) (U t)) t)
    (hV : HasDerivAt V (-gradient (fun V' ↦ ϕ (U t * V')) (V t)) t) :
    HasDerivAt (fun s ↦ twoFactorImbalance (U s) (V s)) 0 t := by
  simpa using twoFactorImbalance_decay_loss_hasDerivAt (lam := 0) hϕ
    (by simpa using hU) (by simpa using hV)

/-- Differentiable-loss form of continuous-time $L_2$ imbalance contraction on `[0, t]`:
`D(t) = Real.exp (-2 * lam * t) • D(0)`. -/
theorem twoFactorImbalance_decay_loss_eq {dOut r dIn : ℕ}
    {ϕ : Matrix (Fin dOut) (Fin dIn) ℝ → ℝ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ} {lam t : ℝ} (ht : 0 ≤ t)
    (hϕ : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ ϕ (U s * V s))
    (hU : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt U (-gradient (fun U' ↦ ϕ (U' * V s)) (U s) - lam • U s) s)
    (hV : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt V (-gradient (fun V' ↦ ϕ (U s * V')) (V s) - lam • V s) s) :
    twoFactorImbalance (U t) (V t) =
      Real.exp (-2 * lam * t) • twoFactorImbalance (U 0) (V 0) :=
  twoFactorImbalance_decay_eq (G := fun s ↦ gradient ϕ (U s * V s)) ht
    (fun s hs ↦ by
      have h := hU s hs
      rwa [gradient_comp_mul_left (hϕ s hs), ← Matrix.neg_mul] at h)
    (fun s hs ↦ by
      have h := hV s hs
      rwa [gradient_comp_mul_right (hϕ s hs), ← Matrix.neg_mul] at h)

/-- Differentiable-loss form of two-factor Euclidean gradient flow conservation on `[0, t]`:
`D(U(t), V(t)) = D(U(0), V(0))`. -/
theorem twoFactorImbalance_loss_eq_of_gradientFlow {dOut r dIn : ℕ}
    {ϕ : Matrix (Fin dOut) (Fin dIn) ℝ → ℝ}
    {U : ℝ → Matrix (Fin dOut) (Fin r) ℝ}
    {V : ℝ → Matrix (Fin r) (Fin dIn) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hϕ : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ ϕ (U s * V s))
    (hU : ∀ s ∈ Set.Icc 0 t, HasDerivAt U (-gradient (fun U' ↦ ϕ (U' * V s)) (U s)) s)
    (hV : ∀ s ∈ Set.Icc 0 t, HasDerivAt V (-gradient (fun V' ↦ ϕ (U s * V')) (V s)) s) :
    twoFactorImbalance (U t) (V t) = twoFactorImbalance (U 0) (V 0) := by
  simpa using twoFactorImbalance_decay_loss_eq (lam := 0) ht hϕ
    (fun s hs ↦ by simpa using hU s hs) (fun s hs ↦ by simpa using hV s hs)

/-! ### Scalar two-factor norm determination by conserved imbalance -/

/-- Algebraic norm determination in the scalar two-factor model: if `aInf ^ 2 - bInf ^ 2 = D₀`
and `aInf * bInf = pStar`, then `aInf ^ 2 + bInf ^ 2 = Real.sqrt (D₀ ^ 2 + 4 * pStar ^ 2)`. -/
theorem scalar_norm_sq_eq_of_imbalance {aInf bInf D₀ pStar : ℝ}
    (hD : aInf ^ 2 - bInf ^ 2 = D₀) (hp : aInf * bInf = pStar) :
    aInf ^ 2 + bInf ^ 2 = Real.sqrt (D₀ ^ 2 + 4 * pStar ^ 2) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ aInf ^ 2 + bInf ^ 2)]
  congr 1
  rw [← hD, ← hp]
  ring

/-- Squared Euclidean norm in `EuclideanSpace ℝ (Fin 2)` determined by conserved imbalance `D₀`
and product `pStar`. -/
theorem scalar_euclidean_norm_sq_eq_of_imbalance {aInf bInf D₀ pStar : ℝ}
    (hD : aInf ^ 2 - bInf ^ 2 = D₀) (hp : aInf * bInf = pStar) :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![aInf, bInf]‖ ^ 2 =
      Real.sqrt (D₀ ^ 2 + 4 * pStar ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [WithLp.equiv_symm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  exact scalar_norm_sq_eq_of_imbalance hD hp

/-- Scalar gradient flow convergence: if `(a, b)` solves `a' = -g * b`, `b' = -g * a` on
`[0, ∞)` and converges to `(aInf, bInf)` with product `pStar`, then imbalance is conserved and
`aInf ^ 2 + bInf ^ 2 = Real.sqrt ((a 0 ^ 2 - b 0 ^ 2) ^ 2 + 4 * pStar ^ 2)`. -/
theorem scalar_gradientFlow_norm_sq {a b g : ℝ → ℝ} {aInf bInf pStar : ℝ}
    (hflow : ∀ t ≥ 0, HasDerivAt a (-g t * b t) t ∧ HasDerivAt b (-g t * a t) t)
    (haInf : Filter.Tendsto a Filter.atTop (nhds aInf))
    (hbInf : Filter.Tendsto b Filter.atTop (nhds bInf))
    (hp : aInf * bInf = pStar) :
    aInf ^ 2 - bInf ^ 2 = a 0 ^ 2 - b 0 ^ 2 ∧
      aInf ^ 2 + bInf ^ 2 = Real.sqrt ((a 0 ^ 2 - b 0 ^ 2) ^ 2 + 4 * pStar ^ 2) := by
  let U : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s _ _ ↦ a s
  let V : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s _ _ ↦ b s
  let G : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s _ _ ↦ g s
  have hcons : ∀ t ≥ 0, a t ^ 2 - b t ^ 2 = a 0 ^ 2 - b 0 ^ 2 := by
    intro t ht
    have hU : ∀ s ∈ Set.Icc 0 t, HasDerivAt U (-G s * (V s)ᵀ) s := fun s hs ↦
      hasDerivAt_matrix_iff.mpr fun _ _ ↦ by
        convert (hflow s hs.1).1 using 1
        rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        rfl
    have hV : ∀ s ∈ Set.Icc 0 t, HasDerivAt V (-(U s)ᵀ * G s) s := fun s hs ↦
      hasDerivAt_matrix_iff.mpr fun i _ ↦ by
        convert (hflow s hs.1).2 using 1
        rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Fin.eq_zero i]
        change -a s * g s = -g s * a s
        ring
    have h00 := congr_fun (congr_fun (twoFactorImbalance_eq_of_gradientFlow ht hU hV) 0) 0
    rwa [twoFactorImbalance_fin_one, twoFactorImbalance_fin_one] at h00
  have hD : aInf ^ 2 - bInf ^ 2 = a 0 ^ 2 - b 0 ^ 2 := tendsto_nhds_unique
    ((haInf.pow 2).sub (hbInf.pow 2))
    (tendsto_const_nhds.congr' (Filter.eventually_ge_atTop 0 |>.mono fun t ht ↦ (hcons t ht).symm))
  exact ⟨hD, scalar_norm_sq_eq_of_imbalance hD hp⟩

/-- Among scalar factor pairs with equal product, the squared Euclidean norm is monotone in the
absolute imbalance `|a ^ 2 - b ^ 2|`. -/
theorem scalar_norm_sq_mono_abs_imbalance {a₁ b₁ a₂ b₂ : ℝ}
    (hp : a₁ * b₁ = a₂ * b₂) (hD : |a₁ ^ 2 - b₁ ^ 2| ≤ |a₂ ^ 2 - b₂ ^ 2|) :
    a₁ ^ 2 + b₁ ^ 2 ≤ a₂ ^ 2 + b₂ ^ 2 := by
  rw [scalar_norm_sq_eq_of_imbalance rfl rfl,
    scalar_norm_sq_eq_of_imbalance (aInf := a₂) (bInf := b₂) rfl hp.symm]
  exact Real.sqrt_le_sqrt (by linarith [sq_le_sq.mpr hD])

/-- Among scalar factor pairs with equal product, the squared Euclidean norm is strictly
monotone in the absolute imbalance `|a ^ 2 - b ^ 2|`. -/
theorem scalar_norm_sq_strictMono_abs_imbalance {a₁ b₁ a₂ b₂ : ℝ}
    (hp : a₁ * b₁ = a₂ * b₂) (hD : |a₁ ^ 2 - b₁ ^ 2| < |a₂ ^ 2 - b₂ ^ 2|) :
    a₁ ^ 2 + b₁ ^ 2 < a₂ ^ 2 + b₂ ^ 2 := by
  rw [scalar_norm_sq_eq_of_imbalance rfl rfl,
    scalar_norm_sq_eq_of_imbalance (aInf := a₂) (bInf := b₂) rfl hp.symm]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith [sq_lt_sq.mpr hD])

/-- AM-GM lower bound on the scalar squared norm: `2 * |a * b| ≤ a ^ 2 + b ^ 2`. -/
theorem two_mul_abs_le_scalar_norm_sq (a b : ℝ) : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
  rw [scalar_norm_sq_eq_of_imbalance rfl rfl]
  have h4 : Real.sqrt (4 * (a * b) ^ 2) = 2 * |a * b| := by
    rw [show 4 * (a * b) ^ 2 = (2 * |a * b|) ^ 2 by rw [← sq_abs (a * b)]; ring]
    exact Real.sqrt_sq (by positivity)
  exact h4 ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-! ### Coupled discrete weight decay and finite-step leakage -/

private lemma twoFactorImbalance_scaled_step {dOut r dIn : ℕ}
    (U : Matrix (Fin dOut) (Fin r) ℝ) (V : Matrix (Fin r) (Fin dIn) ℝ)
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) (c η : ℝ) :
    twoFactorImbalance (c • U - η • (G * Vᵀ)) (c • V - η • (Uᵀ * G)) =
      c ^ 2 • twoFactorImbalance U V +
        η ^ 2 • (V * Gᵀ * G * Vᵀ - Uᵀ * G * Gᵀ * U) := by
  rw [twoFactorImbalance_def, twoFactorImbalance_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Single-step imbalance recurrence under coupled discrete weight decay with step size `η` and
decay `lam`: `D_{k+1} = (1 - η * lam) ^ 2 • D_k + η ^ 2 • (V * Gᵀ * G * Vᵀ - Uᵀ * G * Gᵀ * U)`. -/
theorem twoFactorImbalance_discreteWeightDecay_step {dOut r dIn : ℕ}
    (U : Matrix (Fin dOut) (Fin r) ℝ) (V : Matrix (Fin r) (Fin dIn) ℝ)
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) (η lam : ℝ) :
    twoFactorImbalance ((1 - η * lam) • U - η • (G * Vᵀ))
      ((1 - η * lam) • V - η • (Uᵀ * G)) =
      (1 - η * lam) ^ 2 • twoFactorImbalance U V +
        η ^ 2 • (V * Gᵀ * G * Vᵀ - Uᵀ * G * Gᵀ * U) :=
  twoFactorImbalance_scaled_step U V G (1 - η * lam) η

private lemma smul_add_smul_rollout {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D L : ℕ → E) (a b : ℕ → ℝ) (K : ℕ)
    (hstep : ∀ k < K, D (k + 1) = a k • D k + b k • L k) :
    D K = (∏ k ∈ Finset.range K, a k) • D 0 +
      ∑ k ∈ Finset.range K, ((∏ j ∈ Finset.Ico (k + 1) K, a j) * b k) • L k := by
  induction K with
  | zero => simp
  | succ K ih =>
    have ih' := ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
    rw [hstep K (Nat.lt_succ_self K), ih', smul_add, Finset.smul_sum, smul_smul,
      Finset.prod_range_succ a K, mul_comm (∏ k ∈ Finset.range K, a k) (a K),
      Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul, add_assoc]
    congr 2
    refine Finset.sum_congr (M := E) rfl fun k hk ↦ ?_
    have hprod := Finset.prod_Ico_succ_top (Finset.mem_range.mp hk) a
    rw [Nat.succ_eq_add_one] at hprod
    rw [smul_smul, ← mul_assoc, mul_comm (a K), ← hprod]

/-- Multi-step unrolling of the imbalance matrix over `K` coupled discrete weight-decay
updates. -/
theorem twoFactorImbalance_discreteWeightDecay_rollout {dOut r dIn : ℕ}
    (U : ℕ → Matrix (Fin dOut) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin r) (Fin dIn) ℝ)
    (G : ℕ → Matrix (Fin dOut) (Fin dIn) ℝ)
    (η : ℕ → ℝ) (lam : ℝ) (K : ℕ)
    (hU : ∀ k < K, U (k + 1) = (1 - η k * lam) • U k - η k • (G k * (V k)ᵀ))
    (hV : ∀ k < K, V (k + 1) = (1 - η k * lam) • V k - η k • ((U k)ᵀ * G k)) :
    twoFactorImbalance (U K) (V K) =
      (∏ k ∈ Finset.range K, (1 - η k * lam) ^ 2) •
        twoFactorImbalance (U 0) (V 0) +
        ∑ k ∈ Finset.range K,
          ((∏ j ∈ Finset.Ico (k + 1) K, (1 - η j * lam) ^ 2) * η k ^ 2) •
            (V k * (G k)ᵀ * G k * (V k)ᵀ - (U k)ᵀ * G k * (G k)ᵀ * U k) := by
  refine smul_add_smul_rollout (E := Matrix (Fin r) (Fin r) ℝ)
    (fun k ↦ twoFactorImbalance (U k) (V k))
    (fun k ↦ V k * (G k)ᵀ * G k * (V k)ᵀ - (U k)ᵀ * G k * (G k)ᵀ * U k)
    (fun k ↦ (1 - η k * lam) ^ 2) (fun k ↦ η k ^ 2) K fun k hk ↦ ?_
  rw [hU k hk, hV k hk]
  exact twoFactorImbalance_discreteWeightDecay_step (U k) (V k) (G k) (η k) lam

/-- Discrete $L_2$ clock bound: when `0 ≤ η k * lam ≤ 1` for all `k < K`, the product of
contraction factors satisfies
`∏ k ∈ Finset.range K, (1 - η k * lam) ^ 2 ≤ Real.exp (-2 * lam * ∑ k ∈ Finset.range K, η k)`. -/
theorem prod_one_sub_sq_le_exp (K : ℕ) (η : ℕ → ℝ) (lam : ℝ)
    (hη : ∀ k < K, 0 ≤ η k * lam ∧ η k * lam ≤ 1) :
    ∏ k ∈ Finset.range K, (1 - η k * lam) ^ 2 ≤
      Real.exp (-2 * lam * ∑ k ∈ Finset.range K, η k) := by
  have hterm : ∀ k ∈ Finset.range K, (1 - η k * lam) ^ 2 ≤ Real.exp (-2 * (η k * lam)) := by
    intro k hk
    have hk' := hη k (Finset.mem_range.mp hk)
    have h2 : (1 - η k * lam) ^ 2 ≤ (Real.exp (-(η k * lam))) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hk'.2) (by linarith [Real.add_one_le_exp (-(η k * lam))]) 2
    rw [← Real.exp_nat_mul, Nat.cast_ofNat] at h2
    exact h2.trans_eq (by congr 1; ring)
  refine (Finset.prod_le_prod₀ (fun k _ ↦ sq_nonneg (1 - η k * lam)) hterm).trans_eq ?_
  rw [← Real.exp_sum, Finset.mul_sum]
  exact congrArg Real.exp (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Discrete $L_2$ clock bound expressed directly via `l2Clock`: when `0 ≤ η k * lam ≤ 1` for
all `k < K`, `∏ k ∈ Finset.range K, (1 - η k * lam) ^ 2 ≤ Real.exp (-2 * l2Clock lam η K)`. -/
theorem prod_one_sub_sq_le_exp_l2Clock (K : ℕ) (η : ℕ → ℝ) (lam : ℝ)
    (hη : ∀ k < K, 0 ≤ η k * lam ∧ η k * lam ≤ 1) :
    ∏ k ∈ Finset.range K, (1 - η k * lam) ^ 2 ≤ Real.exp (-2 * l2Clock lam η K) := by
  rw [l2Clock_def, ← mul_assoc]
  exact prod_one_sub_sq_le_exp K η lam hη

/-- Single-step simultaneous Euclidean gradient update leaks imbalance purely at second order:
`D(U', V') - D(U, V) = η ^ 2 • (V * Gᵀ * G * Vᵀ - Uᵀ * G * Gᵀ * U)`. -/
theorem twoFactorImbalance_discrete_sub_eq {dOut r dIn : ℕ}
    (U : Matrix (Fin dOut) (Fin r) ℝ) (V : Matrix (Fin r) (Fin dIn) ℝ)
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) (η : ℝ) :
    twoFactorImbalance (U - η • (G * Vᵀ)) (V - η • (Uᵀ * G)) -
      twoFactorImbalance U V =
      η ^ 2 • (V * Gᵀ * G * Vᵀ - Uᵀ * G * Gᵀ * U) := by
  have h := twoFactorImbalance_scaled_step U V G 1 η
  simp only [one_smul, one_pow] at h
  exact sub_eq_of_eq_add' h

/-- Multi-step unrolling over `K` simultaneous Euclidean gradient updates: cumulative imbalance
drift equals the sum of second-order leakage terms. -/
theorem twoFactorImbalance_discrete_rollout {dOut r dIn : ℕ}
    (U : ℕ → Matrix (Fin dOut) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin r) (Fin dIn) ℝ)
    (G : ℕ → Matrix (Fin dOut) (Fin dIn) ℝ)
    (η : ℕ → ℝ) (K : ℕ)
    (hU : ∀ k < K, U (k + 1) = U k - η k • (G k * (V k)ᵀ))
    (hV : ∀ k < K, V (k + 1) = V k - η k • ((U k)ᵀ * G k)) :
    twoFactorImbalance (U K) (V K) - twoFactorImbalance (U 0) (V 0) =
      ∑ k ∈ Finset.range K,
        η k ^ 2 • (V k * (G k)ᵀ * G k * (V k)ᵀ - (U k)ᵀ * G k * (G k)ᵀ * U k) := by
  have hroll := smul_add_smul_rollout (E := Matrix (Fin r) (Fin r) ℝ)
    (fun k ↦ twoFactorImbalance (U k) (V k))
    (fun k ↦ V k * (G k)ᵀ * G k * (V k)ᵀ - (U k)ᵀ * G k * (G k)ᵀ * U k)
    (fun _ ↦ 1) (fun k ↦ η k ^ 2) K fun k hk ↦ ?_
  · simp only [Finset.prod_const_one, one_smul, one_mul] at hroll
    exact sub_eq_of_eq_add' hroll
  · rw [hU k hk, hV k hk, one_smul]
    exact eq_add_of_sub_eq' (twoFactorImbalance_discrete_sub_eq (U k) (V k) (G k) (η k))

end

end

end Papers.arxiv_2605_29152
