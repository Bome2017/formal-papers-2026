module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Arcia-Lopez, Marek Gluza, Yudai
   Suzuki, Cyrus Mostajeran, "Quantum-compatible Riemannian conjugate gradient for ground-state
   preparation", arXiv:2610.21782 (v1), https://arxiv.org/abs/2610.21782. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21782.ProductFormulas

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Higher-Order QCGD Asymptotics and Counterexample (`arXiv:2610.21782v1`)

Analyzes `higherOrderQcgdFullStep` (Appendix B.2 of `main.tex`,
`arXiv:2610.21782v1`):

1. **Unconditional $O(\mu)$ bound**: `higherOrderQcgdFullStep` approximates $e^{-\mu [H, \phi_k]}$
   to order $O(\mu)$ as $\mu \to 0^+$ (`higherOrderQcgdFullStep_isBigO_mu`).
2. **Commuting $O(\mu^2)$ bound**: when `preparedDensity (U j) ρ₀` pairwise commute, it equals
   `higherOrderCommutator` and achieves $O(\mu^2)$ error
   (`higherOrderQcgdFullStep_eq_higherOrderCommutator_of_commute`,
   `higherOrderQcgdFullStep_isBigO_mu_sq_of_commute`).
3. **Counterexample (Case 1, Eqs. (602)--(608); see `README.md#formalization-notes`)**: for any
   $2 \times 2$
   Hermitian $H$ with $\rho_0 = |0\rangle\langle 0|$, $U_0 = I$, $U_1 = H_2$, $\gamma \equiv 1$,
   the $(0, 1)$ error entry is $-\frac{1+\phi}{2}\mu + O(\mu^{3/2})$
   (`higherOrderQcgdFullStep_counterexample_entry`), refuting $o(\mu)$ and $O(\mu^p)$ ($p > 1$,
   including $O(\mu^{3/2})$ and $O(\mu^2)$); instantiated on Pauli-$X$
   (`higherOrderQcgdFullStep_nondegenerate_counterexample`).
-/

public section

namespace Papers.arxiv_2610_21782

open Matrix Complex Filter Asymptotics
open scoped Matrix.Norms.Operator Topology BigOperators

section HigherOrderQCGDAsymptotics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma reflectionProdAsc_succ_right (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) :
    ∀ (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (θ : Fin (k + 1) → ℝ),
      reflectionProdAsc ρ₀ hρ (k + 1) U θ =
        reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc) *
          (U (Fin.last k) * expHermitian (-(θ (Fin.last k))) ρ₀ hρ * (U (Fin.last k))⁻¹)
  | 0, U, θ => by simp [reflectionProdAsc_succ, reflectionProdAsc_zero, Fin.last]
  | k + 1, U, θ => by
    have hU : (fun j : Fin k ↦ U j.castSucc.succ) = fun j ↦ U j.succ.castSucc :=
      funext fun _ ↦ congrArg U (Fin.ext rfl)
    have hθ : (fun j : Fin k ↦ θ j.castSucc.succ) = fun j ↦ θ j.succ.castSucc :=
      funext fun _ ↦ congrArg θ (Fin.ext rfl)
    have hl : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
    rw [reflectionProdAsc_succ, reflectionProdAsc_succ_right ρ₀ hρ k (fun j ↦ U j.succ)
      (fun j ↦ θ j.succ), ← mul_assoc, hU, hθ, hl]
    congr 1; symm
    exact reflectionProdAsc_succ ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc)

private lemma higherOrderQcgdFullStep_eq (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (γ : ℕ → ℝ) :
    let φ := goldenRatio; let s := Real.sqrt μ
    let c : Fin (k + 1) → ℝ := fun j ↦ qcgdCoeff γ k j.1
    higherOrderQcgdFullStep H ρ₀ hH hρ k U μ (fun j ↦ s * qcgdCoeff γ k j.1) =
      expHermitian (φ * s) H hH *
        reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ s * (φ * c j)) *
        expHermitian (-s) H hH *
        reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ s * ((1 + φ) * c j)) *
        expHermitian ((1 - φ) * s) H hH *
        reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ s * (-c j)) := by
  intro φ s c
  have h1 : (U (Fin.last k) * expHermitian (φ * s) ρ₀ hρ * (U (Fin.last k))⁻¹) *
        reflectionProdDesc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ φ * (s * qcgdCoeff γ k j.1)) =
      reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ s * (φ * c j)) := by
    rw [reflectionProdDesc_succ]; congr 2
    · simp only [c, Fin.val_last, qcgdCoeff_self, mul_one, mul_comm]
    · funext j; simp only [c, Fin.val_castSucc, mul_left_comm]
  have h2 : reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.castSucc)
          (fun j ↦ (1 + φ) * (s * qcgdCoeff γ k j.1)) *
        (U (Fin.last k) * expHermitian (-(1 + φ) * s) ρ₀ hρ * (U (Fin.last k))⁻¹) =
      reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ s * ((1 + φ) * c j)) := by
    rw [reflectionProdAsc_succ_right]; congr 1
    · congr 1; funext j; simp only [c, Fin.val_castSucc, mul_left_comm]
    · congr 2; simp only [c, Fin.val_last, qcgdCoeff_self, mul_one]; ring
  have h3 : reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ -(s * qcgdCoeff γ k j.1)) *
        (U (Fin.last k) * expHermitian s ρ₀ hρ * (U (Fin.last k))⁻¹) =
      reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ s * (-c j)) := by
    rw [reflectionProdAsc_succ_right]; congr 1
    · congr 1; funext j; simp only [c, Fin.val_castSucc, mul_neg]
    · congr 2; simp only [c, Fin.val_last, qcgdCoeff_self, mul_one, mul_neg, neg_neg]
  rw [higherOrderQcgdFullStep_def, higherOrderQcgdStepUnitary_def]
  dsimp only [φ, s] at h1 h2 h3 ⊢; rw [← h1, ← h2, ← h3]; simp only [mul_assoc]

private lemma higherOrderQcgdFullStep_fin_isBigO_mu (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    let Φ := ∑ j : Fin (k + 1), (qcgdCoeff γ k j.1 : ℂ) • preparedDensity (U j) ρ₀
    (fun μ : ℝ ↦
      (higherOrderQcgdFullStep H ρ₀ hH hρ k U μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) : Matrix ι ι ℂ) -
        NormedSpace.exp ((-μ : ℂ) • commutator H Φ)) =O[𝓝[>] 0] (fun μ ↦ μ) := by
  intro Φ
  let φ : ℝ := goldenRatio; let c : Fin (k + 1) → ℝ := fun j ↦ qcgdCoeff γ k j.1
  let X : Matrix ι ι ℂ := I • H; let Y : Matrix ι ι ℂ := I • Φ
  have hc_sum (w : ℝ) :
      I • ∑ j : Fin (k + 1), ((w * c j : ℝ) : ℂ) • preparedDensity (U j) ρ₀ = (w : ℂ) • Y := by
    simp only [Y, Φ, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
  have hH_exp (w : ℝ) : (fun α : ℝ ↦ NormedSpace.exp (((w * α : ℝ) : ℂ) • X) -
      (1 + (α : ℂ) • ((w : ℂ) • X))) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    (exp_smul_sub_taylor_two_isBigO ((w : ℂ) • X)).congr_left fun α ↦ by
      rw [smul_smul, Complex.ofReal_mul, mul_comm]
  have hf2 : (fun α : ℝ ↦
      (reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ α * (φ * c j)) : Matrix ι ι ℂ) -
        (1 + (α : ℂ) • ((φ : ℂ) • Y))) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    (reflectionProdDesc_taylor1 ρ₀ hρ (k + 1) U (fun j ↦ φ * c j)).congr_left fun α ↦ by
      rw [hc_sum φ]
  have hf3 : (fun α : ℝ ↦ NormedSpace.exp (((-α : ℝ) : ℂ) • X) -
      (1 + (α : ℂ) • (-X))) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    (exp_smul_sub_taylor_two_isBigO (-X)).congr_left fun α ↦ by
      simp [Complex.ofReal_neg, neg_smul, smul_neg]
  have hf4 : (fun α : ℝ ↦
      (reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ α * ((1 + φ) * c j)) : Matrix ι ι ℂ) -
        (1 + (α : ℂ) • ((-(1 + φ) : ℂ) • Y))) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    (reflectionProdAsc_taylor1 ρ₀ hρ (k + 1) U (fun j ↦ (1 + φ) * c j)).congr_left fun α ↦ by
      rw [hc_sum (1 + φ), ← neg_smul]; congr 3; push_cast; ring
  have hf6 : (fun α : ℝ ↦
      (reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ α * (-c j)) : Matrix ι ι ℂ) -
        (1 + (α : ℂ) • Y)) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    (reflectionProdAsc_taylor1 ρ₀ hρ (k + 1) U (fun j ↦ -c j)).congr_left fun α ↦ by
      rw [show I • ∑ j : Fin (k + 1), ((-c j : ℝ) : ℂ) • preparedDensity (U j) ρ₀ = -Y by
        simpa using hc_sum (-1), neg_neg]
  have hm_all := taylor1_mul le_rfl (taylor1_mul le_rfl (taylor1_mul le_rfl
    (taylor1_mul le_rfl (taylor1_mul le_rfl (hH_exp φ) hf2) hf3) hf4) (hH_exp (1 - φ))) hf6
  have hlin0 : Y + (((1 - φ : ℝ) : ℂ) • X +
      ((-(1 + φ) : ℂ) • Y + (-X + (φ : ℂ) • (Y + X)))) = (0 : Matrix ι ι ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, smul_add]; module
  have hmain : (fun μ : ℝ ↦
      (higherOrderQcgdFullStep H ρ₀ hH hρ k U μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) : Matrix ι ι ℂ) - 1) =O[𝓝[>] 0]
      (fun μ ↦ μ) := by
    refine (hm_all.comp_tendsto (tendsto_const_mul_sqrt_nhdsWithin 1)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with μ _
      dsimp only [Function.comp_def]
      rw [one_mul, higherOrderQcgdFullStep_eq]; simp only [mul_one, one_mul, ← smul_add]
      rw [hlin0, smul_zero, add_zero]
      simp only [Matrix.UnitaryGroup.mul_val, coe_expHermitian, X, smul_smul, Complex.ofReal_mul,
        Complex.ofReal_neg]; rfl
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      simp [one_mul, Real.sq_sqrt hμ.le]
  have hexp_self : (fun μ : ℝ ↦ NormedSpace.exp ((-μ : ℂ) • commutator H Φ) - 1) =O[𝓝[>] 0]
      (fun μ ↦ μ) :=
    ((exp_smul_sub_taylor_one_isBigO (-commutator H Φ)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr_left fun μ ↦ by simp [neg_smul, smul_neg]
  simpa using hmain.sub hexp_self

/-- For general (possibly noncommuting) projectors, `higherOrderQcgdFullStep` approximates
$e^{-\mu [H, \phi_k]}$ to order $O(\mu)$ as $\mu \to 0^+$. -/
theorem higherOrderQcgdFullStep_isBigO_mu (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    (fun μ : ℝ ↦
      (higherOrderQcgdFullStep H ρ₀ hH hρ k (fun j ↦ U j.1) μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) : Matrix ι ι ℂ) -
        NormedSpace.exp ((-μ : ℂ) • commutator H (qcgdPhi ρ₀ U γ k))) =O[𝓝[>] 0]
      (fun μ ↦ μ) := by
  rw [qcgdPhi_eq_univ]; exact higherOrderQcgdFullStep_fin_isBigO_mu H ρ₀ hH hρ k (fun j ↦ U j.1) γ

private lemma reflectionProdDesc_eq_exp_of_commute (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) :
    ∀ (m : ℕ) (U : Fin m → Matrix.unitaryGroup ι ℂ) (θ : Fin m → ℝ),
      (∀ i j : Fin m, Commute (preparedDensity (U i) ρ₀) (preparedDensity (U j) ρ₀)) →
      (reflectionProdDesc ρ₀ hρ m U θ : Matrix ι ι ℂ) =
        NormedSpace.exp (I • ∑ j : Fin m, (θ j : ℂ) • preparedDensity (U j) ρ₀)
  | 0, _, _, _ => by simp [NormedSpace.exp_zero]
  | m + 1, U, θ, hcomm => by
    rw [reflectionProdDesc_succ, Matrix.UnitaryGroup.mul_val, conj_expHermitian, coe_expHermitian,
      reflectionProdDesc_eq_exp_of_commute ρ₀ hρ m (fun j ↦ U j.castSucc)
        (fun j ↦ θ j.castSucc) (fun i j ↦ hcomm i.castSucc j.castSucc)]
    have hcm : Commute
        (((θ (Fin.last m) : ℂ) * I) • preparedDensity (U (Fin.last m)) ρ₀)
        (I • ∑ j : Fin m, (θ j.castSucc : ℂ) • preparedDensity (U j.castSucc) ρ₀) :=
      Commute.smul_left (Commute.smul_right (Commute.sum_right (Finset.univ : Finset (Fin m))
        (fun j : Fin m ↦ (θ j.castSucc : ℂ) • preparedDensity (U j.castSucc) ρ₀) _
        fun j _ ↦ (hcomm (Fin.last m) j.castSucc).smul_right _) _) _
    rw [← Matrix.exp_add_of_commute _ _ hcm]
    congr 1; rw [Fin.sum_univ_castSucc, smul_add, smul_smul, add_comm]; congr 1; rw [mul_comm]

private lemma reflectionProdAsc_eq_exp_of_commute (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (m : ℕ) (U : Fin m → Matrix.unitaryGroup ι ℂ) (θ : Fin m → ℝ)
    (hcomm : ∀ i j : Fin m, Commute (preparedDensity (U i) ρ₀) (preparedDensity (U j) ρ₀)) :
    (reflectionProdAsc ρ₀ hρ m U θ : Matrix ι ι ℂ) =
      NormedSpace.exp (-(I • ∑ j : Fin m, (θ j : ℂ) • preparedDensity (U j) ρ₀)) := by
  let S := I • ∑ j : Fin m, (θ j : ℂ) • preparedDensity (U j) ρ₀
  have hmul : (reflectionProdDesc ρ₀ hρ m U θ : Matrix ι ι ℂ) *
      (reflectionProdAsc ρ₀ hρ m U θ : Matrix ι ι ℂ) = 1 := by
    rw [← Matrix.UnitaryGroup.mul_val, reflectionProdDesc_mul_reflectionProdAsc]; rfl
  have hexp_mul : NormedSpace.exp S * NormedSpace.exp (-S) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl S).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  rw [reflectionProdDesc_eq_exp_of_commute ρ₀ hρ m U θ hcomm] at hmul
  exact (Matrix.isUnit_exp S).mul_left_cancel (hmul.trans hexp_mul.symm)

/-- When the prepared projectors `preparedDensity (U j) ρ₀` pairwise commute,
`higherOrderQcgdFullStep` equals `higherOrderCommutator` identically. -/
theorem higherOrderQcgdFullStep_eq_higherOrderCommutator_of_commute (H ρ₀ : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (μ : ℝ) (γ : ℕ → ℝ)
    (hcomm : ∀ i j : Fin (k + 1),
      Commute (preparedDensity (U i) ρ₀) (preparedDensity (U j) ρ₀)) :
    (higherOrderQcgdFullStep H ρ₀ hH hρ k U μ
        (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) : Matrix ι ι ℂ) =
      higherOrderCommutator μ H
        (∑ j : Fin (k + 1), (qcgdCoeff γ k j.1 : ℂ) • preparedDensity (U j) ρ₀) := by
  let Φ := ∑ j : Fin (k + 1), (qcgdCoeff γ k j.1 : ℂ) • preparedDensity (U j) ρ₀
  let c : Fin (k + 1) → ℝ := fun j ↦ qcgdCoeff γ k j.1
  let s := Real.sqrt μ; let φ := goldenRatio
  rw [higherOrderQcgdFullStep_eq]; simp only [Matrix.UnitaryGroup.mul_val, coe_expHermitian]
  rw [reflectionProdDesc_eq_exp_of_commute ρ₀ hρ (k + 1) U (fun j ↦ s * (φ * c j)) hcomm,
    reflectionProdAsc_eq_exp_of_commute ρ₀ hρ (k + 1) U (fun j ↦ s * ((1 + φ) * c j)) hcomm,
    reflectionProdAsc_eq_exp_of_commute ρ₀ hρ (k + 1) U (fun j ↦ s * (-c j)) hcomm]
  have hΦ (w : ℝ) :
      I • ∑ j : Fin (k + 1), ((s * (w * c j) : ℝ) : ℂ) • preparedDensity (U j) ρ₀ =
        (((w * s : ℝ) : ℂ) * I) • Φ := by
    simp only [Φ, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
  have hΦ_neg :
      -(I • ∑ j : Fin (k + 1), ((s * ((1 + φ) * c j) : ℝ) : ℂ) • preparedDensity (U j) ρ₀) =
        (((-(1 + φ) * s : ℝ) : ℂ) * I) • Φ := by
    rw [hΦ (1 + φ), ← neg_smul]; congr 1; push_cast; ring
  have hΦ_one :
      -(I • ∑ j : Fin (k + 1), ((s * (-c j) : ℝ) : ℂ) • preparedDensity (U j) ρ₀) =
        (((1 * s : ℝ) : ℂ) * I) • Φ := by
    simp only [Φ, c, ← Finset.sum_neg_distrib, Finset.smul_sum, smul_smul, Complex.ofReal_mul,
      Complex.ofReal_neg, ← neg_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; push_cast; ring
  rw [hΦ φ, hΦ_neg, hΦ_one, higherOrderCommutator_def]
  simp only [φ, s, Φ, Complex.ofReal_neg, neg_one_mul, one_mul]

/-- When the prepared projectors pairwise commute, `higherOrderQcgdFullStep` matches the
$O(\mu^2)$ convergence rate. -/
theorem higherOrderQcgdFullStep_isBigO_mu_sq_of_commute (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ)
    (hcomm : ∀ i ≤ k, ∀ j ≤ k, Commute (preparedDensity (U i) ρ₀) (preparedDensity (U j) ρ₀)) :
    (fun μ : ℝ ↦
      (higherOrderQcgdFullStep H ρ₀ hH hρ k (fun j ↦ U j.1) μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) : Matrix ι ι ℂ) -
        NormedSpace.exp ((-μ : ℂ) • commutator H (qcgdPhi ρ₀ U γ k))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ 2) := by
  let Φ := ∑ j : Fin (k + 1), (qcgdCoeff γ k j.1 : ℂ) • preparedDensity (U j.1) ρ₀
  rw [qcgdPhi_eq_univ]; refine (higherOrderCommutator_isBigO H Φ).congr_left fun μ ↦ ?_
  rw [higherOrderQcgdFullStep_eq_higherOrderCommutator_of_commute]
  exact fun i j ↦ hcomm i.1 (Nat.lt_succ_iff.mp i.2) j.1 (Nat.lt_succ_iff.mp j.2)

end HigherOrderQCGDAsymptotics

section HigherOrderQCGDCounterexample

/-- Normalized $2 \times 2$ Hadamard matrix $\frac{1}{\sqrt{2}} \bigl(\begin{smallmatrix}
1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr)$. -/
noncomputable def hadamardMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹

/-- Unfolding definition of `hadamardMatrix`. -/
theorem hadamardMatrix_def :
    hadamardMatrix = Matrix.of fun i j : Fin 2 ↦
      if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹ := by rfl

/-- Entrywise evaluation of `hadamardMatrix`. -/
@[simp] theorem hadamardMatrix_apply (i j : Fin 2) :
    hadamardMatrix i j =
      if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹ := by rfl

/-- The $2 \times 2$ Hadamard matrix packaged in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def hadamardUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨hadamardMatrix, by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.conj_ofReal] <;>
      field_simp <;> ring_nf <;> simp [hs2]⟩

/-- Coercion of `hadamardUnitary` to `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[simp] theorem coe_hadamardUnitary :
    (hadamardUnitary : Matrix (Fin 2) (Fin 2) ℂ) = hadamardMatrix := by rfl

/-- Computational basis state $|0\rangle$ on `Fin 2` used in the 2D counterexample. -/
def hadamardCounterexampleState : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0

/-- Unfolding definition of `hadamardCounterexampleState`. -/
theorem hadamardCounterexampleState_def :
    hadamardCounterexampleState = fun i : Fin 2 ↦ if i = 0 then 1 else 0 := by rfl

/-- Coordinate evaluation of `hadamardCounterexampleState`. -/
@[simp] theorem hadamardCounterexampleState_apply (i : Fin 2) :
    hadamardCounterexampleState i = if i = 0 then 1 else 0 := by rfl

/-- Unit-norm verification for `hadamardCounterexampleState`. -/
theorem hadamardCounterexampleState_norm_sq :
    star hadamardCounterexampleState ⬝ᵥ hadamardCounterexampleState = 1 := by simp [dotProduct]

/-- Unitary sequence taking `1` at step `0` and `hadamardUnitary` for `j ≥ 1`. -/
noncomputable def hadamardPairSeq (j : ℕ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  if j = 0 then 1 else hadamardUnitary

/-- Unfolding definition of `hadamardPairSeq`. -/
theorem hadamardPairSeq_def (j : ℕ) :
    hadamardPairSeq j = if j = 0 then 1 else hadamardUnitary := by rfl

/-- Base value `hadamardPairSeq 0 = 1`. -/
@[simp] theorem hadamardPairSeq_zero : hadamardPairSeq 0 = 1 := by rfl

/-- Positive-index value `hadamardPairSeq (j + 1) = hadamardUnitary`. -/
@[simp] theorem hadamardPairSeq_succ (j : ℕ) : hadamardPairSeq (j + 1) = hadamardUnitary := by rfl

private lemma listQuadCoeff_append {ι : Type*} [Fintype ι] (L₁ L₂ : List (Matrix ι ι ℂ)) :
    listQuadCoeff (L₁ ++ L₂) = listQuadCoeff L₁ + L₁.sum * L₂.sum + listQuadCoeff L₂ := by
  induction L₁ with
  | nil => simp
  | cons M L₁ ih =>
      simp only [List.cons_append, listQuadCoeff_cons, List.sum_cons, List.sum_append, ih,
        Matrix.mul_add, Matrix.add_mul]; abel

private lemma listQuadCoeff_replace {ι : Type*} [Fintype ι]
    (P R R' Q : List (Matrix ι ι ℂ)) (hsum : R.sum = R'.sum) :
    listQuadCoeff (P ++ R ++ Q) =
      listQuadCoeff (P ++ R' ++ Q) + (listQuadCoeff R - listQuadCoeff R') := by
  rw [listQuadCoeff_append, listQuadCoeff_append P R, listQuadCoeff_append,
    listQuadCoeff_append P R']; simp only [List.sum_append, hsum]; abel

private lemma listQuadCoeff_pair_sub {ι : Type*} [Fintype ι] (c : ℂ) (A B : Matrix ι ι ℂ) :
    listQuadCoeff [c • A, c • B] - listQuadCoeff [c • (A + B)] =
      (2⁻¹ * c ^ 2) • (A * B - B * A) := by
  simp only [listQuadCoeff_cons, listQuadCoeff_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_zero, smul_add,
    smul_smul, smul_sub, pow_two]
  rw [show (c * c) • (A * B) = (2⁻¹ * (c * c)) • (A * B) + (2⁻¹ * (c * c)) • (A * B) by
    rw [← add_smul]; congr 1; ring]; abel

private noncomputable def qb {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) (a b c d : ℂ) :
    Matrix ι ι ℂ := a • (X * X) + b • (X * Y) + c • (Y * X) + d • (Y * Y)

private lemma qb_add {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    qb X Y a₁ b₁ c₁ d₁ + qb X Y a₂ b₂ c₂ d₂ =
      qb X Y (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by simp only [qb]; module

private lemma higherOrder_oneStep_quad {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    let φ : ℂ := goldenRatio
    listQuadCoeff [φ • X, φ • Y, -X, (-(1 + φ)) • Y, (1 - φ) • X, Y] = X * Y - Y * X := by
  intro φ
  let A : List (Matrix ι ι ℂ) := [φ • X, φ • Y, -X]
  let B : List (Matrix ι ι ℂ) := [(-(1 + φ)) • Y, (1 - φ) • X, Y]
  have hAq : listQuadCoeff A = qb X Y (2⁻¹ * φ ^ 2 - φ + 2⁻¹) (φ ^ 2) (-φ) (2⁻¹ * φ ^ 2) := by
    simp only [A, qb, listQuadCoeff_cons, listQuadCoeff_nil, List.sum_cons, List.sum_nil,
      add_zero, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_zero, smul_smul, neg_smul, neg_neg, pow_two]; module
  have hBq : listQuadCoeff B = qb X Y (2⁻¹ * (1 - φ) ^ 2) (1 - φ) (-(1 + φ) * (1 - φ))
      (2⁻¹ * (1 + φ) ^ 2 - (1 + φ) + 2⁻¹) := by
    simp only [B, qb, listQuadCoeff_cons, listQuadCoeff_nil, List.sum_cons, List.sum_nil,
      add_zero, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero, smul_smul,
      neg_mul, mul_neg, neg_neg, pow_two]
    rw [show (1 - φ) * (1 + φ) = (1 + φ) * (1 - φ) by ring]; module
  have hAB : A.sum * B.sum =
      qb X Y ((φ - 1) * (1 - φ)) ((φ - 1) * (-φ)) (φ * (1 - φ)) (φ * (-φ)) := by
    rw [show A.sum = (φ - 1) • X + φ • Y by simp [A]; module,
      show B.sum = (1 - φ) • X + (-φ) • Y by simp [B]; module]
    simp only [qb, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]; module
  rw [show [φ • X, φ • Y, -X, (-(1 + φ)) • Y, (1 - φ) • X, Y] = A ++ B from rfl,
    listQuadCoeff_append, hAq, hAB, hBq, qb_add, qb_add,
    show (2⁻¹ * φ ^ 2 - φ + 2⁻¹) + (φ - 1) * (1 - φ) + 2⁻¹ * (1 - φ) ^ 2 = 0 by ring,
    show φ ^ 2 + (φ - 1) * (-φ) + (1 - φ) = 1 by ring,
    show -φ + φ * (1 - φ) + -(1 + φ) * (1 - φ) = -1 by ring,
    show 2⁻¹ * φ ^ 2 + φ * (-φ) + (2⁻¹ * (1 + φ) ^ 2 - (1 + φ) + 2⁻¹) = 0 by ring]
  simp only [qb, zero_smul, one_smul, neg_one_smul, add_zero, zero_add]; abel

private lemma higherOrder_twoStep_list_coeffs {ι : Type*} [Fintype ι] (X Y₀ Y₁ : Matrix ι ι ℂ) :
    let φ : ℂ := goldenRatio
    let L : List (Matrix ι ι ℂ) :=
      [φ • X, φ • Y₁, φ • Y₀, -X, (-(1 + φ)) • Y₀, (-(1 + φ)) • Y₁, (1 - φ) • X, Y₀, Y₁]
    L.sum = 0 ∧
      listQuadCoeff L = (X * (Y₀ + Y₁) - (Y₀ + Y₁) * X) + (1 + φ) • (Y₀ * Y₁ - Y₁ * Y₀) := by
  intro φ L
  let Y := Y₀ + Y₁
  refine ⟨by simp only [L, List.sum_cons, List.sum_nil, add_zero]; module, ?_⟩
  have h1 := listQuadCoeff_replace [φ • X] [φ • Y₁, φ • Y₀] [φ • Y]
    [-X, (-(1 + φ)) • Y₀, (-(1 + φ)) • Y₁, (1 - φ) • X, Y₀, Y₁] (by simp [Y, smul_add, add_comm])
  have h2 := listQuadCoeff_replace [φ • X, φ • Y, -X] [(-(1 + φ)) • Y₀, (-(1 + φ)) • Y₁]
    [(-(1 + φ)) • Y] [(1 - φ) • X, Y₀, Y₁] (by simp [Y, smul_add])
  have h3 := listQuadCoeff_replace [φ • X, φ • Y, -X, (-(1 + φ)) • Y, (1 - φ) • X]
    [(1 : ℂ) • Y₀, (1 : ℂ) • Y₁] [(1 : ℂ) • Y] [] (by simp [Y])
  simp only [List.append_nil, List.cons_append, List.nil_append] at h1 h2 h3
  have d1 : listQuadCoeff [φ • Y₁, φ • Y₀] - listQuadCoeff [φ • Y] =
      (-(2⁻¹ * φ ^ 2)) • (Y₀ * Y₁ - Y₁ * Y₀) := by
    have h := listQuadCoeff_pair_sub φ Y₁ Y₀
    rw [show Y₁ + Y₀ = Y by simp [Y, add_comm]] at h
    rw [h, ← neg_sub (Y₀ * Y₁), smul_neg, ← neg_smul]
  rw [show L = [φ • X, φ • Y₁, φ • Y₀, -X, (-(1 + φ)) • Y₀, (-(1 + φ)) • Y₁,
      (1 - φ) • X, Y₀, Y₁] from rfl, h1, h2]
  rw [show [φ • X, φ • Y, -X, (-(1 + φ)) • Y, (1 - φ) • X, Y₀, Y₁] =
      [φ • X, φ • Y, -X, (-(1 + φ)) • Y, (1 - φ) • X, (1 : ℂ) • Y₀, (1 : ℂ) • Y₁] by
    simp only [one_smul], h3, add_assoc, d1, listQuadCoeff_pair_sub (-(1 + φ)) Y₀ Y₁,
    listQuadCoeff_pair_sub (1 : ℂ) Y₀ Y₁, one_smul, higherOrder_oneStep_quad X Y]
  simp only [Y, add_assoc, ← add_smul]; congr 1; congr 1; ring

/-- Explicit `(0, 1)` entry expansion for the 2-dimensional counterexample for any Hermitian
`H : Matrix (Fin 2) (Fin 2) ℂ`: with $\rho_0 = |0\rangle\langle 0|$, $U_0 = I$, $U_1 = H_2$,
$\gamma \equiv 1$, the $(0,1)$ entry of `higherOrderQcgdFullStep - exp(-μ [H, φ₁])` equals
$-\frac{1+\phi}{2}\mu + O(\mu^{3/2})$. -/
theorem higherOrderQcgdFullStep_counterexample_entry
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) :
    (fun μ : ℝ ↦
      ((higherOrderQcgdFullStep H (pureDensity hadamardCounterexampleState) hH
          (pureDensity_isHermitian _) 1 (fun j ↦ hadamardPairSeq j.1) μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff (fun _ ↦ 1) 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) -
        NormedSpace.exp ((-μ : ℂ) •
          commutator H (qcgdPhi (pureDensity hadamardCounterexampleState)
            hadamardPairSeq (fun _ ↦ 1) 1))) 0 1 -
        (-((1 + goldenRatio) / 2 : ℂ) * (μ : ℂ))) =O[𝓝[>] 0] (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
  let ρ₀ := pureDensity hadamardCounterexampleState
  let hρ := pureDensity_isHermitian hadamardCounterexampleState
  let U : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ := fun j ↦ hadamardPairSeq j.1
  let γ : ℕ → ℝ := fun _ ↦ 1; let Φ := qcgdPhi ρ₀ hadamardPairSeq γ 1
  let ψ₀ := preparedDensity (U 0) ρ₀; let ψ₁ := preparedDensity (U 1) ρ₀
  let φ : ℂ := goldenRatio; let X := I • H; let Y₀ := I • ψ₀; let Y₁ := I • ψ₁
  let L : List (Matrix (Fin 2) (Fin 2) ℂ) :=
    [φ • X, φ • Y₁, φ • Y₀, -X, (-(1 + φ)) • Y₀, (-(1 + φ)) • Y₁, (1 - φ) • X, Y₀, Y₁]
  obtain ⟨hsum, hquad⟩ := higherOrder_twoStep_list_coeffs X Y₀ Y₁
  have hprod_eq (μ : ℝ) :
      (higherOrderQcgdFullStep H ρ₀ hH hρ 1 U μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) =
        (L.map (fun M ↦ NormedSpace.exp ((Real.sqrt μ : ℂ) • M))).prod := by
    let s := Real.sqrt μ
    have hθ (w : ℝ) : (fun j : Fin 2 ↦ s * (w * qcgdCoeff γ 1 j.1)) = fun _ ↦ s * w :=
      funext fun j ↦ by fin_cases j <;> simp [γ, qcgdCoeff_def]
    have hdesc (w : ℝ) : (reflectionProdDesc ρ₀ hρ 2 U (fun j ↦ s * (w * qcgdCoeff γ 1 j.1)) :
          Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp ((s : ℂ) • ((w : ℂ) • Y₁)) *
          NormedSpace.exp ((s : ℂ) • ((w : ℂ) • Y₀)) := by
      rw [hθ w, reflectionProdDesc_succ, reflectionProdDesc_succ, reflectionProdDesc_zero, mul_one,
        show U (Fin.last 0).castSucc = U 0 from rfl, show U (Fin.last 1) = U 1 from rfl,
        conj_expHermitian, conj_expHermitian, Matrix.UnitaryGroup.mul_val, coe_expHermitian,
        coe_expHermitian]
      simp only [Y₀, Y₁, ψ₀, ψ₁, smul_smul, Complex.ofReal_mul]
      congr 2 <;> [congr 1; congr 1] <;> ring
    have hasc (w : ℝ) : (reflectionProdAsc ρ₀ hρ 2 U (fun j ↦ s * (w * qcgdCoeff γ 1 j.1)) :
          Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp ((s : ℂ) • ((-(w : ℂ)) • Y₀)) *
          NormedSpace.exp ((s : ℂ) • ((-(w : ℂ)) • Y₁)) := by
      rw [hθ w, reflectionProdAsc_succ, reflectionProdAsc_succ, reflectionProdAsc_zero, mul_one,
        show U (Fin.succ 0) = U 1 from rfl, conj_expHermitian, conj_expHermitian,
        Matrix.UnitaryGroup.mul_val, coe_expHermitian, coe_expHermitian]
      simp only [Y₀, Y₁, ψ₀, ψ₁, smul_smul, Complex.ofReal_neg, Complex.ofReal_mul]
      congr 2 <;> [congr 1; congr 1] <;> ring
    have hexpH (r : ℝ) : NormedSpace.exp ((((r * s : ℝ) : ℂ) * I) • H) =
        NormedSpace.exp ((s : ℂ) • ((r : ℂ) • X)) := by
      congr 1; simp only [X, smul_smul, Complex.ofReal_mul]; ring
    have hasc_neg : (reflectionProdAsc ρ₀ hρ 2 U (fun j ↦ s * (-qcgdCoeff γ 1 j.1)) :
          Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp ((s : ℂ) • Y₀) * NormedSpace.exp ((s : ℂ) • Y₁) := by
      simpa only [neg_one_mul, mul_neg, mul_one, Complex.ofReal_neg, Complex.ofReal_one, neg_neg,
        one_smul] using hasc (-1)
    rw [higherOrderQcgdFullStep_eq]; simp only [Matrix.UnitaryGroup.mul_val]
    rw [hdesc goldenRatio, hasc (1 + goldenRatio), hasc_neg, coe_expHermitian, coe_expHermitian,
      coe_expHermitian, hexpH goldenRatio, hexpH (1 - goldenRatio),
      show NormedSpace.exp ((((-s : ℝ) : ℂ) * I) • H) = NormedSpace.exp ((s : ℂ) • (-X)) by
        congr 1; simp [X, smul_smul]]
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, φ, s,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, ← mul_assoc]
  have hquad_eq : listQuadCoeff L = -commutator H Φ + (1 + φ) • (-commutator ψ₀ ψ₁) := by
    rw [hquad, show Φ = ψ₀ + ψ₁ by
        simp [Φ, qcgdPhi_eq_univ, Fin.sum_univ_two, ψ₀, ψ₁, U, γ, qcgdCoeff_def],
      show X * (Y₀ + Y₁) - (Y₀ + Y₁) * X = -commutator H (ψ₀ + ψ₁) by
        simpa [X, Y₀, Y₁, smul_add] using commutator_mul_I H (ψ₀ + ψ₁), commutator_mul_I ψ₀ ψ₁]
  let D : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun μ ↦
    (higherOrderQcgdFullStep H ρ₀ hH hρ 1 U μ
        (fun j ↦ Real.sqrt μ * qcgdCoeff γ 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) -
      NormedSpace.exp ((-μ : ℂ) • commutator H Φ)
  have hmat : (fun μ : ℝ ↦
      (higherOrderQcgdFullStep H ρ₀ hH hρ 1 U μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 + (μ : ℂ) • (-commutator H Φ) + (μ : ℂ) • ((1 + φ) • (-commutator ψ₀ ψ₁)))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
    refine ((exp_listProd_sub_poly2_isBigO L).comp_tendsto
      (tendsto_const_mul_sqrt_nhdsWithin 1)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      dsimp only [Function.comp_def]
      rw [one_mul, ← hprod_eq μ, hsum, hquad_eq, smul_zero, add_zero, Real.sq_sqrt hμ.le,
        smul_add, add_assoc]
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      simp [one_mul, rpow_three_halves_of_nonneg hμ.le]
  have hexp_self : (fun μ : ℝ ↦
      NormedSpace.exp ((-μ : ℂ) • commutator H Φ) - (1 + (μ : ℂ) • (-commutator H Φ))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ (3 / 2 : ℝ)) :=
    (((exp_smul_sub_taylor_two_isBigO (-commutator H Φ)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).trans ((isBigO_rpow_nhdsWithin_Ioi (a := (3 / 2 : ℝ))
      (b := 2) (by norm_num) (by norm_num)).congr_left fun _ ↦ by norm_num)).congr_left
      fun μ ↦ by simp [neg_smul, smul_neg]
  have hdiff : (fun μ : ℝ ↦ D μ - (μ : ℂ) • ((1 + φ) • (-commutator ψ₀ ψ₁))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ (3 / 2 : ℝ)) :=
    (hmat.sub hexp_self).congr_left fun μ ↦ by simp only [D]; abel
  have hψ₀ : ∀ i j : Fin 2, ψ₀ i j = if i = 0 ∧ j = 0 then (1 : ℂ) else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ψ₀, U, preparedDensity_one, ρ₀, pureDensity_apply]
  have hψ₁ : ∀ i j : Fin 2, ψ₁ i j = (1 / 2 : ℂ) := fun i j ↦ by
    have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    fin_cases i <;> fin_cases j <;>
      simp [ψ₁, U, preparedDensity_def, ρ₀, Matrix.mul_apply, Matrix.star_apply,
        Complex.conj_ofReal] <;> field_simp <;> ring_nf <;> simp [hs2]
  have hrem : ((1 + φ) • (-commutator ψ₀ ψ₁)) 0 1 = -((1 + goldenRatio) / 2 : ℂ) := by
    have h01 : commutator ψ₀ ψ₁ 0 1 = (1 / 2 : ℂ) := by
      simp only [commutator_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hψ₀, hψ₁]
      norm_num
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, h01, φ]; ring
  obtain ⟨C, hC⟩ := hdiff.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with μ hμ
  have hle := (Matrix.norm_apply_le_linfty_opNorm _ (0 : Fin 2) (1 : Fin 2)).trans hμ
  rwa [show (D μ - (μ : ℂ) • ((1 + φ) • (-commutator ψ₀ ψ₁))) 0 1 =
    D μ 0 1 - (-((1 + goldenRatio) / 2 : ℂ) * (μ : ℂ)) by
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hrem]; ring] at hle

private lemma isLittleO_rpow_id_nhdsWithin_Ioi {b : ℝ} (hb : 1 < b) :
    (fun μ : ℝ ↦ μ ^ b) =o[𝓝[>] 0] (fun μ ↦ μ) := by
  simpa using isLittleO_rpow_nhdsWithin_Ioi hb

/-- Refutation of $o(\mu)$ convergence for raw `higherOrderQcgdFullStep` on noncommuting
projectors for any $2 \times 2$ Hermitian Hamiltonian `H`. -/
theorem higherOrderQcgdFullStep_not_isLittleO_mu
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) :
    ¬ ((fun μ : ℝ ↦
      (higherOrderQcgdFullStep H (pureDensity hadamardCounterexampleState) hH
          (pureDensity_isHermitian _) 1 (fun j ↦ hadamardPairSeq j.1) μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff (fun _ ↦ 1) 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) -
        NormedSpace.exp ((-μ : ℂ) •
          commutator H (qcgdPhi (pureDensity hadamardCounterexampleState)
            hadamardPairSeq (fun _ ↦ 1) 1))) =o[𝓝[>] 0] (fun μ ↦ μ)) := by
  intro hlittle
  let D : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun μ ↦
    (higherOrderQcgdFullStep H (pureDensity hadamardCounterexampleState) hH
        (pureDensity_isHermitian _) 1 (fun j ↦ hadamardPairSeq j.1) μ
        (fun j ↦ Real.sqrt μ * qcgdCoeff (fun _ ↦ 1) 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) -
      NormedSpace.exp ((-μ : ℂ) •
        commutator H (qcgdPhi (pureDensity hadamardCounterexampleState)
          hadamardPairSeq (fun _ ↦ 1) 1))
  have hentry_o : (fun μ : ℝ ↦ D μ 0 1) =o[𝓝[>] 0] (fun μ ↦ μ) :=
    isLittleO_iff.mpr fun _ hc ↦ (hlittle.bound hc).mono fun _ hμ ↦
      (Matrix.norm_apply_le_linfty_opNorm _ (0 : Fin 2) (1 : Fin 2)).trans hμ
  have hlin : (fun μ : ℝ ↦ -((1 + goldenRatio) / 2 : ℂ) * (μ : ℂ)) =o[𝓝[>] 0]
      (fun μ ↦ μ) := by
    have hrem := (higherOrderQcgdFullStep_counterexample_entry H hH).trans_isLittleO
      (isLittleO_rpow_id_nhdsWithin_Ioi (by norm_num))
    simpa [D] using hentry_o.sub hrem
  have hpos_phi : 0 < (1 + goldenRatio) / 2 := by
    have : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [goldenRatio_def]; linarith
  obtain ⟨μ, hbound, hμ⟩ :=
    ((hlin.bound (by linarith : 0 < (1 + goldenRatio) / 4)).and self_mem_nhdsWithin).exists
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ] at hbound
  have hc_le : ‖-((1 + goldenRatio) / 2 : ℂ)‖ ≤ (1 + goldenRatio) / 4 :=
    le_of_mul_le_mul_right hbound hμ
  have hnorm : ‖-((1 + goldenRatio) / 2 : ℂ)‖ = (1 + goldenRatio) / 2 := by
    rw [norm_neg, show ((1 + goldenRatio) / 2 : ℂ) = (((1 + goldenRatio) / 2 : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg hpos_phi.le]
  linarith

/-- Refutation of $O(\mu^p)$ convergence (`1 < p`) for any $2 \times 2$ Hermitian `H`. -/
theorem higherOrderQcgdFullStep_not_isBigO_rpow
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) {p : ℝ} (hp : 1 < p) :
    ¬ ((fun μ : ℝ ↦
      (higherOrderQcgdFullStep H (pureDensity hadamardCounterexampleState) hH
          (pureDensity_isHermitian _) 1 (fun j ↦ hadamardPairSeq j.1) μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff (fun _ ↦ 1) 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) -
        NormedSpace.exp ((-μ : ℂ) •
          commutator H (qcgdPhi (pureDensity hadamardCounterexampleState)
            hadamardPairSeq (fun _ ↦ 1) 1))) =O[𝓝[>] 0] (fun μ ↦ μ ^ p)) := fun hbig ↦
  higherOrderQcgdFullStep_not_isLittleO_mu H hH
    (hbig.trans_isLittleO (isLittleO_rpow_id_nhdsWithin_Ioi hp))

/-- Refutation of $O(\mu^{3/2})$ convergence for any $2 \times 2$ Hermitian `H`. -/
theorem higherOrderQcgdFullStep_not_isBigO_mu_rpow_three_halves
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) :
    ¬ ((fun μ : ℝ ↦
      (higherOrderQcgdFullStep H (pureDensity hadamardCounterexampleState) hH
          (pureDensity_isHermitian _) 1 (fun j ↦ hadamardPairSeq j.1) μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff (fun _ ↦ 1) 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) -
        NormedSpace.exp ((-μ : ℂ) •
          commutator H (qcgdPhi (pureDensity hadamardCounterexampleState)
            hadamardPairSeq (fun _ ↦ 1) 1))) =O[𝓝[>] 0] (fun μ ↦ μ ^ (3 / 2 : ℝ))) :=
  higherOrderQcgdFullStep_not_isBigO_rpow H hH (by norm_num)

/-- Refutation of $O(\mu^2)$ convergence for any $2 \times 2$ Hermitian `H`
(Appendix B.2, Eqs. (562), (602)--(608)). -/
theorem higherOrderQcgdFullStep_not_isBigO_mu_sq
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) :
    ¬ ((fun μ : ℝ ↦
      (higherOrderQcgdFullStep H (pureDensity hadamardCounterexampleState) hH
          (pureDensity_isHermitian _) 1 (fun j ↦ hadamardPairSeq j.1) μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff (fun _ ↦ 1) 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) -
        NormedSpace.exp ((-μ : ℂ) •
          commutator H (qcgdPhi (pureDensity hadamardCounterexampleState)
            hadamardPairSeq (fun _ ↦ 1) 1))) =O[𝓝[>] 0] (fun μ ↦ μ ^ 2)) := fun hbig ↦
  higherOrderQcgdFullStep_not_isBigO_rpow H hH (p := 2) (by norm_num)
    (hbig.congr_right fun μ ↦ by simp)

/-- Non-degenerate physical witness on Pauli-$X$: `H` is Hermitian and nonzero, has unique
non-degenerate ground state `gs = (|0⟩ - |1⟩) / √2` with eigenvalue `-1` (`groundStateEnergy = -1`,
spectrum `{-1, 1}`), nonzero overlap with `hadamardCounterexampleState`, and fails $O(\mu^2)$. -/
theorem higherOrderQcgdFullStep_nondegenerate_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let gs : Fin 2 → ℂ := fun i ↦ if i = 0 then (Real.sqrt 2 : ℂ)⁻¹ else -((Real.sqrt 2 : ℂ)⁻¹)
    ∃ hH : H.IsHermitian, H ≠ 0 ∧ groundStateEnergy H hH = -1 ∧ star gs ⬝ᵥ gs = 1 ∧
      H *ᵥ gs = (-1 : ℂ) • gs ∧
      (∀ v : Fin 2 → ℂ, (-1 : ℝ) * Complex.re (star v ⬝ᵥ v) ≤ Complex.re (star v ⬝ᵥ (H *ᵥ v))) ∧
      (∀ ψ : Fin 2 → ℂ, H *ᵥ ψ = (-1 : ℂ) • ψ → star gs ⬝ᵥ ψ = 0 → ψ = 0) ∧
      (∀ v : Fin 2 → ℂ, v ≠ 0 → ∀ r : ℂ, H *ᵥ v = r • v → r = -1 ∨ r = 1) ∧
      star gs ⬝ᵥ hadamardCounterexampleState ≠ 0 ∧
      ¬ ((fun μ : ℝ ↦
        (higherOrderQcgdFullStep H (pureDensity hadamardCounterexampleState) hH
            (pureDensity_isHermitian _) 1 (fun j ↦ hadamardPairSeq j.1) μ
            (fun j ↦ Real.sqrt μ * qcgdCoeff (fun _ ↦ 1) 1 j.1) : Matrix (Fin 2) (Fin 2) ℂ) -
          NormedSpace.exp ((-μ : ℂ) •
            commutator H (qcgdPhi (pureDensity hadamardCounterexampleState)
              hadamardPairSeq (fun _ ↦ 1) 1))) =O[𝓝[>] 0] (fun μ ↦ μ ^ 2)) := by
  intro H gs
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hHne : H ≠ 0 := fun h0 ↦ by simpa [H] using congr_fun (congr_fun h0 0) 1
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hgs_norm : star gs ⬝ᵥ gs = 1 := by
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, gs, Fin.isValue, ite_true,
      Fin.reduceEq, ite_false, Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_neg]
    field_simp; rw [hs]; norm_num
  have hgs_eig : H *ᵥ gs = (-1 : ℂ) • gs := by
    ext i; fin_cases i <;> simp [H, gs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmin : ∀ v : Fin 2 → ℂ,
      (-1 : ℝ) * Complex.re (star v ⬝ᵥ v) ≤ Complex.re (star v ⬝ᵥ (H *ᵥ v)) := fun v ↦ by
    have hsum : star v ⬝ᵥ (H *ᵥ v) + star v ⬝ᵥ v = (v 0 + v 1) * star (v 0 + v 1) := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, H, Matrix.of_apply, Pi.star_apply,
        Fin.isValue, ite_true, Fin.reduceEq, ite_false, star_add]; ring
    have hid : Complex.re (star v ⬝ᵥ (H *ᵥ v)) + Complex.re (star v ⬝ᵥ v) =
        Complex.normSq (v 0 + v 1) := by
      rw [← Complex.add_re, hsum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    linarith [Complex.normSq_nonneg (v 0 + v 1)]
  have huniq : ∀ ψ : Fin 2 → ℂ, H *ᵥ ψ = (-1 : ℂ) • ψ → star gs ⬝ᵥ ψ = 0 → ψ = 0 := by
    intro ψ hψ horth
    have h0 : ψ 1 = -ψ 0 := by
      simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hψ 0
    have hdot : star gs ⬝ᵥ ψ = (Real.sqrt 2 : ℂ)⁻¹ * (ψ 0 - ψ 1) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, gs, Fin.isValue, ite_true,
        Fin.reduceEq, ite_false, Complex.star_def, map_neg, map_inv₀, Complex.conj_ofReal]; ring
    rcases mul_eq_zero.mp (hdot ▸ horth) with hinv | hsub
    · exact absurd (inv_eq_zero.mp hinv) hsqrt_ne
    · have hψ0 : ψ 0 = 0 := by linear_combination (1 / 2 : ℂ) * hsub + (1 / 2 : ℂ) * h0
      have hψ1 : ψ 1 = 0 := by linear_combination -(1 / 2 : ℂ) * hsub + (1 / 2 : ℂ) * h0
      ext i; fin_cases i <;> assumption
  have heigs : ∀ v : Fin 2 → ℂ, v ≠ 0 → ∀ r : ℂ, H *ᵥ v = r • v → r = -1 ∨ r = 1 := by
    intro v hv r hr
    have h0 : v 1 = r * v 0 := by
      simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hr 0
    have h1 : v 0 = r * v 1 := by
      simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hr 1
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hv (funext fun i ↦ by fin_cases i <;> [exact hcon.1; exact hcon.2])
    have hr2 : (r + 1) * (r - 1) = 0 := by
      rcases hne with hv0 | hv1
      · linear_combination (mul_eq_zero.mp (by linear_combination -r * h0 - h1 :
          (r ^ 2 - 1) * v 0 = 0)).resolve_right hv0
      · linear_combination (mul_eq_zero.mp (by linear_combination -h0 - r * h1 :
          (r ^ 2 - 1) * v 1 = 0)).resolve_right hv1
    rcases mul_eq_zero.mp hr2 with hp | hm
    · left; linear_combination hp
    · right; linear_combination hm
  have hgse : groundStateEnergy H hH = -1 := by
    have heig_mem : ∀ i : Fin 2, hH.eigenvalues i = -1 ∨ hH.eigenvalues i = 1 := fun i ↦ by
      have hvec : (hH.eigenvectorBasis i : Fin 2 → ℂ) ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i)
      rcases heigs _ hvec (hH.eigenvalues i : ℂ) (hH.mulVec_eigenvectorBasis i) with hm | hp
      · left; exact_mod_cast hm
      · right; exact_mod_cast hp
    have htr : (hH.eigenvalues 0 : ℂ) + (hH.eigenvalues 1 : ℂ) = 0 := by
      have ht := hH.trace_eq_sum_eigenvalues
      rw [show H.trace = 0 by simp [Matrix.trace, Matrix.diag, H], Fin.sum_univ_two] at ht
      exact ht.symm
    have hsum : hH.eigenvalues 0 + hH.eigenvalues 1 = 0 := by exact_mod_cast htr
    have hle : ∀ i : Fin 2, -1 ≤ hH.eigenvalues i := fun i ↦ by
      rcases heig_mem i with h | h <;> linarith
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 2, hH.eigenvalues i = -1 := by
      rcases heig_mem 0 with h0 | h0
      · exact ⟨0, h0⟩
      · rcases heig_mem 1 with h1 | h1 <;> [exact ⟨1, h1⟩; linarith]
    rw [groundStateEnergy_def]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i₀)).trans_eq hi₀)
      (Finset.le_inf' _ _ fun i _ ↦ hle i)
  have hover : star gs ⬝ᵥ hadamardCounterexampleState ≠ 0 := by
    simp [dotProduct, gs, inv_ne_zero hsqrt_ne]
  exact ⟨hH, hHne, hgse, hgs_norm, hgs_eig, hmin, huniq, heigs, hover,
    higherOrderQcgdFullStep_not_isBigO_mu_sq H hH⟩

end HigherOrderQCGDCounterexample

end Papers.arxiv_2610_21782
