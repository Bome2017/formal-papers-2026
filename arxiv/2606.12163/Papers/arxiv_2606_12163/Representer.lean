module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Kernel-based identification of nonlinear port-Hamiltonian systems", arXiv:2606.12163,
   https://arxiv.org/abs/2606.12163. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12163.AppendixRKHS
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry

/-!
# Port-Hamiltonian Equivalence, Main Representer Theorem, and Passivity (§3–§4)

This module formalizes Sections 3 and 4 of Shali and van Waarde (`arXiv:2606.12163`):

1. **Port-Hamiltonian system equivalence, multi-input decomposition, and cyclo-passivity (§3)**:
   equivalence between the `(J, R, H)` formulation (`IsPHSystem`) and the reformulated
   nonnegative-matrix `(F, H)` formulation (`IsReformulatedPHSystem`), multi-input sum
   decomposition (`toEuclideanLin_multiInput_eq_sum`, `phVectorField_multiInput_eq_sum`,
   `phReformulatedVectorField_multiInput_eq_sum`), energy balance along trajectories
   (`deriv_energy_le_supplyRate`, `energy_balance_interval`), cyclo-passivity on closed
   trajectories (`cycloPassive_closedTrajectory`), and energy nonincrease under zero input
   (`energy_antitone_zero_input`).
2. **Main representer theorem and finite-dimensional reduction (§4)**: `thm_representer_main` via
   projection onto finite-dimensional sample subspaces (`lem_representer_G`, `lem_representer_H`,
   `representer_F_lemma`) and the extreme value theorem on compact balls, Gram objective
   identification (`regCost_eq_finCost`), bidirectional reduction (`cor_representer`), and the
   output-augmented variants (`thm_representer_main_out`, `regCostOut_eq_finCostOut`,
   `cor_representer_out`).
3. **Passivity and boundedness below (`rem:passivity`, Erratum 4)**: standard-Lean-axioms
   disproofs (`disproof_rem_passivity_bddBelow`, `disproof_rem_passivity_minimizer_bddBelow`)
   showing that lower-bounded partial derivative kernel sections do not ensure lower-bounded
   representers or minimizers due to sign-indefinite coefficients, the repaired two-sided
   boundedness sufficiency (`bddBelow_derivBlockOp_of_bdd`, `passive_of_bddBelow_derivBlockOp`),
   and explicit uniform bounds for Gaussian partial derivative kernel sections
   (`bdd_dirDerivKer_gaussianKernel`).
-/

public noncomputable section

namespace Papers.arxiv_2606_12163

open Filter Metric Set
open scoped InnerProductSpace Matrix MatrixOrder Topology

/-! ### 1. Port-Hamiltonian Equivalence, Multi-Input Decomposition, and Cyclo-Passivity (§3) -/

section PHSystemEquiv

private lemma toEuclideanLin_neg_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    -(Matrix.toEuclideanLin (-A + B) v) = Matrix.toEuclideanLin (A - B) v := by
  ext i; simp [Matrix.toEuclideanLin]; ring

private lemma toEuclideanLin_half_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin ((1 / 2 : ℝ) • (Aᵀ - A) - (1 / 2 : ℝ) • (Aᵀ + A)) v =
      -(Matrix.toEuclideanLin A v) := by
  rw [show (1 / 2 : ℝ) • (Aᵀ - A) - (1 / 2 : ℝ) • (Aᵀ + A) = -A from by
    ext j k; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
      smul_eq_mul]; ring, map_neg, LinearMap.neg_apply]

/-- **Forward `(J, R, H) → (F, H)` equivalence (§3)**: if `(J, R, H)` satisfies `IsPHSystem`,
then `F(x) = -J(x) + R(x)` satisfies `IsReformulatedPHSystem F H` with identical dynamics. -/
theorem isReformulatedPHSystem_of_isPHSystem {n : ℕ}
    {J R : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPHSystem J R H) :
    IsReformulatedPHSystem (fun x ↦ -J x + R x) H ∧
      ∀ {m : ℕ} (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
        (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        phVectorField J R H G x u =
          phReformulatedVectorField (fun x ↦ -J x + R x) H G x u := by
  rw [isPHSystem_def] at h; rcases h with ⟨hJ, hR, hH⟩; rw [isReformulatedPHSystem_def]
  refine ⟨⟨fun x ↦ (isNonnegMat_iff _).mpr fun z ↦ ?_, hH⟩, fun G x u ↦ ?_⟩
  · have hskew : (J x)ᵀ = -(J x) := (isSkewSymmMat_iff (J x)).mp (hJ x)
    have hJz : z ⬝ᵥ (J x *ᵥ z) = 0 := by
      have htr : z ⬝ᵥ ((J x)ᵀ *ᵥ z) = z ⬝ᵥ (J x *ᵥ z) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; exact dotProduct_comm _ _
      rw [hskew, Matrix.neg_mulVec, dotProduct_neg] at htr; linarith
    have hRz : 0 ≤ z ⬝ᵥ (R x *ᵥ z) := by
      simpa [star_trivial] using (hR x).dotProduct_mulVec_nonneg z
    rw [Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg, hJz, neg_zero,
      zero_add]
    exact hRz
  · rw [phVectorField_def, phReformulatedVectorField_def, toEuclideanLin_neg_add]

/-- **Converse `(F, H) → (J, R, H)` equivalence (§3)**: if `(F, H)` satisfies
`IsReformulatedPHSystem F H`, then `J(x) = (1/2)(F(x)ᵀ - F(x))` and
`R(x) = (1/2)(F(x)ᵀ + F(x))` satisfy `IsPHSystem J R H` with identical dynamics. -/
theorem isPHSystem_of_isReformulatedPHSystem {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsReformulatedPHSystem F H) :
    let J := fun x ↦ (1 / 2 : ℝ) • ((F x)ᵀ - F x)
    let R := fun x ↦ (1 / 2 : ℝ) • ((F x)ᵀ + F x)
    IsPHSystem J R H ∧
      ∀ {m : ℕ} (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
        (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        phReformulatedVectorField F H G x u = phVectorField J R H G x u := by
  rw [isReformulatedPHSystem_def] at h; rcases h with ⟨hF, hH⟩; dsimp only; rw [isPHSystem_def]
  refine ⟨⟨fun x ↦ ?_, fun x ↦ ?_, hH⟩, fun G x u ↦ ?_⟩
  · rw [isSkewSymmMat_iff]; ext i j
    simp [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
  · have hpsd := (isNonnegMat_iff_add_transpose_posSemidef (F x)).mp (hF x)
    rw [add_comm] at hpsd; exact hpsd.smul (by norm_num)
  · rw [phReformulatedVectorField_def, phVectorField_def, toEuclideanLin_half_sub]

/-- Multi-input linear decomposition `G(x) u = ∑ j, u_j • G(x) e_j`. -/
theorem toEuclideanLin_multiInput_eq_sum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin A u =
      ∑ j : Fin m, u j • Matrix.toEuclideanLin A (EuclideanSpace.basisFun (Fin m) ℝ j) := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have hu : u = ∑ j : Fin m, u j • e j := by
    conv_lhs => rw [← e.sum_repr' u]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_comm, EuclideanSpace.inner_basisFun_real (Fin m) u j]
  conv_lhs => rw [hu, map_sum]
  simp only [map_smul, e]

/-- Multi-input decomposition of `phVectorField` along the input basis. -/
theorem phVectorField_multiInput_eq_sum {n m : ℕ}
    (J R : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    phVectorField J R H G x u =
      Matrix.toEuclideanLin (J x - R x) (gradient H x) +
        ∑ j : Fin m,
          u j • Matrix.toEuclideanLin (G x) (EuclideanSpace.basisFun (Fin m) ℝ j) := by
  rw [phVectorField_def, toEuclideanLin_multiInput_eq_sum (G x) u]

/-- Multi-input decomposition of `phReformulatedVectorField` along the input basis. -/
theorem phReformulatedVectorField_multiInput_eq_sum {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    phReformulatedVectorField F H G x u =
      -(Matrix.toEuclideanLin (F x) (gradient H x)) +
        ∑ j : Fin m,
          u j • Matrix.toEuclideanLin (G x) (EuclideanSpace.basisFun (Fin m) ℝ j) := by
  rw [phReformulatedVectorField_def, toEuclideanLin_multiInput_eq_sum (G x) u]

private lemma inner_gradient_toEuclideanLin_eq_output {n m : ℕ}
    (G : Matrix (Fin n) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    ⟪g, Matrix.toEuclideanLin G u⟫_ℝ = ⟪Matrix.toEuclideanLin Gᵀ g, u⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
    Matrix.dotProduct_mulVec]

/-- **Instantaneous energy dissipation inequality**: along any trajectory of a reformulated
port-Hamiltonian system `(F, H)`, `d/dt H(x(t)) = ⟪∇H(x(t)), ẋ(t)⟫ ≤ ⟪y(t), u(t)⟫`. -/
theorem deriv_energy_le_supplyRate {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hsys : IsReformulatedPHSystem F H)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hx : HasDerivAt x (phReformulatedVectorField F H G (x t) (u t)) t) :
    HasDerivAt (fun s ↦ H (x s))
        ⟪gradient H (x t), phReformulatedVectorField F H G (x t) (u t)⟫_ℝ t ∧
      ⟪gradient H (x t), phReformulatedVectorField F H G (x t) (u t)⟫_ℝ ≤
        ⟪phOutput G H (x t), u t⟫_ℝ := by
  rw [isReformulatedPHSystem_def] at hsys
  rcases hsys with ⟨hF, hH⟩
  have hH_diff : Differentiable ℝ H := hH.differentiable one_ne_zero
  refine ⟨?_, ?_⟩
  · have hgrad :
        fderiv ℝ H (x t) (phReformulatedVectorField F H G (x t) (u t)) =
          ⟪gradient H (x t), phReformulatedVectorField F H G (x t) (u t)⟫_ℝ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    rw [← hgrad]
    exact (hH_diff (x t)).hasFDerivAt.comp_hasDerivAt t hx
  · rw [phReformulatedVectorField_def, phOutput_def, inner_add_right, inner_neg_right,
      inner_gradient_toEuclideanLin_eq_output (G (x t))]
    have hnonneg :
        0 ≤ ⟪gradient H (x t), Matrix.toEuclideanLin (F (x t)) (gradient H (x t))⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      exact (isNonnegMat_iff (F (x t))).mp (hF (x t)) (gradient H (x t)).ofLp
    linarith

/-- **Integral energy balance (dissipation inequality)**: on `[t₀, t₁]` with `t₀ ≤ t₁`,
`H(x(t₁)) - H(x(t₀)) ≤ ∫_{t₀}^{t₁} ⟪y(t), u(t)⟫ dt`. -/
theorem energy_balance_interval {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hsys : IsReformulatedPHSystem F H) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt x (phReformulatedVectorField F H G (x t) (u t)) t)
    (hdH_int : IntervalIntegrable
      (fun t ↦ ⟪gradient H (x t), phReformulatedVectorField F H G (x t) (u t)⟫_ℝ)
      MeasureTheory.volume t₀ t₁)
    (hsup_int : IntervalIntegrable (fun t ↦ ⟪phOutput G H (x t), u t⟫_ℝ)
      MeasureTheory.volume t₀ t₁) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, ⟪phOutput G H (x t), u t⟫_ℝ := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun s ↦ H (x s))
        ⟪gradient H (x t), phReformulatedVectorField F H G (x t) (u t)⟫_ℝ t := by
    intro t ht_mem; rw [Set.uIcc_of_le ht] at ht_mem
    exact (deriv_energy_le_supplyRate hsys (hx t ht_mem)).1
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hdH_int,
    intervalIntegral.integral_mono_on ht hdH_int hsup_int fun t ht_mem ↦
      (deriv_energy_le_supplyRate hsys (hx t ht_mem)).2]

/-- **Cyclo-passivity on closed trajectories**: if `x(t₀) = x(t₁)` with `t₀ ≤ t₁`, then the
supplied energy is nonnegative (`0 ≤ ∫_{t₀}^{t₁} ⟪y(t), u(t)⟫ dt`) and `H(x(t₀)) ≤ H(x(t₁))`. -/
theorem cycloPassive_closedTrajectory {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hsys : IsReformulatedPHSystem F H) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt x (phReformulatedVectorField F H G (x t) (u t)) t)
    (hdH_int : IntervalIntegrable
      (fun t ↦ ⟪gradient H (x t), phReformulatedVectorField F H G (x t) (u t)⟫_ℝ)
      MeasureTheory.volume t₀ t₁)
    (hsup_int : IntervalIntegrable (fun t ↦ ⟪phOutput G H (x t), u t⟫_ℝ)
      MeasureTheory.volume t₀ t₁)
    (hclosed : x t₀ = x t₁) :
    0 ≤ ∫ t in t₀..t₁, ⟪phOutput G H (x t), u t⟫_ℝ ∧ H (x t₀) ≤ H (x t₁) := by
  have hbal := energy_balance_interval hsys ht hx hdH_int hsup_int
  rw [hclosed, sub_self] at hbal
  exact ⟨hbal, by rw [hclosed]⟩

/-- **Zero-input energy dissipation**: when `u = 0` on `[t₀, t₁]`, the stored energy does not
increase (`H(x(t₁)) ≤ H(x(t₀))`). -/
theorem energy_antitone_zero_input {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hsys : IsReformulatedPHSystem F H) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt x (phReformulatedVectorField F H G (x t) (u t)) t)
    (hdH_int : IntervalIntegrable
      (fun t ↦ ⟪gradient H (x t), phReformulatedVectorField F H G (x t) (u t)⟫_ℝ)
      MeasureTheory.volume t₀ t₁)
    (hu : ∀ t ∈ Set.Icc t₀ t₁, u t = 0) :
    H (x t₁) ≤ H (x t₀) := by
  have hsup_eq : Set.EqOn (fun t ↦ ⟪phOutput G H (x t), u t⟫_ℝ) (fun _ ↦ (0 : ℝ))
      (Set.uIcc t₀ t₁) := fun t ht_mem ↦ by
    rw [Set.uIcc_of_le ht] at ht_mem; simp [hu t ht_mem]
  have hsup_int : IntervalIntegrable (fun t ↦ ⟪phOutput G H (x t), u t⟫_ℝ)
      MeasureTheory.volume t₀ t₁ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr (hsup_eq.mono Set.uIoc_subset_uIcc).symm
  linarith [energy_balance_interval hsys ht hx hdH_int hsup_int,
    show ∫ t in t₀..t₁, ⟪phOutput G H (x t), u t⟫_ℝ = 0 by
      rw [intervalIntegral.integral_congr hsup_eq, intervalIntegral.integral_zero]]

end PHSystemEquiv

/-! ### 2. Main Representer Theorem and Finite-Dimensional Reduction (§4) -/

section RepresenterMain

/-- Double-sum operator expansion matching `thm:representer_main`:
`Φ_F M Φ_F† = ∑ i j, φ(x_i) M_{ij} φ(x_j)†`. -/
theorem phiBlockOp_comp_toEuclideanCLM_eq_sum {N n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint =
      ∑ i : Fin N, ∑ j : Fin N,
        φ (x i) ∘L Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.of fun a b : Fin n ↦ M (i, a) (j, b)) ∘L (φ (x j)).adjoint := by
  ext w
  let eₙ := EuclideanSpace.basisFun (Fin n) ℝ
  let z : EuclideanSpace ℝ (Fin N × Fin n) := (phiBlockOp φ x).adjoint w
  have hz (j : Fin N) (b : Fin n) : z.ofLp (j, b) = ((φ (x j)).adjoint w).ofLp b := by
    rw [← EuclideanSpace.inner_basisFun_real (Fin N × Fin n) z (j, b),
      ← EuclideanSpace.inner_basisFun_real (Fin n) ((φ (x j)).adjoint w) b]
    simp only [z, ContinuousLinearMap.adjoint_inner_left, phiBlockOp_basisFun]
  have hsum_n (i : Fin N) (v : EuclideanSpace ℝ (Fin n)) :
      φ (x i) v = ∑ a : Fin n, v.ofLp a • φ (x i) (eₙ a) := by
    have hv : v = ∑ a : Fin n, v.ofLp a • eₙ a := by
      conv_lhs => rw [← eₙ.sum_repr' v]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [real_inner_comm, EuclideanSpace.inner_basisFun_real (Fin n) v a]
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, eₙ]
  simp only [ContinuousLinearMap.comp_apply, sum_apply, phiBlockOp_apply,
    Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ a : Fin n, (M *ᵥ z.ofLp) (i, a) • φ (x i) (eₙ a)
      = ∑ a : Fin n, ∑ j : Fin N,
          (∑ b : Fin n, M (i, a) (j, b) * ((φ (x j)).adjoint w).ofLp b) •
            φ (x i) (eₙ a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hz, Finset.sum_smul]
    _ = ∑ j : Fin N, ∑ a : Fin n,
          (∑ b : Fin n, M (i, a) (j, b) * ((φ (x j)).adjoint w).ofLp b) •
            φ (x i) (eₙ a) := Finset.sum_comm
    _ = ∑ j : Fin N, φ (x i) (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.of fun a b : Fin n ↦ M (i, a) (j, b)) ((φ (x j)).adjoint w)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hsum_n i]
          simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

private def phiBlockFamily {N n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) : Fin N × Fin n → ℝ →L[ℝ] W :=
  fun ia ↦ ContinuousLinearMap.toSpanSingleton ℝ
    (φ (x ia.1) (EuclideanSpace.basisFun (Fin n) ℝ ia.2))

private lemma featureBlockOp_phiBlockFamily {N n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    ContinuousLinearMap.featureBlockOp (phiBlockFamily φ x) = phiBlockOp φ x := by
  ext c
  rw [ContinuousLinearMap.featureBlockOp_apply, phiBlockOp_apply]
  refine Finset.sum_congr rfl fun ia _ ↦ ?_
  simp [phiBlockFamily]

private lemma hilbertSchmidtNorm_subtypeL_comp_orthogonalProjectionOnto
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (S : Submodule ℝ W) [CompleteSpace S] (T : S →L[ℝ] S) :
    (S.subtypeL ∘L T ∘L S.orthogonalProjectionOnto).hilbertSchmidtNorm =
      T.hilbertSchmidtNorm := by
  refine ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp_coisometry S.subtypeL
    (fun _ ↦ rfl) T S.orthogonalProjectionOnto fun _ ↦ ?_
  rw [Submodule.adjoint_orthogonalProjectionOnto]
  rfl

private lemma continuous_hilbertSchmidtNorm_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Continuous (fun T : E →L[ℝ] E ↦ T.hilbertSchmidtNorm) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b := (stdOrthonormalBasis ℝ E).toHilbertBasis
  have hfn : (fun T : E →L[ℝ] E ↦ T.hilbertSchmidtNorm) =
      fun T : E →L[ℝ] E ↦ √(∑ i : Fin (Module.finrank ℝ E), ‖T (b i)‖ ^ 2) := by
    ext T
    have hT : T.IsHilbertSchmidt :=
      ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional T
    rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg T),
      ← hT.tsum_norm_sq_apply b, tsum_fintype]
  rw [hfn]
  fun_prop

private lemma continuous_dataMisfitLoss {N n : ℕ}
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) :
    Continuous fun p : (Fin N → Matrix (Fin n) (Fin n) ℝ) ×
        (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
      ∑ i : Fin N, ‖xDot i + Matrix.toEuclideanLin (p.1 i) (p.2.1 i) - u i • p.2.2 i‖ ^ 2 := by
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hmul : Continuous fun p : (Fin N → Matrix (Fin n) (Fin n) ℝ) ×
      (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
        Matrix.toEuclideanLin (p.1 i) (p.2.1 i) := by
    have heq : (fun p : (Fin N → Matrix (Fin n) (Fin n) ℝ) ×
        (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
          Matrix.toEuclideanLin (p.1 i) (p.2.1 i)) =
        fun p ↦ WithLp.toLp 2 fun a ↦
          ∑ b : Fin n, p.1 i a b * ⟪EuclideanSpace.basisFun (Fin n) ℝ b, p.2.1 i⟫_ℝ := by
      ext p a
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
    rw [heq]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦
      continuous_finsetSum Finset.univ fun b _ ↦ ?_)
    have h1 : Continuous fun p : (Fin N → Matrix (Fin n) (Fin n) ℝ) ×
        (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
          p.1 i a b :=
      (continuous_apply b).comp
        ((continuous_apply a).comp ((continuous_apply i).comp continuous_fst))
    have h2 : Continuous fun p : (Fin N → Matrix (Fin n) (Fin n) ℝ) ×
        (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
          ⟪EuclideanSpace.basisFun (Fin n) ℝ b, p.2.1 i⟫_ℝ :=
      (continuous_const (y := EuclideanSpace.basisFun (Fin n) ℝ b)).inner
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    exact h1.mul h2
  have hgu : Continuous fun p : (Fin N → Matrix (Fin n) (Fin n) ℝ) ×
      (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
        u i • p.2.2 i :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).const_smul (u i)
  exact (((continuous_const.add hmul).sub hgu).norm).pow 2

private lemma factored_feasible {N n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hM : IsNonnegMat M) :
    let Q := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint
    Q.IsHilbertSchmidt ∧ Q.IsNonnegOp :=
  ⟨((ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M)).comp_right _).comp_left _,
    ((isNonnegMat_iff_toEuclideanCLM_isNonnegOp M).mp hM).adjoint_comp_right (phiBlockOp φ x)⟩

private lemma exists_fin_reduction_of_feasible {N n : ℕ} {W ℋ : Type*} (𝒢 : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    (L : (Fin N → Matrix (Fin n) (Fin n) ℝ) →
      (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {Q : W →L[ℝ] W} (hQ_hs : Q.IsHilbertSchmidt) (hQ_nn : Q.IsNonnegOp)
    (H : ℋ) (G : 𝒢) :
    ∃ (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      IsNonnegMat M ∧
      (let Qbar := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint
       let Hbar := derivBlockOp ℋ x (WithLp.toLp 2 c)
       let Gbar := kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)
       L (fun i ↦ modelF φ Qbar (x i)) (fun i ↦ gradient (⇑Hbar) (x i)) (fun i ↦ Gbar (x i)) +
         α * Qbar.hilbertSchmidtNorm ^ 2 + β * ‖Hbar‖ ^ 2 + γ * ‖Gbar‖ ^ 2 ≤
       L (fun i ↦ modelF φ Q (x i)) (fun i ↦ gradient (⇑H) (x i)) (fun i ↦ G (x i)) +
         α * Q.hilbertSchmidtNorm ^ 2 + β * ‖H‖ ^ 2 + γ * ‖G‖ ^ 2) := by
  obtain ⟨M, _, hQ_match, hQ_norm, hQ_nns⟩ := representer_F_lemma φ x hQ_hs
  obtain ⟨_, hM_nn⟩ := hQ_nns hQ_nn
  obtain ⟨c, hc_match, hc_norm⟩ := lem_representer_H hk x H
  obtain ⟨v_fun, hv_match, hv_norm⟩ := lem_representer_G x G
  obtain ⟨v, hv⟩ := (exists_sum_kerFun_iff_exists_kerFunBlockOp 𝒢 x
    (∑ i : Fin N, RKHS.kerFun 𝒢 (x i) (v_fun i))).mp ⟨v_fun, rfl⟩
  refine ⟨M, c, v, hM_nn, ?_⟩
  have hL_eq : L (fun i ↦ modelF φ (phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
        (phiBlockOp φ x).adjoint) (x i))
      (fun i ↦ gradient (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c))) (x i))
      (fun i ↦ (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)) (x i)) =
      L (fun i ↦ modelF φ Q (x i)) (fun i ↦ gradient (⇑H) (x i)) (fun i ↦ G (x i)) := by
    congr 1
    · exact funext hQ_match
    · exact funext hc_match
    · exact funext fun i ↦ by rw [← hv]; exact hv_match i
  have hQ_sq := pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hQ_norm 2
  have hH_sq := pow_le_pow_left₀ (norm_nonneg _) hc_norm 2
  have hG_sq : ‖kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)‖ ^ 2 ≤ ‖G‖ ^ 2 := by
    rw [← hv]; exact pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
  linarith [mul_le_mul_of_nonneg_left hQ_sq hα, mul_le_mul_of_nonneg_left hH_sq hβ,
    mul_le_mul_of_nonneg_left hG_sq hγ]

private lemma exists_representer_min_aux {N n : ℕ} {W ℋ : Type*} (𝒢 : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    (L : (Fin N → Matrix (Fin n) (Fin n) ℝ) →
      (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ)
    (hL_cont : Continuous (fun p : (Fin N → Matrix (Fin n) (Fin n) ℝ) ×
      (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
        L p.1 p.2.1 p.2.2))
    (hL_nonneg : ∀ Fp Hp Gp, 0 ≤ L Fp Hp Gp)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ (Q : W →L[ℝ] W) (H : ℋ) (G : 𝒢)
      (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      Q.IsHilbertSchmidt ∧ Q.IsNonnegOp ∧
      IsMinOn
        (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦
          L (fun i ↦ modelF φ t.1 (x i)) (fun i ↦ gradient (⇑t.2.1) (x i))
            (fun i ↦ t.2.2 (x i)) +
            α * t.1.hilbertSchmidtNorm ^ 2 + β * ‖t.2.1‖ ^ 2 + γ * ‖t.2.2‖ ^ 2)
        ({Q : W →L[ℝ] W | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ Set.univ ×ˢ Set.univ)
        (Q, H, G) ∧
      Q = phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint ∧
      IsNonnegMat M ∧
      H = derivBlockOp ℋ x (WithLp.toLp 2 c) ∧
      G = kerFunBlockOp 𝒢 x (WithLp.toLp 2 v) := by
  let φb := phiBlockFamily φ x
  have hΦ_eq : ContinuousLinearMap.featureBlockOp φb = phiBlockOp φ x :=
    featureBlockOp_phiBlockFamily φ x
  let S := LinearMap.range (ContinuousLinearMap.featureBlockOp φb).toLinearMap
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin N × Fin n)) := inferInstance
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.of_surjective
      (ContinuousLinearMap.featureBlockOp φb).toLinearMap.rangeRestrict fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have : ProperSpace S := FiniteDimensional.proper ℝ S
  let U_H := RKHS.derivSampleSubspace ℋ hk x
  let U_G := RKHS.vecSampleSubspace 𝒢 x
  have : ProperSpace U_H := FiniteDimensional.proper ℝ U_H
  have : ProperSpace U_G := FiniteDimensional.proper ℝ U_G
  let embed : (S →L[ℝ] S) → (W →L[ℝ] W) := fun T ↦
    S.subtypeL ∘L T ∘L S.orthogonalProjectionOnto
  have hembed_hs (T : S →L[ℝ] S) : (embed T).IsHilbertSchmidt :=
    ((ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional T).comp_right _).comp_left _
  have hembed_norm (T : S →L[ℝ] S) : (embed T).hilbertSchmidtNorm = T.hilbertSchmidtNorm :=
    hilbertSchmidtNorm_subtypeL_comp_orthogonalProjectionOnto S T
  have hembed_nn (T : S →L[ℝ] S) (hT : T.IsNonnegOp) : (embed T).IsNonnegOp := by
    have hadj : S.orthogonalProjectionOnto.adjoint = S.subtypeL :=
      Submodule.adjoint_orthogonalProjectionOnto S
    change (S.subtypeL ∘L T ∘L S.orthogonalProjectionOnto).IsNonnegOp
    rw [← hadj]; exact hT.comp_adjoint_left S.orthogonalProjectionOnto
  have hproj_embed (T : S →L[ℝ] S) : ContinuousLinearMap.projOp φb (embed T) = embed T := by
    ext w
    rw [ContinuousLinearMap.projOp_apply]
    change S.starProjection (T (S.orthogonalProjectionOnto (S.starProjection w)) : W) =
      (T (S.orthogonalProjectionOnto w) : W)
    rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)]
    congr 2; ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S w)
  let cost : (W →L[ℝ] W) × ℋ × 𝒢 → ℝ := fun t ↦
    L (fun i ↦ modelF φ t.1 (x i)) (fun i ↦ gradient (⇑t.2.1) (x i)) (fun i ↦ t.2.2 (x i)) +
      α * t.1.hilbertSchmidtNorm ^ 2 + β * ‖t.2.1‖ ^ 2 + γ * ‖t.2.2‖ ^ 2
  let cost₀ : (S →L[ℝ] S) × U_H × U_G → ℝ := fun p ↦ cost (embed p.1, (p.2.1 : ℋ), (p.2.2 : 𝒢))
  have hembed_cont : Continuous embed :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hcost₀_cont : Continuous cost₀ := by
    have hF_cont : Continuous fun T : S →L[ℝ] S ↦ fun i ↦ modelF φ (embed T) (x i) := by
      refine continuous_pi fun i ↦ continuous_matrix fun a b ↦ ?_
      simp_rw [modelF_apply]
      exact (((ContinuousLinearMap.apply ℝ W
        (φ (x i) (EuclideanSpace.basisFun (Fin n) ℝ b))).continuous).comp
          hembed_cont).inner continuous_const
    have hH_cont : Continuous fun H : U_H ↦ fun i ↦ gradient (⇑(H : ℋ)) (x i) := by
      refine continuous_pi fun i ↦ ?_
      have heq : (fun H : U_H ↦ gradient (⇑(H : ℋ)) (x i)) =
          fun H : U_H ↦ WithLp.toLp 2 fun a ↦
            ⟪(H : ℋ), RKHS.dirDerivKer ℋ (x i) (EuclideanSpace.basisFun (Fin n) ℝ a)⟫_ℝ := by
        ext H a; exact gradient_rkhs_apply hk (H : ℋ) (x i) a
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun a ↦ continuous_subtype_val.inner continuous_const)
    have hG_cont : Continuous fun G : U_G ↦ fun i ↦ (G : 𝒢) (x i) :=
      continuous_pi fun i ↦ (RKHS.continuous_eval_const (x i)).comp continuous_subtype_val
    have hL_comp := hL_cont.comp ((hF_cont.comp continuous_fst).prodMk
      ((hH_cont.comp (continuous_fst.comp continuous_snd)).prodMk
        (hG_cont.comp (continuous_snd.comp continuous_snd))))
    have hnormT : Continuous fun p : (S →L[ℝ] S) × U_H × U_G ↦
        α * (embed p.1).hilbertSchmidtNorm ^ 2 := by
      simp_rw [hembed_norm]
      exact continuous_const.mul
        ((continuous_hilbertSchmidtNorm_of_finiteDimensional.comp continuous_fst).pow 2)
    have hnormH : Continuous fun p : (S →L[ℝ] S) × U_H × U_G ↦ β * ‖(p.2.1 : ℋ)‖ ^ 2 := by
      fun_prop
    have hnormG : Continuous fun p : (S →L[ℝ] S) × U_H × U_G ↦ γ * ‖(p.2.2 : 𝒢)‖ ^ 2 := by
      fun_prop
    exact ((hL_comp.add hnormT).add hnormH).add hnormG
  let Kset : Set (S →L[ℝ] S) := {T : S →L[ℝ] S | T.IsNonnegOp}
  have hK_closed : IsClosed Kset := by
    rw [show Kset = ⋂ s : S, {T : S →L[ℝ] S | 0 ≤ ⟪T s, s⟫_ℝ} from by
      ext T; simp [Kset, ContinuousLinearMap.isNonnegOp_iff]]
    exact isClosed_iInter fun s ↦ isClosed_le continuous_const
      (((ContinuousLinearMap.apply ℝ S s).continuous).inner continuous_const)
  let c₀ : ℝ := cost₀ (0, 0, 0)
  let B : Set ((S →L[ℝ] S) × U_H × U_G) :=
    (Kset ∩ Metric.closedBall 0 √(c₀ / α)) ×ˢ
      Metric.closedBall 0 √(c₀ / β) ×ˢ Metric.closedBall 0 √(c₀ / γ)
  have hB_compact : IsCompact B :=
    ((isCompact_closedBall (0 : S →L[ℝ] S) √(c₀ / α)).inter_left hK_closed).prod
      ((isCompact_closedBall (0 : U_H) √(c₀ / β)).prod (isCompact_closedBall (0 : U_G) √(c₀ / γ)))
  have h0_mem : ((0 : S →L[ℝ] S), (0 : U_H), (0 : U_G)) ∈ B :=
    ⟨⟨ContinuousLinearMap.IsNonnegOp.zero, Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩,
      Metric.mem_closedBall_self (Real.sqrt_nonneg _),
      Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩
  obtain ⟨⟨T_star, H_star, G_star⟩, hstar_mem, hstar_min⟩ :=
    hB_compact.exists_isMinOn ⟨_, h0_mem⟩ hcost₀_cont.continuousOn
  have hmin_all : IsMinOn cost ({Q : W →L[ℝ] W | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ
      Set.univ ×ˢ Set.univ) (embed T_star, (H_star : ℋ), (G_star : 𝒢)) := by
    rintro ⟨Q, H, G⟩ ⟨⟨hQ_hs, hQ_nn⟩, _, _⟩
    obtain ⟨M', c', v', hM'_nn, hred⟩ :=
      exists_fin_reduction_of_feasible 𝒢 hk φ x L hα.le hβ.le hγ.le hQ_hs hQ_nn H G
    let Qbar := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M' ∘L (phiBlockOp φ x).adjoint
    let Tbar : S →L[ℝ] S := S.orthogonalProjectionOnto ∘L Qbar ∘L S.subtypeL
    have hTbar_mem : Tbar ∈ Kset := by
      have hadj : S.subtypeL.adjoint = S.orthogonalProjectionOnto := Submodule.adjoint_subtypeL S
      change Tbar.IsNonnegOp; dsimp only [Tbar]; rw [← hadj]
      exact (factored_feasible φ x hM'_nn).2.comp_adjoint_left S.subtypeL
    have hembed_Tbar : embed Tbar = Qbar := by
      have hsub : LinearMap.range Qbar.toLinearMap ≤ S := by
        rintro _ ⟨w, rfl⟩; change ∃ z, ContinuousLinearMap.featureBlockOp φb z = _
        rw [hΦ_eq]; exact ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) M' ((phiBlockOp φ x).adjoint w), rfl⟩
      have hadj_proj :
          (phiBlockOp φ x).adjoint ∘L S.starProjection = (phiBlockOp φ x).adjoint := by
        have hP : S.starProjection ∘L phiBlockOp φ x = phiBlockOp φ x := by
          ext z; refine Submodule.starProjection_eq_self_iff.mpr ?_
          change ∃ z', ContinuousLinearMap.featureBlockOp φb z' = _; rw [hΦ_eq]; exact ⟨z, rfl⟩
        have hadj := congrArg ContinuousLinearMap.adjoint hP
        rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection _).adjoint_eq] at hadj
        exact hadj
      ext w
      dsimp only [embed, Tbar, ContinuousLinearMap.comp_apply]
      simp only [Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply]
      have hmem : Qbar (S.starProjection w) ∈ S := hsub ⟨S.starProjection w, rfl⟩
      rw [Submodule.starProjection_eq_self_iff.mpr hmem]
      dsimp only [Qbar]; simp only [ContinuousLinearMap.comp_apply]
      congr 2; exact congrArg (fun f ↦ f w) hadj_proj
    let Hbar : U_H := ⟨derivBlockOp ℋ x (WithLp.toLp 2 c'),
      (mem_derivSampleSubspace_iff_exists_derivBlockOp ℋ hk x _).mpr ⟨c', rfl⟩⟩
    let Gbar : U_G := ⟨kerFunBlockOp 𝒢 x (WithLp.toLp 2 v'),
      RKHS.mem_vecSampleSubspace_iff.mpr
        ((exists_sum_kerFun_iff_exists_kerFunBlockOp 𝒢 x _).mpr ⟨v', rfl⟩)⟩
    have hH_val : (Hbar : ℋ) = derivBlockOp ℋ x (WithLp.toLp 2 c') := rfl
    have hG_val : (Gbar : 𝒢) = kerFunBlockOp 𝒢 x (WithLp.toLp 2 v') := rfl
    have hcost_bar_le : cost₀ (Tbar, Hbar, Gbar) ≤ cost (Q, H, G) := by
      dsimp only [cost₀, cost]; rw [hembed_Tbar, hH_val, hG_val]; exact hred
    have hstar_le_bar : cost₀ (T_star, H_star, G_star) ≤ cost₀ (Tbar, Hbar, Gbar) := by
      by_cases hle : cost₀ (Tbar, Hbar, Gbar) ≤ c₀
      · have hL_nn := hL_nonneg (fun i ↦ modelF φ (embed Tbar) (x i))
          (fun i ↦ gradient (⇑(Hbar : ℋ)) (x i)) (fun i ↦ (Gbar : 𝒢) (x i))
        have hT_hs := ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional Tbar
        have hT_norm_le := Tbar.norm_le_hilbertSchmidtNorm
          (stdOrthonormalBasis ℝ S).toHilbertBasis (hT_hs.hilbertSchmidtEnergy_ne_top _)
        have hT_sq : α * ‖Tbar‖ ^ 2 ≤ c₀ := by
          have h1 : ‖Tbar‖ ^ 2 ≤ (embed Tbar).hilbertSchmidtNorm ^ 2 := by
            rw [hembed_norm]; exact pow_le_pow_left₀ (norm_nonneg _) hT_norm_le 2
          have h2 : α * (embed Tbar).hilbertSchmidtNorm ^ 2 ≤ cost₀ (Tbar, Hbar, Gbar) := by
            dsimp only [cost₀, cost]
            linarith [mul_nonneg hβ.le (sq_nonneg ‖(Hbar : ℋ)‖),
              mul_nonneg hγ.le (sq_nonneg ‖(Gbar : 𝒢)‖)]
          nlinarith [hα]
        have hH_sq : β * ‖Hbar‖ ^ 2 ≤ c₀ := by
          dsimp only [cost₀, cost] at hle; change β * ‖(Hbar : ℋ)‖ ^ 2 ≤ c₀
          linarith [mul_nonneg hα.le (sq_nonneg (embed Tbar).hilbertSchmidtNorm),
            mul_nonneg hγ.le (sq_nonneg ‖(Gbar : 𝒢)‖)]
        have hG_sq : γ * ‖Gbar‖ ^ 2 ≤ c₀ := by
          dsimp only [cost₀, cost] at hle; change γ * ‖(Gbar : 𝒢)‖ ^ 2 ≤ c₀
          linarith [mul_nonneg hα.le (sq_nonneg (embed Tbar).hilbertSchmidtNorm),
            mul_nonneg hβ.le (sq_nonneg ‖(Hbar : ℋ)‖)]
        exact hstar_min ⟨⟨hTbar_mem, by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hα).mpr hT_sq)⟩,
          by rw [Metric.mem_closedBall, dist_zero_right]
             exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hβ).mpr hH_sq),
          by rw [Metric.mem_closedBall, dist_zero_right]
             exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hγ).mpr hG_sq)⟩
      · exact (hstar_min h0_mem).trans (lt_of_not_ge hle).le
    exact hstar_le_bar.trans hcost_bar_le
  obtain ⟨Mop, hMop_eq, hMop_nn⟩ :=
    ContinuousLinearMap.exists_projOp_eq_featureBlockOp φb (embed T_star)
  rw [hproj_embed T_star, hΦ_eq] at hMop_eq
  let M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Mop
  have hM_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) M = Mop :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply Mop
  have hQ_eq : embed T_star =
      phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint := by
    rw [hMop_eq, hM_clm]
  have hM_nn : IsNonnegMat M := by
    rw [isNonnegMat_iff_toEuclideanCLM_isNonnegOp, hM_clm]
    exact hMop_nn (hembed_nn T_star hstar_mem.1.1)
  obtain ⟨c, hc⟩ :=
    (mem_derivSampleSubspace_iff_exists_derivBlockOp ℋ hk x (H_star : ℋ)).mp H_star.2
  obtain ⟨v_fun, hv_fun⟩ := RKHS.mem_vecSampleSubspace_iff.mp G_star.2
  obtain ⟨v, hv⟩ := (exists_sum_kerFun_iff_exists_kerFunBlockOp 𝒢 x (G_star : 𝒢)).mp
    ⟨v_fun, hv_fun⟩
  exact ⟨embed T_star, (H_star : ℋ), (G_star : 𝒢), M, c, v,
    hembed_hs T_star, hembed_nn T_star hstar_mem.1.1, hmin_all, hQ_eq, hM_nn, hc, hv⟩

/-- **Main Representer Theorem (`thm:representer_main`)**: the regularized problem admits a global
minimizer `(Q, H, G)` where `Q` factors through `phiBlockOp φ x` with a nonnegative block matrix
`M` (matching the double-sum operator expansion), `H = derivBlockOp ℋ x (toLp 2 c)`,
`G = kerFunBlockOp 𝒢 x (toLp 2 v)`, and `modelF φ Q` admits its kernel expansion. -/
theorem thm_representer_main {N n : ℕ} {W ℋ : Type*} (𝒢 : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ (Q : W →L[ℝ] W) (H : ℋ) (G : 𝒢)
      (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      Q.IsHilbertSchmidt ∧ Q.IsNonnegOp ∧
      IsMinOn (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦ regCost φ x xDot u α β γ t.1 t.2.1 t.2.2)
        ({Q : W →L[ℝ] W | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ Set.univ ×ˢ Set.univ)
        (Q, H, G) ∧
      Q = phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint ∧
      Q = (∑ i : Fin N, ∑ j : Fin N,
        φ (x i) ∘L Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.of fun a b : Fin n ↦ M (i, a) (j, b)) ∘L (φ (x j)).adjoint) ∧
      IsNonnegMat M ∧
      H = derivBlockOp ℋ x (WithLp.toLp 2 c) ∧
      G = kerFunBlockOp 𝒢 x (WithLp.toLp 2 v) ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        modelF φ Q y =
          ∑ i : Fin N, ∑ j : Fin N,
            featureKer φ y (x i) * Matrix.of (fun a b : Fin n ↦ M (i, a) (j, b)) *
              (featureKer φ y (x j))ᵀ) := by
  let L : (Fin N → Matrix (Fin n) (Fin n) ℝ) →
      (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun Fp Hp Gp ↦ ∑ i : Fin N, ‖xDot i + Matrix.toEuclideanLin (Fp i) (Hp i) - u i • Gp i‖ ^ 2
  obtain ⟨Q, H, G, M, c, v, hQ_hs, hQ_nn, hmin, hQ_eq, hM_nn, hH_eq, hG_eq⟩ :=
    exists_representer_min_aux 𝒢 hk φ x L (continuous_dataMisfitLoss xDot u)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hα hβ hγ
  have hcost_eq : (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦ regCost φ x xDot u α β γ t.1 t.2.1 t.2.2) =
      fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦
        L (fun i ↦ modelF φ t.1 (x i)) (fun i ↦ gradient (⇑t.2.1) (x i)) (fun i ↦ t.2.2 (x i)) +
          α * t.1.hilbertSchmidtNorm ^ 2 + β * ‖t.2.1‖ ^ 2 + γ * ‖t.2.2‖ ^ 2 := by
    ext t; rw [regCost_def, dataMisfit_def]
  rw [← hcost_eq] at hmin
  refine ⟨Q, H, G, M, c, v, hQ_hs, hQ_nn, hmin, hQ_eq, ?_, hM_nn, hH_eq, hG_eq, fun y ↦ ?_⟩
  · rw [hQ_eq, phiBlockOp_comp_toEuclideanCLM_eq_sum]
  · rw [hQ_eq, modelF_phiBlockOp_eq]

/-- Equivalence between `regCost` at factored representers `(Q, H, G)` and `finCost` at
`(M, c, v)`. -/
theorem regCost_eq_finCost {N n : ℕ} {W ℋ : Type*} (𝒢 : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (α β γ : ℝ) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    regCost φ x xDot u α β γ
        (phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint)
        (derivBlockOp ℋ x (WithLp.toLp 2 c))
        (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)) =
      finCost xDot u (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) α β γ M c v := by
  let Q := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint
  let H := derivBlockOp ℋ x (WithLp.toLp 2 c)
  let G := kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)
  have hmisfit : dataMisfit x xDot u (modelF φ Q) (⇑H) (⇑G) =
      finMisfit xDot u (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) M c v := by
    rw [dataMisfit_def, finMisfit_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let r : EuclideanSpace ℝ (Fin n) :=
      xDot i + Matrix.toEuclideanLin (modelF φ Q (x i)) (gradient (⇑H) (x i)) - u i • G (x i)
    have hr : r.ofLp =
        lmiResidual (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) xDot u i M c v := by
      rw [lmiResidual_def]
      ext a
      simp only [r, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      rw [representer_F_eval φ x M i, representer_H_eval hk x c i, representer_G_eval x v i]
      rfl
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hr]
  rw [regCost_def, finCost_def, hmisfit, lem_representer_F_norm, lem_representer_H_norm,
    representer_G_norm_sq]

private lemma cor_representer_aux {N n : ℕ} {W ℋ : Type*} (𝒢 : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    (L : (Fin N → Matrix (Fin n) (Fin n) ℝ) →
      (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ)
    (regObj : (W →L[ℝ] W) → ℋ → 𝒢 → ℝ)
    (finObj : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ →
      (Fin N × Fin n → ℝ) → (Fin N × Fin n → ℝ) → ℝ)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hreg_eq : ∀ Q H G, regObj Q H G =
      L (fun i ↦ modelF φ Q (x i)) (fun i ↦ gradient (⇑H) (x i)) (fun i ↦ G (x i)) +
        α * Q.hilbertSchmidtNorm ^ 2 + β * ‖H‖ ^ 2 + γ * ‖G‖ ^ 2)
    (hfin_eq : ∀ M c v, regObj
        (phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint)
        (derivBlockOp ℋ x (WithLp.toLp 2 c)) (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)) =
      finObj M c v)
    (hex : ∃ (Q : W →L[ℝ] W) (H : ℋ) (G : 𝒢)
      (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      IsMinOn (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦ regObj t.1 t.2.1 t.2.2)
        ({Q | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ Set.univ ×ˢ Set.univ) (Q, H, G) ∧
      Q = phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint ∧
      IsNonnegMat M ∧ H = derivBlockOp ℋ x (WithLp.toLp 2 c) ∧
      G = kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)) :
    (∃ (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      IsNonnegMat M ∧
      IsMinOn (fun p : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
          (Fin N × Fin n → ℝ) × (Fin N × Fin n → ℝ) ↦ finObj p.1 p.2.1 p.2.2)
        ({M | IsNonnegMat M} ×ˢ Set.univ ×ˢ Set.univ) (M, c, v)) ∧
    (∀ (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      IsNonnegMat M →
      IsMinOn (fun p : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
          (Fin N × Fin n → ℝ) × (Fin N × Fin n → ℝ) ↦ finObj p.1 p.2.1 p.2.2)
        ({M | IsNonnegMat M} ×ˢ Set.univ ×ˢ Set.univ) (M, c, v) →
      let Q := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint
      let H := derivBlockOp ℋ x (WithLp.toLp 2 c)
      let G := kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)
      Q.IsHilbertSchmidt ∧ Q.IsNonnegOp ∧
        IsMinOn (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦ regObj t.1 t.2.1 t.2.2)
          ({Q | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ Set.univ ×ˢ Set.univ) (Q, H, G)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q_opt, H_opt, G_opt, M_opt, c_opt, v_opt, hmin, hQ_eq, hM_nn, hH_eq, hG_eq⟩ := hex
    refine ⟨M_opt, c_opt, v_opt, hM_nn, fun ⟨M, c, v⟩ ⟨hM, _, _⟩ ↦ ?_⟩
    obtain ⟨hQ_hs, hQ_nn⟩ := factored_feasible φ x hM
    have hle := hmin (Set.mk_mem_prod ⟨hQ_hs, hQ_nn⟩ (Set.mk_mem_prod
      (Set.mem_univ (derivBlockOp ℋ x (WithLp.toLp 2 c)))
      (Set.mem_univ (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)))))
    change regObj Q_opt H_opt G_opt ≤ regObj
      (phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint)
      (derivBlockOp ℋ x (WithLp.toLp 2 c)) (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)) at hle
    rw [hQ_eq, hH_eq, hG_eq, hfin_eq] at hle; rwa [hfin_eq] at hle
  · intro M c v hM hmin
    obtain ⟨hQ_hs, hQ_nn⟩ := factored_feasible φ x hM
    refine ⟨hQ_hs, hQ_nn, fun ⟨Q', H', G'⟩ ⟨⟨hQ'_hs, hQ'_nn⟩, _, _⟩ ↦ ?_⟩
    obtain ⟨M', c', v', hM'_nn, hred⟩ :=
      exists_fin_reduction_of_feasible 𝒢 hk φ x L hα hβ hγ hQ'_hs hQ'_nn H' G'
    have hfin := hmin (Set.mk_mem_prod hM'_nn (Set.mk_mem_prod (Set.mem_univ c')
      (Set.mem_univ v')))
    change finObj M c v ≤ finObj M' c' v' at hfin
    rw [← hfin_eq, ← hfin_eq] at hfin
    change regObj (phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
        (phiBlockOp φ x).adjoint)
      (derivBlockOp ℋ x (WithLp.toLp 2 c)) (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)) ≤ regObj Q' H' G'
    rw [hreg_eq, hreg_eq] at hfin; rw [hreg_eq, hreg_eq]; dsimp only at hred
    exact hfin.trans hred

/-- **Finite-dimensional reduction (`cor:representer`)**: the finite-dimensional problem admits a
minimizer `(M, c, v)` with `IsNonnegMat M`, and the reconstruction of ANY such minimizer minimizes
the infinite-dimensional problem. -/
theorem cor_representer {N n : ℕ} {W ℋ : Type*} (𝒢 : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (∃ (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      IsNonnegMat M ∧ IsMinOn (fun p : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
          (Fin N × Fin n → ℝ) × (Fin N × Fin n → ℝ) ↦
          finCost xDot u (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) α β γ p.1 p.2.1 p.2.2)
        ({M | IsNonnegMat M} ×ˢ Set.univ ×ˢ Set.univ) (M, c, v)) ∧
    (∀ (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      IsNonnegMat M → IsMinOn (fun p : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
          (Fin N × Fin n → ℝ) × (Fin N × Fin n → ℝ) ↦
          finCost xDot u (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) α β γ p.1 p.2.1 p.2.2)
        ({M | IsNonnegMat M} ×ˢ Set.univ ×ˢ Set.univ) (M, c, v) →
      let Q := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint
      let H := derivBlockOp ℋ x (WithLp.toLp 2 c)
      let G := kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)
      Q.IsHilbertSchmidt ∧ Q.IsNonnegOp ∧
        IsMinOn (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦ regCost φ x xDot u α β γ t.1 t.2.1 t.2.2)
          ({Q | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ Set.univ ×ˢ Set.univ) (Q, H, G)) := by
  let L : (Fin N → Matrix (Fin n) (Fin n) ℝ) →
      (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun Fp Hp Gp ↦ ∑ i : Fin N, ‖xDot i + Matrix.toEuclideanLin (Fp i) (Hp i) - u i • Gp i‖ ^ 2
  obtain ⟨Q_opt, H_opt, G_opt, M_opt, c_opt, v_opt, _, _, hmin, hQ_eq, _, hM_nn, hH_eq, hG_eq,
      _⟩ := thm_representer_main 𝒢 hk φ x xDot u hα hβ hγ
  exact cor_representer_aux 𝒢 hk φ x L (regCost φ x xDot u α β γ)
    (finCost xDot u (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) α β γ) hα.le hβ.le hγ.le
    (fun Q H G ↦ by rw [regCost_def, dataMisfit_def])
    (regCost_eq_finCost 𝒢 hk φ x xDot u α β γ)
    ⟨Q_opt, H_opt, G_opt, M_opt, c_opt, v_opt, hmin, hQ_eq, hM_nn, hH_eq, hG_eq⟩

/-- **Output-augmented representer theorem (`rem:output_data`)**: adding the output misfit
`∑ i, (y_i - ⟪G(x_i), ∇H(x_i)⟫)^2` preserves the representer structure of
`thm:representer_main`. -/
theorem thm_representer_main_out {N n : ℕ} {W ℋ : Type*} (𝒢 : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u yOut : Fin N → ℝ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ (Q : W →L[ℝ] W) (H : ℋ) (G : 𝒢)
      (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      Q.IsHilbertSchmidt ∧ Q.IsNonnegOp ∧
      IsMinOn
        (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦ regCostOut φ x xDot u yOut α β γ t.1 t.2.1 t.2.2)
        ({Q | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ Set.univ ×ˢ Set.univ) (Q, H, G) ∧
      Q = phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint ∧
      IsNonnegMat M ∧
      H = derivBlockOp ℋ x (WithLp.toLp 2 c) ∧
      G = kerFunBlockOp 𝒢 x (WithLp.toLp 2 v) ∧
      (∀ z : EuclideanSpace ℝ (Fin n),
        modelF φ Q z =
          ∑ i : Fin N, ∑ j : Fin N,
            featureKer φ z (x i) * Matrix.of (fun a b : Fin n ↦ M (i, a) (j, b)) *
              (featureKer φ z (x j))ᵀ) := by
  let L : (Fin N → Matrix (Fin n) (Fin n) ℝ) →
      (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun Fp Hp Gp ↦
      (∑ i : Fin N, ‖xDot i + Matrix.toEuclideanLin (Fp i) (Hp i) - u i • Gp i‖ ^ 2) +
        ∑ i : Fin N, (yOut i - ⟪Gp i, Hp i⟫_ℝ) ^ 2
  have hL_cont : Continuous (fun p : (Fin N → Matrix (Fin n) (Fin n) ℝ) ×
      (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
        L p.1 p.2.1 p.2.2) := by
    refine (continuous_dataMisfitLoss xDot u).add (continuous_finsetSum _ fun i _ ↦ ?_)
    exact (continuous_const.sub (((continuous_apply i).comp
      (continuous_snd.comp continuous_snd)).inner
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).pow 2
  have hL_nonneg : ∀ Fp Hp Gp, 0 ≤ L Fp Hp Gp := fun _ _ _ ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨Q, H, G, M, c, v, hQ_hs, hQ_nn, hmin, hQ_eq, hM_nn, hH_eq, hG_eq⟩ :=
    exists_representer_min_aux 𝒢 hk φ x L hL_cont hL_nonneg hα hβ hγ
  have hcost_eq :
      (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦ regCostOut φ x xDot u yOut α β γ t.1 t.2.1 t.2.2) =
        fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦
          L (fun i ↦ modelF φ t.1 (x i)) (fun i ↦ gradient (⇑t.2.1) (x i))
              (fun i ↦ t.2.2 (x i)) +
            α * t.1.hilbertSchmidtNorm ^ 2 + β * ‖t.2.1‖ ^ 2 + γ * ‖t.2.2‖ ^ 2 := by
    ext t; rw [regCostOut_def, dataMisfitOut_def, dataMisfit_def]
  rw [← hcost_eq] at hmin
  exact ⟨Q, H, G, M, c, v, hQ_hs, hQ_nn, hmin, hQ_eq, hM_nn, hH_eq, hG_eq, fun z ↦ by
    rw [hQ_eq, modelF_phiBlockOp_eq]⟩

/-- Equivalence between `regCostOut` at factored representers `(Q, H, G)` and `finCostOut` at
`(M, c, v)` (`rem:output_data`). -/
theorem regCostOut_eq_finCostOut {N n : ℕ} {W ℋ : Type*} (𝒢 : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u yOut : Fin N → ℝ)
    (α β γ : ℝ) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    regCostOut φ x xDot u yOut α β γ
        (phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint)
        (derivBlockOp ℋ x (WithLp.toLp 2 c))
        (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)) =
      finCostOut xDot u yOut (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) α β γ M c v := by
  let H := derivBlockOp ℋ x (WithLp.toLp 2 c)
  let G := kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)
  have hbase := regCost_eq_finCost 𝒢 hk φ x xDot u α β γ M c v
  rw [regCostOut_def, dataMisfitOut_def, finCostOut_def]
  rw [regCost_def] at hbase
  have hout :
      (∑ i : Fin N, (yOut i - ⟪G (x i), gradient (⇑H) (x i)⟫_ℝ) ^ 2) =
        ∑ i : Fin N, (yOut i - v ⬝ᵥ ((blockRow (gramG 𝒢 x) i)ᵀ *ᵥ
          (blockRow (gramH ℋ x) i *ᵥ c))) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hin : ⟪G (x i), gradient (⇑H) (x i)⟫_ℝ =
        v ⬝ᵥ ((blockRow (gramG 𝒢 x) i)ᵀ *ᵥ (blockRow (gramH ℋ x) i *ᵥ c)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, representer_G_eval x v i,
        representer_H_eval hk x c i]
      symm
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact dotProduct_comm _ _
    rw [hin]
  linarith

/-- **Output-augmented finite-dimensional reduction (`rem:output_data`)**: bidirectional
equivalence between minimizing `regCostOut` and minimizing `finCostOut`. -/
theorem cor_representer_out {N n : ℕ} {W ℋ : Type*} (𝒢 : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u yOut : Fin N → ℝ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (∃ (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      IsNonnegMat M ∧ IsMinOn (fun p : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
          (Fin N × Fin n → ℝ) × (Fin N × Fin n → ℝ) ↦
          finCostOut xDot u yOut (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) α β γ p.1 p.2.1 p.2.2)
        ({M | IsNonnegMat M} ×ˢ Set.univ ×ˢ Set.univ) (M, c, v)) ∧
    (∀ (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ),
      IsNonnegMat M → IsMinOn (fun p : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
          (Fin N × Fin n → ℝ) × (Fin N × Fin n → ℝ) ↦
          finCostOut xDot u yOut (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) α β γ p.1 p.2.1 p.2.2)
        ({M | IsNonnegMat M} ×ˢ Set.univ ×ˢ Set.univ) (M, c, v) →
      let Q := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint
      let H := derivBlockOp ℋ x (WithLp.toLp 2 c)
      let G := kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)
      Q.IsHilbertSchmidt ∧ Q.IsNonnegOp ∧
        IsMinOn
          (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦ regCostOut φ x xDot u yOut α β γ t.1 t.2.1 t.2.2)
          ({Q | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ Set.univ ×ˢ Set.univ) (Q, H, G)) := by
  let L : (Fin N → Matrix (Fin n) (Fin n) ℝ) →
      (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun Fp Hp Gp ↦
      (∑ i : Fin N, ‖xDot i + Matrix.toEuclideanLin (Fp i) (Hp i) - u i • Gp i‖ ^ 2) +
        ∑ i : Fin N, (yOut i - ⟪Gp i, Hp i⟫_ℝ) ^ 2
  obtain ⟨Q_opt, H_opt, G_opt, M_opt, c_opt, v_opt, _, _, hmin, hQ_eq, hM_nn, hH_eq, hG_eq,
      _⟩ := thm_representer_main_out 𝒢 hk φ x xDot u yOut hα hβ hγ
  exact cor_representer_aux 𝒢 hk φ x L (regCostOut φ x xDot u yOut α β γ)
    (finCostOut xDot u yOut (gramF φ x) (gramH ℋ x) (gramG 𝒢 x) α β γ) hα.le hβ.le hγ.le
    (fun Q H G ↦ by rw [regCostOut_def, dataMisfitOut_def, dataMisfit_def])
    (regCostOut_eq_finCostOut 𝒢 hk φ x xDot u yOut α β γ)
    ⟨Q_opt, H_opt, G_opt, M_opt, c_opt, v_opt, hmin, hQ_eq, hM_nn, hH_eq, hG_eq⟩

end RepresenterMain

/-! ### 3. Passivity Remark, Erratum 4 Disproof, Repair, and Gaussian Kernel Bounds (§4) -/

section PassivityAndGaussian

private def expSumKernel (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (x.ofLp 0 + y.ofLp 0)

private lemma isPsdKernel_expSumKernel : RKHS.IsPsdKernel expSumKernel := by
  rw [RKHS.isPsdKernel_iff]
  refine ⟨fun x y ↦ by simp [expSumKernel, add_comm], fun T z ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, expSumKernel, add_comm], fun c ↦ ?_⟩
  have hsum : star c ⬝ᵥ RKHS.gramMatrix expSumKernel z *ᵥ c =
      (∑ i : Fin T, c i * Real.exp ((z i).ofLp 0)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, RKHS.gramMatrix_apply,
      expSumKernel, Real.exp_add, Finset.mul_sum, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hsum ▸ sq_nonneg _

private lemma expSum_hk (hFact : Fact (RKHS.toOpKernel expSumKernel).PosSemidef) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      RKHS.kernel (RKHS.OfKernel (RKHS.toOpKernel expSumKernel)) p.1 p.2 1) := by
  let L₁ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let L₂ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (ContinuousLinearMap.snd ℝ _ _)
  rw [show (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      RKHS.kernel (RKHS.OfKernel (RKHS.toOpKernel expSumKernel)) p.1 p.2 1) =
      fun p ↦ Real.exp ((L₁ + L₂) p) from funext fun p ↦ by
    simp [RKHS.OfKernel.kernel_ofKernel, RKHS.toOpKernel_apply, expSumKernel, L₁, L₂]]
  exact Real.contDiff_exp.comp (L₁ + L₂).contDiff

private lemma dirDerivKer_expSumKernel
    (hFact : Fact (RKHS.toOpKernel expSumKernel).PosSemidef)
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      RKHS.kernel (RKHS.OfKernel (RKHS.toOpKernel expSumKernel)) p.1 p.2 1))
    (y z : EuclideanSpace ℝ (Fin 1)) :
    RKHS.dirDerivKer (RKHS.OfKernel (RKHS.toOpKernel expSumKernel)) y
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) z =
      Real.exp (z.ofLp 0 + y.ofLp 0) := by
  rw [RKHS.dirDerivKer_apply _ hk y (EuclideanSpace.basisFun (Fin 1) ℝ 0) z]
  let L₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦
      RKHS.kernel (RKHS.OfKernel (RKHS.toOpKernel expSumKernel)) z w 1) =
      fun w ↦ Real.exp (z.ofLp 0 + L₀ w) := funext fun w ↦ by
    simp [RKHS.OfKernel.kernel_ofKernel, RKHS.toOpKernel_apply, expSumKernel, L₀]
  have hder : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦
      RKHS.kernel (RKHS.OfKernel (RKHS.toOpKernel expSumKernel)) z w 1)
      ((Real.exp (z.ofLp 0 + L₀ y)) • L₀) y := by
    rw [heq]
    exact (Real.hasDerivAt_exp (z.ofLp 0 + L₀ y)).comp_hasFDerivAt y
      (L₀.hasFDerivAt.const_add (z.ofLp 0))
  rw [hder.fderiv]; simp [L₀, EuclideanSpace.basisFun_apply]

private lemma expSum_dirDerivKer_norm_sq
    (hFact : Fact (RKHS.toOpKernel expSumKernel).PosSemidef)
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      RKHS.kernel (RKHS.OfKernel (RKHS.toOpKernel expSumKernel)) p.1 p.2 1)) :
    ‖RKHS.dirDerivKer (RKHS.OfKernel (RKHS.toOpKernel expSumKernel)) 0
        (EuclideanSpace.basisFun (Fin 1) ℝ 0)‖ ^ 2 = 1 := by
  let W := EuclideanSpace ℝ (Fin 1)
  let ℋ := RKHS.OfKernel (RKHS.toOpKernel expSumKernel)
  let e₀ : W := EuclideanSpace.basisFun (Fin 1) ℝ 0
  rw [← real_inner_self_eq_norm_sq, RKHS.inner_dirDerivKer ℋ hk]
  have h1 : (fun a : W ↦ fderiv ℝ (fun b ↦ RKHS.kernel ℋ a b 1) 0 e₀) =
      fun a : W ↦ Real.exp (a.ofLp 0) := funext fun a ↦ by
    dsimp only [ℋ, e₀]
    rw [← RKHS.dirDerivKer_apply _ hk 0 _ a, dirDerivKer_expSumKernel hFact hk 0 a]; simp
  let L₀ : W →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hder : HasFDerivAt (fun a : W ↦ Real.exp (L₀ a)) ((Real.exp (L₀ 0)) • L₀) 0 :=
    (Real.hasDerivAt_exp (L₀ 0)).comp_hasFDerivAt 0 L₀.hasFDerivAt
  rw [h1, show (fun a : W ↦ Real.exp (a.ofLp 0)) = fun a ↦ Real.exp (L₀ a) from rfl, hder.fderiv]
  simp [L₀, EuclideanSpace.basisFun_apply]

private lemma not_bddBelow_neg_exp (a : ℝ) (ha : a < 0) :
    ¬ BddBelow (Set.range fun z : EuclideanSpace ℝ (Fin 1) ↦ a * Real.exp (z.ofLp 0)) := by
  rintro ⟨m, hm⟩
  let t : ℝ := max 0 ((-m + 1) / (-a))
  have hle : m ≤ a * Real.exp ((WithLp.toLp 2 (fun _ ↦ t) :
      EuclideanSpace ℝ (Fin 1)).ofLp 0) := hm ⟨_, rfl⟩
  change m ≤ a * Real.exp t at hle
  have hpos_neg_a : 0 < -a := neg_pos.mpr ha
  have h2 : -m + 1 ≤ (-a) * t := (div_le_iff₀' hpos_neg_a).mp (le_max_right _ _)
  have h3 : (-a) * t < (-a) * Real.exp t :=
    mul_lt_mul_of_pos_left (by linarith [Real.add_one_le_exp t]) hpos_neg_a
  linarith

/-- **Standard-Lean-axioms disproof of `rem:passivity` (representer span)**:
having every partial derivative kernel section `dirDerivKer ℋ (x i) e_a` bounded below does
NOT imply `derivBlockOp ℋ x (toLp 2 c)` is bounded below, because coefficients `c` can be
negative. Witnessed on `EuclideanSpace ℝ (Fin 1)` by `k(x, y) = exp (x₀ + y₀)`. -/
theorem disproof_rem_passivity_bddBelow :
    ¬ (∀ (n N : ℕ) [NeZero n] [NeZero N] (ℋ : Type) [NormedAddCommGroup ℋ]
      [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
      [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
      (_ : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        RKHS.kernel ℋ p.1 p.2 1))
      (x : Fin N → EuclideanSpace ℝ (Fin n)),
      (∀ (i : Fin N) (a : Fin n),
        BddBelow (Set.range (⇑(RKHS.dirDerivKer ℋ (x i)
          (EuclideanSpace.basisFun (Fin n) ℝ a))))) →
      ∀ (c : Fin N × Fin n → ℝ),
        BddBelow (Set.range (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c))))) := by
  intro hforall
  have hFact : Fact (RKHS.toOpKernel expSumKernel).PosSemidef :=
    ⟨isPsdKernel_expSumKernel.posSemidef_toOpKernel⟩
  let ℋ := RKHS.OfKernel (RKHS.toOpKernel expSumKernel)
  have hk := expSum_hk hFact
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hbdd : ∀ (i a : Fin 1),
      BddBelow (Set.range (⇑(RKHS.dirDerivKer ℋ (x i)
        (EuclideanSpace.basisFun (Fin 1) ℝ a)))) := by
    intro i a
    rw [Subsingleton.elim i 0, Subsingleton.elim a 0]
    refine ⟨0, fun _ ⟨z, hz⟩ ↦ ?_⟩
    rw [← hz]; dsimp only [x]; rw [dirDerivKer_expSumKernel hFact hk 0 z]
    exact (Real.exp_pos _).le
  have hneg := hforall 1 1 ℋ hk x hbdd (fun _ ↦ (-1 : ℝ))
  have hval (z : EuclideanSpace ℝ (Fin 1)) :
      derivBlockOp ℋ x (WithLp.toLp 2 fun _ ↦ (-1 : ℝ)) z = (-1 : ℝ) * Real.exp (z.ofLp 0) := by
    rw [derivBlockOp_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one,
      ← RKHS.eval_apply, map_smul, smul_eq_mul, RKHS.eval_apply,
      dirDerivKer_expSumKernel hFact hk]
    simp [x]
  have hrange : Set.range (⇑(derivBlockOp ℋ x (WithLp.toLp 2 fun _ ↦ (-1 : ℝ)))) =
      Set.range fun z : EuclideanSpace ℝ (Fin 1) ↦ (-1 : ℝ) * Real.exp (z.ofLp 0) := by
    ext r; simp only [Set.mem_range, hval]
  rw [hrange] at hneg
  exact not_bddBelow_neg_exp (-1) (by norm_num) hneg

/-- **Standard-Lean-axioms disproof of `rem:passivity` (optimization minimizer)**:
even for a global minimizer `(Q_opt, H_opt, G_opt)` of the regularized problem, having every
partial derivative kernel section bounded below does NOT ensure `H_opt` is bounded below. -/
theorem disproof_rem_passivity_minimizer_bddBelow :
    ¬ (∀ (n N : ℕ) [NeZero n] [NeZero N] (W ℋ 𝒢 : Type)
      [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
      [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
      (_ : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        RKHS.kernel ℋ p.1 p.2 1))
      [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
      [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))]
      (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
      (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
      {α β γ : ℝ}, 0 < α → 0 < β → 0 < γ →
      (∀ (z : EuclideanSpace ℝ (Fin n)) (a : Fin n),
        BddBelow (Set.range (⇑(RKHS.dirDerivKer ℋ z
          (EuclideanSpace.basisFun (Fin n) ℝ a))))) →
      ∀ (Q : W →L[ℝ] W) (H : ℋ) (G : 𝒢),
        Q.IsHilbertSchmidt → Q.IsNonnegOp →
        IsMinOn (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦ regCost φ x xDot u α β γ t.1 t.2.1 t.2.2)
          ({Q | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ Set.univ ×ˢ Set.univ) (Q, H, G) →
        BddBelow (Set.range (⇑H))) := by
  intro hforall
  have hFact : Fact (RKHS.toOpKernel expSumKernel).PosSemidef :=
    ⟨isPsdKernel_expSumKernel.posSemidef_toOpKernel⟩
  let W := EuclideanSpace ℝ (Fin 1)
  let ℋ := RKHS.OfKernel (RKHS.toOpKernel expSumKernel)
  let kG : Matrix W W (W →L[ℝ] W) := Matrix.of fun _ _ ↦ ContinuousLinearMap.id ℝ W
  have hFactG : Fact kG.PosSemidef := ⟨RKHS.posSemidef_of_adjoint_comp
    (fun _ : W ↦ ContinuousLinearMap.id ℝ W) fun _ _ ↦ by
      simp [kG, ContinuousLinearMap.adjoint_id]⟩
  let 𝒢 := RKHS.OfKernel kG
  have hk := expSum_hk hFact
  let φ : W → W →L[ℝ] W := fun _ ↦ ContinuousLinearMap.id ℝ W
  let e₀ : W := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let x : Fin 1 → W := fun _ ↦ 0
  let xDot : Fin 1 → W := fun _ ↦ e₀
  let u : Fin 1 → ℝ := fun _ ↦ 0
  have hbdd : ∀ (z : W) (a : Fin 1),
      BddBelow (Set.range (⇑(RKHS.dirDerivKer ℋ z (EuclideanSpace.basisFun (Fin 1) ℝ a)))) := by
    intro z a
    rw [Subsingleton.elim a 0]
    exact ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ by
      rw [dirDerivKer_expSumKernel hFact hk z w]; exact (Real.exp_pos _).le⟩
  obtain ⟨Q_opt, H_opt, G_opt, _, c_opt, _, hQ_hs, hQ_nn, hmin, _, _, _, hH_eq, _, _⟩ :=
    thm_representer_main 𝒢 hk φ x xDot u (α := (1 / 4 : ℝ)) (β := (1 / 4 : ℝ)) (γ := (1 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  have hH_bdd := hforall 1 1 W ℋ 𝒢 hk φ x xDot u
    (by norm_num) (by norm_num) (by norm_num) hbdd Q_opt H_opt G_opt hQ_hs hQ_nn hmin
  let Q₀ : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
  let H₀ : ℋ := - RKHS.dirDerivKer ℋ 0 e₀
  have hQ₀_hs : Q₀.IsHilbertSchmidt :=
    ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional Q₀
  have hQ₀_nn : Q₀.IsNonnegOp :=
    (ContinuousLinearMap.isNonnegOp_iff Q₀).mpr fun _ ↦ real_inner_self_nonneg
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0
  have hQ₀_norm : Q₀.hilbertSchmidtNorm ^ 2 = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toHilbertBasis
    rw [← hQ₀_hs.tsum_norm_sq_apply b, tsum_fintype, Fin.sum_univ_one]
    dsimp only [Q₀]; rw [ContinuousLinearMap.id_apply, b.orthonormal.1 0, one_pow]
  have hdir_norm : ‖RKHS.dirDerivKer ℋ 0 e₀‖ ^ 2 = 1 := expSum_dirDerivKer_norm_sq hFact hk
  have hH₀_norm : ‖H₀‖ ^ 2 = 1 := by simpa [H₀, norm_neg] using hdir_norm
  have hgrad_H₀ : gradient (⇑H₀) 0 = -e₀ := by
    ext a
    rw [Subsingleton.elim a 0, gradient_rkhs_apply hk H₀ 0 0]
    dsimp only [H₀]; rw [inner_neg_left]
    change -⟪RKHS.dirDerivKer ℋ 0 e₀, RKHS.dirDerivKer ℋ 0 e₀⟫_ℝ = (-e₀).ofLp 0
    rw [real_inner_self_eq_norm_sq, hdir_norm, WithLp.ofLp_neg]
    simp [e₀, EuclideanSpace.basisFun_apply]
  have hF₀ : modelF φ Q₀ 0 = 1 := by
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, modelF_apply]
    change ⟪Q₀ e₀, e₀⟫_ℝ = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, he₀_norm]; simp
  have hcost_0 : regCost φ x xDot u (1 / 4) (1 / 4) 1 Q₀ H₀ (0 : 𝒢) = 1 / 2 := by
    rw [regCost_def, dataMisfit_def, Fin.sum_univ_one]
    have hterm : xDot 0 + Matrix.toEuclideanLin (modelF φ Q₀ (x 0)) (gradient (⇑H₀) (x 0)) -
        u 0 • (0 : 𝒢) (x 0) = 0 := by
      dsimp only [x, xDot, u]; rw [hF₀, hgrad_H₀]; simp
    rw [hterm]; simp [hQ₀_norm, hH₀_norm]; norm_num
  have hcost_star_lt : regCost φ x xDot u (1 / 4) (1 / 4) 1 Q_opt H_opt G_opt < 1 := by
    have hle := hmin (Set.mk_mem_prod ⟨hQ₀_hs, hQ₀_nn⟩ (Set.mk_mem_prod (Set.mem_univ H₀)
      (Set.mem_univ (0 : 𝒢))))
    change regCost φ x xDot u (1 / 4) (1 / 4) 1 Q_opt H_opt G_opt ≤
      regCost φ x xDot u (1 / 4) (1 / 4) 1 Q₀ H₀ (0 : 𝒢) at hle
    linarith
  have hmisfit_lt :
      ‖xDot 0 + Matrix.toEuclideanLin (modelF φ Q_opt (x 0)) (gradient (⇑H_opt) (x 0)) -
          u 0 • G_opt (x 0)‖ ^ 2 < 1 := by
    rw [regCost_def, dataMisfit_def, Fin.sum_univ_one] at hcost_star_lt
    linarith [show 0 ≤ (1 / 4 : ℝ) * Q_opt.hilbertSchmidtNorm ^ 2 by positivity,
      show 0 ≤ (1 / 4 : ℝ) * ‖H_opt‖ ^ 2 by positivity,
      show 0 ≤ (1 : ℝ) * ‖G_opt‖ ^ 2 by positivity]
  let F00 : ℝ := modelF φ Q_opt 0 0 0
  let c0 : ℝ := c_opt (0, 0)
  have hF00_nn : 0 ≤ F00 := by
    have hmat := (isNonnegMat_iff _).mp (modelF_isNonnegMat φ hQ_nn 0) (fun _ ↦ 1)
    simpa [F00, dotProduct, Matrix.mulVec, Fin.sum_univ_one] using hmat
  have hgrad_star : (gradient (⇑H_opt) 0).ofLp 0 = c0 := by
    rw [hH_eq, representer_H_eval hk x c_opt 0]
    simp only [Matrix.mulVec, dotProduct, blockRow_apply, gramH_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, x, c0]
    change ⟪RKHS.dirDerivKer ℋ 0 e₀, RKHS.dirDerivKer ℋ 0 e₀⟫_ℝ * c_opt (0, 0) = c_opt (0, 0)
    rw [real_inner_self_eq_norm_sq, hdir_norm, one_mul]
  have hc0_neg : c0 < 0 := by
    by_contra hc0_nn
    have hc0_ge : 0 ≤ c0 := not_lt.mp hc0_nn
    have hres : (xDot 0 + Matrix.toEuclideanLin (modelF φ Q_opt (x 0))
        (gradient (⇑H_opt) (x 0)) - u 0 • G_opt (x 0)).ofLp 0 = 1 + F00 * c0 := by
      dsimp only [x, xDot, u]; rw [zero_smul, sub_zero]
      change e₀.ofLp 0 +
        (Matrix.toEuclideanLin (modelF φ Q_opt 0) (gradient (⇑H_opt) 0)).ofLp 0 = 1 + F00 * c0
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one, Fin.isValue, hgrad_star]
      simp [e₀, EuclideanSpace.basisFun_apply, F00]
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      (hres ▸ PiLp.norm_apply_le _ 0 : |1 + F00 * c0| ≤ _) 2
    rw [sq_abs] at hsq
    linarith [show 1 ≤ (1 + F00 * c0) ^ 2 by nlinarith [mul_nonneg hF00_nn hc0_ge]]
  have hval (z : W) : H_opt z = c0 * Real.exp (z.ofLp 0) := by
    rw [hH_eq, derivBlockOp_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one,
      ← RKHS.eval_apply, map_smul, smul_eq_mul, RKHS.eval_apply,
      dirDerivKer_expSumKernel hFact hk]
    simp [x, c0]
  have hrange : Set.range (⇑H_opt) = Set.range fun z : W ↦ c0 * Real.exp (z.ofLp 0) := by
    ext r; simp only [Set.mem_range]; simp_rw [hval]; rfl
  rw [hrange] at hH_bdd
  exact not_bddBelow_neg_exp c0 hc0_neg hH_bdd

/-- **Repaired passivity sufficiency (`rem:passivity`)**: if every partial derivative kernel
section `dirDerivKer ℋ (x i) e_a` is bounded on `ℝⁿ` (both above and below), then every finite
representer `H = derivBlockOp ℋ x (toLp 2 c)` is bounded both below and above on `ℝⁿ`. -/
theorem bddBelow_derivBlockOp_of_bdd {N n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    (hbdd : ∀ (i : Fin N) (a : Fin n), ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n),
      |RKHS.dirDerivKer ℋ (x i) (EuclideanSpace.basisFun (Fin n) ℝ a) y| ≤ C)
    (c : Fin N × Fin n → ℝ) :
    let H := derivBlockOp ℋ x (WithLp.toLp 2 c)
    BddBelow (Set.range (⇑H)) ∧ BddAbove (Set.range (⇑H)) ∧
      ∃ M : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |H y| ≤ M := by
  classical
  choose C hC using hbdd
  let M : ℝ := ∑ ia : Fin N × Fin n, |c ia| * C ia.1 ia.2
  have hM : ∀ y : EuclideanSpace ℝ (Fin n), |derivBlockOp ℋ x (WithLp.toLp 2 c) y| ≤ M := by
    intro y
    rw [derivBlockOp_apply]
    have heval : (∑ ia : Fin N × Fin n, (WithLp.toLp 2 c) ia •
        RKHS.dirDerivKer ℋ (x ia.1) (EuclideanSpace.basisFun (Fin n) ℝ ia.2)) y =
        ∑ ia : Fin N × Fin n, c ia *
          RKHS.dirDerivKer ℋ (x ia.1) (EuclideanSpace.basisFun (Fin n) ℝ ia.2) y := by
      rw [← RKHS.eval_apply, map_sum]
      exact Finset.sum_congr rfl fun ia _ ↦ by rw [map_smul, smul_eq_mul, RKHS.eval_apply]
    rw [heval]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ia _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC ia.1 ia.2 y) (abs_nonneg _)
  exact ⟨⟨-M, fun _ ⟨y, hy⟩ ↦ hy ▸ (abs_le.mp (hM y)).1⟩,
    ⟨M, fun _ ⟨y, hy⟩ ↦ hy ▸ (abs_le.mp (hM y)).2⟩, M, hM⟩

/-- **Passivity of bounded-below identified systems (`rem:passivity`)**: when the partial
derivative kernel sections are bounded, the shifted storage `S(z) = H(z) - inf H` is nonnegative
everywhere and satisfies the dissipation inequality on every trajectory. -/
theorem passive_of_bddBelow_derivBlockOp {N n m : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (xData : Fin N → EuclideanSpace ℝ (Fin n))
    (hbdd : ∀ (i : Fin N) (a : Fin n), ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n),
      |RKHS.dirDerivKer ℋ (xData i) (EuclideanSpace.basisFun (Fin n) ℝ a) y| ≤ C)
    (c : Fin N × Fin n → ℝ)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ z, IsNonnegMat (F z))
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) :
    let H : ℋ := derivBlockOp ℋ xData (WithLp.toLp 2 c)
    let S : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ H z - sInf (Set.range (⇑H))
    (∀ z, 0 ≤ S z) ∧
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m))
        {t₀ t₁ : ℝ}, t₀ ≤ t₁ →
        (∀ t ∈ Set.Icc t₀ t₁,
          HasDerivAt x (phReformulatedVectorField F (⇑H) G (x t) (u t)) t) →
        IntervalIntegrable
          (fun t ↦ ⟪gradient (⇑H) (x t), phReformulatedVectorField F (⇑H) G (x t) (u t)⟫_ℝ)
          MeasureTheory.volume t₀ t₁ →
        IntervalIntegrable (fun t ↦ ⟪phOutput G (⇑H) (x t), u t⟫_ℝ)
          MeasureTheory.volume t₀ t₁ →
        S (x t₁) - S (x t₀) ≤ ∫ t in t₀..t₁, ⟪phOutput G (⇑H) (x t), u t⟫_ℝ := by
  intro H S
  obtain ⟨hH_bddBelow, _, _⟩ := bddBelow_derivBlockOp_of_bdd xData hbdd c
  have hsys : IsReformulatedPHSystem F (⇑H) := by
    rw [isReformulatedPHSystem_def]; exact ⟨hF, RKHS.contDiff_one_rkhs hk H⟩
  refine ⟨fun z ↦ sub_nonneg.mpr (csInf_le hH_bddBelow (Set.mem_range_self z)),
    fun x u t₀ t₁ ht hx hdH_int hsup_int ↦ ?_⟩
  have hbal := energy_balance_interval hsys ht hx hdH_int hsup_int
  dsimp only [S]; linarith

/-- **Gaussian kernel smoothness and explicit partial derivative bound (`rem:passivity`)**:
for the Gaussian kernel `k(x, y) = exp (-‖x - y‖² / (2σ²))` (`gaussianKernel (√2 * σ)`) with
`σ ≠ 0`, `RKHS.dirDerivKer ℋ y e_a z = ((z - y)_a / σ²) * exp (-‖z - y‖² / (2σ²))` is uniformly
bounded by `√2 / |σ|`, so every Hamiltonian in the representer span is bounded above and below. -/
theorem bdd_dirDerivKer_gaussianKernel {n : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    [Fact (RKHS.toOpKernel
      (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin n)) (Real.sqrt 2 * σ))).PosSemidef] :
    let E := EuclideanSpace ℝ (Fin n)
    let ℋ := RKHS.OfKernel (RKHS.toOpKernel (RKHS.gaussianKernel (E := E) (Real.sqrt 2 * σ)))
    ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel ℋ p.1 p.2 1) ∧
    (∀ (y z : E) (a : Fin n),
      RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin n) ℝ a) z =
        (((z - y).ofLp a) / σ ^ 2) *
          Real.exp (-(1 / (2 * σ ^ 2)) * ‖z - y‖ ^ 2)) ∧
    (∀ (y z : E) (a : Fin n),
      |RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin n) ℝ a) z| ≤
        Real.sqrt 2 / |σ|) ∧
    (∀ {N : ℕ} (x : Fin N → E) (c : Fin N × Fin n → ℝ),
      BddBelow (Set.range (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c)))) ∧
      BddAbove (Set.range (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c))))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ℋ := RKHS.OfKernel (RKHS.toOpKernel (RKHS.gaussianKernel (E := E) (Real.sqrt 2 * σ)))
  have hbw : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hker_eq (z w : E) : RKHS.kernel ℋ z w 1 =
      Real.exp (-(1 / (2 * σ ^ 2)) * ‖z - w‖ ^ 2) := by
    simp [ℋ, RKHS.OfKernel.kernel_ofKernel, RKHS.toOpKernel_apply, RKHS.gaussianKernel_def, hbw]
  have hk : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel ℋ p.1 p.2 1) := by
    have heq : (fun p : E × E ↦ RKHS.kernel ℋ p.1 p.2 1) =
        fun p : E × E ↦ Real.exp (-(1 / (2 * σ ^ 2)) * ⟪p.1 - p.2, p.1 - p.2⟫_ℝ) := by
      ext p; rw [hker_eq, real_inner_self_eq_norm_sq]
    rw [heq]
    have hsub : ContDiff ℝ 2 (fun p : E × E ↦ p.1 - p.2) := contDiff_fst.sub contDiff_snd
    exact Real.contDiff_exp.comp (contDiff_const.mul (hsub.inner ℝ hsub))
  have hdir (y z : E) (a : Fin n) :
      RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin n) ℝ a) z =
        (((z - y).ofLp a) / σ ^ 2) *
          Real.exp (-(1 / (2 * σ ^ 2)) * ‖z - y‖ ^ 2) := by
    rw [RKHS.dirDerivKer_apply ℋ hk y (EuclideanSpace.basisFun (Fin n) ℝ a) z]
    have heq : (fun w : E ↦ RKHS.kernel ℋ z w 1) =
        fun w : E ↦ Real.exp (-(1 / (2 * σ ^ 2)) * ‖z - w‖ ^ 2) := funext (hker_eq z)
    have hnorm_sq : HasFDerivAt (fun w : E ↦ ‖z - w‖ ^ 2)
        (-((2 : ℝ) • (InnerProductSpace.toDual ℝ E (z - y)))) y := by
      have hsub : HasFDerivAt (fun w : E ↦ z - w) (-ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).const_sub z
      have hsq := hsub.inner ℝ hsub
      simp_rw [real_inner_self_eq_norm_sq] at hsq
      convert hsq using 1
      ext v
      simp [InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, inner_sub_right,
        real_inner_comm]
      ring
    have hexp : HasFDerivAt (fun w : E ↦ Real.exp (-(1 / (2 * σ ^ 2)) * ‖z - w‖ ^ 2))
        ((Real.exp (-(1 / (2 * σ ^ 2)) * ‖z - y‖ ^ 2)) •
          ((-(1 / (2 * σ ^ 2))) • (-((2 : ℝ) • (InnerProductSpace.toDual ℝ E (z - y)))))) y :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt y (hnorm_sq.const_mul _)
    rw [heq, hexp.fderiv]
    simp only [smul_apply, neg_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    rw [EuclideanSpace.inner_basisFun_real]
    field_simp [hσ]
  have hbound (y z : E) (a : Fin n) :
      |RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin n) ℝ a) z| ≤ Real.sqrt 2 / |σ| := by
    rw [hdir]
    let d : ℝ := (z - y).ofLp a
    let u : ℝ := d / (Real.sqrt 2 * |σ|)
    have hd_le : d ^ 2 ≤ ‖z - y‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg d) (PiLp.norm_apply_le (z - y) a) 2
      rwa [sq_abs] at hsq
    have hden_pos : 0 < Real.sqrt 2 * |σ| :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (abs_pos.mpr hσ)
    have hu_sq : u ^ 2 ≤ (1 / (2 * σ ^ 2)) * ‖z - y‖ ^ 2 := by
      have hu2 : u ^ 2 = (1 / (2 * σ ^ 2)) * d ^ 2 := by
        dsimp only [u]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; ring
      rw [hu2]; exact mul_le_mul_of_nonneg_left hd_le (by positivity)
    have hexp_le : Real.exp (-(1 / (2 * σ ^ 2)) * ‖z - y‖ ^ 2) ≤ Real.exp (-u ^ 2) := by
      rw [neg_mul]; exact Real.exp_le_exp.mpr (neg_le_neg hu_sq)
    have hu_exp : |u| * Real.exp (-u ^ 2) ≤ 1 := by
      have h1 : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
      have h2 : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
      have h4 := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos (-u ^ 2)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
    have hfac : |d / σ ^ 2| = (Real.sqrt 2 / |σ|) * |u| := by
      rw [abs_div, abs_pow, show u = d / (Real.sqrt 2 * |σ|) from rfl, abs_div,
        abs_of_pos hden_pos]
      have hσ_abs : |σ| ≠ 0 := abs_ne_zero.mpr hσ
      have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hσ_abs, hsqrt2]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), hfac, mul_assoc]
    have h1 : |u| * Real.exp (-(1 / (2 * σ ^ 2)) * ‖z - y‖ ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg u)).trans hu_exp
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
  refine ⟨hk, hdir, hbound, fun {N} x c ↦ ?_⟩
  have h1 := bddBelow_derivBlockOp_of_bdd (ℋ := ℋ) x
    (fun i a ↦ ⟨Real.sqrt 2 / |σ|, fun z ↦ hbound (x i) z a⟩) c
  exact ⟨h1.1, h1.2.1⟩

end PassivityAndGaussian

end Papers.arxiv_2606_12163
