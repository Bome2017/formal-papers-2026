module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Kristel Michielsen,
   "Polynomial Time Quantum Approximation Schemes for Constrained Optimisation",
   arXiv:2608.01121 (v1), https://arxiv.org/abs/2608.01121v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01121.Defs

import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Channel Diamond Norm, CPTP Contractivity, Lipschitz Noise, and Threshold Trade-Offs

This module establishes the completely bounded trace norm (diamond norm) foundations, CPTP
trace-norm contractivity via Hermitian dilation, exact depolarizing-channel diamond norm,
sequential noise Lipschitz bounds, combined approximation-plus-noise TV bounds, and the
depth-versus-threshold trade-off algorithm for `arXiv:2608.01121v1`.

## Source correspondence

- `main.tex`:
  - `isCPTP_depolarizingChannel`, `half_diamondNorm_depolarizingChannel_sub_id`,
    `half_diamondNorm_depolarizingChannel_fin_four`,
    `half_diamondNorm_depolarizingChannel_fin_four_le`.
- `app3.tex`:
  - `\label{lem:lipschitz-noise}`: `lipschitz_noise_tv_bound`, `lipschitz_noise_tv_bound_one`.
  - `\label{thm:combined_tv}`: `tvDistVec_bornProb_unitary_le_traceNorm`, `thm_combined_tv`.
  - `\label{thm:depth_vs_threshold}`: `depth_vs_threshold_tradeoff`.
  - `\label{alg:HH-threshold}`: `ThresholdAction`, `hhThresholdAdjust`, `hhThresholdAdjust_spec`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix
open scoped MatrixOrder
open Matrix ProbabilityTheory

namespace Papers.arxiv_2608_01121

/-! ### Section 1: Diamond Norm Well-Definedness, CPTP Contractivity, and Composition -/

section DiamondNormAndCPTP

private def swapUnitary {n : Type*} [DecidableEq n] (i a : n) : Matrix n n ℂ :=
  (Equiv.swap i a).permMatrix ℂ

private lemma swapUnitary_apply {n : Type*} [DecidableEq n] (i a r s : n) :
    swapUnitary i a r s = if Equiv.swap i a r = s then 1 else 0 := by
  change (Equiv.swap i a).toPEquiv.toMatrix r s = _
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  by_cases h : Equiv.swap i a r = s <;> simp [h, Ne.symm]

private lemma swapUnitary_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] (i a : n) :
    swapUnitary i a ∈ Matrix.unitaryGroup n ℂ :=
  Matrix.permMatrix_mem_unitary (Equiv.swap i a)

private def signUnitary {n : Type*} [DecidableEq n] (a : n) : Matrix n n ℂ :=
  Matrix.diagonal (Function.update (1 : n → ℂ) a (-1))

private lemma signUnitary_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] (a : n) :
    signUnitary a ∈ Matrix.unitaryGroup n ℂ := by
  rw [signUnitary]
  exact (Matrix.diagonal_update_one_mem_unitary_iff
    (n := n) (α := ℂ) (a := (-1 : ℂ)) (i := a)).mpr (by simp [Unitary.mem_iff])

private lemma single_eq_half_swap_sub_swap_mul_sign {n : Type*} [Fintype n] [DecidableEq n]
    (i a : n) :
    Matrix.single i a (1 : ℂ) =
      (1 / 2 : ℂ) • (swapUnitary i a - swapUnitary i a * signUnitary a) := by
  ext r s
  have h1 : (swapUnitary i a * (1 - signUnitary a)) r s =
      (2 : ℂ) * Matrix.single i a (1 : ℂ) r s := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single a fun k hk ↦ by
      simp [signUnitary, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, hk]]
    simp only [swapUnitary_apply, signUnitary, Matrix.sub_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Function.update_self, Matrix.single_apply]
    by_cases hr : r = i <;> by_cases hs : a = s
    · subst hr hs; simp [Equiv.swap_apply_left]; norm_num
    · simp [hr, hs]
    · subst hs
      have hsw : Equiv.swap i a r ≠ a := fun h ↦ hr <| by
        have := congrArg (Equiv.swap i a) h; simpa using this
      simp [hsw, Ne.symm hr]
    · simp [hs]
  have hdiff : swapUnitary i a - swapUnitary i a * signUnitary a =
      swapUnitary i a * (1 - signUnitary a) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [Matrix.smul_apply, smul_eq_mul, hdiff, h1, Matrix.single_apply]; ring

private lemma kronecker_conjTranspose {l m p q : Type*} (A : Matrix l m ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by ext ⟨i, k⟩ ⟨j, r⟩; simp [Matrix.kroneckerMap_apply]

private lemma kronecker_one_mem_unitaryGroup {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U ⊗ₖ (1 : Matrix k k ℂ) ∈ Matrix.unitaryGroup (n × k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, kronecker_conjTranspose,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul]
  have hUU : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [hUU, Matrix.mul_one, Matrix.one_kronecker_one]

private lemma traceNorm_single_kronecker_one_mul_le {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (i a : n) (X : Matrix (n × k) (n × k) ℂ) :
    ((Matrix.single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X).traceNorm ≤ X.traceNorm := by
  let U₁ : Matrix n n ℂ := swapUnitary i a
  let U₂ : Matrix n n ℂ := swapUnitary i a * signUnitary a
  let V₁ : Matrix.unitaryGroup (n × k) ℂ :=
    ⟨U₁ ⊗ₖ 1, kronecker_one_mem_unitaryGroup (swapUnitary_mem_unitaryGroup i a)⟩
  let V₂ : Matrix.unitaryGroup (n × k) ℂ :=
    ⟨U₂ ⊗ₖ 1, kronecker_one_mem_unitaryGroup
      (Submonoid.mul_mem _ (swapUnitary_mem_unitaryGroup i a) (signUnitary_mem_unitaryGroup a))⟩
  have hdecomp : Matrix.single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ) =
      (1 / 2 : ℂ) • ((V₁ : Matrix (n × k) (n × k) ℂ) - (V₂ : Matrix (n × k) (n × k) ℂ)) := by
    rw [single_eq_half_swap_sub_swap_mul_sign i a]
    ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      V₁, V₂, U₁, U₂]
    ring
  rw [hdecomp, smul_mul_assoc, Matrix.sub_mul, Matrix.traceNorm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have htri : ((V₁ : Matrix (n × k) (n × k) ℂ) * X -
      (V₂ : Matrix (n × k) (n × k) ℂ) * X).traceNorm ≤ 2 * X.traceNorm := by
    rw [sub_eq_add_neg]
    calc ((V₁ : Matrix (n × k) (n × k) ℂ) * X + -((V₂ : Matrix (n × k) (n × k) ℂ) * X)).traceNorm
        ≤ ((V₁ : Matrix (n × k) (n × k) ℂ) * X).traceNorm +
          ((V₂ : Matrix (n × k) (n × k) ℂ) * X).traceNorm :=
            (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])
      _ = 2 * X.traceNorm := by
            rw [Matrix.traceNorm_unitary_mul V₁ X, Matrix.traceNorm_unitary_mul V₂ X]; ring
  rw [hhalf]; linarith

private lemma traceNorm_mul_single_kronecker_one_le {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (b j : n) (X : Matrix (n × k) (n × k) ℂ) :
    (X * (Matrix.single b j (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))).traceNorm ≤ X.traceNorm := by
  rw [← Matrix.traceNorm_conjTranspose, Matrix.conjTranspose_mul, kronecker_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_single, star_one]
  simpa only [Matrix.traceNorm_conjTranspose] using
    traceNorm_single_kronecker_one_mul_le j b (Xᴴ)

/-- Basis decomposition of `(Φ ⊗ id_k)(X)` into matrix-unit sandwich actions. -/
theorem kronIdSuperop_eq_sum_single {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (Φ : Module.End ℂ (Matrix n n ℂ))
    (X : Matrix (n × k) (n × k) ℂ) :
    kronIdSuperop Φ X =
      ∑ i : n, ∑ j : n, ∑ a : n, ∑ b : n,
        Φ (Matrix.single a b 1) i j •
          ((Matrix.single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X *
            (Matrix.single b j (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [kronIdSuperop_apply]
  have hXmat : (Matrix.of fun a b ↦ X (a, p₂) (b, q₂)) =
      ∑ a : n, ∑ b : n, X (a, p₂) (b, q₂) • Matrix.single a b (1 : ℂ) := by
    ext r s
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    rw [Fintype.sum_eq_single r fun a ha ↦ Fintype.sum_eq_zero _ fun b ↦ by simp [ha],
      Fintype.sum_eq_single s fun b hb ↦ by simp [hb]]
    simp
  rw [hXmat, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm (i j a b : n) :
      ((Matrix.single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X *
        (Matrix.single b j (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ))) (p₁, p₂) (q₁, q₂) =
        if i = p₁ ∧ j = q₁ then X (a, p₂) (b, q₂) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.single_apply, Matrix.one_apply]
    rw [Fintype.sum_eq_single b fun s₁ hs₁ ↦ by simp [Ne.symm hs₁],
      Fintype.sum_eq_single q₂ fun s₂ hs₂ ↦ by simp [hs₂],
      Fintype.sum_eq_single a fun r₁ hr₁ ↦ by simp [Ne.symm hr₁],
      Fintype.sum_eq_single p₂ fun r₂ hr₂ ↦ by simp [Ne.symm hr₂]]
    by_cases hp : i = p₁ <;> by_cases hq : j = q₁ <;> simp [hp, hq]
  simp_rw [hterm]
  conv_rhs =>
    rw [Fintype.sum_eq_single p₁ fun i hi ↦ Fintype.sum_eq_zero _ fun j ↦
      Fintype.sum_eq_zero _ fun a ↦ Fintype.sum_eq_zero _ fun b ↦ by simp [hi],
      Fintype.sum_eq_single q₁ fun j hj ↦ Fintype.sum_eq_zero _ fun a ↦
        Fintype.sum_eq_zero _ fun b ↦ by simp [hj]]
  simp [mul_comm]

private lemma traceNorm_sum_le {ι m : Type*} [Fintype m] (s : Finset ι)
    (f : ι → Matrix m m ℂ) :
    (∑ x ∈ s, f x).traceNorm ≤ ∑ x ∈ s, (f x).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma kronIdSuperop_traceNorm_le_sum_norm_mul {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (Φ : Module.End ℂ (Matrix n n ℂ)) (X : Matrix (n × k) (n × k) ℂ) :
    (kronIdSuperop Φ X).traceNorm ≤
      (∑ i : n, ∑ j : n, ∑ a : n, ∑ b : n, ‖Φ (Matrix.single a b 1) i j‖) * X.traceNorm := by
  classical
  rw [kronIdSuperop_eq_sum_single]
  refine (traceNorm_sum_le _ _).trans ?_
  calc ∑ i : n, (∑ j : n, ∑ a : n, ∑ b : n, Φ (Matrix.single a b 1) i j •
          ((Matrix.single i a (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)) * X *
            (Matrix.single b j (1 : ℂ) ⊗ₖ (1 : Matrix k k ℂ)))).traceNorm
      ≤ ∑ i : n, ∑ j : n, ∑ a : n, ∑ b : n, ‖Φ (Matrix.single a b 1) i j‖ * X.traceNorm := by
        refine Finset.sum_le_sum fun i _ ↦ (traceNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ (traceNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun a _ ↦ (traceNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ ↦ ?_)))
        rw [Matrix.traceNorm_smul]
        exact mul_le_mul_of_nonneg_left ((traceNorm_mul_single_kronecker_one_le b j _).trans
          (traceNorm_single_kronecker_one_mul_le i a X)) (norm_nonneg _)
    _ = (∑ i : n, ∑ j : n, ∑ a : n, ∑ b : n, ‖Φ (Matrix.single a b 1) i j‖) * X.traceNorm := by
        simp_rw [← Finset.sum_mul]

/-- The defining supremum set of `diamondNorm Φ` is bounded above uniformly in auxiliary size. -/
theorem bddAbove_diamondNorm_set {n : Type*} [Fintype n] (Φ : Module.End ℂ (Matrix n n ℂ)) :
    BddAbove { r : ℝ | ∃ (k : ℕ) (X : Matrix (n × Fin k) (n × Fin k) ℂ),
      X.traceNorm ≤ 1 ∧ r = (kronIdSuperop Φ X).traceNorm } := by
  classical
  refine ⟨∑ i : n, ∑ j : n, ∑ a : n, ∑ b : n, ‖Φ (Matrix.single a b 1) i j‖, ?_⟩
  rintro r ⟨k, X, hX, rfl⟩
  exact (kronIdSuperop_traceNorm_le_sum_norm_mul Φ X).trans
    (mul_le_of_le_one_right (by positivity) hX)

/-- Nonnegativity of the diamond norm. -/
theorem diamondNorm_nonneg {n : Type*} [Fintype n] (Φ : Module.End ℂ (Matrix n n ℂ)) :
    0 ≤ diamondNorm Φ := by
  rw [diamondNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ Matrix.traceNorm_nonneg _

/-- The diamond norm of the zero superoperator is `0`. -/
@[simp]
theorem diamondNorm_zero {n : Type*} [Fintype n] :
    diamondNorm (0 : Module.End ℂ (Matrix n n ℂ)) = 0 := by
  refine le_antisymm ?_ (diamondNorm_nonneg 0)
  rw [diamondNorm_def]
  refine Real.sSup_le ?_ le_rfl
  rintro r ⟨k, X, _, rfl⟩
  have h0 : kronIdSuperop (0 : Module.End ℂ (Matrix n n ℂ)) X = 0 := by ext p q; simp
  simp [h0]

/-- Subadditivity (triangle inequality) of the diamond norm. -/
theorem diamondNorm_add_le {n : Type*} [Fintype n] (Φ Ψ : Module.End ℂ (Matrix n n ℂ)) :
    diamondNorm (Φ + Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  rw [diamondNorm_def]
  refine Real.sSup_le ?_ (add_nonneg (diamondNorm_nonneg Φ) (diamondNorm_nonneg Ψ))
  rintro r ⟨k, X, hX, rfl⟩
  have hadd : kronIdSuperop (Φ + Ψ) X = kronIdSuperop Φ X + kronIdSuperop Ψ X := by ext p q; simp
  rw [hadd]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [diamondNorm_def]
  · exact le_csSup (bddAbove_diamondNorm_set Φ) ⟨k, X, hX, rfl⟩
  · exact le_csSup (bddAbove_diamondNorm_set Ψ) ⟨k, X, hX, rfl⟩

/-- Homogeneity of the diamond norm under complex scalar multiplication. -/
theorem diamondNorm_smul {n : Type*} [Fintype n] (c : ℂ) (Φ : Module.End ℂ (Matrix n n ℂ)) :
    diamondNorm (c • Φ) = ‖c‖ * diamondNorm Φ := by
  by_cases hc : c = 0
  · subst hc; simp
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsm (k : ℕ) (X : Matrix (n × Fin k) (n × Fin k) ℂ) :
      kronIdSuperop (c • Φ) X = c • kronIdSuperop Φ X := by ext p q; simp
  refine le_antisymm ?_ ?_
  · rw [diamondNorm_def]
    refine Real.sSup_le ?_ (mul_nonneg (norm_nonneg c) (diamondNorm_nonneg Φ))
    rintro r ⟨k, X, hX, rfl⟩
    rw [hsm, Matrix.traceNorm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    rw [diamondNorm_def]
    exact le_csSup (bddAbove_diamondNorm_set Φ) ⟨k, X, hX, rfl⟩
  · rw [← le_div_iff₀' hcnorm, diamondNorm_def]
    refine Real.sSup_le ?_ (div_nonneg (diamondNorm_nonneg _) hcnorm.le)
    rintro r ⟨k, X, hX, rfl⟩
    rw [le_div_iff₀' hcnorm]
    have hr := le_csSup (bddAbove_diamondNorm_set (c • Φ)) ⟨k, X, hX, rfl⟩
    rwa [hsm, Matrix.traceNorm_smul, ← diamondNorm_def] at hr

/-- Negation invariance of the diamond norm. -/
@[simp]
theorem diamondNorm_neg {n : Type*} [Fintype n] (Φ : Module.End ℂ (Matrix n n ℂ)) :
    diamondNorm (-Φ) = diamondNorm Φ := by simpa using diamondNorm_smul (-1 : ℂ) Φ

/-- Real scalar homogeneity of the diamond norm. -/
theorem diamondNorm_real_smul {n : Type*} [Fintype n] (r : ℝ)
    (Φ : Module.End ℂ (Matrix n n ℂ)) :
    diamondNorm ((r : ℂ) • Φ) = |r| * diamondNorm Φ := by
  rw [diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma kronIdSuperop_submatrix_prodCongr {n k k' : Type*} (Φ : Module.End ℂ (Matrix n n ℂ))
    (e : k' ≃ k) (X : Matrix (n × k) (n × k) ℂ) :
    (kronIdSuperop Φ X).submatrix (Equiv.prodCongr (Equiv.refl n) e)
      (Equiv.prodCongr (Equiv.refl n) e) =
      kronIdSuperop Φ (X.submatrix (Equiv.prodCongr (Equiv.refl n) e)
        (Equiv.prodCongr (Equiv.refl n) e)) := by
  ext ⟨i, p⟩ ⟨j, q⟩; simp [kronIdSuperop_apply]

/-- Auxiliary-register trace-norm bound `(Φ ⊗ id_k)(X).traceNorm ≤ ‖Φ‖_◇ * ‖X‖_1` for any finite
auxiliary type `k`. -/
theorem kronIdSuperop_traceNorm_le_diamondNorm_mul {n k : Type*} [Fintype n] [Fintype k]
    (Φ : Module.End ℂ (Matrix n n ℂ)) (X : Matrix (n × k) (n × k) ℂ) :
    (kronIdSuperop Φ X).traceNorm ≤ diamondNorm Φ * X.traceNorm := by
  let e : Fin (Fintype.card k) ≃ k := (Fintype.equivFin k).symm
  let eProd : (n × Fin (Fintype.card k)) ≃ (n × k) := Equiv.prodCongr (Equiv.refl n) e
  let X' : Matrix (n × Fin (Fintype.card k)) (n × Fin (Fintype.card k)) ℂ :=
    X.submatrix eProd eProd
  have hX' : X'.traceNorm = X.traceNorm := Matrix.traceNorm_submatrix_equiv eProd eProd X
  have hΦX' : (kronIdSuperop Φ X').traceNorm = (kronIdSuperop Φ X).traceNorm := by
    rw [← kronIdSuperop_submatrix_prodCongr]
    exact Matrix.traceNorm_submatrix_equiv eProd eProd (kronIdSuperop Φ X)
  rw [← hX', ← hΦX']
  by_cases hzero : X' = 0
  · rw [hzero]
    have h0 : kronIdSuperop Φ (0 : Matrix (n × Fin (Fintype.card k))
        (n × Fin (Fintype.card k)) ℂ) = 0 := by
      ext p q
      have hm0 : (Matrix.of fun _ _ : n ↦ (0 : ℂ)) = 0 := rfl
      rw [kronIdSuperop_apply]; change Φ (Matrix.of fun _ _ ↦ (0 : ℂ)) p.1 q.1 = 0
      rw [hm0, map_zero, Matrix.zero_apply]
    simp [h0]
  · have hpos : 0 < X'.traceNorm := Matrix.traceNorm_pos_iff_ne_zero.mpr hzero
    let c : ℂ := ((X'.traceNorm⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = X'.traceNorm⁻¹ := by simp [c, abs_of_nonneg hpos.le]
    have hY_norm : (c • X').traceNorm ≤ 1 := by
      rw [Matrix.traceNorm_smul, hc_norm, inv_mul_cancel₀ hpos.ne']
    have hmem := le_csSup (bddAbove_diamondNorm_set Φ) ⟨Fintype.card k, c • X', hY_norm, rfl⟩
    rw [← diamondNorm_def, map_smul, Matrix.traceNorm_smul, hc_norm, inv_mul_le_iff₀ hpos] at hmem
    linarith

/-- Single-register trace-norm bound `‖Φ(X)‖_1 ≤ ‖Φ‖_◇ * ‖X‖_1`. -/
theorem traceNorm_map_le_diamondNorm_mul {n : Type*} [Fintype n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    (Φ X).traceNorm ≤ diamondNorm Φ * X.traceNorm := by
  let e₁ : (n × Fin 1) ≃ n :=
    { toFun := fun p ↦ p.1, invFun := fun i ↦ (i, 0),
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl }
  let X₁ : Matrix (n × Fin 1) (n × Fin 1) ℂ := X.submatrix e₁ e₁
  have hΦX₁ : kronIdSuperop Φ X₁ = (Φ X).submatrix e₁ e₁ := by
    ext ⟨i, r⟩ ⟨j, s⟩; rw [kronIdSuperop_apply]; rfl
  rw [← Matrix.traceNorm_submatrix_equiv e₁ e₁ X,
    ← Matrix.traceNorm_submatrix_equiv e₁ e₁ (Φ X), ← hΦX₁]
  exact kronIdSuperop_traceNorm_le_diamondNorm_mul Φ X₁

/-- Stabilization preserves CPTP: if `Φ` is CPTP, then `kronIdSuperop Φ` is CPTP for every finite
auxiliary register `k`. -/
theorem IsCPTP.kronId {n k : Type*} [Fintype n] [Fintype k]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : Matrix.IsCPTP Φ) :
    Matrix.IsCPTP (kronIdSuperop Φ (k := k)) := by
  classical
  refine ⟨?_, fun X ↦ ?_⟩
  · obtain ⟨L, hL⟩ := (Matrix.isCompletelyPositive_iff_exists_kraus Φ).mp hΦ.1
    refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose
      (fun s : n × n ↦ L s ⊗ₖ (1 : Matrix k k ℂ)) fun X ↦ ?_
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    rw [kronIdSuperop_apply, hL]; simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    symm; rw [kronecker_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_apply,
      Fintype.sum_prod_type]
    have hR (s₁ : n) :
        (∑ s₂ : k, ((L s ⊗ₖ (1 : Matrix k k ℂ)) * X) (p₁, p₂) (s₁, s₂) *
          ((L s)ᴴ ⊗ₖ (1 : Matrix k k ℂ)) (s₁, s₂) (q₁, q₂)) =
        ((L s ⊗ₖ (1 : Matrix k k ℂ)) * X) (p₁, p₂) (s₁, q₂) * (L s)ᴴ s₁ q₁ := by
      rw [Fintype.sum_eq_single q₂]
      · simp [Matrix.kroneckerMap_apply]
      · intro s₂ hs₂; simp [Matrix.kroneckerMap_apply, hs₂]
    have hL' (s₁ : n) :
        ((L s ⊗ₖ (1 : Matrix k k ℂ)) * X) (p₁, p₂) (s₁, q₂) =
        ∑ r₁ : n, L s p₁ r₁ * X (r₁, p₂) (s₁, q₂) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Fintype.sum_eq_single p₂]
      · simp [Matrix.kroneckerMap_apply]
      · intro r₂ hr₂; simp [Matrix.kroneckerMap_apply, Ne.symm hr₂]
    calc ∑ s₁ : n, ∑ s₂ : k, ((L s ⊗ₖ (1 : Matrix k k ℂ)) * X) (p₁, p₂) (s₁, s₂) *
            ((L s)ᴴ ⊗ₖ (1 : Matrix k k ℂ)) (s₁, s₂) (q₁, q₂)
        = ∑ s₁ : n, (∑ r₁ : n, L s p₁ r₁ * X (r₁, p₂) (s₁, q₂)) * (L s)ᴴ s₁ q₁ :=
          Finset.sum_congr rfl fun s₁ _ ↦ by rw [hR s₁, hL' s₁]
      _ = (L s * (Matrix.of fun a b ↦ X (a, p₂) (b, q₂)) * (L s)ᴴ) p₁ q₁ := by
          symm; rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
          rw [Matrix.mul_apply]; rfl
  · rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ j : k, ∑ i : n, (kronIdSuperop Φ X).diag (i, j)
        = ∑ j : k, (Φ (Matrix.of fun a b ↦ X (a, j) (b, j))).trace := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [kronIdSuperop_apply, Matrix.trace]
      _ = ∑ j : k, (Matrix.of fun a b ↦ X (a, j) (b, j)).trace :=
          Finset.sum_congr rfl fun j _ ↦ hΦ.2 _
      _ = X.trace := by
          conv_rhs => rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]

/-- CPTP maps preserve density matrices. -/
theorem IsCPTP.isDensityMatrix {n : Type*} [Fintype n] {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : Matrix.IsCPTP Φ) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    (Φ ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hΦ.1.posSemidef hρ.posSemidef, (hΦ.2 ρ).trans hρ.trace⟩

/-- CPTP trace-norm contractivity on Hermitian matrices. -/
theorem IsCPTP.traceNorm_map_le_of_isHermitian {n : Type*} [Fintype n]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : Matrix.IsCPTP Φ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    (Φ H).traceNorm ≤ H.traceNorm := by
  classical
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let dpos : n → ℝ := fun i ↦ max (hH.eigenvalues i) 0
  let dneg : n → ℝ := fun i ↦ max (-(hH.eigenvalues i)) 0
  let P : Matrix n n ℂ := U * Matrix.diagonal (fun i ↦ (dpos i : ℂ)) * Uᴴ
  let Q : Matrix n n ℂ := U * Matrix.diagonal (fun i ↦ (dneg i : ℂ)) * Uᴴ
  have hP_psd : P.PosSemidef := (Matrix.PosSemidef.diagonal fun i ↦
    RCLike.ofReal_nonneg.mpr (le_max_right _ _)).mul_mul_conjTranspose_same U
  have hQ_psd : Q.PosSemidef := (Matrix.PosSemidef.diagonal fun i ↦
    RCLike.ofReal_nonneg.mpr (le_max_right _ _)).mul_mul_conjTranspose_same U
  have hdecomp : H = P - Q := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
        Matrix.diagonal (fun i ↦ (dpos i : ℂ)) - Matrix.diagonal (fun i ↦ (dneg i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Function.comp_apply]
        push_cast [dpos, dneg]
        rcases le_total (hH.eigenvalues i) 0 with hle | hge
        · simp [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
        · simp [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]
      · simp [hij]
    rw [hspec]
    change (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) = P - Q
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
  have hUU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have htr_sum : RCLike.re P.trace + RCLike.re Q.trace = H.traceNorm := by
    have htr_diag (f : n → ℝ) :
        RCLike.re (U * Matrix.diagonal (fun i ↦ (f i : ℂ)) * Uᴴ).trace = ∑ i : n, f i := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]; simp
    rw [htr_diag dpos, htr_diag dneg, ← Finset.sum_add_distrib,
      hH.traceNorm_eq_sum_abs_eigenvalues]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [dpos, dneg]
    rcases le_total (hH.eigenvalues i) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), abs_of_nonpos hle, zero_add]
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), abs_of_nonneg hge, add_zero]
  calc (Φ H).traceNorm = (Φ P - Φ Q).traceNorm := by rw [hdecomp, map_sub]
    _ ≤ (Φ P).traceNorm + (Φ Q).traceNorm := by
        rw [sub_eq_add_neg]
        exact (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])
    _ = RCLike.re (Φ P).trace + RCLike.re (Φ Q).trace := by
        rw [(hΦ.1.posSemidef hP_psd).traceNorm_eq_re_trace,
          (hΦ.1.posSemidef hQ_psd).traceNorm_eq_re_trace]
    _ = RCLike.re P.trace + RCLike.re Q.trace := by
        rw [congrArg RCLike.re (hΦ.2 P), congrArg RCLike.re (hΦ.2 Q)]
    _ = H.traceNorm := htr_sum

/-- Trace norm of the Hermitian dilation `fromBlocks 0 X Xᴴ 0` equals `2 * X.traceNorm`. -/
theorem traceNorm_fromBlocks_zero_conjTranspose {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (Matrix.fromBlocks (0 : Matrix n n ℂ) X Xᴴ 0).traceNorm = 2 * X.traceNorm := by
  classical
  obtain ⟨W, hW_mem, hS_psd⟩ := Matrix.exists_unitary_mul_posSemidef X
  let S : Matrix n n ℂ := W * X
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hXW : Xᴴ * Wᴴ = S := by rw [← Matrix.conjTranspose_mul, hS_herm.eq]
  let U₁ : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks W 0 0 (1 : Matrix n n ℂ)
  have hU₁ : U₁ ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    have hWW : W * Wᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_mem
    simp [U₁, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hWW,
      Matrix.fromBlocks_one]
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hc2 : c * c = (1 / 2 : ℂ) := by
    dsimp [c]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  let H : Matrix (n ⊕ n) (n ⊕ n) ℂ := c • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 1 (-1)
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
      RCLike.star_def, Complex.conj_ofReal]
  have hH : H ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hH_herm.eq]; dsimp [H]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc2, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  let U₂ : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks (1 : Matrix n n ℂ) 0 0 (-1)
  have hU₂ : U₂ ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    simp [U₂, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hstep1 : U₁ * Matrix.fromBlocks (0 : Matrix n n ℂ) X Xᴴ 0 * U₁ᴴ =
      Matrix.fromBlocks 0 S S 0 := by
    simp [U₁, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, S, hXW]
  have hstep2 : H * Matrix.fromBlocks (0 : Matrix n n ℂ) S S 0 * Hᴴ =
      Matrix.fromBlocks S 0 0 (-S) := by
    rw [hH_herm.eq]; dsimp [H]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hc2, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply,
      Matrix.zero_apply, Matrix.add_apply, smul_eq_mul] <;> ring
  have hstep3 : U₂ * Matrix.fromBlocks S 0 0 (-S) = Matrix.fromBlocks S 0 0 S := by
    simp [U₂, Matrix.fromBlocks_multiply]
  have hblock_psd : (Matrix.fromBlocks S 0 0 S).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hS_herm.fromBlocks (by simp) hS_herm) fun v ↦ ?_
    have hv : star v ⬝ᵥ Matrix.fromBlocks S 0 0 S *ᵥ v =
        star (v ∘ Sum.inl) ⬝ᵥ S *ᵥ (v ∘ Sum.inl) +
        star (v ∘ Sum.inr) ⬝ᵥ S *ᵥ (v ∘ Sum.inr) := by
      simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Matrix.mulVec,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add, Function.comp_apply]
    rw [hv]
    exact add_nonneg (hS_psd.dotProduct_mulVec_nonneg _) (hS_psd.dotProduct_mulVec_nonneg _)
  have hnorm_eq : (Matrix.fromBlocks (0 : Matrix n n ℂ) X Xᴴ 0).traceNorm =
      (Matrix.fromBlocks S 0 0 S).traceNorm := by
    calc (Matrix.fromBlocks (0 : Matrix n n ℂ) X Xᴴ 0).traceNorm
        = (U₁ * Matrix.fromBlocks 0 X Xᴴ 0 * U₁ᴴ).traceNorm := by
          rw [Matrix.traceNorm_mul_unitary _ ⟨U₁ᴴ, Unitary.star_mem hU₁⟩,
            Matrix.traceNorm_unitary_mul ⟨U₁, hU₁⟩]
      _ = (Matrix.fromBlocks 0 S S 0).traceNorm := by rw [hstep1]
      _ = (H * Matrix.fromBlocks 0 S S 0 * Hᴴ).traceNorm := by
          rw [Matrix.traceNorm_mul_unitary _ ⟨Hᴴ, Unitary.star_mem hH⟩,
            Matrix.traceNorm_unitary_mul ⟨H, hH⟩]
      _ = (Matrix.fromBlocks S 0 0 (-S)).traceNorm := by rw [hstep2]
      _ = (U₂ * Matrix.fromBlocks S 0 0 (-S)).traceNorm :=
          (Matrix.traceNorm_unitary_mul ⟨U₂, hU₂⟩ _).symm
      _ = (Matrix.fromBlocks S 0 0 S).traceNorm := by rw [hstep3]
  have htr_fb : (Matrix.fromBlocks S 0 0 S).trace = S.trace + S.trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [hnorm_eq, hblock_psd.traceNorm_eq_re_trace, htr_fb, map_add,
    ← hS_psd.traceNorm_eq_re_trace, Matrix.traceNorm_unitary_mul ⟨W, hW_mem⟩ X]; ring

private def sumEquivProdFinTwo (n : Type*) : (n ⊕ n) ≃ (n × Fin 2) where
  toFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv x := by cases x <;> simp
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases j <;> simp

/-- **CPTP trace-norm contractivity**: every CPTP map contracts trace norm on arbitrary (possibly
non-Hermitian) matrices. -/
theorem IsCPTP.traceNorm_map_le {n : Type*} [Fintype n] {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : Matrix.IsCPTP Φ) (X : Matrix n n ℂ) : (Φ X).traceNorm ≤ X.traceNorm := by
  let e : (n ⊕ n) ≃ (n × Fin 2) := sumEquivProdFinTwo n
  let H : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 X Xᴴ 0
  let H' : Matrix (n × Fin 2) (n × Fin 2) ℂ := H.submatrix e.symm e.symm
  have hH'_herm : H'.IsHermitian :=
    (Matrix.isHermitian_zero.fromBlocks (by simp) Matrix.isHermitian_zero).submatrix e.symm
  have hmap_sub : (kronIdSuperop Φ H').submatrix e e = Matrix.fromBlocks 0 (Φ X) (Φ X)ᴴ 0 := by
    let m (r s : Fin 2) : Matrix n n ℂ := Matrix.of fun a b ↦ H' (a, r) (b, s)
    have h00 : m 0 0 = 0 := by ext a b; simp [m, H', H, e, sumEquivProdFinTwo]
    have h01 : m 0 1 = X := by ext a b; simp [m, H', H, e, sumEquivProdFinTwo]
    have h10 : m 1 0 = Xᴴ := by ext a b; simp [m, H', H, e, sumEquivProdFinTwo]
    have h11 : m 1 1 = 0 := by ext a b; simp [m, H', H, e, sumEquivProdFinTwo]
    ext (i | i) (j | j)
    · change kronIdSuperop Φ H' (i, 0) (j, 0) = 0
      rw [kronIdSuperop_apply]; change Φ (m 0 0) i j = 0; simp [h00]
    · change kronIdSuperop Φ H' (i, 0) (j, 1) = Φ X i j
      rw [kronIdSuperop_apply]; change Φ (m 0 1) i j = _; simp [h01]
    · change kronIdSuperop Φ H' (i, 1) (j, 0) = (Φ X)ᴴ i j
      rw [kronIdSuperop_apply]; change Φ (m 1 0) i j = _; simp [h10, hΦ.1.map_conjTranspose]
    · change kronIdSuperop Φ H' (i, 1) (j, 1) = 0
      rw [kronIdSuperop_apply]; change Φ (m 1 1) i j = 0; simp [h11]
  have hstep := IsCPTP.traceNorm_map_le_of_isHermitian (IsCPTP.kronId (k := Fin 2) hΦ) hH'_herm
  rw [← Matrix.traceNorm_submatrix_equiv e e (kronIdSuperop Φ H'), hmap_sub,
    traceNorm_fromBlocks_zero_conjTranspose, Matrix.traceNorm_submatrix_equiv e.symm e.symm H,
    traceNorm_fromBlocks_zero_conjTranspose] at hstep
  linarith

/-- Every CPTP superoperator has diamond norm at most `1`. -/
theorem IsCPTP.diamondNorm_le_one {n : Type*} [Fintype n] {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : Matrix.IsCPTP Φ) : diamondNorm Φ ≤ 1 := by
  rw [diamondNorm_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨k, X, hX, rfl⟩
  exact (IsCPTP.traceNorm_map_le (IsCPTP.kronId hΦ) X).trans hX

/-- Every CPTP superoperator on a nonempty register has diamond norm equal to `1`. -/
theorem diamondNorm_eq_one_of_isCPTP {n : Type*} [Fintype n] [Nonempty n]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : Matrix.IsCPTP Φ) : diamondNorm Φ = 1 := by
  classical
  refine le_antisymm (IsCPTP.diamondNorm_le_one hΦ) ?_
  obtain ⟨a⟩ := ‹Nonempty n›
  let e : (n × Fin 1) ≃ n :=
    { toFun := fun p ↦ p.1, invFun := fun i ↦ (i, 0),
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl }
  let P₀ : Matrix n n ℂ := Matrix.single a a 1
  have hP₀_psd : P₀.PosSemidef := by
    have hdiag : P₀ = Matrix.diagonal (fun i ↦ if i = a then (1 : ℂ) else 0) := by
      ext i j
      by_cases hi : i = a <;> by_cases hj : j = a <;> simp [P₀, Matrix.single_apply,
        Matrix.diagonal_apply, hi, hj] <;> grind
    rw [hdiag]; exact Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> simp
  have hP₀_tr : P₀.trace = 1 := by simp [P₀, Matrix.trace]
  let X : Matrix (n × Fin 1) (n × Fin 1) ℂ := P₀.submatrix e e
  have hX_tn : X.traceNorm ≤ 1 := by
    rw [Matrix.traceNorm_submatrix_equiv e e P₀, hP₀_psd.traceNorm_eq_re_trace, hP₀_tr,
      RCLike.one_re]
  have hΦX : (kronIdSuperop Φ X).traceNorm = 1 := by
    have hsub : kronIdSuperop Φ X = (Φ P₀).submatrix e e := by
      ext ⟨i, r⟩ ⟨j, s⟩; rw [kronIdSuperop_apply]; rfl
    rw [hsub, Matrix.traceNorm_submatrix_equiv e e (Φ P₀),
      (hΦ.1.posSemidef hP₀_psd).traceNorm_eq_re_trace, hΦ.2 P₀, hP₀_tr, RCLike.one_re]
  have hmem := le_csSup (bddAbove_diamondNorm_set Φ) ⟨1, X, hX_tn, rfl⟩
  rwa [← diamondNorm_def, hΦX] at hmem

/-- `kronIdSuperop` commutes with superoperator composition. -/
theorem kronIdSuperop_comp {n k : Type*} (Φ Ψ : Module.End ℂ (Matrix n n ℂ)) :
    kronIdSuperop (k := k) (Φ ∘ₗ Ψ) = kronIdSuperop (k := k) Φ ∘ₗ kronIdSuperop (k := k) Ψ := by
  ext X ⟨i, r⟩ ⟨j, s⟩; simp only [LinearMap.comp_apply, kronIdSuperop_apply]; congr 1

/-- Submultiplicativity of the diamond norm under superoperator composition. -/
theorem diamondNorm_comp_le {n : Type*} [Fintype n] (Φ Ψ : Module.End ℂ (Matrix n n ℂ)) :
    diamondNorm (Φ ∘ₗ Ψ) ≤ diamondNorm Φ * diamondNorm Ψ := by
  rw [diamondNorm_def]
  refine Real.sSup_le ?_ (mul_nonneg (diamondNorm_nonneg Φ) (diamondNorm_nonneg Ψ))
  rintro r ⟨k, X, hX, rfl⟩
  rw [kronIdSuperop_comp, LinearMap.comp_apply]
  refine (kronIdSuperop_traceNorm_le_diamondNorm_mul Φ (kronIdSuperop Ψ X)).trans ?_
  exact mul_le_mul_of_nonneg_left ((kronIdSuperop_traceNorm_le_diamondNorm_mul Ψ X).trans
    (mul_le_of_le_one_right (diamondNorm_nonneg Ψ) hX)) (diamondNorm_nonneg Φ)

/-- Left composition with a CPTP map does not increase diamond norm. -/
theorem diamondNorm_comp_le_of_isCPTP_left {n : Type*} [Fintype n]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : Matrix.IsCPTP Φ) (Ψ : Module.End ℂ (Matrix n n ℂ)) :
    diamondNorm (Φ ∘ₗ Ψ) ≤ diamondNorm Ψ :=
  (diamondNorm_comp_le Φ Ψ).trans
    (mul_le_of_le_one_left (diamondNorm_nonneg Ψ) (IsCPTP.diamondNorm_le_one hΦ))

/-- Right composition with a CPTP map does not increase diamond norm. -/
theorem diamondNorm_comp_le_of_isCPTP_right {n : Type*} [Fintype n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) {Ψ : Module.End ℂ (Matrix n n ℂ)} (hΨ : Matrix.IsCPTP Ψ) :
    diamondNorm (Φ ∘ₗ Ψ) ≤ diamondNorm Φ :=
  (diamondNorm_comp_le Φ Ψ).trans
    (mul_le_of_le_one_right (diamondNorm_nonneg Φ) (IsCPTP.diamondNorm_le_one hΨ))

/-- Sequential composition of `G` matrix superoperators, applying index `0` first through
`G - 1` last. -/
def seqSuperop {n : Type*} :
    {G : ℕ} → (Fin G → Module.End ℂ (Matrix n n ℂ)) → Module.End ℂ (Matrix n n ℂ)
  | 0, _ => LinearMap.id
  | G + 1, E => E (Fin.last G) ∘ₗ seqSuperop (fun j : Fin G ↦ E j.castSucc)

@[simp]
lemma seqSuperop_zero {n : Type*} (E : Fin 0 → Module.End ℂ (Matrix n n ℂ)) :
    seqSuperop E = LinearMap.id := by rw [seqSuperop.eq_1]

@[simp]
lemma seqSuperop_succ {n : Type*} {G : ℕ} (E : Fin (G + 1) → Module.End ℂ (Matrix n n ℂ)) :
    seqSuperop E = E (Fin.last G) ∘ₗ seqSuperop (fun j : Fin G ↦ E j.castSucc) := by
  rw [seqSuperop.eq_2]

/-- Sequential composition of CPTP maps is CPTP. -/
theorem isCPTP_seqSuperop {n : Type*} [Fintype n] :
    {G : ℕ} → {E : Fin G → Module.End ℂ (Matrix n n ℂ)} →
      (∀ j, Matrix.IsCPTP (E j)) → Matrix.IsCPTP (seqSuperop E)
  | 0, _, _ => by rw [seqSuperop_zero]; exact Matrix.isCPTP_id
  | G + 1, _, hE => by
    rw [seqSuperop_succ]
    exact (hE (Fin.last G)).comp (isCPTP_seqSuperop fun j ↦ hE j.castSucc)

/-- Telescoping diamond-norm bound for sequential CPTP channel compositions. -/
theorem diamondNorm_comp_fold_sub_le {n : Type*} [Fintype n] :
    {G : ℕ} → (E U : Fin G → Module.End ℂ (Matrix n n ℂ)) →
      (∀ j, Matrix.IsCPTP (E j)) → (∀ j, Matrix.IsCPTP (U j)) →
      diamondNorm (seqSuperop E - seqSuperop U) ≤ ∑ j : Fin G, diamondNorm (E j - U j)
  | 0, _, _, _, _ => by simp
  | G + 1, E, U, hE, hU => by
    let E' := seqSuperop (fun j : Fin G ↦ E j.castSucc)
    let U' := seqSuperop (fun j : Fin G ↦ U j.castSucc)
    have hE'_cptp : Matrix.IsCPTP E' := isCPTP_seqSuperop fun j ↦ hE j.castSucc
    have hsplit : seqSuperop E - seqSuperop U =
        (E (Fin.last G) - U (Fin.last G)) ∘ₗ E' + U (Fin.last G) ∘ₗ (E' - U') := by
      ext X i j; simp [seqSuperop_succ, E', U']
    rw [hsplit, Fin.sum_univ_castSucc]
    refine (diamondNorm_add_le _ _).trans ?_
    have h1 := diamondNorm_comp_le_of_isCPTP_right (E (Fin.last G) - U (Fin.last G)) hE'_cptp
    have h2 := diamondNorm_comp_le_of_isCPTP_left (hU (Fin.last G)) (E' - U')
    have ih := diamondNorm_comp_fold_sub_le (fun j : Fin G ↦ E j.castSucc)
      (fun j : Fin G ↦ U j.castSucc) (fun j ↦ hE j.castSucc) (fun j ↦ hU j.castSucc)
    linarith

end DiamondNormAndCPTP

/-! ### Section 2: Computational-Basis Measurement, TV Contractivity, and Unitary Channels -/

section MeasurementAndUnitary

/-- The computational-basis projective measurement `compBasisMeas n` is CPTP. -/
theorem isCPTP_compBasisMeas (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.IsCPTP (compBasisMeas n) := by
  refine ⟨?_, fun ρ ↦ ?_⟩
  · refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose
      (fun i : n ↦ Matrix.single i i (1 : ℂ)) fun ρ ↦ ?_
    ext a b
    rw [compBasisMeas_apply, Matrix.sum_apply]
    simp only [Matrix.conjTranspose_single, star_one, Matrix.mul_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Matrix.diag_apply]
    by_cases hab : a = b
    · subst hab; rw [Fintype.sum_eq_single a (fun i hi ↦ by simp [hi])]; simp
    · simp only [hab, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hai : i = a
      · subst hai; simp [hab]
      · simp [hai]
  · simp [compBasisMeas_apply, Matrix.trace]

/-- Computational-basis measurement of a density matrix yields a finite probability distribution.
-/
theorem isProbDist_measProbDist_of_isDensityMatrix {n : Type*} [Fintype n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    ProbabilityTheory.IsProbDist (measProbDist ρ) := by
  classical
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [measProbDist_apply]
    have hdiag := hρ.posSemidef.dotProduct_mulVec_nonneg (Pi.single x (1 : ℂ))
    have hval : star (Pi.single x (1 : ℂ)) ⬝ᵥ ρ *ᵥ Pi.single x (1 : ℂ) = ρ x x := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval, Complex.nonneg_iff] at hdiag; exact hdiag.1
  · simpa [measProbDist_apply, Matrix.trace] using hρ.re_trace

/-- For Hermitian matrices `ρ, σ`, the classical TV distance of `measProbDist` equals half the
trace norm of `compBasisMeas n (ρ - σ)`. -/
theorem tvDistVec_measProbDist_eq_half_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ProbabilityTheory.tvDistVec (measProbDist ρ) (measProbDist σ) =
      (1 / 2 : ℝ) * (compBasisMeas n (ρ - σ)).traceNorm := by
  have hH : (ρ - σ).IsHermitian := hρ.sub hσ
  rw [ProbabilityTheory.tvDistVec_apply, compBasisMeas_apply, Matrix.traceNorm_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have him : ((ρ - σ) x x).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hH.apply x x)
  have hnorm : ‖(ρ - σ) x x‖ = |((ρ - σ) x x).re| := by
    have hre_eq : (ρ - σ) x x = (((ρ - σ) x x).re : ℂ) :=
      Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)
    conv_lhs => rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
  change |measProbDist ρ x - measProbDist σ x| = ‖(ρ - σ).diag x‖
  rw [Matrix.diag_apply, hnorm, measProbDist_apply, measProbDist_apply, Matrix.sub_apply,
    Complex.sub_re]

/-- For Hermitian matrices `ρ, σ`,
`tvDistVec (measProbDist ρ) (measProbDist σ) ≤ (1/2) * ‖ρ - σ‖₁`. -/
theorem tvDistVec_measProbDist_le_half_traceNorm {n : Type*} [Fintype n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ProbabilityTheory.tvDistVec (measProbDist ρ) (measProbDist σ) ≤
      (1 / 2 : ℝ) * (ρ - σ).traceNorm := by
  classical
  rw [tvDistVec_measProbDist_eq_half_traceNorm hρ hσ]
  exact mul_le_mul_of_nonneg_left
    (IsCPTP.traceNorm_map_le (isCPTP_compBasisMeas n) (ρ - σ)) (by norm_num)

/-- Every unitary conjugation channel `ρ ↦ U * ρ * Uᴴ` is CPTP. -/
theorem isCPTP_unitaryChannel {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Matrix.IsCPTP (unitaryChannel U) := by
  refine ⟨?_, fun ρ ↦ ?_⟩
  · refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose (fun _ : Unit ↦ U) fun ρ ↦ ?_
    simp [unitaryChannel_apply]
  · rw [unitaryChannel_apply, Matrix.trace_mul_cycle]
    have hUU : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    rw [hUU, Matrix.one_mul]

end MeasurementAndUnitary

/-! ### Section 3: Depolarizing Channel Diamond Norm -/

section DepolarizingChannel

private lemma sum_rootOfUnity_mul_eq_ite {d : ℕ} [NeZero d] (a : ZMod d) :
    ∑ v : ZMod d, WeylHeisenberg.rootOfUnity (v * a) = if a = 0 then (d : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card d]
  · simp only [ha, ↓reduceIte]
    have hshift : WeylHeisenberg.rootOfUnity a *
        ∑ v : ZMod d, WeylHeisenberg.rootOfUnity (v * a) =
        ∑ v : ZMod d, WeylHeisenberg.rootOfUnity (v * a) := by
      calc WeylHeisenberg.rootOfUnity a * ∑ v : ZMod d, WeylHeisenberg.rootOfUnity (v * a)
          = ∑ v : ZMod d, WeylHeisenberg.rootOfUnity ((v + 1) * a) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; ring
        _ = ∑ v : ZMod d, WeylHeisenberg.rootOfUnity (v * a) :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    have hsub : (WeylHeisenberg.rootOfUnity a - 1) *
        ∑ v : ZMod d, WeylHeisenberg.rootOfUnity (v * a) = 0 := by linear_combination hshift
    have hne : WeylHeisenberg.rootOfUnity a - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff a).mp ha)
    exact (mul_eq_zero.mp hsub).resolve_left hne

private lemma sum_weylHeisenberg_mul_conjTranspose {d : ℕ} [NeZero d]
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ uv : ZMod d × ZMod d,
      Matrix.weylHeisenberg uv.1 uv.2 * ρ * (Matrix.weylHeisenberg uv.1 uv.2)ᴴ =
      ((d : ℂ) * ρ.trace) • (1 : Matrix (ZMod d) (ZMod d) ℂ) := by
  ext y y'
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm (u v : ZMod d) :
      (Matrix.weylHeisenberg u v * ρ * (Matrix.weylHeisenberg u v)ᴴ) y y' =
        ρ (y - u) (y' - u) * WeylHeisenberg.rootOfUnity (v * (y - y')) := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (y' - u)]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single (y - u)]
      · simp only [Matrix.conjTranspose_apply, Matrix.weylHeisenberg_apply, sub_add_cancel,
          ↓reduceIte]
        rw [WeylHeisenberg.rootOfUnity_star, mul_assoc, mul_comm (ρ _ _),
          ← mul_assoc, ← WeylHeisenberg.rootOfUnity_add,
          show v * (y - u) + -(v * (y' - u)) = v * (y - y') by ring, mul_comm]
      · intro x hx; have hne : y ≠ x + u := fun h ↦ hx (eq_sub_of_add_eq h.symm)
        simp [Matrix.weylHeisenberg_apply, hne]
    · intro x' hx'; have hne : y' ≠ x' + u := fun h ↦ hx' (eq_sub_of_add_eq h.symm)
      simp [Matrix.conjTranspose_apply, Matrix.weylHeisenberg_apply, hne]
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul_eq_ite]
  by_cases hy : y = y'
  · subst hy
    simp only [sub_self, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one]
    rw [← Finset.sum_mul, Fintype.sum_equiv (Equiv.subLeft y) (fun u ↦ ρ (y - u) (y - u))
      (fun t ↦ ρ t t) (fun _ ↦ rfl), mul_comm]
    simp [Matrix.trace]
  · simp [hy, mt sub_eq_zero.mp hy, Matrix.smul_apply]

private lemma weylHeisenberg_twirl_on {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    let d := Fintype.card n
    have : NeZero d := ⟨Fintype.card_ne_zero⟩
    ∃ U : ZMod d × ZMod d → Matrix n n ℂ,
      (∀ uv, U uv ∈ Matrix.unitaryGroup n ℂ) ∧ U (0, 0) = 1 ∧
      ∀ ρ : Matrix n n ℂ,
        ∑ uv : ZMod d × ZMod d, U uv * ρ * (U uv)ᴴ = ((d : ℂ) * ρ.trace) • 1 := by
  let d := Fintype.card n
  have : NeZero d := ⟨Fintype.card_ne_zero⟩
  let e : n ≃ ZMod d := Fintype.equivOfCardEq (ZMod.card d).symm
  let U : ZMod d × ZMod d → Matrix n n ℂ :=
    fun uv ↦ (Matrix.weylHeisenberg uv.1 uv.2).submatrix e e
  refine ⟨U, fun uv ↦ ?_, ?_, fun ρ ↦ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    have hmul : (U uv * (U uv)ᴴ) =
        (Matrix.weylHeisenberg uv.1 uv.2 * (Matrix.weylHeisenberg uv.1 uv.2)ᴴ).submatrix e e := by
      dsimp [U]; rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rw [hmul, Matrix.weylHeisenberg_mul_conjTranspose_self]; simp [Matrix.one_apply]
  · ext i j; simp [U, Matrix.one_apply]
  · let ρ' : Matrix (ZMod d) (ZMod d) ℂ := ρ.submatrix e.symm e.symm
    have hρ : ρ = ρ'.submatrix e e := by ext i j; simp [ρ']
    have htr : ρ'.trace = ρ.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, ρ']
      exact Equiv.sum_comp e.symm fun i ↦ ρ i i
    have hterm (uv : ZMod d × ZMod d) :
        U uv * ρ * (U uv)ᴴ =
          (Matrix.weylHeisenberg uv.1 uv.2 * ρ' *
            (Matrix.weylHeisenberg uv.1 uv.2)ᴴ).submatrix e e := by
      dsimp [U]
      rw [hρ, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv]
    ext i j
    simp_rw [Matrix.sum_apply, hterm]
    change (∑ uv : ZMod d × ZMod d, (Matrix.weylHeisenberg uv.1 uv.2 * ρ' *
      (Matrix.weylHeisenberg uv.1 uv.2)ᴴ) (e i) (e j)) =
      (((d : ℂ) * ρ.trace) • (1 : Matrix n n ℂ)) i j
    rw [← Matrix.sum_apply, sum_weylHeisenberg_mul_conjTranspose ρ', htr]
    simp [Matrix.smul_apply, Matrix.one_apply]

/-- The `d`-dimensional depolarizing channel `depolarizingChannel n η` is CPTP for `η ∈ [0, 1]`
and nonempty `n`. -/
theorem isCPTP_depolarizingChannel (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Matrix.IsCPTP (depolarizingChannel n η) := by
  let d := Fintype.card n
  have : NeZero d := ⟨Fintype.card_ne_zero⟩
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨U, _, _, htwirl⟩ := weylHeisenberg_twirl_on (n := n)
  refine ⟨?_, fun ρ ↦ ?_⟩
  · let L : Option (ZMod d × ZMod d) → Matrix n n ℂ := fun o ↦
      o.elim (((Real.sqrt (1 - η) : ℝ) : ℂ) • (1 : Matrix n n ℂ))
        fun uv ↦ ((Real.sqrt (η / (d : ℝ) ^ 2) : ℝ) : ℂ) • U uv
    refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose L fun ρ ↦ ?_
    rw [Fintype.sum_option, depolarizingChannel_apply]
    have hc1 : (((Real.sqrt (1 - η) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) * ρ *
        (((Real.sqrt (1 - η) : ℝ) : ℂ) • (1 : Matrix n n ℂ))ᴴ = ((1 - η : ℝ) : ℂ) • ρ := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc,
        mul_smul_comm, smul_smul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (sub_nonneg.mpr hη1), Matrix.one_mul, Matrix.mul_one]
    have hc2 : ∀ uv : ZMod d × ZMod d,
        (((Real.sqrt (η / (d : ℝ) ^ 2) : ℝ) : ℂ) • U uv) * ρ *
          (((Real.sqrt (η / (d : ℝ) ^ 2) : ℝ) : ℂ) • U uv)ᴴ =
          ((η / (d : ℝ) ^ 2 : ℝ) : ℂ) • (U uv * ρ * (U uv)ᴴ) := fun uv ↦ by
      simp only [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg hη0 (sq_nonneg _))]
    dsimp only [L, Option.elim]
    rw [hc1]; simp_rw [hc2]; rw [← Finset.smul_sum, htwirl, smul_smul]
    congr 1; push_cast [d]; field_simp [hd_ne]
  · rw [depolarizingChannel_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul, smul_eq_mul]
    push_cast [d]; field_simp [hd_ne]; ring

private lemma diamondNorm_depolarizingChannel_sub_id_le (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] (η : ℝ) :
    diamondNorm (depolarizingChannel n η - LinearMap.id) ≤
      2 * (1 - 1 / ((Fintype.card n : ℝ) ^ 2)) * |η| := by
  let d := Fintype.card n
  have : NeZero d := ⟨Fintype.card_ne_zero⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨U, hU_mem, hU0, htwirl⟩ := weylHeisenberg_twirl_on (n := n)
  let s : Finset (ZMod d × ZMod d) := Finset.univ.erase (0, 0)
  have hs_card : (s.card : ℝ) = (d : ℝ) ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card d, ← sq, Nat.cast_sub (Nat.one_le_pow 2 d Fintype.card_pos)]
    push_cast; rfl
  have hexpand : depolarizingChannel n η - LinearMap.id =
      ((η / (d : ℝ) ^ 2 : ℝ) : ℂ) •
        ∑ uv ∈ s, (unitaryChannel (U uv) - LinearMap.id) := by
    ext ρ i j
    let idOp : Module.End ℂ (Matrix n n ℂ) := LinearMap.id
    have hsum : (∑ uv ∈ s, (unitaryChannel (U uv) - idOp)) ρ =
        ((d : ℂ) * ρ.trace) • (1 : Matrix n n ℂ) - ((d : ℂ) ^ 2) • ρ := by
      have h0 : (unitaryChannel (U (0, 0)) - idOp) ρ = 0 := by
        rw [LinearMap.sub_apply, unitaryChannel_apply, hU0, Matrix.conjTranspose_one,
          Matrix.one_mul, Matrix.mul_one, show idOp ρ = ρ from rfl, sub_self]
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (ZMod d × ZMod d))
        (fun uv ↦ (unitaryChannel (U uv) - idOp) ρ) (Finset.mem_univ (0, 0))
      rw [LinearMap.sum_apply]
      change (∑ uv ∈ s, (unitaryChannel (U uv) - idOp) ρ) = _
      rw [← add_zero (∑ uv ∈ s, _), ← h0, add_comm, hadd]
      simp only [LinearMap.sub_apply, unitaryChannel_apply, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card d, idOp,
        LinearMap.id_apply]
      rw [htwirl, show (d * d) • ρ = ((d : ℂ) ^ 2) • ρ by ext a b; simp [sq]]
    rw [LinearMap.sub_apply, depolarizingChannel_apply, LinearMap.id_apply,
      LinearMap.smul_apply, hsum]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    dsimp [d]; push_cast; field_simp [hd_ne]; ring
  rw [hexpand, diamondNorm_real_smul, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
  have hsum_le (t : Finset (ZMod d × ZMod d))
      (F : ZMod d × ZMod d → Module.End ℂ (Matrix n n ℂ)) :
      diamondNorm (∑ x ∈ t, F x) ≤ ∑ x ∈ t, diamondNorm (F x) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (diamondNorm_add_le _ _).trans (add_le_add le_rfl ih)
  have hterm : ∀ uv ∈ s, diamondNorm (unitaryChannel (U uv) - LinearMap.id) ≤ 2 := fun uv _ ↦ by
    rw [sub_eq_add_neg]; refine (diamondNorm_add_le _ _).trans ?_; rw [diamondNorm_neg]
    have h1 := IsCPTP.diamondNorm_le_one (isCPTP_unitaryChannel (hU_mem uv))
    have h2 := IsCPTP.diamondNorm_le_one (Matrix.isCPTP_id (n := n))
    linarith
  have hbd : diamondNorm (∑ uv ∈ s, (unitaryChannel (U uv) - LinearMap.id)) ≤
      ((d : ℝ) ^ 2 - 1) * 2 := by
    refine (hsum_le s _).trans ?_
    calc ∑ uv ∈ s, diamondNorm (unitaryChannel (U uv) - LinearMap.id)
        ≤ ∑ _ ∈ s, (2 : ℝ) := Finset.sum_le_sum hterm
      _ = ((d : ℝ) ^ 2 - 1) * 2 := by simp [hs_card]
  have hle := mul_le_mul_of_nonneg_left hbd (div_nonneg (abs_nonneg η) (sq_nonneg (d : ℝ)))
  refine hle.trans_eq ?_
  have hd_neR : (d : ℝ) ≠ 0 := hd_pos.ne'
  dsimp [d]; field_simp [hd_neR]

private lemma half_diamondNorm_depolarizingChannel_sub_id_ge (n : Type*) [Fintype n]
    [DecidableEq n] [Nonempty n] (η : ℝ) :
    (1 - 1 / ((Fintype.card n : ℝ) ^ 2)) * |η| ≤
      (1 / 2 : ℝ) * diamondNorm (depolarizingChannel n η - LinearMap.id) := by
  let d := Fintype.card n
  have hd_neR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd_neC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Fintype.card_pos
    nlinarith
  let X₀ : Matrix (n × n) (n × n) ℂ :=
    Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then ((d : ℝ)⁻¹ : ℂ) else 0
  have hX₀_herm : X₀.IsHermitian := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.conjTranspose_apply, X₀, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd ⟨h1.2, h1.1⟩ h2
    · exact absurd ⟨h2.2, h2.1⟩ h1
    · simp
  have hX₀_mul : X₀ * X₀ = X₀ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h1 : i₁ = j₁
    · by_cases h2 : i₂ = j₂
      · subst h1 h2
        have hrow (a : n) :
            ∑ b : n, X₀ (i₁, i₁) (a, b) * X₀ (a, b) (i₂, i₂) =
              ((d : ℝ)⁻¹ : ℂ) * ((d : ℝ)⁻¹ : ℂ) := by
          rw [Fintype.sum_eq_single a (fun b hb ↦ by simp [X₀, Ne.symm hb])]; simp [X₀]
        simp_rw [hrow]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, X₀, Matrix.of_apply,
          ↓reduceIte, and_self]
        dsimp [d]; field_simp [hd_neC]
      · simp [X₀, h1, h2]
    · simp [X₀, h1]
  have hX₀_psd : X₀.PosSemidef := by
    rw [show X₀ = X₀ᴴ * X₀ by rw [hX₀_herm.eq, hX₀_mul]]
    exact Matrix.posSemidef_conjTranspose_mul_self X₀
  have hX₀_tr : X₀.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, X₀, Matrix.of_apply, Fintype.sum_prod_type]
    have hrow (i : n) :
        ∑ j : n, (if i = j ∧ i = j then ((d : ℝ)⁻¹ : ℂ) else 0) = ((d : ℝ)⁻¹ : ℂ) := by
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [Ne.symm hj])]; simp
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [d]; exact mul_inv_cancel₀ hd_neC
  have h1mX₀_psd : (1 - X₀).PosSemidef := by
    have hsq : (1 - X₀)ᴴ * (1 - X₀) = 1 - X₀ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hX₀_herm.eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hX₀_mul]; abel
    rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - X₀)
  let V : Matrix (n × n) (n × n) ℂ := 1 - (2 : ℂ) • X₀
  have hV_herm : V.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hX₀_herm.eq]; simp [V]
  have hV_mem : V ∈ Matrix.unitaryGroup (n × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hV_herm.eq]; dsimp [V]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm, hX₀_mul]
    ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let D : Matrix (n × n) (n × n) ℂ :=
    ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (n × n) (n × n) ℂ) - X₀
  have hVD : V * D = ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • (1 - X₀) +
      ((1 - ((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • X₀ := by
    dsimp only [V, D]
    simp only [Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc, Matrix.mul_sub, mul_smul_comm,
      Matrix.mul_one, hX₀_mul]
    ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hVD_psd : (V * D).PosSemidef := by
    rw [hVD]
    exact (h1mX₀_psd.smul (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (sq_nonneg _)))).add
      (hX₀_psd.smul (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hd2_ge1))))
  have hD_tn : D.traceNorm = 2 * (1 - 1 / (d : ℝ) ^ 2) := by
    have htr : (V * D).trace = ((2 * (1 - 1 / (d : ℝ) ^ 2) : ℝ) : ℂ) := by
      have hcard_prod : ((Fintype.card (n × n) : ℕ) : ℂ) = (((d : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [Fintype.card_prod]; push_cast [d]; ring
      rw [hVD, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
        Matrix.trace_one, hX₀_tr, hcard_prod, smul_eq_mul, smul_eq_mul]
      have hreal : ((d : ℝ) ^ 2)⁻¹ * ((d : ℝ) ^ 2 - 1) + (1 - ((d : ℝ) ^ 2)⁻¹) * 1 =
          2 * (1 - 1 / (d : ℝ) ^ 2) := by field_simp [hd_neR]; ring
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, hreal]
    rw [← Matrix.traceNorm_unitary_mul ⟨V, hV_mem⟩ D, hVD_psd.traceNorm_eq_re_trace, htr,
      RCLike.re_to_complex, Complex.ofReal_re]
  have hkron : kronIdSuperop (depolarizingChannel n η - LinearMap.id) X₀ = (η : ℂ) • D := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have hslice : (Matrix.of fun a b ↦ X₀ (a, j₁) (b, j₂)).trace =
        if j₁ = j₂ then ((d : ℝ)⁻¹ : ℂ) else 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, X₀]
      by_cases hj : j₁ = j₂
      · subst hj; rw [Fintype.sum_eq_single j₁ (fun a ha ↦ by simp [ha])]; simp
      · simp only [hj, ↓reduceIte]; refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases ha : a = j₁
        · subst ha; simp [hj]
        · simp [ha]
    have hite : (if j₁ = j₂ then ((d : ℝ)⁻¹ : ℂ) else 0) * (if i₁ = i₂ then (1 : ℂ) else 0) =
        ((d : ℝ)⁻¹ : ℂ) * (if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0) := by
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
    rw [kronIdSuperop_apply, LinearMap.sub_apply, depolarizingChannel_apply, LinearMap.id_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, Matrix.of_apply, hslice]
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Prod.ext_iff]
    rw [mul_assoc, hite]
    have hd_card : ((Fintype.card n : ℕ) : ℂ) ≠ 0 := hd_neC
    push_cast; field_simp [hd_card, hd_neC]; ring
  let eProd : (n × Fin d) ≃ (n × n) := Equiv.prodCongr (Equiv.refl n) (Fintype.equivFin n).symm
  let X' : Matrix (n × Fin d) (n × Fin d) ℂ := X₀.submatrix eProd eProd
  have hX'_tn : X'.traceNorm ≤ 1 := by
    rw [Matrix.traceNorm_submatrix_equiv eProd eProd X₀, hX₀_psd.traceNorm_eq_re_trace, hX₀_tr,
      RCLike.one_re]
  have hmem := le_csSup (bddAbove_diamondNorm_set (depolarizingChannel n η - LinearMap.id))
    ⟨d, X', hX'_tn, rfl⟩
  rw [← diamondNorm_def, ← kronIdSuperop_submatrix_prodCongr,
    Matrix.traceNorm_submatrix_equiv eProd eProd, hkron, Matrix.traceNorm_smul, Complex.norm_real,
    Real.norm_eq_abs, hD_tn] at hmem
  linarith

/-- **Exact diamond norm of the `d`-dimensional depolarizing channel** (`main.tex:1134-1150`):
`(1 / 2) * ‖Λ_η - id‖_◇ = (1 - 1 / d^2) * η` for `η ≥ 0` and nonempty `n`. -/
theorem half_diamondNorm_depolarizingChannel_sub_id (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] {η : ℝ} (hη : 0 ≤ η) :
    (1 / 2 : ℝ) * diamondNorm (depolarizingChannel n η - LinearMap.id) =
      (1 - 1 / ((Fintype.card n : ℝ) ^ 2)) * η := by
  have hle := diamondNorm_depolarizingChannel_sub_id_le n η
  have hge := half_diamondNorm_depolarizingChannel_sub_id_ge n η
  rw [abs_of_nonneg hη] at hle hge; linarith

/-- Two-qubit specialization (`Fin 4`, `d = 4`): `(1 / 2) * ‖Λ_η - id‖_◇ = (15 / 16) * η`. -/
theorem half_diamondNorm_depolarizingChannel_fin_four {η : ℝ} (hη : 0 ≤ η) :
    (1 / 2 : ℝ) * diamondNorm (depolarizingChannel (Fin 4) η - LinearMap.id) =
      (15 / 16 : ℝ) * η := by
  rw [half_diamondNorm_depolarizingChannel_sub_id (Fin 4) hη, Fintype.card_fin]; norm_num

/-- Two-qubit specialization bound: `(1 / 2) * ‖Λ_η - id‖_◇ ≤ η` for `η ≥ 0`. -/
theorem half_diamondNorm_depolarizingChannel_fin_four_le {η : ℝ} (hη : 0 ≤ η) :
    (1 / 2 : ℝ) * diamondNorm (depolarizingChannel (Fin 4) η - LinearMap.id) ≤ η := by
  rw [half_diamondNorm_depolarizingChannel_fin_four hη]; linarith

end DepolarizingChannel

/-! ### Section 4: Lipschitz Continuity Under Local Noise (`lem:lipschitz-noise`) -/

section LipschitzNoise

/-- **Lipschitz continuity under local noise (`lem:lipschitz-noise`, `app3.tex:542-565`)**:
if `G` sequential CPTP channels `E j` approximate ideal CPTP channels `U j` within `C * ε` in
diamond norm, then the computational-basis output distributions differ in TV distance by at most
`(C / 2) * G * ε`. -/
theorem lipschitz_noise_tv_bound {n : Type*} [Fintype n] (G : ℕ)
    (E U : Fin G → Module.End ℂ (Matrix n n ℂ))
    (hE : ∀ j, Matrix.IsCPTP (E j)) (hU : ∀ j, Matrix.IsCPTP (U j))
    {C ε : ℝ} (hbd : ∀ j, diamondNorm (E j - U j) ≤ C * ε)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    ProbabilityTheory.tvDistVec (measProbDist (seqSuperop E ρ₀))
      (measProbDist (seqSuperop U ρ₀)) ≤ (C / 2) * (G : ℝ) * ε := by
  have hE_dm := IsCPTP.isDensityMatrix (isCPTP_seqSuperop hE) hρ₀
  have hU_dm := IsCPTP.isDensityMatrix (isCPTP_seqSuperop hU) hρ₀
  have htv := tvDistVec_measProbDist_le_half_traceNorm hE_dm.isHermitian hU_dm.isHermitian
  have htn : (seqSuperop E ρ₀ - seqSuperop U ρ₀).traceNorm ≤
      diamondNorm (seqSuperop E - seqSuperop U) := by
    rw [show seqSuperop E ρ₀ - seqSuperop U ρ₀ = (seqSuperop E - seqSuperop U) ρ₀ by simp]
    have h1 := traceNorm_map_le_diamondNorm_mul (seqSuperop E - seqSuperop U) ρ₀
    have hρ₀_tn : ρ₀.traceNorm = 1 := by
      rw [hρ₀.posSemidef.traceNorm_eq_re_trace]; simpa using hρ₀.re_trace
    rwa [hρ₀_tn, mul_one] at h1
  have hsum : diamondNorm (seqSuperop E - seqSuperop U) ≤ (G : ℝ) * (C * ε) := by
    refine (diamondNorm_comp_fold_sub_le E U hE hU).trans ?_
    calc ∑ j : Fin G, diamondNorm (E j - U j)
        ≤ ∑ _ : Fin G, C * ε := Finset.sum_le_sum fun j _ ↦ hbd j
      _ = (G : ℝ) * (C * ε) := by simp
  linarith [htv.trans (mul_le_mul_of_nonneg_left (htn.trans hsum) (by norm_num))]

/-- Special case `C = 1` of `lem:lipschitz-noise`: TV error is at most `(1 / 2) * G * ε`. -/
theorem lipschitz_noise_tv_bound_one {n : Type*} [Fintype n] (G : ℕ)
    (E U : Fin G → Module.End ℂ (Matrix n n ℂ))
    (hE : ∀ j, Matrix.IsCPTP (E j)) (hU : ∀ j, Matrix.IsCPTP (U j))
    {ε : ℝ} (hbd : ∀ j, diamondNorm (E j - U j) ≤ ε)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    ProbabilityTheory.tvDistVec (measProbDist (seqSuperop E ρ₀))
      (measProbDist (seqSuperop U ρ₀)) ≤ (1 / 2 : ℝ) * (G : ℝ) * ε := by
  have h := lipschitz_noise_tv_bound G E U hE hU (C := 1) (ε := ε)
    (fun j ↦ by simpa using hbd j) hρ₀
  linarith

end LipschitzNoise

/-! ### Section 5: Combined TV Bound on Circuit Approximation (`thm:combined_tv`) -/

section CombinedTV

private lemma orthonormal_singleton_unit {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n)
    (hx : ‖x‖ ≠ 0) :
    Orthonormal ℂ (fun _ : Fin 1 ↦ ((‖x‖⁻¹ : ℝ) : ℂ) • x) := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
  simp only [↓reduceIte, inner_smul_left, inner_smul_right]
  have hnorm_inner : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [Complex.conj_ofReal, hnorm_inner, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_one]
  exact congrArg Complex.ofReal (by field_simp [hx])

/-- Operator-norm bound against trace norm: `‖toEuclideanLin A z‖ ≤ A.traceNorm * ‖z‖`. -/
theorem norm_toEuclideanLin_le_traceNorm_mul_norm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin A z‖ ≤ A.traceNorm * ‖z‖ := by
  let y : EuclideanSpace ℂ n := Matrix.toEuclideanLin A z
  by_cases hz : z = 0
  · subst hz; simp
  by_cases hy : y = 0
  · change ‖y‖ ≤ A.traceNorm * ‖z‖
    rw [hy, norm_zero]; exact mul_nonneg (Matrix.traceNorm_nonneg A) (norm_nonneg z)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hcard1 : 1 ≤ Fintype.card n := by
    have : Nonempty n := by
      by_contra h; rw [not_nonempty_iff] at h; exact hz (Subsingleton.elim z 0)
    exact Fintype.card_pos
  let u : Fin 1 → EuclideanSpace ℂ n := fun _ ↦ ((‖y‖⁻¹ : ℝ) : ℂ) • y
  let v : Fin 1 → EuclideanSpace ℂ n := fun _ ↦ ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hkf := LinearMap.norm_sum_inner_le_kyFanSum (Matrix.toEuclideanLin A)
    (orthonormal_singleton_unit y hy_pos.ne') (orthonormal_singleton_unit z hz_pos.ne')
  have hnorm_eq : ‖∑ i : Fin 1, ⟪u i, Matrix.toEuclideanLin A (v i)⟫_ℂ‖ = ‖y‖ / ‖z‖ := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, u, v, map_smul,
      inner_smul_left, inner_smul_right]
    change ‖((‖z‖⁻¹ : ℝ) : ℂ) * (star ((‖y‖⁻¹ : ℝ) : ℂ) * ⟪y, y⟫_ℂ)‖ = ‖y‖ / ‖z‖
    have hinner : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [RCLike.star_def, Complex.conj_ofReal, hinner, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp [hy_pos.ne', hz_pos.ne']
  have hmono : (Matrix.toEuclideanLin A).kyFanSum (Fintype.card (Fin 1)) ≤ A.traceNorm := by
    rw [Matrix.traceNorm_def, Fintype.card_fin]
    exact (Matrix.toEuclideanLin A).kyFanSum_mono hcard1
  rw [hnorm_eq] at hkf; exact (div_le_iff₀ hz_pos).mp (hkf.trans hmono)

private lemma sum_norm_sq_unitary_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (ψ₀ : n → ℂ) :
    ∑ x : n, ‖(U *ᵥ ψ₀) x‖ ^ 2 = ∑ x : n, ‖ψ₀ x‖ ^ 2 := by
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hdot : (star (U *ᵥ ψ₀) ⬝ᵥ (U *ᵥ ψ₀)).re = (star ψ₀ ⬝ᵥ ψ₀).re := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
      Matrix.vecMul_one]
  have hre (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ x : n, ‖v x‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hre, hdot, hre]

/-- **Pure-state TV bound from unitary trace-norm error**: if `U_PC, U_APC` are unitaries with
`‖U_PC - U_APC‖₁ ≤ δ` and `ψ₀` is normalized, then their computational-basis Born output
distributions satisfy `‖P_APC - P_0‖_TV ≤ δ`. -/
theorem tvDistVec_bornProb_unitary_le_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {U_PC U_APC : Matrix n n ℂ} (hPC : U_PC ∈ Matrix.unitaryGroup n ℂ)
    (hAPC : U_APC ∈ Matrix.unitaryGroup n ℂ) {ψ₀ : n → ℂ}
    (hψ₀ : ∑ i : n, ‖ψ₀ i‖ ^ 2 = 1) {δ : ℝ} (hδ : (U_PC - U_APC).traceNorm ≤ δ) :
    ProbabilityTheory.tvDistVec (fun x ↦ ‖(U_APC *ᵥ ψ₀) x‖ ^ 2)
      (fun x ↦ ‖(U_PC *ᵥ ψ₀) x‖ ^ 2) ≤ δ := by
  let ψ := U_PC *ᵥ ψ₀
  let φ := U_APC *ᵥ ψ₀
  have hψ_norm : ∑ x : n, ‖ψ x‖ ^ 2 = 1 := (sum_norm_sq_unitary_mulVec hPC ψ₀).trans hψ₀
  have hφ_norm : ∑ x : n, ‖φ x‖ ^ 2 = 1 := (sum_norm_sq_unitary_mulVec hAPC ψ₀).trans hψ₀
  let z₀ : EuclideanSpace ℂ n := WithLp.toLp 2 ψ₀
  let vdiff : EuclideanSpace ℂ n := Matrix.toEuclideanLin (U_PC - U_APC) z₀
  have hz₀_norm : ‖z₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [z₀, hψ₀]
  have hdiff_sq : ∑ x : n, ‖φ x - ψ x‖ ^ 2 = ‖vdiff‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hv : vdiff x = ψ x - φ x := by
      simp [vdiff, z₀, ψ, φ, Matrix.toLpLin_apply, Matrix.sub_mulVec]
    rw [hv, norm_sub_rev]
  have hcs : ∑ x : n, |‖φ x‖ ^ 2 - ‖ψ x‖ ^ 2| ≤ 2 * ‖vdiff‖ := by
    have hpt (x : n) : |‖φ x‖ ^ 2 - ‖ψ x‖ ^ 2| ≤ ‖φ x - ψ x‖ * (‖φ x‖ + ‖ψ x‖) := by
      rw [show ‖φ x‖ ^ 2 - ‖ψ x‖ ^ 2 = (‖φ x‖ - ‖ψ x‖) * (‖φ x‖ + ‖ψ x‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsum2_sq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x ↦ ‖φ x - ψ x‖) (fun x ↦ ‖φ x‖ + ‖ψ x‖)
    have hsum_rhs : ∑ x : n, (‖φ x‖ + ‖ψ x‖) ^ 2 ≤ 4 := by
      calc ∑ x : n, (‖φ x‖ + ‖ψ x‖) ^ 2
          ≤ ∑ x : n, (2 * ‖φ x‖ ^ 2 + 2 * ‖ψ x‖ ^ 2) := Finset.sum_le_sum fun x _ ↦ by
            nlinarith [sq_nonneg (‖φ x‖ - ‖ψ x‖)]
        _ = 4 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hφ_norm, hψ_norm]
            norm_num
    have hsq_le : (∑ x : n, ‖φ x - ψ x‖ * (‖φ x‖ + ‖ψ x‖)) ^ 2 ≤ (2 * ‖vdiff‖) ^ 2 := by
      refine hsum2_sq.trans ?_; rw [hdiff_sq]; nlinarith [norm_nonneg vdiff]
    exact (Finset.sum_le_sum fun x _ ↦ hpt x).trans
      (le_of_sq_le_sq hsq_le (mul_nonneg (by norm_num) (norm_nonneg _)))
  have htv_vdiff : ProbabilityTheory.tvDistVec (fun x ↦ ‖φ x‖ ^ 2) (fun x ↦ ‖ψ x‖ ^ 2) ≤
      ‖vdiff‖ := by rw [ProbabilityTheory.tvDistVec_apply]; linarith
  have hvdiff_tn : ‖vdiff‖ ≤ (U_PC - U_APC).traceNorm := by
    have h := norm_toEuclideanLin_le_traceNorm_mul_norm (U_PC - U_APC) z₀
    rwa [hz₀_norm, mul_one] at h
  exact htv_vdiff.trans (hvdiff_tn.trans hδ)

/-- **Combined TV-distance bound on circuit approximation (`thm:combined_tv`,
`app3.tex:669-776`)**: combines unitary approximation error `(U_PC - U_APC).traceNorm ≤ δ` with
noisy-depth Lipschitz error `tvDistVec P_{ε,δ} P_APC ≤ L * G_APC * ε` to bound total TV error,
optimum retention probability, and heavy-hitter cardinality. -/
theorem thm_combined_tv {n : Type*} [Fintype n] [DecidableEq n]
    {U_PC U_APC : Matrix n n ℂ} (hPC : U_PC ∈ Matrix.unitaryGroup n ℂ)
    (hAPC : U_APC ∈ Matrix.unitaryGroup n ℂ) {ψ₀ : n → ℂ}
    (hψ₀ : ∑ i : n, ‖ψ₀ i‖ ^ 2 = 1) {δ : ℝ} (h_approx : (U_PC - U_APC).traceNorm ≤ δ)
    {P_εδ : n → ℝ} (hP_εδ : ProbabilityTheory.IsProbDist P_εδ)
    {L G_APC ε : ℝ} (h_noise : ProbabilityTheory.tvDistVec P_εδ
      (fun x ↦ ‖(U_APC *ᵥ ψ₀) x‖ ^ 2) ≤ L * G_APC * ε)
    (xStar : n) :
    let P_0 : n → ℝ := fun x ↦ ‖(U_PC *ᵥ ψ₀) x‖ ^ 2
    ProbabilityTheory.tvDistVec P_εδ P_0 ≤ L * G_APC * ε + δ ∧
    P_0 xStar - L * G_APC * ε - δ ≤ P_εδ xStar ∧
    ∀ {H : ℝ}, 0 < H → 1 / H ≤ P_0 xStar - L * G_APC * ε - δ →
      xStar ∈ heavyHitterSet P_εδ (1 / H) ∧
      ((heavyHitterSet P_εδ (1 / H)).card : ℝ) ≤ H := by
  intro P_0
  let P_APC : n → ℝ := fun x ↦ ‖(U_APC *ᵥ ψ₀) x‖ ^ 2
  have ha : ProbabilityTheory.tvDistVec P_εδ P_0 ≤ L * G_APC * ε + δ := by
    have htri := ProbabilityTheory.tvDistVec_triangle P_εδ P_APC P_0
    have hapx := tvDistVec_bornProb_unitary_le_traceNorm hPC hAPC hψ₀ h_approx
    linarith
  have hb : P_0 xStar - L * G_APC * ε - δ ≤ P_εδ xStar := by
    have hsum0 : ∑ x : n, P_0 x = 1 := (sum_norm_sq_unitary_mulVec hPC ψ₀).trans hψ₀
    have hev := ProbabilityTheory.abs_sum_sub_le_tvDistVec (hP_εδ.sum_eq_one.trans hsum0.symm)
      ({xStar} : Finset n)
    simp only [Finset.sum_singleton] at hev
    have hle : P_0 xStar - P_εδ xStar ≤ L * G_APC * ε + δ := by
      rw [← neg_sub]; exact (neg_le_abs _).trans (hev.trans ha)
    linarith
  refine ⟨ha, hb, fun {H} hH hthresh ↦ ⟨mem_heavyHitterSet.mpr (hthresh.trans hb), ?_⟩⟩
  have hsum_hh : ((heavyHitterSet P_εδ (1 / H)).card : ℝ) * (1 / H) ≤ 1 := by
    calc ((heavyHitterSet P_εδ (1 / H)).card : ℝ) * (1 / H)
        = ∑ _ ∈ heavyHitterSet P_εδ (1 / H), (1 / H) := by simp
      _ ≤ ∑ x ∈ heavyHitterSet P_εδ (1 / H), P_εδ x :=
          Finset.sum_le_sum fun x hx ↦ mem_heavyHitterSet.mp hx
      _ ≤ ∑ x : n, P_εδ x := Finset.sum_le_univ_sum_of_nonneg fun x ↦ hP_εδ.nonneg x
      _ = 1 := hP_εδ.sum_eq_one
  exact (div_le_one hH).mp (by rwa [div_eq_mul_one_div])

end CombinedTV

/-! ### Section 6: Depth-vs-Threshold Trade-Off and Adjustment Algorithm -/

section DepthThreshold

/-- **Threshold-vs-Depth Trade-off (`thm:depth_vs_threshold`, `app3.tex:849-878`)**:
comparing compressed noisy depth `α * D` and approximation TV error `δ` against the original
threshold `θ_old = p₀ - D * ε_L`, any `θ_new ≤ p₀ - α * D * ε_L - δ` retains `xStar` in the
heavy-hitter set, and the threshold shift `θ_max - θ_old = (1 - α) * D * ε_L - δ` is negative
if and only if `δ > (1 - α) * D * ε_L`. -/
theorem depth_vs_threshold_tradeoff {Ω : Type*} [Fintype Ω]
    {P_PC P_APC P_ε_apx : Ω → ℝ} (hP_PC : ProbabilityTheory.IsProbDist P_PC)
    (hP_apx : ProbabilityTheory.IsProbDist P_ε_apx)
    (D ε_L α δ : ℝ) (h_apx : ProbabilityTheory.tvDistVec P_APC P_PC ≤ δ)
    (h_noise : ProbabilityTheory.tvDistVec P_ε_apx P_APC ≤ α * D * ε_L)
    (xStar : Ω) :
    let p₀ := P_PC xStar
    let θ_old := p₀ - D * ε_L
    let θ_max := p₀ - α * D * ε_L - δ
    (∀ θ_new ≤ θ_max, xStar ∈ heavyHitterSet P_ε_apx θ_new) ∧
    θ_max - θ_old = (1 - α) * D * ε_L - δ ∧
    (θ_max - θ_old < 0 ↔ (1 - α) * D * ε_L < δ) := by
  intro p₀ θ_old θ_max
  have htv : ProbabilityTheory.tvDistVec P_ε_apx P_PC ≤ α * D * ε_L + δ :=
    (ProbabilityTheory.tvDistVec_triangle P_ε_apx P_APC P_PC).trans (add_le_add h_noise h_apx)
  have hev := ProbabilityTheory.abs_sum_sub_le_tvDistVec
    (hP_apx.sum_eq_one.trans hP_PC.sum_eq_one.symm) ({xStar} : Finset Ω)
  simp only [Finset.sum_singleton] at hev
  have hmass : θ_max ≤ P_ε_apx xStar := by
    have hle : P_PC xStar - P_ε_apx xStar ≤ α * D * ε_L + δ := by
      rw [← neg_sub]; exact (neg_le_abs _).trans (hev.trans htv)
    dsimp [θ_max, p₀]; linarith
  have hshift : θ_max - θ_old = (1 - α) * D * ε_L - δ := by dsimp [θ_max, θ_old, p₀]; ring
  refine ⟨fun θ_new hθ ↦ mem_heavyHitterSet.mpr (hθ.trans hmass), hshift, ?_⟩
  rw [hshift, sub_lt_zero]

/-- Action taken by `alg:HH-threshold` when adjusting the heavy-hitter cutoff under depth
compression. -/
inductive ThresholdAction
  | raise
  | lower
  | unchanged
  deriving DecidableEq, Repr

/-- **Algorithm `alg:HH-threshold` (`app3.tex:882-923`)**: computes the compressed heavy-hitter
cutoff `θ_new = p₀ - α * D * ε_L - δ`, the adjustment direction (`raise` / `lower` / `unchanged`),
and the adjustment magnitude `|θ_new - θ_old|`. -/
noncomputable def hhThresholdAdjust (D ε_L α δ p₀ : ℝ) : ℝ × ThresholdAction × ℝ :=
  let θ_old := p₀ - D * ε_L
  let θ_new := p₀ - α * D * ε_L - δ
  let Δθ := θ_new - θ_old
  if 0 < Δθ then (θ_new, .raise, Δθ)
  else if Δθ < 0 then (θ_new, .lower, -Δθ)
  else (θ_new, .unchanged, Δθ)

/-- Correctness specification of `hhThresholdAdjust` matching `alg:HH-threshold`. -/
theorem hhThresholdAdjust_spec (D ε_L α δ p₀ : ℝ) :
    let res := hhThresholdAdjust D ε_L α δ p₀
    let θ_old := p₀ - D * ε_L
    let Δθ := (1 - α) * D * ε_L - δ
    res.1 = p₀ - α * D * ε_L - δ ∧
    res.2.2 = |res.1 - θ_old| ∧
    res.2.2 = |Δθ| ∧
    0 ≤ res.2.2 ∧
    (res.2.1 = .raise ↔ 0 < Δθ) ∧
    (res.2.1 = .lower ↔ Δθ < 0) ∧
    (res.2.1 = .unchanged ↔ Δθ = 0) := by
  have hΔ : (p₀ - α * D * ε_L - δ) - (p₀ - D * ε_L) = (1 - α) * D * ε_L - δ := by ring
  dsimp only [hhThresholdAdjust]; rw [hΔ]
  split_ifs with hpos hneg
  · refine ⟨rfl, by rw [hΔ, abs_of_pos hpos], (abs_of_pos hpos).symm, hpos.le,
      by simp [hpos], by simp [not_lt_of_gt hpos], by simp [hpos.ne']⟩
  · refine ⟨rfl, by rw [hΔ, abs_of_neg hneg], (abs_of_neg hneg).symm, (neg_pos.mpr hneg).le,
      by simp [hpos], by simp [hneg], by simp [hneg.ne]⟩
  · have hzero : (1 - α) * D * ε_L - δ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    refine ⟨rfl, by rw [hΔ, hzero, abs_zero], by rw [hzero, abs_zero], hzero.ge,
      by simp [hpos], by simp [hneg], by simp [hzero]⟩

/-- Retaining optimality under `hhThresholdAdjust`: whenever `p₀ ≤ P_PC xStar` and the TV bounds
hold, `xStar` lies in `heavyHitterSet P_ε_apx (hhThresholdAdjust D ε_L α δ p₀).1`. -/
theorem hhThresholdAdjust_retains_opt {Ω : Type*} [Fintype Ω]
    {P_PC P_APC P_ε_apx : Ω → ℝ} (hP_PC : ProbabilityTheory.IsProbDist P_PC)
    (hP_apx : ProbabilityTheory.IsProbDist P_ε_apx)
    (D ε_L α δ p₀ : ℝ) (h_apx : ProbabilityTheory.tvDistVec P_APC P_PC ≤ δ)
    (h_noise : ProbabilityTheory.tvDistVec P_ε_apx P_APC ≤ α * D * ε_L)
    {xStar : Ω} (hp₀ : p₀ ≤ P_PC xStar) :
    xStar ∈ heavyHitterSet P_ε_apx (hhThresholdAdjust D ε_L α δ p₀).1 := by
  have hspec := (hhThresholdAdjust_spec D ε_L α δ p₀).1
  have htr := (depth_vs_threshold_tradeoff hP_PC hP_apx D ε_L α δ h_apx h_noise xStar).1
  exact htr _ (by rw [hspec]; linarith)

end DepthThreshold

end Papers.arxiv_2608_01121
