module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xin, Yan Xie, Shihua Gong, "A
   Geometry-Robust Ne\v{c}as-Type Inequality for Stokes Preconditioning", arXiv:2611.11442 (v2),
   https://arxiv.org/abs/2611.11442v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2611_11442.NormEquivalence
public import Papers.arxiv_2611_11442.StokesMatrix

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Application to Stokes Preconditioning

Formalizes Section 4 (`\label{sec:preconditioning}`, `main.tex:609-770`) of Xin--Xie--Gong
(`arXiv:2611.11442v2`) under standard Lean axioms, building on `NormEquivalence` and
`StokesMatrix`:

* `continuousSchurForm`, `continuousSchurForm_eq_sSup`, `continuousSchurForm_equiv`,
  `continuousSchurForm_le_norm_sq`, `necas_iff_infsup_schur`:
  the continuous Schur complement quadratic form `⟨Sq, q⟩ = ‖∇q‖_{-1,Ω}²`, its variational
  characterization, classical inf-sup equivalence `C_N(Ω) = β(Ω)⁻¹`, and two-sided equivalence
  `c_d² ‖q‖_{K_δ}² ≤ ⟨Sq, q⟩ ≤ (1 + CH²) ‖q‖_{K_δ}²`.
* `stokesUpperPreconditioner`, `stokesUpperPreconditioner_solve_iff`: the upper triangular block
  preconditioner
  `[A_hat, Bᵀ; 0, -P]` and its exact block back-substitution.
* `stokes_preconditioning_spectral_bounds`, `galerkin_stokes_preconditioning_bounds`, and
  `stokes_preconditioning_spectral_bounds_of_isBoundedLipschitzDomain`: combining the continuous
  norm equivalence with
  uniform discrete comparison bounds to enclose `spectrum ℝ (R_δ⁻¹ * S_h)` and bound the
  preconditioned condition number `μ_max / μ_min`.
* `discrete_stokes_preconditioning_witness`: non-vacuity finite-dimensional `2 × 2` SPD
  realization.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11442

open Bornology Matrix MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped InnerProductSpace Matrix

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section ContinuousSchur

variable {d : ℕ}

/-- Continuous pressure Schur complement quadratic form `⟨S q, q⟩ = ‖∇q‖_{-1,Ω}²`
(`main.tex:661-662`). -/
def continuousSchurForm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  gradNegNorm Ω q ^ 2

/-- Unfolding identity for `continuousSchurForm`. -/
theorem continuousSchurForm_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    continuousSchurForm Ω q = gradNegNorm Ω q ^ 2 := by
  unfold continuousSchurForm; rfl

/-- `continuousSchurForm Ω q` is nonnegative. -/
theorem continuousSchurForm_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ continuousSchurForm Ω q :=
  sq_nonneg _

private lemma sSup_abs_div_sq_eq {α : Type*} (f g : α → ℝ) (hg_nn : ∀ v, 0 ≤ g v)
    (hbdd : BddAbove {r : ℝ | ∃ v : α, g v ≠ 0 ∧ r = |f v| / g v}) :
    (sSup {r : ℝ | ∃ v : α, g v ≠ 0 ∧ r = |f v| / g v}) ^ 2 =
      sSup {r : ℝ | ∃ v : α, g v ≠ 0 ∧ r = f v ^ 2 / g v ^ 2} := by
  let S₁ : Set ℝ := {r : ℝ | ∃ v : α, g v ≠ 0 ∧ r = |f v| / g v}
  let S₂ : Set ℝ := {r : ℝ | ∃ v : α, g v ≠ 0 ∧ r = f v ^ 2 / g v ^ 2}
  change sSup S₁ ^ 2 = sSup S₂
  by_cases hne1 : S₁.Nonempty
  · have hne2 : S₂.Nonempty := by
      rcases hne1 with ⟨_, v, hv, _⟩
      exact ⟨_, v, hv, rfl⟩
    have hS1_nn : 0 ≤ sSup S₁ := by
      rcases hne1 with ⟨r, v, hv, hr⟩
      have h0 : 0 ≤ r := by rw [hr]; exact div_nonneg (abs_nonneg _) (hg_nn v)
      exact h0.trans (le_csSup hbdd ⟨v, hv, hr⟩)
    have hbdd2 : BddAbove S₂ := by
      refine ⟨sSup S₁ ^ 2, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hr : |f v| / g v ≤ sSup S₁ := le_csSup hbdd ⟨v, hv, rfl⟩
      rw [← sq_abs (f v), ← div_pow]
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hg_nn v)) hr 2
    have hS2_nn : 0 ≤ sSup S₂ := by
      rcases hne2 with ⟨r, v, hv, hr⟩
      have h0 : 0 ≤ r := by rw [hr]; positivity
      exact h0.trans (le_csSup hbdd2 ⟨v, hv, hr⟩)
    refine le_antisymm ?_ (csSup_le hne2 fun _ ⟨v, hv, hr⟩ ↦ by
      rw [hr, ← sq_abs (f v), ← div_pow]
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hg_nn v)) (le_csSup hbdd ⟨v, hv, rfl⟩) 2)
    have hrt : sSup S₁ ≤ Real.sqrt (sSup S₂) := by
      refine csSup_le hne1 ?_
      rintro _ ⟨v, hv, rfl⟩
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, sq_abs]
      exact le_csSup hbdd2 ⟨v, hv, rfl⟩
    have hsq := pow_le_pow_left₀ hS1_nn hrt 2
    rwa [Real.sq_sqrt hS2_nn] at hsq
  · have hne2 : ¬ S₂.Nonempty := fun ⟨_, v, hv, _⟩ ↦ hne1 ⟨_, v, hv, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne1, Set.not_nonempty_iff_eq_empty.mp hne2,
      Real.sSup_empty]
    ring

private lemma gradNegNorm_eq_sSup_norm_ne (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    gradNegNorm Ω q = sSup {r : ℝ | ∃ v : SobolevH10Vec Ω,
      ‖sobolevGradL (sobolevH10VecInclL v)‖ ≠ 0 ∧
      r = |⟪q, sobolevDivH10L v⟫_ℝ| / ‖sobolevGradL (sobolevH10VecInclL v)‖} := by
  rw [gradNegNorm_def]
  refine congrArg sSup (Set.ext fun r ↦ ?_)
  exact exists_congr fun v ↦ and_congr_left fun _ ↦ norm_ne_zero_iff.symm

private lemma bddAbove_abs_div_norm_set (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    BddAbove {r : ℝ | ∃ v : SobolevH10Vec Ω,
      ‖sobolevGradL (sobolevH10VecInclL v)‖ ≠ 0 ∧
      r = |⟪q, sobolevDivH10L v⟫_ℝ| / ‖sobolevGradL (sobolevH10VecInclL v)‖} := by
  refine ⟨gradNegNorm Ω q, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))).mpr
    (abs_inner_sobolevDivH10L_le Ω q v)

private lemma sSup_schur_norm_ne_eq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    sSup {r : ℝ | ∃ v : SobolevH10Vec Ω,
        ‖sobolevGradL (sobolevH10VecInclL v)‖ ≠ 0 ∧
        r = (⟪q, sobolevDivH10L v⟫_ℝ) ^ 2 / ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2} =
      sSup {r : ℝ | ∃ v : SobolevH10Vec Ω,
        sobolevGradL (sobolevH10VecInclL v) ≠ 0 ∧
        r = (⟪q, sobolevDivH10L v⟫_ℝ) ^ 2 / ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2} := by
  refine congrArg sSup (Set.ext fun r ↦ ?_)
  exact exists_congr fun v ↦ and_congr_left fun _ ↦ norm_ne_zero_iff

/-- Variational supremum characterization of the continuous Schur complement quadratic form:
`⟨S q, q⟩ = sup_{∇v ≠ 0} ⟨q, ∇·v⟩² / ‖∇v‖²`. -/
theorem continuousSchurForm_eq_sSup (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    continuousSchurForm Ω q =
      sSup {r : ℝ | ∃ v : SobolevH10Vec Ω,
        sobolevGradL (sobolevH10VecInclL v) ≠ 0 ∧
        r = (⟪q, sobolevDivH10L v⟫_ℝ) ^ 2 / ‖sobolevGradL (sobolevH10VecInclL v)‖ ^ 2} :=
  (continuousSchurForm_def Ω q).trans <|
    (congrArg (· ^ 2) (gradNegNorm_eq_sSup_norm_ne Ω q)).trans <|
      (sSup_abs_div_sq_eq (fun v ↦ ⟪q, sobolevDivH10L v⟫_ℝ)
        (fun v ↦ ‖sobolevGradL (sobolevH10VecInclL v)‖) (fun _ ↦ norm_nonneg _)
        (bddAbove_abs_div_norm_set Ω q)).trans (sSup_schur_norm_ne_eq Ω q)

/-- **Continuous Schur complement equivalence** (`\label{eq:continuous_schur_K}`,
`main.tex:670-675`): for `2 ≤ d`, there exists `c_d > 0` depending only on `d` such that on
any bounded connected open domain `Ω ⊆ ℝ^d` satisfying `AdmitsBoundaryHardy Ω CH`,
`c_d² ‖q‖_{K_δ}² ≤ ⟨S q, q⟩ ≤ (1 + CH²) ‖q‖_{K_δ}²` for all `q ∈ L²₀(Ω)`. -/
theorem continuousSchurForm_equiv (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ {CH : ℝ}, AdmitsBoundaryHardy Ω CH →
        ∀ q ∈ l2ZeroMeanSubmodule Ω,
          c_d ^ 2 * kDeltaNorm Ω q ^ 2 ≤ continuousSchurForm Ω q ∧
            continuousSchurForm Ω q ≤ (1 + CH ^ 2) * kDeltaNorm Ω q ^ 2 := by
  obtain ⟨c_d, hc_pos, hequiv⟩ := cor_delta_equivalence d hd
  refine ⟨c_d, hc_pos, fun Ω hΩ_bdd hΩ_conn CH hHardy q hq ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hequiv Ω hΩ_bdd hΩ_conn hHardy q hq
  rw [continuousSchurForm_def]
  refine ⟨?_, ?_⟩
  · calc c_d ^ 2 * kDeltaNorm Ω q ^ 2
        = (c_d * kDeltaNorm Ω q) ^ 2 := by ring
      _ ≤ gradNegNorm Ω q ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc_pos.le (kDeltaNorm_nonneg Ω q)) hl 2
  · calc gradNegNorm Ω q ^ 2
        ≤ (Real.sqrt (1 + CH ^ 2) * kDeltaNorm Ω q) ^ 2 :=
          pow_le_pow_left₀ (gradNegNorm_nonneg Ω q) hu 2
      _ = (1 + CH ^ 2) * kDeltaNorm Ω q ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- Lipschitz-domain specialization of `continuousSchurForm_equiv`. -/
theorem continuousSchurForm_equiv_of_isBoundedLipschitzDomain (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∃ CH : ℝ, 0 < CH ∧ AdmitsBoundaryHardy Ω CH ∧
          ∀ q ∈ l2ZeroMeanSubmodule Ω,
            c_d ^ 2 * kDeltaNorm Ω q ^ 2 ≤ continuousSchurForm Ω q ∧
              continuousSchurForm Ω q ≤ (1 + CH ^ 2) * kDeltaNorm Ω q ^ 2 := by
  obtain ⟨c_d, hc_pos, hequiv⟩ := continuousSchurForm_equiv d hd
  refine ⟨c_d, hc_pos, fun Ω hΩ_lip hΩ_conn ↦ ?_⟩
  obtain ⟨CH, hCH_pos, hHardy⟩ := lem_boundary_hardy hΩ_lip
  exact ⟨CH, hCH_pos, hHardy,
    hequiv Ω (isBoundedLipschitzDomain_iff.mp hΩ_lip).1 hΩ_conn hHardy⟩

/-- Classical upper bound for the continuous Schur complement:
`⟨S q, q⟩ ≤ ‖q‖_{L²(Ω)}²` (`main.tex:666-668`). -/
theorem continuousSchurForm_le_norm_sq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    continuousSchurForm Ω q ≤ ‖q‖ ^ 2 := by
  rw [continuousSchurForm_def]
  exact pow_le_pow_left₀ (gradNegNorm_nonneg Ω q) (gradNegNorm_le_norm Ω q) 2

/-- Equivalence between the classical Nečas inequality with constant `β⁻¹` and the continuous
Stokes Schur lower bound `β² ‖q‖² ≤ ⟨S q, q⟩` (`main.tex:629-633, 666-668`). -/
theorem necas_iff_infsup_schur (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {β : ℝ} (hβ : 0 < β) :
    (∀ q ∈ l2ZeroMeanSubmodule Ω, β ^ 2 * ‖q‖ ^ 2 ≤ continuousSchurForm Ω q) ↔
      (∀ q ∈ l2ZeroMeanSubmodule Ω, ‖q‖ ≤ β⁻¹ * gradNegNorm Ω q) := by
  constructor
  · intro h q hq
    have hsq := h q hq
    rw [continuousSchurForm_def, ← mul_pow] at hsq
    have h1 : β * ‖q‖ ≤ gradNegNorm Ω q :=
      le_of_sq_le_sq hsq (gradNegNorm_nonneg Ω q)
    rwa [le_inv_mul_iff₀ hβ]
  · intro h q hq
    have h1 : β * ‖q‖ ≤ gradNegNorm Ω q := (le_inv_mul_iff₀ hβ).mp (h q hq)
    rw [continuousSchurForm_def]
    calc β ^ 2 * ‖q‖ ^ 2 = (β * ‖q‖) ^ 2 := by ring
      _ ≤ gradNegNorm Ω q ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hβ.le (norm_nonneg q)) h1 2

/-- Classical two-sided Schur bounds `β² ‖q‖² ≤ ⟨S q, q⟩ ≤ ‖q‖²` under an inf-sup constant
`β > 0`. -/
theorem continuousSchurForm_classical_bounds (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {β : ℝ} (hβ : 0 < β)
    (hnecas : ∀ q ∈ l2ZeroMeanSubmodule Ω, ‖q‖ ≤ β⁻¹ * gradNegNorm Ω q)
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hq : q ∈ l2ZeroMeanSubmodule Ω) :
    β ^ 2 * ‖q‖ ^ 2 ≤ continuousSchurForm Ω q ∧ continuousSchurForm Ω q ≤ ‖q‖ ^ 2 :=
  ⟨(necas_iff_infsup_schur Ω hβ).mpr hnecas q hq, continuousSchurForm_le_norm_sq Ω q⟩

end ContinuousSchur

section UpperBlockPreconditioner

/-- Upper triangular Stokes block preconditioner `𝒫_U = [A_hat, Bᵀ; 0, -P]`
(`\label{eq:stokes_block_preconditioner}`, `main.tex:762-769`). -/
def stokesUpperPreconditioner {m n : ℕ} (A_hat : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks A_hat Bᵀ 0 (-P)

/-- Unfolding identity for `stokesUpperPreconditioner`. -/
theorem stokesUpperPreconditioner_def {m n : ℕ} (A_hat : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    stokesUpperPreconditioner A_hat B P = Matrix.fromBlocks A_hat Bᵀ 0 (-P) := by
  unfold stokesUpperPreconditioner; rfl

@[simp]
theorem stokesUpperPreconditioner_apply_inl_inl {m n : ℕ} (A_hat : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin m) :
    stokesUpperPreconditioner A_hat B P (Sum.inl i) (Sum.inl j) = A_hat i j := by
  rw [stokesUpperPreconditioner_def, Matrix.fromBlocks_apply₁₁]

@[simp]
theorem stokesUpperPreconditioner_apply_inl_inr {m n : ℕ} (A_hat : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    stokesUpperPreconditioner A_hat B P (Sum.inl i) (Sum.inr j) = Bᵀ i j := by
  rw [stokesUpperPreconditioner_def, Matrix.fromBlocks_apply₁₂]

@[simp]
theorem stokesUpperPreconditioner_apply_inr_inl {m n : ℕ} (A_hat : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin m) :
    stokesUpperPreconditioner A_hat B P (Sum.inr i) (Sum.inl j) = 0 := by
  rw [stokesUpperPreconditioner_def, Matrix.fromBlocks_apply₂₁]; rfl

@[simp]
theorem stokesUpperPreconditioner_apply_inr_inr {m n : ℕ} (A_hat : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    stokesUpperPreconditioner A_hat B P (Sum.inr i) (Sum.inr j) = -P i j := by
  rw [stokesUpperPreconditioner_def, Matrix.fromBlocks_apply₂₂]; rfl

/-- Exact back-substitution for the upper triangular Stokes block preconditioner `𝒫_U`:
solving `[A_hat, Bᵀ; 0, -P] (u, p) = (f, g)` when `A_hat.PosDef` and `P.PosDef` is equivalent
to `p = -(P⁻¹ *ᵥ g)` and `u = A_hat⁻¹ *ᵥ (f - Bᵀ *ᵥ p)`. -/
theorem stokesUpperPreconditioner_solve_iff {m n : ℕ}
    {A_hat : Matrix (Fin m) (Fin m) ℝ} (hA : A_hat.PosDef)
    (B : Matrix (Fin n) (Fin m) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (u : Fin m → ℝ) (p : Fin n → ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ) :
    stokesUpperPreconditioner A_hat B P *ᵥ Sum.elim u p = Sum.elim f g ↔
      p = -(P⁻¹ *ᵥ g) ∧ u = A_hat⁻¹ *ᵥ (f - Bᵀ *ᵥ p) := by
  let _ := hA.isUnit.invertible
  let _ := hP.isUnit.invertible
  have hcomp_l : (Sum.elim u p) ∘ Sum.inl = u := rfl
  have hcomp_r : (Sum.elim u p) ∘ Sum.inr = p := rfl
  rw [stokesUpperPreconditioner_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    Matrix.neg_mulVec, zero_add, hcomp_l, hcomp_r]
  have helim : Sum.elim (A_hat *ᵥ u + Bᵀ *ᵥ p) (-(P *ᵥ p)) = Sum.elim f g ↔
      A_hat *ᵥ u + Bᵀ *ᵥ p = f ∧ -(P *ᵥ p) = g := by
    constructor
    · intro h
      refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
      · simpa using congrFun h (Sum.inl i)
      · simpa using congrFun h (Sum.inr j)
    · rintro ⟨h1, h2⟩
      funext x
      rcases x with i | j <;> simp [h1, h2]
  rw [helim]
  constructor
  · rintro ⟨h1, h2⟩
    have hp : p = -(P⁻¹ *ᵥ g) := by
      have hPp : P *ᵥ p = -g := neg_eq_iff_eq_neg.mp h2
      calc p = (P⁻¹ * P) *ᵥ p := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
        _ = P⁻¹ *ᵥ (P *ᵥ p) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = P⁻¹ *ᵥ (-g) := by rw [hPp]
        _ = -(P⁻¹ *ᵥ g) := Matrix.mulVec_neg _ _
    have hu : u = A_hat⁻¹ *ᵥ (f - Bᵀ *ᵥ p) := by
      have hAu : A_hat *ᵥ u = f - Bᵀ *ᵥ p := eq_sub_of_add_eq h1
      calc u = (A_hat⁻¹ * A_hat) *ᵥ u := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
        _ = A_hat⁻¹ *ᵥ (A_hat *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = A_hat⁻¹ *ᵥ (f - Bᵀ *ᵥ p) := by rw [hAu]
    exact ⟨hp, hu⟩
  · rintro ⟨hp, hu⟩
    refine ⟨?_, ?_⟩
    · calc A_hat *ᵥ u + Bᵀ *ᵥ p
          = A_hat *ᵥ (A_hat⁻¹ *ᵥ (f - Bᵀ *ᵥ p)) + Bᵀ *ᵥ p := by rw [hu]
        _ = (A_hat * A_hat⁻¹) *ᵥ (f - Bᵀ *ᵥ p) + Bᵀ *ᵥ p := by rw [Matrix.mulVec_mulVec]
        _ = (f - Bᵀ *ᵥ p) + Bᵀ *ᵥ p := by rw [Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
        _ = f := sub_add_cancel _ _
    · calc -(P *ᵥ p) = -(P *ᵥ (-(P⁻¹ *ᵥ g))) := by rw [hp]
        _ = P *ᵥ (P⁻¹ *ᵥ g) := by rw [Matrix.mulVec_neg, neg_neg]
        _ = (P * P⁻¹) *ᵥ g := Matrix.mulVec_mulVec _ _ _
        _ = g := by rw [Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

end UpperBlockPreconditioner

section UniformPreconditioning

/-- Spectral equivalence and condition-number enclosure for a discrete Schur complement `S_h`
preconditioned by `R_δ` with constants `c, C`:
1. Quadratic-form equivalence `c (qᵀ R_δ q) ≤ qᵀ S_h q ≤ C (qᵀ R_δ q)`,
2. Eigenvalue enclosure `spectrum ℝ (R_δ⁻¹ * S_h) ⊆ [c, C]`,
3. Condition-number bound `μ_max / μ_min ≤ C / c`. -/
def DiscretePreconditionerBounds {n : ℕ}
    (S_h R_δ : Matrix (Fin n) (Fin n) ℝ) (c C : ℝ) : Prop :=
  (∀ q : Fin n → ℝ,
    c * (q ⬝ᵥ (R_δ *ᵥ q)) ≤ q ⬝ᵥ (S_h *ᵥ q) ∧
    q ⬝ᵥ (S_h *ᵥ q) ≤ C * (q ⬝ᵥ (R_δ *ᵥ q))) ∧
  (∀ μ ∈ spectrum ℝ (R_δ⁻¹ * S_h), μ ∈ Icc c C) ∧
  (∀ μ_max ∈ spectrum ℝ (R_δ⁻¹ * S_h),
    ∀ μ_min ∈ spectrum ℝ (R_δ⁻¹ * S_h), μ_max / μ_min ≤ C / c)

/-- Unfolding identity for `DiscretePreconditionerBounds`. -/
theorem discretePreconditionerBounds_def {n : ℕ}
    (S_h R_δ : Matrix (Fin n) (Fin n) ℝ) (c C : ℝ) :
    DiscretePreconditionerBounds S_h R_δ c C ↔
      (∀ q : Fin n → ℝ,
        c * (q ⬝ᵥ (R_δ *ᵥ q)) ≤ q ⬝ᵥ (S_h *ᵥ q) ∧
        q ⬝ᵥ (S_h *ᵥ q) ≤ C * (q ⬝ᵥ (R_δ *ᵥ q))) ∧
      (∀ μ ∈ spectrum ℝ (R_δ⁻¹ * S_h), μ ∈ Icc c C) ∧
      (∀ μ_max ∈ spectrum ℝ (R_δ⁻¹ * S_h),
        ∀ μ_min ∈ spectrum ℝ (R_δ⁻¹ * S_h), μ_max / μ_min ≤ C / c) := by
  unfold DiscretePreconditionerBounds; rfl

/-- **End-to-end geometry-robust discrete Stokes spectral comparison**
(`\label{eq:discrete_schur_comparison}`, `main.tex:743-758`): for `2 ≤ d`, there exists `c_d > 0`
depending only on `d` such that on any bounded connected open domain `Ω ⊆ ℝ^d` admitting the
boundary Hardy inequality `AdmitsBoundaryHardy Ω CH`, any SPD discrete Schur/Riesz matrices
`S = discreteSchurMatrix A_h B_h`, `R = discreteRieszMatrix M_p L_p` uniformly comparable
(`c₁, C₁` and `c₂, C₂`) to `continuousSchurForm` and `kDeltaNorm^2` on a mean-zero pressure
subspace `Q_h : (Fin n → ℝ) → l2ZeroMeanSubmodule Ω` satisfy:
1. `(c₁ * c_d² / C₂) (qᵀ R q) ≤ qᵀ S q ≤ (C₁ * (1 + CH²) / c₂) (qᵀ R q)`,
2. `spectrum ℝ (R⁻¹ * S) ⊆ [c₁ * c_d² / C₂, C₁ * (1 + CH²) / c₂]`,
3. `μ_max / μ_min ≤ (C₁ * (1 + CH²) / c₂) / (c₁ * c_d² / C₂)`. -/
theorem stokes_preconditioning_spectral_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ {m n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ {CH : ℝ}, AdmitsBoundaryHardy Ω CH →
        ∀ {A_h : Matrix (Fin m) (Fin m) ℝ}, A_h.PosDef →
        ∀ (B_h : Matrix (Fin n) (Fin m) ℝ)
          {M_p L_p : Matrix (Fin n) (Fin n) ℝ}, M_p.PosDef → L_p.PosDef →
        ∀ (Q_h : (Fin n → ℝ) → l2ZeroMeanSubmodule Ω)
          {c₁ C₁ c₂ C₂ : ℝ}, 0 < c₁ → 0 < C₁ → 0 < c₂ → 0 < C₂ →
        (∀ q : Fin n → ℝ,
          c₁ * continuousSchurForm Ω (Q_h q :
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ≤
            q ⬝ᵥ (discreteSchurMatrix A_h B_h *ᵥ q) ∧
          q ⬝ᵥ (discreteSchurMatrix A_h B_h *ᵥ q) ≤
            C₁ * continuousSchurForm Ω (Q_h q :
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) →
        (∀ q : Fin n → ℝ,
          c₂ * kDeltaNorm Ω (Q_h q :
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2 ≤
            q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) ∧
          q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) ≤
            C₂ * kDeltaNorm Ω (Q_h q :
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2) →
        DiscretePreconditionerBounds (discreteSchurMatrix A_h B_h)
          (discreteRieszMatrix M_p L_p) (c₁ * c_d ^ 2 / C₂) (C₁ * (1 + CH ^ 2) / c₂) := by
  obtain ⟨c_d, hc_pos, hequiv⟩ := continuousSchurForm_equiv d hd
  refine ⟨c_d, hc_pos, fun Ω hΩ_bdd hΩ_conn CH hHardy A_h hA B_h M_p L_p hM hL Q_h
      c₁ C₁ c₂ C₂ hc₁ hC₁ hc₂ hC₂ hS hR ↦ ?_⟩
  have hbound : ∀ q : Fin _ → ℝ,
      (c₁ * c_d ^ 2 / C₂) * (q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q)) ≤
        q ⬝ᵥ (discreteSchurMatrix A_h B_h *ᵥ q) ∧
      q ⬝ᵥ (discreteSchurMatrix A_h B_h *ᵥ q) ≤
        (C₁ * (1 + CH ^ 2) / c₂) * (q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q)) := by
    refine discrete_schur_comparison (discreteSchurMatrix A_h B_h)
      (discreteRieszMatrix M_p L_p)
      (fun q ↦ (Q_h q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      hc₁ hC₁ hc₂ hC₂ (sq_pos_of_pos hc_pos) (by positivity)
      (fun q ↦ by simpa only [continuousSchurForm_def] using hS q)
      hR
      (fun q ↦ by
        simpa only [continuousSchurForm_def] using
          hequiv Ω hΩ_bdd hΩ_conn hHardy _ (Q_h q).2)
  have hSh : (discreteSchurMatrix A_h B_h).IsHermitian := discreteSchurMatrix_isHermitian hA B_h
  have hRpd : (discreteRieszMatrix M_p L_p).PosDef := discreteRieszMatrix_posDef hM hL
  have hc_pos' : 0 < c₁ * c_d ^ 2 / C₂ := by positivity
  rw [discretePreconditionerBounds_def]
  refine ⟨hbound,
    spectrum_preconditioned_mem_Icc hSh hRpd hbound,
    fun μ_max hmax μ_min hmin ↦
      conditionNumber_preconditioned_le hSh hRpd hc_pos' hbound hmax hmin⟩

/-- Galerkin specialization of `stokes_preconditioning_spectral_bounds` with velocity stiffness
matrix `A_h = stiffnessMatrix Ω φ`, divergence coupling `B_h = divergenceCouplingMatrix Ω ψ φ`,
and pressure basis span `Q_h q = ∑ i, q i • ψ i`. -/
theorem galerkin_stokes_preconditioning_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ {m n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ {CH : ℝ}, AdmitsBoundaryHardy Ω CH →
        ∀ {φ : Fin m → SobolevH10Vec Ω}, LinearIndependent ℝ φ →
        ∀ (ψ : Fin n → l2ZeroMeanSubmodule Ω)
          {M_p L_p : Matrix (Fin n) (Fin n) ℝ}, M_p.PosDef → L_p.PosDef →
        ∀ {c₁ C₁ c₂ C₂ : ℝ}, 0 < c₁ → 0 < C₁ → 0 < c₂ → 0 < C₂ →
        (∀ q : Fin n → ℝ,
          c₁ * continuousSchurForm Ω ((∑ i, q i • ψ i : l2ZeroMeanSubmodule Ω) :
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ≤
            q ⬝ᵥ (discreteSchurMatrix (stiffnessMatrix Ω φ)
              (divergenceCouplingMatrix Ω ψ φ) *ᵥ q) ∧
          q ⬝ᵥ (discreteSchurMatrix (stiffnessMatrix Ω φ)
              (divergenceCouplingMatrix Ω ψ φ) *ᵥ q) ≤
            C₁ * continuousSchurForm Ω ((∑ i, q i • ψ i : l2ZeroMeanSubmodule Ω) :
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) →
        (∀ q : Fin n → ℝ,
          c₂ * kDeltaNorm Ω ((∑ i, q i • ψ i : l2ZeroMeanSubmodule Ω) :
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2 ≤
            q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) ∧
          q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) ≤
            C₂ * kDeltaNorm Ω ((∑ i, q i • ψ i : l2ZeroMeanSubmodule Ω) :
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2) →
        DiscretePreconditionerBounds
          (discreteSchurMatrix (stiffnessMatrix Ω φ) (divergenceCouplingMatrix Ω ψ φ))
          (discreteRieszMatrix M_p L_p) (c₁ * c_d ^ 2 / C₂) (C₁ * (1 + CH ^ 2) / c₂) := by
  obtain ⟨c_d, hc_pos, hspec⟩ := stokes_preconditioning_spectral_bounds d hd
  exact ⟨c_d, hc_pos, fun Ω hΩ_bdd hΩ_conn CH hHardy φ hφ ψ M_p L_p hM hL
      c₁ C₁ c₂ C₂ hc₁ hC₁ hc₂ hC₂ hS hR ↦
    hspec Ω hΩ_bdd hΩ_conn hHardy (stiffnessMatrix_posDef hΩ_bdd hφ)
      (divergenceCouplingMatrix Ω ψ φ) hM hL (fun q ↦ ∑ i, q i • ψ i)
      hc₁ hC₁ hc₂ hC₂ hS hR⟩

/-- Bounded connected Lipschitz domain specialization of
`stokes_preconditioning_spectral_bounds`. -/
theorem stokes_preconditioning_spectral_bounds_of_isBoundedLipschitzDomain
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∃ CH : ℝ, 0 < CH ∧ AdmitsBoundaryHardy Ω CH ∧
          ∀ {m n : ℕ} {A_h : Matrix (Fin m) (Fin m) ℝ}, A_h.PosDef →
          ∀ (B_h : Matrix (Fin n) (Fin m) ℝ)
            {M_p L_p : Matrix (Fin n) (Fin n) ℝ}, M_p.PosDef → L_p.PosDef →
          ∀ (Q_h : (Fin n → ℝ) → l2ZeroMeanSubmodule Ω)
            {c₁ C₁ c₂ C₂ : ℝ}, 0 < c₁ → 0 < C₁ → 0 < c₂ → 0 < C₂ →
          (∀ q : Fin n → ℝ,
            c₁ * continuousSchurForm Ω (Q_h q :
                Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ≤
              q ⬝ᵥ (discreteSchurMatrix A_h B_h *ᵥ q) ∧
            q ⬝ᵥ (discreteSchurMatrix A_h B_h *ᵥ q) ≤
              C₁ * continuousSchurForm Ω (Q_h q :
                Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) →
          (∀ q : Fin n → ℝ,
            c₂ * kDeltaNorm Ω (Q_h q :
                Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2 ≤
              q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) ∧
            q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q) ≤
              C₂ * kDeltaNorm Ω (Q_h q :
                Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2) →
          DiscretePreconditionerBounds (discreteSchurMatrix A_h B_h)
            (discreteRieszMatrix M_p L_p) (c₁ * c_d ^ 2 / C₂) (C₁ * (1 + CH ^ 2) / c₂) := by
  obtain ⟨c_d, hc_pos, hspec⟩ := stokes_preconditioning_spectral_bounds d hd
  refine ⟨c_d, hc_pos, fun Ω hΩ_lip hΩ_conn ↦ ?_⟩
  obtain ⟨CH, hCH_pos, hHardy⟩ := lem_boundary_hardy hΩ_lip
  refine ⟨CH, hCH_pos, hHardy, ?_⟩
  intro m n A_h hA B_h M_p L_p hM hL Q_h c₁ C₁ c₂ C₂ hc₁ hC₁ hc₂ hC₂ hS hR
  exact hspec Ω (isBoundedLipschitzDomain_iff.mp hΩ_lip).1 hΩ_conn hHardy hA B_h hM hL Q_h
    hc₁ hC₁ hc₂ hC₂ hS hR

end UniformPreconditioning

section NonVacuityWitness

private lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hi_pos : 0 < x i * x i := mul_self_pos.mpr hi
    have hle : x i * x i ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
    exact mul_pos hc (lt_of_lt_of_le hi_pos hle)

private lemma inv_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Non-vacuous finite-dimensional `2 × 2` SPD Stokes preconditioning witness (`n = 2, m = 2`):
`A_h = 2 I₂`, `B_h = I₂`, `M_p = I₂`, `L_p = 2 I₂` satisfy all SPD, discrete Riesz, spectral
enclosure (`μ ∈ [3/4, 3/4]`), and condition number (`μ_max / μ_min ≤ 1`) conclusions. -/
theorem discrete_stokes_preconditioning_witness :
    let A_h : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let B_h : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M_p : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L_p : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let S_h := discreteSchurMatrix A_h B_h
    let R_δ := discreteRieszMatrix M_p L_p
    A_h.PosDef ∧ M_p.PosDef ∧ L_p.PosDef ∧ R_δ.PosDef ∧
      S_h = (1 / 2 : ℝ) • 1 ∧ R_δ = (2 / 3 : ℝ) • 1 ∧
      (∀ q : Fin 2 → ℝ,
        (3 / 4 : ℝ) * (q ⬝ᵥ (R_δ *ᵥ q)) ≤ q ⬝ᵥ (S_h *ᵥ q) ∧
        q ⬝ᵥ (S_h *ᵥ q) ≤ (3 / 4 : ℝ) * (q ⬝ᵥ (R_δ *ᵥ q))) ∧
      (∀ μ ∈ spectrum ℝ (R_δ⁻¹ * S_h), μ ∈ Icc (3 / 4 : ℝ) (3 / 4 : ℝ)) ∧
      (∀ μ_max ∈ spectrum ℝ (R_δ⁻¹ * S_h),
        ∀ μ_min ∈ spectrum ℝ (R_δ⁻¹ * S_h), μ_max / μ_min ≤ 1) := by
  let A_h : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let B_h : Matrix (Fin 2) (Fin 2) ℝ := 1
  let M_p : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L_p : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hA : A_h.PosDef := posDef_smul_one (by norm_num)
  have hM : M_p.PosDef := by simpa [M_p] using posDef_smul_one (n := 2) one_pos
  have hL : L_p.PosDef := posDef_smul_one (by norm_num)
  have hRpd : (discreteRieszMatrix M_p L_p).PosDef := discreteRieszMatrix_posDef hM hL
  have hS_eq : discreteSchurMatrix A_h B_h = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [discreteSchurMatrix_def]
    dsimp [A_h, B_h]
    rw [inv_smul_one (by norm_num), Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    norm_num
  have h1_inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := inv_one
  have hR_eq : discreteRieszMatrix M_p L_p = (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [discreteRieszMatrix_def]
    dsimp [M_p, L_p]
    rw [h1_inv, inv_smul_one (by norm_num),
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 : ℝ)⁻¹ • 1 = (3 / 2 : ℝ) • 1 by
        conv_lhs => lhs; rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
        rw [← add_smul]
        norm_num,
      inv_smul_one (by norm_num)]
    norm_num
  have hbound : ∀ q : Fin 2 → ℝ,
      (3 / 4 : ℝ) * (q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q)) ≤
        q ⬝ᵥ (discreteSchurMatrix A_h B_h *ᵥ q) ∧
      q ⬝ᵥ (discreteSchurMatrix A_h B_h *ᵥ q) ≤
        (3 / 4 : ℝ) * (q ⬝ᵥ (discreteRieszMatrix M_p L_p *ᵥ q)) := by
    intro q
    rw [hS_eq, hR_eq, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    constructor <;> linarith
  have hSh : (discreteSchurMatrix A_h B_h).IsHermitian := discreteSchurMatrix_isHermitian hA B_h
  refine ⟨hA, hM, hL, hRpd, hS_eq, hR_eq, hbound,
    spectrum_preconditioned_mem_Icc hSh hRpd hbound, ?_⟩
  intro μ_max hmax μ_min hmin
  have h := conditionNumber_preconditioned_le hSh hRpd (by norm_num) hbound hmax hmin
  linarith

end NonVacuityWitness

end Papers.arxiv_2611_11442
