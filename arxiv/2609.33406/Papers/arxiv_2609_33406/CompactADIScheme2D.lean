module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.CompactADI2D

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Spatial Fourth-Order Compact 2D SYM L1-ADI Scheme and Energy Inequality

Formalizes Section 3.4 (`COM-ADI1`–`COM-ADI2`, L850–870) of Dakang Cen, Caixia Ou, Seakweng Vong,
and Zhibo Wang, *Some new numerical schemes for delay sub-diffusion equations via the idea of
symmetry*, `arXiv:2609.33406v1` under standard Lean axioms:

1. Exact, modified, and compact ADI 2D schemes (`IsExactCompactSymL1Scheme2D`,
   `IsModifiedCompactSymL1Scheme2D`, `IsCompactSymL1ADIScheme2D`), ADI Kronecker factorization
   (`compact_adi_matrix_kronecker_eq`, `compact_adi_matrix_expansion`,
   `compactSymL1ADIStep_iff_factored`), unconditional solvability
   (`exists_isCompactSymL1ADIScheme2D`), and error system (`IsCompactSymL1ErrorSystem2D`,
   `compactSymL1ADI_2D_error_system_of_scheme`).
2. Compact discrete-$H^1$ step energy inequality (`compactSymL1ADI_2D_step_energy_ineq`) and
   mesh-independent compact Poincaré bound (`norm_le_domain_mul_compactGrad2DCLM`).

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 3.4, L850–870).

## Formalization Notes

- As in Section 3.3, $V_h^0 = 0$ and $\bar v_h^0 = 0$ denote physical time $t = 0 = t_{2N}$, and
  $\mathcal{R}_v^n = \partial_t^\beta v^n - \bar\partial_t^\beta v^n$ produces $-\mathcal{R}_v^n +
  R_s^n$ in the first residual.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Kronecker Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Compact 2D Schemes (`COM-ADI1`–`COM-ADI2`), Factorization, and Existence -/

section CompactSchemesAndADI

/-- Exact semi-discrete 2D compact L1-SFOR equations. -/
structure IsExactCompactSymL1Scheme2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (K N : ℕ)
    (a₀ f R_u R_v R_s u_h v_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : Prop where
  v_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v_h n +
      compactLaplacianCLM m₁ m₂ h₁ h₂ (u_h n) + u_h (n - 2 * N) = f n - R_v n + R_s n
  u_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    v_h n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) u_h n + R_u n
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), u_h n = a₀ n
  v_init : v_h (2 * N) = 0

/-- ADI-modified exact 2D compact L1-SFOR equations. -/
structure IsModifiedCompactSymL1Scheme2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (K N : ℕ)
    (a₀ f R_1 R_2 u_h v_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : Prop where
  v_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v_h n +
      compactLaplacianCLM m₁ m₂ h₁ h₂ (u_h n) + u_h (n - 2 * N) = f n + R_1 n
  u_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    v_h n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) u_h n +
      (adiMu (symGradedNode τ γ N) β n ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h n)) + R_2 n
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), u_h n = a₀ n
  v_init : v_h (2 * N) = 0

/-- 2D compact weighted SYM L1-ADI numerical scheme (`COM-ADI1`–`COM-ADI2`, unfactored form). -/
structure IsCompactSymL1ADIScheme2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (K N : ℕ)
    (a₀ f U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : Prop where
  v_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N) V n +
      compactLaplacianCLM m₁ m₂ h₁ h₂ (U n) + U (n - 2 * N) = f n
  u_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    V n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) U n +
      (adiMu (symGradedNode τ γ N) β n ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n))
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), U n = a₀ n
  v_init : V (2 * N) = 0

/-- Derivation of `IsExactCompactSymL1Scheme2D` from exact 2D SFOR PDE grid values with
`-Δ u = negDeltaU` and `R_s n = compactLaplacianCLM (u (t n)) - negDeltaU n`. -/
theorem exactCompactSymL1Scheme2D_of_pde {m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    {τ γ β : ℝ} {K N : ℕ} (hγ : γ ≠ 0) (hN : 1 ≤ N) [Fact (0 < h₁ * h₂)]
    {u v : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    {a₀ f negDeltaU : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)} (hv0 : v 0 = 0)
    (hu_hist : ∀ n ∈ Finset.Icc 1 (2 * N), u (symGradedNode τ γ N n) = a₀ n)
    (hv_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      v (symGradedNode τ γ N n) = caputoDeriv β 0 u (symGradedNode τ γ N n))
    (hpde : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      caputoDeriv β 0 v (symGradedNode τ γ N n) + negDeltaU n +
        u (symGradedNode τ γ N n - τ) = f n) :
    IsExactCompactSymL1Scheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f
      (fun n ↦ l1CaputoError τ γ β N n u) (fun n ↦ l1CaputoError τ γ β N n v)
      (fun n ↦ compactLaplacianCLM m₁ m₂ h₁ h₂ (u (symGradedNode τ γ N n)) - negDeltaU n)
      (fun n ↦ u (symGradedNode τ γ N n)) (fun n ↦ v (symGradedNode τ γ N n)) := by
  let t := symGradedNode τ γ N
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, hu_hist, ?_⟩
  · have hdelay : u (t (n - 2 * N)) = u (t n - τ) := by
      dsimp [t]
      rw [symGradedNode_sub_two_mul τ hN hγ (by have := (Finset.mem_Icc.mp hn).1; omega)]
    rw [hdelay, l1CaputoError_def]; ext p
    have h1 := congrArg (fun x ↦ x p) (hpde n hn)
    simp only [t, DiscreteL2Space.add_apply, DiscreteL2Space.sub_apply] at h1 ⊢; linarith
  · rw [hv_eq n hn, l1CaputoError_def]; abel
  · rw [symGradedNode_two_mul τ hN hγ, hv0]

/-- Rewriting `IsExactCompactSymL1Scheme2D` into `IsModifiedCompactSymL1Scheme2D`. -/
theorem modifiedCompactSymL1Scheme2D_of_exact (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    {τ γ β : ℝ} {K N : ℕ}
    {a₀ f R_u R_v R_s u_h v_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (h : IsExactCompactSymL1Scheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f R_u R_v R_s u_h v_h) :
    IsModifiedCompactSymL1Scheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f (fun n ↦ -R_v n + R_s n)
      (fun n ↦ R_u n - (adiMu (symGradedNode τ γ N) β n ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h n))) u_h v_h :=
  ⟨fun n hn ↦ by simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h.v_eq n hn,
    fun n hn ↦ by rw [h.u_eq n hn]; abel, h.u_hist, h.v_init⟩

private lemma mul_compact1D_inv_self (m : ℕ) : compact1DMatrix m * (compact1DMatrix m)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_compact1DMatrix m))

/-- Matrix Kronecker factorization of the compact 2D ADI factors. -/
theorem compact_adi_matrix_kronecker_eq (m₁ m₂ : ℕ) (h₁ h₂ a μ : ℝ) :
    (a • compactOpXMatrix m₁ m₂ + μ • negSecondDiffXMatrix m₁ m₂ h₁) *
      (a • compactOpYMatrix m₁ m₂ + μ • negSecondDiffYMatrix m₁ m₂ h₂) =
      (a • compact1DMatrix m₁ + μ • Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ
        (a • compact1DMatrix m₂ + μ • Matrix.dirichletLaplacian1D m₂ h₂) := by
  have hx : a • compactOpXMatrix m₁ m₂ + μ • negSecondDiffXMatrix m₁ m₂ h₁ =
      (a • compact1DMatrix m₁ + μ • Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ 1 := by
    rw [compactOpXMatrix_def, negSecondDiffXMatrix_def, Matrix.add_kronecker,
      Matrix.smul_kronecker, Matrix.smul_kronecker]
  have hy : a • compactOpYMatrix m₁ m₂ + μ • negSecondDiffYMatrix m₁ m₂ h₂ =
      1 ⊗ₖ (a • compact1DMatrix m₂ + μ • Matrix.dirichletLaplacian1D m₂ h₂) := by
    rw [compactOpYMatrix_def, negSecondDiffYMatrix_def, Matrix.kronecker_add,
      Matrix.kronecker_smul, Matrix.kronecker_smul]
  rw [hx, hy, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Expansion of the compact ADI Kronecker matrix when `a * μ = 1`. -/
theorem compact_adi_matrix_expansion (m₁ m₂ : ℕ) (h₁ h₂ a μ : ℝ) (hμ : a * μ = 1) :
    (a • compact1DMatrix m₁ + μ • Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ
        (a • compact1DMatrix m₂ + μ • Matrix.dirichletLaplacian1D m₂ h₂) =
      compactOpMatrix m₁ m₂ * (a ^ 2 • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
        compactLaplacianMatrix m₁ m₂ h₁ h₂ +
        μ ^ 2 • compactOpInvMatrix m₁ m₂ * mixedSecondDiffMatrix m₁ m₂ h₁ h₂) := by
  have hμα : μ * a = 1 := by linarith
  have hlhs : (a • compact1DMatrix m₁ + μ • Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ
        (a • compact1DMatrix m₂ + μ • Matrix.dirichletLaplacian1D m₂ h₂) =
      a ^ 2 • (compact1DMatrix m₁ ⊗ₖ compact1DMatrix m₂) +
        (compact1DMatrix m₁ ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂) +
        (Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ compact1DMatrix m₂) +
        μ ^ 2 • (Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂) := by
    rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, smul_smul, smul_smul, smul_smul, hμ, hμα, one_smul, one_smul, ← sq, ← sq]
    abel
  have hx : compactOpMatrix m₁ m₂ *
      (compactOpXInvMatrix m₁ m₂ * negSecondDiffXMatrix m₁ m₂ h₁) =
      Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ compact1DMatrix m₂ := by
    rw [compactOpMatrix_def, compactOpXInvMatrix_def, negSecondDiffXMatrix_def,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, mul_compact1D_inv_self, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hy : compactOpMatrix m₁ m₂ *
      (compactOpYInvMatrix m₁ m₂ * negSecondDiffYMatrix m₁ m₂ h₂) =
      compact1DMatrix m₁ ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂ := by
    rw [compactOpMatrix_def, compactOpYInvMatrix_def, negSecondDiffYMatrix_def,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, mul_compact1D_inv_self,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hmix : compactOpMatrix m₁ m₂ *
      (μ ^ 2 • compactOpInvMatrix m₁ m₂ * mixedSecondDiffMatrix m₁ m₂ h₁ h₂) =
      μ ^ 2 • (Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂) := by
    rw [smul_mul_assoc, mul_smul_comm, compactOpMatrix_def, compactOpInvMatrix_def,
      mixedSecondDiffMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      mul_compact1D_inv_self, mul_compact1D_inv_self, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul]
  rw [hlhs, mul_add, mul_add, mul_smul_comm, Matrix.mul_one,
    compactLaplacianMatrix_def, mul_add, hx, hy, hmix, compactOpMatrix_def]
  abel

/-- Equivalence between `IsCompactSymL1ADIScheme2D` and the factored ADI step
(`COM-ADI1`–`COM-ADI2`, L864–868). -/
theorem compactSymL1ADIStep_iff_factored (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {N n : ℕ} (ht : StrictMonoOn t (Ici (2 * N)))
    (hn : 2 * N + 1 ≤ n) (f U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    let a := l1MeshWeight t β n n; let μ := adiMu t β n
    (l1CaputoDiff t β (2 * N) V n + compactLaplacianCLM m₁ m₂ h₁ h₂ (U n) +
        U (n - 2 * N) = f n ∧
      V n = l1CaputoDiff t β (2 * N) U n +
        (μ ^ 3) • compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n))) ↔
    (((a • compactOpXMatrix m₁ m₂ + μ • negSecondDiffXMatrix m₁ m₂ h₁) *
        (a • compactOpYMatrix m₁ m₂ + μ • negSecondDiffYMatrix m₁ m₂ h₂)) *ᵥ (U n) =
        ⇑(compactOpXCLM m₁ m₂ h₁ h₂
            (compactOpYCLM m₁ m₂ h₁ h₂ (adiHistory t β N V n + f n - U (n - 2 * N))) +
          a • compactOpXCLM m₁ m₂ h₁ h₂ (compactOpYCLM m₁ m₂ h₁ h₂ (adiHistory t β N U n))) ∧
      V n = l1CaputoDiff t β (2 * N) U n +
        (μ ^ 3) • compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n))) := by
  intro a μ
  have haμ : a * μ = 1 := l1MeshWeight_self_mul_adiMu hβ1 ht hn
  have hrhs_eq : compactOpXCLM m₁ m₂ h₁ h₂
        (compactOpYCLM m₁ m₂ h₁ h₂ (adiHistory t β N V n + f n - U (n - 2 * N))) +
      a • compactOpXCLM m₁ m₂ h₁ h₂ (compactOpYCLM m₁ m₂ h₁ h₂ (adiHistory t β N U n)) =
      compactOpCLM m₁ m₂ h₁ h₂ (adiHistory t β N V n + f n - U (n - 2 * N) +
        a • adiHistory t β N U n) := by
    rw [compactOpXCLM_compactOpYCLM, compactOpXCLM_compactOpYCLM, ← map_smul, ← map_add]
  have hmix_eq : (compactOpInvMatrix m₁ m₂ * mixedSecondDiffMatrix m₁ m₂ h₁ h₂) *ᵥ (U n) =
      ⇑(compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n))) := by
    ext p
    rw [compactOpInvCLM_apply, ← Matrix.mulVec_mulVec]
    congr 1; ext q; exact (mixedSecondDiffCLM_apply m₁ m₂ h₁ h₂ (U n) q).symm
  have hlhs_eq : ((a • compactOpXMatrix m₁ m₂ + μ • negSecondDiffXMatrix m₁ m₂ h₁) *
        (a • compactOpYMatrix m₁ m₂ + μ • negSecondDiffYMatrix m₁ m₂ h₂)) *ᵥ (U n) =
      ⇑(compactOpCLM m₁ m₂ h₁ h₂ ((a ^ 2) • U n + compactLaplacianCLM m₁ m₂ h₁ h₂ (U n) +
        (μ ^ 2) • compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)))) := by
    ext p
    rw [(compact_adi_matrix_kronecker_eq m₁ m₂ h₁ h₂ a μ).trans
        (compact_adi_matrix_expansion m₁ m₂ h₁ h₂ a μ haμ),
      ← Matrix.mulVec_mulVec, compactOpCLM_apply]
    congr 1
    ext q
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      DiscreteL2Space.add_apply, DiscreteL2Space.add_apply, DiscreteL2Space.smul_apply,
      DiscreteL2Space.smul_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      compactLaplacianCLM_apply_eq_matrix, smul_mul_assoc, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, hmix_eq]
  have hV_his := l1CaputoDiff_eq_smul_sub_adiHistory t β hn V
  have hU_his := l1CaputoDiff_eq_smul_sub_adiHistory t β hn U
  have h_a_mu3 : a * μ ^ 3 = μ ^ 2 := by rw [pow_succ', ← mul_assoc, haμ, one_mul]
  have h_haV : V n = l1CaputoDiff t β (2 * N) U n +
      (μ ^ 3) • compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)) →
      a • V n = (a ^ 2) • U n + (μ ^ 2) • compactOpInvCLM m₁ m₂ h₁ h₂
        (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)) - a • adiHistory t β N U n := fun hu_eq ↦ by
    rw [hu_eq, hU_his, smul_add, smul_sub, smul_smul, smul_smul, ← sq, h_a_mu3]; abel
  constructor
  · rintro ⟨hv_eq, hu_eq⟩; refine ⟨?_, hu_eq⟩
    rw [hV_his, h_haV hu_eq] at hv_eq
    rw [hlhs_eq, hrhs_eq]; congr 2; rw [← hv_eq]; abel
  · rintro ⟨hf_eq, hu_eq⟩; refine ⟨?_, hu_eq⟩
    rw [hlhs_eq, hrhs_eq] at hf_eq
    have hvec := congrArg (compactOpInvCLM m₁ m₂ h₁ h₂) (DFunLike.coe_injective hf_eq)
    rw [compactOpInvCLM_compactOpCLM, compactOpInvCLM_compactOpCLM] at hvec
    rw [hV_his, h_haV hu_eq]
    calc (a ^ 2) • U n + (μ ^ 2) • compactOpInvCLM m₁ m₂ h₁ h₂
            (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)) -
          a • adiHistory t β N U n - adiHistory t β N V n +
          compactLaplacianCLM m₁ m₂ h₁ h₂ (U n) + U (n - 2 * N)
        = ((a ^ 2) • U n + compactLaplacianCLM m₁ m₂ h₁ h₂ (U n) +
            (μ ^ 2) • compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n))) -
          a • adiHistory t β N U n - adiHistory t β N V n + U (n - 2 * N) := by abel
      _ = f n := by rw [hvec]; abel

private lemma l1CaputoDiff_split_last {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (β : ℝ) {N n : ℕ} (hn : 2 * N + 1 ≤ n) (w : ℕ → E) :
    l1CaputoDiff t β (2 * N) w n = l1MeshWeight t β n n • (w n - w (n - 1)) +
      ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), l1MeshWeight t β n k • (w k - w (k - 1)) := by
  have hIcc : Finset.Icc (2 * N + 1) n = insert n (Finset.Icc (2 * N + 1) (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [l1CaputoDiff_def, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

private noncomputable def compactSymL1ADIStepPair (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (a₀ f : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) ×
      DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)
  | n => if hn : n ≤ 2 * N then (a₀ n, 0) else
      let t := symGradedNode τ γ N; let a := l1MeshWeight t β n n; let μ := a⁻¹
      let histU := (∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach,
        (l1MeshWeight t β n (k.1 + 1) - l1MeshWeight t β n k.1) •
          (compactSymL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f k.1).1) +
        l1MeshWeight t β n (2 * N + 1) •
          (compactSymL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (2 * N)).1
      let histV := (∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach,
        (l1MeshWeight t β n (k.1 + 1) - l1MeshWeight t β n k.1) •
          (compactSymL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f k.1).2) +
        l1MeshWeight t β n (2 * N + 1) •
          (compactSymL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (2 * N)).2
      let rhs := compactOpCLM m₁ m₂ h₁ h₂ (histV + f n -
        (compactSymL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (n - 2 * N)).1 + a • histU)
      let Mx := a • compact1DMatrix m₁ + μ • Matrix.dirichletLaplacian1D m₁ h₁
      let My := a • compact1DMatrix m₂ + μ • Matrix.dirichletLaplacian1D m₂ h₂
      let Un : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := ⟨(Mx⁻¹ ⊗ₖ My⁻¹) *ᵥ rhs⟩
      let tailU := ∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach, l1MeshWeight t β n k.1 •
        ((compactSymL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f k.1).1 -
          (compactSymL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (k.1 - 1)).1)
      (Un, a • (Un - (compactSymL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (n - 1)).1) + tailU +
        (μ ^ 3) • compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ Un))
termination_by n => n
decreasing_by all_goals (try have := (Finset.mem_Icc.mp k.2).2); omega

/-- **Unconditional existence of a solution to the 2D compact SYM L1-ADI scheme** for all
`N ≥ 1`. -/
theorem exists_isCompactSymL1ADIScheme2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    {τ γ β : ℝ} (K : ℕ) {N : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hβ1 : β < 1) (hN : 1 ≤ N)
    (a₀ f : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ∃ U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂),
      IsCompactSymL1ADIScheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f U V := by
  let P := compactSymL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f
  let U : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun n ↦ (P n).1
  let V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun n ↦ (P n).2
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have hstep : ∀ n : ℕ, 2 * N + 1 ≤ n →
      l1CaputoDiff (symGradedNode τ γ N) β (2 * N) V n +
          compactLaplacianCLM m₁ m₂ h₁ h₂ (U n) + U (n - 2 * N) = f n ∧
        V n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) U n +
          (adiMu (symGradedNode τ γ N) β n ^ 3) •
            compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)) := by
    intro n hn; have hn_not : ¬ n ≤ 2 * N := by omega
    let t := symGradedNode τ γ N; let a := l1MeshWeight t β n n; let μ := adiMu t β n
    have ha_pos : 0 < a := l1MeshWeight_pos hβ1 ht (by omega) le_rfl
    have hμ_pos : 0 < μ := adiMu_pos hβ1 ht hn
    let Mx := a • compact1DMatrix m₁ + μ • Matrix.dirichletLaplacian1D m₁ h₁
    let My := a • compact1DMatrix m₂ + μ • Matrix.dirichletLaplacian1D m₂ h₂
    let rhs := compactOpCLM m₁ m₂ h₁ h₂
      (adiHistory t β N V n + f n - U (n - 2 * N) + a • adiHistory t β N U n)
    let Un_def : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := ⟨(Mx⁻¹ ⊗ₖ My⁻¹) *ᵥ rhs⟩
    let tailU := ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), l1MeshWeight t β n k • (U k - U (k - 1))
    have hP_unfold : P n = (Un_def, a • (Un_def - U (n - 1)) + tailU +
        (μ ^ 3) • compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ Un_def)) := by
      dsimp only [P]; conv_lhs => rw [compactSymL1ADIStepPair]; simp only [hn_not, ↓reduceDIte]
      have hhU := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
        (fun k ↦ (l1MeshWeight t β n (k + 1) - l1MeshWeight t β n k) • U k)
      have hhV := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
        (fun k ↦ (l1MeshWeight t β n (k + 1) - l1MeshWeight t β n k) • V k)
      have htU := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
        (fun k ↦ l1MeshWeight t β n k • (U k - U (k - 1)))
      dsimp only [rhs, Un_def, tailU, Mx, My]; rw [adiHistory_apply, adiHistory_apply]
      simp only [U, V, P, t, a, μ, adiMu_apply] at hhU hhV htU ⊢
      rw [hhU, hhV, htU]
    have hUn : U n = Un_def := congrArg Prod.fst hP_unfold
    have hVn : V n = a • (U n - U (n - 1)) + tailU + (μ ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)) :=
      hUn ▸ congrArg Prod.snd hP_unfold
    have hMx_pd : Mx.PosDef := ((posDef_compact1DMatrix m₁).smul ha_pos).add
      ((Matrix.posDef_dirichletLaplacian1D m₁
        (left_ne_zero_of_mul (Fact.out : 0 < h₁ * h₂).ne')).smul hμ_pos)
    have hMy_pd : My.PosDef := ((posDef_compact1DMatrix m₂).smul ha_pos).add
      ((Matrix.posDef_dirichletLaplacian1D m₂
        (right_ne_zero_of_mul (Fact.out : 0 < h₁ * h₂).ne')).smul hμ_pos)
    have hrhs_split : rhs = compactOpXCLM m₁ m₂ h₁ h₂
          (compactOpYCLM m₁ m₂ h₁ h₂ (adiHistory t β N V n + f n - U (n - 2 * N))) +
        a • compactOpXCLM m₁ m₂ h₁ h₂ (compactOpYCLM m₁ m₂ h₁ h₂ (adiHistory t β N U n)) := by
      dsimp only [rhs]
      rw [map_add, map_smul, compactOpXCLM_compactOpYCLM, compactOpXCLM_compactOpYCLM]
    have hsolve : ((a • compactOpXMatrix m₁ m₂ + μ • negSecondDiffXMatrix m₁ m₂ h₁) *
        (a • compactOpYMatrix m₁ m₂ + μ • negSecondDiffYMatrix m₁ m₂ h₂)) *ᵥ (U n) =
        ⇑(compactOpXCLM m₁ m₂ h₁ h₂
            (compactOpYCLM m₁ m₂ h₁ h₂ (adiHistory t β N V n + f n - U (n - 2 * N))) +
          a • compactOpXCLM m₁ m₂ h₁ h₂ (compactOpYCLM m₁ m₂ h₁ h₂ (adiHistory t β N U n))) := by
      rw [← hrhs_split, compact_adi_matrix_kronecker_eq, hUn]
      change (Mx ⊗ₖ My) *ᵥ ((Mx⁻¹ ⊗ₖ My⁻¹) *ᵥ rhs) = ⇑rhs
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
        Matrix.mul_nonsing_inv Mx ((Matrix.isUnit_iff_isUnit_det Mx).mp hMx_pd.isUnit),
        Matrix.mul_nonsing_inv My ((Matrix.isUnit_iff_isUnit_det My).mp hMy_pd.isUnit),
        Matrix.one_kronecker_one, Matrix.one_mulVec]
    exact (compactSymL1ADIStep_iff_factored m₁ m₂ h₁ h₂ hβ1 ht hn f U V).mpr
      ⟨hsolve, by rw [hVn, l1CaputoDiff_split_last t β hn U]⟩
  refine ⟨U, V, fun n hn ↦ (hstep n (Finset.mem_Icc.mp hn).1).1,
    fun n hn ↦ (hstep n (Finset.mem_Icc.mp hn).1).2, fun n hn ↦ ?_, ?_⟩
  · dsimp only [U, P]
    rw [compactSymL1ADIStepPair]; simp only [(Finset.mem_Icc.mp hn).2, ↓reduceDIte]
  · dsimp only [V, P]
    rw [compactSymL1ADIStepPair]; simp only [le_rfl, ↓reduceDIte]

/-- Error system of the 2D compact SYM L1-ADI scheme for `eU` and `eV`. -/
structure IsCompactSymL1ErrorSystem2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (K N : ℕ)
    (R_1 R_2 eU eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : Prop where
  v_err : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N) eV n +
      compactLaplacianCLM m₁ m₂ h₁ h₂ (eU n) + eU (n - 2 * N) = R_1 n
  u_err : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    eV n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) eU n +
      (adiMu (symGradedNode τ γ N) β n ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (eU n)) + R_2 n
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), eU n = 0
  v_init : eV (2 * N) = 0

/-- Error system obtained by subtracting `IsCompactSymL1ADIScheme2D` from
`IsModifiedCompactSymL1Scheme2D`. -/
theorem compactSymL1ErrorSystem2D_of_modified_sub_adi (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    [Fact (0 < h₁ * h₂)] {τ γ β : ℝ} {K N : ℕ}
    {a₀ f R_1 R_2 u_h v_h U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (hmod : IsModifiedCompactSymL1Scheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f R_1 R_2 u_h v_h)
    (hsch : IsCompactSymL1ADIScheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f U V) :
    IsCompactSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N R_1 R_2
      (fun n ↦ u_h n - U n) (fun n ↦ v_h n - V n) := by
  let t := symGradedNode τ γ N
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · change l1CaputoDiff t β (2 * N) (v_h - V) n +
        compactLaplacianCLM m₁ m₂ h₁ h₂ (u_h n - U n) + (u_h (n - 2 * N) - U (n - 2 * N)) = R_1 n
    rw [l1CaputoDiff_sub, map_sub]; ext p
    have h1 := congrArg (fun x ↦ x p) (hmod.v_eq n hn)
    have h2 := congrArg (fun x ↦ x p) (hsch.v_eq n hn)
    simp only [t, DiscreteL2Space.add_apply, DiscreteL2Space.sub_apply] at h1 h2 ⊢; linarith
  · change v_h n - V n = l1CaputoDiff t β (2 * N) (u_h - U) n + (adiMu t β n ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h n - U n)) + R_2 n
    rw [l1CaputoDiff_sub, map_sub, map_sub, smul_sub, hmod.u_eq n hn, hsch.u_eq n hn]
    dsimp [t]; abel
  · rw [hmod.u_hist n hn, hsch.u_hist n hn, sub_self]
  · rw [hmod.v_init, hsch.v_init, sub_self]

/-- Derivation of `IsCompactSymL1ErrorSystem2D` from exact 2D SFOR PDE grid values and
`IsCompactSymL1ADIScheme2D`. -/
theorem compactSymL1ADI_2D_error_system_of_scheme {m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    {τ γ β : ℝ} {K N : ℕ} (hγ : γ ≠ 0) (hN : 1 ≤ N) [Fact (0 < h₁ * h₂)]
    {u v : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    {a₀ f negDeltaU U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)} (hv0 : v 0 = 0)
    (hu_hist : ∀ n ∈ Finset.Icc 1 (2 * N), u (symGradedNode τ γ N n) = a₀ n)
    (hv_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      v (symGradedNode τ γ N n) = caputoDeriv β 0 u (symGradedNode τ γ N n))
    (hpde : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      caputoDeriv β 0 v (symGradedNode τ γ N n) + negDeltaU n +
        u (symGradedNode τ γ N n - τ) = f n)
    (hscheme : IsCompactSymL1ADIScheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f U V) :
    let t := symGradedNode τ γ N
    let R_s : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      fun n ↦ compactLaplacianCLM m₁ m₂ h₁ h₂ (u (t n)) - negDeltaU n
    IsCompactSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N
      (fun n ↦ -l1CaputoError τ γ β N n v + R_s n)
      (fun n ↦ l1CaputoError τ γ β N n u - (adiMu t β n ^ 3) •
        compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u (t n))))
      (fun n ↦ u (t n) - U n) (fun n ↦ v (t n) - V n) :=
  compactSymL1ErrorSystem2D_of_modified_sub_adi m₁ m₂ h₁ h₂
    (modifiedCompactSymL1Scheme2D_of_exact m₁ m₂ h₁ h₂
      (exactCompactSymL1Scheme2D_of_pde hγ hN hv0 hu_hist hv_eq hpde)) hscheme

end CompactSchemesAndADI

/-! ### 2. Step Energy Inequality and Compact Poincaré Bound -/

section CompactEnergy2D

private lemma clm_l1CaputoDiff_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (D : E₁ →L[ℝ] E₂) (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (u : ℕ → E₁) (n : ℕ) :
    D (l1CaputoDiff t β n₀ u n) = l1CaputoDiff t β n₀ (fun k ↦ D (u k)) n := by
  simp only [l1CaputoDiff_def, map_sum, map_smul, map_sub]

/-- **2D compact ADI step energy inequality**. -/
theorem compactSymL1ADI_2D_step_energy_ineq {m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    {τ γ β : ℝ} {K N : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hN : 1 ≤ N) [Fact (0 < h₁ * h₂)]
    {R_1 R_2 eU eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (herr : IsCompactSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N R_1 R_2 eU eV)
    {n : ℕ} (hn : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    (1 / 2 : ℝ) * l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
        (fun k ↦ ‖eV k‖ ^ 2 + ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (eU k)‖ ^ 2) n ≤
      (‖R_1 n‖ + ‖eU (n - 2 * N)‖ + ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (R_2 n)‖) *
        (‖eV n‖ + ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (eU n)‖) := by
  let t := symGradedNode τ γ N; let D := compactGrad2DCLM m₁ m₂ h₁ h₂
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have hu_eq := congrArg D (herr.u_err n hn)
  rw [map_add, map_add, map_smul, clm_l1CaputoDiff_eq D t β (2 * N) eU n] at hu_eq
  have hsa : ⟪compactLaplacianCLM m₁ m₂ h₁ h₂ (eU n), eV n⟫ = ⟪eU n,
      compactLaplacianCLM m₁ m₂ h₁ h₂ (eV n)⟫ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_compactLaplacianCLM m₁ m₂ h₁ h₂)) _ _
  have h1 : ⟪l1CaputoDiff t β (2 * N) eV n, eV n⟫ + ⟪D (eU n), D (eV n)⟫ +
      ⟪eU (n - 2 * N), eV n⟫ = ⟪R_1 n, eV n⟫ := by
    rw [← inner_compactLaplacianCLM_eq_inner_compactGrad m₁ m₂ h₁ h₂ (eU n) (eV n),
      ← inner_add_left, ← inner_add_left, herr.v_err n hn]
  have h2 : ⟪D (eU n), D (eV n)⟫ =
      ⟪l1CaputoDiff t β (2 * N) (fun k ↦ D (eU k)) n, D (eU n)⟫ +
        adiMu t β n ^ 3 * ⟪D (compactOpInvCLM m₁ m₂ h₁ h₂
          (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (eU n))), D (eU n)⟫ +
        ⟪D (R_2 n), D (eU n)⟫ := by
    rw [real_inner_comm (D (eV n)) (D (eU n)), hu_eq, inner_add_left, inner_add_left,
      real_inner_smul_left]
  have hmu_nn : 0 ≤ adiMu t β n ^ 3 * ⟪D (compactOpInvCLM m₁ m₂ h₁ h₂
      (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (eU n))), D (eU n)⟫ :=
    mul_nonneg (pow_nonneg (adiMu_pos hβ1 ht (Finset.mem_Icc.mp hn).1).le 3)
      (inner_compactGrad2DCLM_compactOpInv_mixed_nonneg m₁ m₂ h₁ h₂ (eU n))
  have hid : ⟪l1CaputoDiff t β (2 * N) eV n, eV n⟫ +
      ⟪l1CaputoDiff t β (2 * N) (fun k ↦ D (eU k)) n, D (eU n)⟫ ≤
      ⟪R_1 n - eU (n - 2 * N), eV n⟫ + ⟪-D (R_2 n), D (eU n)⟫ := by
    rw [inner_sub_left, inner_neg_left]; linarith [hsa]
  have hcoer_v := inner_l1CaputoDiff_self_ge_discreteL2 hτ hγ hβ0 hβ1 hN eV n
  have hcoer_u := inner_l1CaputoDiff_self_ge_discreteL2 hτ hγ hβ0 hβ1 hN (fun k ↦ D (eU k)) n
  have hadd_diff := l1CaputoDiff_add t β (2 * N) (fun k ↦ ‖eV k‖ ^ 2) (fun k ↦ ‖D (eU k)‖ ^ 2) n
  have hcs1 : ⟪R_1 n - eU (n - 2 * N), eV n⟫ ≤ (‖R_1 n‖ + ‖eU (n - 2 * N)‖) * ‖eV n‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
  have hcs2 : ⟪-D (R_2 n), D (eU n)⟫ ≤ ‖D (R_2 n)‖ * ‖D (eU n)‖ := by
    simpa [norm_neg] using real_inner_le_norm (-D (R_2 n)) (D (eU n))
  have hprod : (‖R_1 n‖ + ‖eU (n - 2 * N)‖) * ‖eV n‖ + ‖D (R_2 n)‖ * ‖D (eU n)‖ ≤
      (‖R_1 n‖ + ‖eU (n - 2 * N)‖ + ‖D (R_2 n)‖) * (‖eV n‖ + ‖D (eU n)‖) := by
    have : 0 ≤ ‖R_1 n‖ + ‖eU (n - 2 * N)‖ := by positivity
    nlinarith [norm_nonneg (D (R_2 n)), norm_nonneg (eV n), norm_nonneg (D (eU n))]
  change (1 / 2 : ℝ) * l1CaputoDiff t β (2 * N)
      ((fun k ↦ ‖eV k‖ ^ 2) + fun k ↦ ‖D (eU k)‖ ^ 2) n ≤ _
  dsimp only [t, D] at hadd_diff hcoer_v hcoer_u hid hcs1 hcs2 hprod ⊢; linarith

/-- Mesh-independent 2D compact Poincaré bound on `[0, L₁] × [0, L₂]`. -/
theorem norm_le_domain_mul_compactGrad2DCLM {m₁ m₂ : ℕ} {h₁ h₂ L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) [Fact (0 < h₁ * h₂)]
    (hmh₁ : ((m₁ : ℝ) + 1) * h₁ ≤ L₁) (hmh₂ : ((m₂ : ℝ) + 1) * h₂ ≤ L₂)
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖u‖ ≤ (min L₁ L₂ / 2) * ‖compactGrad2DCLM m₁ m₂ h₁ h₂ u‖ :=
  (norm_le_domain_mul_discreteGrad2DCLM hL₁ hL₂ hh₁ hh₂ hmh₁ hmh₂ u).trans
    (mul_le_mul_of_nonneg_left (norm_discreteGrad2DCLM_le_compactGrad2DCLM m₁ m₂ h₁ h₂ u)
      (by positivity))

end CompactEnergy2D

end Papers.arxiv_2609_33406
