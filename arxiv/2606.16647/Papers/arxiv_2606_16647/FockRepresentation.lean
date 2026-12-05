module

/- Source paper attribution (adapted work):
Title: Generalized Bell polynomial operators arising from generalized normal ordering
Authors: Taekyun Kim, Dae San Kim
Source: arXiv:2606.16647 (v1), https://arxiv.org/abs/2606.16647
Copyright: Copyright (c) 2026 Taekyun Kim, Dae San Kim
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Papers.arxiv_2606_16647.OperatorFunctions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp

/-!
# Hilbert-Space Fock Representation of the Generalized Heisenberg Algebra

Analytic Hilbert-space Fock representation of $\mathrm{GHA}_f$ on $\ell^2(\mathbb{N}, \mathbb{C})$
from `arXiv:2606.16647v1` (Taekyun Kim and Dae San Kim, *Generalized Bell polynomial operators
arising from generalized normal ordering*): orthonormal number states `fockKet m`, spectral diagonal
calculus `ghaDiagOp`, self-adjoint Hamiltonian and deformed number operators (`ghaHamiltonianOp`,
`ghaNumberOp`, `ghaNumberOpPow`, $H = N_f + \alpha_0 I$), generalized Stirling and Bell operators,
unbounded ladder operators (`ghaAnnihilOp`, `ghaCreateOp`) with exact Hilbert-space adjointness and
von Neumann factorization $a^\dagger a = N_f$, and the `IsGeneralizedHeisenberg` realization and
normal-ordered calculus on the dense finite-occupation core `fockCore`.

## Main declarations

- `Papers.arxiv_2606_16647.FockSpace`, `Papers.arxiv_2606_16647.fockKet`,
  `Papers.arxiv_2606_16647.inner_fockKet`, `Papers.arxiv_2606_16647.hasSum_fockKet`.
- `Papers.arxiv_2606_16647.ghaEigenval`, `Papers.arxiv_2606_16647.ghaDiagOp`,
  `Papers.arxiv_2606_16647.ghaHamiltonianOp`, `Papers.arxiv_2606_16647.ghaNumberOp`,
  `Papers.arxiv_2606_16647.ghaNumberOpPow`,
  `Papers.arxiv_2606_16647.ghaHamiltonianOp_domain_eq_ghaNumberOp_domain`,
  `Papers.arxiv_2606_16647.ghaHamiltonianOp_apply_eq_ghaNumberOp_add_smul`,
  `Papers.arxiv_2606_16647.ghaStirlingOp`, `Papers.arxiv_2606_16647.ghaBellPolyOp`.
- `Papers.arxiv_2606_16647.ghaAnnihilDomain`, `Papers.arxiv_2606_16647.ghaAnnihilOp`,
  `Papers.arxiv_2606_16647.ghaCreateDomain`, `Papers.arxiv_2606_16647.ghaCreateOp`,
  `Papers.arxiv_2606_16647.ghaAnnihilOp_adjoint`, `Papers.arxiv_2606_16647.ghaCreateOp_adjoint`,
  `Papers.arxiv_2606_16647.inner_ghaAnnihilOp_eq_inner_ghaNumberOp`,
  `Papers.arxiv_2606_16647.norm_ghaAnnihilOp_sq_eq_tsum`,
  `Papers.arxiv_2606_16647.ghaAnnihilOp_adjointComp_eq_ghaNumberOp`.
- `Papers.arxiv_2606_16647.fockCore`, `Papers.arxiv_2606_16647.coreKet`,
  `Papers.arxiv_2606_16647.eigenval_eq_iterPerm_of_isGeneralizedHeisenberg`,
  `Papers.arxiv_2606_16647.ladder_sq_eq_quantumOpFun_of_isGeneralizedHeisenberg`,
  `Papers.arxiv_2606_16647.coreFuncCalc`, `Papers.arxiv_2606_16647.coreAnnihil`,
  `Papers.arxiv_2606_16647.coreCreate`,
  `Papers.arxiv_2606_16647.isGeneralizedHeisenberg_fockCore`,
  `Papers.arxiv_2606_16647.normal_ordered_sum_fockKet`.

## Source correspondence

Source file: `TK_Kim_149_Mod.tex` (`arXiv:2606.16647v1`):

- Line 129: `Papers.arxiv_2606_16647.inner_fockKet`,
  `Papers.arxiv_2606_16647.orthonormal_fockKet`,
  `Papers.arxiv_2606_16647.ghaAnnihilOp_adjointComp_eq_ghaNumberOp`.
- `\label{3}`, `\label{4}`: `Papers.arxiv_2606_16647.ghaAnnihilOp_addRight_one_fockKet_succ`,
  `Papers.arxiv_2606_16647.ghaCreateOp_addRight_one_fockKet`,
  `Papers.arxiv_2606_16647.ghaNumberOp_addRight_one_fockKet`,
  `Papers.arxiv_2606_16647.ghaNumberOpPow_addRight_one_fockKet`.
- `\label{13}`, `\label{14}`: `Papers.arxiv_2606_16647.ghaHamiltonianOp`,
  `Papers.arxiv_2606_16647.isSelfAdjoint_ghaHamiltonianOp`,
  `Papers.arxiv_2606_16647.ghaHamiltonianOp_fockKet`, `Papers.arxiv_2606_16647.ghaEigenval`,
  `Papers.arxiv_2606_16647.ghaEigenval_succ`,
  `Papers.arxiv_2606_16647.eigenval_eq_iterPerm_of_isGeneralizedHeisenberg`.
- `\label{15}`–`\label{21}`: `Papers.arxiv_2606_16647.create_mul_annihil_coreKet_zero_of_ladder`,
  `Papers.arxiv_2606_16647.create_mul_annihil_coreKet_succ_of_ladder`,
  `Papers.arxiv_2606_16647.annihil_mul_create_coreKet_of_ladder`,
  `Papers.arxiv_2606_16647.create_mul_annihil_coreKet_eq_comm_of_isGeneralizedHeisenberg`,
  `Papers.arxiv_2606_16647.ladder_sq_step_of_isGeneralizedHeisenberg`,
  `Papers.arxiv_2606_16647.ladder_sq_sub_iterPerm_of_isGeneralizedHeisenberg`,
  `Papers.arxiv_2606_16647.ladder_sq_eq_quantumOpFun_of_isGeneralizedHeisenberg`,
  `Papers.arxiv_2606_16647.inner_fockKet_zero_ghaDiagOp_quantumOpFun`.
- `\label{22}`, `\label{23}`: `Papers.arxiv_2606_16647.ghaAnnihilOp_fockKet_zero`,
  `Papers.arxiv_2606_16647.ghaAnnihilOp_fockKet_succ`,
  `Papers.arxiv_2606_16647.ghaCreateOp_fockKet`,
  `Papers.arxiv_2606_16647.ghaAnnihilOp_adjoint`, `Papers.arxiv_2606_16647.ghaCreateOp_adjoint`,
  `Papers.arxiv_2606_16647.ghaNumberOp`, `Papers.arxiv_2606_16647.isSelfAdjoint_ghaNumberOp`,
  `Papers.arxiv_2606_16647.ghaNumberOp_fockKet`.
- `\label{24}`, `\label{25}`:
  `Papers.arxiv_2606_16647.ghaHamiltonianOp_fockKet_eq_ghaNumberOp_add`,
  `Papers.arxiv_2606_16647.ghaHamiltonianOp_domain_eq_ghaNumberOp_domain`,
  `Papers.arxiv_2606_16647.ghaHamiltonianOp_apply_eq_ghaNumberOp_add_smul`,
  `Papers.arxiv_2606_16647.ghaHamiltonianOp_eq_ghaNumberOp_add_smul_id`.
- `\label{26}`, `\label{27}`: `Papers.arxiv_2606_16647.ghaStirlingOp`,
  `Papers.arxiv_2606_16647.ghaStirlingOp_zero_right_fockKet`,
  `Papers.arxiv_2606_16647.ghaStirlingOp_eq_zero_of_lt`,
  `Papers.arxiv_2606_16647.isGeneralizedHeisenberg_fockCore`,
  `Papers.arxiv_2606_16647.coreNumberOp_pow_eq_sum_normal_ordered`.
- `\label{38}`, Theorem 3.2: `Papers.arxiv_2606_16647.ghaNumberOpPow_fockKet`,
  `Papers.arxiv_2606_16647.coreCreate_pow_mul_coreAnnihil_pow_coreKet`,
  `Papers.arxiv_2606_16647.normal_ordered_sum_fockKet`,
  `Papers.arxiv_2606_16647.quantumOpFun_pow_eq_sum_of_fockSpace`.
- `\label{42}` (and line 345): `Papers.arxiv_2606_16647.ghaBellPolyOp`,
  `Papers.arxiv_2606_16647.ghaBellPolyOp_ofReal`, `Papers.arxiv_2606_16647.ghaBellNumberOp`,
  `Papers.arxiv_2606_16647.ghaBellNumberOp_eq_ghaDiagOp_genBellNumber`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2606_16647

/-! ### 1. Fock Hilbert Space $\ell^2(\mathbb{N}, \mathbb{C})$ and Number States `|m⟩` -/

section FockBasis

/-- The complex boson Fock Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev FockSpace : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The `m`-th orthonormal number state `|m⟩` in `FockSpace`, given by `lp.single 2 m 1`. -/
def fockKet (m : ℕ) : FockSpace := lp.single 2 m (1 : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2606_16647.fockKet`. -/
theorem fockKet_def (m : ℕ) : fockKet m = lp.single 2 m (1 : ℂ) := rfl

@[simp, grind =]
theorem fockKet_apply (m n : ℕ) : (fockKet m : ℕ → ℂ) n = if n = m then 1 else 0 := by
  rw [fockKet_def, lp.single_apply, Pi.single_apply]

/-- Scaling `fockKet m` by `c : ℂ` produces `lp.single 2 m c`. -/
theorem smul_fockKet (c : ℂ) (m : ℕ) : c • fockKet m = lp.single 2 m c := by
  rw [fockKet_def, ← lp.single_smul, smul_eq_mul, mul_one]

/-- Orthonormality of number states: `⟪fockKet m, fockKet n⟫_ℂ` is the Kronecker delta. -/
@[simp, grind =]
theorem inner_fockKet (m n : ℕ) : ⟪fockKet m, fockKet n⟫_ℂ = if m = n then 1 else 0 := by
  rw [fockKet_def, fockKet_def, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  by_cases h : m = n <;> simp [h]

/-- Every number state `fockKet m` has unit $\ell^2$ norm. -/
@[simp, grind =]
theorem norm_fockKet (m : ℕ) : ‖fockKet m‖ = 1 := by
  rw [fockKet_def, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

/-- The family of number states `fockKet : ℕ → FockSpace` is orthonormal over `ℂ`. -/
theorem orthonormal_fockKet : Orthonormal ℂ fockKet := ⟨norm_fockKet, fun {_ _} hmn ↦ by simp [hmn]⟩

/-- Every number state `fockKet m` is nonzero in `FockSpace`. -/
theorem fockKet_ne_zero (m : ℕ) : fockKet m ≠ 0 := by intro h; simpa [h] using norm_fockKet m

/-- The family of number states `fockKet` is linearly independent over `ℂ`. -/
theorem linearIndependent_fockKet : LinearIndependent ℂ fockKet :=
  orthonormal_fockKet.linearIndependent

/-- Taking the inner product with `fockKet m` on the left extracts `ψ m`. -/
theorem inner_fockKet_left (m : ℕ) (ψ : FockSpace) : ⟪fockKet m, ψ⟫_ℂ = ψ m := by
  rw [fockKet_def, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

/-- Taking the inner product with `fockKet m` on the right extracts `conj (ψ m)`. -/
theorem inner_fockKet_right (ψ : FockSpace) (m : ℕ) : ⟪ψ, fockKet m⟫_ℂ = conj (ψ m) := by
  rw [← inner_conj_symm, inner_fockKet_left]

/-- Every state `ψ : FockSpace` expands unconditionally in $\ell^2$ norm as `∑_m ψ m • fockKet m`.
-/
theorem hasSum_fockKet (ψ : FockSpace) : HasSum (fun m : ℕ ↦ ψ m • fockKet m) ψ := by
  simp_rw [smul_fockKet]
  exact lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) ψ

end FockBasis

/-! ### 2. Spectral Calculus, Hamiltonian, Deformed Number Operator, and Bell Operators -/

section DiagonalOperators

/-- The `m`-th Hamiltonian eigenvalue $\alpha_m = f^m(\alpha_0)$ iterated from `α₀ : ℝ`. -/
def ghaEigenval (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) : ℝ := (f ^ (m : ℤ)) α₀

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaEigenval`. -/
theorem ghaEigenval_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ghaEigenval f α₀ m = (f ^ (m : ℤ)) α₀ := rfl

@[simp, grind =]
theorem ghaEigenval_zero (f : Equiv.Perm ℝ) (α₀ : ℝ) : ghaEigenval f α₀ 0 = α₀ := by
  simp [ghaEigenval_def]

/-- Successive eigenvalue recurrence $\alpha_{m + 1} = f(\alpha_m)$. -/
@[simp, grind =]
theorem ghaEigenval_succ (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ghaEigenval f α₀ (m + 1) = f (ghaEigenval f α₀ m) := by
  rw [ghaEigenval_def, ghaEigenval_def, zpow_natCast, zpow_natCast, pow_succ', Equiv.Perm.mul_apply]

/-- Subtracting `α₀` from `ghaEigenval f α₀ m` recovers `quantumOpFun f (m : ℤ) α₀`. -/
theorem ghaEigenval_sub_zero (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ghaEigenval f α₀ m - α₀ = quantumOpFun f (m : ℤ) α₀ := by rw [ghaEigenval_def, quantumOpFun_def]

/-- Decomposing `ghaEigenval f α₀ m` as `quantumOpFun f (m : ℤ) α₀ + α₀`. -/
theorem ghaEigenval_eq_quantumOpFun_add (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ghaEigenval f α₀ m = quantumOpFun f (m : ℤ) α₀ + α₀ :=
  sub_eq_iff_eq_add.mp (ghaEigenval_sub_zero f α₀ m)

/-- For `Equiv.addRight 1`, $\alpha_m = \alpha_0 + m$. -/
@[simp, grind =]
theorem ghaEigenval_addRight_one (α₀ : ℝ) (m : ℕ) :
    ghaEigenval (Equiv.addRight (1 : ℝ)) α₀ m = α₀ + m := by
  rw [ghaEigenval_eq_quantumOpFun_add, quantumOpFun_addRight_one, Int.cast_natCast, add_comm]

/-- Spectral functional-calculus diagonal operator $g(H)$ on `FockSpace`. -/
def ghaDiagOp (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) : FockSpace →ₗ.[ℂ] FockSpace :=
  MeasureTheory.lpDiagonalOp (fun m : ℕ ↦ g (ghaEigenval f α₀ m))

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaDiagOp`. -/
theorem ghaDiagOp_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) :
    ghaDiagOp f α₀ g = MeasureTheory.lpDiagonalOp (fun m : ℕ ↦ g (ghaEigenval f α₀ m)) := rfl

/-- Domain identification of `ghaDiagOp f α₀ g` with `MeasureTheory.lpDiagonalOpDomain`. -/
theorem ghaDiagOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) :
    (ghaDiagOp f α₀ g).domain =
      MeasureTheory.lpDiagonalOpDomain (fun m : ℕ ↦ g (ghaEigenval f α₀ m)) := rfl

@[simp, grind =]
theorem ghaDiagOp_apply (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ)
    (ψ : (ghaDiagOp f α₀ g).domain) (m : ℕ) :
    ghaDiagOp f α₀ g ψ m = g (ghaEigenval f α₀ m) * (ψ : FockSpace) m := rfl

/-- Summability characterization of `(ghaDiagOp f α₀ g).domain`. -/
theorem mem_ghaDiagOp_domain_iff_summable (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) (ψ : FockSpace) :
    ψ ∈ (ghaDiagOp f α₀ g).domain ↔
      Summable (fun m : ℕ ↦ ‖g (ghaEigenval f α₀ m)‖ ^ 2 * ‖ψ m‖ ^ 2) :=
  MeasureTheory.mem_lpDiagonalOpDomain_iff_summable _ ψ

/-- Every number state `fockKet m` belongs to `(ghaDiagOp f α₀ g).domain`. -/
theorem fockKet_mem_ghaDiagOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) (m : ℕ) :
    fockKet m ∈ (ghaDiagOp f α₀ g).domain := by
  rw [fockKet_def, ghaDiagOp_def]; exact MeasureTheory.lpDiagonalOp_single_mem _ m 1

/-- Eigenvalue action of `ghaDiagOp f α₀ g` on `fockKet m`. -/
@[simp, grind =]
theorem ghaDiagOp_fockKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) (m : ℕ) :
    ghaDiagOp f α₀ g ⟨fockKet m, fockKet_mem_ghaDiagOp_domain f α₀ g m⟩ =
      g (ghaEigenval f α₀ m) • fockKet m :=
  MeasureTheory.lpDiagonalOp_single (fun k : ℕ ↦ g (ghaEigenval f α₀ k)) m 1

/-- The domain of `ghaDiagOp f α₀ g` is dense in `FockSpace`. -/
theorem ghaDiagOp_denseDomain (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) :
    Dense ((ghaDiagOp f α₀ g).domain : Set FockSpace) := MeasureTheory.lpDiagonalOp_denseDomain _

/-- Every spectral diagonal operator `ghaDiagOp f α₀ g` is closed on `FockSpace`. -/
theorem ghaDiagOp_isClosed (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) :
    (ghaDiagOp f α₀ g).IsClosed := MeasureTheory.lpDiagonalOp_isClosed _

/-- The Hilbert-space adjoint of `ghaDiagOp f α₀ g` is `ghaDiagOp f α₀ (star ∘ g)`. -/
theorem ghaDiagOp_adjoint (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) :
    (ghaDiagOp f α₀ g)† = ghaDiagOp f α₀ (star ∘ g) := MeasureTheory.lpDiagonalOp_adjoint _

/-- For every real-valued `g : ℝ → ℝ`, `ghaDiagOp f α₀ (fun x ↦ (g x : ℂ))` is self-adjoint. -/
theorem isSelfAdjoint_ghaDiagOp_ofReal (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℝ) :
    IsSelfAdjoint (ghaDiagOp f α₀ (fun x ↦ (g x : ℂ))) := by
  rw [ghaDiagOp_def]
  exact MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun m : ℕ ↦ g (ghaEigenval f α₀ m))

/-- Vacuum expectation $\langle 0 | [m]_f(H) | 0 \rangle = [m]_f(\alpha_0)$ on `FockSpace`. -/
theorem inner_fockKet_zero_ghaDiagOp_quantumOpFun (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ⟪fockKet 0,
      ghaDiagOp f α₀ (fun x ↦ ((quantumOpFun f (m : ℤ) x : ℝ) : ℂ))
        ⟨fockKet 0, fockKet_mem_ghaDiagOp_domain f α₀ _ 0⟩⟫_ℂ =
      ((quantumOpFun f (m : ℤ) α₀ : ℝ) : ℂ) := by
  rw [ghaDiagOp_fockKet, ghaEigenval_zero, inner_smul_right, inner_fockKet]; simp

/-- The self-adjoint Hamiltonian operator $H$ on `FockSpace` with spectrum $\alpha_m$. -/
def ghaHamiltonianOp (f : Equiv.Perm ℝ) (α₀ : ℝ) : FockSpace →ₗ.[ℂ] FockSpace :=
  ghaDiagOp f α₀ (fun x ↦ (x : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaHamiltonianOp`. -/
theorem ghaHamiltonianOp_def (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    ghaHamiltonianOp f α₀ = ghaDiagOp f α₀ (fun x ↦ (x : ℂ)) := rfl

/-- The Hamiltonian `ghaHamiltonianOp f α₀` is self-adjoint on `FockSpace`. -/
theorem isSelfAdjoint_ghaHamiltonianOp (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    IsSelfAdjoint (ghaHamiltonianOp f α₀) := by
  rw [ghaHamiltonianOp_def]; exact isSelfAdjoint_ghaDiagOp_ofReal f α₀ id

/-- Every number state `fockKet m` belongs to `(ghaHamiltonianOp f α₀).domain`. -/
theorem fockKet_mem_ghaHamiltonianOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    fockKet m ∈ (ghaHamiltonianOp f α₀).domain := fockKet_mem_ghaDiagOp_domain f α₀ _ m

/-- Eigenstate equation $H |m\rangle = \alpha_m |m\rangle$ on `FockSpace`. -/
@[simp, grind =]
theorem ghaHamiltonianOp_fockKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ghaHamiltonianOp f α₀ ⟨fockKet m, fockKet_mem_ghaHamiltonianOp_domain f α₀ m⟩ =
      (ghaEigenval f α₀ m : ℂ) • fockKet m := ghaDiagOp_fockKet f α₀ (fun x ↦ (x : ℂ)) m

/-- The self-adjoint deformed number operator $N_f$ on `FockSpace` with eigenvalues `[m]_f(α₀)`. -/
def ghaNumberOp (f : Equiv.Perm ℝ) (α₀ : ℝ) : FockSpace →ₗ.[ℂ] FockSpace :=
  MeasureTheory.lpDiagonalOp (fun m : ℕ ↦ ((quantumOpFun f (m : ℤ) α₀ : ℝ) : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaNumberOp`. -/
theorem ghaNumberOp_def (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    ghaNumberOp f α₀ =
      MeasureTheory.lpDiagonalOp (fun m : ℕ ↦ ((quantumOpFun f (m : ℤ) α₀ : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem ghaNumberOp_apply (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : (ghaNumberOp f α₀).domain) (m : ℕ) :
    ghaNumberOp f α₀ ψ m = ((quantumOpFun f (m : ℤ) α₀ : ℝ) : ℂ) * (ψ : FockSpace) m := rfl

/-- Summability characterization of `(ghaNumberOp f α₀).domain`. -/
theorem mem_ghaNumberOp_domain_iff_summable (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : FockSpace) :
    ψ ∈ (ghaNumberOp f α₀).domain ↔
      Summable (fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀ ^ 2 * ‖ψ m‖ ^ 2) := by
  rw [ghaNumberOp_def, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The deformed number operator `ghaNumberOp f α₀` is self-adjoint on `FockSpace`. -/
theorem isSelfAdjoint_ghaNumberOp (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    IsSelfAdjoint (ghaNumberOp f α₀) := by
  rw [ghaNumberOp_def]
  exact MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀)

/-- Every number state `fockKet m` belongs to `(ghaNumberOp f α₀).domain`. -/
theorem fockKet_mem_ghaNumberOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    fockKet m ∈ (ghaNumberOp f α₀).domain := by
  rw [fockKet_def, ghaNumberOp_def]; exact MeasureTheory.lpDiagonalOp_single_mem _ m 1

/-- Eigenstate action $N_f |m\rangle = [m]_f(\alpha_0) |m\rangle$ on `FockSpace`. -/
@[simp, grind =]
theorem ghaNumberOp_fockKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ghaNumberOp f α₀ ⟨fockKet m, fockKet_mem_ghaNumberOp_domain f α₀ m⟩ =
      ((quantumOpFun f (m : ℤ) α₀ : ℝ) : ℂ) • fockKet m :=
  MeasureTheory.lpDiagonalOp_single (fun k : ℕ ↦ ((quantumOpFun f (k : ℤ) α₀ : ℝ) : ℂ)) m 1

/-- Classical number-operator action $N |m\rangle = m |m\rangle$ at `f = Equiv.addRight 1`. -/
theorem ghaNumberOp_addRight_one_fockKet (α₀ : ℝ) (m : ℕ) :
    ghaNumberOp (Equiv.addRight (1 : ℝ)) α₀
        ⟨fockKet m, fockKet_mem_ghaNumberOp_domain (Equiv.addRight (1 : ℝ)) α₀ m⟩ =
      (m : ℂ) • fockKet m := by
  rw [ghaNumberOp_fockKet, quantumOpFun_addRight_one, Int.cast_natCast, Complex.ofReal_natCast]

/-- The `n`-th spectral power $N_f^n$ of the deformed number operator on `FockSpace`. -/
def ghaNumberOpPow (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) : FockSpace →ₗ.[ℂ] FockSpace :=
  MeasureTheory.lpDiagonalOp (fun m : ℕ ↦ ((quantumOpFun f (m : ℤ) α₀ ^ n : ℝ) : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaNumberOpPow`. -/
theorem ghaNumberOpPow_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) :
    ghaNumberOpPow f α₀ n =
      MeasureTheory.lpDiagonalOp (fun m : ℕ ↦ ((quantumOpFun f (m : ℤ) α₀ ^ n : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem ghaNumberOpPow_one (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    ghaNumberOpPow f α₀ 1 = ghaNumberOp f α₀ := by simp [ghaNumberOpPow_def, ghaNumberOp_def]

/-- Summability characterization of `(ghaNumberOpPow f α₀ n).domain`. -/
theorem mem_ghaNumberOpPow_domain_iff_summable (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ)
    (ψ : FockSpace) :
    ψ ∈ (ghaNumberOpPow f α₀ n).domain ↔
      Summable (fun m : ℕ ↦ (quantumOpFun f (m : ℤ) α₀ ^ n) ^ 2 * ‖ψ m‖ ^ 2) := by
  rw [ghaNumberOpPow_def, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Every power `ghaNumberOpPow f α₀ n` is self-adjoint on `FockSpace`. -/
theorem isSelfAdjoint_ghaNumberOpPow (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) :
    IsSelfAdjoint (ghaNumberOpPow f α₀ n) := by
  rw [ghaNumberOpPow_def]
  exact MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal
    (fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀ ^ n)

/-- Every number state `fockKet m` belongs to `(ghaNumberOpPow f α₀ n).domain`. -/
theorem fockKet_mem_ghaNumberOpPow_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) (n m : ℕ) :
    fockKet m ∈ (ghaNumberOpPow f α₀ n).domain := by
  rw [fockKet_def, ghaNumberOpPow_def]; exact MeasureTheory.lpDiagonalOp_single_mem _ m 1

/-- Eigenstate action $N_f^n |m\rangle = ([m]_f(\alpha_0))^n |m\rangle$ on `FockSpace`. -/
@[simp, grind =]
theorem ghaNumberOpPow_fockKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (n m : ℕ) :
    ghaNumberOpPow f α₀ n ⟨fockKet m, fockKet_mem_ghaNumberOpPow_domain f α₀ n m⟩ =
      ((quantumOpFun f (m : ℤ) α₀ ^ n : ℝ) : ℂ) • fockKet m :=
  MeasureTheory.lpDiagonalOp_single (fun k : ℕ ↦ ((quantumOpFun f (k : ℤ) α₀ ^ n : ℝ) : ℂ)) m 1

/-- Classical number-operator power action $N^n |m\rangle = m^n |m\rangle$ at
`f = Equiv.addRight 1`. -/
theorem ghaNumberOpPow_addRight_one_fockKet (α₀ : ℝ) (n m : ℕ) :
    ghaNumberOpPow (Equiv.addRight (1 : ℝ)) α₀ n
        ⟨fockKet m, fockKet_mem_ghaNumberOpPow_domain (Equiv.addRight (1 : ℝ)) α₀ n m⟩ =
      ((m : ℂ) ^ n) • fockKet m := by
  rw [ghaNumberOpPow_fockKet, quantumOpFun_addRight_one, Int.cast_natCast, Complex.ofReal_pow,
    Complex.ofReal_natCast]

/-- Membership equivalence `ψ ∈ D(H) ↔ ψ ∈ D(N_f)` on `FockSpace`. -/
theorem mem_ghaHamiltonianOp_domain_iff_mem_ghaNumberOp_domain
    (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : FockSpace) :
    ψ ∈ (ghaHamiltonianOp f α₀).domain ↔ ψ ∈ (ghaNumberOp f α₀).domain := by
  rw [ghaHamiltonianOp_def, ghaDiagOp_domain, ghaNumberOp_def, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff, MeasureTheory.mem_lpDiagonalOpDomain_iff]
  have hconst : Memℓp (fun m : ℕ ↦ (α₀ : ℂ) • (ψ : ℕ → ℂ) m) 2 := (lp.memℓp ψ).const_smul (α₀ : ℂ)
  constructor
  · intro hH; convert hH.sub hconst using 1; ext m
    simp only [Pi.sub_apply, smul_eq_mul, ← sub_mul, ← Complex.ofReal_sub, ghaEigenval_sub_zero]
  · intro hN; convert hN.add hconst using 1; ext m
    simp only [Pi.add_apply, smul_eq_mul, ← add_mul, ← Complex.ofReal_add,
      ← ghaEigenval_eq_quantumOpFun_add]

/-- Exact domain equality $\mathcal{D}(H) = \mathcal{D}(N_f)$ on `FockSpace`. -/
theorem ghaHamiltonianOp_domain_eq_ghaNumberOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaHamiltonianOp f α₀).domain = (ghaNumberOp f α₀).domain :=
  Submodule.ext (mem_ghaHamiltonianOp_domain_iff_mem_ghaNumberOp_domain f α₀)

/-- Pointwise operator identity $H \psi = N_f \psi + \alpha_0 \psi$ on $\mathcal{D}(H)$. -/
theorem ghaHamiltonianOp_apply_eq_ghaNumberOp_add_smul (f : Equiv.Perm ℝ) (α₀ : ℝ)
    {ψ : FockSpace} (hψ : ψ ∈ (ghaHamiltonianOp f α₀).domain) :
    ghaHamiltonianOp f α₀ ⟨ψ, hψ⟩ =
      ghaNumberOp f α₀
          ⟨ψ, (mem_ghaHamiltonianOp_domain_iff_mem_ghaNumberOp_domain f α₀ ψ).mp hψ⟩ +
        (α₀ : ℂ) • ψ := by
  ext m; simp only [ghaHamiltonianOp_def, ghaDiagOp_apply, ghaNumberOp_apply, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_mul, ← Complex.ofReal_add,
    ← ghaEigenval_eq_quantumOpFun_add]

/-- Number-state decomposition $H |m\rangle = \alpha_0 |m\rangle + N_f |m\rangle$ on `FockSpace`. -/
theorem ghaHamiltonianOp_fockKet_eq_ghaNumberOp_add (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ghaHamiltonianOp f α₀ ⟨fockKet m, fockKet_mem_ghaHamiltonianOp_domain f α₀ m⟩ =
      (α₀ : ℂ) • fockKet m +
        ghaNumberOp f α₀ ⟨fockKet m, fockKet_mem_ghaNumberOp_domain f α₀ m⟩ := by
  rw [ghaHamiltonianOp_apply_eq_ghaNumberOp_add_smul, add_comm]

/-- Exact equality of unbounded operators $H = N_f + \alpha_0 I$ in `FockSpace →ₗ.[ℂ] FockSpace`. -/
theorem ghaHamiltonianOp_eq_ghaNumberOp_add_smul_id (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    ghaHamiltonianOp f α₀ =
      ghaNumberOp f α₀ + ((α₀ : ℂ) • (LinearMap.id : FockSpace →ₗ[ℂ] FockSpace)).toPMap ⊤ := by
  have hdom :
      (ghaHamiltonianOp f α₀).domain =
        (ghaNumberOp f α₀ +
          ((α₀ : ℂ) • (LinearMap.id : FockSpace →ₗ[ℂ] FockSpace)).toPMap ⊤).domain := by
    rw [LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq,
      ghaHamiltonianOp_domain_eq_ghaNumberOp_domain]
  refine LinearPMap.ext hdom fun ψ hψ _ ↦ ?_
  rw [ghaHamiltonianOp_apply_eq_ghaNumberOp_add_smul f α₀ hψ, LinearPMap.add_apply]; rfl

/-- Generalized Stirling operator $\genfrac{\{}{\}}{0pt}{}{n}{k}_f(H)$ on `FockSpace`. -/
def ghaStirlingOp (f : Equiv.Perm ℝ) (α₀ : ℝ) (n k : ℕ) : FockSpace →ₗ.[ℂ] FockSpace :=
  ghaDiagOp f α₀ (fun x ↦ ((genStirlingSecond f n k x : ℝ) : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaStirlingOp`. -/
theorem ghaStirlingOp_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (n k : ℕ) :
    ghaStirlingOp f α₀ n k = ghaDiagOp f α₀ (fun x ↦ ((genStirlingSecond f n k x : ℝ) : ℂ)) := rfl

/-- Every generalized Stirling operator `ghaStirlingOp f α₀ n k` is self-adjoint on `FockSpace`. -/
theorem isSelfAdjoint_ghaStirlingOp (f : Equiv.Perm ℝ) (α₀ : ℝ) (n k : ℕ) :
    IsSelfAdjoint (ghaStirlingOp f α₀ n k) := by
  rw [ghaStirlingOp_def]; exact isSelfAdjoint_ghaDiagOp_ofReal f α₀ (genStirlingSecond f n k)

/-- Every number state `fockKet m` belongs to `(ghaStirlingOp f α₀ n k).domain`. -/
theorem fockKet_mem_ghaStirlingOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) (n k m : ℕ) :
    fockKet m ∈ (ghaStirlingOp f α₀ n k).domain := fockKet_mem_ghaDiagOp_domain f α₀ _ m

@[simp, grind =]
theorem ghaStirlingOp_fockKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (n k m : ℕ) :
    ghaStirlingOp f α₀ n k ⟨fockKet m, fockKet_mem_ghaStirlingOp_domain f α₀ n k m⟩ =
      ((genStirlingSecond f n k (ghaEigenval f α₀ m) : ℝ) : ℂ) • fockKet m :=
  ghaDiagOp_fockKet f α₀ _ m

/-- Kronecker-delta boundary evaluation of `ghaStirlingOp f α₀ n 0` on `fockKet m`. -/
theorem ghaStirlingOp_zero_right_fockKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (n m : ℕ) :
    ghaStirlingOp f α₀ n 0 ⟨fockKet m, fockKet_mem_ghaStirlingOp_domain f α₀ n 0 m⟩ =
      if n = 0 then fockKet m else 0 := by
  rw [ghaStirlingOp_fockKet, genStirlingSecond_zero_right]; split_ifs <;> simp

/-- Above-diagonal vanishing: when `n < k`, `ghaStirlingOp f α₀ n k` is `0` on domain `⊤`. -/
theorem ghaStirlingOp_eq_zero_of_lt (f : Equiv.Perm ℝ) (α₀ : ℝ) {n k : ℕ} (h : n < k) :
    ghaStirlingOp f α₀ n k = (0 : FockSpace →ₗ[ℂ] FockSpace).toPMap ⊤ := by
  have hdom : (ghaStirlingOp f α₀ n k).domain = ⊤ := by
    ext ψ
    simp only [Submodule.mem_top, iff_true, ghaStirlingOp_def, mem_ghaDiagOp_domain_iff_summable,
      genStirlingSecond_eq_zero_of_lt f h]; simp
  refine LinearPMap.ext hdom fun ψ hψ _ ↦ ?_; ext m
  change ghaDiagOp f α₀ (fun x ↦ ((genStirlingSecond f n k x : ℝ) : ℂ)) ⟨ψ, hψ⟩ m = 0
  rw [ghaDiagOp_apply, genStirlingSecond_eq_zero_of_lt f h, Complex.ofReal_zero, zero_mul]

/-- Shifted generalized Stirling operator $\genfrac{\{}{\}}{0pt}{}{n}{l}_f(f^l(H))$ on `FockSpace`.
-/
def ghaShiftedStirlingOp (f : Equiv.Perm ℝ) (α₀ : ℝ) (n l : ℕ) : FockSpace →ₗ.[ℂ] FockSpace :=
  ghaDiagOp f α₀ (fun x ↦ ((genStirlingSecond f n l ((f ^ (l : ℤ)) x) : ℝ) : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaShiftedStirlingOp`. -/
theorem ghaShiftedStirlingOp_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (n l : ℕ) :
    ghaShiftedStirlingOp f α₀ n l =
      ghaDiagOp f α₀ (fun x ↦ ((genStirlingSecond f n l ((f ^ (l : ℤ)) x) : ℝ) : ℂ)) := rfl

/-- Every shifted generalized Stirling operator `ghaShiftedStirlingOp f α₀ n l` is self-adjoint. -/
theorem isSelfAdjoint_ghaShiftedStirlingOp (f : Equiv.Perm ℝ) (α₀ : ℝ) (n l : ℕ) :
    IsSelfAdjoint (ghaShiftedStirlingOp f α₀ n l) := by
  rw [ghaShiftedStirlingOp_def]
  exact isSelfAdjoint_ghaDiagOp_ofReal f α₀ (fun x ↦ genStirlingSecond f n l ((f ^ (l : ℤ)) x))

/-- Every number state `fockKet m` belongs to `(ghaShiftedStirlingOp f α₀ n l).domain`. -/
theorem fockKet_mem_ghaShiftedStirlingOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) (n l m : ℕ) :
    fockKet m ∈ (ghaShiftedStirlingOp f α₀ n l).domain := fockKet_mem_ghaDiagOp_domain f α₀ _ m

@[simp, grind =]
theorem ghaShiftedStirlingOp_fockKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (n l m : ℕ) :
    ghaShiftedStirlingOp f α₀ n l
        ⟨fockKet m, fockKet_mem_ghaShiftedStirlingOp_domain f α₀ n l m⟩ =
      ((genStirlingSecond f n l (ghaEigenval f α₀ (l + m)) : ℝ) : ℂ) • fockKet m := by
  refine (ghaDiagOp_fockKet f α₀
    (fun x ↦ ((genStirlingSecond f n l ((f ^ (l : ℤ)) x) : ℝ) : ℂ)) m).trans ?_
  congr 3; rw [ghaEigenval_def, ghaEigenval_def, Nat.cast_add, zpow_add, Equiv.Perm.mul_apply]

/-- Generalized Bell polynomial operator
$\phi_{n, f}(z)(H) = \sum_{l = 0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_f(H) \, z^l$ on `FockSpace`. -/
def ghaBellPolyOp (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) (z : ℂ) : FockSpace →ₗ.[ℂ] FockSpace :=
  ghaDiagOp f α₀
    (fun h ↦ ∑ l ∈ Finset.range (n + 1), ((genStirlingSecond f n l h : ℝ) : ℂ) * z ^ l)

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaBellPolyOp`. -/
theorem ghaBellPolyOp_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) (z : ℂ) :
    ghaBellPolyOp f α₀ n z =
      ghaDiagOp f α₀
        (fun h ↦ ∑ l ∈ Finset.range (n + 1), ((genStirlingSecond f n l h : ℝ) : ℂ) * z ^ l) := rfl

/-- Every number state `fockKet m` belongs to `(ghaBellPolyOp f α₀ n z).domain`. -/
theorem fockKet_mem_ghaBellPolyOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) (z : ℂ) (m : ℕ) :
    fockKet m ∈ (ghaBellPolyOp f α₀ n z).domain := fockKet_mem_ghaDiagOp_domain f α₀ _ m

@[simp, grind =]
theorem ghaBellPolyOp_fockKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) (z : ℂ) (m : ℕ) :
    ghaBellPolyOp f α₀ n z ⟨fockKet m, fockKet_mem_ghaBellPolyOp_domain f α₀ n z m⟩ =
      (∑ l ∈ Finset.range (n + 1),
        ((genStirlingSecond f n l (ghaEigenval f α₀ m) : ℝ) : ℂ) * z ^ l) • fockKet m :=
  ghaDiagOp_fockKet f α₀ _ m

/-- At a real parameter `x : ℝ`, `ghaBellPolyOp f α₀ n (x : ℂ)` coincides with the spectral
operator of `genBellPoly f n x`. -/
theorem ghaBellPolyOp_ofReal (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) (x : ℝ) :
    ghaBellPolyOp f α₀ n (x : ℂ) = ghaDiagOp f α₀ (fun h ↦ ((genBellPoly f n x h : ℝ) : ℂ)) := by
  rw [ghaBellPolyOp_def]; congr 1; ext h; simp [genBellPoly_def]

/-- For every `x : ℝ`, `ghaBellPolyOp f α₀ n (x : ℂ)` is self-adjoint on `FockSpace`. -/
theorem isSelfAdjoint_ghaBellPolyOp_ofReal (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) (x : ℝ) :
    IsSelfAdjoint (ghaBellPolyOp f α₀ n (x : ℂ)) := by
  rw [ghaBellPolyOp_ofReal]; exact isSelfAdjoint_ghaDiagOp_ofReal f α₀ (genBellPoly f n x)

/-- Generalized Bell number operator $\phi_{n, f}(H) = \phi_{n, f}(1)(H)$ on `FockSpace`. -/
def ghaBellNumberOp (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) : FockSpace →ₗ.[ℂ] FockSpace :=
  ghaBellPolyOp f α₀ n 1

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaBellNumberOp`. -/
theorem ghaBellNumberOp_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) :
    ghaBellNumberOp f α₀ n = ghaBellPolyOp f α₀ n 1 := rfl

/-- `ghaBellNumberOp f α₀ n` coincides with the spectral operator of `genBellNumber f n`. -/
theorem ghaBellNumberOp_eq_ghaDiagOp_genBellNumber (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) :
    ghaBellNumberOp f α₀ n = ghaDiagOp f α₀ (fun h ↦ ((genBellNumber f n h : ℝ) : ℂ)) := by
  rw [ghaBellNumberOp_def, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, ghaBellPolyOp_ofReal]; congr 1

/-- Every generalized Bell number operator `ghaBellNumberOp f α₀ n` is self-adjoint on
`FockSpace`. -/
theorem isSelfAdjoint_ghaBellNumberOp (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) :
    IsSelfAdjoint (ghaBellNumberOp f α₀ n) := by
  rw [ghaBellNumberOp_eq_ghaDiagOp_genBellNumber]
  exact isSelfAdjoint_ghaDiagOp_ofReal f α₀ (genBellNumber f n)

end DiagonalOperators

/-! ### 3. Unbounded Annihilation and Creation Operators and Exact Adjointness -/

section LadderOperators

/-- Maximal $\ell^2$ domain of the generalized annihilation operator $a$ on `FockSpace`. -/
def ghaAnnihilDomain (f : Equiv.Perm ℝ) (α₀ : ℝ) : Submodule ℂ FockSpace where
  carrier := {ψ : FockSpace |
    Memℓp (fun m : ℕ ↦ (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * ψ (m + 1)) 2}
  zero_mem' := by rw [Set.mem_ofPred_eq]; convert lp.memℓp (0 : FockSpace) using 1; ext m; simp
  add_mem' {ψ φ} hψ hφ := by
    rw [Set.mem_ofPred_eq] at hψ hφ ⊢
    convert hψ.add hφ using 1; ext m; simp [mul_add]
  smul_mem' c {ψ} hψ := by
    rw [Set.mem_ofPred_eq] at hψ ⊢; convert hψ.const_smul c using 1
    ext m; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Definitional carrier equality for `Papers.arxiv_2606_16647.ghaAnnihilDomain`. -/
theorem ghaAnnihilDomain_def (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaAnnihilDomain f α₀ : Set FockSpace) =
      {ψ : FockSpace |
        Memℓp (fun m : ℕ ↦ (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * ψ (m + 1)) 2} :=
  rfl

@[simp, grind =]
theorem mem_ghaAnnihilDomain_iff (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : FockSpace) :
    ψ ∈ ghaAnnihilDomain f α₀ ↔
      Memℓp (fun m : ℕ ↦ (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * ψ (m + 1)) 2 :=
  Iff.rfl

/-- Unconditional summability characterization of `ψ ∈ ghaAnnihilDomain f α₀`. -/
theorem mem_ghaAnnihilDomain_iff_summable_sqrt (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : FockSpace) :
    ψ ∈ ghaAnnihilDomain f α₀ ↔
      Summable (fun m : ℕ ↦
        Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) ^ 2 * ‖ψ (m + 1)‖ ^ 2) := by
  rw [mem_ghaAnnihilDomain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- When `∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀`, `ψ ∈ ghaAnnihilDomain f α₀` holds if and only
if `m ↦ quantumOpFun f (m : ℤ) α₀ * ‖ψ m‖ ^ 2` is summable. -/
theorem mem_ghaAnnihilDomain_iff_summable {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀) (ψ : FockSpace) :
    ψ ∈ ghaAnnihilDomain f α₀ ↔
      Summable (fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀ * ‖ψ m‖ ^ 2) :=
  (mem_ghaAnnihilDomain_iff_summable_sqrt f α₀ ψ).trans <|
    (summable_congr fun m ↦ by rw [Real.sq_sqrt (hnonneg (m + 1))]).trans
      (summable_nat_add_iff (f := fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀ * ‖ψ m‖ ^ 2) 1)

/-- Unbounded generalized annihilation operator $a$ on `FockSpace`. -/
def ghaAnnihilOp (f : Equiv.Perm ℝ) (α₀ : ℝ) : FockSpace →ₗ.[ℂ] FockSpace where
  domain := ghaAnnihilDomain f α₀
  toFun :=
    { toFun := fun ψ ↦
        ⟨fun m : ℕ ↦
          (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * (ψ : FockSpace) (m + 1), ψ.2⟩
      map_add' := fun ψ φ ↦ by
        ext m; exact mul_add _ ((ψ : FockSpace) (m + 1)) ((φ : FockSpace) (m + 1))
      map_smul' := fun c ψ ↦ by ext m; exact mul_left_comm _ c ((ψ : FockSpace) (m + 1)) }

@[simp, grind =]
theorem ghaAnnihilOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaAnnihilOp f α₀).domain = ghaAnnihilDomain f α₀ := rfl

@[simp, grind =]
theorem ghaAnnihilOp_apply (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : (ghaAnnihilOp f α₀).domain) (m : ℕ) :
    ghaAnnihilOp f α₀ ψ m =
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * (ψ : FockSpace) (m + 1) := rfl

/-- Maximal $\ell^2$ domain of the generalized creation operator $a^\dagger$ on `FockSpace`. -/
def ghaCreateDomain (f : Equiv.Perm ℝ) (α₀ : ℝ) : Submodule ℂ FockSpace where
  carrier := {ψ : FockSpace |
    Memℓp (fun m : ℕ ↦
      if m = 0 then (0 : ℂ) else (Real.sqrt (quantumOpFun f (m : ℤ) α₀) : ℂ) * ψ (m - 1)) 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]; convert lp.memℓp (0 : FockSpace) using 1; ext m; split_ifs <;> simp
  add_mem' {ψ φ} hψ hφ := by
    rw [Set.mem_ofPred_eq] at hψ hφ ⊢
    convert hψ.add hφ using 1; ext m
    simp only [Pi.add_apply, lp.coeFn_add]; split_ifs <;> simp [mul_add]
  smul_mem' c {ψ} hψ := by
    rw [Set.mem_ofPred_eq] at hψ ⊢
    convert hψ.const_smul c using 1; ext m
    simp only [Pi.smul_apply, lp.coeFn_smul, smul_eq_mul]
    split_ifs <;> ring

/-- Definitional carrier equality for `Papers.arxiv_2606_16647.ghaCreateDomain`. -/
theorem ghaCreateDomain_def (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaCreateDomain f α₀ : Set FockSpace) =
      {ψ : FockSpace |
        Memℓp (fun m : ℕ ↦
          if m = 0 then (0 : ℂ) else (Real.sqrt (quantumOpFun f (m : ℤ) α₀) : ℂ) * ψ (m - 1)) 2} :=
  rfl

@[simp, grind =]
theorem mem_ghaCreateDomain_iff (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : FockSpace) :
    ψ ∈ ghaCreateDomain f α₀ ↔
      Memℓp (fun m : ℕ ↦
        if m = 0 then (0 : ℂ) else (Real.sqrt (quantumOpFun f (m : ℤ) α₀) : ℂ) * ψ (m - 1)) 2 :=
  Iff.rfl

/-- Unconditional summability characterization of `ψ ∈ ghaCreateDomain f α₀`. -/
theorem mem_ghaCreateDomain_iff_summable_sqrt (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : FockSpace) :
    ψ ∈ ghaCreateDomain f α₀ ↔
      Summable (fun m : ℕ ↦ Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) ^ 2 * ‖ψ m‖ ^ 2) := by
  rw [mem_ghaCreateDomain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    ← summable_nat_add_iff 1]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.add_sub_cancel, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- When `∀ m : ℕ, 0 ≤ quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀`, `ψ ∈ ghaCreateDomain f α₀` holds if
and only if `m ↦ quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ * ‖ψ m‖ ^ 2` is summable. -/
theorem mem_ghaCreateDomain_iff_summable {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) (ψ : FockSpace) :
    ψ ∈ ghaCreateDomain f α₀ ↔
      Summable (fun m : ℕ ↦ quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ * ‖ψ m‖ ^ 2) :=
  (mem_ghaCreateDomain_iff_summable_sqrt f α₀ ψ).trans <|
    summable_congr fun m ↦ by rw [Real.sq_sqrt (hnonneg m)]

/-- Unbounded generalized creation operator $a^\dagger$ on `FockSpace`. -/
def ghaCreateOp (f : Equiv.Perm ℝ) (α₀ : ℝ) : FockSpace →ₗ.[ℂ] FockSpace where
  domain := ghaCreateDomain f α₀
  toFun :=
    { toFun := fun ψ ↦
        ⟨fun m : ℕ ↦ if m = 0 then 0
          else (Real.sqrt (quantumOpFun f (m : ℤ) α₀) : ℂ) * (ψ : FockSpace) (m - 1), ψ.2⟩
      map_add' := fun ψ φ ↦ by
        ext m
        change (if m = 0 then (0 : ℂ) else _ * ((ψ : FockSpace) _ + (φ : FockSpace) _)) =
          (if m = 0 then 0 else _) + (if m = 0 then 0 else _)
        split_ifs
        · simp
        · exact mul_add _ _ _
      map_smul' := fun c ψ ↦ by
        ext m
        change (if m = 0 then (0 : ℂ) else _ * (c * (ψ : FockSpace) _)) =
          c * (if m = 0 then 0 else _)
        split_ifs
        · simp
        · ring }

@[simp, grind =]
theorem ghaCreateOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaCreateOp f α₀).domain = ghaCreateDomain f α₀ := rfl

@[simp, grind =]
theorem ghaCreateOp_apply (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : (ghaCreateOp f α₀).domain) (m : ℕ) :
    ghaCreateOp f α₀ ψ m =
      if m = 0 then 0
      else (Real.sqrt (quantumOpFun f (m : ℤ) α₀) : ℂ) * (ψ : FockSpace) (m - 1) := rfl

/-- Every number state `fockKet m` belongs to `ghaAnnihilDomain f α₀`. -/
theorem fockKet_mem_ghaAnnihilDomain (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    fockKet m ∈ ghaAnnihilDomain f α₀ := by
  rw [mem_ghaAnnihilDomain_iff]
  cases m with
  | zero =>
    convert lp.memℓp (0 : FockSpace) using 1; ext k; simp [fockKet_apply]
  | succ m =>
    convert lp.memℓp (lp.single (E := fun _ : ℕ ↦ ℂ) 2 m
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ)) using 1
    ext k
    by_cases hk : k = m <;> simp [fockKet_apply, lp.single_apply, hk]

/-- Every number state `fockKet m` belongs to `ghaCreateDomain f α₀`. -/
theorem fockKet_mem_ghaCreateDomain (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    fockKet m ∈ ghaCreateDomain f α₀ := by
  rw [mem_ghaCreateDomain_iff]
  convert lp.memℓp (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (m + 1)
    (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ)) using 1
  ext k
  cases k with
  | zero => simp [lp.single_apply]
  | succ k => by_cases hk : k = m <;> simp [fockKet_apply, lp.single_apply, hk]

/-- The annihilation domain `ghaAnnihilDomain f α₀` is dense in `FockSpace`. -/
theorem ghaAnnihilDomain_dense (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    Dense (ghaAnnihilDomain f α₀ : Set FockSpace) := fun ψ ↦
  mem_closure_of_tendsto (hasSum_fockKet ψ) (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (fockKet_mem_ghaAnnihilDomain f α₀ m))

/-- The creation domain `ghaCreateDomain f α₀` is dense in `FockSpace`. -/
theorem ghaCreateDomain_dense (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    Dense (ghaCreateDomain f α₀ : Set FockSpace) := fun ψ ↦
  mem_closure_of_tendsto (hasSum_fockKet ψ) (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (fockKet_mem_ghaCreateDomain f α₀ m))

/-- Vacuum annihilation $a |0\rangle = 0$ on `FockSpace`. -/
@[simp, grind =]
theorem ghaAnnihilOp_fockKet_zero (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    ghaAnnihilOp f α₀ ⟨fockKet 0, fockKet_mem_ghaAnnihilDomain f α₀ 0⟩ = 0 := by
  ext k; rw [ghaAnnihilOp_apply]; simp [fockKet_apply]

/-- Number-state lowering $a |m + 1\rangle = \sqrt{[m + 1]_f(\alpha_0)} \, |m\rangle$ on
`FockSpace`. -/
@[simp, grind =]
theorem ghaAnnihilOp_fockKet_succ (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ghaAnnihilOp f α₀ ⟨fockKet (m + 1), fockKet_mem_ghaAnnihilDomain f α₀ (m + 1)⟩ =
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) • fockKet m := by
  ext k
  rw [ghaAnnihilOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply, fockKet_apply]
  by_cases hk : k = m <;> simp [hk]

/-- Number-state raising $a^\dagger |m\rangle = \sqrt{[m + 1]_f(\alpha_0)} \, |m + 1\rangle$ on
`FockSpace`. -/
@[simp, grind =]
theorem ghaCreateOp_fockKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    ghaCreateOp f α₀ ⟨fockKet m, fockKet_mem_ghaCreateDomain f α₀ m⟩ =
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) • fockKet (m + 1) := by
  ext k
  rw [ghaCreateOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases k with
  | zero => simp [fockKet_apply]
  | succ k => by_cases hk : k = m <;> simp [fockKet_apply, hk]

/-- Classical annihilation action $a |m + 1\rangle = \sqrt{m + 1} \, |m\rangle$ at
`f = Equiv.addRight 1`. -/
theorem ghaAnnihilOp_addRight_one_fockKet_succ (α₀ : ℝ) (m : ℕ) :
    ghaAnnihilOp (Equiv.addRight (1 : ℝ)) α₀
        ⟨fockKet (m + 1), fockKet_mem_ghaAnnihilDomain (Equiv.addRight (1 : ℝ)) α₀ (m + 1)⟩ =
      (Real.sqrt (m + 1 : ℝ) : ℂ) • fockKet m := by
  rw [ghaAnnihilOp_fockKet_succ, quantumOpFun_addRight_one]; push_cast; rfl

/-- Classical creation action $a^\dagger |m\rangle = \sqrt{m + 1} \, |m + 1\rangle$ at
`f = Equiv.addRight 1`. -/
theorem ghaCreateOp_addRight_one_fockKet (α₀ : ℝ) (m : ℕ) :
    ghaCreateOp (Equiv.addRight (1 : ℝ)) α₀
        ⟨fockKet m, fockKet_mem_ghaCreateDomain (Equiv.addRight (1 : ℝ)) α₀ m⟩ =
      (Real.sqrt (m + 1 : ℝ) : ℂ) • fockKet (m + 1) := by
  rw [ghaCreateOp_fockKet, quantumOpFun_addRight_one]; push_cast; rfl

/-- Formal adjointness $\langle a \psi, \varphi \rangle_{\mathbb{C}} = \langle \psi, a^\dagger
\varphi \rangle_{\mathbb{C}}$ for all $\psi \in \mathcal{D}(a)$ and $\varphi \in
\mathcal{D}(a^\dagger)$. -/
theorem inner_ghaAnnihilOp_eq_inner_ghaCreateOp (f : Equiv.Perm ℝ) (α₀ : ℝ)
    (ψ : (ghaAnnihilOp f α₀).domain) (φ : (ghaCreateOp f α₀).domain) :
    ⟪ghaAnnihilOp f α₀ ψ, (φ : FockSpace)⟫_ℂ = ⟪(ψ : FockSpace), ghaCreateOp f α₀ φ⟫_ℂ := by
  have hsum : Summable (fun n : ℕ ↦ ⟪(ψ : FockSpace) n, (ghaCreateOp f α₀ φ) n⟫_ℂ) :=
    lp.summable_inner (ψ : FockSpace) (ghaCreateOp f α₀ φ)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hsum.tsum_eq_zero_add]
  have h0 : ⟪(ψ : FockSpace) 0, (ghaCreateOp f α₀ φ) 0⟫_ℂ = 0 := by simp
  rw [h0, zero_add]; refine tsum_congr fun m ↦ ?_
  simp only [ghaAnnihilOp_apply, ghaCreateOp_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.add_sub_cancel, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma ghaAnnihilOp_isFormalAdjoint (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaAnnihilOp f α₀).IsFormalAdjoint (ghaCreateOp f α₀) :=
  inner_ghaAnnihilOp_eq_inner_ghaCreateOp f α₀

/-- **Exact Hilbert-space adjoint of the annihilation operator:**
`(ghaAnnihilOp f α₀)† = ghaCreateOp f α₀` on `FockSpace`. -/
theorem ghaAnnihilOp_adjoint (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaAnnihilOp f α₀)† = ghaCreateOp f α₀ := by
  have hdense : Dense ((ghaAnnihilOp f α₀).domain : Set FockSpace) := ghaAnnihilDomain_dense f α₀
  refine le_antisymm ?_ ((ghaAnnihilOp_isFormalAdjoint f α₀).le_adjoint hdense)
  refine LinearPMap.le_of_eqLocus_ge fun φ hφ ↦ ?_
  set h : FockSpace := (ghaAnnihilOp f α₀)† ⟨φ, hφ⟩
  have hcoord : ∀ n : ℕ, h n =
      if n = 0 then 0
      else (Real.sqrt (quantumOpFun f (n : ℤ) α₀) : ℂ) * φ (n - 1) := by
    intro n
    cases n with
    | zero =>
      have hpair := LinearPMap.adjoint_isFormalAdjoint hdense ⟨φ, hφ⟩
        ⟨fockKet 0, fockKet_mem_ghaAnnihilDomain f α₀ 0⟩
      rw [ghaAnnihilOp_fockKet_zero, inner_zero_right, inner_fockKet_right] at hpair
      simpa using congrArg (starRingEnd ℂ) hpair
    | succ m =>
      have hpair := LinearPMap.adjoint_isFormalAdjoint hdense ⟨φ, hφ⟩
        ⟨fockKet (m + 1), fockKet_mem_ghaAnnihilDomain f α₀ (m + 1)⟩
      rw [ghaAnnihilOp_fockKet_succ, inner_smul_right, inner_fockKet_right,
        inner_fockKet_right] at hpair
      simpa only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] using congrArg (starRingEnd ℂ) hpair
  have hφ_create : φ ∈ (ghaCreateOp f α₀).domain := by
    rw [ghaCreateOp_domain, mem_ghaCreateDomain_iff]
    rw [show (fun n : ℕ ↦ if n = 0 then (0 : ℂ)
      else (Real.sqrt (quantumOpFun f (n : ℤ) α₀) : ℂ) * φ (n - 1)) = (h : ℕ → ℂ) from
        funext fun n ↦ (hcoord n).symm]
    exact lp.memℓp h
  refine ⟨hφ, hφ_create, ?_⟩
  ext n; exact hcoord n

/-- **Exact Hilbert-space adjoint of the creation operator:**
`(ghaCreateOp f α₀)† = ghaAnnihilOp f α₀` on `FockSpace`. -/
theorem ghaCreateOp_adjoint (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaCreateOp f α₀)† = ghaAnnihilOp f α₀ := by
  have hdense : Dense ((ghaCreateOp f α₀).domain : Set FockSpace) := ghaCreateDomain_dense f α₀
  refine le_antisymm ?_ ((ghaAnnihilOp_isFormalAdjoint f α₀).symm.le_adjoint hdense)
  refine LinearPMap.le_of_eqLocus_ge fun ψ hψ ↦ ?_
  set h : FockSpace := (ghaCreateOp f α₀)† ⟨ψ, hψ⟩
  have hcoord : ∀ m : ℕ, h m =
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * ψ (m + 1) := by
    intro m
    have hpair := LinearPMap.adjoint_isFormalAdjoint hdense ⟨ψ, hψ⟩
      ⟨fockKet m, fockKet_mem_ghaCreateDomain f α₀ m⟩
    rw [ghaCreateOp_fockKet, inner_smul_right, inner_fockKet_right, inner_fockKet_right] at hpair
    simpa only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply] using
      congrArg (starRingEnd ℂ) hpair
  have hψ_annihil : ψ ∈ (ghaAnnihilOp f α₀).domain := by
    rw [ghaAnnihilOp_domain, mem_ghaAnnihilDomain_iff]
    rw [show (fun m : ℕ ↦
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * ψ (m + 1)) = (h : ℕ → ℂ) from
        funext fun m ↦ (hcoord m).symm]
    exact lp.memℓp h
  refine ⟨hψ, hψ_annihil, ?_⟩
  ext m; exact hcoord m

/-- The annihilation operator `ghaAnnihilOp f α₀` is closed on `FockSpace`. -/
theorem ghaAnnihilOp_isClosed (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaAnnihilOp f α₀).IsClosed :=
  ghaCreateOp_adjoint f α₀ ▸ LinearPMap.adjoint_isClosed (ghaCreateDomain_dense f α₀)

/-- The creation operator `ghaCreateOp f α₀` is closed on `FockSpace`. -/
theorem ghaCreateOp_isClosed (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaCreateOp f α₀).IsClosed :=
  ghaAnnihilOp_adjoint f α₀ ▸ LinearPMap.adjoint_isClosed (ghaAnnihilDomain_dense f α₀)

/-- Domain inclusion $\mathcal{D}(N_f) \subseteq \mathcal{D}(a)$ on `FockSpace`. -/
theorem ghaNumberOp_domain_le_ghaAnnihilDomain (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    (ghaNumberOp f α₀).domain ≤ ghaAnnihilDomain f α₀ := by
  intro ψ hψ
  rw [mem_ghaAnnihilDomain_iff_summable_sqrt]
  have hN : Summable (fun m : ℕ ↦ quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ ^ 2 * ‖ψ (m + 1)‖ ^ 2) :=
    (summable_nat_add_iff
      (f := fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀ ^ 2 * ‖ψ m‖ ^ 2) 1).mpr
      ((mem_ghaNumberOp_domain_iff_summable f α₀ ψ).mp hψ)
  have hℓ2 : Summable (fun m : ℕ ↦ ‖ψ (m + 1)‖ ^ 2) := by
    refine (summable_nat_add_iff (f := fun m : ℕ ↦ ‖ψ m‖ ^ 2) 1).mpr ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ψ)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hℓ2.add hN)
  have hsq : Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) ^ 2 ≤
      1 + quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ ^ 2 := by
    by_cases ht : 0 ≤ quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀
    · rw [Real.sq_sqrt ht]; nlinarith [sq_nonneg (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ - 1)]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ht), zero_pow two_ne_zero]; positivity
  calc Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) ^ 2 * ‖ψ (m + 1)‖ ^ 2
      ≤ (1 + quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ ^ 2) * ‖ψ (m + 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = ‖ψ (m + 1)‖ ^ 2 + quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ ^ 2 * ‖ψ (m + 1)‖ ^ 2 := by ring

/-- Quadratic-form identity $\langle a \psi, a \varphi \rangle_{\mathbb{C}} = \langle \psi, N_f
\varphi \rangle_{\mathbb{C}}$ when `[m]_f(α₀) ≥ 0`. -/
theorem inner_ghaAnnihilOp_eq_inner_ghaNumberOp {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀)
    {ψ φ : FockSpace} (hψ : ψ ∈ ghaAnnihilDomain f α₀) (hφ : φ ∈ (ghaNumberOp f α₀).domain) :
    ⟪ghaAnnihilOp f α₀ ⟨ψ, hψ⟩,
      ghaAnnihilOp f α₀ ⟨φ, ghaNumberOp_domain_le_ghaAnnihilDomain f α₀ hφ⟩⟫_ℂ =
      ⟪ψ, ghaNumberOp f α₀ ⟨φ, hφ⟩⟫_ℂ := by
  have hsum : Summable (fun n : ℕ ↦ ⟪ψ n, (ghaNumberOp f α₀ ⟨φ, hφ⟩) n⟫_ℂ) :=
    lp.summable_inner ψ (ghaNumberOp f α₀ ⟨φ, hφ⟩)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hsum.tsum_eq_zero_add]
  have h0 : ⟪ψ 0, (ghaNumberOp f α₀ ⟨φ, hφ⟩) 0⟫_ℂ = 0 := by
    rw [ghaNumberOp_apply, Nat.cast_zero, quantumOpFun_zero, Complex.ofReal_zero, zero_mul,
      inner_zero_right]
  rw [h0, zero_add]
  refine tsum_congr fun m ↦ ?_
  simp only [ghaAnnihilOp_apply, ghaNumberOp_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  have hsq :
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) *
          (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) =
        ((quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg (m + 1))]
  linear_combination (conj (ψ (m + 1)) * φ (m + 1)) * hsq

/-- Norm-squared expansion $\|a \psi\|^2 = \sum_{m = 0}^\infty [m]_f(\alpha_0) \|\psi_m\|^2$ for
every $\psi \in \mathcal{D}(a)$ when `[m]_f(α₀) ≥ 0`. -/
theorem norm_ghaAnnihilOp_sq_eq_tsum {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀)
    {ψ : FockSpace} (hψ : ψ ∈ ghaAnnihilDomain f α₀) :
    ‖ghaAnnihilOp f α₀ ⟨ψ, hψ⟩‖ ^ 2 = ∑' m : ℕ, quantumOpFun f (m : ℤ) α₀ * ‖ψ m‖ ^ 2 := by
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (ghaAnnihilOp f α₀ ⟨ψ, hψ⟩)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  have hsum : Summable (fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀ * ‖ψ m‖ ^ 2) :=
    (mem_ghaAnnihilDomain_iff_summable hnonneg ψ).mp hψ
  rw [hnorm, hsum.tsum_eq_zero_add, Nat.cast_zero, quantumOpFun_zero, zero_mul, zero_add]
  refine tsum_congr fun m ↦ ?_
  rw [ghaAnnihilOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hnonneg (m + 1))]

/-- Exact von Neumann operator factorization $a^\dagger a = N_f$ on maximal domains in `FockSpace`
when `[m]_f(α₀) ≥ 0`. -/
theorem ghaAnnihilOp_adjointComp_eq_ghaNumberOp {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀) :
    (ghaAnnihilOp f α₀).adjointComp = ghaNumberOp f α₀ := by
  have hadj : (ghaAnnihilOp f α₀)† = ghaCreateOp f α₀ := ghaAnnihilOp_adjoint f α₀
  have hstep : ∀ ψ : FockSpace, ∀ hψ : ψ ∈ (ghaAnnihilOp f α₀).domain, ∀ m : ℕ,
      quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ * ‖ghaAnnihilOp f α₀ ⟨ψ, hψ⟩ m‖ ^ 2 =
        quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ ^ 2 * ‖ψ (m + 1)‖ ^ 2 := fun ψ hψ m ↦ by
    rw [ghaAnnihilOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hnonneg (m + 1))]
    ring
  have hdom : (ghaAnnihilOp f α₀).adjointComp.domain = (ghaNumberOp f α₀).domain := by
    ext ψ
    rw [LinearPMap.mem_adjointComp_domain, hadj, mem_ghaNumberOp_domain_iff_summable]
    constructor
    · rintro ⟨hψ, haψ⟩
      rw [ghaCreateOp_domain, mem_ghaCreateDomain_iff_summable (fun m ↦ hnonneg (m + 1))] at haψ
      exact (summable_nat_add_iff
        (f := fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀ ^ 2 * ‖ψ m‖ ^ 2) 1).mp
        (haψ.congr (hstep ψ hψ))
    · intro hN
      have hψ : ψ ∈ (ghaAnnihilOp f α₀).domain :=
        ghaNumberOp_domain_le_ghaAnnihilDomain f α₀
          ((mem_ghaNumberOp_domain_iff_summable f α₀ ψ).mpr hN)
      refine ⟨hψ, (ghaCreateOp_domain f α₀).symm ▸
        (mem_ghaCreateDomain_iff_summable (fun m ↦ hnonneg (m + 1)) _).mpr ?_⟩
      exact ((summable_nat_add_iff
        (f := fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀ ^ 2 * ‖ψ m‖ ^ 2) 1).mpr hN).congr
        fun m ↦ (hstep ψ hψ m).symm
  refine LinearPMap.ext hdom fun ψ hψ _ ↦ ?_
  rw [LinearPMap.adjointComp_apply]
  have hmem_create :
      ghaAnnihilOp f α₀ ⟨ψ, (ghaAnnihilOp f α₀).adjointComp_domain_le hψ⟩ ∈
        (ghaCreateOp f α₀).domain :=
    hadj ▸ (LinearPMap.mem_adjointComp_domain.mp hψ).choose_spec
  have hval :
      (ghaAnnihilOp f α₀)† ⟨ghaAnnihilOp f α₀ ⟨ψ, (ghaAnnihilOp f α₀).adjointComp_domain_le hψ⟩,
        (LinearPMap.mem_adjointComp_domain.mp hψ).choose_spec⟩ =
      ghaCreateOp f α₀
        ⟨ghaAnnihilOp f α₀ ⟨ψ, (ghaAnnihilOp f α₀).adjointComp_domain_le hψ⟩, hmem_create⟩ :=
    hadj.le.2 rfl
  rw [hval]
  ext n
  cases n with
  | zero =>
    rw [ghaCreateOp_apply, ghaNumberOp_apply]; simp
  | succ m =>
    simp only [ghaCreateOp_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, ghaAnnihilOp_apply, ghaNumberOp_apply]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg (m + 1))]

end LadderOperators

/-! ### 4. Finite-Occupation Core, Spectral-Ladder Deduction, and Normal-Ordered Calculus -/

section CoreAndDeductions

/-- The dense finite-occupation core of `FockSpace`, spanned over `ℂ` by all `fockKet m`. -/
def fockCore : Submodule ℂ FockSpace := Submodule.span ℂ (Set.range fockKet)

/-- Definitional unfolding of `Papers.arxiv_2606_16647.fockCore`. -/
theorem fockCore_def : fockCore = Submodule.span ℂ (Set.range fockKet) := rfl

/-- Every number state `fockKet m` belongs to `fockCore`. -/
theorem fockKet_mem_fockCore (m : ℕ) : fockKet m ∈ fockCore := Submodule.subset_span ⟨m, rfl⟩

/-- The finite-occupation core `fockCore` is dense in `FockSpace`. -/
theorem dense_fockCore : Dense (fockCore : Set FockSpace) := fun ψ ↦
  mem_closure_of_tendsto (hasSum_fockKet ψ) (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (fockKet_mem_fockCore m))

/-- The `m`-th number state viewed as a vector in `fockCore`. -/
def coreKet (m : ℕ) : fockCore := ⟨fockKet m, fockKet_mem_fockCore m⟩

/-- Definitional unfolding of `Papers.arxiv_2606_16647.coreKet`. -/
theorem coreKet_def (m : ℕ) : coreKet m = ⟨fockKet m, fockKet_mem_fockCore m⟩ := rfl

@[simp, grind =]
theorem coe_coreKet (m : ℕ) : (coreKet m : FockSpace) = fockKet m := rfl

/-- Every core number state `coreKet m` is nonzero in `fockCore`. -/
theorem coreKet_ne_zero (m : ℕ) : coreKet m ≠ 0 :=
  fun h ↦ fockKet_ne_zero m (congrArg Subtype.val h)

private lemma real_eq_of_smul_coreKet_eq {x y : ℝ} {m : ℕ}
    (h : (x : ℂ) • coreKet m = (y : ℂ) • coreKet m) : x = y :=
  Complex.ofReal_injective (smul_left_injective ℂ (coreKet_ne_zero m) h)

/-- Two linear endomorphisms of `fockCore` are equal whenever they agree on every `coreKet m`. -/
theorem fockCore_end_ext {T₁ T₂ : Module.End ℂ fockCore}
    (h : ∀ m : ℕ, T₁ (coreKet m) = T₂ (coreKet m)) : T₁ = T₂ := by
  have hmem : ∀ v : FockSpace, v ∈ fockCore → ∀ hv : v ∈ fockCore, T₁ ⟨v, hv⟩ = T₂ ⟨v, hv⟩ := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨m, rfl⟩ _; exact h m
    · intro h0; exact (T₁.map_zero).trans (T₂.map_zero).symm
    · intro x y hx hy ihx ihy hxy
      exact (T₁.map_add ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ _ (ihx hx) (ihy hy)).trans
        (T₂.map_add ⟨x, hx⟩ ⟨y, hy⟩).symm)
    · intro c x hx ihx hcx
      exact (T₁.map_smul c ⟨x, hx⟩).trans ((congrArg _ (ihx hx)).trans
        (T₂.map_smul c ⟨x, hx⟩).symm)
  exact LinearMap.ext fun ⟨u, hu⟩ ↦ hmem u hu hu

/-- Vacuum action $(a^\dagger a) |0\rangle = 0$ for ladder operators with $a |0\rangle = 0$. -/
theorem create_mul_annihil_coreKet_zero_of_ladder {a aDag : Module.End ℂ fockCore}
    (ha_zero : a (coreKet 0) = 0) : (aDag * a) (coreKet 0) = 0 := by
  rw [mul_apply_eq_comp, ha_zero, map_zero]

/-- Excited-state action $(a^\dagger a) |m + 1\rangle = N_m^2 |m + 1\rangle$. -/
theorem create_mul_annihil_coreKet_succ_of_ladder {a aDag : Module.End ℂ fockCore} {N : ℕ → ℝ}
    (ha_succ : ∀ m : ℕ, a (coreKet (m + 1)) = (N m : ℂ) • coreKet m)
    (haDag : ∀ m : ℕ, aDag (coreKet m) = (N m : ℂ) • coreKet (m + 1)) (m : ℕ) :
    (aDag * a) (coreKet (m + 1)) = ((N m ^ 2 : ℝ) : ℂ) • coreKet (m + 1) := by
  rw [mul_apply_eq_comp, ha_succ, map_smul, haDag, smul_smul, sq, Complex.ofReal_mul]

/-- Reverse ladder product $(a a^\dagger) |m\rangle = N_m^2 |m\rangle$. -/
theorem annihil_mul_create_coreKet_of_ladder {a aDag : Module.End ℂ fockCore} {N : ℕ → ℝ}
    (ha_succ : ∀ m : ℕ, a (coreKet (m + 1)) = (N m : ℂ) • coreKet m)
    (haDag : ∀ m : ℕ, aDag (coreKet m) = (N m : ℂ) • coreKet (m + 1)) (m : ℕ) :
    (a * aDag) (coreKet m) = ((N m ^ 2 : ℝ) : ℂ) • coreKet m := by
  rw [mul_apply_eq_comp, haDag, map_smul, ha_succ, smul_smul, sq, Complex.ofReal_mul]

section SpectralLadderDeduction

variable {f : Equiv.Perm ℝ} {φ : (ℝ → ℝ) →+* Module.End ℂ fockCore}
  {a aDag : Module.End ℂ fockCore} {α N : ℕ → ℝ}

/-- **Eigenvalue iteration deduction from the generalized Heisenberg relations:** if
`(φ, a, aDag)` forms a generalized Heisenberg algebra on `fockCore` with Hamiltonian eigenvalues
`α : ℕ → ℝ` and nonzero raising amplitudes `N : ℕ → ℝ`, then `α (m + 1) = f (α m)` and
`α m = (f ^ (m : ℤ)) (α 0)` for all `m : ℕ`. -/
theorem eigenval_eq_iterPerm_of_isGeneralizedHeisenberg
    (hGHA : IsGeneralizedHeisenberg f φ a aDag)
    (hH : ∀ m : ℕ, φ id (coreKet m) = (α m : ℂ) • coreKet m)
    (hfH : ∀ m : ℕ, φ f (coreKet m) = (f (α m) : ℂ) • coreKet m)
    (haDag : ∀ m : ℕ, aDag (coreKet m) = (N m : ℂ) • coreKet (m + 1))
    (hN : ∀ m : ℕ, N m ≠ 0) :
    (∀ m : ℕ, α (m + 1) = f (α m)) ∧ ∀ m : ℕ, α m = (f ^ (m : ℤ)) (α 0) := by
  have hstep : ∀ m : ℕ, α (m + 1) = f (α m) := fun m ↦ by
    have hrel := congrArg (fun T : Module.End ℂ fockCore ↦ T (coreKet m)) hGHA.hamil_mul_create
    simp only [mul_apply_eq_comp, haDag, map_smul, hH, hfH, smul_smul, ← Complex.ofReal_mul] at hrel
    exact mul_left_cancel₀ (hN m) ((real_eq_of_smul_coreKet_eq hrel).trans (mul_comm _ _))
  refine ⟨hstep, fun m ↦ ?_⟩
  induction m with
  | zero => simp
  | succ m ih => rw [hstep m, ih, ← ghaEigenval_def, ← ghaEigenval_succ, ghaEigenval_def]

/-- Commutator rewriting $(a^\dagger a) |m\rangle = (N_m^2 - f(\alpha_m) + \alpha_m) |m\rangle$. -/
theorem create_mul_annihil_coreKet_eq_comm_of_isGeneralizedHeisenberg
    (hGHA : IsGeneralizedHeisenberg f φ a aDag)
    (hH : ∀ m : ℕ, φ id (coreKet m) = (α m : ℂ) • coreKet m)
    (hfH : ∀ m : ℕ, φ f (coreKet m) = (f (α m) : ℂ) • coreKet m)
    (ha_succ : ∀ m : ℕ, a (coreKet (m + 1)) = (N m : ℂ) • coreKet m)
    (haDag : ∀ m : ℕ, aDag (coreKet m) = (N m : ℂ) • coreKet (m + 1)) (m : ℕ) :
    (aDag * a) (coreKet m) = ((N m ^ 2 - f (α m) + α m : ℝ) : ℂ) • coreKet m := by
  have hcomm : aDag * a = a * aDag - (φ f - φ id) := by rw [← hGHA.comm_annihil_create]; abel
  rw [hcomm, LinearMap.sub_apply, LinearMap.sub_apply,
    annihil_mul_create_coreKet_of_ladder ha_succ haDag m, hfH m, hH m,
    Complex.ofReal_add, Complex.ofReal_sub, add_smul, sub_smul]
  abel

/-- Difference invariance $N_{m + 1}^2 - f^{m + 2}(\alpha_0) = N_m^2 - f^{m + 1}(\alpha_0)$. -/
theorem ladder_sq_step_of_isGeneralizedHeisenberg
    (hGHA : IsGeneralizedHeisenberg f φ a aDag)
    (hH : ∀ m : ℕ, φ id (coreKet m) = (α m : ℂ) • coreKet m)
    (hfH : ∀ m : ℕ, φ f (coreKet m) = (f (α m) : ℂ) • coreKet m)
    (ha_succ : ∀ m : ℕ, a (coreKet (m + 1)) = (N m : ℂ) • coreKet m)
    (haDag : ∀ m : ℕ, aDag (coreKet m) = (N m : ℂ) • coreKet (m + 1))
    (hα : ∀ m : ℕ, α m = (f ^ (m : ℤ)) (α 0)) (m : ℕ) :
    N (m + 1) ^ 2 - (f ^ ((m + 2 : ℕ) : ℤ)) (α 0) =
      N m ^ 2 - (f ^ ((m + 1 : ℕ) : ℤ)) (α 0) := by
  have h1 := create_mul_annihil_coreKet_succ_of_ladder ha_succ haDag m
  have h2 := create_mul_annihil_coreKet_eq_comm_of_isGeneralizedHeisenberg
    hGHA hH hfH ha_succ haDag (m + 1)
  have heq : N m ^ 2 = N (m + 1) ^ 2 - f (α (m + 1)) + α (m + 1) :=
    real_eq_of_smul_coreKet_eq (h1.symm.trans h2)
  have hfα : f (α (m + 1)) = (f ^ ((m + 2 : ℕ) : ℤ)) (α 0) := by
    rw [hα (m + 1), ← ghaEigenval_def, ← ghaEigenval_succ, ghaEigenval_def]
  rw [hfα, hα (m + 1)] at heq; linarith

/-- Constant-difference identity $N_m^2 - f^{m + 1}(\alpha_0) = -\alpha_0$ for all `m : ℕ`. -/
theorem ladder_sq_sub_iterPerm_of_isGeneralizedHeisenberg
    (hGHA : IsGeneralizedHeisenberg f φ a aDag)
    (hH : ∀ m : ℕ, φ id (coreKet m) = (α m : ℂ) • coreKet m)
    (hfH : ∀ m : ℕ, φ f (coreKet m) = (f (α m) : ℂ) • coreKet m)
    (ha_zero : a (coreKet 0) = 0)
    (ha_succ : ∀ m : ℕ, a (coreKet (m + 1)) = (N m : ℂ) • coreKet m)
    (haDag : ∀ m : ℕ, aDag (coreKet m) = (N m : ℂ) • coreKet (m + 1))
    (hα : ∀ m : ℕ, α m = (f ^ (m : ℤ)) (α 0)) (m : ℕ) :
    N m ^ 2 - (f ^ ((m + 1 : ℕ) : ℤ)) (α 0) = -α 0 := by
  induction m with
  | zero =>
    have h1 : (0 : fockCore) = ((0 : ℝ) : ℂ) • coreKet 0 := by simp
    have h2 := (create_mul_annihil_coreKet_zero_of_ladder ha_zero).symm.trans
      (create_mul_annihil_coreKet_eq_comm_of_isGeneralizedHeisenberg hGHA hH hfH ha_succ haDag 0)
    have heq : 0 = N 0 ^ 2 - f (α 0) + α 0 := real_eq_of_smul_coreKet_eq (h1.symm.trans h2)
    simp only [Nat.zero_add, Nat.cast_one, zpow_one]; linarith
  | succ m ih =>
    exact (ladder_sq_step_of_isGeneralizedHeisenberg hGHA hH hfH ha_succ haDag hα m).trans ih

/-- **Squared ladder-amplitude deduction:** $N_m^2 = f^{m + 1}(\alpha_0) - \alpha_0 =
\alpha_{m + 1} - \alpha_0 = [m + 1]_f(\alpha_0)$ when `a |0⟩ = 0` and `α m = (f ^ (m : ℤ)) (α 0)`.
-/
theorem ladder_sq_eq_quantumOpFun_of_isGeneralizedHeisenberg
    (hGHA : IsGeneralizedHeisenberg f φ a aDag)
    (hH : ∀ m : ℕ, φ id (coreKet m) = (α m : ℂ) • coreKet m)
    (hfH : ∀ m : ℕ, φ f (coreKet m) = (f (α m) : ℂ) • coreKet m)
    (ha_zero : a (coreKet 0) = 0)
    (ha_succ : ∀ m : ℕ, a (coreKet (m + 1)) = (N m : ℂ) • coreKet m)
    (haDag : ∀ m : ℕ, aDag (coreKet m) = (N m : ℂ) • coreKet (m + 1))
    (hα : ∀ m : ℕ, α m = (f ^ (m : ℤ)) (α 0)) (m : ℕ) :
    N m ^ 2 = (f ^ ((m + 1 : ℕ) : ℤ)) (α 0) - α 0 ∧
      N m ^ 2 = α (m + 1) - α 0 ∧
      N m ^ 2 = quantumOpFun f ((m + 1 : ℕ) : ℤ) (α 0) := by
  have hsub := ladder_sq_sub_iterPerm_of_isGeneralizedHeisenberg
    hGHA hH hfH ha_zero ha_succ haDag hα m
  have hfirst : N m ^ 2 = (f ^ ((m + 1 : ℕ) : ℤ)) (α 0) - α 0 := by linarith
  exact ⟨hfirst, by rw [hfirst, ← hα (m + 1)], by rw [hfirst, ← quantumOpFun_def]⟩

end SpectralLadderDeduction

private lemma fockCore_le_of_fockKet_mem {D : Submodule ℂ FockSpace}
    (h : ∀ m : ℕ, fockKet m ∈ D) : fockCore ≤ D := by
  rw [fockCore_def, Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact h m

/-- The finite-occupation core `fockCore` is contained in `(ghaDiagOp f α₀ g).domain`. -/
theorem fockCore_le_ghaDiagOp_domain (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) :
    fockCore ≤ (ghaDiagOp f α₀ g).domain :=
  fockCore_le_of_fockKet_mem (fockKet_mem_ghaDiagOp_domain f α₀ g)

/-- The finite-occupation core `fockCore` is contained in `ghaAnnihilDomain f α₀`. -/
theorem fockCore_le_ghaAnnihilDomain (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    fockCore ≤ ghaAnnihilDomain f α₀ :=
  fockCore_le_of_fockKet_mem (fockKet_mem_ghaAnnihilDomain f α₀)

/-- The finite-occupation core `fockCore` is contained in `ghaCreateDomain f α₀`. -/
theorem fockCore_le_ghaCreateDomain (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    fockCore ≤ ghaCreateDomain f α₀ :=
  fockCore_le_of_fockKet_mem (fockKet_mem_ghaCreateDomain f α₀)

private lemma linearPMap_mem_fockCore_of_fockKet (T : FockSpace →ₗ.[ℂ] FockSpace)
    (hle : fockCore ≤ T.domain)
    (hket : ∀ m : ℕ, T ⟨fockKet m, hle (fockKet_mem_fockCore m)⟩ ∈ fockCore)
    {ψ : FockSpace} (hψ : ψ ∈ fockCore) :
    T ⟨ψ, hle hψ⟩ ∈ fockCore := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨m, rfl⟩; exact hket m
  · rw [show (⟨0, hle fockCore.zero_mem⟩ : T.domain) = 0 from rfl, LinearPMap.map_zero]
    exact fockCore.zero_mem
  · intro x y hx hy ihx ihy
    rw [show (⟨x + y, hle (fockCore.add_mem hx hy)⟩ : T.domain) =
      ⟨x, hle hx⟩ + ⟨y, hle hy⟩ from rfl, LinearPMap.map_add]
    exact fockCore.add_mem ihx ihy
  · intro c x hx ihx
    rw [show (⟨c • x, hle (fockCore.smul_mem c hx)⟩ : T.domain) =
      c • ⟨x, hle hx⟩ from rfl, LinearPMap.map_smul]
    exact fockCore.smul_mem c ihx

/-- `fockCore` is invariant under every spectral diagonal operator `ghaDiagOp f α₀ g`. -/
theorem ghaDiagOp_mem_fockCore (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ)
    {ψ : FockSpace} (hψ : ψ ∈ fockCore) :
    ghaDiagOp f α₀ g ⟨ψ, fockCore_le_ghaDiagOp_domain f α₀ g hψ⟩ ∈ fockCore :=
  linearPMap_mem_fockCore_of_fockKet (ghaDiagOp f α₀ g) (fockCore_le_ghaDiagOp_domain f α₀ g)
    (fun m ↦ by rw [ghaDiagOp_fockKet]; exact fockCore.smul_mem _ (fockKet_mem_fockCore m)) hψ

/-- `fockCore` is invariant under `ghaAnnihilOp f α₀`. -/
theorem ghaAnnihilOp_mem_fockCore (f : Equiv.Perm ℝ) (α₀ : ℝ)
    {ψ : FockSpace} (hψ : ψ ∈ fockCore) :
    ghaAnnihilOp f α₀ ⟨ψ, fockCore_le_ghaAnnihilDomain f α₀ hψ⟩ ∈ fockCore :=
  linearPMap_mem_fockCore_of_fockKet (ghaAnnihilOp f α₀) (fockCore_le_ghaAnnihilDomain f α₀)
    (fun m ↦ by
      cases m with
      | zero => rw [ghaAnnihilOp_fockKet_zero]; exact fockCore.zero_mem
      | succ m =>
        rw [ghaAnnihilOp_fockKet_succ]
        exact fockCore.smul_mem _ (fockKet_mem_fockCore m)) hψ

/-- `fockCore` is invariant under `ghaCreateOp f α₀`. -/
theorem ghaCreateOp_mem_fockCore (f : Equiv.Perm ℝ) (α₀ : ℝ)
    {ψ : FockSpace} (hψ : ψ ∈ fockCore) :
    ghaCreateOp f α₀ ⟨ψ, fockCore_le_ghaCreateDomain f α₀ hψ⟩ ∈ fockCore :=
  linearPMap_mem_fockCore_of_fockKet (ghaCreateOp f α₀) (fockCore_le_ghaCreateDomain f α₀)
    (fun m ↦ by rw [ghaCreateOp_fockKet]; exact fockCore.smul_mem _ (fockKet_mem_fockCore (m + 1)))
    hψ

/-- Restriction of a partial linear operator preserving `fockCore` to `Module.End ℂ fockCore`. -/
def fockCoreRestrict (T : FockSpace →ₗ.[ℂ] FockSpace) (hle : fockCore ≤ T.domain)
    (hinv : ∀ {ψ : FockSpace} (hψ : ψ ∈ fockCore), T ⟨ψ, hle hψ⟩ ∈ fockCore) :
    Module.End ℂ fockCore where
  toFun ψ := ⟨T ⟨ψ.1, hle ψ.2⟩, hinv ψ.2⟩
  map_add' ψ φ := Subtype.ext (T.map_add ⟨ψ.1, hle ψ.2⟩ ⟨φ.1, hle φ.2⟩)
  map_smul' c ψ := Subtype.ext (T.map_smul c ⟨ψ.1, hle ψ.2⟩)

/-- Restriction of `ghaDiagOp f α₀ g` to `Module.End ℂ fockCore`. -/
def coreDiagEnd (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) : Module.End ℂ fockCore :=
  fockCoreRestrict (ghaDiagOp f α₀ g) (fockCore_le_ghaDiagOp_domain f α₀ g)
    (ghaDiagOp_mem_fockCore f α₀ g)

@[simp, grind =]
theorem coe_coreDiagEnd_apply (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) (ψ : fockCore) :
    (coreDiagEnd f α₀ g ψ : FockSpace) =
      ghaDiagOp f α₀ g ⟨ψ.1, fockCore_le_ghaDiagOp_domain f α₀ g ψ.2⟩ := rfl

@[simp, grind =]
theorem coreDiagEnd_coreKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) (m : ℕ) :
    coreDiagEnd f α₀ g (coreKet m) = g (ghaEigenval f α₀ m) • coreKet m :=
  Subtype.ext (ghaDiagOp_fockKet f α₀ g m)

/-- Spectral functional-calculus ring homomorphism `(ℝ → ℝ) →+* Module.End ℂ fockCore`. -/
def coreFuncCalc (f : Equiv.Perm ℝ) (α₀ : ℝ) : (ℝ → ℝ) →+* Module.End ℂ fockCore where
  toFun g := coreDiagEnd f α₀ (fun x ↦ (g x : ℂ))
  map_one' := fockCore_end_ext fun m ↦ by simp
  map_mul' g₁ g₂ := fockCore_end_ext fun m ↦ by
    rw [mul_apply_eq_comp, coreDiagEnd_coreKet, coreDiagEnd_coreKet, map_smul,
      coreDiagEnd_coreKet, smul_smul, Pi.mul_apply, Complex.ofReal_mul, mul_comm]
  map_zero' := fockCore_end_ext fun m ↦ by simp
  map_add' g₁ g₂ := fockCore_end_ext fun m ↦ by simp [Pi.add_apply, Complex.ofReal_add, add_smul]

/-- Definitional unfolding of `Papers.arxiv_2606_16647.coreFuncCalc`. -/
theorem coreFuncCalc_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℝ) :
    coreFuncCalc f α₀ g = coreDiagEnd f α₀ (fun x ↦ (g x : ℂ)) := rfl

@[simp, grind =]
theorem coe_coreFuncCalc_apply (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℝ) (ψ : fockCore) :
    (coreFuncCalc f α₀ g ψ : FockSpace) =
      ghaDiagOp f α₀ (fun x ↦ (g x : ℂ)) ⟨ψ.1, fockCore_le_ghaDiagOp_domain f α₀ _ ψ.2⟩ := rfl

@[simp, grind =]
theorem coreFuncCalc_coreKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℝ) (m : ℕ) :
    coreFuncCalc f α₀ g (coreKet m) = (g (ghaEigenval f α₀ m) : ℂ) • coreKet m :=
  coreDiagEnd_coreKet f α₀ (fun x ↦ (g x : ℂ)) m

/-- Restriction of `ghaAnnihilOp f α₀` to `Module.End ℂ fockCore`. -/
def coreAnnihil (f : Equiv.Perm ℝ) (α₀ : ℝ) : Module.End ℂ fockCore :=
  fockCoreRestrict (ghaAnnihilOp f α₀) (fockCore_le_ghaAnnihilDomain f α₀)
    (ghaAnnihilOp_mem_fockCore f α₀)

@[simp, grind =]
theorem coe_coreAnnihil_apply (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : fockCore) :
    (coreAnnihil f α₀ ψ : FockSpace) =
      ghaAnnihilOp f α₀ ⟨ψ.1, fockCore_le_ghaAnnihilDomain f α₀ ψ.2⟩ := rfl

@[simp, grind =]
theorem coreAnnihil_coreKet_zero (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    coreAnnihil f α₀ (coreKet 0) = 0 := Subtype.ext (ghaAnnihilOp_fockKet_zero f α₀)

@[simp, grind =]
theorem coreAnnihil_coreKet_succ (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    coreAnnihil f α₀ (coreKet (m + 1)) =
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) • coreKet m :=
  Subtype.ext (ghaAnnihilOp_fockKet_succ f α₀ m)

/-- Restriction of `ghaCreateOp f α₀` to `Module.End ℂ fockCore`. -/
def coreCreate (f : Equiv.Perm ℝ) (α₀ : ℝ) : Module.End ℂ fockCore :=
  fockCoreRestrict (ghaCreateOp f α₀) (fockCore_le_ghaCreateDomain f α₀)
    (ghaCreateOp_mem_fockCore f α₀)

@[simp, grind =]
theorem coe_coreCreate_apply (f : Equiv.Perm ℝ) (α₀ : ℝ) (ψ : fockCore) :
    (coreCreate f α₀ ψ : FockSpace) =
      ghaCreateOp f α₀ ⟨ψ.1, fockCore_le_ghaCreateDomain f α₀ ψ.2⟩ := rfl

@[simp, grind =]
theorem coreCreate_coreKet (f : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    coreCreate f α₀ (coreKet m) =
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) • coreKet (m + 1) :=
  Subtype.ext (ghaCreateOp_fockKet f α₀ m)

/-- When `∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀`, `(coreCreate f α₀ * coreAnnihil f α₀)` acts on
`coreKet m` with eigenvalue `[m]_f(α₀)`. -/
theorem coreCreate_mul_coreAnnihil_coreKet {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀) (m : ℕ) :
    (coreCreate f α₀ * coreAnnihil f α₀) (coreKet m) =
      ((quantumOpFun f (m : ℤ) α₀ : ℝ) : ℂ) • coreKet m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [mul_apply_eq_comp, coreAnnihil_coreKet_succ, map_smul, coreCreate_coreKet, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg (k + 1))]

/-- **Fock-core realization of `IsGeneralizedHeisenberg`:** when
`∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀`, `(coreFuncCalc f α₀, coreAnnihil f α₀, coreCreate f α₀)`
satisfies `IsGeneralizedHeisenberg f` in `Module.End ℂ fockCore`. -/
theorem isGeneralizedHeisenberg_fockCore {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀) :
    IsGeneralizedHeisenberg f (coreFuncCalc f α₀) (coreAnnihil f α₀) (coreCreate f α₀) := by
  refine ⟨fun g ↦ fockCore_end_ext fun m ↦ ?_, fun g ↦ fockCore_end_ext fun m ↦ ?_,
    fockCore_end_ext fun m ↦ ?_⟩
  · cases m with
    | zero => simp
    | succ k =>
      rw [mul_apply_eq_comp, coreFuncCalc_coreKet, map_smul, coreAnnihil_coreKet_succ,
        mul_apply_eq_comp, coreAnnihil_coreKet_succ, map_smul, coreFuncCalc_coreKet,
        Function.comp_apply, ghaEigenval_succ, smul_smul, smul_smul, mul_comm]
  · rw [mul_apply_eq_comp, coreCreate_coreKet, map_smul, coreFuncCalc_coreKet,
      mul_apply_eq_comp, coreFuncCalc_coreKet, map_smul, coreCreate_coreKet,
      Function.comp_apply, ghaEigenval_succ, smul_smul, smul_smul, mul_comm]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, coreCreate_mul_coreAnnihil_coreKet hnonneg m,
      mul_apply_eq_comp, coreCreate_coreKet, map_smul, coreAnnihil_coreKet_succ, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg (m + 1)), coreFuncCalc_coreKet,
      coreFuncCalc_coreKet, ← sub_smul, ← sub_smul]
    congr 1; simp only [id_eq, ← Complex.ofReal_sub]; congr 1
    rw [← ghaEigenval_sub_zero, ← ghaEigenval_sub_zero, ghaEigenval_succ]; ring

/-- Generalized normal-ordering operator identity on `fockCore` when `[m]_f(α₀) ≥ 0`. -/
theorem coreNumberOp_pow_eq_sum_normal_ordered {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀) (n : ℕ) :
    (coreCreate f α₀ * coreAnnihil f α₀) ^ n =
      ∑ l ∈ Finset.range (n + 1),
        coreFuncCalc f α₀ (genStirlingSecond f n l) * coreCreate f α₀ ^ l * coreAnnihil f α₀ ^ l :=
  (isGeneralizedHeisenberg_fockCore hnonneg).normal_ordering n

/-- Normal-monomial action `((a†)^l a^l) |m⟩ = ([m]_f(α₀))_l |m⟩` on `fockCore` when
`[m]_f(α₀) ≥ 0`. -/
theorem coreCreate_pow_mul_coreAnnihil_pow_coreKet {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀) (m l : ℕ) :
    (coreCreate f α₀ ^ l * coreAnnihil f α₀ ^ l) (coreKet m) =
      ((genDescFactorial f α₀ (m : ℤ) l : ℝ) : ℂ) • coreKet m := by
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    cases m with
    | zero =>
      rw [genDescFactorial_nat_eq_zero_of_lt f α₀ (Nat.succ_pos l), Complex.ofReal_zero, zero_smul,
        pow_succ (coreAnnihil f α₀) l, ← mul_assoc, mul_apply_eq_comp, coreAnnihil_coreKet_zero,
        map_zero]
    | succ k =>
      have hsplit :
          coreCreate f α₀ ^ (l + 1) * coreAnnihil f α₀ ^ (l + 1) =
            coreCreate f α₀ * (coreCreate f α₀ ^ l * coreAnnihil f α₀ ^ l) *
              coreAnnihil f α₀ := by
        rw [pow_succ' (coreCreate f α₀) l, pow_succ (coreAnnihil f α₀) l]; simp only [mul_assoc]
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hsplit, mul_apply_eq_comp, coreAnnihil_coreKet_succ, map_smul, mul_apply_eq_comp,
        ih k, map_smul, coreCreate_coreKet, smul_smul, smul_smul]
      congr 1; rw [genDescFactorial_succ_left, hsub, Complex.ofReal_mul]
      have hsq :
          (Real.sqrt (quantumOpFun f ((k + 1 : ℕ) : ℤ) α₀) : ℂ) *
              (Real.sqrt (quantumOpFun f ((k + 1 : ℕ) : ℤ) α₀) : ℂ) =
            ((quantumOpFun f ((k + 1 : ℕ) : ℤ) α₀ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg (k + 1))]
      linear_combination ((genDescFactorial f α₀ (k : ℤ) l : ℝ) : ℂ) * hsq

/-- Action of `(coreCreate f α₀ * coreAnnihil f α₀) ^ n` on `coreKet m` when `[m]_f(α₀) ≥ 0`. -/
theorem coreNumberOp_pow_coreKet {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀) (n m : ℕ) :
    ((coreCreate f α₀ * coreAnnihil f α₀) ^ n) (coreKet m) =
      ((quantumOpFun f (m : ℤ) α₀ ^ n : ℝ) : ℂ) • coreKet m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, coreCreate_mul_coreAnnihil_coreKet hnonneg m,
      smul_smul, pow_succ, Complex.ofReal_mul, mul_comm]

/-- **Normal-ordered number-operator expansion on number states in `FockSpace`:** when
`∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀`, evaluating the normal-ordered operator sum on `fockKet m`
yields $\left(\sum_{l = 0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_f(\alpha_m) ([m]_f(\alpha_0))_l\right)
|m\rangle = ([m]_f(\alpha_0))^n |m\rangle = N_f^n |m\rangle$. -/
theorem normal_ordered_sum_fockKet {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀) (n m : ℕ) :
    (((∑ l ∈ Finset.range (n + 1),
        coreFuncCalc f α₀ (genStirlingSecond f n l) * coreCreate f α₀ ^ l * coreAnnihil f α₀ ^ l)
        (coreKet m) : fockCore) : FockSpace) =
      ((∑ l ∈ Finset.range (n + 1),
          genStirlingSecond f n l (ghaEigenval f α₀ m) *
            genDescFactorial f α₀ (m : ℤ) l : ℝ) : ℂ) • fockKet m ∧
    ((∑ l ∈ Finset.range (n + 1),
        genStirlingSecond f n l (ghaEigenval f α₀ m) *
          genDescFactorial f α₀ (m : ℤ) l : ℝ) : ℂ) • fockKet m =
      ((quantumOpFun f (m : ℤ) α₀ ^ n : ℝ) : ℂ) • fockKet m ∧
    ghaNumberOpPow f α₀ n ⟨fockKet m, fockKet_mem_ghaNumberOpPow_domain f α₀ n m⟩ =
      ((∑ l ∈ Finset.range (n + 1),
          genStirlingSecond f n l (ghaEigenval f α₀ m) *
            genDescFactorial f α₀ (m : ℤ) l : ℝ) : ℂ) • fockKet m := by
  set S : ℝ := ∑ l ∈ Finset.range (n + 1),
    genStirlingSecond f n l (ghaEigenval f α₀ m) * genDescFactorial f α₀ (m : ℤ) l
  have hsum_core :
      (∑ l ∈ Finset.range (n + 1),
          coreFuncCalc f α₀ (genStirlingSecond f n l) * coreCreate f α₀ ^ l *
            coreAnnihil f α₀ ^ l) (coreKet m) = (S : ℂ) • coreKet m := by
    rw [LinearMap.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc, mul_apply_eq_comp, coreCreate_pow_mul_coreAnnihil_pow_coreKet hnonneg m l,
      map_smul, coreFuncCalc_coreKet, smul_smul, mul_comm, Complex.ofReal_mul]
  have hpow : (S : ℂ) • coreKet m = ((quantumOpFun f (m : ℤ) α₀ ^ n : ℝ) : ℂ) • coreKet m := by
    rw [← hsum_core, ← coreNumberOp_pow_eq_sum_normal_ordered hnonneg n,
      coreNumberOp_pow_coreKet hnonneg n m]
  have hcoe1 := by simpa only [Submodule.coe_smul, coe_coreKet] using congrArg Subtype.val hsum_core
  have hcoe2 := by simpa only [Submodule.coe_smul, coe_coreKet] using congrArg Subtype.val hpow
  exact ⟨hcoe1, hcoe2, (ghaNumberOpPow_fockKet f α₀ n m).trans hcoe2.symm⟩

/-- Hilbert-space Fock-basis deduction of the generalized falling-factorial power identity when
`∀ k : ℕ, 0 ≤ quantumOpFun f (k : ℤ) α₀`, via `fockKet m ≠ 0` in `FockSpace`. -/
theorem quantumOpFun_pow_eq_sum_of_fockSpace {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hnonneg : ∀ k : ℕ, 0 ≤ quantumOpFun f (k : ℤ) α₀) (m n : ℕ) :
    quantumOpFun f (m : ℤ) α₀ ^ n =
      ∑ l ∈ Finset.range (n + 1),
        genStirlingSecond f n l (ghaEigenval f α₀ m) * genDescFactorial f α₀ (m : ℤ) l := by
  have heq := (normal_ordered_sum_fockKet hnonneg n m).2.1
  exact (Complex.ofReal_injective (smul_left_injective ℂ (fockKet_ne_zero m) heq)).symm

/-- Non-vacuity and non-linearity benchmark on `FockSpace` for $f(x) = 2x + 1$ at $\alpha_0 = 0$. -/
theorem exists_nonlinear_fockSpace_witness :
    let q2 : ℝˣ := Units.mk0 2 two_ne_zero
    let f : Equiv.Perm ℝ := affineCharPerm q2 1
    (∀ m : ℕ, quantumOpFun f (m : ℤ) 0 = (2 : ℝ) ^ m - 1 ∧ 0 ≤ quantumOpFun f (m : ℤ) 0) ∧
      IsGeneralizedHeisenberg f (coreFuncCalc f 0) (coreAnnihil f 0) (coreCreate f 0) ∧
      (ghaAnnihilOp f 0)† = ghaCreateOp f 0 ∧
      (ghaAnnihilOp f 0).adjointComp = ghaNumberOp f 0 ∧
      ghaBellNumberOp f 0 2 ⟨fockKet 2, fockKet_mem_ghaBellPolyOp_domain f 0 2 1 2⟩ =
        (3 : ℂ) • fockKet 2 := by
  intro q2 f
  have hiter : ∀ m : ℕ, ghaEigenval f 0 m = (2 : ℝ) ^ m - 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ghaEigenval_succ, ih]
      change (2 : ℝ) * ((2 : ℝ) ^ m - 1) + 1 = (2 : ℝ) ^ (m + 1) - 1; ring
  have hq : ∀ m : ℕ, quantumOpFun f (m : ℤ) 0 = (2 : ℝ) ^ m - 1 := fun m ↦ by
    rw [← ghaEigenval_sub_zero, hiter m, sub_zero]
  have hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) 0 := fun m ↦ by
    rw [hq m, sub_nonneg]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨fun m ↦ ⟨hq m, hnonneg m⟩, isGeneralizedHeisenberg_fockCore hnonneg,
    ghaAnnihilOp_adjoint f 0, ghaAnnihilOp_adjointComp_eq_ghaNumberOp hnonneg, ?_⟩
  change ghaBellPolyOp f 0 2 1 ⟨fockKet 2, fockKet_mem_ghaBellPolyOp_domain f 0 2 1 2⟩ =
    (3 : ℂ) • fockKet 2
  rw [ghaBellPolyOp_fockKet, hiter 2]
  have heval : (∑ l ∈ Finset.range (2 + 1),
      ((genStirlingSecond f 2 l ((2 : ℝ) ^ 2 - 1) : ℝ) : ℂ) * 1 ^ l) =
      ((genBellNumber f 2 3 : ℝ) : ℂ) := by norm_num [genBellNumber_eq_sum]
  rw [heval, genBellNumber_two, quantumOpFunSecond_one]
  change (((3 : ℝ) - (affineCharPerm q2 1).symm 3 + 1 : ℝ) : ℂ) • fockKet 2 = (3 : ℂ) • fockKet 2
  simp [q2]; norm_num

end CoreAndDeductions

end Papers.arxiv_2606_16647
