module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntao Wang, Jiwei Jia, Xinliang Liu,
   "Born-Preconditioned Learning for Iterative Neural PDE Solvers", arXiv:2603.18527,
   https://arxiv.org/abs/2603.18527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Born Series Operator Splitting, Shifted-Laplacian Equivalence, and CBS Iteration

This module formalizes Section 2 of Wang, Jia, and Liu,
*Born-Preconditioned Learning for Iterative Neural PDE Solvers* (`arXiv:2603.18527`):

1. **Continuous operator splitting and Green integral operator**:
   the integral Green operator `contGreenOp`, the Helmholtz coefficient perturbation identity
   `(\mathcal{L}_\eta - \mathcal{L})u(x) = (k(x)^2 - k_0^2 - i\eta)u(x)`, and the continuous
   Lippmann–Schwinger equivalence `(I - \mathcal{G}_\eta \mathcal{V}_\eta) u = \mathcal{G}_\eta f`.
2. **Shifted-preconditioned equivalence and spectral motivation**:
   - The key algebraic identity `1 - G_η * V_η = G_η * A = L_η⁻¹ * A`, equivalence between
     the discrete Lippmann–Schwinger system `(1 - G_η * V_η) *ᵥ u = G_η *ᵥ f` and the
     left-preconditioned system `(L_η⁻¹ * A) *ᵥ u = L_η⁻¹ *ᵥ f` (and `A *ᵥ u = f`).
   - Complex spectral localization `spectrum ℂ (1 - G_η * V_η) ⊆ {z : ℂ | ‖z - 1‖ ≤ ρ}`,
     Neumann series convergence `(1 - G_η * V_η)⁻¹ = ∑' j : ℕ, (G_η * V_η) ^ j`, and condition
     number bound `(1 - G_η * V_η).l2CondNumber ≤ (1 + ρ) / (1 - ρ)` when `‖G_η * V_η‖ ≤ ρ < 1`.
3. **CBS as preconditioned Richardson iteration**:
   scalar and diagonal relaxation steps `cbsStep` and `cbsDiagStep`, exact equivalence with
   shifted-Laplacian preconditioned Richardson iteration `Matrix.richardsonStep`, fixed-point
   characterization, and multi-step contraction error bound.
4. **Intended-domain Helmholtz witness**:
   joint satisfiability of the splitting, invertibility, contraction `‖G_η * V_η‖ ≤ ρ < 1`,
   spectral disk inclusion, Neumann series, and condition-number bound on a concrete discrete
   complex damped Helmholtz system.

## Main declarations

- `Papers.arxiv_2603_18527.contGreenOp`, `Papers.arxiv_2603_18527.contHelmholtzSplit`,
  `Papers.arxiv_2603_18527.cont_helmholtz_perturbation_mul`,
  `Papers.arxiv_2603_18527.cont_key_identity`,
  `Papers.arxiv_2603_18527.cont_lippmannSchwinger_iff`.
- `Papers.arxiv_2603_18527.bornSplit_isMatrixSplitting`,
  `Papers.arxiv_2603_18527.key_identity`,
  `Papers.arxiv_2603_18527.lippmannSchwinger_eq_iff_leftPrecond`,
  `Papers.arxiv_2603_18527.lippmannSchwinger_eq_iff_sys`,
  `Papers.arxiv_2603_18527.lippmannSchwinger_toEuclideanLin_eq_iff`,
  `Papers.arxiv_2603_18527.spectrum_one_sub_subset_closedDisk`,
  `Papers.arxiv_2603_18527.neumannSeries_eq_inv`,
  `Papers.arxiv_2603_18527.l2CondNumber_one_sub_le`,
  `Papers.arxiv_2603_18527.equivalence_spectral`.
- `Papers.arxiv_2603_18527.cbsStep`, `Papers.arxiv_2603_18527.cbsDiagStep`,
  `Papers.arxiv_2603_18527.cbsStep_eq_shifted`,
  `Papers.arxiv_2603_18527.cbsStep_eq_richardsonStep`,
  `Papers.arxiv_2603_18527.cbsStep_fixed_iff`,
  `Papers.arxiv_2603_18527.cbsStep_iterate_error_bound`,
  `Papers.arxiv_2603_18527.helmholtz_twoPoint_spectral_witness`.

## Source correspondence

- `main.tex` (`arXiv:2603.18527`),
  Section `\label{sec:born_identity}`:
  - Eq. `\label{eq:G_conv}`, `\label{eq:A_split}`: `contGreenOp`, `contHelmholtzSplit`,
    `cont_helmholtz_perturbation_mul`, `cont_key_identity`, `cont_lippmannSchwinger_iff`.
  - Eq. `\label{eq:LS_discrete}` and Proposition `\label{prop:equivalence_spectral}`:
    `key_identity`, `lippmannSchwinger_eq_iff_leftPrecond`,
    `lippmannSchwinger_eq_iff_sys`, `lippmannSchwinger_toEuclideanLin_eq_iff`,
    `spectrum_one_sub_subset_closedDisk`, `neumannSeries_eq_inv`, `l2CondNumber_one_sub_le`,
    `equivalence_spectral`.
  - Eq. `\label{eq:CBS}`, `\label{eq:CBS_shifted}`: `cbsStep`, `cbsDiagStep`,
    `cbsStep_eq_shifted`, `cbsStep_eq_richardsonStep`, `cbsStep_fixed_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18527

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Continuous Operator Splitting and Green Integral Operator -/

section ContinuousSplitting

open MeasureTheory

/-- Continuous reference Green integral operator
`(\mathcal{G}_\eta q)(x) = \int_\Omega g_\eta(x, y) q(y)\,dy` on a domain `Ω ⊆ ℝ^d`. -/
noncomputable def contGreenOp {d : ℕ} (Ω : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (q : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y in Ω, g x y * q y

/-- Definitional expansion of `contGreenOp`. -/
theorem contGreenOp_def {d : ℕ} (Ω : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (q : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    contGreenOp Ω g q x = ∫ y in Ω, g x y * q y := by rfl

/-- Additivity of the continuous Green integral operator on integrable inputs. -/
theorem contGreenOp_add {d : ℕ} (Ω : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) {q₁ q₂ : (Fin d → ℝ) → ℂ} (x : Fin d → ℝ)
    (h₁ : IntegrableOn (fun y ↦ g x y * q₁ y) Ω)
    (h₂ : IntegrableOn (fun y ↦ g x y * q₂ y) Ω) :
    contGreenOp Ω g (q₁ + q₂) x = contGreenOp Ω g q₁ x + contGreenOp Ω g q₂ x := by
  simp only [contGreenOp_def, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- Complex homogeneity of the continuous Green integral operator. -/
theorem contGreenOp_smul {d : ℕ} (Ω : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (c : ℂ) (q : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    contGreenOp Ω g (c • q) x = c * contGreenOp Ω g q x := by
  simp only [contGreenOp_def, Pi.smul_apply, smul_eq_mul,
    show ∀ y, g x y * (c * q y) = c * (g x y * q y) from fun y ↦ by ring]
  exact integral_const_mul c (fun y ↦ g x y * q y)

/-- Continuous operator perturbation `V_η := L_η - L` as a linear map on a vector space `H`. -/
def contHelmholtzSplit {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L L_η : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  L_η - L

/-- Definitional expansion of `contHelmholtzSplit`. -/
theorem contHelmholtzSplit_def {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L L_η : H →ₗ[ℂ] H) : contHelmholtzSplit L L_η = L_η - L := by rfl

@[simp]
theorem contHelmholtzSplit_apply {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L L_η : H →ₗ[ℂ] H) (u : H) : contHelmholtzSplit L L_η u = L_η u - L u := by rfl

/-- Splitting identity `L = L_η - contHelmholtzSplit L L_η` (`eq:A_split`). -/
theorem eq_sub_contHelmholtzSplit {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L L_η : H →ₗ[ℂ] H) : L = L_η - contHelmholtzSplit L L_η := by
  rw [contHelmholtzSplit_def, sub_sub_cancel]

/-- Coefficient-only Helmholtz split: when `L u = negLap u - k^2 * u` and
`L_η u = negLap u - (k₀^2 + i η) * u`, the perturbation `V_η = L_η - L` acts pointwise as
multiplication by `k(x)^2 - k₀^2 - i η`. -/
theorem cont_helmholtz_perturbation_mul {X : Type*} (negLap : (X → ℂ) → (X → ℂ))
    (k : X → ℝ) (k₀ η : ℝ) (u : X → ℂ) (x : X) :
    (negLap u x - ((k₀ : ℂ) ^ 2 + Complex.I * (η : ℂ)) * u x) -
        (negLap u x - ((k x : ℂ) ^ 2) * u x) =
      ((k x : ℂ) ^ 2 - (k₀ : ℂ) ^ 2 - Complex.I * (η : ℂ)) * u x := by
  ring

/-- **Continuous key operator identity**: if `L = L_η - V_η` and `G_η ∘ L_η = id`, then
`id - G_η ∘ V_η = G_η ∘ L`. -/
theorem cont_key_identity {H : Type*} [AddCommGroup H] [Module ℂ H]
    {L L_η V_η G_η : H →ₗ[ℂ] H} (hsplit : L = L_η - V_η) (hinv : G_η.comp L_η = LinearMap.id) :
    LinearMap.id - G_η.comp V_η = G_η.comp L := by
  ext u
  have h1 : G_η (L_η u) = u := LinearMap.congr_fun hinv u
  have h2 : L u = L_η u - V_η u := LinearMap.congr_fun hsplit u
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, h2, map_sub, h1]

/-- **Continuous Lippmann–Schwinger equivalence**: under `L = L_η - V_η` and `G_η ∘ L_η = id`,
`(id - G_η ∘ V_η) u = G_η f ↔ G_η (L u) = G_η f`, and when `G_η` is injective this is
equivalent to `L u = f`. -/
theorem cont_lippmannSchwinger_iff {H : Type*} [AddCommGroup H] [Module ℂ H]
    {L L_η V_η G_η : H →ₗ[ℂ] H} (hsplit : L = L_η - V_η) (hinv : G_η.comp L_η = LinearMap.id)
    (u f : H) :
    (((LinearMap.id : H →ₗ[ℂ] H) - G_η.comp V_η) u = G_η f ↔ G_η (L u) = G_η f) ∧
      (Function.Injective G_η →
        (((LinearMap.id : H →ₗ[ℂ] H) - G_η.comp V_η) u = G_η f ↔ L u = f)) := by
  have hid := LinearMap.congr_fun (cont_key_identity hsplit hinv) u
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] at hid ⊢
  refine ⟨by rw [hid], fun hinj ↦ ?_⟩
  rw [hid]
  exact hinj.eq_iff

end ContinuousSplitting

/-! ### 2. Algebraic Key Identity and Lippmann–Schwinger Equivalence -/

section AlgebraicBornSplitting

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A Born operator split `A = L_η - V_η` with `IsUnit L_η` is a matrix splitting in the sense
of `Matrix.IsMatrixSplitting`. -/
theorem bornSplit_isMatrixSplitting {A L_η V_η : Matrix ι ι R}
    (hL : IsUnit L_η) (hsplit : A = L_η - V_η) : A.IsMatrixSplitting L_η V_η :=
  Matrix.isMatrixSplitting_iff.mpr ⟨hL, hsplit⟩

/-- **Key identity (`eq:key_identity`)**: if `A = L_η - V_η` and `L_η` is invertible
(`G_η := L_η⁻¹`), then `1 - G_η * V_η = G_η * A` and `G_η * A = L_η⁻¹ * A`. -/
theorem key_identity {A L_η V_η : Matrix ι ι R} (hL : IsUnit L_η) (hsplit : A = L_η - V_η) :
    let G_η : Matrix ι ι R := L_η⁻¹
    1 - G_η * V_η = G_η * A ∧ G_η * A = L_η⁻¹ * A := by
  dsimp only
  have hG : L_η⁻¹ * L_η = 1 := Matrix.nonsing_inv_mul L_η (L_η.isUnit_iff_isUnit_det.mp hL)
  refine ⟨?_, rfl⟩
  calc 1 - L_η⁻¹ * V_η = L_η⁻¹ * L_η - L_η⁻¹ * V_η := by rw [hG]
    _ = L_η⁻¹ * (L_η - V_η) := (Matrix.mul_sub L_η⁻¹ L_η V_η).symm
    _ = L_η⁻¹ * A := by rw [← hsplit]

/-- **Left-preconditioned equivalence (`eq:LS_discrete`)**: under `A = L_η - V_η` and
`IsUnit L_η`, the Lippmann–Schwinger equation `(1 - G_η * V_η) *ᵥ u = G_η *ᵥ f` is algebraically
identical to the left-preconditioned equation `(L_η⁻¹ * A) *ᵥ u = L_η⁻¹ *ᵥ f`. -/
theorem lippmannSchwinger_eq_iff_leftPrecond {A L_η V_η : Matrix ι ι R}
    (hL : IsUnit L_η) (hsplit : A = L_η - V_η) (u f : ι → R) :
    (1 - L_η⁻¹ * V_η) *ᵥ u = L_η⁻¹ *ᵥ f ↔ (L_η⁻¹ * A) *ᵥ u = L_η⁻¹ *ᵥ f := by
  rw [(key_identity hL hsplit).1]

/-- **System solution equivalence**: under `A = L_η - V_η` and `IsUnit L_η`, solving the
Lippmann–Schwinger system `(1 - L_η⁻¹ * V_η) *ᵥ u = L_η⁻¹ *ᵥ f` is equivalent to solving
`A *ᵥ u = f`. -/
theorem lippmannSchwinger_eq_iff_sys {A L_η V_η : Matrix ι ι R}
    (hL : IsUnit L_η) (hsplit : A = L_η - V_η) (u f : ι → R) :
    (1 - L_η⁻¹ * V_η) *ᵥ u = L_η⁻¹ *ᵥ f ↔ A *ᵥ u = f := by
  rw [lippmannSchwinger_eq_iff_leftPrecond hL hsplit, Matrix.leftPrecond_mulVec_eq_iff hL f u]

/-- Euclidean-space version of the Lippmann–Schwinger equivalence (`toEuclideanLin`). -/
theorem lippmannSchwinger_toEuclideanLin_eq_iff {𝕜 : Type*} [RCLike 𝕜]
    {A L_η V_η : Matrix ι ι 𝕜} (hL : IsUnit L_η) (hsplit : A = L_η - V_η)
    (u f : EuclideanSpace 𝕜 ι) :
    (1 - L_η⁻¹ * V_η).toEuclideanLin u = L_η⁻¹.toEuclideanLin f ↔ A.toEuclideanLin u = f := by
  rw [(key_identity hL hsplit).1, Matrix.leftPrecond_toEuclideanLin_eq_iff hL f u]

end AlgebraicBornSplitting

/-! ### 3. Spectral Disk, Neumann Series, and Condition Bound (`prop:equivalence_spectral`) -/

section SpectralAndNeumann

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectrum_matrix_eq_toEuclideanCLM {𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) :
    spectrum 𝕜 M = spectrum 𝕜 (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M) :=
  (AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).toAlgEquiv M).symm

/-- **Spectral disk localization (`eq:disk_bound`)**: if `‖G_η * V_η‖ ≤ ρ` under the Euclidean
operator norm, then the complex spectrum of `1 - G_η * V_η` lies inside the closed disk
`{z : ℂ | ‖z - 1‖ ≤ ρ}`. -/
theorem spectrum_one_sub_subset_closedDisk {G_η V_η : Matrix ι ι ℂ} {ρ : ℝ}
    (hnorm : ‖G_η * V_η‖ ≤ ρ) :
    spectrum ℂ (1 - G_η * V_η) ⊆ {z : ℂ | ‖z - 1‖ ≤ ρ} := by
  intro z hz
  change ‖z - 1‖ ≤ ρ
  set B : Matrix ι ι ℂ := G_η * V_η
  have hspecB : (1 - z) ∈ spectrum ℂ B := by
    rw [spectrum.mem_iff] at hz ⊢
    intro hu
    apply hz
    have heq : algebraMap ℂ (Matrix ι ι ℂ) z - (1 - B) =
        -(algebraMap ℂ (Matrix ι ι ℂ) (1 - z) - B) := by
      simp only [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
      abel
    rw [heq]
    exact hu.neg
  rw [spectrum_matrix_eq_toEuclideanCLM B] at hspecB
  have hle : ‖1 - z‖ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖ *
      ‖(1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)‖ :=
    spectrum.norm_le_norm_mul_of_mem hspecB
  have h1le : ‖(1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)‖ ≤ 1 := by
    simpa only [← Matrix.l2_opNorm_toEuclideanCLM, map_one] using
      (Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ))
  have hnormB : ‖1 - z‖ ≤ ‖B‖ := by
    calc ‖1 - z‖ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖ *
          ‖(1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)‖ := hle
      _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖ * 1 :=
          mul_le_mul_of_nonneg_left h1le (norm_nonneg _)
      _ = ‖B‖ := by rw [mul_one, Matrix.l2_opNorm_toEuclideanCLM]
  rw [show z - 1 = -(1 - z) by ring, norm_neg]
  exact hnormB.trans hnorm

/-- **Eigenvalue disk localization**: every eigenvalue `μ : ℂ` of `1 - G_η * V_η` satisfies
`‖μ - 1‖ ≤ ρ` when `‖G_η * V_η‖ ≤ ρ`. -/
theorem norm_sub_one_le_of_mulVec_eq_smul {G_η V_η : Matrix ι ι ℂ} {ρ : ℝ}
    (hnorm : ‖G_η * V_η‖ ≤ ρ) {x : ι → ℂ} (hx : x ≠ 0) {μ : ℂ}
    (hμ : (1 - G_η * V_η) *ᵥ x = μ • x) : ‖μ - 1‖ ≤ ρ := by
  have hmem : μ ∈ spectrum ℂ (1 - G_η * V_η) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have hker : (μ • (1 : Matrix ι ι ℂ) - (1 - G_η * V_η)) *ᵥ x = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hμ, sub_self]
    exact hx (Matrix.mulVec_injective_iff_isUnit.mpr hu (hker.trans (Matrix.mulVec_zero _).symm))
  exact spectrum_one_sub_subset_closedDisk hnorm hmem

/-- **Neumann series identity (`eq:neumann_bound`)**: over `[RCLike 𝕜]`, if `‖G_η * V_η‖ ≤ ρ < 1`,
then `1 - G_η * V_η` is invertible, the geometric matrix series `∑' j, (G_η * V_η) ^ j` is
summable, and `(1 - G_η * V_η)⁻¹ = ∑' j : ℕ, (G_η * V_η) ^ j`. -/
theorem neumannSeries_eq_inv {𝕜 : Type*} [RCLike 𝕜] {G_η V_η : Matrix ι ι 𝕜} {ρ : ℝ}
    (hnorm : ‖G_η * V_η‖ ≤ ρ) (hρ : ρ < 1) :
    IsUnit (1 - G_η * V_η) ∧ Summable (fun j : ℕ ↦ (G_η * V_η) ^ j) ∧
      (1 - G_η * V_η)⁻¹ = ∑' j : ℕ, (G_η * V_η) ^ j := by
  set B : Matrix ι ι 𝕜 := G_η * V_η
  have hB_lt : ‖B‖ < 1 := hnorm.trans_lt hρ
  exact ⟨isUnit_one_sub_of_norm_lt_one hB_lt, summable_geometric_of_norm_lt_one hB_lt,
    Matrix.inv_eq_right_inv (mul_neg_geom_series B hB_lt)⟩

/-- **Condition number bound (`eq:kappa_bound`)**: if `‖G_η * V_η‖ ≤ ρ < 1`, then
`‖1 - G_η * V_η‖ ≤ 1 + ρ`, `‖(1 - G_η * V_η)⁻¹‖ ≤ (1 - ρ)⁻¹`, and
`(1 - G_η * V_η).l2CondNumber ≤ (1 + ρ) / (1 - ρ)`. -/
theorem l2CondNumber_one_sub_le {𝕜 : Type*} [RCLike 𝕜] {G_η V_η : Matrix ι ι 𝕜} {ρ : ℝ}
    (hnorm : ‖G_η * V_η‖ ≤ ρ) (hρ : ρ < 1) :
    ‖1 - G_η * V_η‖ ≤ 1 + ρ ∧ ‖(1 - G_η * V_η)⁻¹‖ ≤ (1 - ρ)⁻¹ ∧
      (1 - G_η * V_η).l2CondNumber ≤ (1 + ρ) / (1 - ρ) := by
  set B : Matrix ι ι 𝕜 := G_η * V_η
  have hρ_nonneg : 0 ≤ ρ := (norm_nonneg B).trans hnorm
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ
  have hnorm_sub : ‖1 - B‖ ≤ 1 + ρ := by
    calc ‖1 - B‖ ≤ ‖(1 : Matrix ι ι 𝕜)‖ + ‖B‖ := norm_sub_le 1 B
      _ ≤ 1 + ρ := add_le_add (Matrix.l2_opNorm_one_le) hnorm
  obtain ⟨_, hsumB, hinv_tsum⟩ := neumannSeries_eq_inv hnorm hρ
  have hpow_le : ∀ j : ℕ, ‖B ^ j‖ ≤ ρ ^ j := fun j ↦ by
    cases j with
    | zero => simpa using (Matrix.l2_opNorm_one_le (n := ι) (𝕜 := 𝕜))
    | succ j =>
      calc ‖B ^ (j + 1)‖ ≤ ‖B‖ ^ (j + 1) := norm_pow_le' B j.succ_pos
        _ ≤ ρ ^ (j + 1) := pow_le_pow_left₀ (norm_nonneg B) hnorm (j + 1)
  have hgeom : Summable (fun j : ℕ ↦ ρ ^ j) := summable_geometric_of_lt_one hρ_nonneg hρ
  have hnorm_sum : Summable (fun j : ℕ ↦ ‖B ^ j‖) :=
    hgeom.of_nonneg_of_le (fun j ↦ norm_nonneg _) hpow_le
  have hnorm_inv : ‖(1 - B)⁻¹‖ ≤ (1 - ρ)⁻¹ := by
    rw [hinv_tsum]
    calc ‖∑' j : ℕ, B ^ j‖ ≤ ∑' j : ℕ, ‖B ^ j‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' j : ℕ, ρ ^ j := hnorm_sum.tsum_le_tsum hpow_le hgeom
      _ = (1 - ρ)⁻¹ := tsum_geometric_of_lt_one hρ_nonneg hρ
  have hcond : (1 - B).l2CondNumber ≤ (1 + ρ) / (1 - ρ) := by
    rw [Matrix.l2CondNumber_def, div_eq_mul_inv]
    exact mul_le_mul hnorm_sub hnorm_inv (norm_nonneg _) (by positivity)
  exact ⟨hnorm_sub, hnorm_inv, hcond⟩

/-- **Complete Proposition `prop:equivalence_spectral`**: combines the key identity,
Lippmann–Schwinger left-preconditioned equivalence, complex spectral disk bound, Neumann series
expansion, and condition-number bound under `A = L_η - V_η`, `IsUnit L_η`, and
`‖G_η * V_η‖ ≤ ρ < 1`. -/
theorem equivalence_spectral {A L_η V_η : Matrix ι ι ℂ} (hL : IsUnit L_η)
    (hsplit : A = L_η - V_η) {ρ : ℝ} (hnorm : ‖L_η⁻¹ * V_η‖ ≤ ρ) (hρ : ρ < 1) :
    let G_η : Matrix ι ι ℂ := L_η⁻¹
    (1 - G_η * V_η = G_η * A ∧ G_η * A = L_η⁻¹ * A) ∧
    (∀ u f : ι → ℂ, (1 - G_η * V_η) *ᵥ u = G_η *ᵥ f ↔ (L_η⁻¹ * A) *ᵥ u = L_η⁻¹ *ᵥ f) ∧
    spectrum ℂ (1 - G_η * V_η) ⊆ {z : ℂ | ‖z - 1‖ ≤ ρ} ∧
    (IsUnit (1 - G_η * V_η) ∧ Summable (fun j : ℕ ↦ (G_η * V_η) ^ j) ∧
      (1 - G_η * V_η)⁻¹ = ∑' j : ℕ, (G_η * V_η) ^ j) ∧
    (1 - G_η * V_η).l2CondNumber ≤ (1 + ρ) / (1 - ρ) :=
  ⟨key_identity hL hsplit, fun u f ↦ lippmannSchwinger_eq_iff_leftPrecond hL hsplit u f,
    spectrum_one_sub_subset_closedDisk hnorm, neumannSeries_eq_inv hnorm hρ,
    (l2CondNumber_one_sub_le hnorm hρ).2.2⟩

end SpectralAndNeumann

/-! ### 4. CBS as Preconditioned Richardson Iteration -/

section CBSStepDef

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Scalar-relaxed Convergent Born Series (CBS) fixed-point step (`eq:CBS`):
`u + γ • (G_η *ᵥ (V_η *ᵥ u + f) - u)`. -/
def cbsStep (G_η V_η : Matrix ι ι R) (γ : R) (f u : ι → R) : ι → R :=
  u + γ • (G_η *ᵥ (V_η *ᵥ u + f) - u)

/-- Definitional expansion of `cbsStep`. -/
theorem cbsStep_def (G_η V_η : Matrix ι ι R) (γ : R) (f u : ι → R) :
    cbsStep G_η V_η γ f u = u + γ • (G_η *ᵥ (V_η *ᵥ u + f) - u) := by rfl

end CBSStepDef

section CBSIteration

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Diagonal-relaxed CBS fixed-point step for entrywise relaxation weights `γ : ι → R`. -/
def cbsDiagStep (G_η V_η : Matrix ι ι R) (γ f u : ι → R) : ι → R :=
  u + Matrix.diagonal γ *ᵥ (G_η *ᵥ (V_η *ᵥ u + f) - u)

/-- Definitional expansion of `cbsDiagStep`. -/
theorem cbsDiagStep_def (G_η V_η : Matrix ι ι R) (γ f u : ι → R) :
    cbsDiagStep G_η V_η γ f u = u + Matrix.diagonal γ *ᵥ (G_η *ᵥ (V_η *ᵥ u + f) - u) := by rfl

/-- **CBS shifted-Laplacian identity (`eq:CBS_shifted`)**: under `A = L_η - V_η` and `IsUnit L_η`
with `G_η := L_η⁻¹`, the integral CBS update equals `u + γ • (G_η *ᵥ (f - A *ᵥ u))`. -/
theorem cbsStep_eq_shifted {A L_η V_η : Matrix ι ι R} (hL : IsUnit L_η)
    (hsplit : A = L_η - V_η) (γ : R) (f u : ι → R) :
    cbsStep L_η⁻¹ V_η γ f u = u + γ • (L_η⁻¹ *ᵥ (f - A *ᵥ u)) := by
  rw [cbsStep_def]
  have hkey := (key_identity hL hsplit).1
  have hres : L_η⁻¹ *ᵥ (V_η *ᵥ u + f) - u = L_η⁻¹ *ᵥ (f - A *ᵥ u) := by
    calc L_η⁻¹ *ᵥ (V_η *ᵥ u + f) - u
        = L_η⁻¹ *ᵥ f - (1 - L_η⁻¹ * V_η) *ᵥ u := by
            rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
            abel
      _ = L_η⁻¹ *ᵥ f - (L_η⁻¹ * A) *ᵥ u := by rw [hkey]
      _ = L_η⁻¹ *ᵥ (f - A *ᵥ u) := by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hres]

/-- Diagonal-relaxation counterpart of `cbsStep_eq_shifted`. -/
theorem cbsDiagStep_eq_shifted {A L_η V_η : Matrix ι ι R} (hL : IsUnit L_η)
    (hsplit : A = L_η - V_η) (γ f u : ι → R) :
    cbsDiagStep L_η⁻¹ V_η γ f u = u + Matrix.diagonal γ *ᵥ (L_η⁻¹ *ᵥ (f - A *ᵥ u)) := by
  rw [cbsDiagStep_def]
  have hkey := (key_identity hL hsplit).1
  have hres : L_η⁻¹ *ᵥ (V_η *ᵥ u + f) - u = L_η⁻¹ *ᵥ (f - A *ᵥ u) := by
    calc L_η⁻¹ *ᵥ (V_η *ᵥ u + f) - u
        = L_η⁻¹ *ᵥ f - (1 - L_η⁻¹ * V_η) *ᵥ u := by
            rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
            abel
      _ = L_η⁻¹ *ᵥ f - (L_η⁻¹ * A) *ᵥ u := by rw [hkey]
      _ = L_η⁻¹ *ᵥ (f - A *ᵥ u) := by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hres]

/-- **Bridge to `Matrix.richardsonStep`**: CBS equals Richardson iteration on the
left-preconditioned system `(L_η⁻¹ * A) *ᵥ u = L_η⁻¹ *ᵥ f`. -/
theorem cbsStep_eq_richardsonStep {A L_η V_η : Matrix ι ι R} (hL : IsUnit L_η)
    (hsplit : A = L_η - V_η) (γ : R) (f u : ι → R) :
    cbsStep L_η⁻¹ V_η γ f u = (L_η⁻¹ * A).richardsonStep γ (L_η⁻¹ *ᵥ f) u := by
  rw [cbsStep_eq_shifted hL hsplit, Matrix.richardsonStep_def, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]

/-- **Fixed-point characterization of CBS**: over a field `K`, for `γ ≠ 0` and `IsUnit L_η`,
`u` is a fixed point of `cbsStep L_η⁻¹ V_η γ f` iff `A *ᵥ u = f`. -/
theorem cbsStep_fixed_iff {K : Type*} [Field K] {A L_η V_η : Matrix ι ι K}
    (hL : IsUnit L_η) (hsplit : A = L_η - V_η) {γ : K} (hγ : γ ≠ 0) (f u : ι → K) :
    cbsStep L_η⁻¹ V_η γ f u = u ↔ A *ᵥ u = f := by
  rw [cbsStep_eq_shifted hL hsplit]
  constructor
  · intro h
    have h0 : γ • (L_η⁻¹ *ᵥ (f - A *ᵥ u)) = 0 := add_eq_left.mp h
    have hL0 : L_η⁻¹ *ᵥ (f - A *ᵥ u) = 0 := (smul_eq_zero.mp h0).resolve_left hγ
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hL)
    have hsub0 : f - A *ᵥ u = 0 := hinj (hL0.trans (Matrix.mulVec_zero _).symm)
    exact (sub_eq_zero.mp hsub0).symm
  · intro hu
    rw [hu, sub_self, Matrix.mulVec_zero, smul_zero, add_zero]

/-- **Multi-step CBS error contraction**: over `[RCLike 𝕜]`, if `A = L_η - V_η`, `IsUnit L_η`, and
`A *ᵥ u_star = f`, then after `m` CBS steps with scalar relaxation `γ`,
`‖WithLp.toLp 2 ((cbsStep L_η⁻¹ V_η γ f)^[m] u₀ - u_star)‖ ≤`
`‖1 - γ • (1 - L_η⁻¹ * V_η)‖ ^ m * ‖WithLp.toLp 2 (u₀ - u_star)‖`. -/
theorem cbsStep_iterate_error_bound {𝕜 : Type*} [RCLike 𝕜] {A L_η V_η : Matrix ι ι 𝕜}
    (hL : IsUnit L_η) (hsplit : A = L_η - V_η) (γ : 𝕜) {f u_star : ι → 𝕜}
    (hsol : A *ᵥ u_star = f) (u₀ : ι → 𝕜) (m : ℕ) :
    ‖WithLp.toLp 2 ((cbsStep L_η⁻¹ V_η γ f)^[m] u₀ - u_star)‖ ≤
      ‖1 - γ • (1 - L_η⁻¹ * V_η)‖ ^ m * ‖WithLp.toLp 2 (u₀ - u_star)‖ := by
  set M : Matrix ι ι 𝕜 := 1 - γ • (1 - L_η⁻¹ * V_η)
  have hstep : ∀ u : ι → 𝕜, cbsStep L_η⁻¹ V_η γ f u - u_star = M *ᵥ (u - u_star) := fun u ↦ by
    rw [cbsStep_eq_shifted hL hsplit, ← hsol, ← Matrix.mulVec_sub, ← neg_sub u u_star,
      Matrix.mulVec_neg, Matrix.mulVec_neg, smul_neg, Matrix.mulVec_mulVec,
      ← (key_identity hL hsplit).1]
    simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    abel
  have hpow : ∀ k : ℕ, (cbsStep L_η⁻¹ V_η γ f)^[k] u₀ - u_star = M ^ k *ᵥ (u₀ - u_star) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']
  rw [hpow m]
  calc ‖WithLp.toLp 2 (M ^ m *ᵥ (u₀ - u_star))‖
      ≤ ‖M ^ m‖ * ‖WithLp.toLp 2 (u₀ - u_star)‖ := by
          simpa using (M ^ m).l2_opNorm_mulVec (WithLp.toLp 2 (u₀ - u_star))
    _ ≤ ‖M‖ ^ m * ‖WithLp.toLp 2 (u₀ - u_star)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          cases m with
          | zero => simpa using (Matrix.l2_opNorm_one_le (n := ι) (𝕜 := 𝕜))
          | succ m => exact norm_pow_le' M m.succ_pos

end CBSIteration

/-! ### 5. Intended-Domain Discrete Helmholtz Non-Vacuity Witness -/

section HelmholtzWitness

/-- **Concrete discrete damped Helmholtz witness**: for `L_η = diagonal ![2i, 2i]`, perturbation
`V_η = diagonal ![1, -1]`, and `A = L_η - V_η` on `Fin 2`, every hypothesis of
`equivalence_spectral` holds jointly with explicit contraction factor `ρ = 1 / 2 < 1`,
spectral disk inclusion `{z | ‖z - 1‖ ≤ 1 / 2}`, Neumann series inverse, and
`(1 - G_η * V_η).l2CondNumber ≤ 3`. -/
theorem helmholtz_twoPoint_spectral_witness :
    let L_η : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2 * Complex.I, 2 * Complex.I]
    let V_η : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    let A : Matrix (Fin 2) (Fin 2) ℂ := L_η - V_η
    let G_η : Matrix (Fin 2) (Fin 2) ℂ := L_η⁻¹
    IsUnit L_η ∧ A = L_η - V_η ∧ ‖G_η * V_η‖ ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      (1 - G_η * V_η = G_η * A) ∧
      spectrum ℂ (1 - G_η * V_η) ⊆ {z : ℂ | ‖z - 1‖ ≤ (1 / 2 : ℝ)} ∧
      (1 - G_η * V_η)⁻¹ = ∑' j : ℕ, (G_η * V_η) ^ j ∧
      (1 - G_η * V_η).l2CondNumber ≤ 3 := by
  dsimp only
  set L_η : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2 * Complex.I, 2 * Complex.I]
  set V_η : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  let L_inv_diag : Fin 2 → ℂ := ![(2 * Complex.I)⁻¹, (2 * Complex.I)⁻¹]
  have hL_mul : L_η * Matrix.diagonal L_inv_diag = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : Fin 2 ↦ (![2 * Complex.I, 2 * Complex.I] : Fin 2 → ℂ) i *
        L_inv_diag i) = 1 := by
      ext i
      fin_cases i <;>
        exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [hdiag]
    exact Matrix.diagonal_one
  have hL_unit : IsUnit L_η := isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal L_inv_diag, hL_mul⟩
  have hL_inv : L_η⁻¹ = Matrix.diagonal L_inv_diag := Matrix.inv_eq_right_inv hL_mul
  have hGV_norm : ‖L_η⁻¹ * V_η‖ ≤ (1 / 2 : ℝ) := by
    rw [hL_inv, Matrix.diagonal_mul_diagonal, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg]
    · intro i
      fin_cases i <;> simp [L_inv_diag, Complex.norm_I]
    · norm_num
  have hspec := equivalence_spectral hL_unit rfl hGV_norm (by norm_num)
  refine ⟨hL_unit, rfl, hGV_norm, by norm_num, hspec.1.1, hspec.2.2.1, hspec.2.2.2.1.2.2, ?_⟩
  have h3 : (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 := by norm_num
  exact hspec.2.2.2.2.trans_eq h3

end HelmholtzWitness

end Papers.arxiv_2603_18527
