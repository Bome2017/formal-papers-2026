module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier A. Almonacid, Nilima Nigam, James M.
   Wakeling, "On the dynamical stability of skeletal muscle", arXiv:2601.05275 (v1),
   https://arxiv.org/abs/2601.05275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.ResonantTorus
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2601_05275.LinearizedSystem
public import Papers.arxiv_2601_05275.NeoHookeanStabilization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized Eigenvalue Analysis and Dynamical Characterization of the DLI

Formalizes Appendix A (, *Mathematical characterization of the DLI*) of Almonacid,
Nigam, and Wakeling (`arXiv:2601.05275v1`) and connects the linearized state-space formulation
(`Papers.arxiv_2601_05275.LinearizedSystem`) to the Neo-Hookean stabilization analysis of
Section 3 (`Papers.arxiv_2601_05275.NeoHookeanStabilization`):

- **Exact spectrum of `D₀` (`secondDiffEig`, `tridiagSymmEig_secondDiffMatrix_eq_secondDiffEig`,
  `secondDiffEig_neg`, `strictAnti_secondDiffEig`, `charpoly_secondDiffMatrix`)**: equation `(A.9)`,
  proving `ν_k = -4 sin²(k π / (2 N)) < 0` for `k = 1, ..., N - 1` and factoring the real
  characteristic polynomial of `D₀ = tridiag(1, -2, 1)`.
- **Block characteristic determinant (`det_sub_equilibriumJacobian_eq`,
  `charpoly_equilibriumJacobian_complex`)**: `stability-paper.tex:609`, factoring
  `det(ω I_{2(N-1)} - J(0, 0))` into
  `∏_{k=1}^{N-1} (ω² - ((N - 1)/(l_s^{opt} m)) ∂_λ F(λ_M, 0) ν_k)`.
- **Ascending-limb stability, dip-region instability, and Neo-Hookean stabilization
  (`stableJacobianEig`, `unstableJacobianEig`, `ascendingLimb_spectral_stability`,
  `dipRegion_spectral_instability`, `neoHookean_dip_spectral_stabilization`,
  `benchmarkHillMuscleParams_dip_spectral_stabilization`)**: repaired equations `(A.10)`–`(A.11)`,
  proving purely imaginary distinct eigenvalues when `∂_λ F(λ_M, 0) > 0`, `N - 1` strictly
  positive real eigenvalues when `∂_λ F(λ_M, 0) < 0`, and full Fréchet linearization plus
  purely imaginary distinct spectrum for `stabilizedHillMuscleParams` on the dip region.

## Main declarations

- `Papers.arxiv_2601_05275.secondDiffEig`,
  `Papers.arxiv_2601_05275.tridiagSymmEig_secondDiffMatrix_eq_secondDiffEig`,
  `Papers.arxiv_2601_05275.secondDiffEig_neg`,
  `Papers.arxiv_2601_05275.strictAnti_secondDiffEig`,
  `Papers.arxiv_2601_05275.charpoly_secondDiffMatrix`: eigenvalues `(A.9)` and characteristic
  polynomial of `D₀`.
- `Papers.arxiv_2601_05275.det_sub_equilibriumJacobian_eq`,
  `Papers.arxiv_2601_05275.charpoly_equilibriumJacobian_complex`: block determinant identity
  (`stability-paper.tex:609`) and complex characteristic polynomial factorization of `J(0, 0)`.
- `Papers.arxiv_2601_05275.stableJacobianEig`, `Papers.arxiv_2601_05275.unstableJacobianEig`,
  `Papers.arxiv_2601_05275.ascendingLimb_spectral_stability`,
  `Papers.arxiv_2601_05275.dipRegion_spectral_instability`,
  `Papers.arxiv_2601_05275.neoHookean_dip_spectral_stabilization`,
  `Papers.arxiv_2601_05275.benchmarkHillMuscleParams_dip_spectral_stabilization`: complete
  spectral stability, instability, and Neo-Hookean stabilization characterization.

## Source correspondence

Corresponds to `stability-paper.tex`, Appendix A,
equations `(A.9)`–`(A.11)` (`stability-paper.tex:603–622`), and Section 3 (`Stabilization`).

## Formalization notes

Equations `(A.10)` and `(A.11)` (`stability-paper.tex:615, 620`) omit the square root around
`((N - 1) / (l_s^{opt} m)) |∂_λ F(λ_M, 0)|` when taking square roots in the block determinant
identity (`stability-paper.tex:609`). `stableJacobianEig` and `unstableJacobianEig` include the
exact square root; compiling counterexamples to the un-rooted formulas are provided in
`ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2601_05275

/-! ### 1. Exact Spectrum of `D₀` -/

/-- Closed-form `k`-th eigenvalue `ν_k = -4 sin²(k π / (2 N))` (`k = j + 1 ∈ {1, ..., N - 1}`) of
the second-difference matrix `D₀` (equation `(A.9)`). -/
noncomputable def secondDiffEig (N : ℕ) (j : Fin (N - 1)) : ℝ :=
  -4 * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2

/-- Defining equality for `secondDiffEig`. -/
theorem secondDiffEig_def (N : ℕ) (j : Fin (N - 1)) :
    secondDiffEig N j =
      -4 * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 := by rfl

private lemma sin_mode_pos {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    0 < Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : 0 < ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) := by positivity
  have h2 : ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hj : ((j.1 + 1 : ℕ) : ℝ) < 2 * (N : ℝ) := by
      exact_mod_cast (by omega : j.1 + 1 < 2 * N)
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi h1 h2

/-- Identification of `Matrix.tridiagSymmEig (N - 1) 1 (-2)` with `secondDiffEig N`
(equation `(A.9)`). -/
theorem tridiagSymmEig_secondDiffMatrix_eq_secondDiffEig {N : ℕ} (hN : 2 ≤ N)
    (j : Fin (N - 1)) :
    Matrix.tridiagSymmEig (N - 1) 1 (-2) j = secondDiffEig N j := by
  rw [Matrix.tridiagSymmEig_def, secondDiffEig_def, abs_one, mul_one]
  have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    have h1 : (N - 1) + 1 = N := by omega
    exact_mod_cast h1
  rw [hN_cast]
  let θ : ℝ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))
  have harg : ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) = 2 * θ := by
    dsimp [θ]
    ring
  rw [harg, Real.cos_two_mul, Real.cos_sq']
  dsimp [θ]
  ring

/-- Every eigenvalue `ν_k = -4 sin²(k π / (2 N))` (`1 ≤ k ≤ N - 1`) of `D₀` is strictly negative. -/
theorem secondDiffEig_neg {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    secondDiffEig N j < 0 := by
  rw [secondDiffEig_def]
  have hsq_pos : 0 < Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 :=
    sq_pos_of_pos (sin_mode_pos hN j)
  linarith

/-- The eigenvalues `ν_k = -4 sin²(k π / (2 N))` of `D₀` are strictly decreasing in `k` (hence
all `N - 1` eigenvalues are pairwise distinct). -/
theorem strictAnti_secondDiffEig {N : ℕ} (hN : 2 ≤ N) :
    StrictAnti (secondDiffEig N) := by
  intro j₁ j₂ hj
  rw [← tridiagSymmEig_secondDiffMatrix_eq_secondDiffEig hN j₁,
    ← tridiagSymmEig_secondDiffMatrix_eq_secondDiffEig hN j₂]
  exact Matrix.strictAnti_tridiagSymmEig (N - 1) one_ne_zero (-2) hj

/-- Exact characteristic polynomial of `D₀` over `ℝ` (equation `(A.9)`). -/
theorem charpoly_secondDiffMatrix {N : ℕ} (hN : 2 ≤ N) :
    (secondDiffMatrix (N - 1) ℝ).charpoly =
      ∏ j : Fin (N - 1), (Polynomial.X - Polynomial.C (secondDiffEig N j)) := by
  rw [secondDiffMatrix_def, Matrix.charpoly_tridiagToeplitz_symm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [tridiagSymmEig_secondDiffMatrix_eq_secondDiffEig hN j]

/-! ### 2. Block Determinant Identity and Complex Characteristic Polynomial -/

/-- **Block determinant identity (`stability-paper.tex:609`)**: over any `ℝ`-algebra field `K`,
`det(ω I_{2(N-1)} - J(0, 0)) = det(ω² I_{N-1} - ((N - 1)/(l_s^{opt} m)) ∂_λ F · D₀)`. -/
theorem det_sub_equilibriumJacobian_eq {K : Type*} [Field K] [Algebra ℝ K]
    (p : HillMuscleParams) (stiffness : ℝ) (ω : K) :
    ((ω • (1 : Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
        (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) K)) -
      (equilibriumJacobian p stiffness).map (algebraMap ℝ K)).det =
      ((ω ^ 2 • (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) K)) -
        algebraMap ℝ K (((p.numSegments - 1 : ℕ) : ℝ) /
            (p.optSegmentLength * p.totalMass) * stiffness) •
          (secondDiffMatrix (p.numSegments - 1) ℝ).map (algebraMap ℝ K)).det := by
  let a : K := algebraMap ℝ K (((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass)
  let b : K := algebraMap ℝ K (stiffness / p.optSegmentLength)
  let D : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) K :=
    (secondDiffMatrix (p.numSegments - 1) ℝ).map (algebraMap ℝ K)
  have hmat :
      (ω • (1 : Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
          (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) K)) -
        (equilibriumJacobian p stiffness).map (algebraMap ℝ K) =
      Matrix.fromBlocks
        (ω • (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) K))
        (-(a • (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) K)))
        (-(b • D))
        (ω • (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) K)) := by
    rw [equilibriumJacobian_def]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      by_cases hij : i = j <;>
      simp [Matrix.fromBlocks, a, b, D, hij]
  rw [hmat, PaperLib.Dynamics.det_fromBlocks_smul_one_neg_mul]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, a, b, D]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, mul_neg, ← mul_assoc, ← map_mul, ← sub_eq_add_neg]
  congr 2
  have hab : (((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) * (stiffness / p.optSegmentLength) =
      ((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness := by
    ring
  rw [hab]

/-- Exact complex characteristic polynomial factorization of `J(0, 0)` into quadratic mode
factors `X² - ((N - 1) / (l_s^{opt} m)) ∂_λ F(λ_M, 0) ν_k`. -/
theorem charpoly_equilibriumJacobian_complex (p : HillMuscleParams) (stiffness : ℝ) :
    ((equilibriumJacobian p stiffness).map (algebraMap ℝ ℂ)).charpoly =
      ∏ j : Fin (p.numSegments - 1),
        (Polynomial.X ^ 2 -
          Polynomial.C (((((p.numSegments - 1 : ℕ) : ℝ) /
            (p.optSegmentLength * p.totalMass) * stiffness *
              secondDiffEig p.numSegments j : ℝ) : ℂ))) := by
  let c : ℝ := ((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness
  have hD_map :
      ((c • secondDiffMatrix (p.numSegments - 1) ℝ).map (algebraMap ℝ ℂ)).charpoly =
        ∏ j : Fin (p.numSegments - 1),
          (Polynomial.X - Polynomial.C (((c * secondDiffEig p.numSegments j : ℝ) : ℂ))) := by
    rcases eq_or_ne c 0 with hc0 | hc_ne
    · rw [hc0]
      have hzero : ((0 : ℝ) • secondDiffMatrix (p.numSegments - 1) ℝ).map (algebraMap ℝ ℂ) = 0 := by
        ext i j; simp
      rw [hzero, Matrix.charpoly_zero]
      simp
    · let s : ℂ := algebraMap ℝ ℂ c
      have hs_sq : s ^ 2 = (algebraMap ℝ ℂ c) * (algebraMap ℝ ℂ c) := sq s
      have htri : (c • secondDiffMatrix (p.numSegments - 1) ℝ).map (algebraMap ℝ ℂ) =
          Matrix.tridiagToeplitz (p.numSegments - 1) (algebraMap ℝ ℂ c)
            (algebraMap ℝ ℂ (c * (-2))) (algebraMap ℝ ℂ c) := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, secondDiffMatrix_apply]
        by_cases hij : i = j
        · subst hij; rw [Matrix.tridiagToeplitz_apply_self]; simp
        · by_cases hup : i.1 + 1 = j.1
          · rw [Matrix.tridiagToeplitz_apply_upper _ _ _ hup]; simp [hij, hup]
          · by_cases hlo : j.1 + 1 = i.1
            · rw [Matrix.tridiagToeplitz_apply_lower _ _ _ hlo]; simp [hij, hup, hlo]
            · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by
                have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij; omega
              rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hgt]; simp [hij, hup, hlo]
      rw [htri, Matrix.charpoly_tridiagToeplitz_complex (p.numSegments - 1) _ _ _ s hs_sq]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 2
      have htr := tridiagSymmEig_secondDiffMatrix_eq_secondDiffEig p.two_le_numSegments j
      rw [Matrix.tridiagSymmEig_def, abs_one, mul_one] at htr
      calc algebraMap ℝ ℂ (c * (-2)) +
              2 * s * Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((p.numSegments - 1 : ℕ) : ℝ) + 1))
          = ((c * (-2 + 2 * Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi /
              (((p.numSegments - 1 : ℕ) : ℝ) + 1))) : ℝ) : ℂ) := by
            simp [s]; ring
        _ = ((c * secondDiffEig p.numSegments j : ℝ) : ℂ) := by rw [htr]
  have hsc : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ω : ℂ),
      Matrix.scalar ι ω = ω • (1 : Matrix ι ι ℂ) := by
    intro ι _ _ ω; ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  apply Polynomial.funext
  intro ω
  rw [Matrix.eval_charpoly, hsc _, det_sub_equilibriumJacobian_eq, Polynomial.eval_prod]
  have hdet_eval :
      ((ω ^ 2 • (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℂ)) -
        algebraMap ℝ ℂ c •
          (secondDiffMatrix (p.numSegments - 1) ℝ).map (algebraMap ℝ ℂ)).det =
      ((c • secondDiffMatrix (p.numSegments - 1) ℝ).map
        (algebraMap ℝ ℂ)).charpoly.eval (ω ^ 2) := by
    rw [Matrix.eval_charpoly, hsc _]; congr 1; ext i j; simp [c]
  rw [hdet_eval, hD_map, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [c]

/-! ### 3. Eigenvalue Branches and Stability / Instability Characterization -/

/-- Purely imaginary eigenvalue branch
`ω_k^{±} = ±2 √(((N - 1)/(l_s^{opt} m)) ∂_λ F) sin(k π/(2N)) i`
when `∂_λ F(λ_M, 0) > 0` (repaired equation `(A.10)`). -/
noncomputable def stableJacobianEig (p : HillMuscleParams) (stiffness : ℝ) (sign : Bool)
    (j : Fin (p.numSegments - 1)) : ℂ :=
  (((if sign then (1 : ℝ) else -1) *
    (2 * Real.sqrt (((p.numSegments - 1 : ℕ) : ℝ) /
        (p.optSegmentLength * p.totalMass) * stiffness) *
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)))) : ℝ) : ℂ) * Complex.I

/-- Defining equality for `stableJacobianEig`. -/
theorem stableJacobianEig_def (p : HillMuscleParams) (stiffness : ℝ) (sign : Bool)
    (j : Fin (p.numSegments - 1)) :
    stableJacobianEig p stiffness sign j =
      (((if sign then (1 : ℝ) else -1) *
        (2 * Real.sqrt (((p.numSegments - 1 : ℕ) : ℝ) /
            (p.optSegmentLength * p.totalMass) * stiffness) *
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)))) : ℝ) : ℂ) *
        Complex.I := by rfl

/-- Real eigenvalue branch
`ω_k^{±} = ±2 √(-((N - 1)/(l_s^{opt} m)) ∂_λ F) sin(k π/(2N))`
when `∂_λ F(λ_M, 0) < 0` (repaired equation `(A.11)`). -/
noncomputable def unstableJacobianEig (p : HillMuscleParams) (stiffness : ℝ) (sign : Bool)
    (j : Fin (p.numSegments - 1)) : ℝ :=
  (if sign then 1 else -1) *
    (2 * Real.sqrt (-(((p.numSegments - 1 : ℕ) : ℝ) /
        (p.optSegmentLength * p.totalMass) * stiffness)) *
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ))))

/-- Defining equality for `unstableJacobianEig`. -/
theorem unstableJacobianEig_def (p : HillMuscleParams) (stiffness : ℝ) (sign : Bool)
    (j : Fin (p.numSegments - 1)) :
    unstableJacobianEig p stiffness sign j =
      (if sign then 1 else -1) *
        (2 * Real.sqrt (-(((p.numSegments - 1 : ℕ) : ℝ) /
            (p.optSegmentLength * p.totalMass) * stiffness)) *
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)))) := by rfl

private lemma stableJacobianEig_sq (p : HillMuscleParams) {stiffness : ℝ} (hst : 0 ≤ stiffness)
    (sign : Bool) (j : Fin (p.numSegments - 1)) :
    stableJacobianEig p stiffness sign j ^ 2 =
      ((((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness *
        secondDiffEig p.numSegments j : ℝ) : ℂ) := by
  let α : ℝ := ((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness
  let θ : ℝ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ))
  have hα_nonneg : 0 ≤ α := mul_nonneg (div_nonneg (Nat.cast_nonneg _)
    (le_of_lt (mul_pos p.optSegmentLength_pos p.totalMass_pos))) hst
  have hreal :
      (((if sign then (1 : ℝ) else -1) * (2 * Real.sqrt α * Real.sin θ)) ^ 2) * (-1) =
        α * (-4 * Real.sin θ ^ 2) := by
    have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_nonneg
    cases sign <;> dsimp <;> linear_combination (-4 * Real.sin θ ^ 2) * hsq
  have hcast :
      ((((if sign then (1 : ℝ) else -1) * (2 * Real.sqrt α * Real.sin θ) : ℝ) : ℂ) *
        Complex.I) ^ 2 =
      (((((if sign then (1 : ℝ) else -1) * (2 * Real.sqrt α * Real.sin θ)) ^ 2 *
          (-1) : ℝ)) : ℂ) := by
    rw [mul_pow, ← Complex.ofReal_pow, Complex.I_sq]; push_cast; ring
  rw [stableJacobianEig_def, secondDiffEig_def]
  change ((((if sign then (1 : ℝ) else -1) * (2 * Real.sqrt α * Real.sin θ) : ℝ) : ℂ) *
      Complex.I) ^ 2 = ((α * (-4 * Real.sin θ ^ 2) : ℝ) : ℂ)
  rw [hcast, hreal]

private lemma unstableJacobianEig_sq (p : HillMuscleParams) {stiffness : ℝ} (hst : stiffness ≤ 0)
    (sign : Bool) (j : Fin (p.numSegments - 1)) :
    (unstableJacobianEig p stiffness sign j : ℂ) ^ 2 =
      ((((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness *
        secondDiffEig p.numSegments j : ℝ) : ℂ) := by
  let α : ℝ := ((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness
  let θ : ℝ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ))
  have hα_nonneg : 0 ≤ -α := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (Nat.cast_nonneg _)
      (le_of_lt (mul_pos p.optSegmentLength_pos p.totalMass_pos))) hst)
  have hreal :
      ((if sign then (1 : ℝ) else -1) * (2 * Real.sqrt (-α) * Real.sin θ)) ^ 2 =
        α * (-4 * Real.sin θ ^ 2) := by
    have hsq : Real.sqrt (-α) ^ 2 = -α := Real.sq_sqrt hα_nonneg
    cases sign <;> dsimp <;> linear_combination (4 * Real.sin θ ^ 2) * hsq
  rw [unstableJacobianEig_def, secondDiffEig_def]
  change (((if sign then (1 : ℝ) else -1) * (2 * Real.sqrt (-α) * Real.sin θ) : ℝ) : ℂ) ^ 2 =
    ((α * (-4 * Real.sin θ ^ 2) : ℝ) : ℂ)
  rw [← Complex.ofReal_pow, hreal]

/-- **Ascending-limb / stabilized spectral theorem (repaired equation `(A.10)`)**: when
`∂_λ F(λ_M, 0) > 0`, all `2 (N - 1)` eigenvalues of `J(0, 0)` are pairwise distinct and lie
strictly on the imaginary axis (`Re(ω) = 0`, `Im(ω) ≠ 0`). -/
theorem ascendingLimb_spectral_stability (p : HillMuscleParams) {stiffness : ℝ}
    (hst : 0 < stiffness) :
    ((equilibriumJacobian p stiffness).map (algebraMap ℝ ℂ)).charpoly =
      ∏ s : Bool, ∏ j : Fin (p.numSegments - 1),
        (Polynomial.X - Polynomial.C (stableJacobianEig p stiffness s j)) ∧
    (∀ s : Bool, ∀ j : Fin (p.numSegments - 1),
      (stableJacobianEig p stiffness s j).re = 0 ∧
        (stableJacobianEig p stiffness s j).im ≠ 0) ∧
    Function.Injective (fun pair : Bool × Fin (p.numSegments - 1) ↦
      stableJacobianEig p stiffness pair.1 pair.2) := by
  have hN2 := p.two_le_numSegments
  have hN_pos : 0 < ((p.numSegments - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < p.numSegments - 1)
  have hden_pos : 0 < p.optSegmentLength * p.totalMass :=
    mul_pos p.optSegmentLength_pos p.totalMass_pos
  have hα_pos : 0 < ((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) *
      stiffness :=
    mul_pos (div_pos hN_pos hden_pos) hst
  have hsin_strictMono : StrictMono
      (fun j : Fin (p.numSegments - 1) ↦
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)))) := by
    intro j₁ j₂ hj
    have hNp : (0 : ℝ) < p.numSegments := by exact_mod_cast (by omega : 0 < p.numSegments)
    have hmem : ∀ j : Fin (p.numSegments - 1),
        ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)) ∈
          Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun j ↦ by
      refine ⟨by linarith [Real.pi_pos, show 0 < ((j.1 + 1 : ℕ) : ℝ) * Real.pi /
        (2 * (p.numSegments : ℝ)) by positivity], ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hj' : ((j.1 + 1 : ℕ) : ℝ) ≤ (p.numSegments : ℝ) := by
        exact_mod_cast (by omega : j.1 + 1 ≤ p.numSegments)
      nlinarith [Real.pi_pos]
    have hlt : ((j₁.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)) <
        ((j₂.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)) := by
      gcongr; exact Fin.lt_def.mp hj
    exact Real.strictMonoOn_sin (hmem j₁) (hmem j₂) hlt
  have hre_I : ∀ r : ℝ, ((r : ℂ) * Complex.I).re = 0 := fun r ↦ by simp [Complex.mul_re]
  have him_I : ∀ r : ℝ, ((r : ℂ) * Complex.I).im = r := fun r ↦ by simp [Complex.mul_im]
  have hmag : ∀ j : Fin (p.numSegments - 1),
      0 < 2 * Real.sqrt (((p.numSegments - 1 : ℕ) : ℝ) /
        (p.optSegmentLength * p.totalMass) * stiffness) *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ))) := fun j ↦
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hα_pos)) (sin_mode_pos hN2 j)
  refine ⟨?_, ?_, ?_⟩
  · rw [charpoly_equilibriumJacobian_complex, Fintype.prod_bool, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdiff : (Polynomial.X - Polynomial.C (stableJacobianEig p stiffness true j)) *
        (Polynomial.X - Polynomial.C (stableJacobianEig p stiffness false j)) =
        Polynomial.X ^ 2 - Polynomial.C (stableJacobianEig p stiffness true j ^ 2) := by
      have hneg : stableJacobianEig p stiffness false j =
          -stableJacobianEig p stiffness true j := by simp [stableJacobianEig_def]
      rw [hneg, map_neg, sub_neg_eq_add, Polynomial.C_pow]; ring
    rw [hdiff, stableJacobianEig_sq p (le_of_lt hst) true j]
  · intro s j
    refine ⟨by rw [stableJacobianEig_def]; exact hre_I _, ?_⟩
    rw [stableJacobianEig_def, him_I]
    have hmj := hmag j
    cases s <;> dsimp <;> linarith
  · intro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ heq
    have him := congrArg Complex.im heq
    dsimp only at him
    rw [stableJacobianEig_def, stableJacobianEig_def, him_I, him_I] at him
    have hmj₁ := hmag j₁
    have hmj₂ := hmag j₂
    have hs : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> dsimp at him ⊢ <;> linarith
    subst hs
    have hsin_eq : Real.sin (((j₁.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ))) =
        Real.sin (((j₂.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ))) := by
      have h2s : 2 * Real.sqrt (((p.numSegments - 1 : ℕ) : ℝ) /
          (p.optSegmentLength * p.totalMass) * stiffness) ≠ 0 := by positivity
      cases s₁ <;> dsimp at him <;> exact mul_left_cancel₀ h2s (by linarith)
    exact Prod.ext rfl (hsin_strictMono.injective hsin_eq)

/-- **Dip-region spectral instability theorem (repaired equation `(A.11)`)**: when
`∂_λ F(λ_M, 0) < 0`, all `2 (N - 1)` eigenvalues of `J(0, 0)` are nonzero real numbers and every
spatial mode `k ∈ {1, ..., N - 1}` produces a strictly positive real eigenvalue `ω_k^+ > 0`,
characterizing the descending limb instability (DLI). -/
theorem dipRegion_spectral_instability (p : HillMuscleParams) {stiffness : ℝ}
    (hst : stiffness < 0) :
    ((equilibriumJacobian p stiffness).map (algebraMap ℝ ℂ)).charpoly =
      ∏ s : Bool, ∏ j : Fin (p.numSegments - 1),
        (Polynomial.X - Polynomial.C ((unstableJacobianEig p stiffness s j : ℝ) : ℂ)) ∧
    (∀ j : Fin (p.numSegments - 1), 0 < unstableJacobianEig p stiffness true j) ∧
    (∀ j : Fin (p.numSegments - 1), unstableJacobianEig p stiffness false j < 0) := by
  have hN2 := p.two_le_numSegments
  have hN_pos : 0 < ((p.numSegments - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < p.numSegments - 1)
  have hden_pos : 0 < p.optSegmentLength * p.totalMass :=
    mul_pos p.optSegmentLength_pos p.totalMass_pos
  have hα_pos : 0 < -(((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) *
      stiffness) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos hN_pos hden_pos) hst)
  have hpos : ∀ j : Fin (p.numSegments - 1),
      0 < 2 * Real.sqrt (-(((p.numSegments - 1 : ℕ) : ℝ) /
        (p.optSegmentLength * p.totalMass) * stiffness)) *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ))) := fun j ↦
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hα_pos)) (sin_mode_pos hN2 j)
  refine ⟨?_, ?_, ?_⟩
  · rw [charpoly_equilibriumJacobian_complex, Fintype.prod_bool, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdiff :
        (Polynomial.X - Polynomial.C ((unstableJacobianEig p stiffness true j : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C ((unstableJacobianEig p stiffness false j : ℝ) : ℂ)) =
        Polynomial.X ^ 2 -
          Polynomial.C (((unstableJacobianEig p stiffness true j : ℝ) : ℂ) ^ 2) := by
      have hneg : ((unstableJacobianEig p stiffness false j : ℝ) : ℂ) =
          -((unstableJacobianEig p stiffness true j : ℝ) : ℂ) := by
        simp [unstableJacobianEig_def]
      rw [hneg, map_neg, sub_neg_eq_add, Polynomial.C_pow]; ring
    rw [hdiff, unstableJacobianEig_sq p (le_of_lt hst) true j]
  · intro j; simp only [unstableJacobianEig_def, ↓reduceIte, one_mul]; exact hpos j
  · intro j; simp only [unstableJacobianEig_def, Bool.false_eq_true, ↓reduceIte, neg_mul]
    linarith [hpos j]

/-! ### 4. Neo-Hookean Dip-Region Spectral Stabilization -/

/-- **Combined Section 3 + Appendix A dynamical stabilization theorem**: under tension
(`1 < λ_M`), when the active and passive curves are differentiable at `λ_M` with `F_V(0) = 1`,
`∂_λ F_{Hill}(λ_M, 0) ≥ -S` (`S ≥ 0`), `F'_{NH}(λ_M) ≥ K > 0`, and base-material fraction
`χ_{BM} ∈ (S / (S + K), 1)`, the stabilized system `pStab = stabilizedHillMuscleParams ...` is
Fréchet differentiable at `(0, 0)` with Jacobian `equilibriumJacobian pStab stabStiff`, its
complex characteristic polynomial factors completely into linear factors, and all `2 (N - 1)`
eigenvalues are pairwise distinct and strictly imaginary (`Re(ω) = 0`, `Im(ω) ≠ 0`). -/
theorem neoHookean_dip_spectral_stabilization (p : HillMuscleParams)
    {bulkModulus maxStress nu baseFraction faDeriv fpDeriv dipSlope nhLower : ℝ}
    (hstretch : 1 < p.overallStretch)
    (hFA : HasDerivAt p.forceActive faDeriv p.overallStretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv p.overallStretch)
    (hFV0 : p.forceVelocity 0 = 1)
    (hS : 0 ≤ dipSlope) (hK : 0 < nhLower)
    (hHill : -dipSlope ≤ equilibriumStiffness p faDeriv fpDeriv)
    (hNH : nhLower ≤ neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu
      p.overallStretch)
    (hfrac_lo : dipSlope / (dipSlope + nhLower) < baseFraction)
    (hfrac_hi : baseFraction < 1) :
    let pStab := stabilizedHillMuscleParams p bulkModulus maxStress nu baseFraction
    let stabStiff := stabilizedIsometricStiffness p bulkModulus maxStress nu baseFraction
      (equilibriumStiffness p faDeriv fpDeriv) p.overallStretch
    HasFDerivAt (quasiStaticRhs pStab)
      (Matrix.toLin' (equilibriumJacobian pStab stabStiff)).toContinuousLinearMap 0 ∧
    ((equilibriumJacobian pStab stabStiff).map (algebraMap ℝ ℂ)).charpoly =
      ∏ s : Bool, ∏ j : Fin (pStab.numSegments - 1),
        (Polynomial.X - Polynomial.C (stableJacobianEig pStab stabStiff s j)) ∧
    (∀ s : Bool, ∀ j : Fin (pStab.numSegments - 1),
      (stableJacobianEig pStab stabStiff s j).re = 0 ∧
        (stableJacobianEig pStab stabStiff s j).im ≠ 0) ∧
    Function.Injective (fun pair : Bool × Fin (pStab.numSegments - 1) ↦
      stableJacobianEig pStab stabStiff pair.1 pair.2) := by
  dsimp only
  set pStab := stabilizedHillMuscleParams p bulkModulus maxStress nu baseFraction
  set stabStiff := stabilizedIsometricStiffness p bulkModulus maxStress nu baseFraction
    (equilibriumStiffness p faDeriv fpDeriv) p.overallStretch
  have hFA_stab :
      HasDerivAt pStab.forceActive ((1 - baseFraction) * faDeriv) pStab.overallStretch :=
    hasDerivAt_stabilizedHillMuscleParams_forceActive p bulkModulus maxStress nu baseFraction hFA
  have hFP_stab :
      HasDerivAt pStab.forcePassive
        ((1 - baseFraction) * fpDeriv +
          (baseFraction / p.maxIsometricForce) *
            neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu p.overallStretch)
        pStab.overallStretch :=
    hasDerivAt_stabilizedHillMuscleParams_forcePassive_of_one_lt p bulkModulus maxStress nu
      baseFraction hstretch hFP
  have hfderiv := hasFDerivAt_quasiStaticRhs_zero pStab hFA_stab hFP_stab hFV0
  have hstiff_eq :
      equilibriumStiffness pStab ((1 - baseFraction) * faDeriv)
        ((1 - baseFraction) * fpDeriv +
          (baseFraction / p.maxIsometricForce) *
            neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu p.overallStretch) =
      stabStiff := by
    rw [equilibriumStiffness_def]
    change p.maxIsometricForce *
      (((1 - baseFraction) * faDeriv) +
        ((1 - baseFraction) * fpDeriv +
          (baseFraction / p.maxIsometricForce) *
            neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu p.overallStretch)) =
      stabStiff
    rw [stabilizedHillMuscleParams_stiffness_eq, ← equilibriumStiffness_def]
  rw [hstiff_eq] at hfderiv
  have hpos : 0 < stabStiff :=
    stabilizedIsometricStiffness_pos_of_fraction_gt p hS hK hHill hNH hfrac_lo hfrac_hi
  exact ⟨hfderiv, ascendingLimb_spectral_stability pStab hpos⟩

/-- Concrete physiological witness (`N = 17`, `λ_M = 1.15`, `κ = 10⁶` Pa, `σ₀ = 200` kPa,
`ν = 0.499`, `χ_{BM} = 0.0015`) instantiating `neoHookean_dip_spectral_stabilization` on the
descending-limb dip region. -/
theorem benchmarkHillMuscleParams_dip_spectral_stabilization :
    let p := benchmarkHillMuscleParams
    let faDeriv :=
      -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2)
    let fpDeriv := 0.08 * Real.exp (4 * ((1.15 : ℝ) - 1))
    let pStab := stabilizedHillMuscleParams p 1000000 200000 0.499 0.0015
    let stabStiff := stabilizedIsometricStiffness p 1000000 200000 0.499 0.0015
      (equilibriumStiffness p faDeriv fpDeriv) p.overallStretch
    HasFDerivAt (quasiStaticRhs pStab)
      (Matrix.toLin' (equilibriumJacobian pStab stabStiff)).toContinuousLinearMap 0 ∧
    ((equilibriumJacobian pStab stabStiff).map (algebraMap ℝ ℂ)).charpoly =
      ∏ s : Bool, ∏ j : Fin (pStab.numSegments - 1),
        (Polynomial.X - Polynomial.C (stableJacobianEig pStab stabStiff s j)) ∧
    (∀ s : Bool, ∀ j : Fin (pStab.numSegments - 1),
      (stableJacobianEig pStab stabStiff s j).re = 0 ∧
        (stableJacobianEig pStab stabStiff s j).im ≠ 0) ∧
    Function.Injective (fun pair : Bool × Fin (pStab.numSegments - 1) ↦
      stableJacobianEig pStab stabStiff pair.1 pair.2) := by
  dsimp only
  let p := benchmarkHillMuscleParams
  let faDeriv : ℝ :=
    -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2)
  let fpDeriv : ℝ := 0.08 * Real.exp (4 * ((1.15 : ℝ) - 1))
  let dipSlope : ℝ := (60 / 29 : ℝ) * 525
  let nhLower : ℝ := 525 * (1000000 / 200000) * ((498 : ℝ) * 0.85 / (1.15 : ℝ) ^ 2)
  have hstretch : 1 < p.overallStretch := by change (1 : ℝ) < 1.15; norm_num
  have hHill : -dipSlope ≤ equilibriumStiffness p faDeriv fpDeriv := by
    have hexp_fa_le : Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) ≤ 49 / 58 := by
      have hpos_arg : (58 / 49 : ℝ) ≤ Real.exp ((((1.15 : ℝ) - 1) / 0.35) ^ 2) := by
        linarith [Real.add_one_le_exp ((((1.15 : ℝ) - 1) / 0.35) ^ 2),
          show ((((1.15 : ℝ) - 1) / 0.35) ^ 2) + 1 = (58 / 49 : ℝ) by norm_num]
      have hprod : Real.exp ((((1.15 : ℝ) - 1) / 0.35) ^ 2) *
          Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(((1.15 : ℝ) - 1) / 0.35) ^ 2)]
    have hfa_ge : -(60 / 29 : ℝ) ≤ faDeriv := by
      dsimp [faDeriv]
      rw [show -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) = -(120 / 49 : ℝ) by norm_num]; nlinarith
    have hfp_pos : 0 < fpDeriv := by dsimp [fpDeriv]; positivity
    rw [equilibriumStiffness_def]; change -dipSlope ≤ 525 * (faDeriv + fpDeriv)
    dsimp [dipSlope]; linarith
  have hNH : nhLower ≤ neoHookeanForceDeriv p.maxIsometricForce 1000000 200000 0.499
      p.overallStretch := by
    change nhLower ≤ neoHookeanForceDeriv 525 1000000 200000 0.499 1.15
    rw [neoHookeanForceDeriv_def]
    have hlog_le : Real.log (1.15 : ℝ) ≤ 0.15 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.15)]
    have hnum : (498 : ℝ) * 0.85 ≤ nondimLameMu 0.499 * ((1.15 : ℝ) ^ 2 + 1) +
        nondimLameLambda 0.499 * (1 - Real.log 1.15) := by
      have hμ_pos : 0 < nondimLameMu 0.499 * ((1.15 : ℝ) ^ 2 + 1) :=
        mul_pos nondimLameMu_physiological_pos (by positivity)
      nlinarith [four_hundred_ninety_eight_lt_nondimLameLambda_physiological]
    have hquot := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (1.15 : ℝ) ^ 2)
    dsimp [nhLower]; exact mul_le_mul_of_nonneg_left hquot (by norm_num)
  exact neoHookean_dip_spectral_stabilization p hstretch (hasDerivAt_benchmarkActiveFL 1.15)
    (hasDerivAt_benchmarkPassiveFL 1.15) benchmarkForceVelocity_zero
    (by dsimp [dipSlope]; norm_num) (by dsimp [nhLower]; norm_num) hHill hNH
    (by dsimp [dipSlope, nhLower]; norm_num) (by norm_num)

end Papers.arxiv_2601_05275
