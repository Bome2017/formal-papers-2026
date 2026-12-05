module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmad F. Taha, Mohamad H. Kazma, and
Abdallah A. Albustami, "Revisiting The PBH Test: Fast Uncontrollability Certificates via Krylov
Methods", arXiv:2606.15181 (v1), https://arxiv.org/abs/2606.15181v1. Original paper copyright (c)
2026 Ahmad F. Taha, Mohamad H. Kazma, and Abdallah A. Albustami, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2606_15181.InfeasibilityCertificates

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Shifted Inverse Iteration Certificates, Gershgorin Localization, and Routing Benchmarks

This module formalizes the matrix-free certificate implementation, Algorithm 1 certificate-search
and forensic shift-scan procedures, Rayleigh and Hermitian Rayleigh quotients, Gershgorin shift
localization, linear-rate convergence of shifted inverse iteration, and the block-partitioned
traffic-routing benchmark (together with a concrete four-state intended-domain witness) from
Section III, Remarks 1–2, and Section V of Taha, Kazma, and Albustami, *Revisiting The PBH Test:
Fast Uncontrollability Certificates via Krylov Methods* (`arXiv:2606.15181v1`).

## Main declarations

- **Matrix-free eigenvector proxy and quantitative residual perturbation bound**:
  `Matrix.transpose_pow_mulVec_of_eigenvector`, `Matrix.transpose_pow_mulVec_sub_pow_smul`,
  `Matrix.transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff_of_eigenvector`,
  `Matrix.norm_block_controllability_le_of_approx_eigenvector`.
- **Rayleigh quotients, Algorithm 1 shift scans, one-sided soundness, and inconclusiveness**:
  `Matrix.rayleighQuotient`, `Matrix.rayleighQuotient_of_eigenvector`,
  `Matrix.hermitianRayleighQuotient`, `Matrix.hermitianRayleighQuotient_of_eigenvector`,
  `Matrix.hermitianRayleighQuotient_map_ofReal`, `Matrix.IsAlg1AcceptedCert`,
  `Matrix.certifyShiftScan`, `Matrix.forensicShiftScan`, `Matrix.length_forensicShiftScan_le`,
  `Matrix.certifyShiftScan_eq_head?_forensicShiftScan`, `Matrix.certifyShiftScan_sound_zero`,
  `Matrix.isInfeasibilityCertificate_of_isAlg1AcceptedCert_zero`,
  `Matrix.forensicShiftScan_sound_zero`, `Matrix.exists_infeasible_with_certifyShiftScan_eq_none`.
- **Gershgorin shift localization and linear-rate convergence of shifted inverse iteration**:
  `Matrix.eigenvalue_mem_gershgorin_discs`, `Matrix.eigenvalue_mem_gershgorin_col_discs`,
  `Matrix.shiftedInverseStep`, `Matrix.isUnit_transpose_sub_smul_of_eigenbasis`,
  `Matrix.shiftedInverseStep_eigenvector`, `Matrix.tendsto_shiftedInverseIter_linear_rate`.
- **Block-partitioned traffic-routing benchmark and four-state witness**:
  `Matrix.dampedRoutingMatrix`, `Matrix.mem_rowStochastic_convex_one`, `Matrix.partitionedSystemA`,
  `Matrix.norm_eigenvalue_dampedRoutingMatrix_le`, `Matrix.partitionedSystemB`,
  `Matrix.transpose_horizonControllabilityMatrix_partitionedSystem_inl_zero`,
  `Matrix.isInfeasibilityCertificate_partitionedSystem`, `Matrix.benchmarkRoutingP`,
  `Matrix.isPBHUncontrollableVec_partitionedSystem_inr`, `Matrix.benchmarkCtrlA`,
  `Matrix.benchmarkCtrlB`, `Matrix.benchmarkUncA`, `Matrix.benchmarkDeltaX`,
  `Matrix.routingBenchmarkWitness_properties`.

## Source correspondence

- `\label{alg:inviter}`, `\label{alg:cert}`: `Matrix.transpose_pow_mulVec_of_eigenvector`,
  `Matrix.transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff_of_eigenvector`,
  `Matrix.transpose_pow_mulVec_sub_pow_smul`, `Matrix.rayleighQuotient`,
  `Matrix.norm_block_controllability_le_of_approx_eigenvector`, `Matrix.IsAlg1AcceptedCert`,
  `Matrix.rayleighQuotient_of_eigenvector`, `Matrix.certifyShiftScan`, `Matrix.forensicShiftScan`,
  `Matrix.certifyShiftScan_eq_head?_forensicShiftScan`, `Matrix.length_forensicShiftScan_le`,
  `Matrix.isInfeasibilityCertificate_of_isAlg1AcceptedCert_zero`,
  `Matrix.certifyShiftScan_sound_zero`, `Matrix.forensicShiftScan_sound_zero`,
  `Matrix.exists_infeasible_with_certifyShiftScan_eq_none`,
  `Matrix.eigenvalue_mem_gershgorin_discs`, `Matrix.eigenvalue_mem_gershgorin_col_discs`.
- `\label{rem:convergence}`: `Matrix.shiftedInverseStep`, `Matrix.shiftedInverseStep_eigenvector`,
  `Matrix.isUnit_transpose_sub_smul_of_eigenbasis`, `Matrix.tendsto_shiftedInverseIter_linear_rate`.
- `\label{rem:complex}`: `Matrix.hermitianRayleighQuotient`,
  `Matrix.hermitianRayleighQuotient_of_eigenvector`, `Matrix.hermitianRayleighQuotient_map_ofReal`.
- `\label{sec:case}`, `\label{tab:case_params}`, `\label{fig:infeas}`:
  `Matrix.dampedRoutingMatrix`, `Matrix.mem_rowStochastic_convex_one`, `Matrix.partitionedSystemA`,
  `Matrix.norm_eigenvalue_dampedRoutingMatrix_le`, `Matrix.partitionedSystemB`,
  `Matrix.transpose_horizonControllabilityMatrix_partitionedSystem_inl_zero`,
  `Matrix.isInfeasibilityCertificate_partitionedSystem`, `Matrix.benchmarkRoutingP`,
  `Matrix.isPBHUncontrollableVec_partitionedSystem_inr`,
  `Matrix.routingBenchmarkWitness_properties`.

-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2606_15181

/-! ### 1. Matrix-free eigenvector proxy and quantitative residual error bound -/

section EigenvectorProxyCommRing
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private lemma pow_mulVec_of_mulVec_eq_smul {M : Matrix n n R} {lam : R} {y : n → R}
    (hy : M *ᵥ y = lam • y) (k : ℕ) : (M ^ k) *ᵥ y = lam ^ k • y := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hy, smul_smul, ← pow_succ]

/-- Matrix-free eigenvector propagation: over any commutative ring, if $A^\top y = \lambda y$,
then $(B^\top (A^\top)^k) y = \lambda^k (B^\top y)$ for every $k \in \mathbb{N}$. -/
theorem transpose_pow_mulVec_of_eigenvector {A : Matrix n n R} (B : Matrix n m R) {lam : R}
    {y : n → R} (hy : Aᵀ *ᵥ y = lam • y) (k : ℕ) :
    (Bᵀ * Aᵀ ^ k) *ᵥ y = lam ^ k • (Bᵀ *ᵥ y) := by
  rw [← mulVec_mulVec, pow_mulVec_of_mulVec_eq_smul hy, mulVec_smul]

/-- Exact eigenvector proxy for $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$: for $N \ge 1$, if
$A^\top y = \lambda y$, then $\boldsymbol{\mathcal{C}}_N(A, B)^\top y = 0 \iff B^\top y = 0$. -/
theorem transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff_of_eigenvector
    {A : Matrix n n R} {B : Matrix n m R} {N : ℕ} {lam : R} {y : n → R}
    (hN : 1 ≤ N) (hy : Aᵀ *ᵥ y = lam • y) :
    (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0 ↔ Bᵀ *ᵥ y = 0 := by
  rw [transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff]
  refine ⟨fun h ↦ by simpa using h 0 hN, fun h k _ ↦ ?_⟩
  rw [transpose_pow_mulVec_of_eigenvector B hy k, h, smul_zero]

/-- Telescoping Krylov residual identity: over any commutative ring,
$(A^\top)^k y - \lambda^k y = \sum_{j=0}^{k-1} \lambda^{k - 1 - j} (A^\top)^j (A^\top y - \lambda
y)$. -/
theorem transpose_pow_mulVec_sub_pow_smul (A : Matrix n n R) (lam : R) (y : n → R) (k : ℕ) :
    (Aᵀ ^ k) *ᵥ y - lam ^ k • y =
      ∑ j ∈ Finset.range k, lam ^ (k - 1 - j) • ((Aᵀ ^ j) *ᵥ (Aᵀ *ᵥ y - lam • y)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
    have hsum : ∑ j ∈ Finset.range k, lam ^ (k - j) • ((Aᵀ ^ j) *ᵥ (Aᵀ *ᵥ y - lam • y)) =
        lam • ((Aᵀ ^ k) *ᵥ y - lam ^ k • y) := by
      rw [ih, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [smul_smul, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
    rw [hsum, mulVec_sub, mulVec_mulVec, ← pow_succ, mulVec_smul, smul_sub, smul_smul, ← pow_succ']
    abel

end EigenvectorProxyCommRing

section ApproxEigenvectorBound
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma norm_toLp_le_sqrt_card_mul_norm (v : m → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card m) * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ j : m, (WithLp.toLp 2 v).ofLp j ^ 2
      ≤ ∑ _j : m, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
        simpa only [sq_abs] using sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr hj
    _ = Fintype.card m * ‖v‖ ^ 2 := by simp

/-- Quantitative Euclidean perturbation bound for the $k$-th transpose controllability block of an
approximate left eigenvector: if $\|A^\top y - \lambda y\|_2 \le \varepsilon_{\mathrm{eig}}$ and
$\|B^\top y\|_\infty \le \varepsilon_B$, then $\|(B^\top (A^\top)^k) y\|_2 \le
|\lambda|^k \sqrt{|m|}\,\varepsilon_B + \sum_{j=0}^{k-1} |\lambda|^{k - 1 - j}
\|(B^\top (A^\top)^j)_{\ell^2 \to \ell^2}\|\,\varepsilon_{\mathrm{eig}}$. -/
theorem norm_block_controllability_le_of_approx_eigenvector {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {lam ε_eig ε_B : ℝ} {y : n → ℝ}
    (heig : ‖WithLp.toLp 2 (Aᵀ *ᵥ y - lam • y)‖ ≤ ε_eig) (hB : ‖Bᵀ *ᵥ y‖ ≤ ε_B) (k : ℕ) :
    ‖WithLp.toLp 2 ((Bᵀ * Aᵀ ^ k) *ᵥ y)‖ ≤
      |lam| ^ k * Real.sqrt (Fintype.card m) * ε_B +
        ∑ j ∈ Finset.range k,
          |lam| ^ (k - 1 - j) * ‖(Bᵀ * Aᵀ ^ j).toEuclideanLin.toContinuousLinearMap‖ * ε_eig := by
  let r : EuclideanSpace ℝ n := WithLp.toLp 2 (Aᵀ *ᵥ y - lam • y)
  have hdecomp : WithLp.toLp 2 ((Bᵀ * Aᵀ ^ k) *ᵥ y) =
      lam ^ k • WithLp.toLp 2 (Bᵀ *ᵥ y) +
        ∑ j ∈ Finset.range k,
          lam ^ (k - 1 - j) • (Bᵀ * Aᵀ ^ j).toEuclideanLin.toContinuousLinearMap r := by
    have hpow := congrArg (Bᵀ *ᵥ ·) (transpose_pow_mulVec_sub_pow_smul A lam y k)
    have hsum_lin :
        Bᵀ *ᵥ ∑ j ∈ Finset.range k, lam ^ (k - 1 - j) • ((Aᵀ ^ j) *ᵥ (Aᵀ *ᵥ y - lam • y)) =
          ∑ j ∈ Finset.range k, lam ^ (k - 1 - j) • ((Bᵀ * Aᵀ ^ j) *ᵥ (Aᵀ *ᵥ y - lam • y)) := by
      rw [← mulVecLin_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.map_smul, mulVecLin_apply, mulVec_mulVec]
    rw [mulVec_sub, mulVec_smul, sub_eq_iff_eq_add', hsum_lin] at hpow
    rw [← mulVec_mulVec, hpow]
    let e := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm
    change e (lam ^ k • (Bᵀ *ᵥ y) +
      ∑ j ∈ Finset.range k, lam ^ (k - 1 - j) • ((Bᵀ * Aᵀ ^ j) *ᵥ (Aᵀ *ᵥ y - lam • y))) = _
    rw [map_add, map_smul, map_sum]
    exact congrArg (lam ^ k • WithLp.toLp 2 (Bᵀ *ᵥ y) + ·)
      (Finset.sum_congr rfl fun j _ ↦ e.map_smul _ _)
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_toLp_le_sqrt_card_mul_norm _).trans
      (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _))) (by positivity)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    let T := (Bᵀ * Aᵀ ^ j).toEuclideanLin.toContinuousLinearMap
    rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((T.le_opNorm r).trans (mul_le_mul_of_nonneg_left heig (norm_nonneg T))) (by positivity)

end ApproxEigenvectorBound

/-! ### 2. Rayleigh quotients, Algorithm 1 shift scans, soundness, and inconclusiveness -/

section RayleighQuotients
variable {n : Type*} [Fintype n]

/-- Real Rayleigh quotient $\frac{y^\top A^\top y}{y^\top y}$ estimating the left eigenvalue
associated with iterate $y \in \mathbb{R}^n$ in Algorithm 1. -/
noncomputable def rayleighQuotient (A : Matrix n n ℝ) (y : n → ℝ) : ℝ :=
  (y ⬝ᵥ (Aᵀ *ᵥ y)) / (y ⬝ᵥ y)
/-- Definitional formula for `Matrix.rayleighQuotient`. -/
theorem rayleighQuotient_def (A : Matrix n n ℝ) (y : n → ℝ) :
    rayleighQuotient A y = (y ⬝ᵥ (Aᵀ *ᵥ y)) / (y ⬝ᵥ y) := rfl

/-- On any nonzero left eigenvector $y \neq 0$ satisfying $A^\top y = \lambda y$,
`Matrix.rayleighQuotient A y` recovers $\lambda$ exactly. -/
theorem rayleighQuotient_of_eigenvector {A : Matrix n n ℝ} {y : n → ℝ} {lam : ℝ}
    (hy : y ≠ 0) (heig : Aᵀ *ᵥ y = lam • y) : rayleighQuotient A y = lam := by
  have hyy : y ⬝ᵥ y ≠ 0 := mt dotProduct_self_eq_zero.mp hy
  rw [rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ lam hyy]

/-- Hermitian Rayleigh quotient $\frac{y^H A^\top y}{y^H y}$ over $\mathbb{C}$ for complex
eigenvalue targeting. -/
noncomputable def hermitianRayleighQuotient (A : Matrix n n ℂ) (y : n → ℂ) : ℂ :=
  (star y ⬝ᵥ (Aᵀ *ᵥ y)) / (star y ⬝ᵥ y)
/-- Definitional formula for `Matrix.hermitianRayleighQuotient`. -/
theorem hermitianRayleighQuotient_def (A : Matrix n n ℂ) (y : n → ℂ) :
    hermitianRayleighQuotient A y = (star y ⬝ᵥ (Aᵀ *ᵥ y)) / (star y ⬝ᵥ y) := rfl

/-- On any nonzero vector $y \in \mathbb{C}^n \setminus \{0\}$ satisfying $A^\top y = \lambda y$,
`Matrix.hermitianRayleighQuotient A y` recovers $\lambda$ exactly. -/
theorem hermitianRayleighQuotient_of_eigenvector {A : Matrix n n ℂ} {y : n → ℂ} {lam : ℂ}
    (hy : y ≠ 0) (heig : Aᵀ *ᵥ y = lam • y) : hermitianRayleighQuotient A y = lam := by
  have hyy : star y ⬝ᵥ y ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    intro hz
    have hre : (star y ⬝ᵥ y).re = ∑ j : n, Complex.normSq (y j) := by
      simp [dotProduct, Complex.normSq_apply]
    have hpos : 0 < ∑ j : n, Complex.normSq (y j) :=
      lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
        (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (y j)) (Finset.mem_univ i))
    rw [hz, Complex.zero_re] at hre; linarith
  rw [hermitianRayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ lam hyy]

/-- For real matrices and vectors embedded into $\mathbb{C}$, `Matrix.hermitianRayleighQuotient`
agrees with `Matrix.rayleighQuotient`. -/
theorem hermitianRayleighQuotient_map_ofReal (A : Matrix n n ℝ) (y : n → ℝ) :
    hermitianRayleighQuotient (A.map (algebraMap ℝ ℂ)) (fun i ↦ algebraMap ℝ ℂ (y i)) =
      algebraMap ℝ ℂ (rayleighQuotient A y) := by
  simp [hermitianRayleighQuotient_def, rayleighQuotient_def, Matrix.mulVec, dotProduct]

end RayleighQuotients

section Alg1AcceptanceAndScans
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Acceptance predicate for a candidate vector $y \in \mathbb{R}^n$ in Algorithm 1: $y \neq 0$,
$\|A^\top y - \rho_A(y) y\|_2 \le \varepsilon_{\mathrm{eig}}$, $\|B^\top y\|_\infty \le
\varepsilon_B$, and $\tau_\Delta < |y \cdot \Delta x|$. -/
def IsAlg1AcceptedCert (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δx : n → ℝ)
    (ε_eig ε_B τ_Δ : ℝ) (y : n → ℝ) : Prop :=
  y ≠ 0 ∧ ‖WithLp.toLp 2 (Aᵀ *ᵥ y - rayleighQuotient A y • y)‖ ≤ ε_eig ∧
    ‖Bᵀ *ᵥ y‖ ≤ ε_B ∧ τ_Δ < |y ⬝ᵥ Δx|
/-- Definitional conjunction for `Matrix.IsAlg1AcceptedCert`. -/
theorem isAlg1AcceptedCert_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δx : n → ℝ)
    (ε_eig ε_B τ_Δ : ℝ) (y : n → ℝ) :
    IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ y =
      (y ≠ 0 ∧ ‖WithLp.toLp 2 (Aᵀ *ᵥ y - rayleighQuotient A y • y)‖ ≤ ε_eig ∧
        ‖Bᵀ *ᵥ y‖ ≤ ε_B ∧ τ_Δ < |y ⬝ᵥ Δx|) := rfl
@[simp, grind =] lemma isAlg1AcceptedCert_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Δx : n → ℝ}
    {ε_eig ε_B τ_Δ : ℝ} {y : n → ℝ} :
    IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ y ↔
      y ≠ 0 ∧ ‖WithLp.toLp 2 (Aᵀ *ᵥ y - rayleighQuotient A y • y)‖ ≤ ε_eig ∧
        ‖Bᵀ *ᵥ y‖ ≤ ε_B ∧ τ_Δ < |y ⬝ᵥ Δx| := Iff.rfl

/-- Certification-mode shift scan (`C`): returns the first pair $(\sigma_\ell, y_{\sigma_\ell})$
accepted by `Matrix.IsAlg1AcceptedCert`, or `none` if none succeeds. -/
noncomputable def certifyShiftScan (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δx : n → ℝ)
    (ε_eig ε_B τ_Δ : ℝ) (candidates : List (ℝ × (n → ℝ))) : Option (ℝ × (n → ℝ)) :=
  candidates.find? fun p ↦ @decide (IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ p.2) (Classical.dec _)
/-- Definitional `List.find?` formula for `Matrix.certifyShiftScan`. -/
theorem certifyShiftScan_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δx : n → ℝ)
    (ε_eig ε_B τ_Δ : ℝ) (candidates : List (ℝ × (n → ℝ))) :
    certifyShiftScan A B Δx ε_eig ε_B τ_Δ candidates = candidates.find? fun p ↦
      @decide (IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ p.2) (Classical.dec _) := rfl
@[simp, grind =] lemma certifyShiftScan_nil (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δx : n → ℝ)
    (ε_eig ε_B τ_Δ : ℝ) : certifyShiftScan A B Δx ε_eig ε_B τ_Δ [] = none := rfl

@[simp, grind =] theorem certifyShiftScan_eq_none_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Δx : n → ℝ} {ε_eig ε_B τ_Δ : ℝ} {candidates : List (ℝ × (n → ℝ))} :
    certifyShiftScan A B Δx ε_eig ε_B τ_Δ candidates = none ↔
      ∀ p ∈ candidates, ¬ IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ p.2 := by
  simp [certifyShiftScan_def]

/-- Forensic-mode shift scan (`C+E` certificate collection): retains every candidate
$(\sigma_\ell, y_{\sigma_\ell})$ accepted by `Matrix.IsAlg1AcceptedCert`. -/
noncomputable def forensicShiftScan (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δx : n → ℝ)
    (ε_eig ε_B τ_Δ : ℝ) (candidates : List (ℝ × (n → ℝ))) : List (ℝ × (n → ℝ)) :=
  candidates.filter fun p ↦ @decide (IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ p.2) (Classical.dec _)
/-- Definitional `List.filter` formula for `Matrix.forensicShiftScan`. -/
theorem forensicShiftScan_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δx : n → ℝ)
    (ε_eig ε_B τ_Δ : ℝ) (candidates : List (ℝ × (n → ℝ))) :
    forensicShiftScan A B Δx ε_eig ε_B τ_Δ candidates = candidates.filter fun p ↦
      @decide (IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ p.2) (Classical.dec _) := rfl
@[simp, grind =] lemma forensicShiftScan_nil (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δx : n → ℝ)
    (ε_eig ε_B τ_Δ : ℝ) : forensicShiftScan A B Δx ε_eig ε_B τ_Δ [] = [] := rfl
@[simp, grind =] lemma mem_forensicShiftScan_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Δx : n → ℝ} {ε_eig ε_B τ_Δ : ℝ} {candidates : List (ℝ × (n → ℝ))} {p : ℝ × (n → ℝ)} :
    p ∈ forensicShiftScan A B Δx ε_eig ε_B τ_Δ candidates ↔
      p ∈ candidates ∧ IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ p.2 := by
  simp [forensicShiftScan_def]

lemma certifyShiftScan_cons_of_pos {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Δx : n → ℝ}
    {ε_eig ε_B τ_Δ : ℝ} {p : ℝ × (n → ℝ)} (tail : List (ℝ × (n → ℝ)))
    (hp : IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ p.2) :
    certifyShiftScan A B Δx ε_eig ε_B τ_Δ (p :: tail) = some p := by
  rw [certifyShiftScan_def, List.find?_cons, @decide_eq_true _ (Classical.dec _) hp]
lemma forensicShiftScan_cons_of_pos {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Δx : n → ℝ}
    {ε_eig ε_B τ_Δ : ℝ} {p : ℝ × (n → ℝ)} (tail : List (ℝ × (n → ℝ)))
    (hp : IsAlg1AcceptedCert A B Δx ε_eig ε_B τ_Δ p.2) :
    forensicShiftScan A B Δx ε_eig ε_B τ_Δ (p :: tail) =
      p :: forensicShiftScan A B Δx ε_eig ε_B τ_Δ tail := by
  rw [forensicShiftScan_def, List.filter_cons, @decide_eq_true _ (Classical.dec _) hp]; rfl

private lemma list_find?_eq_head?_filter {α : Type*} (q : α → Bool) (l : List α) :
    l.find? q = (l.filter q).head? := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.find?_cons, List.filter_cons]; cases q a; exacts [ih, rfl]

/-- Certification mode returns precisely `List.head?` of the forensic shift scan. -/
theorem certifyShiftScan_eq_head?_forensicShiftScan (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Δx : n → ℝ) (ε_eig ε_B τ_Δ : ℝ) (candidates : List (ℝ × (n → ℝ))) :
    certifyShiftScan A B Δx ε_eig ε_B τ_Δ candidates =
      (forensicShiftScan A B Δx ε_eig ε_B τ_Δ candidates).head? := list_find?_eq_head?_filter _ _

/-- Because at most one certificate is accepted per scanned shift entry, `Matrix.forensicShiftScan`
returns at most `candidates.length` accepted certificates. -/
theorem length_forensicShiftScan_le (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δx : n → ℝ)
    (ε_eig ε_B τ_Δ : ℝ) (candidates : List (ℝ × (n → ℝ))) :
    (forensicShiftScan A B Δx ε_eig ε_B τ_Δ candidates).length ≤ candidates.length :=
  List.length_filter_le _ _
end Alg1AcceptanceAndScans

section Alg1Soundness
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma not_isControllable_of_isPBHUncontrollableVec_real {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {lam : ℝ} {y : n → ℝ} (hy : IsPBHUncontrollableVec A B lam y) :
    ¬ IsControllable A B := by
  rcases isPBHUncontrollableVec_iff.mp hy with ⟨hy_ne, hAy, hBy⟩
  rw [not_isControllable_real_iff_exists_isPBHUncontrollableMode_complex]
  refine ⟨algebraMap ℝ ℂ lam, isPBHUncontrollableMode_iff.mpr
    ⟨fun i ↦ algebraMap ℝ ℂ (y i), isPBHUncontrollableVec_iff.mpr ⟨?_, ?_, ?_⟩⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy_ne
    exact fun h0 ↦ hi ((algebraMap ℝ ℂ).injective (congrFun h0 i))
  · ext i; simpa [Matrix.mulVec, dotProduct] using congrArg (algebraMap ℝ ℂ) (congrFun hAy i)
  · ext j; simpa [Matrix.mulVec, dotProduct] using congrArg (algebraMap ℝ ℂ) (congrFun hBy j)

/-- **Exact-arithmetic one-sided soundness of Algorithm 1**: for every horizon $N \ge 1$ and
threshold $\tau_\Delta \ge 0$, any vector $y$ accepted at tolerances
$\varepsilon_{\mathrm{eig}} = \varepsilon_B = 0$ is simultaneously a dual infeasibility certificate
for the $N$-step MECP (certifying `¬ IsMECPFeasible A B N Δx`) and a PBH uncontrollable left
eigenvector at $\rho_A(y)$ (certifying `¬ IsControllable A B`). -/
theorem isInfeasibilityCertificate_of_isAlg1AcceptedCert_zero {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {N : ℕ} {Δx : n → ℝ} {τ_Δ : ℝ} {y : n → ℝ}
    (hN : 1 ≤ N) (hτ : 0 ≤ τ_Δ) (hy : IsAlg1AcceptedCert A B Δx 0 0 τ_Δ y) :
    IsInfeasibilityCertificate A B N Δx y ∧ ¬ IsMECPFeasible A B N Δx ∧
      IsPBHUncontrollableVec A B (rayleighQuotient A y) y ∧ ¬ IsControllable A B := by
  rcases hy with ⟨hy_ne, heig0, hB0, hdot⟩
  have hAy : Aᵀ *ᵥ y = rayleighQuotient A y • y :=
    sub_eq_zero.mp (congrArg WithLp.ofLp (norm_le_zero_iff.mp heig0))
  have hBy : Bᵀ *ᵥ y = 0 := norm_le_zero_iff.mp hB0
  have hpbh : IsPBHUncontrollableVec A B (rayleighQuotient A y) y :=
    isPBHUncontrollableVec_iff.mpr ⟨hy_ne, hAy, hBy⟩
  have hC : (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0 :=
    (transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff_of_eigenvector hN hAy).mpr hBy
  have hcert : IsInfeasibilityCertificate A B N Δx y :=
    isInfeasibilityCertificate_iff.mpr ⟨hC, abs_pos.mp (lt_of_le_of_lt hτ hdot)⟩
  exact ⟨hcert, hcert.not_isMECPFeasible, hpbh,
    not_isControllable_of_isPBHUncontrollableVec_real hpbh⟩

/-- Soundness of certification-mode shift scan (`Matrix.certifyShiftScan`) at exact eigenpair and
actuation tolerances: a returned pair $(\sigma^\star, y^\star)$ belongs to `candidates` and
certifies both $N$-step MECP infeasibility and uncontrollability of $(A, B)$. -/
theorem certifyShiftScan_sound_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ} {Δx : n → ℝ}
    {τ_Δ : ℝ} {candidates : List (ℝ × (n → ℝ))} {σStar : ℝ} {yStar : n → ℝ}
    (hN : 1 ≤ N) (hτ : 0 ≤ τ_Δ)
    (hscan : certifyShiftScan A B Δx 0 0 τ_Δ candidates = some (σStar, yStar)) :
    (σStar, yStar) ∈ candidates ∧ IsInfeasibilityCertificate A B N Δx yStar ∧
      ¬ IsMECPFeasible A B N Δx ∧
      IsPBHUncontrollableVec A B (rayleighQuotient A yStar) yStar ∧ ¬ IsControllable A B :=
  ⟨List.mem_of_find?_eq_some hscan, isInfeasibilityCertificate_of_isAlg1AcceptedCert_zero hN hτ
    (by simpa using List.find?_some hscan)⟩

/-- Soundness of forensic-mode shift scan (`Matrix.forensicShiftScan`) at exact eigenpair and
actuation tolerances: every retained pair $(\sigma, y)$ belongs to `candidates` and certifies both
$N$-step MECP infeasibility and uncontrollability of $(A, B)$. -/
theorem forensicShiftScan_sound_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ} {Δx : n → ℝ}
    {τ_Δ : ℝ} {candidates : List (ℝ × (n → ℝ))} {σ : ℝ} {y : n → ℝ}
    (hN : 1 ≤ N) (hτ : 0 ≤ τ_Δ)
    (hmem : (σ, y) ∈ forensicShiftScan A B Δx 0 0 τ_Δ candidates) :
    (σ, y) ∈ candidates ∧ IsInfeasibilityCertificate A B N Δx y ∧
      ¬ IsMECPFeasible A B N Δx ∧
      IsPBHUncontrollableVec A B (rayleighQuotient A y) y ∧ ¬ IsControllable A B := by
  rcases mem_forensicShiftScan_iff.mp hmem with ⟨hcand, hacc⟩
  exact ⟨hcand, isInfeasibilityCertificate_of_isAlg1AcceptedCert_zero hN hτ hacc⟩

end Alg1Soundness

section Alg1Inconclusiveness

/-- **One-sidedness of Algorithm 1**: failure after scanning a finite shift list is inconclusive and
does not imply MECP feasibility or controllability. Specifically, there exist a two-state real
system $(A, B)$, an unreachable target $\Delta x$, and a nonempty list of converged exact
eigenvector candidates on which `Matrix.certifyShiftScan` returns `none`, even though
`¬ IsMECPFeasible A B 2 Δx` and `¬ IsControllable A B`. -/
theorem exists_infeasible_with_certifyShiftScan_eq_none :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) (Δx : Fin 2 → ℝ)
      (candidates : List (ℝ × (Fin 2 → ℝ))), candidates ≠ [] ∧
      (∀ p ∈ candidates, p.2 ≠ 0 ∧ Aᵀ *ᵥ p.2 = rayleighQuotient A p.2 • p.2) ∧
      ¬ IsMECPFeasible A B 2 Δx ∧ ¬ IsControllable A B ∧
      certifyShiftScan A B Δx 0 0 0 candidates = none := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0] i
  let Δx : Fin 2 → ℝ := ![0, 1]; let e₀ : Fin 2 → ℝ := ![1, 0]; let e₁ : Fin 2 → ℝ := ![0, 1]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  have he₀_eig : Aᵀ *ᵥ e₀ = (1 : ℝ) • e₀ := by
    ext i; fin_cases i <;> simp [A, e₀, Matrix.mulVec, dotProduct]
  have hpbh₁ : IsPBHUncontrollableVec A B 2 e₁ := isPBHUncontrollableVec_iff.mpr
    ⟨fun h ↦ by simpa [e₁] using congrFun h 1,
      by ext i; fin_cases i <;> simp [A, e₁, Matrix.mulVec, dotProduct],
      by ext j; fin_cases j; simp [B, e₁, Matrix.mulVec, dotProduct]⟩
  have hcert₁ : IsInfeasibilityCertificate A B 2 Δx e₁ := isInfeasibilityCertificate_iff.mpr
    ⟨(transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff_of_eigenvector (by omega)
      (isPBHUncontrollableVec_iff.mp hpbh₁).2.1).mpr (isPBHUncontrollableVec_iff.mp hpbh₁).2.2,
      by simp [e₁, Δx, dotProduct]⟩
  refine ⟨A, B, Δx, [(1, e₀)], List.cons_ne_nil _ _, ?_, hcert₁.not_isMECPFeasible,
    not_isControllable_of_isPBHUncontrollableVec_real hpbh₁, ?_⟩
  · intro p hp; rcases List.mem_singleton.mp hp with rfl
    rw [rayleighQuotient_of_eigenvector he₀_ne he₀_eig]; exact ⟨he₀_ne, he₀_eig⟩
  · rw [certifyShiftScan_eq_none_iff]; intro p hp; rcases List.mem_singleton.mp hp with rfl
    rw [isAlg1AcceptedCert_iff]; rintro ⟨_, _, _, hdot⟩; simp [e₀, Δx, dotProduct] at hdot
end Alg1Inconclusiveness

/-! ### 3. Gershgorin shift localization and linear convergence of shifted inverse iteration -/

section GershgorinLocalization
variable {𝕜 n : Type*} [NormedField 𝕜] [Fintype n] [DecidableEq n]

/-- **Row-sum Gershgorin shift localization for $A^\top$**: every eigenvalue $\lambda$ of
$A^\top$ lies in at least one closed Gershgorin row disc
$\{z \in \mathbb{K} : \|z - A_{ii}\| \le \sum_{j \neq i} \|A_{ij}\|\}$ of $A$. -/
theorem eigenvalue_mem_gershgorin_discs {A : Matrix n n 𝕜} {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue Aᵀ.mulVecLin lam) :
    ∃ i : n, ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  have hA : Module.End.HasEigenvalue A.mulVecLin lam := by
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, A.charpoly_mulVecLin, ← A.charpoly_transpose,
      ← Aᵀ.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hA
  rw [Metric.mem_closedBall, dist_eq_norm] at hi; exact ⟨i, hi⟩

/-- **Column-sum Gershgorin shift localization for $A^\top$**: every eigenvalue $\lambda$ of
$A^\top$ lies in at least one closed Gershgorin column disc
$\{z \in \mathbb{K} : \|z - A_{ii}\| \le \sum_{j \neq i} \|A_{ji}\|\}$ of $A$. -/
theorem eigenvalue_mem_gershgorin_col_discs {A : Matrix n n 𝕜} {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue Aᵀ.mulVecLin lam) :
    ∃ i : n, ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A j i‖ := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hlam
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  exact ⟨i, by simpa only [Matrix.transpose_apply] using hi⟩

end GershgorinLocalization

section ShiftedInverseStepField
variable {𝕜 n : Type*} [Field 𝕜] [Fintype n] [DecidableEq n]

/-- Single unnormalized step $y \mapsto (A^\top - \sigma I)^{-1} y$ of shifted inverse iteration on
$A^\top$ with scalar shift $\sigma$. -/
noncomputable def shiftedInverseStep (A : Matrix n n 𝕜) (σ : 𝕜) (y : n → 𝕜) : n → 𝕜 :=
  (Aᵀ - σ • 1)⁻¹ *ᵥ y
/-- Definitional function formula for `Matrix.shiftedInverseStep`. -/
theorem shiftedInverseStep_def (A : Matrix n n 𝕜) (σ : 𝕜) :
    shiftedInverseStep A σ = fun y ↦ (Aᵀ - σ • 1)⁻¹ *ᵥ y := rfl
@[simp, grind =] lemma shiftedInverseStep_apply (A : Matrix n n 𝕜) (σ : 𝕜) (y : n → 𝕜) :
    shiftedInverseStep A σ y = (Aᵀ - σ • 1)⁻¹ *ᵥ y := rfl

/-- If $A^\top$ admits a basis of eigenvectors $\{w_j\}$ with eigenvalues $\lambda_j$ and the shift
$\sigma$ avoids every $\lambda_j$, then the shifted matrix $A^\top - \sigma I$ is invertible. -/
theorem isUnit_transpose_sub_smul_of_eigenbasis {A : Matrix n n 𝕜}
    (w : Module.Basis n 𝕜 (n → 𝕜)) {lam : n → 𝕜} {σ : 𝕜}
    (heig : ∀ j : n, Aᵀ *ᵥ w j = lam j • w j) (hσ : ∀ j : n, lam j ≠ σ) :
    IsUnit (Aᵀ - σ • 1) := by
  rw [← mulVec_injective_iff_isUnit]; change Function.Injective (Aᵀ - σ • 1).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx
  have hsum : ∑ j : n, (w.repr x j * (lam j - σ)) • w j = 0 := by
    calc ∑ j : n, (w.repr x j * (lam j - σ)) • w j
        = ∑ j : n, w.repr x j • ((Aᵀ - σ • 1) *ᵥ w j) := Finset.sum_congr rfl fun j _ ↦ by
          rw [sub_mulVec, heig j, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]
      _ = (Aᵀ - σ • 1) *ᵥ ∑ j : n, w.repr x j • w j := by
          rw [← mulVecLin_apply, map_sum]
          exact (Finset.sum_congr rfl fun j _ ↦
            (Aᵀ - σ • 1).mulVecLin.map_smul (w.repr x j) (w j)).symm
      _ = 0 := by rw [w.sum_repr x, hx]
  have hcoeff := Fintype.linearIndependent_iff.mp w.linearIndependent _ hsum
  have hrepr : w.repr x = 0 := Finsupp.ext fun j ↦
    (mul_eq_zero.mp (hcoeff j)).resolve_right (sub_ne_zero.mpr (hσ j))
  exact w.repr.injective (by simp [hrepr])

/-- Action of `Matrix.shiftedInverseStep` on a nonzero left eigenvector: if $A^\top - \sigma I$ is
invertible, $w \neq 0$, and $A^\top w = \lambda w$, then $\lambda \neq \sigma$ and
$(A^\top - \sigma I)^{-1} w = (\lambda - \sigma)^{-1} w$. -/
theorem shiftedInverseStep_eigenvector {A : Matrix n n 𝕜} {σ lam : 𝕜} {w : n → 𝕜}
    (hU : IsUnit (Aᵀ - σ • 1)) (hw : w ≠ 0) (heig : Aᵀ *ᵥ w = lam • w) :
    lam ≠ σ ∧ shiftedInverseStep A σ w = (lam - σ)⁻¹ • w := by
  have hsub : (Aᵀ - σ • 1) *ᵥ w = (lam - σ) • w := by
    rw [sub_mulVec, heig, smul_mulVec, one_mulVec, sub_smul]
  have hw_eq : w = (lam - σ) • shiftedInverseStep A σ w := by
    calc w = ((Aᵀ - σ • 1)⁻¹ * (Aᵀ - σ • 1)) *ᵥ w := by
          rw [Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hU), one_mulVec]
      _ = (Aᵀ - σ • 1)⁻¹ *ᵥ ((Aᵀ - σ • 1) *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = (lam - σ) • shiftedInverseStep A σ w := by
          rw [hsub, mulVec_smul, shiftedInverseStep_apply]
  have hne : lam ≠ σ := by rintro rfl; rw [sub_self, zero_smul] at hw_eq; exact hw hw_eq
  refine ⟨hne, ?_⟩
  calc shiftedInverseStep A σ w
      = ((lam - σ)⁻¹ * (lam - σ)) • shiftedInverseStep A σ w := by
          rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
    _ = (lam - σ)⁻¹ • w := by rw [← smul_smul, ← hw_eq]

private lemma shiftedInverseStep_iterate_eigenbasis {A : Matrix n n 𝕜}
    (w : Module.Basis n 𝕜 (n → 𝕜)) {lam : n → 𝕜} {σ : 𝕜}
    (heig : ∀ j : n, Aᵀ *ᵥ w j = lam j • w j) (hσ : ∀ j : n, lam j ≠ σ) (y₀ : n → 𝕜) (k : ℕ) :
    (shiftedInverseStep A σ)^[k] y₀ = ∑ j : n, (w.repr y₀ j * ((lam j - σ)⁻¹) ^ k) • w j := by
  have hU : IsUnit (Aᵀ - σ • 1) := isUnit_transpose_sub_smul_of_eigenbasis w heig hσ
  have hstep_w : ∀ j : n, shiftedInverseStep A σ (w j) = (lam j - σ)⁻¹ • w j := fun j ↦
    (shiftedInverseStep_eigenvector hU (w.ne_zero j) (heig j)).2
  induction k with
  | zero => simp [w.sum_repr y₀]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shiftedInverseStep_apply, ← mulVecLin_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, mulVecLin_apply, ← shiftedInverseStep_apply, hstep_w j, smul_smul,
      mul_assoc, ← pow_succ]
end ShiftedInverseStepField

section ShiftedInverseConvergence
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Linear-rate convergence of shifted inverse iteration**: over $\mathbb{R}$ or $\mathbb{C}$
(`[RCLike 𝕜]`), if $A^\top$ admits an eigenbasis $\{w_j\}_{j \in n}$ with eigenvalues
$\{\lambda_j\}_{j \in n}$, the shift $\sigma$ avoids every $\lambda_j$, $j^\star$ is the unique
index minimizing $\|\lambda_j - \sigma\|$, and the initial vector $y_0$ has a nonzero coordinate
along $w_{j^\star}$, then $A^\top - \sigma I$ is invertible and the rescaled inverse-iteration
sequence $(c_{j^\star}^{-1} (\lambda_{j^\star} - \sigma)^k) (A^\top - \sigma I)^{-k} y_0$ converges
in `EuclideanSpace 𝕜 n` to $w_{j^\star}$ at an explicit geometric rate $C q^k$ with $0 \le q < 1$.
-/
theorem tendsto_shiftedInverseIter_linear_rate {A : Matrix n n 𝕜}
    (w : Module.Basis n 𝕜 (n → 𝕜)) {lam : n → 𝕜}
    (heig : ∀ j : n, Aᵀ *ᵥ w j = lam j • w j) {σ : 𝕜} (hσ : ∀ j : n, lam j ≠ σ)
    {jStar : n} (hclosest : ∀ j : n, j ≠ jStar → ‖lam jStar - σ‖ < ‖lam j - σ‖)
    {y₀ : n → 𝕜} (hy₀ : w.repr y₀ jStar ≠ 0) :
    IsUnit (Aᵀ - σ • 1) ∧
      (∃ q C : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ C ∧ ∀ k : ℕ,
        ‖WithLp.toLp 2 (((w.repr y₀ jStar)⁻¹ * (lam jStar - σ) ^ k) •
          (shiftedInverseStep A σ)^[k] y₀ - w jStar)‖ ≤ C * q ^ k) ∧
      Filter.Tendsto (fun k ↦ WithLp.toLp 2 (((w.repr y₀ jStar)⁻¹ * (lam jStar - σ) ^ k) •
        (shiftedInverseStep A σ)^[k] y₀)) Filter.atTop (nhds (WithLp.toLp 2 (w jStar))) := by
  have hU : IsUnit (Aᵀ - σ • 1) := isUnit_transpose_sub_smul_of_eigenbasis w heig hσ
  have hdiff : ∀ k : ℕ,
      ((w.repr y₀ jStar)⁻¹ * (lam jStar - σ) ^ k) • (shiftedInverseStep A σ)^[k] y₀ - w jStar =
        ∑ j ∈ Finset.univ.erase jStar,
          ((w.repr y₀ jStar)⁻¹ * w.repr y₀ j * ((lam jStar - σ) / (lam j - σ)) ^ k) • w j := by
    intro k
    rw [shiftedInverseStep_iterate_eigenbasis w heig hσ y₀ k, Finset.smul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ jStar)]
    have hjStar_ne : lam jStar - σ ≠ 0 := sub_ne_zero.mpr (hσ jStar)
    have hscalar : (w.repr y₀ jStar)⁻¹ * (lam jStar - σ) ^ k *
        (w.repr y₀ jStar * ((lam jStar - σ)⁻¹) ^ k) = 1 := by
      calc (w.repr y₀ jStar)⁻¹ * (lam jStar - σ) ^ k * (w.repr y₀ jStar * ((lam jStar - σ)⁻¹) ^ k)
          = ((w.repr y₀ jStar)⁻¹ * w.repr y₀ jStar) *
              ((lam jStar - σ) ^ k * ((lam jStar - σ)⁻¹) ^ k) := by ring
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hy₀, mul_inv_cancel₀ hjStar_ne, one_pow, mul_one]
    rw [smul_smul, hscalar, one_smul, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv, mul_pow]; congr 1; ring
  have hrate : ∃ q C : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ C ∧ ∀ k : ℕ,
      ‖WithLp.toLp 2 (((w.repr y₀ jStar)⁻¹ * (lam jStar - σ) ^ k) •
        (shiftedInverseStep A σ)^[k] y₀ - w jStar)‖ ≤ C * q ^ k := by
    let S : Finset n := Finset.univ.erase jStar
    by_cases hS : S.Nonempty
    · let ratio : n → ℝ := fun j ↦ ‖(lam jStar - σ) / (lam j - σ)‖
      have hratio_lt : ∀ j ∈ S, ratio j < 1 := fun j hj ↦ by
        have hlt := hclosest j (Finset.ne_of_mem_erase hj)
        simpa only [ratio, norm_div] using (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)).mpr hlt
      let q : ℝ := S.sup' hS ratio
      let C : ℝ := ∑ j ∈ S, ‖(w.repr y₀ jStar)⁻¹ * w.repr y₀ j‖ * ‖WithLp.toLp 2 (w j)‖
      have hq0 : 0 ≤ q := by
        obtain ⟨j₀, hj₀⟩ := hS; exact (norm_nonneg _).trans (Finset.le_sup' ratio hj₀)
      refine ⟨q, C, hq0, (Finset.sup'_lt_iff hS).mpr hratio_lt,
        Finset.sum_nonneg fun _ _ ↦ by positivity, fun k ↦ ?_⟩
      have htoLp : WithLp.toLp 2 (((w.repr y₀ jStar)⁻¹ * (lam jStar - σ) ^ k) •
          (shiftedInverseStep A σ)^[k] y₀ - w jStar) =
          ∑ j ∈ S, ((w.repr y₀ jStar)⁻¹ * w.repr y₀ j *
            ((lam jStar - σ) / (lam j - σ)) ^ k) • WithLp.toLp 2 (w j) := by
        rw [hdiff k]; ext i; simp [S, Finset.sum_apply]
      rw [htoLp]; dsimp only [C]; rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [norm_smul, norm_mul, norm_pow]
      have hjq := pow_le_pow_left₀ (norm_nonneg _) (Finset.le_sup' ratio hj) k
      calc ‖(w.repr y₀ jStar)⁻¹ * w.repr y₀ j‖ * ratio j ^ k * ‖WithLp.toLp 2 (w j)‖
          = (‖(w.repr y₀ jStar)⁻¹ * w.repr y₀ j‖ * ‖WithLp.toLp 2 (w j)‖) * ratio j ^ k := by ring
        _ ≤ (‖(w.repr y₀ jStar)⁻¹ * w.repr y₀ j‖ * ‖WithLp.toLp 2 (w j)‖) * q ^ k :=
            mul_le_mul_of_nonneg_left hjq (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨0, 0, le_rfl, zero_lt_one, le_rfl, fun k ↦ ?_⟩
      have hz := hdiff k; simp [S, hS] at hz; simp [hz]
  rcases hrate with ⟨q, C, hq0, hq1, hC0, hbound⟩
  refine ⟨hU, ⟨q, C, hq0, hq1, hC0, hbound⟩, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hgeom : Filter.Tendsto (fun k : ℕ ↦ C * q ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hbound k) hgeom

end ShiftedInverseConvergence

/-! ### 4. Section V block-partitioned routing benchmark and four-state witness -/

section DampedRoutingMatrixDef
variable {n₁ : Type*} [DecidableEq n₁]

/-- Damped store-and-forward traffic-routing state matrix
$A_{\mathrm{ctrl}}(\gamma, \alpha, P) = \gamma ((1 - \alpha) I + \alpha P)$. -/
def dampedRoutingMatrix (γ α : ℝ) (P : Matrix n₁ n₁ ℝ) : Matrix n₁ n₁ ℝ :=
  γ • ((1 - α) • (1 : Matrix n₁ n₁ ℝ) + α • P)
/-- Definitional matrix expression for `Matrix.dampedRoutingMatrix`. -/
theorem dampedRoutingMatrix_def (γ α : ℝ) (P : Matrix n₁ n₁ ℝ) :
    dampedRoutingMatrix γ α P = γ • ((1 - α) • (1 : Matrix n₁ n₁ ℝ) + α • P) := rfl
@[simp, grind =] lemma dampedRoutingMatrix_apply (γ α : ℝ) (P : Matrix n₁ n₁ ℝ) (i j : n₁) :
    dampedRoutingMatrix γ α P i j = γ * ((1 - α) * (if i = j then 1 else 0) + α * P i j) := by
  simp [dampedRoutingMatrix_def, Matrix.one_apply]

end DampedRoutingMatrixDef

section DampedRoutingMatrixSpectrum
variable {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]

/-- Convex combination with the identity preserves row-stochasticity: if $P$ is row-stochastic and
$0 \le \alpha \le 1$, then $(1 - \alpha) I + \alpha P \in \mathrm{rowStochastic}\,\mathbb{R}\,n_1$.
-/
theorem mem_rowStochastic_convex_one {P : Matrix n₁ n₁ ℝ} {α : ℝ}
    (hP : P ∈ rowStochastic ℝ n₁) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) • (1 : Matrix n₁ n₁ ℝ) + α • P ∈ rowStochastic ℝ n₁ :=
  convex_rowStochastic (rowStochastic ℝ n₁).one_mem hP (sub_nonneg.mpr hα1) hα0
    (sub_add_cancel 1 α)

/-- Spectral radius bound for `Matrix.dampedRoutingMatrix`: if $P \in
\mathrm{rowStochastic}\,\mathbb{R}\,n_1$, $0 \le \alpha \le 1$, and $0 \le \gamma$, then every
complex eigenvalue $\lambda \in \mathbb{C}$ of $A_{\mathrm{ctrl}}(\gamma, \alpha, P)$ satisfies
$\|\lambda\| \le \gamma$. -/
theorem norm_eigenvalue_dampedRoutingMatrix_le {P : Matrix n₁ n₁ ℝ} {γ α : ℝ} {lam : ℂ}
    (hP : P ∈ rowStochastic ℝ n₁) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : 0 ≤ γ)
    (hlam : Module.End.HasEigenvalue
      ((dampedRoutingMatrix γ α P).map (algebraMap ℝ ℂ)).mulVecLin lam) :
    ‖lam‖ ≤ γ := by
  let Q : Matrix n₁ n₁ ℝ := (1 - α) • (1 : Matrix n₁ n₁ ℝ) + α • P
  have hQ : Q ∈ rowStochastic ℝ n₁ := mem_rowStochastic_convex_one hP hα0 hα1
  let M : Matrix n₁ n₁ ℂ := (dampedRoutingMatrix γ α P).map (algebraMap ℝ ℂ)
  have hM_norm : ∀ i j : n₁, ‖M i j‖ = γ * Q i j := fun i j ↦ by
    have hnonneg : 0 ≤ γ * Q i j := mul_nonneg hγ (nonneg_of_mem_rowStochastic hQ)
    have hMij : M i j = ((γ * Q i j : ℝ) : ℂ) := rfl
    rw [hMij, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hlam
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  calc ‖lam‖ = ‖(lam - M i i) + M i i‖ := by rw [sub_add_cancel]
    _ ≤ ‖lam - M i i‖ + ‖M i i‖ := norm_add_le _ _
    _ ≤ (∑ j ∈ Finset.univ.erase i, ‖M i j‖) + ‖M i i‖ := add_le_add_left hi _
    _ = ∑ j : n₁, ‖M i j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ i)
    _ = ∑ j : n₁, γ * Q i j := Finset.sum_congr rfl fun j _ ↦ hM_norm i j
    _ = γ := by rw [← Finset.mul_sum, sum_row_of_mem_rowStochastic hQ i, mul_one]

end DampedRoutingMatrixSpectrum

section PartitionedSystemDefs
variable {R n₁ n₂ m : Type*} [Zero R]

/-- Block-diagonal state matrix $\mathrm{blkdiag}(A_{\mathrm{ctrl}}, A_{\mathrm{unc}})$ on
`n₁ ⊕ n₂` decoupling controllable routing coordinates from planted uncontrollable coordinates. -/
def partitionedSystemA (A_ctrl : Matrix n₁ n₁ R) (A_unc : Matrix n₂ n₂ R) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R := Matrix.fromBlocks A_ctrl 0 0 A_unc
/-- Definitional `Matrix.fromBlocks` formula for `Matrix.partitionedSystemA`. -/
theorem partitionedSystemA_def (A_ctrl : Matrix n₁ n₁ R) (A_unc : Matrix n₂ n₂ R) :
    partitionedSystemA A_ctrl A_unc = Matrix.fromBlocks A_ctrl 0 0 A_unc := rfl
@[simp, grind =] lemma partitionedSystemA_apply_inl_inl (A_ctrl : Matrix n₁ n₁ R)
    (A_unc : Matrix n₂ n₂ R) (i j : n₁) :
    partitionedSystemA A_ctrl A_unc (Sum.inl i) (Sum.inl j) = A_ctrl i j := rfl
@[simp, grind =] lemma partitionedSystemA_apply_inl_inr (A_ctrl : Matrix n₁ n₁ R)
    (A_unc : Matrix n₂ n₂ R) (i : n₁) (j : n₂) :
    partitionedSystemA A_ctrl A_unc (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma partitionedSystemA_apply_inr_inl (A_ctrl : Matrix n₁ n₁ R)
    (A_unc : Matrix n₂ n₂ R) (i : n₂) (j : n₁) :
    partitionedSystemA A_ctrl A_unc (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp, grind =] lemma partitionedSystemA_apply_inr_inr (A_ctrl : Matrix n₁ n₁ R)
    (A_unc : Matrix n₂ n₂ R) (i j : n₂) :
    partitionedSystemA A_ctrl A_unc (Sum.inr i) (Sum.inr j) = A_unc i j := rfl
@[simp, grind =] theorem transpose_partitionedSystemA (A_ctrl : Matrix n₁ n₁ R)
    (A_unc : Matrix n₂ n₂ R) :
    (partitionedSystemA A_ctrl A_unc)ᵀ = partitionedSystemA A_ctrlᵀ A_uncᵀ := by
  ext (i | i) (j | j) <;> rfl

/-- Block-partitioned actuation matrix $[B_{\mathrm{ctrl}}^\top \;\; 0^\top]^\top$ on `n₁ ⊕ n₂`
applying inputs solely to the `n₁` subsystem. -/
def partitionedSystemB (B_ctrl : Matrix n₁ m R) : Matrix (n₁ ⊕ n₂) m R := Matrix.fromRows B_ctrl 0
/-- Definitional `Matrix.fromRows` formula for `Matrix.partitionedSystemB`. -/
theorem partitionedSystemB_def (B_ctrl : Matrix n₁ m R) :
    partitionedSystemB (n₂ := n₂) B_ctrl = Matrix.fromRows B_ctrl 0 := rfl
@[simp, grind =] lemma partitionedSystemB_apply_inl (B_ctrl : Matrix n₁ m R) (i : n₁) (j : m) :
    partitionedSystemB (n₂ := n₂) B_ctrl (Sum.inl i) j = B_ctrl i j := rfl
@[simp, grind =] lemma partitionedSystemB_apply_inr (B_ctrl : Matrix n₁ m R) (i : n₂) (j : m) :
    partitionedSystemB (n₂ := n₂) B_ctrl (Sum.inr i) j = 0 := rfl

end PartitionedSystemDefs

section PartitionedSystemPBH
variable {R n₁ n₂ m : Type*} [CommRing R] [Fintype n₁] [Fintype n₂]

/-- Every nonzero left eigenvector $w$ of $A_{\mathrm{unc}}$ at eigenvalue $\lambda$ lifts via
`Sum.elim 0 w` to a PBH uncontrollable left eigenvector of the partitioned system. -/
theorem isPBHUncontrollableVec_partitionedSystem_inr (A_ctrl : Matrix n₁ n₁ R)
    {A_unc : Matrix n₂ n₂ R} (B_ctrl : Matrix n₁ m R) {lam : R} {w : n₂ → R}
    (hw : w ≠ 0) (heig : A_uncᵀ *ᵥ w = lam • w) :
    IsPBHUncontrollableVec (partitionedSystemA A_ctrl A_unc)
      (partitionedSystemB (n₂ := n₂) B_ctrl) lam (Sum.elim 0 w) := by
  rw [isPBHUncontrollableVec_iff]
  refine ⟨fun h0 ↦ hw (funext fun i ↦ congrFun h0 (Sum.inr i)), ?_, ?_⟩
  · ext (i | i)
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun heig i
  · ext j; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma partitionedSystemA_mul_B (M₁ : Matrix n₁ n₁ R) (M₂ : Matrix n₂ n₂ R)
    (B_ctrl : Matrix n₁ m R) :
    partitionedSystemA M₁ M₂ * partitionedSystemB (n₂ := n₂) B_ctrl =
      partitionedSystemB (n₂ := n₂) (M₁ * B_ctrl) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

end PartitionedSystemPBH

section PartitionedSystemCertificates
variable {R n₁ n₂ m : Type*} [CommRing R] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂]

@[simp, grind =] theorem partitionedSystemA_pow (A_ctrl : Matrix n₁ n₁ R) (A_unc : Matrix n₂ n₂ R)
    (k : ℕ) :
    partitionedSystemA A_ctrl A_unc ^ k = partitionedSystemA (A_ctrl ^ k) (A_unc ^ k) := by
  induction k with
  | zero => ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', ih, pow_succ', pow_succ']; ext (i | i) (j | j) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Every vector supported solely on the unactuated `n₂` block lies in
$\ker(\boldsymbol{\mathcal{C}}_N(\mathrm{blkdiag}(A_{\mathrm{ctrl}}, A_{\mathrm{unc}}),
[B_{\mathrm{ctrl}}^\top, 0^\top]^\top)^\top)$ for all horizons $N \in \mathbb{N}$. -/
theorem transpose_horizonControllabilityMatrix_partitionedSystem_inl_zero
    (A_ctrl : Matrix n₁ n₁ R) (A_unc : Matrix n₂ n₂ R) (B_ctrl : Matrix n₁ m R) (N : ℕ)
    (y_unc : n₂ → R) :
    (horizonControllabilityMatrix (partitionedSystemA A_ctrl A_unc)
      (partitionedSystemB (n₂ := n₂) B_ctrl) N)ᵀ *ᵥ Sum.elim 0 y_unc = 0 := by
  ext p; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, partitionedSystemA_mul_B]

/-- Any `n₂`-vector $y_{\mathrm{unc}}$ having nonzero dot product with $\Delta x_{\mathrm{unc}}$
lifts via `Sum.elim 0 y_unc` to a dual infeasibility certificate of the partitioned system at every
horizon $N \in \mathbb{N}$. -/
theorem isInfeasibilityCertificate_partitionedSystem {A_ctrl : Matrix n₁ n₁ R}
    {A_unc : Matrix n₂ n₂ R} {B_ctrl : Matrix n₁ m R} {N : ℕ}
    {Δx_ctrl : n₁ → R} {Δx_unc y_unc : n₂ → R} (hy : y_unc ⬝ᵥ Δx_unc ≠ 0) :
    IsInfeasibilityCertificate (partitionedSystemA A_ctrl A_unc)
      (partitionedSystemB (n₂ := n₂) B_ctrl) N (Sum.elim Δx_ctrl Δx_unc) (Sum.elim 0 y_unc) :=
  isInfeasibilityCertificate_iff.mpr
    ⟨transpose_horizonControllabilityMatrix_partitionedSystem_inl_zero A_ctrl A_unc B_ctrl N y_unc,
      by simpa [dotProduct, Fintype.sum_sum_type] using hy⟩
end PartitionedSystemCertificates

/-! ### 5. Concrete four-state intended-domain routing benchmark witness -/

section RoutingBenchmarkWitness

/-- Asymmetric $2 \times 2$ row-stochastic routing matrix with rows $(1/5, 4/5)$ and $(3/5, 2/5)$.
-/
noncomputable def benchmarkRoutingP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then 1 / 5 else 4 / 5) else (if j = 0 then 3 / 5 else 2 / 5)
/-- Definitional formula for `Matrix.benchmarkRoutingP`. -/
theorem benchmarkRoutingP_def : benchmarkRoutingP = Matrix.of fun (i j : Fin 2) ↦
    if i = 0 then (if j = 0 then (1 / 5 : ℝ) else 4 / 5)
    else (if j = 0 then 3 / 5 else 2 / 5) := rfl
@[simp, grind =] lemma benchmarkRoutingP_apply (i j : Fin 2) : benchmarkRoutingP i j =
    if i = 0 then (if j = 0 then (1 / 5 : ℝ) else 4 / 5)
    else (if j = 0 then 3 / 5 else 2 / 5) := rfl

/-- Controllable $2 \times 2$ damped routing matrix with $\gamma = 98 / 100$ and $\alpha = 1 / 4$.
-/
noncomputable def benchmarkCtrlA : Matrix (Fin 2) (Fin 2) ℝ :=
  dampedRoutingMatrix (98 / 100) (1 / 4) benchmarkRoutingP
/-- Definitional formula for `Matrix.benchmarkCtrlA`. -/
theorem benchmarkCtrlA_def :
    benchmarkCtrlA = dampedRoutingMatrix (98 / 100) (1 / 4) benchmarkRoutingP := rfl

/-- Single-input actuation matrix $[1, 0]^\top$ for the controllable routing block. -/
def benchmarkCtrlB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0] i
/-- Definitional formula for `Matrix.benchmarkCtrlB`. -/
theorem benchmarkCtrlB_def :
    benchmarkCtrlB = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ (![1, 0] : Fin 2 → ℝ) i := rfl
@[simp, grind =] lemma benchmarkCtrlB_apply (i : Fin 2) (j : Fin 1) :
    benchmarkCtrlB i j = (![1, 0] : Fin 2 → ℝ) i := rfl

/-- Planted $2 \times 2$ uncontrollable diagonal block $\mathrm{diag}(-3/2, 5/4)$ with real
eigenvalues in $[-2, 2]$. -/
noncomputable def benchmarkUncA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-3 / 2, 5 / 4]
/-- Definitional formula for `Matrix.benchmarkUncA`. -/
theorem benchmarkUncA_def :
    benchmarkUncA = Matrix.diagonal (![-3 / 2, 5 / 4] : Fin 2 → ℝ) := rfl
@[simp, grind =] lemma benchmarkUncA_apply (i j : Fin 2) :
    benchmarkUncA i j = Matrix.diagonal (![-3 / 2, 5 / 4] : Fin 2 → ℝ) i j := rfl

/-- Prescribed four-state target displacement $\Delta x = ([1, 0], [1, 1])$ exciting both planted
uncontrollable modes. -/
def benchmarkDeltaX : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![1, 1]
/-- Definitional formula for `Matrix.benchmarkDeltaX`. -/
theorem benchmarkDeltaX_def :
    benchmarkDeltaX = Sum.elim (![1, 0] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) := rfl
@[simp, grind =] lemma benchmarkDeltaX_apply_inl (i : Fin 2) :
    benchmarkDeltaX (Sum.inl i) = (![1, 0] : Fin 2 → ℝ) i := rfl
@[simp, grind =] lemma benchmarkDeltaX_apply_inr (i : Fin 2) :
    benchmarkDeltaX (Sum.inr i) = (![1, 1] : Fin 2 → ℝ) i := rfl

private lemma benchmarkRoutingP_mem_rowStochastic :
    benchmarkRoutingP ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num⟩

private lemma isControllable_benchmarkCtrl :
    IsControllable benchmarkCtrlA benchmarkCtrlB := by
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro x
  let v₀ : Fin 2 → ℝ := (benchmarkCtrlA ^ 0 * benchmarkCtrlB) *ᵥ ![1]
  let v₁ : Fin 2 → ℝ := (benchmarkCtrlA ^ 1 * benchmarkCtrlB) *ᵥ ![1]
  have hv₀_mem : v₀ ∈ reachableSubmodule benchmarkCtrlA benchmarkCtrlB :=
    pow_mul_mulVec_mem_reachableSubmodule benchmarkCtrlA benchmarkCtrlB 0 ![1]
  have hv₁_mem : v₁ ∈ reachableSubmodule benchmarkCtrlA benchmarkCtrlB :=
    pow_mul_mulVec_mem_reachableSubmodule benchmarkCtrlA benchmarkCtrlB 1 ![1]
  have hv₀_eq : v₀ = ![1, 0] := by ext i; fin_cases i <;> simp [v₀, Matrix.mulVec, dotProduct]
  have hv₁_eq : v₁ = ![98 / 125, 147 / 1000] := by
    ext i; fin_cases i <;>
      simp [v₁, benchmarkCtrlA_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      <;> norm_num
  rw [show x = (x 0 - (98 / 125) * ((1000 / 147) * x 1)) • v₀ + ((1000 / 147) * x 1) • v₁ from
    funext fun i ↦ by fin_cases i <;> simp [hv₀_eq, hv₁_eq] <;> ring]
  exact add_mem (Submodule.smul_mem _ _ hv₀_mem) (Submodule.smul_mem _ _ hv₁_mem)

private lemma benchmark_pure_mode {w : Fin 2 → ℝ} {lam : ℝ}
    (hw : w ≠ 0) (heig_unc : benchmarkUncAᵀ *ᵥ w = lam • w) (hdot : (1 / 2 : ℝ) < |w ⬝ᵥ ![1, 1]|) :
    IsPBHUncontrollableVec (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) lam (Sum.elim (0 : Fin 2 → ℝ) w) ∧
      IsAlg1AcceptedCert (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) benchmarkDeltaX 0 0 (1 / 2)
        (Sum.elim (0 : Fin 2 → ℝ) w) := by
  have hpbh := isPBHUncontrollableVec_partitionedSystem_inr benchmarkCtrlA benchmarkCtrlB hw
    heig_unc
  rcases isPBHUncontrollableVec_iff.mp hpbh with ⟨hne, heig, hB⟩
  rw [isAlg1AcceptedCert_iff, rayleighQuotient_of_eigenvector hne heig, heig, sub_self, hB]
  exact ⟨hpbh, hne, by simp, by simp,
    by simpa [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] using hdot⟩

/-- **Complete verification of the four-state Section V routing benchmark witness**:
`benchmarkRoutingP` is row-stochastic with damped eigenvalues bounded in modulus by $\gamma =
98/100$, `(benchmarkCtrlA, benchmarkCtrlB)` is controllable, the four-state partitioned system is
uncontrollable with horizon-$4$ MECP infeasible for `benchmarkDeltaX`, both planted pure modes
($\lambda = -3/2$ and $\lambda = 5/4$) are PBH eigenvectors and Algorithm 1 accepted certificates
(with certification mode returning the first and forensic mode retaining both), and `Sum.elim 0
![1, 1]` is a mixed certificate that is not an eigenvector. -/
theorem routingBenchmarkWitness_properties :
    benchmarkRoutingP ∈ rowStochastic ℝ (Fin 2) ∧
    (∀ lam : ℂ, Module.End.HasEigenvalue
      (benchmarkCtrlA.map (algebraMap ℝ ℂ)).mulVecLin lam → ‖lam‖ ≤ 98 / 100) ∧
    IsControllable benchmarkCtrlA benchmarkCtrlB ∧
    ¬ IsControllable (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) ∧
    ¬ IsMECPFeasible (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) 4 benchmarkDeltaX ∧
    (IsPBHUncontrollableVec (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) (-3 / 2)
        (Sum.elim (0 : Fin 2 → ℝ) ![1, 0]) ∧
      IsInfeasibilityCertificate (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) 4 benchmarkDeltaX
        (Sum.elim (0 : Fin 2 → ℝ) ![1, 0])) ∧
    (IsPBHUncontrollableVec (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) (5 / 4)
        (Sum.elim (0 : Fin 2 → ℝ) ![0, 1]) ∧
      IsInfeasibilityCertificate (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) 4 benchmarkDeltaX
        (Sum.elim (0 : Fin 2 → ℝ) ![0, 1])) ∧
    (IsInfeasibilityCertificate (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) 4 benchmarkDeltaX
        (Sum.elim (0 : Fin 2 → ℝ) ![1, 1]) ∧
      ∀ lam : ℝ, (partitionedSystemA benchmarkCtrlA benchmarkUncA)ᵀ *ᵥ
        Sum.elim (0 : Fin 2 → ℝ) ![1, 1] ≠ lam • Sum.elim (0 : Fin 2 → ℝ) ![1, 1]) ∧
    (certifyShiftScan (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) benchmarkDeltaX 0 0 (1 / 2)
        [(-3 / 2, Sum.elim (0 : Fin 2 → ℝ) ![1, 0]), (5 / 4, Sum.elim (0 : Fin 2 → ℝ) ![0, 1])] =
        some (-3 / 2, Sum.elim (0 : Fin 2 → ℝ) ![1, 0]) ∧
      (forensicShiftScan (partitionedSystemA benchmarkCtrlA benchmarkUncA)
        (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) benchmarkDeltaX 0 0 (1 / 2)
        [(-3 / 2, Sum.elim (0 : Fin 2 → ℝ) ![1, 0]),
          (5 / 4, Sum.elim (0 : Fin 2 → ℝ) ![0, 1])]).length = 2) := by
  have hP := benchmarkRoutingP_mem_rowStochastic
  have hspec : ∀ lam : ℂ, Module.End.HasEigenvalue
      (benchmarkCtrlA.map (algebraMap ℝ ℂ)).mulVecLin lam → ‖lam‖ ≤ 98 / 100 := fun lam hlam ↦ by
    rw [benchmarkCtrlA_def] at hlam
    exact norm_eigenvalue_dampedRoutingMatrix_le hP (by norm_num) (by norm_num) (by norm_num) hlam
  obtain ⟨hpbh₀, hacc₀⟩ := benchmark_pure_mode (w := ![1, 0]) (lam := -3 / 2)
    (fun h ↦ by simpa using congrFun h 0)
    (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]) (by simp [dotProduct]; norm_num)
  obtain ⟨hpbh₁, hacc₁⟩ := benchmark_pure_mode (w := ![0, 1]) (lam := 5 / 4)
    (fun h ↦ by simpa using congrFun h 1)
    (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]) (by simp [dotProduct]; norm_num)
  have hsound₀ := isInfeasibilityCertificate_of_isAlg1AcceptedCert_zero (N := 4) (by omega)
    (by norm_num) hacc₀
  have hsound₁ := isInfeasibilityCertificate_of_isAlg1AcceptedCert_zero (N := 4) (by omega)
    (by norm_num) hacc₁
  have hmixed_cert : IsInfeasibilityCertificate (partitionedSystemA benchmarkCtrlA benchmarkUncA)
      (partitionedSystemB (n₂ := Fin 2) benchmarkCtrlB) 4 benchmarkDeltaX
      (Sum.elim (0 : Fin 2 → ℝ) ![1, 1]) := by
    rw [benchmarkDeltaX_def]
    exact isInfeasibilityCertificate_partitionedSystem (by simp [dotProduct])
  have hmixed_not_eig : ∀ lam : ℝ, (partitionedSystemA benchmarkCtrlA benchmarkUncA)ᵀ *ᵥ
      Sum.elim (0 : Fin 2 → ℝ) ![1, 1] ≠ lam • Sum.elim (0 : Fin 2 → ℝ) ![1, 1] := fun lam h ↦ by
    have h0 : (-3 / 2 : ℝ) = lam := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun h (Sum.inr 0)
    have h1 : (5 / 4 : ℝ) = lam := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun h (Sum.inr 1)
    linarith
  refine ⟨hP, hspec, isControllable_benchmarkCtrl, hsound₀.2.2.2, hsound₀.2.1,
    ⟨hpbh₀, hsound₀.1⟩, ⟨hpbh₁, hsound₁.1⟩, ⟨hmixed_cert, hmixed_not_eig⟩,
    certifyShiftScan_cons_of_pos _ hacc₀, ?_⟩
  rw [forensicShiftScan_cons_of_pos _ hacc₀, forensicShiftScan_cons_of_pos _ hacc₁,
    forensicShiftScan_nil]; rfl
end RoutingBenchmarkWitness

end Papers.arxiv_2606_15181
