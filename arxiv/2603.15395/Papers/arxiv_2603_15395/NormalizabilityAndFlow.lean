module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjib Dey, Andreas Fring,
   "Quantum-classical diagnostics and Bohmian inequivalence for higher time-derivative
   Hamiltonians", arXiv:2603.15395 (v1), https://arxiv.org/abs/2603.15395, DOI:
   https://doi.org/10.3390/universe12070200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15395.GhostGaussian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ostrogradsky Unboundedness, Bohmian Flow Diagnostics, and Gaussian Normalizability

Under standard Lean axioms, this module formalizes the structural results of Sections 2.3, 3,
and 3.1 (`PUBohmian.tex:205-237, 348-368, 473-490`, `arXiv:2603.15395v1`, Table 1):

1. **Ostrogradsky and ghost Hamiltonian unboundedness**: any Hamiltonian linear in a nonzero
   momentum component and the Lorentzian ghost Hamiltonian `ghostHamiltonian` are unbounded both
   above and below.
2. **Spectral growth diagnostics and Grönwall norm control**: along an eigenvector of the
   symmetric flow matrix $S_M(t)$, the sign of the eigenvalue determines instantaneous expansion
   or contraction of $\|u(t)\|^2$; uniform quadratic bounds yield exponential growth/decay
   estimates, and negative semidefiniteness of $S_M$ guarantees non-increasing deviation norm.
3. **Three-part Bohmian boundedness criterion**: decomposition $q_B(t) = q_c(t) + u(t)$ gives
   boundedness when both centre and internal deviation are bounded, and unboundedness when
   exactly one of the two becomes unbounded.
4. **Exact $L^2(\mathbb{R}^2)$ normalizability criterion and non-normalizable smoothness**:
   the Gaussian wavepacket lies in $L^2(\mathbb{R}^2)$ if and only if its width matrix $A(t)$ is
   positive definite, while remaining $C^2$-smooth unconditionally so its Bohmian guidance field
   stays well-defined even on non-normalizable sectors.

## Source correspondence

`PUBohmian.tex`, Section 2.3 (lines 205–224), Section 3
(`\eqref{Hghost}`, lines 225–237), Section 3.1 (`\eqref{SMmatrix}`, `\eqref{norm-growth}`,
lines 348–368), Section 3.1.5 (`nonnormrigid`, lines 473–490), and Table 1 (`tab:regimes`).

## Formalization notes

None for these results.
-/

public section

namespace Papers.arxiv_2603_15395

open Real
open scoped InnerProductSpace Matrix

section OstrogradskyAndGhostUnboundedness

/-- **Ostrogradsky-type linear-momentum unboundedness (`PUBohmian.tex:215`).**
A Hamiltonian with a nontrivial linear momentum coupling `⟪p, v⟫_ℝ + K` (`v ≠ 0`) is unbounded
both above and below as `p` varies in `EuclideanSpace ℝ (Fin n)`. -/
theorem ostrogradskyHamiltonian_unbounded {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (K M : ℝ) :
    (∃ p : EuclideanSpace ℝ (Fin n), M < ⟪p, v⟫_ℝ + K) ∧
      (∃ p : EuclideanSpace ℝ (Fin n), ⟪p, v⟫_ℝ + K < M) := by
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  refine ⟨⟨((M - K + 1) / ‖v‖ ^ 2) • v, ?_⟩, ⟨((M - K - 1) / ‖v‖ ^ 2) • v, ?_⟩⟩
  · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hv_sq]
    linarith
  · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hv_sq]
    linarith

/-- **Unboundedness of the coupled ghost Hamiltonian (`PUBohmian.tex:229-237`, `\eqref{Hghost}`).**
At any fixed configuration `q`, the Lorentzian kinetic term `(p₀² - p₁²) / 2` makes
`ghostHamiltonian ν Ω g q p` unbounded both above and below. -/
theorem ghostHamiltonian_unbounded (ν Ω g : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (M : ℝ) :
    (∃ p : EuclideanSpace ℝ (Fin 2), M < ghostHamiltonian ν Ω g q p) ∧
      (∃ p : EuclideanSpace ℝ (Fin 2), ghostHamiltonian ν Ω g q p < M) := by
  let V := ghostPotential ν Ω g q
  let a : ℝ := max (2 * (M - V) + 1) 1
  let b : ℝ := max (2 * (V - M) + 1) 1
  have ha1 : 1 ≤ a := le_max_right _ _
  have ha2 : 2 * (M - V) + 1 ≤ a := le_max_left _ _
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb2 : 2 * (V - M) + 1 ≤ b := le_max_left _ _
  refine ⟨⟨EuclideanSpace.single 0 a, ?_⟩, ⟨EuclideanSpace.single 1 b, ?_⟩⟩
  · have hp0 : (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a) 0 = a := by simp
    have hp1 : (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a) 1 = 0 := by simp
    have hV : V = ν ^ 2 * (q 0) ^ 2 + Ω * (q 1) ^ 2 + g * q 0 * q 1 :=
      ghostPotential_eq_poly ν Ω g q
    have hH : ghostHamiltonian ν Ω g q (EuclideanSpace.single 0 a) = (1 / 2 : ℝ) * a ^ 2 + V := by
      rw [ghostHamiltonian_eq_poly, hp0, hp1]
      norm_num
      linarith [hV]
    rw [hH]
    nlinarith
  · have hp0 : (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b) 0 = 0 := by simp
    have hp1 : (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b) 1 = b := by simp
    have hV : V = ν ^ 2 * (q 0) ^ 2 + Ω * (q 1) ^ 2 + g * q 0 * q 1 :=
      ghostPotential_eq_poly ν Ω g q
    have hH : ghostHamiltonian ν Ω g q (EuclideanSpace.single 1 b) =
        -(1 / 2 : ℝ) * b ^ 2 + V := by
      rw [ghostHamiltonian_eq_poly, hp0, hp1]
      norm_num
      linarith [hV]
    rw [hH]
    nlinarith

end OstrogradskyAndGhostUnboundedness

section FlowSpectralAndGronwallDiagnostics

/-- **Instantaneous growth rate along an eigenvector of `S_M(t)` (`PUBohmian.tex:350-356`).**
If the internal deviation `u(t) = q_B(t) - q_c(t)` is an eigenvector of the symmetric flow matrix
`S_M(t)` with eigenvalue `μ`, then `‖u‖²` has time derivative `2 * μ * ‖u(t)‖²` at `t`. -/
theorem internalDeviation_norm_sq_deriv_of_eigenvector
    {G : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {t μ : ℝ}
    (hB : ∀ τ, (B τ).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ τ, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc τ)) τ)
    (heig : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (internalSymPart (internalFlowMatrix G B) t) (internalDeviation qB qc t) =
      μ • internalDeviation qB qc t) :
    HasDerivAt (fun τ ↦ ‖internalDeviation qB qc τ‖ ^ 2)
      (2 * μ * ‖internalDeviation qB qc t‖ ^ 2) t := by
  have h := internalDeviation_norm_sq_hasDerivAt hB hqB hqc t
  refine h.congr_deriv ?_
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- A positive eigenvalue `μ > 0` of `S_M(t)` at a nonzero deviation `u(t) ≠ 0` yields a strictly
expanding direction `d/dt ‖u‖² > 0` (`PUBohmian.tex:355-356`). -/
theorem internalDeviation_norm_sq_deriv_pos_of_eigenvector
    {G : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {t μ : ℝ}
    (hB : ∀ τ, (B τ).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ τ, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc τ)) τ)
    (heig : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (internalSymPart (internalFlowMatrix G B) t) (internalDeviation qB qc t) =
      μ • internalDeviation qB qc t)
    (hμ : 0 < μ) (hu : internalDeviation qB qc t ≠ 0) :
    0 < deriv (fun τ ↦ ‖internalDeviation qB qc τ‖ ^ 2) t := by
  rw [(internalDeviation_norm_sq_deriv_of_eigenvector hB hqB hqc heig).deriv]
  have hnorm : 0 < ‖internalDeviation qB qc t‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
  positivity

/-- A negative eigenvalue `μ < 0` of `S_M(t)` at a nonzero deviation `u(t) ≠ 0` yields a strictly
contracting direction `d/dt ‖u‖² < 0` (`PUBohmian.tex:355-356`). -/
theorem internalDeviation_norm_sq_deriv_neg_of_eigenvector
    {G : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {t μ : ℝ}
    (hB : ∀ τ, (B τ).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ τ, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc τ)) τ)
    (heig : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (internalSymPart (internalFlowMatrix G B) t) (internalDeviation qB qc t) =
      μ • internalDeviation qB qc t)
    (hμ : μ < 0) (hu : internalDeviation qB qc t ≠ 0) :
    deriv (fun τ ↦ ‖internalDeviation qB qc τ‖ ^ 2) t < 0 := by
  rw [(internalDeviation_norm_sq_deriv_of_eigenvector hB hqB hqc heig).deriv]
  have hnorm : 0 < ‖internalDeviation qB qc t‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
  nlinarith

/-- **Grönwall-type exponential norm bound from `S_M` (`PUBohmian.tex:348-356`).**
If `⟪v, S_M(τ) v⟫_ℝ ≤ c * ‖v‖²` for all `τ ∈ [0, T]` and all `v`, then
`‖u(t)‖² ≤ ‖u(0)‖² * exp(2 * c * t)` for every `t ∈ [0, T]`. -/
theorem internalDeviation_norm_sq_le_exp_of_symPart_le
    {G : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {T c : ℝ}
    (hB : ∀ τ, (B τ).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ τ, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc τ)) τ)
    (hbound : ∀ τ ∈ Set.Icc 0 T, ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (internalSymPart (internalFlowMatrix G B) τ) v⟫_ℝ ≤
        c * ‖v‖ ^ 2) :
    ∀ t ∈ Set.Icc 0 T,
      ‖internalDeviation qB qc t‖ ^ 2 ≤ ‖internalDeviation qB qc 0‖ ^ 2 * Real.exp (2 * c * t) := by
  let g : ℝ → ℝ := fun τ ↦ ‖internalDeviation qB qc τ‖ ^ 2 * Real.exp (-2 * c * τ)
  have hg_deriv : ∀ τ, HasDerivAt g
      (2 * (⟪internalDeviation qB qc τ,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (internalSymPart (internalFlowMatrix G B) τ)
          (internalDeviation qB qc τ)⟫_ℝ - c * ‖internalDeviation qB qc τ‖ ^ 2) *
        Real.exp (-2 * c * τ)) τ := by
    intro τ
    have hu := internalDeviation_norm_sq_hasDerivAt hB hqB hqc τ
    have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * c * s))
        (Real.exp (-2 * c * τ) * (-2 * c)) τ := by
      simpa using (hasDerivAt_id τ |>.const_mul (-2 * c)).exp
    refine (hu.fun_mul hexp).congr_deriv ?_
    ring
  have hg_diff : Differentiable ℝ g := fun τ ↦ (hg_deriv τ).differentiableAt
  have hg_anti : AntitoneOn g (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun τ hτ ↦ ?_
    rw [(hg_deriv τ).deriv]
    have hτ' : τ ∈ Set.Icc 0 T := interior_subset hτ
    have hle := hbound τ hτ' (internalDeviation qB qc τ)
    have hexp_pos : 0 < Real.exp (-2 * c * τ) := Real.exp_pos _
    nlinarith
  intro t ht
  have h0T : (0 : ℝ) ≤ T := ht.1.trans ht.2
  have hgt : g t ≤ g 0 := hg_anti (Set.left_mem_Icc.mpr h0T) ht ht.1
  have hgt' : ‖internalDeviation qB qc t‖ ^ 2 * Real.exp (-2 * c * t) ≤
      ‖internalDeviation qB qc 0‖ ^ 2 := by
    simpa [g] using hgt
  have hexp_pos : 0 < Real.exp (2 * c * t) := Real.exp_pos _
  calc ‖internalDeviation qB qc t‖ ^ 2
      = (‖internalDeviation qB qc t‖ ^ 2 * Real.exp (-2 * c * t)) * Real.exp (2 * c * t) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ ‖internalDeviation qB qc 0‖ ^ 2 * Real.exp (2 * c * t) :=
        mul_le_mul_of_nonneg_right hgt' hexp_pos.le

/-- **Non-increasing deviation norm for negative semidefinite `S_M` (`PUBohmian.tex:355-356`).**
If `-S_M(τ)` is positive semidefinite for all `τ ∈ [0, T]`, then `‖u(t)‖ ≤ ‖u(0)‖` on `[0, T]`. -/
theorem internalDeviation_norm_nonincreasing_of_negSemidef
    {G : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {T : ℝ}
    (hB : ∀ τ, (B τ).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ τ, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc τ)) τ)
    (hneg : ∀ τ ∈ Set.Icc 0 T, (-internalSymPart (internalFlowMatrix G B) τ).PosSemidef) :
    ∀ t ∈ Set.Icc 0 T, ‖internalDeviation qB qc t‖ ≤ ‖internalDeviation qB qc 0‖ := by
  have hbound : ∀ τ ∈ Set.Icc 0 T, ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (internalSymPart (internalFlowMatrix G B) τ) v⟫_ℝ ≤
        0 * ‖v‖ ^ 2 := by
    intro τ hτ v
    have hpsd := (hneg τ hτ).dotProduct_mulVec_nonneg v.ofLp
    have hquad : star v.ofLp ⬝ᵥ (-internalSymPart (internalFlowMatrix G B) τ) *ᵥ v.ofLp =
        -⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (internalSymPart (internalFlowMatrix G B) τ) v⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.toEuclideanCLM_apply_apply,
        Fin.sum_univ_two, star_trivial, RCLike.inner_apply, conj_trivial]
      ring
    rw [hquad] at hpsd
    linarith
  intro t ht
  have hsq := internalDeviation_norm_sq_le_exp_of_symPart_le hB hqB hqc hbound t ht
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one] at hsq
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Hermitian property of the real symmetric matrix `internalSymPart M t`. -/
theorem internalSymPart_isHermitian (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (internalSymPart M t).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (internalSymPart_isSymm M t).eq

private lemma inner_toEuclideanCLM_eigenvectorBasis_symm {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪hS.eigenvectorBasis.repr.symm y,
        Matrix.toEuclideanCLM (𝕜 := ℝ) S (hS.eigenvectorBasis.repr.symm y)⟫_ℝ =
      ∑ i : Fin n, hS.eigenvalues i * (y i) ^ 2 := by
  let b := hS.eigenvectorBasis
  have hsymm : b.repr.symm y = ∑ i : Fin n, y i • b i := by
    simpa using (b.sum_repr (b.repr.symm y)).symm
  have hS_basis : ∀ j : Fin n,
      Matrix.toEuclideanCLM (𝕜 := ℝ) S (b j) = (hS.eigenvalues j) • b j := by
    intro j; ext i
    simpa [Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct] using
      congrFun (hS.mulVec_eigenvectorBasis j) i
  have hSy : Matrix.toEuclideanCLM (𝕜 := ℝ) S (b.repr.symm y) =
      ∑ j : Fin n, (y j * hS.eigenvalues j) • b j := by
    rw [hsymm]; simp only [map_sum, map_smul, hS_basis, smul_smul]
  rw [hSy, hsymm, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
  have hinner : ∀ j : Fin n,
      ⟪b i, (y j * hS.eigenvalues j) • b j⟫_ℝ =
        if j = i then y i * hS.eigenvalues i else 0 := by
    intro j
    rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
    by_cases hj : j = i
    · subst hj; simp
    · simp [Ne.symm hj, hj]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma inner_toEuclideanCLM_le_of_eigenvalues_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) {c : ℝ} (hc : ∀ i, hS.eigenvalues i ≤ c)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫_ℝ ≤ c * ‖v‖ ^ 2 := by
  let y := hS.eigenvectorBasis.repr v
  have hquad : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫_ℝ =
      ∑ i : Fin n, hS.eigenvalues i * (y i) ^ 2 := by
    simpa [y] using inner_toEuclideanCLM_eigenvectorBasis_symm hS y
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hS.eigenvectorBasis.repr.inner_map_map v v]
    change ⟪y, y⟫_ℝ = ∑ i : Fin n, (y i) ^ 2
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

/-- **Spectral Grönwall bound via eigenvalues of `S_M` (`PUBohmian.tex:355-356`).**
If every eigenvalue of `S_M(τ)` is bounded above by `c` on `[0, T]`, then
`‖u(t)‖² ≤ ‖u(0)‖² * exp(2 * c * t)` on `[0, T]`. -/
theorem internalDeviation_norm_sq_le_exp_of_eigenvalues_le
    {G : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {T c : ℝ}
    (hB : ∀ τ, (B τ).IsSymm)
    (hqB : IsBohmianTrajectory G (gaussianPhase B qc pc θ) qB)
    (hqc : ∀ τ, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc τ)) τ)
    (heig : ∀ τ ∈ Set.Icc 0 T, ∀ i : Fin 2,
      Matrix.IsHermitian.eigenvalues
        (internalSymPart_isHermitian (internalFlowMatrix G B) τ) i ≤ c) :
    ∀ t ∈ Set.Icc 0 T,
      ‖internalDeviation qB qc t‖ ^ 2 ≤ ‖internalDeviation qB qc 0‖ ^ 2 * Real.exp (2 * c * t) := by
  refine internalDeviation_norm_sq_le_exp_of_symPart_le hB hqB hqc fun τ hτ v ↦ ?_
  exact inner_toEuclideanCLM_le_of_eigenvalues_le
    (internalSymPart_isHermitian (internalFlowMatrix G B) τ) (heig τ hτ) v

end FlowSpectralAndGronwallDiagnostics

section BoundednessClassification

/-- **Bounded Bohmian motion criterion (`PUBohmian.tex:367-368`).**
Using `q_B(t) = q_c(t) + u(t)`, if both the Gaussian centre `q_c` and the internal deviation
`u = q_B - q_c` have bounded norms, then the Bohmian trajectory `q_B` is bounded. -/
theorem bohmianTraj_bounded_of_centre_and_deviation
    {qB qc : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hqc : BddAbove (Set.range fun t ↦ ‖qc t‖))
    (hu : BddAbove (Set.range fun t ↦ ‖internalDeviation qB qc t‖)) :
    BddAbove (Set.range fun t ↦ ‖qB t‖) := by
  rcases hqc with ⟨Mc, hMc⟩
  rcases hu with ⟨Mu, hMu⟩
  refine ⟨Mc + Mu, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : ‖qc t‖ ≤ Mc := hMc ⟨t, rfl⟩
  have h2 : ‖internalDeviation qB qc t‖ ≤ Mu := hMu ⟨t, rfl⟩
  have htri : ‖qB t‖ ≤ ‖qc t‖ + ‖internalDeviation qB qc t‖ := by
    calc ‖qB t‖ = ‖qc t + internalDeviation qB qc t‖ := by
          simp [internalDeviation_apply, add_sub_cancel]
      _ ≤ ‖qc t‖ + ‖internalDeviation qB qc t‖ := norm_add_le _ _
  linarith

/-- **Drift-induced Bohmian runaway (`PUBohmian.tex:367-368`).**
If the Gaussian centre `q_c` is unbounded while the internal deviation `u = q_B - q_c` remains
bounded, then the full Bohmian trajectory `q_B` is unbounded. -/
theorem bohmianTraj_unbounded_of_centre_unbounded
    {qB qc : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hqc : ¬ BddAbove (Set.range fun t ↦ ‖qc t‖))
    (hu : BddAbove (Set.range fun t ↦ ‖internalDeviation qB qc t‖)) :
    ¬ BddAbove (Set.range fun t ↦ ‖qB t‖) := by
  intro hqB
  rcases hqB with ⟨Mb, hMb⟩
  rcases hu with ⟨Mu, hMu⟩
  apply hqc
  refine ⟨Mb + Mu, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : ‖qB t‖ ≤ Mb := hMb ⟨t, rfl⟩
  have h2 : ‖internalDeviation qB qc t‖ ≤ Mu := hMu ⟨t, rfl⟩
  have htri : ‖qc t‖ ≤ ‖qB t‖ + ‖internalDeviation qB qc t‖ := by
    calc ‖qc t‖ = ‖qB t - internalDeviation qB qc t‖ := by
          simp [internalDeviation_apply, sub_sub_cancel]
      _ ≤ ‖qB t‖ + ‖internalDeviation qB qc t‖ := norm_sub_le _ _
  linarith

/-- **Internally amplified Bohmian instability (`PUBohmian.tex:367-368`).**
If the Gaussian centre `q_c` remains bounded while the internal deviation `u = q_B - q_c` is
unbounded, then the full Bohmian trajectory `q_B` is unbounded. -/
theorem bohmianTraj_unbounded_of_deviation_unbounded
    {qB qc : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hqc : BddAbove (Set.range fun t ↦ ‖qc t‖))
    (hu : ¬ BddAbove (Set.range fun t ↦ ‖internalDeviation qB qc t‖)) :
    ¬ BddAbove (Set.range fun t ↦ ‖qB t‖) := by
  intro hqB
  rcases hqB with ⟨Mb, hMb⟩
  rcases hqc with ⟨Mc, hMc⟩
  apply hu
  refine ⟨Mb + Mc, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : ‖qB t‖ ≤ Mb := hMb ⟨t, rfl⟩
  have h2 : ‖qc t‖ ≤ Mc := hMc ⟨t, rfl⟩
  have htri : ‖internalDeviation qB qc t‖ ≤ ‖qB t‖ + ‖qc t‖ := by
    simpa [internalDeviation_apply] using norm_sub_le (qB t) (qc t)
  linarith

end BoundednessClassification

section NormalizabilityAndSmoothness

/-- Squared modulus of the Gaussian wavepacket:
`‖ψ_g(q, t)‖² = N(t)² * exp(-(1/ℏ) (q - q_c)ᵀ A (q - q_c))`. -/
theorem normSq_gaussianWavepacket
    (N : ℝ → ℝ) (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖gaussianWavepacket N A B qc pc θ hbar q t‖ ^ 2 =
      (N t) ^ 2 * Real.exp
        (-(1 / hbar) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ) := by
  rw [gaussianWavepacket_eq_polarWavefunction, normSq_polarWavefunction, probDensity_apply,
    gaussianAmplitude_apply, mul_pow, ← Real.exp_nat_mul]
  congr 2
  by_cases hh : hbar = 0
  · subst hh; simp
  · field_simp [hh]; ring

/-- **Gaussian integrability equivalence (`PUBohmian.tex:367, 473-490`, Table 1).**
For a real symmetric matrix `A`, `c > 0`, and centre `m`, the quadratic Gaussian
`q ↦ exp(-c * ⟪q - m, A(q - m)⟫_ℝ)` is integrable over `ℝ²` if and only if `A` is positive
definite. -/
theorem gaussian_exp_integrable_iff_posDef
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    {c : ℝ} (hc : 0 < c) (m : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.Integrable
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-c * ⟪q - m, Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - m)⟫_ℝ))
        MeasureTheory.volume ↔
      A.PosDef := by
  have hAh : A.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    Real.exp (-c * ⟪q - m, Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - m)⟫_ℝ)
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    Real.exp (-c * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ)
  have h_shift : MeasureTheory.Integrable f MeasureTheory.volume ↔
      MeasureTheory.Integrable f₀ MeasureTheory.volume := by
    have hmp := MeasureTheory.measurePreserving_add_right
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) m
    have hemb : MeasurableEmbedding (fun q : EuclideanSpace ℝ (Fin 2) ↦ q + m) :=
      (Homeomorph.addRight m).measurableEmbedding
    have heq : f ∘ (fun q ↦ q + m) = f₀ := by
      ext q
      simp [f, f₀]
    rw [← heq]
    exact hmp.integrable_comp_emb hemb |>.symm
  let b := hAh.eigenvectorBasis
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    Real.exp (-c * (hAh.eigenvalues 0 * (y 0) ^ 2 + hAh.eigenvalues 1 * (y 1) ^ 2))
  have h_diag : MeasureTheory.Integrable f₀ MeasureTheory.volume ↔
      MeasureTheory.Integrable g₀ MeasureTheory.volume := by
    have hmp : MeasureTheory.MeasurePreserving b.repr.symm
        MeasureTheory.volume MeasureTheory.volume :=
      b.repr.symm.measurePreserving
    have hemb : MeasurableEmbedding b.repr.symm :=
      b.repr.symm.toMeasurableEquiv.measurableEmbedding
    have heq : f₀ ∘ b.repr.symm = g₀ := by
      ext y
      simp only [Function.comp_apply, f₀, g₀]
      rw [inner_toEuclideanCLM_eigenvectorBasis_symm hAh y, Fin.sum_univ_two]
    rw [← heq]
    exact hmp.integrable_comp_emb hemb |>.symm
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  let h₁ : ℝ → ℝ := fun x ↦ Real.exp (-(c * hAh.eigenvalues 0) * x ^ 2)
  let h₂ : ℝ → ℝ := fun y ↦ Real.exp (-(c * hAh.eigenvalues 1) * y ^ 2)
  let hprod : ℝ × ℝ → ℝ := fun p ↦ h₁ p.1 * h₂ p.2
  have h_prod_eq : MeasureTheory.Integrable g₀ MeasureTheory.volume ↔
      MeasureTheory.Integrable hprod (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hmp1 : MeasureTheory.MeasurePreserving
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm MeasureTheory.volume MeasureTheory.volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    have hmp2 : MeasureTheory.MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ))
        MeasureTheory.volume (MeasureTheory.volume.prod MeasureTheory.volume) := by
      simpa [MeasureTheory.Measure.volume_eq_prod] using
        MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hmp : MeasureTheory.MeasurePreserving e
        MeasureTheory.volume (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hmp2.comp hmp1
    have heq : hprod ∘ e = g₀ := by
      ext y
      have he0 : (e y).1 = y 0 := rfl
      have he1 : (e y).2 = y 1 := rfl
      simp only [Function.comp_apply, hprod, h₁, h₂, g₀, he0, he1]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← heq]
    exact hmp.integrable_comp_emb e.measurableEmbedding
  have h_cont_h1 : Continuous h₁ :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have h_cont_h2 : Continuous h₂ :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have h_asm : MeasureTheory.AEStronglyMeasurable hprod
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    ((h_cont_h1.comp continuous_fst).mul (h_cont_h2.comp continuous_snd)).aestronglyMeasurable
  have h_fubini : MeasureTheory.Integrable hprod (MeasureTheory.volume.prod MeasureTheory.volume) ↔
      MeasureTheory.Integrable h₁ MeasureTheory.volume ∧
        MeasureTheory.Integrable h₂ MeasureTheory.volume := by
    rw [MeasureTheory.integrable_prod_iff h_asm]
    constructor
    · rintro ⟨hae, hint⟩
      obtain ⟨x₀, hx₀⟩ := hae.exists
      have hh1_pos : h₁ x₀ ≠ 0 := (Real.exp_pos _).ne'
      have hint₂ : MeasureTheory.Integrable h₂ MeasureTheory.volume := by
        simpa [hprod, mul_comm, inv_mul_cancel_left₀ hh1_pos] using hx₀.const_mul (h₁ x₀)⁻¹
      have hint₂_pos : 0 < ∫ y : ℝ, h₂ y ∂MeasureTheory.volume := by
        have hpos_int : (∫ y : ℝ, h₂ y ∂MeasureTheory.volume) =
            √(π / (c * hAh.eigenvalues 1)) := by
          simpa [h₂] using integral_gaussian (c * hAh.eigenvalues 1)
        have hpos_b : 0 < c * hAh.eigenvalues 1 := integrable_exp_neg_mul_sq_iff.mp hint₂
        rw [hpos_int]
        exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hpos_b)
      have hint₁ : MeasureTheory.Integrable h₁ MeasureTheory.volume := by
        have heq_int : (fun x ↦ ∫ y, ‖hprod (x, y)‖ ∂MeasureTheory.volume) =
            fun x ↦ (∫ y, h₂ y ∂MeasureTheory.volume) * h₁ x := by
          ext x
          have hnorm : (fun y ↦ ‖hprod (x, y)‖) = fun y ↦ h₁ x * h₂ y := by
            ext y
            rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
          rw [hnorm, MeasureTheory.integral_const_mul, mul_comm]
        rw [heq_int] at hint
        simpa [inv_mul_cancel_left₀ hint₂_pos.ne'] using hint.const_mul
          (∫ y : ℝ, h₂ y ∂MeasureTheory.volume)⁻¹
      exact ⟨hint₁, hint₂⟩
    · rintro ⟨hint₁, hint₂⟩
      refine ⟨Filter.Eventually.of_forall fun x ↦ hint₂.const_mul (h₁ x), ?_⟩
      have heq_int : (fun x ↦ ∫ y, ‖hprod (x, y)‖ ∂MeasureTheory.volume) =
          fun x ↦ h₁ x * (∫ y, h₂ y ∂MeasureTheory.volume) := by
        ext x
        have hnorm : (fun y ↦ ‖hprod (x, y)‖) = fun y ↦ h₁ x * h₂ y := by
          ext y
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
        rw [hnorm, MeasureTheory.integral_const_mul]
      rw [heq_int]
      exact hint₁.mul_const _
  rw [h_shift, h_diag, h_prod_eq, h_fubini]
  simp only [h₁, h₂, integrable_exp_neg_mul_sq_iff, mul_pos_iff_of_pos_left hc]
  rw [hAh.posDef_iff_eigenvalues_pos, Fin.forall_fin_two]

/-- **Square-integrability equivalence for Gaussian wavepackets (`PUBohmian.tex:367, 473-490`).**
When `0 < ℏ`, `N(t) ≠ 0`, and `A(t)` is symmetric, `‖ψ_g(·, t)‖²` is integrable on `ℝ²` if and
only if `A(t)` is positive definite. -/
theorem gaussianWavepacket_sq_integrable_iff_posDef
    {N : ℝ → ℝ} {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {hbar : ℝ} {t : ℝ}
    (hhbar : 0 < hbar) (hN : N t ≠ 0) (hA : (A t).IsSymm) :
    MeasureTheory.Integrable
        (fun q ↦ ‖gaussianWavepacket N A B qc pc θ hbar q t‖ ^ 2) MeasureTheory.volume ↔
      (A t).PosDef := by
  have heq : (fun q ↦ ‖gaussianWavepacket N A B qc pc θ hbar q t‖ ^ 2) =
      fun q ↦ (N t) ^ 2 *
        Real.exp (-(1 / hbar) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ) :=
    funext fun q ↦ normSq_gaussianWavepacket N A B qc pc θ hbar q t
  rw [heq, MeasureTheory.integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hN))]
  exact gaussian_exp_integrable_iff_posDef hA (one_div_pos.mpr hhbar) (qc t)

private lemma contDiff_quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun q ↦ ⟪q - c, Matrix.toEuclideanCLM (𝕜 := ℝ) M (q - c)⟫_ℝ) :=
  (contDiff_id.sub contDiff_const).inner (𝕜 := ℝ)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).contDiff.comp (contDiff_id.sub contDiff_const))

/-- **Unconditional $C^2$ regularity of the Gaussian phase (`PUBohmian.tex:474`).**
The quadratic Gaussian phase `q ↦ gaussianPhase B qc pc θ q t` is `ContDiff ℝ 2` for every real
matrix `B(t)`, regardless of sign or normalizability. -/
theorem contDiff_gaussianPhase
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ 2 (fun q ↦ gaussianPhase B qc pc θ q t) := by
  have heq : (fun q ↦ gaussianPhase B qc pc θ q t) = fun q ↦
      -(1 / 2 : ℝ) * ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ +
        ⟪pc t, q - qc t⟫_ℝ + θ t :=
    funext fun q ↦ gaussianPhase_apply B qc pc θ q t
  rw [heq]
  exact ((contDiff_const.mul (contDiff_quadForm (B t) (qc t))).add
    (contDiff_const.inner (𝕜 := ℝ) (contDiff_id.sub contDiff_const))).add contDiff_const

/-- **Unconditional $C^2$ regularity of the Gaussian wavepacket (`PUBohmian.tex:474`).**
The Gaussian wavepacket `q ↦ gaussianWavepacket N A B qc pc θ hbar q t` is `ContDiff ℝ 2` for all
matrices `A(t), B(t)`, even on non-normalizable sectors where `A(t)` is not positive definite. -/
theorem contDiff_gaussianWavepacket
    (N : ℝ → ℝ) (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (hbar : ℝ) (t : ℝ) :
    ContDiff ℝ 2 (fun q ↦ gaussianWavepacket N A B qc pc θ hbar q t) := by
  have hqA : ContDiff ℝ 2 (fun q ↦
      (⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_quadForm (A t) (qc t))
  have hqB : ContDiff ℝ 2 (fun q ↦
      (⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_quadForm (B t) (qc t))
  have hlin : ContDiff ℝ 2 (fun q ↦ (⟪pc t, q - qc t⟫_ℝ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.inner (𝕜 := ℝ) (contDiff_id.sub contDiff_const))
  have hexp_arg : ContDiff ℝ 2 (fun q ↦
      -(1 / (2 * (hbar : ℂ))) *
        ((⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ : ℂ) +
         Complex.I * (⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ : ℂ)) +
       (Complex.I / (hbar : ℂ)) * (⟪pc t, q - qc t⟫_ℝ : ℂ) +
       (Complex.I / (hbar : ℂ)) * (θ t : ℂ)) :=
    ((contDiff_const.mul (hqA.add (contDiff_const.mul hqB))).add
      (contDiff_const.mul hlin)).add contDiff_const
  have heq : (fun q ↦ gaussianWavepacket N A B qc pc θ hbar q t) = fun q ↦
      (N t : ℂ) * Complex.exp
        (-(1 / (2 * (hbar : ℂ))) *
          ((⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ : ℂ) +
           Complex.I * (⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (B t) (q - qc t)⟫_ℝ : ℂ)) +
         (Complex.I / (hbar : ℂ)) * (⟪pc t, q - qc t⟫_ℝ : ℂ) +
         (Complex.I / (hbar : ℂ)) * (θ t : ℂ)) :=
    funext fun q ↦ gaussianWavepacket_apply N A B qc pc θ hbar q t
  rw [heq]
  exact contDiff_const.mul (Complex.contDiff_exp.comp hexp_arg)

/-- **$L^2(\mathbb{R}^2)$ normalizability iff `A(t).PosDef` (`PUBohmian.tex:367, 473-490`,
Table 1).** For `0 < ℏ`, `N(t) ≠ 0`, and symmetric `A(t)`, the Gaussian wavepacket belongs to
`L^2(ℝ², volume)` if and only if `A(t)` is positive definite. -/
theorem gaussianWavepacket_memLp_two_iff_posDef
    {N : ℝ → ℝ} {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {hbar : ℝ} {t : ℝ}
    (hhbar : 0 < hbar) (hN : N t ≠ 0) (hA : (A t).IsSymm) :
    MeasureTheory.MemLp
        (fun q ↦ gaussianWavepacket N A B qc pc θ hbar q t) 2 MeasureTheory.volume ↔
      (A t).PosDef := by
  have hasm : MeasureTheory.AEStronglyMeasurable
      (fun q ↦ gaussianWavepacket N A B qc pc θ hbar q t) MeasureTheory.volume :=
    ((contDiff_gaussianWavepacket N A B qc pc θ hbar t).continuous).aestronglyMeasurable
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hasm]
  exact gaussianWavepacket_sq_integrable_iff_posDef hhbar hN hA

/-- **Non-normalizable smooth Gaussian example (`PUBohmian.tex:473-490`).**
When `A(t)` has a non-positive diagonal entry (for instance in indefinite or negative-definite
ghost sectors), the Gaussian wavepacket fails to belong to `L^2(ℝ²)`, while remaining `ContDiff ℝ 2`
with a well-defined Bohmian guidance field `bohmianVelocity G (gaussianPhase B qc pc θ) q t`. -/
theorem gaussianWavepacket_not_memLp_two_of_diag_nonpos
    {N : ℝ → ℝ} {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {hbar : ℝ} {t : ℝ}
    (hhbar : 0 < hbar) (hN : N t ≠ 0) (hA : (A t).IsSymm)
    {i : Fin 2} (hdiag : A t i i ≤ 0) :
    ¬ MeasureTheory.MemLp
        (fun q ↦ gaussianWavepacket N A B qc pc θ hbar q t) 2 MeasureTheory.volume ∧
      ContDiff ℝ 2 (fun q ↦ gaussianWavepacket N A B qc pc θ hbar q t) := by
  refine ⟨?_, contDiff_gaussianWavepacket N A B qc pc θ hbar t⟩
  rw [gaussianWavepacket_memLp_two_iff_posDef hhbar hN hA]
  intro hpos
  exact absurd hpos.diag_pos (not_lt_of_ge hdiag)

end NormalizabilityAndSmoothness

end Papers.arxiv_2603_15395
