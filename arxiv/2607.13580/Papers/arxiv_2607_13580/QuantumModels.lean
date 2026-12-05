module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "Filon Methods
   for Highly Oscillatory Controlled Quantum Systems", arXiv:2607.13580 (v2),
   https://arxiv.org/abs/2607.13580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Quantum System Models for Filon Methods

Formalization of the physical quantum system models from Sections 2, 4.1, and 4.2 of Spencer Lee
and Daniel Appelö, *Filon Methods for Highly Oscillatory Controlled Quantum Systems*
(`arXiv:2607.13580v2`):

1. **Closed quantum systems**: time-dependent Schrödinger equation
   (`Papers.arxiv_2607_13580.IsSchrodingerSol`), scalar-controlled Hamiltonians
   (`Papers.arxiv_2607_13580.controlledHamiltonian`), Hermiticity preservation
   (`Papers.arxiv_2607_13580.isHermitian_controlledHamiltonian`,
   `Papers.arxiv_2607_13580.isHermitian_conjTranspose_mul_self`,
   `Papers.arxiv_2607_13580.isHermitian_mul_conjTranspose_self`), and $\ell^2$-norm conservation
   (`Papers.arxiv_2607_13580.norm_euclidean_sq_const_of_isHermitian`,
   `Papers.arxiv_2607_13580.norm_euclidean_eq_of_isHermitian`).
2. **Rabi oscillator in laboratory and RWA frames**: Pauli operators
   (`Papers.arxiv_2607_13580.pauliX`, `Papers.arxiv_2607_13580.pauliZ`) via `TauCeti.pauli`,
   laboratory and rotating-wave-approximation Hamiltonians
   (`Papers.arxiv_2607_13580.rabiLabHamiltonian`,
   `Papers.arxiv_2607_13580.rabiRwaHamiltonian`), exact unforced ($E = 0$) analytical solutions
   (`Papers.arxiv_2607_13580.rabiLabNoControlSol`,
   `Papers.arxiv_2607_13580.rabiRwaNoControlSol`) matching `arXiv:2607.13580v2`, sign-inversion
   checks (`Papers.arxiv_2607_13580.rabi_printed_lab_no_control_counterexample`,
   `Papers.arxiv_2607_13580.rabi_printed_rwa_no_control_counterexample`) for the opposite-sign
   expressions from `arXiv:2607.13580v1` (corrected by the authors in `v2`), and the Section 4.1
   benchmark parameters.
3. **Multi-qudit dispersive Kerr systems and 3-subsystem CNOT witness**: bosonic lowering operators
   (`Papers.arxiv_2607_13580.singleModeLowering`, `Papers.arxiv_2607_13580.quditLowering`),
   commutation and diagonal number/self-Kerr/cross-Kerr identities, laboratory, rotating, and RWA
   Hamiltonians, the rotating frame unitary `Papers.arxiv_2607_13580.quditRotatingUnitary` and
   its matrix exponential representation, exact frame-transformation identities
   (`Papers.arxiv_2607_13580.quditRotatingFrame_drift_eq`,
   `Papers.arxiv_2607_13580.quditRotatingFrame_control_eq`), canonical tensor-index flattening
   (`Papers.arxiv_2607_13580.quditIndexEquiv`), and the 3-subsystem (two transmon qudits +
   resonator bus) CNOT parameter instantiation of dimension 160
   (`Papers.arxiv_2607_13580.cnot3_dim_eq`, `Papers.arxiv_2607_13580.isHermitian_cnot3LabDrift`,
   `Papers.arxiv_2607_13580.cnot3_ground_eigenvalue`,
   `Papers.arxiv_2607_13580.cnot3CompBasisState`).

## Source correspondence

Source file: `main.tex` (`arXiv:2607.13580v2`):

* Section 2 (`\Cref{sec:problem-description}`, `\eqref{eq:schrodinger-equation}`,
  `\eqref{eq:scalar-controlled-hamiltonian}`, lines 142–157):
  `IsSchrodingerSol`, `controlledHamiltonian`, `isHermitian_controlledHamiltonian`,
  `norm_euclidean_sq_const_of_isHermitian`, `norm_euclidean_eq_of_isHermitian`.
* Section 2 & Section 4.1 (`\eqref{eq:rabi-lab-hamiltonian}`,
  `\eqref{eq:rabi-lab-solution-no-control}`, `\Cref{sec:rabi-oscillator-experiment}`,
  lines 158–189, 678–686): `pauliX`, `pauliZ`, `rabiLabHamiltonian`, `rabiRwaHamiltonian`,
  `rabiLabNoControlSol`, `rabiRwaNoControlSol`, `rabiPrintedLabNoControl`,
  `rabiPrintedRwaNoControl`, `rabiExperimentFreq₀`, `rabiExperimentDriveFreq`,
  `rabiExperimentDriveAmp`, `rabiExperimentDuration`.
* Section 4.2 (`\Cref{sec:multi-qudit-gate-problem}`, Table 2 /
  `\ref{tab:cnot3-physical-parameters}`, lines 687–764): `singleModeLowering`, `quditLowering`,
  `quditLabDriftHamiltonian`, `quditLabControlHamiltonian`, `quditRotatingUnitary`,
  `quditRotatingDriftHamiltonian`, `quditRotatingControlHamiltonian`,
  `quditRotatingFrame_drift_eq`, `quditRotatingFrame_control_eq`, `quditRwaControlHamiltonian`,
  `quditIndexEquiv`, `quditLabDriftMatrix`, `quditLabControlMatrix`, `cnot3Levels`, `cnot3Freq`,
  `cnot3Kerr`, `cnot3LabDrift`, `cnot3CompBasisState`.
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2607_13580

/-! ### Private Calculus and Linear-Algebra Helpers -/

private lemma hasDerivAt_cexp_const_mul (r : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (r * (t : ℂ))) (r * Complex.exp (r * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ r * (t : ℂ)) r x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt).const_mul r
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

private lemma isSelfAdjoint_ofReal (r : ℝ) : IsSelfAdjoint (r : ℂ) :=
  (Complex.im_eq_zero_iff_isSelfAdjoint (r : ℂ)).mp (Complex.ofReal_im r)

private lemma isHermitian_finset_sum {ι α : Type*}
    (s : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Closed Quantum Systems -/

/-- Predicate asserting that `ψ : ℝ → Fin N → ℂ` solves the time-dependent Schrödinger equation
$\frac{d}{dt}\psi(t) = -\mathrm{i} H(t)\psi(t)$ on $\mathbb{R}$ with initial condition
$\psi(0) = \psi_0$. -/
def IsSchrodingerSol {N : ℕ} (H : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (ψ : ℝ → Fin N → ℂ) (ψ₀ : Fin N → ℂ) : Prop :=
  ψ 0 = ψ₀ ∧ ∀ t : ℝ, HasDerivAt ψ (-Complex.I • (H t *ᵥ ψ t)) t

/-- Unfolding lemma for `Papers.arxiv_2607_13580.IsSchrodingerSol`. -/
theorem isSchrodingerSol_def {N : ℕ} (H : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (ψ : ℝ → Fin N → ℂ) (ψ₀ : Fin N → ℂ) :
    IsSchrodingerSol H ψ ψ₀ =
      (ψ 0 = ψ₀ ∧ ∀ t : ℝ, HasDerivAt ψ (-Complex.I • (H t *ᵥ ψ t)) t) := rfl

@[simp]
theorem isSchrodingerSol_iff {N : ℕ} (H : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (ψ : ℝ → Fin N → ℂ) (ψ₀ : Fin N → ℂ) :
    IsSchrodingerSol H ψ ψ₀ ↔
      ψ 0 = ψ₀ ∧ ∀ t : ℝ, HasDerivAt ψ (-Complex.I • (H t *ᵥ ψ t)) t := Iff.rfl

/-- Time-dependent controlled Hamiltonian
$H(t) = H_d + \sum_{k=1}^{n_{\mathrm{ctrl}}} c_k(t) H_{c,k}$ decomposed into a drift Hamiltonian
`H_d` and scalar control pulses `c k` multiplying constant operators `H_c k`. -/
def controlledHamiltonian {N nCtrl : ℕ} (H_d : Matrix (Fin N) (Fin N) ℂ)
    (c : Fin nCtrl → ℝ → ℂ) (H_c : Fin nCtrl → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  H_d + ∑ k : Fin nCtrl, c k t • H_c k

/-- Unfolding lemma for `Papers.arxiv_2607_13580.controlledHamiltonian`. -/
theorem controlledHamiltonian_def {N nCtrl : ℕ} (H_d : Matrix (Fin N) (Fin N) ℂ)
    (c : Fin nCtrl → ℝ → ℂ) (H_c : Fin nCtrl → Matrix (Fin N) (Fin N) ℂ) :
    controlledHamiltonian H_d c H_c = fun t : ℝ ↦ H_d + ∑ k : Fin nCtrl, c k t • H_c k := rfl

@[simp]
theorem controlledHamiltonian_apply {N nCtrl : ℕ} (H_d : Matrix (Fin N) (Fin N) ℂ)
    (c : Fin nCtrl → ℝ → ℂ) (H_c : Fin nCtrl → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    controlledHamiltonian H_d c H_c t = H_d + ∑ k : Fin nCtrl, c k t • H_c k := rfl

/-- Hermiticity of `controlledHamiltonian H_d c H_c t` when `H_d` and every `H_c k` are
Hermitian and each control value `c k t` is real (`(c k t).im = 0`). -/
theorem isHermitian_controlledHamiltonian {N nCtrl : ℕ} {H_d : Matrix (Fin N) (Fin N) ℂ}
    {c : Fin nCtrl → ℝ → ℂ} {H_c : Fin nCtrl → Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hHd : H_d.IsHermitian) (hHc : ∀ k, (H_c k).IsHermitian) (hc : ∀ k, (c k t).im = 0) :
    (controlledHamiltonian H_d c H_c t).IsHermitian := by
  rw [controlledHamiltonian_apply]
  exact hHd.add (isHermitian_finset_sum Finset.univ _ fun k _ ↦
    (hHc k).smul ((Complex.im_eq_zero_iff_isSelfAdjoint (c k t)).mp (hc k)))

/-- For any complex matrix `A`, `Aᴴ * A` is Hermitian. -/
theorem isHermitian_conjTranspose_mul_self {m n : Type*} [Fintype m]
    (A : Matrix m n ℂ) : (Aᴴ * A).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self A

/-- For any complex matrix `A`, `A * Aᴴ` is Hermitian. -/
theorem isHermitian_mul_conjTranspose_self {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) : (A * Aᴴ).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self A

/-- Along any solution `ψ` of Schrödinger's equation with a pointwise Hermitian Hamiltonian `H`,
the squared Euclidean ($\ell^2$) norm `‖WithLp.toLp 2 (ψ t)‖ ^ 2` is constant in `t`. -/
theorem norm_euclidean_sq_const_of_isHermitian {N : ℕ}
    {H : ℝ → Matrix (Fin N) (Fin N) ℂ} {ψ : ℝ → Fin N → ℂ} {ψ₀ : Fin N → ℂ}
    (hH : ∀ t, (H t).IsHermitian) (hψ : IsSchrodingerSol H ψ ψ₀) :
    ∀ t : ℝ, ‖WithLp.toLp 2 (ψ t)‖ ^ 2 = ‖WithLp.toLp 2 ψ₀‖ ^ 2 := by
  let toEuc : (Fin N → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℂ)).symm
  let φ : ℝ → EuclideanSpace ℂ (Fin N) := fun t ↦ toEuc (ψ t)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ ‖φ s‖ ^ 2) 0 t := fun t ↦ by
    have hφt : HasDerivAt φ (toEuc (-Complex.I • (H t *ᵥ ψ t))) t :=
      toEuc.hasFDerivAt.comp_hasDerivAt t (hψ.2 t)
    have hnsq := hφt.norm_sq
    have hzero : (2 : ℝ) * ⟪φ t, toEuc (-Complex.I • (H t *ᵥ ψ t))⟫_ℝ = 0 := by
      have him : (star (ψ t) ⬝ᵥ (H t *ᵥ ψ t)).im = 0 :=
        Complex.conj_eq_iff_im.mp ((hH t).star_dotProduct_mulVec_comm (ψ t) (ψ t))
      have hinner : ⟪φ t, toEuc (-Complex.I • (H t *ᵥ ψ t))⟫_ℝ =
          (-Complex.I * (star (ψ t) ⬝ᵥ (H t *ᵥ ψ t))).re := by
        rw [PiLp.inner_apply (𝕜 := ℝ)]
        simp only [dotProduct, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [φ, toEuc, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply,
          Complex.inner, Pi.smul_apply, smul_eq_mul, starRingEnd_apply]
        ring_nf; rfl
      rw [hinner]; simp [him]
    rw [hzero] at hnsq; exact hnsq
  have hconst : ∀ t : ℝ, ‖φ t‖ ^ 2 = ‖φ 0‖ ^ 2 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  intro t
  simpa [φ, toEuc, hψ.1] using hconst t

/-- Unitary ($\ell^2$) norm conservation for closed quantum systems: if `H t` is Hermitian for
all `t` and `ψ` solves Schrödinger's equation with initial state `ψ₀`, then
`‖WithLp.toLp 2 (ψ t)‖ = ‖WithLp.toLp 2 ψ₀‖` for all `t`. -/
theorem norm_euclidean_eq_of_isHermitian {N : ℕ}
    {H : ℝ → Matrix (Fin N) (Fin N) ℂ} {ψ : ℝ → Fin N → ℂ} {ψ₀ : Fin N → ℂ}
    (hH : ∀ t, (H t).IsHermitian) (hψ : IsSchrodingerSol H ψ ψ₀) :
    ∀ t : ℝ, ‖WithLp.toLp 2 (ψ t)‖ = ‖WithLp.toLp 2 ψ₀‖ :=
  fun t ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_euclidean_sq_const_of_isHermitian hH hψ t)

/-! ### 2. Rabi Oscillator in Laboratory and RWA Frames -/

/-- Pauli-X operator $\sigma_x = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ defined via
`TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Unfolding lemma for `Papers.arxiv_2607_13580.pauliX`. -/
theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := rfl

/-- Explicit $2 \times 2$ matrix entries of `Papers.arxiv_2607_13580.pauliX`. -/
@[simp]
theorem pauliX_eq : pauliX = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def, TauCeti.pauli_apply]

/-- Hermiticity of `Papers.arxiv_2607_13580.pauliX`. -/
theorem isHermitian_pauliX : pauliX.IsHermitian :=
  pauliX_def ▸ TauCeti.isHermitian_pauli ![1, 0, 0]

/-- Pauli-Z operator $\sigma_z = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$ defined via
`TauCeti.pauli`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Unfolding lemma for `Papers.arxiv_2607_13580.pauliZ`. -/
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := rfl

/-- Explicit $2 \times 2$ matrix entries of `Papers.arxiv_2607_13580.pauliZ`. -/
@[simp]
theorem pauliZ_eq : pauliZ = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def, TauCeti.pauli_apply]

/-- Hermiticity of `Papers.arxiv_2607_13580.pauliZ`. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian :=
  pauliZ_def ▸ TauCeti.isHermitian_pauli ![0, 0, 1]

/-- Laboratory-frame Rabi oscillator Hamiltonian
$H_{\mathrm{Lab}}(t) = \frac{\omega_0}{2}\sigma_z + E\cos(\omega t)\sigma_x$. -/
noncomputable def rabiLabHamiltonian (ω₀ E ω : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ω₀ / 2 : ℂ) • pauliZ + (E * Real.cos (ω * t) : ℂ) • pauliX

/-- Unfolding lemma for `Papers.arxiv_2607_13580.rabiLabHamiltonian`. -/
theorem rabiLabHamiltonian_def (ω₀ E ω : ℝ) :
    rabiLabHamiltonian ω₀ E ω =
      fun t : ℝ ↦ (ω₀ / 2 : ℂ) • pauliZ + (E * Real.cos (ω * t) : ℂ) • pauliX := rfl

@[simp]
theorem rabiLabHamiltonian_apply (ω₀ E ω t : ℝ) :
    rabiLabHamiltonian ω₀ E ω t =
      (ω₀ / 2 : ℂ) • pauliZ + (E * Real.cos (ω * t) : ℂ) • pauliX := rfl

/-- Rotating-wave-approximation (RWA) Rabi oscillator Hamiltonian
$H_{\mathrm{RWA}}(t) = \frac{\omega_0 - \omega}{2}\sigma_z + \frac{E}{2}\sigma_x$. -/
noncomputable def rabiRwaHamiltonian (ω₀ E ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ω₀ - ω) / 2 : ℂ) • pauliZ + (E / 2 : ℂ) • pauliX

/-- Unfolding lemma for `Papers.arxiv_2607_13580.rabiRwaHamiltonian`. -/
theorem rabiRwaHamiltonian_def (ω₀ E ω : ℝ) :
    rabiRwaHamiltonian ω₀ E ω = ((ω₀ - ω) / 2 : ℂ) • pauliZ + (E / 2 : ℂ) • pauliX := rfl

@[simp]
theorem rabiRwaHamiltonian_apply (ω₀ E ω : ℝ) (i j : Fin 2) :
    rabiRwaHamiltonian ω₀ E ω i j =
      (((ω₀ - ω) / 2 : ℂ) • pauliZ + (E / 2 : ℂ) • pauliX) i j := rfl

/-- The laboratory-frame Rabi Hamiltonian `rabiLabHamiltonian ω₀ E ω t` is Hermitian. -/
theorem isHermitian_rabiLabHamiltonian (ω₀ E ω t : ℝ) :
    (rabiLabHamiltonian ω₀ E ω t).IsHermitian := by
  rw [rabiLabHamiltonian_apply]
  exact (isHermitian_pauliZ.smul (by simpa using isSelfAdjoint_ofReal (ω₀ / 2))).add
    (isHermitian_pauliX.smul (by simpa using isSelfAdjoint_ofReal (E * Real.cos (ω * t))))

/-- The RWA-frame Rabi Hamiltonian `rabiRwaHamiltonian ω₀ E ω` is Hermitian. -/
theorem isHermitian_rabiRwaHamiltonian (ω₀ E ω : ℝ) :
    (rabiRwaHamiltonian ω₀ E ω).IsHermitian := by
  rw [rabiRwaHamiltonian_def]
  exact (isHermitian_pauliZ.smul (by simpa using isSelfAdjoint_ofReal ((ω₀ - ω) / 2))).add
    (isHermitian_pauliX.smul (by simpa using isSelfAdjoint_ofReal (E / 2)))

/-- Exact unforced (`E = 0`) laboratory-frame Rabi state evolution
$t \mapsto [e^{-\mathrm{i}\omega_0 t / 2}\psi_a,\, e^{\mathrm{i}\omega_0 t / 2}\psi_b]^T$,
matching `\eqref{eq:rabi-lab-solution-no-control}` in `arXiv:2607.13580v2`. -/
noncomputable def rabiLabNoControlSol (ω₀ : ℝ) (ψ_a ψ_b : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_a,
    Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_b]

/-- Unfolding lemma for `Papers.arxiv_2607_13580.rabiLabNoControlSol`. -/
theorem rabiLabNoControlSol_def (ω₀ : ℝ) (ψ_a ψ_b : ℂ) :
    rabiLabNoControlSol ω₀ ψ_a ψ_b = fun t : ℝ ↦
      ![Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_a,
        Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_b] := rfl

@[simp]
theorem rabiLabNoControlSol_apply (ω₀ : ℝ) (ψ_a ψ_b : ℂ) (t : ℝ) :
    rabiLabNoControlSol ω₀ ψ_a ψ_b t =
      ![Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_a,
        Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_b] := rfl

/-- Exact unforced (`E = 0`) RWA-frame Rabi state evolution
$t \mapsto [e^{-\mathrm{i}(\omega_0 - \omega)t / 2}\psi_a,\,
e^{\mathrm{i}(\omega_0 - \omega)t / 2}\psi_b]^T$, matching
`\eqref{eq:rabi-lab-solution-no-control}` in `arXiv:2607.13580v2`. -/
noncomputable def rabiRwaNoControlSol (ω₀ ω : ℝ) (ψ_a ψ_b : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_a,
    Complex.exp (Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_b]

/-- Unfolding lemma for `Papers.arxiv_2607_13580.rabiRwaNoControlSol`. -/
theorem rabiRwaNoControlSol_def (ω₀ ω : ℝ) (ψ_a ψ_b : ℂ) :
    rabiRwaNoControlSol ω₀ ω ψ_a ψ_b = fun t : ℝ ↦
      ![Complex.exp (-Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_a,
        Complex.exp (Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_b] := rfl

@[simp]
theorem rabiRwaNoControlSol_apply (ω₀ ω : ℝ) (ψ_a ψ_b : ℂ) (t : ℝ) :
    rabiRwaNoControlSol ω₀ ω ψ_a ψ_b t =
      ![Complex.exp (-Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_a,
        Complex.exp (Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_b] := rfl

private lemma isSchrodingerSol_pauliZ_smul (Ω : ℝ) (ψ_a ψ_b : ℂ) :
    IsSchrodingerSol (fun _ : ℝ ↦ ((Ω : ℂ) / 2) • pauliZ)
      (fun t : ℝ ↦ ![Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ) / 2) * ψ_a,
        Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ) / 2) * ψ_b])
      ![ψ_a, ψ_b] := by
  refine ⟨by ext i; fin_cases i <;> simp, fun t ↦ ?_⟩
  rw [hasDerivAt_pi]
  intro i
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · refine ((hasDerivAt_cexp_const_mul (-Complex.I * (Ω : ℂ) / 2) t).mul_const ψ_a
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Matrix.cons_val_zero]; ring_nf
    · simp only [Pi.smul_apply, smul_eq_mul, mulVec, pauliZ_eq, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring_nf
  · refine ((hasDerivAt_cexp_const_mul (Complex.I * (Ω : ℂ) / 2) t).mul_const ψ_b
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring_nf
    · simp only [Pi.smul_apply, smul_eq_mul, mulVec, pauliZ_eq, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring_nf

/-- Verification that `rabiLabNoControlSol ω₀ ψ_a ψ_b` solves Schrödinger's equation for the
unforced (`E = 0`) laboratory-frame Rabi Hamiltonian. -/
theorem isSchrodingerSol_rabiLabNoControlSol (ω₀ ω : ℝ) (ψ_a ψ_b : ℂ) :
    IsSchrodingerSol (rabiLabHamiltonian ω₀ 0 ω)
      (rabiLabNoControlSol ω₀ ψ_a ψ_b) ![ψ_a, ψ_b] := by
  have hH : rabiLabHamiltonian ω₀ 0 ω = fun _ : ℝ ↦ ((ω₀ : ℂ) / 2) • pauliZ := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp
  rw [hH]; exact isSchrodingerSol_pauliZ_smul ω₀ ψ_a ψ_b

/-- Verification that `rabiRwaNoControlSol ω₀ ω ψ_a ψ_b` solves Schrödinger's equation for the
unforced (`E = 0`) RWA-frame Rabi Hamiltonian. -/
theorem isSchrodingerSol_rabiRwaNoControlSol (ω₀ ω : ℝ) (ψ_a ψ_b : ℂ) :
    IsSchrodingerSol (fun _ ↦ rabiRwaHamiltonian ω₀ 0 ω)
      (rabiRwaNoControlSol ω₀ ω ψ_a ψ_b) ![ψ_a, ψ_b] := by
  have hH : (fun _ : ℝ ↦ rabiRwaHamiltonian ω₀ 0 ω) =
      fun _ : ℝ ↦ (((ω₀ - ω : ℝ) : ℂ) / 2) • pauliZ := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp
  rw [hH]; exact isSchrodingerSol_pauliZ_smul (ω₀ - ω) ψ_a ψ_b

/-- Opposite-sign unforced (`E = 0`) laboratory-frame expression
$[e^{\mathrm{i}\omega_0 t / 2}\psi_a,\, e^{-\mathrm{i}\omega_0 t / 2}\psi_b]^T$, which appeared
in `arXiv:2607.13580v1` before the authors corrected the exponent signs in `arXiv:2607.13580v2`. -/
noncomputable def rabiPrintedLabNoControl (ω₀ : ℝ) (ψ_a ψ_b : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_a,
    Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_b]

/-- Unfolding lemma for `Papers.arxiv_2607_13580.rabiPrintedLabNoControl`. -/
theorem rabiPrintedLabNoControl_def (ω₀ : ℝ) (ψ_a ψ_b : ℂ) :
    rabiPrintedLabNoControl ω₀ ψ_a ψ_b = fun t : ℝ ↦
      ![Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_a,
        Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_b] := rfl

@[simp]
theorem rabiPrintedLabNoControl_apply (ω₀ : ℝ) (ψ_a ψ_b : ℂ) (t : ℝ) :
    rabiPrintedLabNoControl ω₀ ψ_a ψ_b t =
      ![Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_a,
        Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ) / 2) * ψ_b] := rfl

/-- Opposite-sign unforced (`E = 0`) RWA-frame expression
$[e^{\mathrm{i}\Delta t / 2}\psi_a,\, e^{-\mathrm{i}\Delta t / 2}\psi_b]^T$, which appeared in
`arXiv:2607.13580v1` before the authors corrected the exponent signs in `arXiv:2607.13580v2`. -/
noncomputable def rabiPrintedRwaNoControl (ω₀ ω : ℝ) (ψ_a ψ_b : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_a,
    Complex.exp (-Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_b]

/-- Unfolding lemma for `Papers.arxiv_2607_13580.rabiPrintedRwaNoControl`. -/
theorem rabiPrintedRwaNoControl_def (ω₀ ω : ℝ) (ψ_a ψ_b : ℂ) :
    rabiPrintedRwaNoControl ω₀ ω ψ_a ψ_b = fun t : ℝ ↦
      ![Complex.exp (Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_a,
        Complex.exp (-Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_b] := rfl

@[simp]
theorem rabiPrintedRwaNoControl_apply (ω₀ ω : ℝ) (ψ_a ψ_b : ℂ) (t : ℝ) :
    rabiPrintedRwaNoControl ω₀ ω ψ_a ψ_b t =
      ![Complex.exp (Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_a,
        Complex.exp (-Complex.I * ((ω₀ - ω : ℝ) : ℂ) * (t : ℂ) / 2) * ψ_b] := rfl

private lemma not_isSchrodingerSol_printed_pauliZ {Ω : ℝ} (hΩ : Ω ≠ 0) :
    ¬ IsSchrodingerSol (fun _ : ℝ ↦ ((Ω : ℂ) / 2) • pauliZ)
      (fun t : ℝ ↦ ![Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ) / 2) * 1,
        Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ) / 2) * 0])
      ![1, 0] := by
  rintro ⟨_, hderiv⟩
  have h0 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((Complex.I * (Ω : ℂ) / 2) * (s : ℂ)))
      (-Complex.I * (Ω : ℂ) / 2) 0 := by
    refine (((hasDerivAt_pi.mp (hderiv 0)) 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Matrix.cons_val_zero, mul_one]; ring_nf
    · simp only [Pi.smul_apply, smul_eq_mul, mulVec, pauliZ_eq, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero]
      ring_nf
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((Complex.I * (Ω : ℂ) / 2) * (s : ℂ)))
      (Complex.I * (Ω : ℂ) / 2) 0 := by
    simpa using hasDerivAt_cexp_const_mul (Complex.I * (Ω : ℂ) / 2) 0
  have him := congr_arg Complex.im (hexp.unique h0)
  simp only [Complex.div_ofNat_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Complex.neg_im] at him
  exact hΩ (by linarith)

/-- Sign-inversion check showing that the opposite-sign unforced laboratory-frame expression
`rabiPrintedLabNoControl` (from `arXiv:2607.13580v1`, corrected in `v2`) does not satisfy
Schrödinger's equation for `ω₀ = 1`, `ω = 9 / 10`, and initial state `![1, 0]`. -/
theorem rabi_printed_lab_no_control_counterexample :
    ¬ IsSchrodingerSol (rabiLabHamiltonian 1 0 (9 / 10))
      (rabiPrintedLabNoControl 1 1 0) ![1, 0] := by
  have hH : rabiLabHamiltonian 1 0 (9 / 10) = fun _ : ℝ ↦ (((1 : ℝ) : ℂ) / 2) • pauliZ := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp
  rw [hH]; exact not_isSchrodingerSol_printed_pauliZ one_ne_zero

/-- Sign-inversion check showing that the opposite-sign unforced RWA-frame expression
`rabiPrintedRwaNoControl` (from `arXiv:2607.13580v1`, corrected in `v2`) does not satisfy
Schrödinger's equation for `ω₀ = 1`, `ω = 9 / 10`, and initial state `![1, 0]`. -/
theorem rabi_printed_rwa_no_control_counterexample :
    ¬ IsSchrodingerSol (fun _ ↦ rabiRwaHamiltonian 1 0 (9 / 10))
      (rabiPrintedRwaNoControl 1 (9 / 10) 1 0) ![1, 0] := by
  have hH : (fun _ : ℝ ↦ rabiRwaHamiltonian 1 0 (9 / 10)) =
      fun _ : ℝ ↦ (((1 - 9 / 10 : ℝ) : ℂ) / 2) • pauliZ := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp
  rw [hH]; exact not_isSchrodingerSol_printed_pauliZ (by norm_num)

/-- Rabi oscillator benchmark transition frequency $\omega_0 = 1$ (Section 4.1). -/
def rabiExperimentFreq₀ : ℝ := 1

private lemma rabiExperimentFreq₀_def : rabiExperimentFreq₀ = 1 := rfl

/-- Rabi oscillator benchmark drive frequency $\omega = 0.9 = 9 / 10$ (Section 4.1). -/
noncomputable def rabiExperimentDriveFreq : ℝ := 9 / 10

private lemma rabiExperimentDriveFreq_def : rabiExperimentDriveFreq = 9 / 10 := rfl

/-- Rabi oscillator benchmark drive amplitude $E = 0.01 = 1 / 100$ (Section 4.1). -/
noncomputable def rabiExperimentDriveAmp : ℝ := 1 / 100

private lemma rabiExperimentDriveAmp_def : rabiExperimentDriveAmp = 1 / 100 := rfl

/-- Rabi oscillator benchmark simulation duration $T = 200\pi / \omega_0 = 200\pi$ (Section 4.1). -/
noncomputable def rabiExperimentDuration : ℝ := 200 * Real.pi

private lemma rabiExperimentDuration_def : rabiExperimentDuration = 200 * Real.pi := rfl

/-! ### 3. Multi-Qudit Dispersive Kerr System and 3-Subsystem CNOT Witness -/

/-- Single-mode bosonic lowering operator $L_n \in \mathbb{C}^{n \times n}$ with superdiagonal
entries $(L_n)_{k, k+1} = \sqrt{k + 1}$ (zero-indexed: $(L_n)_{i, j} = \sqrt{j}$ when
$i + 1 = j$, and $0$ otherwise). -/
noncomputable def singleModeLowering (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) + 1 = (j : ℕ) then (Real.sqrt (j : ℕ) : ℂ) else 0

/-- Unfolding lemma for `Papers.arxiv_2607_13580.singleModeLowering`. -/
theorem singleModeLowering_def (n : ℕ) :
    singleModeLowering n =
      Matrix.of fun (i j : Fin n) ↦
        if (i : ℕ) + 1 = (j : ℕ) then (Real.sqrt (j : ℕ) : ℂ) else 0 := rfl

@[simp]
theorem singleModeLowering_apply (n : ℕ) (i j : Fin n) :
    singleModeLowering n i j =
      if (i : ℕ) + 1 = (j : ℕ) then (Real.sqrt (j : ℕ) : ℂ) else 0 := rfl

private lemma singleModeLowering_conjTranspose_mul_self (n : ℕ) :
    (singleModeLowering n)ᴴ * singleModeLowering n =
      Matrix.diagonal (fun i : Fin n ↦ (i : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · rw [hi0, Nat.cast_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hi0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      let k₀ : Fin n := ⟨m, Nat.lt_of_succ_lt (hm ▸ i.isLt)⟩
      have hk₀ : (k₀ : ℕ) + 1 = (i : ℕ) := hm.symm
      rw [Finset.sum_eq_single (M := ℂ) k₀]
      · simp only [Matrix.conjTranspose_apply, singleModeLowering_apply, hk₀, ↓reduceIte,
          star_def, Complex.conj_ofReal]
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (i : ℕ))
      · intro k _ hk
        have hkne : (k : ℕ) + 1 ≠ (i : ℕ) := fun h ↦ hk (Fin.ext (Nat.succ.inj (h.trans hk₀.symm)))
        simp only [Matrix.conjTranspose_apply, singleModeLowering_apply, hkne, ↓reduceIte,
          star_zero, zero_mul]
      · intro hk0_mem; exact absurd (Finset.mem_univ k₀) hk0_mem
  · simp only [hij, ↓reduceIte]
    have hij_val : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : (k : ℕ) + 1 = (i : ℕ)
    · simp only [Matrix.conjTranspose_apply, singleModeLowering_apply, hki, ↓reduceIte, hij_val,
        mul_zero]
    · simp only [Matrix.conjTranspose_apply, singleModeLowering_apply, hki, ↓reduceIte,
        star_zero, zero_mul]

private lemma singleModeLowering_selfKerr (n : ℕ) :
    (singleModeLowering n)ᴴ * (singleModeLowering n)ᴴ *
        singleModeLowering n * singleModeLowering n =
      Matrix.diagonal (fun i : Fin n ↦ (i : ℂ) * ((i : ℂ) - 1)) := by
  have hsq : ∀ a b : Fin n, (singleModeLowering n * singleModeLowering n) a b =
      if (a : ℕ) + 2 = (b : ℕ) then
        (Real.sqrt ((a : ℕ) + 1) : ℂ) * (Real.sqrt (b : ℕ) : ℂ) else 0 := by
    intro a b
    rw [Matrix.mul_apply]
    split_ifs with hab
    · let m₀ : Fin n := ⟨(a : ℕ) + 1, by omega⟩
      rw [Finset.sum_eq_single (M := ℂ) m₀]
      · have hm₀b : (m₀ : ℕ) + 1 = (b : ℕ) := hab
        simp only [singleModeLowering_apply, m₀, ↓reduceIte, hm₀b, Nat.cast_add, Nat.cast_one]
      · intro m _ hm
        have ham : (a : ℕ) + 1 ≠ (m : ℕ) := fun h ↦ hm (Fin.ext h.symm)
        simp only [singleModeLowering_apply, ham, ↓reduceIte, zero_mul]
      · intro hm0_mem; exact absurd (Finset.mem_univ m₀) hm0_mem
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases ham : (a : ℕ) + 1 = (m : ℕ)
      · have hmb : (m : ℕ) + 1 ≠ (b : ℕ) := fun h ↦ hab (by omega)
        simp only [singleModeLowering_apply, ham, ↓reduceIte, hmb, mul_zero]
      · simp only [singleModeLowering_apply, ham, ↓reduceIte, zero_mul]
  have hassoc : (singleModeLowering n)ᴴ * (singleModeLowering n)ᴴ *
      singleModeLowering n * singleModeLowering n =
      (singleModeLowering n * singleModeLowering n)ᴴ *
        (singleModeLowering n * singleModeLowering n) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc]
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rcases lt_or_ge (i : ℕ) 2 with hi2 | hi2
    · have h0 : ∀ k : Fin n, (k : ℕ) + 2 ≠ (i : ℕ) := fun k h ↦ by omega
      have hval : (i : ℂ) * ((i : ℂ) - 1) = 0 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hi1 | hi1
        · have hi0 : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi1
          simp [hi0]
        · simp [hi1]
      rw [hval]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp only [Matrix.conjTranspose_apply, hsq k i, h0 k, ↓reduceIte, star_zero, zero_mul]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi2
      let k₀ : Fin n := ⟨m, by omega⟩
      have hk₀ : (k₀ : ℕ) + 2 = (i : ℕ) := hm.symm
      rw [Finset.sum_eq_single (M := ℂ) k₀]
      · simp only [Matrix.conjTranspose_apply, hsq k₀ i, hk₀, ↓reduceIte, star_mul',
          star_def, Complex.conj_ofReal]
        have h1 : (Real.sqrt ((k₀ : ℕ) + 1) : ℂ) * (Real.sqrt ((k₀ : ℕ) + 1) : ℂ) =
            (i : ℂ) - 1 := by
          have hr : Real.sqrt ((k₀ : ℕ) + 1) * Real.sqrt ((k₀ : ℕ) + 1) = ((k₀ : ℕ) + 1 : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          have hsub : ((k₀ : ℕ) + 1 : ℂ) = (i : ℂ) - 1 := by
            exact_mod_cast (by omega : ((k₀ : ℕ) + 1 : ℤ) = (i : ℤ) - 1)
          exact (by exact_mod_cast hr :
            (Real.sqrt ((k₀ : ℕ) + 1) : ℂ) * (Real.sqrt ((k₀ : ℕ) + 1) : ℂ) =
              ((k₀ : ℕ) + 1 : ℂ)).trans hsub
        have h2 : (Real.sqrt (i : ℕ) : ℂ) * (Real.sqrt (i : ℕ) : ℂ) = (i : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (i : ℕ))
        calc
          (Real.sqrt ((k₀ : ℕ) + 1) : ℂ) * (Real.sqrt (i : ℕ) : ℂ) *
              ((Real.sqrt ((k₀ : ℕ) + 1) : ℂ) * (Real.sqrt (i : ℕ) : ℂ))
            = ((Real.sqrt (i : ℕ) : ℂ) * (Real.sqrt (i : ℕ) : ℂ)) *
                ((Real.sqrt ((k₀ : ℕ) + 1) : ℂ) * (Real.sqrt ((k₀ : ℕ) + 1) : ℂ)) := by ring
          _ = (i : ℂ) * ((i : ℂ) - 1) := by rw [h2, h1]
      · intro k _ hk
        have hkne : (k : ℕ) + 2 ≠ (i : ℕ) := fun h ↦ hk (Fin.ext (by omega))
        simp only [Matrix.conjTranspose_apply, hsq k i, hkne, ↓reduceIte, star_zero, zero_mul]
      · intro hk0_mem; exact absurd (Finset.mem_univ k₀) hk0_mem
  · simp only [hij, ↓reduceIte]
    have hij_val : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : (k : ℕ) + 2 = (i : ℕ)
    · simp only [Matrix.conjTranspose_apply, hsq k i, hsq k j, hki, ↓reduceIte, hij_val, mul_zero]
    · simp only [Matrix.conjTranspose_apply, hsq k i, hki, ↓reduceIte, star_zero, zero_mul]

private noncomputable def kronPi {nQ : ℕ} (levels : Fin nQ → ℕ)
    (F : ∀ r : Fin nQ, Matrix (Fin (levels r)) (Fin (levels r)) ℂ) :
    Matrix (∀ r, Fin (levels r)) (∀ r, Fin (levels r)) ℂ :=
  Matrix.of fun i j ↦ ∏ r : Fin nQ, F r (i r) (j r)

private lemma kronPi_mul {nQ : ℕ} (levels : Fin nQ → ℕ)
    (F G : ∀ r : Fin nQ, Matrix (Fin (levels r)) (Fin (levels r)) ℂ) :
    kronPi levels F * kronPi levels G = kronPi levels (fun r ↦ F r * G r) := by
  ext i j
  simp only [kronPi, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun r k ↦ F r (i r) k * G r k (j r))).symm

private lemma kronPi_conjTranspose {nQ : ℕ} (levels : Fin nQ → ℕ)
    (F : ∀ r : Fin nQ, Matrix (Fin (levels r)) (Fin (levels r)) ℂ) :
    (kronPi levels F)ᴴ = kronPi levels (fun r ↦ (F r)ᴴ) := by
  ext i j; simp [kronPi, star_prod]

private lemma kronPi_diagonal {nQ : ℕ} (levels : Fin nQ → ℕ)
    (d : ∀ r : Fin nQ, Fin (levels r) → ℂ) :
    kronPi levels (fun r ↦ Matrix.diagonal (d r)) =
      Matrix.diagonal (fun i : ∀ r, Fin (levels r) ↦ ∏ r : Fin nQ, d r (i r)) := by
  ext i j; simp [kronPi, Matrix.diagonal_apply, Finset.prod_ite_zero, funext_iff]

/-- Subsystem lowering operator
$a_q = I_{n_{N_Q}} \otimes \cdots \otimes L_{n_q} \otimes \cdots \otimes I_{n_1}$ acting on the
multi-qudit Hilbert space indexed by `∀ r, Fin (levels r)`. -/
noncomputable def quditLowering {nQ : ℕ} (levels : Fin nQ → ℕ) (q : Fin nQ) :
    Matrix (∀ r, Fin (levels r)) (∀ r, Fin (levels r)) ℂ :=
  Matrix.of fun i j ↦ ∏ r : Fin nQ,
    (Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
      q (singleModeLowering (levels q)) r) (i r) (j r)

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditLowering`. -/
theorem quditLowering_def {nQ : ℕ} (levels : Fin nQ → ℕ) (q : Fin nQ) :
    quditLowering levels q = Matrix.of fun i j ↦ ∏ r : Fin nQ,
      (Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
        q (singleModeLowering (levels q)) r) (i r) (j r) := rfl

@[simp]
theorem quditLowering_apply {nQ : ℕ} (levels : Fin nQ → ℕ) (q : Fin nQ)
    (i j : ∀ r, Fin (levels r)) :
    quditLowering levels q i j =
      if ∀ r, r ≠ q → i r = j r then singleModeLowering (levels q) (i q) (j q) else 0 := by
  rw [quditLowering_def, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.prod_eq_single q]
    · simp
    · intro r _ hrq; simp [Function.update_of_ne hrq, h r hrq]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · push Not at h
    obtain ⟨r, hrq, hij⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    simp [Function.update_of_ne hrq, hij]

private lemma quditLowering_eq_kronPi {nQ : ℕ} (levels : Fin nQ → ℕ) (q : Fin nQ) :
    quditLowering levels q = kronPi levels
      (Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
        q (singleModeLowering (levels q))) := rfl

private lemma kronPi_update_comm {nQ : ℕ} (levels : Fin nQ → ℕ) {p q : Fin nQ} (hpq : p ≠ q)
    (A : Matrix (Fin (levels p)) (Fin (levels p)) ℂ)
    (B : Matrix (Fin (levels q)) (Fin (levels q)) ℂ) :
    kronPi levels (Function.update
        (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ)) p A) *
      kronPi levels (Function.update
        (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ)) q B) =
    kronPi levels (Function.update
        (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ)) q B) *
      kronPi levels (Function.update
        (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ)) p A) := by
  simp only [kronPi_mul]; congr 1; ext r
  by_cases hrp : r = p
  · subst hrp; simp [Function.update_of_ne hpq]
  · by_cases hrq : r = q
    · subst hrq; simp [Function.update_of_ne hpq.symm]
    · simp [Function.update_of_ne hrp, Function.update_of_ne hrq]

/-- Lowering operators on distinct subsystems commute: $a_p a_q = a_q a_p$ for $p \ne q$. -/
theorem quditLowering_commute_of_ne {nQ : ℕ} (levels : Fin nQ → ℕ) {p q : Fin nQ}
    (hpq : p ≠ q) :
    quditLowering levels p * quditLowering levels q =
      quditLowering levels q * quditLowering levels p :=
  kronPi_update_comm levels hpq (singleModeLowering (levels p)) (singleModeLowering (levels q))

/-- Lowering and raising operators on distinct subsystems commute:
$a_p a_q^\dagger = a_q^\dagger a_p$ for $p \ne q$. -/
theorem quditLowering_adjoint_commute_of_ne {nQ : ℕ} (levels : Fin nQ → ℕ) {p q : Fin nQ}
    (hpq : p ≠ q) :
    quditLowering levels p * (quditLowering levels q)ᴴ =
      (quditLowering levels q)ᴴ * quditLowering levels p := by
  simp only [quditLowering_eq_kronPi, kronPi_conjTranspose]
  have hupd :
      (fun r : Fin nQ ↦
        (Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
          q (singleModeLowering (levels q)) r)ᴴ) =
      Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
        q (singleModeLowering (levels q))ᴴ := by
    funext r
    by_cases hrq : r = q
    · subst hrq; simp
    · simp [Function.update_of_ne hrq, Matrix.conjTranspose_one]
  rw [hupd]
  exact kronPi_update_comm levels hpq (singleModeLowering (levels p))
    (singleModeLowering (levels q))ᴴ

/-- The number operator $a_q^\dagger a_q$ of subsystem $q$ is diagonal in the computational basis
with diagonal entry $(i_q : \mathbb{C})$. -/
theorem quditNumber_eq_diagonal {nQ : ℕ} (levels : Fin nQ → ℕ) (q : Fin nQ) :
    (quditLowering levels q)ᴴ * quditLowering levels q =
      Matrix.diagonal (fun i : ∀ r, Fin (levels r) ↦ (i q : ℂ)) := by
  rw [quditLowering_eq_kronPi, kronPi_conjTranspose, kronPi_mul]
  have hfac : (fun r : Fin nQ ↦
      (Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
        q (singleModeLowering (levels q)) r)ᴴ *
      Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
        q (singleModeLowering (levels q)) r) =
      fun r : Fin nQ ↦ Matrix.diagonal
        (Function.update (fun r ↦ (fun _ : Fin (levels r) ↦ (1 : ℂ)))
          q (fun k : Fin (levels q) ↦ (k : ℂ)) r) := by
    ext r; by_cases hrq : r = q
    · subst hrq; simp [singleModeLowering_conjTranspose_mul_self]
    · simp [Function.update_of_ne hrq]
  rw [hfac, kronPi_diagonal]; congr 1; ext i
  rw [Finset.prod_eq_single q] <;> simp_all [Function.update_of_ne]

/-- The self-Kerr operator $a_q^\dagger a_q^\dagger a_q a_q$ of subsystem $q$ is diagonal in the
computational basis with diagonal entry $i_q (i_q - 1)$. -/
theorem quditSelfKerr_eq_diagonal {nQ : ℕ} (levels : Fin nQ → ℕ) (q : Fin nQ) :
    (quditLowering levels q)ᴴ * (quditLowering levels q)ᴴ *
        quditLowering levels q * quditLowering levels q =
      Matrix.diagonal (fun i : ∀ r, Fin (levels r) ↦ (i q : ℂ) * ((i q : ℂ) - 1)) := by
  rw [quditLowering_eq_kronPi, kronPi_conjTranspose, kronPi_mul, kronPi_mul, kronPi_mul]
  have hfac : (fun r : Fin nQ ↦
      (Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
        q (singleModeLowering (levels q)) r)ᴴ *
      (Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
        q (singleModeLowering (levels q)) r)ᴴ *
      Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
        q (singleModeLowering (levels q)) r *
      Function.update (fun r ↦ (1 : Matrix (Fin (levels r)) (Fin (levels r)) ℂ))
        q (singleModeLowering (levels q)) r) =
      fun r : Fin nQ ↦ Matrix.diagonal
        (Function.update (fun r ↦ (fun _ : Fin (levels r) ↦ (1 : ℂ)))
          q (fun k : Fin (levels q) ↦ (k : ℂ) * ((k : ℂ) - 1)) r) := by
    ext r; by_cases hrq : r = q
    · subst hrq; simp [singleModeLowering_selfKerr]
    · simp [Function.update_of_ne hrq]
  rw [hfac, kronPi_diagonal]; congr 1; ext i
  rw [Finset.prod_eq_single q] <;> simp_all [Function.update_of_ne]

/-- The cross-Kerr operator $a_p^\dagger a_p a_q^\dagger a_q$ for $p \ne q$ is diagonal in the
computational basis with diagonal entry $i_p i_q$. -/
theorem quditCrossKerr_eq_diagonal {nQ : ℕ} (levels : Fin nQ → ℕ) {p q : Fin nQ}
    (_hpq : p ≠ q) :
    (quditLowering levels p)ᴴ * quditLowering levels p *
        (quditLowering levels q)ᴴ * quditLowering levels q =
      Matrix.diagonal (fun i : ∀ r, Fin (levels r) ↦ (i p : ℂ) * (i q : ℂ)) := by
  rw [Matrix.mul_assoc, quditNumber_eq_diagonal levels p, quditNumber_eq_diagonal levels q,
    Matrix.diagonal_mul_diagonal]

/-- Laboratory-frame drift Hamiltonian for `nQ` coupled transmon qudits in the dispersive limit:
$H_d = \sum_{q} \left(\omega_q a_q^\dagger a_q - \frac{\xi_q}{2} a_q^\dagger a_q^\dagger a_q a_q
- \sum_{p > q} \xi_{pq} a_p^\dagger a_p a_q^\dagger a_q\right)$. -/
noncomputable def quditLabDriftHamiltonian {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) :
    Matrix (∀ r, Fin (levels r)) (∀ r, Fin (levels r)) ℂ :=
  ∑ q : Fin nQ,
    ((ω q : ℂ) • ((quditLowering levels q)ᴴ * quditLowering levels q) -
      (ξ q / 2 : ℂ) • ((quditLowering levels q)ᴴ * (quditLowering levels q)ᴴ *
        quditLowering levels q * quditLowering levels q) -
      ∑ p ∈ Finset.univ.filter (fun p : Fin nQ ↦ q < p),
        (ξ_cross p q : ℂ) • ((quditLowering levels p)ᴴ * quditLowering levels p *
          (quditLowering levels q)ᴴ * quditLowering levels q))

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditLabDriftHamiltonian`. -/
theorem quditLabDriftHamiltonian_def {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) :
    quditLabDriftHamiltonian levels ω ξ ξ_cross = ∑ q : Fin nQ,
      ((ω q : ℂ) • ((quditLowering levels q)ᴴ * quditLowering levels q) -
        (ξ q / 2 : ℂ) • ((quditLowering levels q)ᴴ * (quditLowering levels q)ᴴ *
          quditLowering levels q * quditLowering levels q) -
        ∑ p ∈ Finset.univ.filter (fun p : Fin nQ ↦ q < p),
          (ξ_cross p q : ℂ) • ((quditLowering levels p)ᴴ * quditLowering levels p *
            (quditLowering levels q)ᴴ * quditLowering levels q)) := rfl

private noncomputable def quditLabDriftDiag {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) (i : ∀ r, Fin (levels r)) : ℂ :=
  ∑ q : Fin nQ, ((ω q : ℂ) * (i q : ℂ) - (ξ q / 2 : ℂ) * ((i q : ℂ) * ((i q : ℂ) - 1)) -
    ∑ p ∈ Finset.univ.filter (fun p : Fin nQ ↦ q < p), (ξ_cross p q : ℂ) * ((i p : ℂ) * (i q : ℂ)))

private lemma quditLabDriftHamiltonian_eq_diagonal {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) :
    quditLabDriftHamiltonian levels ω ξ ξ_cross =
      Matrix.diagonal (quditLabDriftDiag levels ω ξ ξ_cross) := by
  rw [quditLabDriftHamiltonian_def]
  ext i j
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hcross : ∀ q : Fin nQ,
      ∑ p ∈ Finset.univ.filter (fun p : Fin nQ ↦ q < p), (ξ_cross p q : ℂ) *
        (((quditLowering levels p)ᴴ * quditLowering levels p *
          (quditLowering levels q)ᴴ * quditLowering levels q) i j) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin nQ ↦ q < p), (ξ_cross p q : ℂ) *
        Matrix.diagonal (fun k : ∀ r, Fin (levels r) ↦ (k p : ℂ) * (k q : ℂ)) i j := by
    intro q; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [quditCrossKerr_eq_diagonal levels (ne_of_gt (Finset.mem_filter.mp hp).2)]
  simp_rw [hcross]
  simp only [quditNumber_eq_diagonal, quditSelfKerr_eq_diagonal, Matrix.diagonal_apply,
    quditLabDriftDiag]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp]
theorem quditLabDriftHamiltonian_apply {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) (i j : ∀ r, Fin (levels r)) :
    quditLabDriftHamiltonian levels ω ξ ξ_cross i j =
      Matrix.diagonal (fun k : ∀ r, Fin (levels r) ↦ ∑ q : Fin nQ,
        ((ω q : ℂ) * (k q : ℂ) - (ξ q / 2 : ℂ) * ((k q : ℂ) * ((k q : ℂ) - 1)) -
          ∑ p ∈ Finset.univ.filter (fun p : Fin nQ ↦ q < p),
            (ξ_cross p q : ℂ) * ((k p : ℂ) * (k q : ℂ)))) i j := by
  rw [quditLabDriftHamiltonian_eq_diagonal]; rfl

/-- The multi-qudit dispersive drift Hamiltonian `quditLabDriftHamiltonian` is Hermitian. -/
theorem isHermitian_quditLabDriftHamiltonian {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) :
    (quditLabDriftHamiltonian levels ω ξ ξ_cross).IsHermitian := by
  rw [quditLabDriftHamiltonian_eq_diagonal]
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
  rw [Pi.star_apply, star_def, Complex.conj_eq_iff_im]; simp [quditLabDriftDiag]

/-- Lab-frame microwave control pulse $c_q(t) = d_q(t) e^{\mathrm{i}\omega_q t} +
\overline{d_q(t)} e^{-\mathrm{i}\omega_q t}$ with $d_q(t) = c_{I,q}(t) + \mathrm{i} c_{Q,q}(t)$. -/
noncomputable def quditControlPulse {nQ : ℕ} (ω : Fin nQ → ℝ)
    (c_I c_Q : Fin nQ → ℝ → ℝ) (q : Fin nQ) (t : ℝ) : ℂ :=
  ((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) * Complex.exp (Complex.I * (ω q : ℂ) * (t : ℂ)) +
    star ((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
      Complex.exp (-Complex.I * (ω q : ℂ) * (t : ℂ))

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditControlPulse`. -/
theorem quditControlPulse_def {nQ : ℕ} (ω : Fin nQ → ℝ)
    (c_I c_Q : Fin nQ → ℝ → ℝ) (q : Fin nQ) :
    quditControlPulse ω c_I c_Q q = fun t : ℝ ↦
      ((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
          Complex.exp (Complex.I * (ω q : ℂ) * (t : ℂ)) +
        star ((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
          Complex.exp (-Complex.I * (ω q : ℂ) * (t : ℂ)) := rfl

@[simp]
theorem quditControlPulse_apply {nQ : ℕ} (ω : Fin nQ → ℝ)
    (c_I c_Q : Fin nQ → ℝ → ℝ) (q : Fin nQ) (t : ℝ) :
    quditControlPulse ω c_I c_Q q t =
      ((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
          Complex.exp (Complex.I * (ω q : ℂ) * (t : ℂ)) +
        star ((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
          Complex.exp (-Complex.I * (ω q : ℂ) * (t : ℂ)) := rfl

private lemma isSelfAdjoint_quditControlPulse {nQ : ℕ} (ω : Fin nQ → ℝ)
    (c_I c_Q : Fin nQ → ℝ → ℝ) (q : Fin nQ) (t : ℝ) :
    IsSelfAdjoint (quditControlPulse ω c_I c_Q q t) := by
  rw [quditControlPulse_apply]
  have hexp : star (Complex.exp (Complex.I * (ω q : ℂ) * (t : ℂ))) =
      Complex.exp (-Complex.I * (ω q : ℂ) * (t : ℂ)) := by
    rw [star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]
  rw [← hexp, ← star_mul']
  exact IsSelfAdjoint.add_star_self _

/-- Laboratory-frame control Hamiltonian
$H_c(t) = \sum_{q} c_q(t)(a_q + a_q^\dagger)$ for `nQ` coupled transmon qudits. -/
noncomputable def quditLabControlHamiltonian {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    Matrix (∀ r, Fin (levels r)) (∀ r, Fin (levels r)) ℂ :=
  ∑ q : Fin nQ,
    quditControlPulse ω c_I c_Q q t • (quditLowering levels q + (quditLowering levels q)ᴴ)

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditLabControlHamiltonian`. -/
theorem quditLabControlHamiltonian_def {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) :
    quditLabControlHamiltonian levels ω c_I c_Q = fun t : ℝ ↦ ∑ q : Fin nQ,
      quditControlPulse ω c_I c_Q q t • (quditLowering levels q + (quditLowering levels q)ᴴ) := rfl

@[simp]
theorem quditLabControlHamiltonian_apply {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    quditLabControlHamiltonian levels ω c_I c_Q t = ∑ q : Fin nQ,
      quditControlPulse ω c_I c_Q q t • (quditLowering levels q + (quditLowering levels q)ᴴ) := rfl

/-- The multi-qudit laboratory-frame control Hamiltonian `quditLabControlHamiltonian` is Hermitian
when `c_I q t` and `c_Q q t` are real. -/
theorem isHermitian_quditLabControlHamiltonian {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    (quditLabControlHamiltonian levels ω c_I c_Q t).IsHermitian := by
  rw [quditLabControlHamiltonian_apply]
  exact isHermitian_finset_sum Finset.univ _ fun q _ ↦
    (Matrix.isHermitian_add_transpose_self (quditLowering levels q)).smul
      (isSelfAdjoint_quditControlPulse ω c_I c_Q q t)

/-- Rotating-frame unitary transformation
$U(t) = \mathrm{diag}\bigl(i \mapsto \exp(\mathrm{i} t \sum_q \omega_q i_q)\bigr) =
\exp\bigl(\mathrm{i} t \sum_q \omega_q a_q^\dagger a_q\bigr)$. -/
noncomputable def quditRotatingUnitary {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (t : ℝ) :
    Matrix (∀ r, Fin (levels r)) (∀ r, Fin (levels r)) ℂ :=
  Matrix.diagonal fun i ↦
    Complex.exp (Complex.I * (t : ℂ) * ∑ q : Fin nQ, (ω q : ℂ) * (i q : ℂ))

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditRotatingUnitary`. -/
theorem quditRotatingUnitary_def {nQ : ℕ} (levels : Fin nQ → ℕ) (ω : Fin nQ → ℝ) (t : ℝ) :
    quditRotatingUnitary levels ω t = Matrix.diagonal fun i ↦
      Complex.exp (Complex.I * (t : ℂ) * ∑ q : Fin nQ, (ω q : ℂ) * (i q : ℂ)) := rfl

@[simp]
theorem quditRotatingUnitary_apply {nQ : ℕ} (levels : Fin nQ → ℕ) (ω : Fin nQ → ℝ) (t : ℝ)
    (i j : ∀ r, Fin (levels r)) :
    quditRotatingUnitary levels ω t i j = Matrix.diagonal
      (fun k ↦ Complex.exp (Complex.I * (t : ℂ) * ∑ q : Fin nQ, (ω q : ℂ) * (k q : ℂ))) i j := rfl

/-- Exponential generator identity $U(t) = \exp(\mathrm{i} t \sum_q \omega_q a_q^\dagger a_q)$. -/
theorem quditRotatingUnitary_eq_exp {nQ : ℕ} (levels : Fin nQ → ℕ) (ω : Fin nQ → ℝ) (t : ℝ) :
    quditRotatingUnitary levels ω t =
      NormedSpace.exp ((Complex.I * (t : ℂ)) •
        ∑ q : Fin nQ, (ω q : ℂ) • ((quditLowering levels q)ᴴ * quditLowering levels q)) := by
  have hgen : (Complex.I * (t : ℂ)) •
      ∑ q : Fin nQ, (ω q : ℂ) • ((quditLowering levels q)ᴴ * quditLowering levels q) =
      Matrix.diagonal fun i : ∀ r, Fin (levels r) ↦
        Complex.I * (t : ℂ) * ∑ q : Fin nQ, (ω q : ℂ) * (i q : ℂ) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, quditNumber_eq_diagonal,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [Finset.mul_sum]
    · simp [hij]
  rw [hgen, Matrix.exp_diagonal, quditRotatingUnitary_def]
  congr 1; ext i
  have heval := NormedSpace.map_exp
    (Pi.evalRingHom (fun _ : (∀ r, Fin (levels r)) ↦ ℂ) i) (continuous_apply i)
    (fun k : ∀ r, Fin (levels r) ↦ Complex.I * (t : ℂ) * ∑ q : Fin nQ, (ω q : ℂ) * (k q : ℂ))
  simp only [Pi.evalRingHom_apply] at heval
  rw [heval, Complex.exp_eq_exp_ℂ]

/-- Unitarity identity $U(t) U(t)^\dagger = I$. -/
@[simp]
theorem quditRotatingUnitary_mul_conjTranspose {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (t : ℝ) :
    quditRotatingUnitary levels ω t * (quditRotatingUnitary levels ω t)ᴴ = 1 := by
  rw [quditRotatingUnitary_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, star_def, ← Complex.exp_conj]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← Complex.exp_add]
    have hzero : Complex.I * (t : ℂ) * (∑ q : Fin nQ, (ω q : ℂ) * (i q : ℂ)) +
        starRingEnd ℂ (Complex.I * (t : ℂ) * (∑ q : Fin nQ, (ω q : ℂ) * (i q : ℂ))) = 0 := by
      simp [mul_comm]
    rw [hzero, Complex.exp_zero]
  · simp [hij]

/-- Unitarity identity $U(t)^\dagger U(t) = I$. -/
@[simp]
theorem quditRotatingUnitary_conjTranspose_mul {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (t : ℝ) :
    (quditRotatingUnitary levels ω t)ᴴ * quditRotatingUnitary levels ω t = 1 := by
  have hcomm :
      (quditRotatingUnitary levels ω t)ᴴ * quditRotatingUnitary levels ω t =
        quditRotatingUnitary levels ω t * (quditRotatingUnitary levels ω t)ᴴ := by
    rw [quditRotatingUnitary_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  rw [hcomm, quditRotatingUnitary_mul_conjTranspose]

/-- Rotating-frame drift Hamiltonian
$\tilde{H}_d = -\sum_{q}\left(\frac{\xi_q}{2}a_q^\dagger a_q^\dagger a_q a_q
+ \sum_{p > q}\xi_{pq}a_p^\dagger a_p a_q^\dagger a_q\right)$. -/
noncomputable def quditRotatingDriftHamiltonian {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) :
    Matrix (∀ r, Fin (levels r)) (∀ r, Fin (levels r)) ℂ :=
  -∑ q : Fin nQ,
    ((ξ q / 2 : ℂ) • ((quditLowering levels q)ᴴ * (quditLowering levels q)ᴴ *
        quditLowering levels q * quditLowering levels q) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin nQ ↦ q < p),
        (ξ_cross p q : ℂ) • ((quditLowering levels p)ᴴ * quditLowering levels p *
          (quditLowering levels q)ᴴ * quditLowering levels q))

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditRotatingDriftHamiltonian`. -/
theorem quditRotatingDriftHamiltonian_def {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) :
    quditRotatingDriftHamiltonian levels ξ ξ_cross = -∑ q : Fin nQ,
      ((ξ q / 2 : ℂ) • ((quditLowering levels q)ᴴ * (quditLowering levels q)ᴴ *
          quditLowering levels q * quditLowering levels q) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin nQ ↦ q < p),
          (ξ_cross p q : ℂ) • ((quditLowering levels p)ᴴ * quditLowering levels p *
            (quditLowering levels q)ᴴ * quditLowering levels q)) := rfl

@[simp]
theorem quditRotatingDriftHamiltonian_apply {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) (i j : ∀ r, Fin (levels r)) :
    quditRotatingDriftHamiltonian levels ξ ξ_cross i j = (-∑ q : Fin nQ,
      ((ξ q / 2 : ℂ) • ((quditLowering levels q)ᴴ * (quditLowering levels q)ᴴ *
          quditLowering levels q * quditLowering levels q) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin nQ ↦ q < p),
          (ξ_cross p q : ℂ) • ((quditLowering levels p)ᴴ * quditLowering levels p *
            (quditLowering levels q)ᴴ * quditLowering levels q))) i j := rfl

/-- Rotating-frame control Hamiltonian
$\tilde{H}_c(t) = \sum_{q} \bigl(c_{I,q}(t)(a_q + a_q^\dagger) +
\mathrm{i} c_{Q,q}(t)(a_q - a_q^\dagger) + d_q(t) e^{2\mathrm{i}\omega_q t} a_q^\dagger +
\overline{d_q(t)} e^{-2\mathrm{i}\omega_q t} a_q\bigr)$. -/
noncomputable def quditRotatingControlHamiltonian {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    Matrix (∀ r, Fin (levels r)) (∀ r, Fin (levels r)) ℂ :=
  ∑ q : Fin nQ,
    ((c_I q t : ℂ) • (quditLowering levels q + (quditLowering levels q)ᴴ) +
      (Complex.I * (c_Q q t : ℂ)) • (quditLowering levels q - (quditLowering levels q)ᴴ) +
      (((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
          Complex.exp (2 * Complex.I * (ω q : ℂ) * (t : ℂ))) • (quditLowering levels q)ᴴ +
      (star ((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
          Complex.exp (-2 * Complex.I * (ω q : ℂ) * (t : ℂ))) • quditLowering levels q)

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditRotatingControlHamiltonian`. -/
theorem quditRotatingControlHamiltonian_def {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) :
    quditRotatingControlHamiltonian levels ω c_I c_Q = fun t : ℝ ↦ ∑ q : Fin nQ,
      ((c_I q t : ℂ) • (quditLowering levels q + (quditLowering levels q)ᴴ) +
        (Complex.I * (c_Q q t : ℂ)) • (quditLowering levels q - (quditLowering levels q)ᴴ) +
        (((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
            Complex.exp (2 * Complex.I * (ω q : ℂ) * (t : ℂ))) • (quditLowering levels q)ᴴ +
        (star ((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
            Complex.exp (-2 * Complex.I * (ω q : ℂ) * (t : ℂ))) • quditLowering levels q) := rfl

@[simp]
theorem quditRotatingControlHamiltonian_apply {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    quditRotatingControlHamiltonian levels ω c_I c_Q t = ∑ q : Fin nQ,
      ((c_I q t : ℂ) • (quditLowering levels q + (quditLowering levels q)ᴴ) +
        (Complex.I * (c_Q q t : ℂ)) • (quditLowering levels q - (quditLowering levels q)ᴴ) +
        (((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
            Complex.exp (2 * Complex.I * (ω q : ℂ) * (t : ℂ))) • (quditLowering levels q)ᴴ +
        (star ((c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)) *
            Complex.exp (-2 * Complex.I * (ω q : ℂ) * (t : ℂ))) • quditLowering levels q) := rfl

private lemma quditRotatingUnitary_mul_diagonal {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (t : ℝ) (d : (∀ r, Fin (levels r)) → ℂ) :
    quditRotatingUnitary levels ω t * Matrix.diagonal d *
        (quditRotatingUnitary levels ω t)ᴴ =
      Matrix.diagonal d := by
  have hcomm : quditRotatingUnitary levels ω t * Matrix.diagonal d =
      Matrix.diagonal d * quditRotatingUnitary levels ω t := by
    rw [quditRotatingUnitary_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  rw [hcomm, Matrix.mul_assoc, quditRotatingUnitary_mul_conjTranspose, Matrix.mul_one]

/-- Exact rotating-frame transformation of the multi-qudit drift Hamiltonian:
$U(t) H_d U(t)^\dagger - \sum_q \omega_q a_q^\dagger a_q = \tilde{H}_d$. -/
theorem quditRotatingFrame_drift_eq {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) (t : ℝ) :
    quditRotatingUnitary levels ω t *
        quditLabDriftHamiltonian levels ω ξ ξ_cross *
        (quditRotatingUnitary levels ω t)ᴴ -
      ∑ q : Fin nQ, (ω q : ℂ) • ((quditLowering levels q)ᴴ * quditLowering levels q) =
      quditRotatingDriftHamiltonian levels ξ ξ_cross := by
  rw [quditLabDriftHamiltonian_eq_diagonal, quditRotatingUnitary_mul_diagonal,
    ← quditLabDriftHamiltonian_eq_diagonal, quditLabDriftHamiltonian_def,
    quditRotatingDriftHamiltonian_def]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

private lemma quditRotatingUnitary_mul_lowering {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (q : Fin nQ) (t : ℝ) :
    quditRotatingUnitary levels ω t * quditLowering levels q *
        (quditRotatingUnitary levels ω t)ᴴ =
      Complex.exp (-Complex.I * (ω q : ℂ) * (t : ℂ)) • quditLowering levels q := by
  ext i j
  rw [quditRotatingUnitary_def, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
  by_cases hij : ∀ r, r ≠ q → i r = j r
  · have hite : (if ∀ r, r ≠ q → i r = j r then singleModeLowering (levels q) (i q) (j q) else 0) =
        singleModeLowering (levels q) (i q) (j q) := by split_ifs; rfl
    rw [quditLowering_apply, hite]
    simp only [singleModeLowering_apply]
    split_ifs with hstep
    · have hsum : (∑ r : Fin nQ, (ω r : ℂ) * (i r : ℂ)) -
          (∑ r : Fin nQ, (ω r : ℂ) * (j r : ℂ)) = -(ω q : ℂ) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q]
        · have hijq : (i q : ℂ) - (j q : ℂ) = -1 := by
            exact_mod_cast (by omega : ((i q : ℕ) : ℤ) - ((j q : ℕ) : ℤ) = -1)
          rw [← mul_sub, hijq, mul_neg_one]
        · intro r _ hrq; simp [hij r hrq]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      have hexp : Complex.exp (Complex.I * (t : ℂ) * ∑ r : Fin nQ, (ω r : ℂ) * (i r : ℂ)) *
          star (Complex.exp (Complex.I * (t : ℂ) * ∑ r : Fin nQ, (ω r : ℂ) * (j r : ℂ))) =
          Complex.exp (-Complex.I * (ω q : ℂ) * (t : ℂ)) := by
        rw [star_def, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        have hconj : starRingEnd ℂ
            (Complex.I * (t : ℂ) * ∑ r : Fin nQ, (ω r : ℂ) * (j r : ℂ)) =
            -(Complex.I * (t : ℂ) * ∑ r : Fin nQ, (ω r : ℂ) * (j r : ℂ)) := by simp [mul_comm]
        rw [hconj, ← sub_eq_add_neg, ← mul_sub, hsum]; ring
      calc
        Complex.exp (Complex.I * (t : ℂ) * ∑ r : Fin nQ, (ω r : ℂ) * (i r : ℂ)) *
            (Real.sqrt (j q : ℕ) : ℂ) *
            star (Complex.exp (Complex.I * (t : ℂ) * ∑ r : Fin nQ, (ω r : ℂ) * (j r : ℂ)))
          = (Complex.exp (Complex.I * (t : ℂ) * ∑ r : Fin nQ, (ω r : ℂ) * (i r : ℂ)) *
              star (Complex.exp (Complex.I * (t : ℂ) * ∑ r : Fin nQ, (ω r : ℂ) * (j r : ℂ)))) *
              (Real.sqrt (j q : ℕ) : ℂ) := by ring
        _ = Complex.exp (-Complex.I * (ω q : ℂ) * (t : ℂ)) * (Real.sqrt (j q : ℕ) : ℂ) := by
          rw [hexp]
    · simp
  · simp [quditLowering_apply, hij]

private lemma quditRotatingUnitary_mul_lowering_adjoint {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (q : Fin nQ) (t : ℝ) :
    quditRotatingUnitary levels ω t * (quditLowering levels q)ᴴ *
        (quditRotatingUnitary levels ω t)ᴴ =
      Complex.exp (Complex.I * (ω q : ℂ) * (t : ℂ)) • (quditLowering levels q)ᴴ := by
  have h := congr_arg Matrix.conjTranspose (quditRotatingUnitary_mul_lowering levels ω q t)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul] at h
  rw [← Matrix.mul_assoc] at h
  have hexp : star (Complex.exp (-Complex.I * (ω q : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * (ω q : ℂ) * (t : ℂ)) := by
    rw [star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]
  rwa [hexp] at h

/-- Exact rotating-frame transformation of the multi-qudit control Hamiltonian:
$U(t) H_c(t) U(t)^\dagger = \tilde{H}_c(t)$. -/
theorem quditRotatingFrame_control_eq {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    quditRotatingUnitary levels ω t *
        quditLabControlHamiltonian levels ω c_I c_Q t *
        (quditRotatingUnitary levels ω t)ᴴ =
      quditRotatingControlHamiltonian levels ω c_I c_Q t := by
  rw [quditLabControlHamiltonian_apply, quditRotatingControlHamiltonian_apply,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    quditRotatingUnitary_mul_lowering, quditRotatingUnitary_mul_lowering_adjoint]
  set a := quditLowering levels q
  set d : ℂ := (c_I q t : ℂ) + Complex.I * (c_Q q t : ℂ)
  set e1 := Complex.exp (Complex.I * (ω q : ℂ) * (t : ℂ))
  set e_1 := Complex.exp (-Complex.I * (ω q : ℂ) * (t : ℂ))
  set e2 := Complex.exp (2 * Complex.I * (ω q : ℂ) * (t : ℂ))
  set e_2 := Complex.exp (-2 * Complex.I * (ω q : ℂ) * (t : ℂ))
  have h1 : e1 * e_1 = 1 := by
    rw [← Complex.exp_add]
    have : Complex.I * (ω q : ℂ) * (t : ℂ) + -Complex.I * (ω q : ℂ) * (t : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have h2 : e1 * e1 = e2 := by rw [← Complex.exp_add]; congr 1; ring
  have h_2 : e_1 * e_1 = e_2 := by rw [← Complex.exp_add]; congr 1; ring
  have hd_add : d + star d = 2 * (c_I q t : ℂ) := by
    simp only [d, star_add, star_mul', star_def, Complex.conj_ofReal, Complex.conj_I]; ring
  have hd_sub : d - star d = 2 * Complex.I * (c_Q q t : ℂ) := by
    simp only [d, star_add, star_mul', star_def, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [quditControlPulse_apply]
  change (d * e1 + star d * e_1) • (e_1 • a + e1 • aᴴ) =
    (c_I q t : ℂ) • (a + aᴴ) + (Complex.I * (c_Q q t : ℂ)) • (a - aᴴ) +
      (d * e2) • aᴴ + (star d * e_2) • a
  have ha_coeff : (d * e1 + star d * e_1) * e_1 = d + star d * e_2 := by
    calc (d * e1 + star d * e_1) * e_1 = d * (e1 * e_1) + star d * (e_1 * e_1) := by ring
      _ = d + star d * e_2 := by rw [h1, h_2, mul_one]
  have haH_coeff : (d * e1 + star d * e_1) * e1 = d * e2 + star d := by
    calc (d * e1 + star d * e_1) * e1 = d * (e1 * e1) + star d * (e_1 * e1) := by ring
      _ = d * e2 + star d := by rw [h2, mul_comm e_1 e1, h1, mul_one]
  rw [smul_add, smul_smul, smul_smul, ha_coeff, haH_coeff]
  have hsplit : (d + star d * e_2) • a + (d * e2 + star d) • aᴴ =
      (d • a + star d • aᴴ) + (d * e2) • aᴴ + (star d * e_2) • a := by
    simp only [add_smul]; abel
  rw [hsplit]
  congr 2; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    d * a i j + star d * aᴴ i j
      = ((d + star d) / 2) * (a i j + aᴴ i j) + ((d - star d) / 2) * (a i j - aᴴ i j) := by ring
    _ = (c_I q t : ℂ) * (a i j + aᴴ i j) + Complex.I * (c_Q q t : ℂ) * (a i j - aᴴ i j) := by
        rw [hd_add, hd_sub]; ring

/-- Canonical tensor-product index flattening equivalence
`(∀ r, Fin (levels r)) ≃ Fin (∏ r, levels r)`. -/
def quditIndexEquiv : {nQ : ℕ} → (levels : Fin nQ → ℕ) →
    (∀ r, Fin (levels r)) ≃ Fin (∏ r, levels r)
  | 0, levels =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ r ↦ Fin.elim0 r
      left_inv := fun f ↦ funext fun r ↦ Fin.elim0 r
      right_inv := fun ⟨k, hk⟩ ↦ Fin.ext (by
        have h1 : (∏ r : Fin 0, levels r) = 1 := Finset.prod_empty
        omega) }
  | nQ + 1, levels =>
    let split : (∀ r : Fin (nQ + 1), Fin (levels r)) ≃
        (∀ r : Fin nQ, Fin (levels r.castSucc)) × Fin (levels (Fin.last nQ)) :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last nQ))
        invFun := fun p ↦ @Fin.snoc nQ (fun r ↦ Fin (levels r)) p.1 p.2
        left_inv := fun f ↦ @Fin.snoc_init_self nQ (fun r ↦ Fin (levels r)) f
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext
          (@Fin.init_snoc nQ (fun r ↦ Fin (levels r)) b a)
          (@Fin.snoc_last nQ (fun r ↦ Fin (levels r)) b a) }
    split.trans
      (((quditIndexEquiv (fun r ↦ levels r.castSucc)).prodCongr (Equiv.refl _)).trans
        (finProdFinEquiv.trans (finCongr (Fin.prod_univ_castSucc levels).symm)))

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditIndexEquiv` at `nQ = 0`. -/
theorem quditIndexEquiv_zero_dim (levels : Fin 0 → ℕ) (f : ∀ r, Fin (levels r)) :
    (quditIndexEquiv levels f : ℕ) = 0 := rfl

local instance instNeZeroProd {nQ : ℕ} (levels : Fin nQ → ℕ) [∀ r, NeZero (levels r)] :
    NeZero (∏ r, levels r) :=
  ⟨Nat.ne_of_gt (Finset.prod_pos fun r _ ↦ Nat.pos_of_ne_zero (NeZero.ne (levels r)))⟩

@[simp]
theorem quditIndexEquiv_zero {nQ : ℕ} (levels : Fin nQ → ℕ) [∀ r, NeZero (levels r)] :
    quditIndexEquiv levels 0 = 0 := by
  induction nQ with
  | zero => apply Fin.ext; simp [quditIndexEquiv]
  | succ nQ ih =>
    have ih' := ih (fun r ↦ levels r.castSucc)
    apply Fin.ext
    change (0 : Fin (levels (Fin.last nQ))).val +
      levels (Fin.last nQ) * ((quditIndexEquiv fun r ↦ levels r.castSucc) 0).val =
      (0 : Fin (∏ r, levels r)).val
    rw [ih']; simp

@[simp]
theorem quditIndexEquiv_symm_zero {nQ : ℕ} (levels : Fin nQ → ℕ) [∀ r, NeZero (levels r)] :
    (quditIndexEquiv levels).symm 0 = 0 := by
  rw [Equiv.symm_apply_eq]; exact (quditIndexEquiv_zero levels).symm

/-- Reindexed `Fin N × Fin N` laboratory-frame drift matrix ($N = \prod_q n_q$). -/
noncomputable def quditLabDriftMatrix {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) :
    Matrix (Fin (∏ q : Fin nQ, levels q)) (Fin (∏ q : Fin nQ, levels q)) ℂ :=
  (quditLabDriftHamiltonian levels ω ξ ξ_cross).reindex
    (quditIndexEquiv levels) (quditIndexEquiv levels)

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditLabDriftMatrix`. -/
theorem quditLabDriftMatrix_def {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) :
    quditLabDriftMatrix levels ω ξ ξ_cross =
      (quditLabDriftHamiltonian levels ω ξ ξ_cross).reindex
        (quditIndexEquiv levels) (quditIndexEquiv levels) := rfl

@[simp]
theorem quditLabDriftMatrix_apply {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ)
    (i j : Fin (∏ q : Fin nQ, levels q)) :
    quditLabDriftMatrix levels ω ξ ξ_cross i j =
      quditLabDriftHamiltonian levels ω ξ ξ_cross
        ((quditIndexEquiv levels).symm i) ((quditIndexEquiv levels).symm j) := rfl

/-- Reindexed `Fin N × Fin N` laboratory-frame control matrix ($N = \prod_q n_q$). -/
noncomputable def quditLabControlMatrix {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin (∏ q : Fin nQ, levels q)) (Fin (∏ q : Fin nQ, levels q)) ℂ :=
  (quditLabControlHamiltonian levels ω c_I c_Q t).reindex
    (quditIndexEquiv levels) (quditIndexEquiv levels)

/-- Unfolding lemma for `Papers.arxiv_2607_13580.quditLabControlMatrix`. -/
theorem quditLabControlMatrix_def {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) :
    quditLabControlMatrix levels ω c_I c_Q = fun t : ℝ ↦
      (quditLabControlHamiltonian levels ω c_I c_Q t).reindex
        (quditIndexEquiv levels) (quditIndexEquiv levels) := rfl

@[simp]
theorem quditLabControlMatrix_apply {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ)
    (i j : Fin (∏ q : Fin nQ, levels q)) :
    quditLabControlMatrix levels ω c_I c_Q t i j =
      quditLabControlHamiltonian levels ω c_I c_Q t
        ((quditIndexEquiv levels).symm i) ((quditIndexEquiv levels).symm j) := rfl

/-- Hermiticity of the reindexed laboratory-frame drift matrix `quditLabDriftMatrix`. -/
theorem isHermitian_quditLabDriftMatrix {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω ξ : Fin nQ → ℝ) (ξ_cross : Fin nQ → Fin nQ → ℝ) :
    (quditLabDriftMatrix levels ω ξ ξ_cross).IsHermitian :=
  (Matrix.isHermitian_reindex_iff (quditIndexEquiv levels)).mpr
    (isHermitian_quditLabDriftHamiltonian levels ω ξ ξ_cross)

/-- Hermiticity of the reindexed laboratory-frame control matrix `quditLabControlMatrix`. -/
theorem isHermitian_quditLabControlMatrix {nQ : ℕ} (levels : Fin nQ → ℕ)
    (ω : Fin nQ → ℝ) (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    (quditLabControlMatrix levels ω c_I c_Q t).IsHermitian :=
  (Matrix.isHermitian_reindex_iff (quditIndexEquiv levels)).mpr
    (isHermitian_quditLabControlHamiltonian levels ω c_I c_Q t)

/-- Subsystem Hilbert-space dimensions $n = (4, 4, 10)$ for the 3-subsystem CNOT system
(Qudit 1, Qudit 2, Resonator) from Table 2 (`tab:cnot3-physical-parameters`). -/
def cnot3Levels : Fin 3 → ℕ := ![4, 4, 10]

/-- Unfolding lemma for `Papers.arxiv_2607_13580.cnot3Levels`. -/
theorem cnot3Levels_def : cnot3Levels = ![4, 4, 10] := rfl

@[simp]
theorem cnot3Levels_apply (q : Fin 3) : cnot3Levels q = ![4, 4, 10] q := rfl

instance instNeZeroCnot3Levels (q : Fin 3) : NeZero (cnot3Levels q) := by
  fin_cases q <;> exact ⟨by decide⟩

/-- Ground-state transition angular frequencies $\omega_q = 2\pi f_q$ (in rad/ns) for the
3-subsystem CNOT system from Table 2 (`tab:cnot3-physical-parameters`). -/
noncomputable def cnot3Freq : Fin 3 → ℝ :=
  ![2 * Real.pi * (411 / 100), 2 * Real.pi * (482 / 100), 2 * Real.pi * (784 / 100)]

/-- Unfolding lemma for `Papers.arxiv_2607_13580.cnot3Freq`. -/
theorem cnot3Freq_def : cnot3Freq =
    ![2 * Real.pi * (411 / 100), 2 * Real.pi * (482 / 100), 2 * Real.pi * (784 / 100)] := rfl

@[simp]
theorem cnot3Freq_apply (q : Fin 3) : cnot3Freq q =
    ![2 * Real.pi * (411 / 100), 2 * Real.pi * (482 / 100), 2 * Real.pi * (784 / 100)] q := rfl

/-- Self-Kerr ($\xi_{qq} = \xi_q$) and cross-Kerr ($\xi_{pq}$ for $p > q$) angular-frequency
coefficients $\xi_{pq} = 2\pi (\xi_{pq}/2\pi)$ for the 3-subsystem CNOT system from Table 2
(`tab:cnot3-physical-parameters`). -/
noncomputable def cnot3Kerr : Fin 3 → Fin 3 → ℝ :=
  ![![2 * Real.pi * (220 / 1000), 0, 0],
    ![2 * Real.pi * (1 / 1000000), 2 * Real.pi * (225 / 1000), 0],
    ![2 * Real.pi * (249 / 100000), 2 * Real.pi * (252 / 100000), 2 * Real.pi * (283 / 10000000)]]

/-- Unfolding lemma for `Papers.arxiv_2607_13580.cnot3Kerr`. -/
theorem cnot3Kerr_def : cnot3Kerr =
    ![![2 * Real.pi * (220 / 1000), 0, 0],
      ![2 * Real.pi * (1 / 1000000), 2 * Real.pi * (225 / 1000), 0],
      ![2 * Real.pi * (249 / 100000), 2 * Real.pi * (252 / 100000),
        2 * Real.pi * (283 / 10000000)]] := rfl

@[simp]
theorem cnot3Kerr_apply (p q : Fin 3) : cnot3Kerr p q =
    ![![2 * Real.pi * (220 / 1000), 0, 0],
      ![2 * Real.pi * (1 / 1000000), 2 * Real.pi * (225 / 1000), 0],
      ![2 * Real.pi * (249 / 100000), 2 * Real.pi * (252 / 100000),
        2 * Real.pi * (283 / 10000000)]] p q := rfl

/-- Total Hilbert-space dimension $N = 4 \times 4 \times 10 = 160$ for the 3-subsystem CNOT
model. -/
theorem cnot3_dim_eq : ∏ q : Fin 3, cnot3Levels q = 160 := by
  simp [Fin.prod_univ_three]

instance instNeZeroProdCnot3Levels : NeZero (∏ q : Fin 3, cnot3Levels q) :=
  ⟨by rw [cnot3_dim_eq]; decide⟩

/-- Reindexed $160 \times 160$ laboratory-frame drift Hamiltonian for the 3-subsystem CNOT
experiment. -/
noncomputable def cnot3LabDrift :
    Matrix (Fin (∏ q : Fin 3, cnot3Levels q)) (Fin (∏ q : Fin 3, cnot3Levels q)) ℂ :=
  quditLabDriftMatrix cnot3Levels cnot3Freq (fun q ↦ cnot3Kerr q q) cnot3Kerr

/-- Unfolding lemma for `Papers.arxiv_2607_13580.cnot3LabDrift`. -/
theorem cnot3LabDrift_def :
    cnot3LabDrift =
      quditLabDriftMatrix cnot3Levels cnot3Freq (fun q ↦ cnot3Kerr q q) cnot3Kerr := rfl

@[simp]
theorem cnot3LabDrift_apply (i j : Fin (∏ q : Fin 3, cnot3Levels q)) :
    cnot3LabDrift i j =
      quditLabDriftMatrix cnot3Levels cnot3Freq (fun q ↦ cnot3Kerr q q) cnot3Kerr i j := rfl

/-- The 3-subsystem CNOT laboratory-frame drift Hamiltonian `cnot3LabDrift` is Hermitian. -/
theorem isHermitian_cnot3LabDrift : cnot3LabDrift.IsHermitian :=
  isHermitian_quditLabDriftMatrix cnot3Levels cnot3Freq (fun q ↦ cnot3Kerr q q) cnot3Kerr

private lemma reindex_diagonal {α β R : Type*} [DecidableEq α] [DecidableEq β] [Zero R]
    (e : α ≃ β) (d : α → R) :
    (Matrix.diagonal d).reindex e e = Matrix.diagonal (d ∘ e.symm) := by
  ext i j; simp [Matrix.diagonal_apply, e.symm.apply_eq_iff_eq]

/-- The computational ground state $|000\rangle$ (`Pi.basisFun ℂ _ 0`) is an eigenvector of the
3-subsystem CNOT drift Hamiltonian `cnot3LabDrift` with eigenvalue `0`. -/
theorem cnot3_ground_eigenvalue :
    Module.End.HasEigenvector (Matrix.toLin' cnot3LabDrift) 0
      (Pi.basisFun ℂ (Fin (∏ q : Fin 3, cnot3Levels q)) 0) := by
  have hdiag : cnot3LabDrift = Matrix.diagonal
      (fun i ↦ quditLabDriftDiag cnot3Levels cnot3Freq (fun q ↦ cnot3Kerr q q) cnot3Kerr
        ((quditIndexEquiv cnot3Levels).symm i)) := by
    rw [cnot3LabDrift_def, quditLabDriftMatrix_def, quditLabDriftHamiltonian_eq_diagonal,
      reindex_diagonal]
    rfl
  have h0 : quditLabDriftDiag cnot3Levels cnot3Freq (fun q ↦ cnot3Kerr q q) cnot3Kerr
      ((quditIndexEquiv cnot3Levels).symm 0) = 0 := by
    rw [quditIndexEquiv_symm_zero]; simp [quditLabDriftDiag]
  rw [hdiag, ← h0]
  exact hasEigenvector_toLin'_diagonal _ 0

/-- Direct matrix-vector product witness that the computational ground state `Pi.single 0 1` lies
in the kernel of `cnot3LabDrift`. -/
theorem cnot3_ground_mulVec : cnot3LabDrift *ᵥ Pi.single 0 1 = 0 := by
  have h := cnot3_ground_eigenvalue.apply_eq_smul
  rw [Matrix.toLin'_apply, Pi.basisFun_apply, zero_smul] at h
  exact h

/-- Rotating-wave-approximation (RWA) control Hamiltonian
$\tilde{H}_{c,\mathrm{RWA}}(t) = \sum_q \bigl(c_{I,q}(t)(a_q + a_q^\dagger) +
\mathrm{i} c_{Q,q}(t)(a_q - a_q^\dagger)\bigr)$ obtained by dropping the $\pm 2\omega_q$
counter-rotating terms (`line 761`). -/
noncomputable def quditRwaControlHamiltonian {nQ : ℕ} (levels : Fin nQ → ℕ)
    (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    Matrix (∀ r, Fin (levels r)) (∀ r, Fin (levels r)) ℂ :=
  ∑ q : Fin nQ,
    ((c_I q t : ℂ) • (quditLowering levels q + (quditLowering levels q)ᴴ) +
      (Complex.I * (c_Q q t : ℂ)) • (quditLowering levels q - (quditLowering levels q)ᴴ))

theorem quditRwaControlHamiltonian_def {nQ : ℕ} (levels : Fin nQ → ℕ)
    (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    quditRwaControlHamiltonian levels c_I c_Q t = ∑ q : Fin nQ,
      ((c_I q t : ℂ) • (quditLowering levels q + (quditLowering levels q)ᴴ) +
        (Complex.I * (c_Q q t : ℂ)) • (quditLowering levels q - (quditLowering levels q)ᴴ)) := rfl

/-- The RWA control Hamiltonian `quditRwaControlHamiltonian` is Hermitian. -/
theorem isHermitian_quditRwaControlHamiltonian {nQ : ℕ} (levels : Fin nQ → ℕ)
    (c_I c_Q : Fin nQ → ℝ → ℝ) (t : ℝ) :
    (quditRwaControlHamiltonian levels c_I c_Q t).IsHermitian := by
  rw [quditRwaControlHamiltonian_def]
  refine isHermitian_finset_sum Finset.univ _ fun q _ ↦ ?_
  have h1 : ((c_I q t : ℂ) • (quditLowering levels q + (quditLowering levels q)ᴴ)).IsHermitian :=
    (Matrix.isHermitian_add_transpose_self _).smul (by simpa using isSelfAdjoint_ofReal (c_I q t))
  have h2 : ((Complex.I * (c_Q q t : ℂ)) •
      (quditLowering levels q - (quditLowering levels q)ᴴ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul', star_def,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  exact h1.add h2

/-- Computational-subspace basis states $|000\rangle, |001\rangle, |010\rangle, |011\rangle$
(`line 763`) indexed by `(b₁, b₂) : Fin 2 × Fin 2` (with resonator in state `0`). -/
def cnot3CompBasisState (b : Fin 2 × Fin 2) : Fin (∏ q : Fin 3, cnot3Levels q) → ℂ :=
  let idx : ∀ r : Fin 3, Fin (cnot3Levels r) := fun
    | 0 => ⟨b.1.1, by simp [cnot3Levels]; omega⟩
    | 1 => ⟨b.2.1, by simp [cnot3Levels]; omega⟩
    | 2 => ⟨0, by decide⟩
  Pi.single (quditIndexEquiv cnot3Levels idx) 1

theorem cnot3CompBasisState_def (b : Fin 2 × Fin 2) :
    cnot3CompBasisState b =
      let idx : ∀ r : Fin 3, Fin (cnot3Levels r) := fun
        | 0 => ⟨b.1.1, by simp [cnot3Levels]; omega⟩
        | 1 => ⟨b.2.1, by simp [cnot3Levels]; omega⟩
        | 2 => ⟨0, by decide⟩
      Pi.single (quditIndexEquiv cnot3Levels idx) 1 := rfl

end Papers.arxiv_2607_13580
