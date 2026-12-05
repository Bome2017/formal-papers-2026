module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Mokhtar, Noboru Inoue, Takashi
   Tsuchimochi, "Classically Driven Hybrid Quantum Algorithms with Sequential Givens Rotations
   for Reduced Measurement Cost", arXiv:2603.08025, https://arxiv.org/abs/2603.08025. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08025.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Jacobi Diagonalization, Givens Rotations, and Quantum Measurement Formulas

Formalizes Sections 2.1 (`main.tex:183-325`) and 2.4 (`main.tex:414-454`) of
Mokhtar–Inoue–Tsuchimochi (`arXiv:2603.08025`).

## Main results

* `eigenvalue_heisenberg_iff_schrodinger`, `heisenberg_eigen_iff_projections`,
  `residualVec_eq_zero_iff_eigen`: Heisenberg–Schrödinger eigenvalue equivalence (`eq:1`–`eq:2`)
  and exact characterization of convergence via `|r⟩ = 0` (`eq:residual`).
* `givensRot_diag_jacobiAngleOpt`, `givensRot_diag_jacobiAngleArctan_of_lt`,
  `complex_effBlock2x2_diag`: exact diagonalization of the `2 × 2` effective Hamiltonian
  (`Matrix M`, `eq:GMG`, `theta_formula`) yielding `jacobiLowerEig` (`main.tex:313`).
* `givensPaper_arctan_not_diagonal_counterexample`,
  `givensRot_arctan_selects_upper_when_gt_counterexample`: formalization-note counterexamples for
  the sign convention of `G` (`main.tex:297-301`) and the `E₀ > E₁` branch of Eq. (`theta_formula`).
* `embeddedGivens_offDiagFrobSq`, `jacobiLowerEig_lt_left`,
  `residualVec_norm_increase_counterexample`, `greedy_jacobi_residual_tendsto_zero`: strict energy
  decrease, exact off-diagonal Frobenius decrease, `3 × 3` counterexample showing single-step
  residual-norm increase (`main.tex:274`), and global asymptotic convergence `‖|r^(k)⟩‖ → 0`
  (`main.tex:276`).
* `givensUnitary_mulVec_ref`, `quantumJacobi_diag_measurement`,
  `quantumJacobi_offDiag_measurement`: action of `exp(i θ μ̂)` and exact quantum measurement
  formulas for `E_{μ̄}^(k)` (`eq:Ekmu`) and `c_{μ̄}^(k)` (`eq:cmu`).
* `spqe_short_time_conjugation`, `spqe_residual_state_isBigO`,
  `spqe_offDiag_overlap_isBigO`: first-order short-time expansion of the SPQE residual state
  (`Residual_SPQE`, `main.tex:438-442`).
-/

public section

namespace Papers.arxiv_2603_08025

open Matrix Finset Filter Cslib.Quantum
open scoped Topology

/-! ### Section 2.1: Heisenberg–Schrödinger equivalence (`eq:1`–`eq:2`, `eq:residual`) -/

/-- Heisenberg-picture vs Schrödinger-picture eigenvalue equivalence (`eq:Hamiltonian_eigenvalue`,
`unitaryU`, `eq:1`): for a unitary `U` and `Hbar = Uᴴ * H * U`, `U |φ₀⟩` is an eigenvector of `H`
with eigenvalue `E` iff `|φ₀⟩` is an eigenvector of `Hbar` with eigenvalue `E`. -/
theorem eigenvalue_heisenberg_iff_schrodinger {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (φ₀ : ι) (E : ℂ) :
    H *ᵥ (U *ᵥ (ket φ₀).ofLp) = E • (U *ᵥ (ket φ₀).ofLp) ↔
      (Uᴴ * H * U) *ᵥ (ket φ₀).ofLp = E • (ket φ₀).ofLp := by
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  constructor
  · intro h
    calc (Uᴴ * H * U) *ᵥ (ket φ₀).ofLp
        = Uᴴ *ᵥ (H *ᵥ (U *ᵥ (ket φ₀).ofLp)) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Uᴴ *ᵥ (E • (U *ᵥ (ket φ₀).ofLp)) := by rw [h]
      _ = E • ((Uᴴ * U) *ᵥ (ket φ₀).ofLp) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = E • (ket φ₀).ofLp := by rw [hU_left, Matrix.one_mulVec]
  · intro h
    calc H *ᵥ (U *ᵥ (ket φ₀).ofLp)
        = (U * (Uᴴ * H * U)) *ᵥ (ket φ₀).ofLp := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_right, one_mul, Matrix.mulVec_mulVec]
      _ = U *ᵥ ((Uᴴ * H * U) *ᵥ (ket φ₀).ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = U *ᵥ (E • (ket φ₀).ofLp) := by rw [h]
      _ = E • (U *ᵥ (ket φ₀).ofLp) := by rw [Matrix.mulVec_smul]

/-- Basis projection characterization of the Heisenberg eigenvalue equation (`eq:1`–`eq:2`):
`Hbar |φ₀⟩ = E |φ₀⟩` iff `E = ⟨φ₀ | Hbar | φ₀⟩` and `⟨φ_μ | Hbar | φ₀⟩ = 0` for all `μ ≠ φ₀`. -/
theorem heisenberg_eigen_iff_projections {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hbar : Matrix ι ι ℂ) (φ₀ : ι) (E : ℂ) :
    Hbar *ᵥ (ket φ₀).ofLp = E • (ket φ₀).ofLp ↔
      energy Hbar φ₀ = E ∧ ∀ μ : ι, μ ≠ φ₀ → matrixElem Hbar μ φ₀ = 0 := by
  have hcol : ∀ μ : ι, (Hbar *ᵥ (ket φ₀).ofLp) μ = Hbar μ φ₀ := by
    intro μ
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single φ₀]
    · simp [ket_apply]
    · intro ν _ hν; simp [ket_apply, hν]
    · intro h; exact absurd (Finset.mem_univ φ₀) h
  constructor
  · intro h
    refine ⟨?_, fun μ hμ ↦ ?_⟩
    · have h0 := congrFun h φ₀
      simpa [hcol, ket_apply, energy_eq_diag] using h0
    · have h1 := congrFun h μ
      simpa [hcol, ket_apply, hμ, matrixElem_eq_entry] using h1
  · rintro ⟨hE, hoff⟩
    ext μ
    rw [hcol μ, Pi.smul_apply, ket_apply, smul_eq_mul]
    by_cases hμ : μ = φ₀
    · subst hμ; simpa [energy_eq_diag] using hE
    · simpa [hμ, matrixElem_eq_entry] using hoff μ hμ

/-- Vanishing of the residual vector `|r⟩ = (H - E)|φ₀⟩` is equivalent to `|φ₀⟩` being an
eigenvector of `H` (`eq:residual`, `eq:2`). -/
theorem residualVec_eq_zero_iff_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (φ₀ : ι) :
    residualVec H φ₀ = 0 ↔ H *ᵥ (ket φ₀).ofLp = energy H φ₀ • (ket φ₀).ofLp := by
  rw [heisenberg_eigen_iff_projections]
  constructor
  · intro h
    refine ⟨rfl, fun μ hμ ↦ ?_⟩
    have hμ0 : (residualVec H φ₀).ofLp μ = 0 := by rw [h]; rfl
    rwa [residualVec_apply, residualAmp_of_ne H hμ] at hμ0
  · rintro ⟨_, hoff⟩
    ext μ
    rw [residualVec_apply]
    change residualAmp H φ₀ μ = 0
    by_cases hμ : μ = φ₀
    · subst hμ; exact residualAmp_self H μ
    · rw [residualAmp_of_ne H hμ]; exact hoff μ hμ

/-- `‖|r⟩‖ = 0` iff all off-diagonal couplings `⟨φ_μ | H | φ₀⟩` vanish (`main.tex:276`). -/
theorem norm_residualVec_eq_zero_iff_offDiag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (φ₀ : ι) :
    ‖residualVec H φ₀‖ = 0 ↔ ∀ μ : ι, μ ≠ φ₀ → matrixElem H μ φ₀ = 0 := by
  rw [norm_eq_zero, residualVec_eq_zero_iff_eigen, heisenberg_eigen_iff_projections]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-! ### Section 2.1: 2×2 effective block diagonalization (`Matrix M`, `eq:GMG`, `theta_formula`) -/

/-- `(0, 0)` entry of `(givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ`. -/
theorem givensRot_conj_00 (E₀ E₁ c θ : ℝ) :
    ((givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ) 0 0 =
      (E₀ + E₁) / 2 + ((E₀ - E₁) / 2) * Real.cos (2 * θ) + c * Real.sin (2 * θ) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    givensRot_00, givensRot_10,
    effBlock2x2Real_00, effBlock2x2Real_01, effBlock2x2Real_10, effBlock2x2Real_11]
  have hcos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [hcos, hsin]
  linear_combination ((E₀ + E₁) / 2) * hpy

/-- `(1, 0)` entry of `(givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ`. -/
theorem givensRot_conj_10 (E₀ E₁ c θ : ℝ) :
    ((givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ) 1 0 =
      -((E₀ - E₁) / 2) * Real.sin (2 * θ) + c * Real.cos (2 * θ) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    givensRot_00, givensRot_01, givensRot_10, givensRot_11,
    effBlock2x2Real_00, effBlock2x2Real_01, effBlock2x2Real_10, effBlock2x2Real_11]
  rw [Real.cos_two_mul' θ, Real.sin_two_mul θ]
  ring

/-- `(0, 1)` entry of `(givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ`. -/
theorem givensRot_conj_01 (E₀ E₁ c θ : ℝ) :
    ((givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ) 0 1 =
      -((E₀ - E₁) / 2) * Real.sin (2 * θ) + c * Real.cos (2 * θ) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    givensRot_00, givensRot_01, givensRot_10, givensRot_11,
    effBlock2x2Real_00, effBlock2x2Real_01, effBlock2x2Real_10, effBlock2x2Real_11]
  rw [Real.cos_two_mul' θ, Real.sin_two_mul θ]
  ring

/-- `(1, 1)` entry of `(givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ`. -/
theorem givensRot_conj_11 (E₀ E₁ c θ : ℝ) :
    ((givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ) 1 1 =
      (E₀ + E₁) / 2 - ((E₀ - E₁) / 2) * Real.cos (2 * θ) - c * Real.sin (2 * θ) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    givensRot_01, givensRot_11,
    effBlock2x2Real_00, effBlock2x2Real_01, effBlock2x2Real_10, effBlock2x2Real_11]
  have hcos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [hcos, hsin]
  linear_combination ((E₀ + E₁) / 2) * hpy

private lemma sqrt_one_add_ratio_sq (d c : ℝ) (hd : d ≠ 0) :
    Real.sqrt (1 + (c / d) ^ 2) = Real.sqrt (d ^ 2 + c ^ 2) / |d| := by
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  have hsq : |d| ^ 2 = d ^ 2 := sq_abs d
  have h1 : 1 + (c / d) ^ 2 = (d ^ 2 + c ^ 2) / |d| ^ 2 := by
    rw [hsq]; field_simp [hd]
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]

private lemma cos_sin_two_jacobiAngleArctan (E₀ E₁ c : ℝ) (hne : E₀ ≠ E₁) :
    let d := (E₀ - E₁) / 2
    let r := Real.sqrt (d ^ 2 + c ^ 2)
    Real.cos (2 * jacobiAngleArctan E₀ E₁ c) = |d| / r ∧
      Real.sin (2 * jacobiAngleArctan E₀ E₁ c) = (c / d) * (|d| / r) := by
  intro d r
  have hd : d ≠ 0 := by
    intro h
    apply hne
    linarith [show (E₀ - E₁) / 2 = 0 from h]
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have harg : 2 * jacobiAngleArctan E₀ E₁ c = Real.arctan (c / d) := by
    rw [jacobiAngleArctan_eq]
    have hrat : 2 * c / (E₀ - E₁) = c / d := by
      dsimp only [d]; field_simp [sub_ne_zero.mpr hne]
    rw [hrat]; ring
  rw [harg, Real.cos_arctan, Real.sin_arctan, sqrt_one_add_ratio_sq d c hd]
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  constructor
  · field_simp [hd_pos.ne', hr.ne']; rfl
  · field_simp [hd, hd_pos.ne', hr.ne']; rfl

/-- Complete diagonalization of the real symmetric `2 × 2` effective Hamiltonian (`eq:GMG`,
`main.tex:305-314`): for ALL `E₀, E₁, c ∈ ℝ`, choosing `θ = jacobiAngleOpt E₀ E₁ c` diagonalizes
`effBlock2x2Real E₀ E₁ c` with `jacobiLowerEig E₀ E₁ c` in `(0, 0)` and trace-preserving
`E₀ + E₁ - jacobiLowerEig E₀ E₁ c` in `(1, 1)`. -/
theorem givensRot_diag_jacobiAngleOpt (E₀ E₁ c : ℝ) :
    let θ := jacobiAngleOpt E₀ E₁ c
    let M' := (givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ
    M' 0 0 = jacobiLowerEig E₀ E₁ (c : ℂ) ∧
      M' 1 0 = 0 ∧
      M' 0 1 = 0 ∧
      M' 1 1 = E₀ + E₁ - jacobiLowerEig E₀ E₁ (c : ℂ) := by
  intro θ M'
  have hnorm : ‖(c : ℂ)‖ ^ 2 = c ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htrace : M' 0 0 + M' 1 1 = E₀ + E₁ := by
    dsimp only [M']
    rw [givensRot_conj_00, givensRot_conj_11]
    ring
  have hsymm : M' 0 1 = M' 1 0 := by
    dsimp only [M']
    rw [givensRot_conj_01, givensRot_conj_10]
  suffices hmain : M' 0 0 = jacobiLowerEig E₀ E₁ (c : ℂ) ∧ M' 1 0 = 0 by
    refine ⟨hmain.1, hmain.2, hsymm.trans hmain.2, ?_⟩
    linarith [htrace, hmain.1]
  by_cases hlt : E₀ < E₁
  · have hθ : θ = jacobiAngleArctan E₀ E₁ c := jacobiAngleOpt_of_lt hlt c
    have hne : E₀ ≠ E₁ := ne_of_lt hlt
    set d := (E₀ - E₁) / 2 with hd_def
    have hd_neg : d < 0 := by linarith
    have habs : |d| = -d := abs_of_neg hd_neg
    set r := Real.sqrt (d ^ 2 + c ^ 2) with hr_def
    have hcs := cos_sin_two_jacobiAngleArctan E₀ E₁ c hne
    dsimp only at hcs
    rw [← hd_def, ← hr_def] at hcs
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hsq : r ^ 2 = d ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
    dsimp only [M']
    rw [hθ, givensRot_conj_00, givensRot_conj_10, hcs.1, hcs.2, habs, jacobiLowerEig_eq, hnorm]
    rw [← hd_def, ← hr_def]
    constructor
    · have hcomb : d * (-d / r) + c * (c / d * (-d / r)) = -r := by
        have hd_ne : d ≠ 0 := ne_of_lt hd_neg
        field_simp [hd_ne, hr_pos.ne']
        nlinarith [hsq]
      linarith
    · have hd_ne : d ≠ 0 := ne_of_lt hd_neg
      field_simp [hd_ne, hr_pos.ne']
      ring
  · by_cases hgt : E₁ < E₀
    · have hθ : θ = jacobiAngleArctan E₀ E₁ c + Real.pi / 2 := jacobiAngleOpt_of_gt hgt c
      have hne : E₀ ≠ E₁ := ne_of_gt hgt
      set d := (E₀ - E₁) / 2 with hd_def
      have hd_pos : 0 < d := by linarith
      have habs : |d| = d := abs_of_pos hd_pos
      set r := Real.sqrt (d ^ 2 + c ^ 2) with hr_def
      have hcs := cos_sin_two_jacobiAngleArctan E₀ E₁ c hne
      dsimp only at hcs
      rw [← hd_def, ← hr_def] at hcs
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hsq : r ^ 2 = d ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
      have h2θ : 2 * θ = 2 * jacobiAngleArctan E₀ E₁ c + Real.pi := by rw [hθ]; ring
      dsimp only [M']
      rw [givensRot_conj_00, givensRot_conj_10, h2θ, Real.cos_add_pi, Real.sin_add_pi,
        hcs.1, hcs.2, habs, jacobiLowerEig_eq, hnorm]
      rw [← hd_def, ← hr_def]
      constructor
      · have hcomb : d * -(d / r) + c * -(c / d * (d / r)) = -r := by
          have hd_ne : d ≠ 0 := ne_of_gt hd_pos
          field_simp [hd_ne, hr_pos.ne']
          nlinarith [hsq]
        linarith
      · have hd_ne : d ≠ 0 := ne_of_gt hd_pos
        field_simp [hd_ne, hr_pos.ne']
        ring
    · have heq : E₀ = E₁ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      by_cases hc : 0 ≤ c
      · have hθ : θ = -(Real.pi / 4) := jacobiAngleOpt_of_eq_nonneg hc
        dsimp only [M']
        rw [hθ, givensRot_conj_00, givensRot_conj_10, jacobiLowerEig_eq, hnorm]
        have h2 : 2 * -(Real.pi / 4) = -(Real.pi / 2) := by ring
        rw [h2, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
        simp [Real.sqrt_sq hc]
        ring
      · have hc_neg : c < 0 := not_le.mp hc
        have hθ : θ = Real.pi / 4 := jacobiAngleOpt_of_eq_neg hc_neg
        dsimp only [M']
        rw [hθ, givensRot_conj_00, givensRot_conj_10, jacobiLowerEig_eq, hnorm]
        have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
        rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
        have hsq : Real.sqrt (c ^ 2) = -c := by
          rw [Real.sqrt_sq_eq_abs, abs_of_neg hc_neg]
        simp [hsq]

/-- Under the typical Hartree–Fock ordering `E₀ < E₁`, the paper's literal Eq. (`theta_formula`)
`θ = (1/2) arctan(2 c / (E₀ - E₁))` with `givensRot θ` yields exact diagonalization with
`jacobiLowerEig` as the `(0, 0)` entry. -/
theorem givensRot_diag_jacobiAngleArctan_of_lt {E₀ E₁ : ℝ} (h : E₀ < E₁) (c : ℝ) :
    let θ := jacobiAngleArctan E₀ E₁ c
    let M' := (givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ
    M' 0 0 = jacobiLowerEig E₀ E₁ (c : ℂ) ∧
      M' 1 0 = 0 ∧
      M' 0 1 = 0 ∧
      M' 1 1 = E₀ + E₁ - jacobiLowerEig E₀ E₁ (c : ℂ) := by
  simpa [jacobiAngleOpt_of_lt h c] using givensRot_diag_jacobiAngleOpt E₀ E₁ c

/-- **Formalization note counterexample (`main.tex:297-319`)**: using the matrix `givensPaper`
printed at `main.tex:297-301` at the angle `jacobiAngleArctan` from Eq. (`theta_formula`), the
off-diagonal entry does NOT vanish for `E₀ = 0, E₁ = 2, c = 1` (it equals `√2 ≠ 0`). -/
theorem givensPaper_arctan_not_diagonal_counterexample :
    let θ := jacobiAngleArctan 0 2 1
    ((givensPaper θ)ᵀ * effBlock2x2Real 0 2 1 * givensPaper θ) 1 0 ≠ 0 := by
  intro θ
  have hθ : 2 * θ = -(Real.pi / 4) := by
    dsimp only [θ]
    rw [jacobiAngleArctan_eq]
    have hdiv : (2 * 1 : ℝ) / (0 - 2) = -1 := by norm_num
    rw [hdiv, Real.arctan_neg, Real.arctan_one]
    ring
  have hval : ((givensPaper θ)ᵀ * effBlock2x2Real 0 2 1 * givensPaper θ) 1 0 =
      ((0 - 2 : ℝ) / 2) * Real.sin (2 * θ) + 1 * Real.cos (2 * θ) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      givensPaper_00, givensPaper_01, givensPaper_10, givensPaper_11,
      effBlock2x2Real_00, effBlock2x2Real_01, effBlock2x2Real_10, effBlock2x2Real_11]
    rw [Real.cos_two_mul' θ, Real.sin_two_mul θ]
    ring
  rw [hval, hθ, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Formalization note counterexample (`main.tex:311-319`)**: even with the active rotation
`givensRot`, when `E₀ > E₁` (`E₀ = 2, E₁ = 0, c = 1`), the principal-branch formula
`jacobiAngleArctan` selects the *upper* eigenvalue `1 + √2` instead of `jacobiLowerEig = 1 - √2`. -/
theorem givensRot_arctan_selects_upper_when_gt_counterexample :
    let θ := jacobiAngleArctan 2 0 1
    ((givensRot θ)ᵀ * effBlock2x2Real 2 0 1 * givensRot θ) 0 0 >
      jacobiLowerEig 2 0 (1 : ℂ) := by
  intro θ
  have hθ : 2 * θ = Real.pi / 4 := by
    dsimp only [θ]
    rw [jacobiAngleArctan_eq]
    have hdiv : (2 * 1 : ℝ) / (2 - 0) = 1 := by norm_num
    rw [hdiv, Real.arctan_one]
    ring
  rw [givensRot_conj_00, hθ, Real.cos_pi_div_four, Real.sin_pi_div_four, jacobiLowerEig_eq]
  have hnorm : ‖(1 : ℂ)‖ ^ 2 = 1 := by simp
  rw [hnorm]
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : ((2 - 0) / 2 : ℝ) ^ 2 + 1 = 2 := by norm_num
  rw [h2]
  linarith

/-- Lower eigenvalue satisfies `jacobiLowerEig E₀ E₁ c ≤ E₀`, with strict inequality whenever
`c ≠ 0`. -/
theorem jacobiLowerEig_le_left (E₀ E₁ : ℝ) (c : ℂ) :
    jacobiLowerEig E₀ E₁ c ≤ E₀ := by
  rw [jacobiLowerEig_eq]
  have h1 : -((E₀ - E₁) / 2) ≤ Real.sqrt (((E₀ - E₁) / 2) ^ 2 + ‖c‖ ^ 2) := by
    calc -((E₀ - E₁) / 2) ≤ |(E₀ - E₁) / 2| := neg_le_abs _
      _ = Real.sqrt (((E₀ - E₁) / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (((E₀ - E₁) / 2) ^ 2 + ‖c‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖c‖])
  linarith

/-- `jacobiLowerEig E₀ E₁ c < E₀` strictly whenever `c ≠ 0` (monotonic energy descent). -/
theorem jacobiLowerEig_lt_left (E₀ E₁ : ℝ) {c : ℂ} (hc : c ≠ 0) :
    jacobiLowerEig E₀ E₁ c < E₀ := by
  rw [jacobiLowerEig_eq]
  have hcpos : 0 < ‖c‖ ^ 2 := by positivity
  have h1 : -((E₀ - E₁) / 2) < Real.sqrt (((E₀ - E₁) / 2) ^ 2 + ‖c‖ ^ 2) := by
    calc -((E₀ - E₁) / 2) ≤ |(E₀ - E₁) / 2| := neg_le_abs _
      _ = Real.sqrt (((E₀ - E₁) / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < Real.sqrt (((E₀ - E₁) / 2) ^ 2 + ‖c‖ ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith

/-- Complex Hermitian extension (`main.tex:321`): for arbitrary `E₀, E₁ : ℝ` and `c : ℂ`, there
exists a unitary `U ∈ unitaryGroup (Fin 2) ℂ` diagonalizing `effBlock2x2 E₀ E₁ c` with
`jacobiLowerEig E₀ E₁ c` in `(0, 0)` and `E₀ + E₁ - jacobiLowerEig E₀ E₁ c` in `(1, 1)`. -/
theorem complex_effBlock2x2_diag (E₀ E₁ : ℝ) (c : ℂ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ ∧
      (Uᴴ * effBlock2x2 E₀ E₁ c * U) 0 0 = (jacobiLowerEig E₀ E₁ c : ℂ) ∧
      (Uᴴ * effBlock2x2 E₀ E₁ c * U) 1 0 = 0 ∧
      (Uᴴ * effBlock2x2 E₀ E₁ c * U) 0 1 = 0 ∧
      (Uᴴ * effBlock2x2 E₀ E₁ c * U) 1 1 = ((E₀ + E₁ - jacobiLowerEig E₀ E₁ c : ℝ) : ℂ) := by
  let ω : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hω_mul : (starRingEnd ℂ) ω * ω = 1 := by
    dsimp only [ω]
    split_ifs with hc
    · simp
    · have hnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [map_div₀, Complex.conj_ofReal]
      have hcc : (starRingEnd ℂ) c * c = (‖c‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp [hnorm_ne]
      exact hcc
  have hω_mul' : ω * (starRingEnd ℂ) ω = 1 := by rw [mul_comm]; exact hω_mul
  have hω_c : (starRingEnd ℂ) ω * c = (‖c‖ : ℂ) := by
    dsimp only [ω]
    split_ifs with hc
    · simp [hc]
    · have hnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [map_div₀, Complex.conj_ofReal]
      have hcc : (starRingEnd ℂ) c * c = (‖c‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp [hnorm_ne]
      exact hcc
  have hω_sc : (starRingEnd ℂ) c * ω = (‖c‖ : ℂ) := by
    have := congrArg (starRingEnd ℂ) hω_c
    simpa [Complex.conj_ofReal, mul_comm] using this
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, ω]
  let θ := jacobiAngleOpt E₀ E₁ ‖c‖
  let G : Matrix (Fin 2) (Fin 2) ℂ := (givensRot θ).map Complex.ofReal
  have hGt : Gᴴ = (givensRot θ)ᵀ.map Complex.ofReal := by
    ext i j
    simp [G, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  have hmap_mul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
    intro A B
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]
    push_cast; ring
  refine ⟨P * G, ?_, ?_⟩
  · have hP : P ∈ unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, hω_mul']
    have hG : G ∈ unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hGt]
      change (givensRot θ).map Complex.ofReal * (givensRot θ)ᵀ.map Complex.ofReal = 1
      rw [hmap_mul, givensRot_mul_transpose_self]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact (unitaryGroup (Fin 2) ℂ).mul_mem hP hG
  · have hPM : Pᴴ * effBlock2x2 E₀ E₁ c * P = (effBlock2x2Real E₀ E₁ ‖c‖).map Complex.ofReal := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two, hω_sc]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two, hω_c]
      · suffices h11 : (starRingEnd ℂ) ω * (E₁ : ℂ) * ω = (E₁ : ℂ) by
          simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using h11
        calc (starRingEnd ℂ) ω * (E₁ : ℂ) * ω = ((starRingEnd ℂ) ω * ω) * (E₁ : ℂ) := by ring
          _ = (E₁ : ℂ) := by rw [hω_mul, one_mul]
    have hfull : (P * G)ᴴ * effBlock2x2 E₀ E₁ c * (P * G) =
        ((givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ ‖c‖ * givensRot θ).map Complex.ofReal := by
      calc (P * G)ᴴ * effBlock2x2 E₀ E₁ c * (P * G)
          = Gᴴ * (Pᴴ * effBlock2x2 E₀ E₁ c * P) * G := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (givensRot θ)ᵀ.map Complex.ofReal * (effBlock2x2Real E₀ E₁ ‖c‖).map Complex.ofReal *
              (givensRot θ).map Complex.ofReal := by rw [hGt, hPM]
        _ = ((givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ ‖c‖ * givensRot θ).map Complex.ofReal := by
              rw [hmap_mul, hmap_mul]
    have hdiag := givensRot_diag_jacobiAngleOpt E₀ E₁ ‖c‖
    have hnorm : jacobiLowerEig E₀ E₁ ((‖c‖ : ℝ) : ℂ) = jacobiLowerEig E₀ E₁ c := by
      simp [jacobiLowerEig_eq]
    rw [hfull]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.map_apply, hdiag.1, hnorm]
    · rw [Matrix.map_apply, hdiag.2.1, Complex.ofReal_zero]
    · rw [Matrix.map_apply, hdiag.2.2.1, Complex.ofReal_zero]
    · rw [Matrix.map_apply, hdiag.2.2.2, hnorm]

/-! ### Section 2.1: Ambient embedded Givens rotations, Frobenius invariant, and convergence -/

/-- `embeddedGivens φ₀ φ₁ θ` is unitary whenever `φ₀ ≠ φ₁`. -/
theorem embeddedGivens_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ₀ φ₁ : ι} (hne : φ₀ ≠ φ₁) (θ : ℝ) :
    embeddedGivens φ₀ φ₁ θ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hentry : ∀ k : ι,
      embeddedGivens φ₀ φ₁ θ i k * (embeddedGivens φ₀ φ₁ θ)ᴴ k j =
        embeddedGivens φ₀ φ₁ θ i k * embeddedGivens φ₀ φ₁ θ j k := by
    intro k
    rw [Matrix.conjTranspose_apply, embeddedGivens_apply, embeddedGivens_apply]
    congr 1
    split_ifs <;>
      simp only [Complex.star_def, Complex.conj_ofReal, map_neg, map_one, map_zero]
  simp_rw [hentry]
  by_cases hi0 : i = φ₀
  · subst hi0
    have hsum : ∑ k : ι, embeddedGivens i φ₁ θ i k * embeddedGivens i φ₁ θ j k =
        embeddedGivens i φ₁ θ i i * embeddedGivens i φ₁ θ j i +
          embeddedGivens i φ₁ θ i φ₁ * embeddedGivens i φ₁ θ j φ₁ := by
      rw [← Finset.sum_subset (s₁ := {i, φ₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [embeddedGivens_apply, hk.1, hk.2, Ne.symm hk.1]
    rw [hsum]
    by_cases hj0 : j = i
    · subst hj0
      simp only [embeddedGivens_apply, hne, hne.symm, and_self, and_true, and_false,
        ite_true, ite_false]
      have hpy : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      linear_combination hpy
    · by_cases hj1 : j = φ₁
      · subst hj1
        simp only [embeddedGivens_apply, hne, hne.symm, and_self, and_true, and_false,
          ite_true, ite_false]
        ring
      · simp [embeddedGivens_apply, hne, hne.symm, hj0, hj1, Ne.symm hj0]
  · by_cases hi1 : i = φ₁
    · subst hi1
      have hsum : ∑ k : ι, embeddedGivens φ₀ i θ i k * embeddedGivens φ₀ i θ j k =
          embeddedGivens φ₀ i θ i φ₀ * embeddedGivens φ₀ i θ j φ₀ +
            embeddedGivens φ₀ i θ i i * embeddedGivens φ₀ i θ j i := by
        rw [← Finset.sum_subset (s₁ := {φ₀, i}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [embeddedGivens_apply, hne.symm, hk.1, hk.2, Ne.symm hk.2]
      rw [hsum]
      by_cases hj0 : j = φ₀
      · subst hj0
        simp only [embeddedGivens_apply, hne, hne.symm, and_self, and_true, and_false,
          ite_true, ite_false]
        ring
      · by_cases hj1 : j = i
        · subst hj1
          simp only [embeddedGivens_apply, hne, hne.symm, and_self, and_true, and_false,
            ite_true, ite_false]
          have hpy : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.cos_sq_add_sin_sq θ
          linear_combination hpy
        · simp [embeddedGivens_apply, hne, hne.symm, hj0, hj1, Ne.symm hj1]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp [embeddedGivens_apply, hi0, hi1]
        · simp [embeddedGivens_apply, hi0, hi1, hij, Ne.symm hij]
      · intro k _ hki
        simp [embeddedGivens_apply, hi0, hi1, Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h

/-- For ANY unitary `U` and matrix `H`, the full Frobenius norm squared `∑ i j ‖H i j‖^2` is
unitarily invariant (`Tr(H'ᴴ H') = Tr(Hᴴ H)`). -/
theorem frobenius_sq_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    ∑ i : ι, ∑ j : ι, ‖(Uᴴ * H * U) i j‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖H i j‖ ^ 2 := by
  have htr : ∀ A : Matrix ι ι ℂ, ((Aᴴ * A).trace) = ((∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    intro A
    rw [Matrix.trace, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have htr_eq : ((Uᴴ * H * U)ᴴ * (Uᴴ * H * U)).trace = (Hᴴ * H).trace := by
    calc ((Uᴴ * H * U)ᴴ * (Uᴴ * H * U)).trace
        = (Uᴴ * Hᴴ * (U * Uᴴ) * H * U).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = (Uᴴ * (Hᴴ * H) * U).trace := by
            rw [hU_right]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = ((U * Uᴴ) * (Hᴴ * H)).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (Hᴴ * H).trace := by rw [hU_right, one_mul]
  have hcast := htr (Uᴴ * H * U)
  rw [htr_eq, htr H] at hcast
  exact Complex.ofReal_injective hcast.symm

/-- Decomposition of full Frobenius squared norm into diagonal plus off-diagonal parts. -/
theorem frobenius_sq_eq_diag_add_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) :
    ∑ i : ι, ∑ j : ι, ‖H i j‖ ^ 2 = (∑ i : ι, ‖H i i‖ ^ 2) + offDiagFrobSq H := by
  rw [offDiagFrobSq_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : ∑ j : ι, ‖H i j‖ ^ 2 =
      (∑ j : ι, if i = j then ‖H i j‖ ^ 2 else 0) +
        ∑ j : ι, if i = j then 0 else ‖H i j‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Entry evaluation of `embeddedGivens φ₀ φ₁ θ *ᵥ ket j`. -/
theorem embeddedGivens_mulVec_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ₀ φ₁ : ι} (hne : φ₀ ≠ φ₁) (θ : ℝ) (j : ι) :
    (embeddedGivens φ₀ φ₁ θ *ᵥ (ket j).ofLp) =
      if j = φ₀ then (Real.cos θ : ℂ) • (ket φ₀).ofLp + (Real.sin θ : ℂ) • (ket φ₁).ofLp
      else if j = φ₁ then -(Real.sin θ : ℂ) • (ket φ₀).ofLp + (Real.cos θ : ℂ) • (ket φ₁).ofLp
      else (ket j).ofLp := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp only [ket_apply, ite_true, mul_one, embeddedGivens_apply]
    by_cases hj0 : j = φ₀
    · subst hj0
      by_cases hi0 : i = j
      · subst hi0; simp [hne]
      · by_cases hi1 : i = φ₁
        · subst hi1; simp [hne, hne.symm]
        · simp [hi0, hi1]
    · by_cases hj1 : j = φ₁
      · subst hj1
        by_cases hi0 : i = φ₀
        · subst hi0; simp [hne, hne.symm]
        · by_cases hi1 : i = j
          · subst hi1; simp [hne.symm]
          · simp [hi0, hi1, hj0]
      · by_cases hij : i = j
        · subst hij; simp [hj0, hj1]
        · simp [hj0, hj1, hij]
  · intro k _ hkj; simp [ket_apply, hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Exact formula for `(i, j)` entries of `(embeddedGivens φ₀ φ₁ θ)ᴴ * H * embeddedGivens φ₀ φ₁ θ`
when `i ∉ {φ₀, φ₁}` and `j ∉ {φ₀, φ₁}`: untouched! -/
theorem embeddedGivens_conj_other_other {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) {φ₀ φ₁ : ι} (θ : ℝ) {i j : ι}
    (hi0 : i ≠ φ₀) (hi1 : i ≠ φ₁) (hj0 : j ≠ φ₀) (hj1 : j ≠ φ₁) :
    ((embeddedGivens φ₀ φ₁ θ)ᴴ * H * embeddedGivens φ₀ φ₁ θ) i j = H i j := by
  have hcol : ∀ k : ι, embeddedGivens φ₀ φ₁ θ k j = if k = j then 1 else 0 := by
    intro k
    rw [embeddedGivens_apply]
    simp [hj0, hj1]
  have hrow : ∀ k : ι, (embeddedGivens φ₀ φ₁ θ)ᴴ i k = if k = i then 1 else 0 := by
    intro k
    rw [Matrix.conjTranspose_apply, embeddedGivens_apply]
    simp [hi0, hi1, eq_comm]
  simp only [Matrix.mul_apply, hcol, hrow]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro k _ hkj; simp [hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Exact formula for the `(2, 0)`-type off-block entry `((Gᴴ H G) i φ₀)` when `i ∉ {φ₀, φ₁}`. -/
theorem embeddedGivens_conj_other_ref {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) {φ₀ φ₁ : ι} (hne : φ₀ ≠ φ₁) (θ : ℝ) {i : ι}
    (hi0 : i ≠ φ₀) (hi1 : i ≠ φ₁) :
    ((embeddedGivens φ₀ φ₁ θ)ᴴ * H * embeddedGivens φ₀ φ₁ θ) i φ₀ =
      (Real.cos θ : ℂ) * H i φ₀ + (Real.sin θ : ℂ) * H i φ₁ := by
  have hrow : ∀ k : ι, (embeddedGivens φ₀ φ₁ θ)ᴴ i k = if k = i then 1 else 0 := by
    intro k
    rw [Matrix.conjTranspose_apply, embeddedGivens_apply]
    simp [hi0, hi1, eq_comm]
  have hsum : ∀ f : ι → ℂ, (∑ k : ι, f k * embeddedGivens φ₀ φ₁ θ k φ₀) =
      f φ₀ * (Real.cos θ : ℂ) + f φ₁ * (Real.sin θ : ℂ) := by
    intro f
    rw [← Finset.sum_subset (s₁ := {φ₀, φ₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      simp [embeddedGivens_apply, hne, hne.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [embeddedGivens_apply, hk.1, hk.2]
  simp only [Matrix.mul_apply]
  rw [hsum]
  have h1 : ∀ a : ι, (∑ x : ι, (embeddedGivens φ₀ φ₁ θ)ᴴ i x * H x a) = H i a := by
    intro a
    simp_rw [hrow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [hxi]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h1 φ₀, h1 φ₁]
  ring

/-- Exact `2 × 2` block restriction of `(embeddedGivens φ₀ φ₁ θ)ᴴ * H * embeddedGivens φ₀ φ₁ θ`
for a Hermitian matrix `H` with real `(φ₁, φ₀)` entry. -/
theorem embeddedGivens_conj_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {φ₀ φ₁ : ι} (hne : φ₀ ≠ φ₁) (θ : ℝ)
    (hreal : (H φ₁ φ₀).im = 0) :
    let H' := (embeddedGivens φ₀ φ₁ θ)ᴴ * H * embeddedGivens φ₀ φ₁ θ
    let M' := (givensRot θ)ᵀ * effBlock2x2Real (H φ₀ φ₀).re (H φ₁ φ₁).re (H φ₁ φ₀).re *
      givensRot θ
    H' φ₀ φ₀ = (M' 0 0 : ℂ) ∧
      H' φ₁ φ₀ = (M' 1 0 : ℂ) ∧
      H' φ₀ φ₁ = (M' 0 1 : ℂ) ∧
      H' φ₁ φ₁ = (M' 1 1 : ℂ) := by
  intro H' M'
  set a : ℝ := (H φ₀ φ₀).re
  set b : ℝ := (H φ₁ φ₁).re
  set c : ℝ := (H φ₁ φ₀).re
  have h00 : H φ₀ φ₀ = (a : ℂ) := by
    have := congrArg Complex.im (congrFun (congrFun hH φ₀) φ₀)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    apply Complex.ext <;> simp [a, show (H φ₀ φ₀).im = 0 by linarith]
  have h11 : H φ₁ φ₁ = (b : ℂ) := by
    have := congrArg Complex.im (congrFun (congrFun hH φ₁) φ₁)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    apply Complex.ext <;> simp [b, show (H φ₁ φ₁).im = 0 by linarith]
  have h10 : H φ₁ φ₀ = (c : ℂ) := by
    apply Complex.ext <;> simp [c, hreal]
  have h01 : H φ₀ φ₁ = (c : ℂ) := by
    have hsym := congrFun (congrFun hH φ₀) φ₁
    rw [Matrix.conjTranspose_apply, Complex.star_def] at hsym
    rw [← hsym, h10, Complex.conj_ofReal]
  have hcol0 : ∀ f : ι → ℂ, ∑ k : ι, f k * embeddedGivens φ₀ φ₁ θ k φ₀ =
      f φ₀ * (Real.cos θ : ℂ) + f φ₁ * (Real.sin θ : ℂ) := by
    intro f
    rw [← Finset.sum_subset (s₁ := {φ₀, φ₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]; simp [embeddedGivens_apply, hne, hne.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [embeddedGivens_apply, hk.1, hk.2]
  have hcol1 : ∀ f : ι → ℂ, ∑ k : ι, f k * embeddedGivens φ₀ φ₁ θ k φ₁ =
      f φ₀ * -(Real.sin θ : ℂ) + f φ₁ * (Real.cos θ : ℂ) := by
    intro f
    rw [← Finset.sum_subset (s₁ := {φ₀, φ₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]; simp [embeddedGivens_apply, hne.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [embeddedGivens_apply, hk.1, hk.2]
  have hrow0 : ∀ f : ι → ℂ, ∑ k : ι, (embeddedGivens φ₀ φ₁ θ)ᴴ φ₀ k * f k =
      (Real.cos θ : ℂ) * f φ₀ + (Real.sin θ : ℂ) * f φ₁ := by
    intro f
    rw [← Finset.sum_subset (s₁ := {φ₀, φ₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      simp only [Matrix.conjTranspose_apply, embeddedGivens_apply, hne, hne.symm, and_self,
        and_true, and_false, ite_true, ite_false, Complex.star_def, Complex.conj_ofReal]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [Matrix.conjTranspose_apply, embeddedGivens_apply, hk.1, hk.2]
  have hrow1 : ∀ f : ι → ℂ, ∑ k : ι, (embeddedGivens φ₀ φ₁ θ)ᴴ φ₁ k * f k =
      -(Real.sin θ : ℂ) * f φ₀ + (Real.cos θ : ℂ) * f φ₁ := by
    intro f
    rw [← Finset.sum_subset (s₁ := {φ₀, φ₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      simp only [Matrix.conjTranspose_apply, embeddedGivens_apply, hne, hne.symm, and_self,
        and_true, and_false, ite_true, ite_false, Complex.star_def, Complex.conj_ofReal, map_neg]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [Matrix.conjTranspose_apply, embeddedGivens_apply, hk.1, hk.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [H', M']
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      givensRot_00, givensRot_10,
      effBlock2x2Real_00, effBlock2x2Real_01, effBlock2x2Real_10, effBlock2x2Real_11]
    rw [hcol0, hrow0, hrow0, h00, h01, h10, h11]
    simp only [Complex.ofReal_re]; push_cast; ring
  · dsimp only [H', M']
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      givensRot_00, givensRot_01, givensRot_10, givensRot_11,
      effBlock2x2Real_00, effBlock2x2Real_01, effBlock2x2Real_10, effBlock2x2Real_11]
    rw [hcol0, hrow1, hrow1, h00, h01, h10, h11]
    simp only [Complex.ofReal_re]; push_cast; ring
  · dsimp only [H', M']
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      givensRot_00, givensRot_01, givensRot_10, givensRot_11,
      effBlock2x2Real_00, effBlock2x2Real_01, effBlock2x2Real_10, effBlock2x2Real_11]
    rw [hcol1, hrow0, hrow0, h00, h01, h10, h11]
    simp only [Complex.ofReal_re]; push_cast; ring
  · dsimp only [H', M']
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      givensRot_01, givensRot_11,
      effBlock2x2Real_00, effBlock2x2Real_01, effBlock2x2Real_10, effBlock2x2Real_11]
    rw [hcol1, hrow1, hrow1, h00, h01, h10, h11]
    simp only [Complex.ofReal_re]; push_cast; ring

/-- **Exact classical Jacobi Frobenius-norm decrease**: if `U` is a unitary preserving all
diagonal entries outside `{φ₀, φ₁}` and preserving the `2 × 2` block Frobenius norm while zeroing
the off-diagonal coupling, then `offDiagFrobSq (Uᴴ * H * U) = offDiagFrobSq H - 2 * ‖H φ₁ φ₀‖^2`. -/
theorem offDiagFrobSq_twoLevel_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    {φ₀ φ₁ : ι} (hne : φ₀ ≠ φ₁)
    (hother : ∀ i : ι, i ≠ φ₀ → i ≠ φ₁ → (Uᴴ * H * U) i i = H i i)
    (hblock_frob : ‖(Uᴴ * H * U) φ₀ φ₀‖ ^ 2 + ‖(Uᴴ * H * U) φ₁ φ₁‖ ^ 2 =
      ‖H φ₀ φ₀‖ ^ 2 + ‖H φ₁ φ₁‖ ^ 2 + 2 * ‖H φ₁ φ₀‖ ^ 2) :
    offDiagFrobSq (Uᴴ * H * U) = offDiagFrobSq H - 2 * ‖H φ₁ φ₀‖ ^ 2 := by
  have hfrob := frobenius_sq_conj_unitary H U hU
  rw [frobenius_sq_eq_diag_add_offDiag, frobenius_sq_eq_diag_add_offDiag] at hfrob
  set H' := Uᴴ * H * U
  have hdiag_diff : (∑ i : ι, ‖H' i i‖ ^ 2) - (∑ i : ι, ‖H i i‖ ^ 2) = 2 * ‖H φ₁ φ₀‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (s₁ := {φ₀, φ₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]; linarith
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hother i hi.1 hi.2, sub_self]
  linarith

/-- Specialization of `offDiagFrobSq_twoLevel_diag` to an optimal real `embeddedGivens` rotation:
exact off-diagonal Frobenius reduction by `2 * ‖H φ₁ φ₀‖^2`. -/
theorem embeddedGivens_offDiagFrobSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {φ₀ φ₁ : ι} (hne : φ₀ ≠ φ₁)
    (hreal : (H φ₁ φ₀).im = 0) :
    let θ := jacobiAngleOpt (H φ₀ φ₀).re (H φ₁ φ₁).re (H φ₁ φ₀).re
    let H' := (embeddedGivens φ₀ φ₁ θ)ᴴ * H * embeddedGivens φ₀ φ₁ θ
    offDiagFrobSq H' = offDiagFrobSq H - 2 * ‖H φ₁ φ₀‖ ^ 2 := by
  intro θ H'
  have hU := embeddedGivens_mem_unitaryGroup hne θ
  set a : ℝ := (H φ₀ φ₀).re
  set b : ℝ := (H φ₁ φ₁).re
  set c : ℝ := (H φ₁ φ₀).re
  have hblk := embeddedGivens_conj_block H hH hne θ hreal
  have hdiag := givensRot_diag_jacobiAngleOpt a b c
  have h00 : H φ₀ φ₀ = (a : ℂ) := by
    have := congrArg Complex.im (congrFun (congrFun hH φ₀) φ₀)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    apply Complex.ext <;> simp [a, show (H φ₀ φ₀).im = 0 by linarith]
  have h11 : H φ₁ φ₁ = (b : ℂ) := by
    have := congrArg Complex.im (congrFun (congrFun hH φ₁) φ₁)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    apply Complex.ext <;> simp [b, show (H φ₁ φ₁).im = 0 by linarith]
  have h10 : H φ₁ φ₀ = (c : ℂ) := by apply Complex.ext <;> simp [c, hreal]
  have hblock_frob : ‖H' φ₀ φ₀‖ ^ 2 + ‖H' φ₁ φ₁‖ ^ 2 =
      ‖H φ₀ φ₀‖ ^ 2 + ‖H φ₁ φ₁‖ ^ 2 + 2 * ‖H φ₁ φ₀‖ ^ 2 := by
    dsimp only [H']
    rw [hblk.1, hblk.2.2.2]
    change ‖(((((givensRot θ)ᵀ * effBlock2x2Real a b c * givensRot θ) 0 0 : ℝ) : ℂ))‖ ^ 2 +
        ‖(((((givensRot θ)ᵀ * effBlock2x2Real a b c * givensRot θ) 1 1 : ℝ) : ℂ))‖ ^ 2 = _
    rw [hdiag.1, hdiag.2.2.2, h00, h11, h10]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [jacobiLowerEig_eq]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq : Real.sqrt (((a - b) / 2) ^ 2 + c ^ 2) ^ 2 = ((a - b) / 2) ^ 2 + c ^ 2 :=
      Real.sq_sqrt (by positivity)
    linarith [show ((a + b) / 2 - Real.sqrt (((a - b) / 2) ^ 2 + c ^ 2)) ^ 2 +
        (a + b - ((a + b) / 2 - Real.sqrt (((a - b) / 2) ^ 2 + c ^ 2))) ^ 2 =
        2 * ((a + b) / 2) ^ 2 + 2 * Real.sqrt (((a - b) / 2) ^ 2 + c ^ 2) ^ 2 by ring,
      show a ^ 2 + b ^ 2 + 2 * c ^ 2 =
        2 * ((a + b) / 2) ^ 2 + 2 * (((a - b) / 2) ^ 2 + c ^ 2) by ring]
  exact offDiagFrobSq_twoLevel_diag H (embeddedGivens φ₀ φ₁ θ) hU hne
    (fun i hi0 hi1 ↦ embeddedGivens_conj_other_other H θ hi0 hi1 hi0 hi1) hblock_frob

/-- **Formalization note counterexample (`main.tex:272-275`)**: for the `3 × 3` real symmetric
Hermitian Hamiltonian `H = [[0, 1, 0], [1, 2, 100], [0, 100, 0]]`, the unique maximal off-diagonal
coupling to `|Φ₀⟩` is `φ₁ = 1` (`|H 1 0| = 1 > 0 = |H 2 0|`), yet applying the exact optimal
Jacobi Givens rotation strictly *increases* the residual norm `‖|r^(1)⟩‖ > ‖|r^(0)⟩‖`. -/
theorem residualVec_norm_increase_counterexample :
    ∃ (H : Matrix (Fin 3) (Fin 3) ℂ),
      H.IsHermitian ∧
      (∀ μ : Fin 3, μ ≠ 0 → ‖matrixElem H μ 0‖ ≤ ‖matrixElem H 1 0‖) ∧
      let θ := jacobiAngleOpt (H 0 0).re (H 1 1).re (H 1 0).re
      let H' := (embeddedGivens (0 : Fin 3) 1 θ)ᴴ * H * embeddedGivens (0 : Fin 3) 1 θ
      ‖residualVec H 0‖ < ‖residualVec H' 0‖ := by
  let H : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if i = 1 ∧ j = 1 then 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 100
      else 0
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  have hmax : ∀ μ : Fin 3, μ ≠ 0 → ‖matrixElem H μ 0‖ ≤ ‖matrixElem H 1 0‖ := by
    intro μ hμ
    fin_cases μ
    · exact absurd rfl hμ
    · exact le_rfl
    · simp [H, matrixElem_eq_entry]
  refine ⟨H, hH, hmax, ?_⟩
  intro θ H'
  have hθ_val : 2 * θ = -(Real.pi / 4) := by
    have h00 : (H 0 0).re = 0 := by simp [H]
    have h11 : (H 1 1).re = 2 := by simp [H]
    have h10 : (H 1 0).re = 1 := by simp [H]
    dsimp only [θ]
    rw [h00, h11, h10, jacobiAngleOpt_of_lt (by norm_num : (0 : ℝ) < 2), jacobiAngleArctan_eq]
    have hdiv : (2 * 1 : ℝ) / (0 - 2) = -1 := by norm_num
    rw [hdiv, Real.arctan_neg, Real.arctan_one]
    ring
  have hsin_sq : Real.sin θ ^ 2 = (1 - Real.sqrt 2 / 2) / 2 := by
    have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [hθ_val, Real.cos_neg, Real.cos_pi_div_four] at hcos2
    linarith
  have hsin_sq_gt : (1 / 10 : ℝ) < Real.sin θ ^ 2 := by
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      have : (2 : ℝ) < (3 / 2) ^ 2 := by norm_num
      exact (Real.sqrt_lt' (by norm_num)).mpr this
    linarith
  have h20 : H' 2 0 = (Real.sin θ : ℂ) * 100 := by
    dsimp only [H']
    rw [embeddedGivens_conj_other_ref H (by decide : (0 : Fin 3) ≠ 1) θ
      (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    simp [H]
  have hr0_sq : ‖residualVec H 0‖ ^ 2 = 1 := by
    rw [norm_sq_residualVec, Fin.sum_univ_three]
    simp [H]
  have hr1_sq : 1000 < ‖residualVec H' 0‖ ^ 2 := by
    rw [norm_sq_residualVec, Fin.sum_univ_three]
    have h1_nonneg : 0 ≤ (if (1 : Fin 3) = 0 then (0 : ℝ) else ‖H' 1 0‖ ^ 2) := by
      split_ifs <;> positivity
    have h2_val : (if (2 : Fin 3) = 0 then (0 : ℝ) else ‖H' 2 0‖ ^ 2) =
        10000 * Real.sin θ ^ 2 := by
      have hne20 : (2 : Fin 3) ≠ 0 := by decide
      rw [ite_eq_right (fun h ↦ absurd h hne20), h20, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h100 : ‖(100 : ℂ)‖ ^ 2 = 10000 := by
        have : (100 : ℂ) = ((100 : ℝ) : ℂ) := by norm_num
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [h100]; ring
    simp only [ite_true, zero_add]
    linarith
  nlinarith [norm_nonneg (residualVec H 0), norm_nonneg (residualVec H' 0)]

/-- **Global asymptotic convergence of exact greedy Quantum Jacobi (`main.tex:276`)**:
for any sequence of Hermitian Hamiltonians `H : ℕ → Matrix ι ι ℂ` where each step `k` picks
a pivot `μ k ≠ φ₀` maximizing `‖H k μ φ₀‖` over `μ ≠ φ₀` and applies an exact two-level
Jacobi Givens rotation lowering `offDiagFrobSq` by `2 * ‖H k (μ k) φ₀‖^2`, the residual norm
converges to zero: `‖residualVec (H k) φ₀‖ → 0` as `k → ∞`. -/
theorem greedy_jacobi_residual_tendsto_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ₀ : ι) (H : ℕ → Matrix ι ι ℂ) (μ : ℕ → ι)
    (hmax : ∀ k : ℕ, ∀ ν : ι, ν ≠ φ₀ → ‖H k ν φ₀‖ ≤ ‖H k (μ k) φ₀‖)
    (hfrob : ∀ k : ℕ,
      offDiagFrobSq (H (k + 1)) = offDiagFrobSq (H k) - 2 * ‖H k (μ k) φ₀‖ ^ 2) :
    Tendsto (fun k ↦ ‖residualVec (H k) φ₀‖) atTop (𝓝 0) := by
  have hsum_bound : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ‖H k (μ k) φ₀‖ ^ 2 ≤ offDiagFrobSq (H 0) / 2 := by
    intro N
    have htele : ∑ k ∈ Finset.range N, (2 * ‖H k (μ k) φ₀‖ ^ 2) =
        offDiagFrobSq (H 0) - offDiagFrobSq (H N) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hfrob n]
        ring
    rw [← Finset.mul_sum] at htele
    linarith [offDiagFrobSq_nonneg (H N)]
  have hsummable : Summable (fun k ↦ ‖H k (μ k) φ₀‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ sq_nonneg _) hsum_bound
  have hpivot_sq : Tendsto (fun k ↦ ‖H k (μ k) φ₀‖ ^ 2) atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero
  have hres_sq_le : ∀ k : ℕ, ‖residualVec (H k) φ₀‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * ‖H k (μ k) φ₀‖ ^ 2 := by
    intro k
    rw [norm_sq_residualVec]
    calc ∑ ν : ι, (if ν = φ₀ then (0 : ℝ) else ‖H k ν φ₀‖ ^ 2)
        ≤ ∑ _ν : ι, ‖H k (μ k) φ₀‖ ^ 2 := by
          refine Finset.sum_le_sum fun ν _ ↦ ?_
          split_ifs with h
          · exact sq_nonneg _
          · exact pow_le_pow_left₀ (norm_nonneg _) (hmax k ν h) 2
      _ = (Fintype.card ι : ℝ) * ‖H k (μ k) φ₀‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hres_sq : Tendsto (fun k ↦ ‖residualVec (H k) φ₀‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) hres_sq_le ?_
    simpa using hpivot_sq.const_mul (Fintype.card ι : ℝ)
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖residualVec (H k) φ₀‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hres_sq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-! ### Section 2.1 & 2.4: Givens unitaries and quantum matrix-element measurements -/

/-- `givensUnitary μ θ = exp(i θ μ)` has adjoint `givensUnitary μ (-θ)` whenever `μ` is
Hermitian (`eq:9`). -/
theorem givensUnitary_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Matrix ι ι ℂ} (hμ : μ.IsHermitian) (θ : ℝ) :
    (givensUnitary μ θ)ᴴ = givensUnitary μ (-θ) := by
  rw [givensUnitary_eq_exp, givensUnitary_eq_exp, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hμ.eq]
  congr 1
  simp [Complex.conj_ofReal]

/-- `givensUnitary μ θ` belongs to `unitaryGroup ι ℂ` whenever `μ` is Hermitian (`eq:9`). -/
theorem givensUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Matrix ι ι ℂ} (hμ : μ.IsHermitian) (θ : ℝ) :
    givensUnitary μ θ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, givensUnitary_conjTranspose hμ,
    givensUnitary_eq_exp, givensUnitary_eq_exp]
  have hcomm : Commute ((Complex.I * (θ : ℂ)) • μ) ((Complex.I * ((-θ : ℝ) : ℂ)) • μ) :=
    (Commute.refl μ).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm]
  have hzero : (Complex.I * (θ : ℂ)) • μ + (Complex.I * ((-θ : ℝ) : ℂ)) • μ = 0 := by
    rw [← add_smul, Complex.ofReal_neg]
    have : Complex.I * (θ : ℂ) + Complex.I * -(θ : ℂ) = 0 := by ring
    rw [this, zero_smul]
  rw [hzero, NormedSpace.exp_zero]

/-- Multiplicative group law `exp(i θ₁ μ) * exp(i θ₂ μ) = exp(i (θ₁ + θ₂) μ)` for a shared
generator `μ` (used in `main.tex:524` and `main.tex:573`). -/
theorem givensUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Matrix ι ι ℂ) (θ₁ θ₂ : ℝ) :
    givensUnitary μ θ₁ * givensUnitary μ θ₂ = givensUnitary μ (θ₁ + θ₂) := by
  rw [givensUnitary_eq_exp, givensUnitary_eq_exp, givensUnitary_eq_exp]
  have hcomm : Commute ((Complex.I * (θ₁ : ℂ)) • μ) ((Complex.I * (θ₂ : ℂ)) • μ) :=
    (Commute.refl μ).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 1
  push_cast
  rw [mul_add]

/-- At `θ = 0`, `givensUnitary μ 0 = 1`. -/
@[simp] theorem givensUnitary_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Matrix ι ι ℂ) : givensUnitary μ 0 = 1 := by
  rw [givensUnitary_eq_exp]
  simp [NormedSpace.exp_zero]

/-- Elementary entrywise exponential growth bound for powers of a complex matrix. -/
private lemma norm_matrix_pow_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (i j : ι), ‖(A ^ n) i j‖ ≤ M ^ n := by
  let M : ℝ := max 1 (∑ i : ι, ∑ j : ι, ‖A i j‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  refine ⟨M, hM0, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    calc ‖∑ k : ι, (A ^ n) i k * A k j‖
        ≤ ∑ k : ι, ‖(A ^ n) i k * A k j‖ := norm_sum_le _ _
      _ = ∑ k : ι, ‖(A ^ n) i k‖ * ‖A k j‖ := by simp_rw [norm_mul]
      _ ≤ ∑ k : ι, M ^ n * ‖A k j‖ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (ih i k) (norm_nonneg _)
      _ = M ^ n * ∑ k : ι, ‖A k j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ n * M := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM0 n)
          have hle1 : ∑ k : ι, ‖A k j‖ ≤ ∑ k : ι, ∑ l : ι, ‖A k l‖ :=
            Finset.sum_le_sum fun k _ ↦
              Finset.single_le_sum (fun l _ ↦ norm_nonneg (A k l)) (Finset.mem_univ j)
          exact le_trans hle1 (le_max_right _ _)

/-- Entrywise power-series formula for `NormedSpace.exp` on `Matrix ι ι ℂ`. -/
theorem matrix_exp_apply_eq_tsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) :
    NormedSpace.exp A i j = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * (A ^ n) i j) := by
  obtain ⟨M, hM0, hbound⟩ := norm_matrix_pow_apply_le A
  have hs_entry : ∀ a b : ι, Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * (A ^ n) a b)) := by
    intro a b
    have hnorm : Summable (fun n : ℕ ↦ ‖((n.factorial : ℂ)⁻¹ * (A ^ n) a b)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (Real.summable_pow_div_factorial M)
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (n.factorial : ℝ)⁻¹ * ‖(A ^ n) a b‖
          ≤ (n.factorial : ℝ)⁻¹ * M ^ n :=
            mul_le_mul_of_nonneg_left (hbound n a b) (by positivity)
        _ = M ^ n / n.factorial := by ring
    exact hnorm.of_norm
  have hhas : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • A ^ n)) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact Summable.hasSum <|
      show Summable (fun n : ℕ ↦ (fun a b ↦ ((n.factorial : ℂ)⁻¹ * (A ^ n) a b))) from
        Pi.summable.mpr fun a ↦ Pi.summable.mpr fun b ↦ hs_entry a b
  have hhas_ij : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * (A ^ n) i j))
      (NormedSpace.exp A i j) := by
    have h1 := Pi.hasSum.mp hhas i
    have h2 := Pi.hasSum.mp h1 j
    simpa [Matrix.smul_apply, smul_eq_mul] using h2
  exact hhas_ij.tsum_eq.symm

/-- Action of `NormedSpace.exp A` on an eigenvector `A *ᵥ w = c • w`:
`exp(A) *ᵥ w = exp(c) • w`. -/
theorem exp_mulVec_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (w : ι → ℂ) (c : ℂ) (h : A *ᵥ w = c • w) :
    NormedSpace.exp A *ᵥ w = Complex.exp c • w := by
  have hpow : ∀ n : ℕ, A ^ n *ᵥ w = c ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  obtain ⟨M, _, hbound⟩ := norm_matrix_pow_apply_le A
  have hs_entry : ∀ i j : ι, Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * (A ^ n) i j) * w j) := by
    intro i j
    have hnorm : Summable (fun n : ℕ ↦ ‖((n.factorial : ℂ)⁻¹ * (A ^ n) i j) * w j‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((Real.summable_pow_div_factorial M).mul_right ‖w j‖)
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      calc (n.factorial : ℝ)⁻¹ * ‖(A ^ n) i j‖ * ‖w j‖
          ≤ (n.factorial : ℝ)⁻¹ * M ^ n * ‖w j‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbound n i j) (by positivity)) (norm_nonneg _)
        _ = M ^ n / n.factorial * ‖w j‖ := by ring
    exact hnorm.of_norm
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  calc ∑ j : ι, NormedSpace.exp A i j * w j
      = ∑ j : ι, ∑' n : ℕ, (((n.factorial : ℂ)⁻¹ * (A ^ n) i j) * w j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [matrix_exp_apply_eq_tsum, tsum_mul_right]
    _ = ∑' n : ℕ, ∑ j : ι, (((n.factorial : ℂ)⁻¹ * (A ^ n) i j) * w j) :=
          (Summable.tsum_finsetSum fun j _ ↦ hs_entry i j).symm
    _ = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * c ^ n) * w i := by
          refine tsum_congr fun n ↦ ?_
          have hrow : ∑ j : ι, (A ^ n) i j * w j = c ^ n * w i := by
            have := congrFun (hpow n) i
            simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
          calc ∑ j : ι, (((n.factorial : ℂ)⁻¹ * (A ^ n) i j) * w j)
              = (n.factorial : ℂ)⁻¹ * ∑ j : ι, (A ^ n) i j * w j := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ((n.factorial : ℂ)⁻¹ * c ^ n) * w i := by rw [hrow]; ring
    _ = (∑' n : ℕ, (n.factorial : ℂ)⁻¹ * c ^ n) * w i := tsum_mul_right
    _ = Complex.exp c * w i := by
          rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
          simp [smul_eq_mul]

/-- Exact two-level rotation formula: if `A *ᵥ v₀ = v₁` and `A *ᵥ v₁ = -v₀`, then
`exp(θ • A) *ᵥ v₀ = cos θ • v₀ + sin θ • v₁`. -/
theorem exp_smul_mulVec_of_twoLevel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v₀ v₁ : ι → ℂ)
    (h0 : A *ᵥ v₀ = v₁) (h1 : A *ᵥ v₁ = -v₀) (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • A) *ᵥ v₀ =
      (Real.cos θ : ℂ) • v₀ + (Real.sin θ : ℂ) • v₁ := by
  let wPlus : ι → ℂ := v₀ - Complex.I • v₁
  let wMinus : ι → ℂ := v₀ + Complex.I • v₁
  have hPlus : ((θ : ℂ) • A) *ᵥ wPlus = (Complex.I * (θ : ℂ)) • wPlus := by
    dsimp only [wPlus]
    rw [Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, h0, h1]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (θ : ℂ) * v₁ i * Complex.I_sq
  have hMinus : ((θ : ℂ) • A) *ᵥ wMinus = (-(Complex.I * (θ : ℂ))) • wMinus := by
    dsimp only [wMinus]
    rw [Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, h0, h1]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (θ : ℂ) * v₁ i * Complex.I_sq
  have hv0 : v₀ = (2 : ℂ)⁻¹ • wPlus + (2 : ℂ)⁻¹ • wMinus := by
    ext i; simp only [wPlus, wMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hv0, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    exp_mulVec_of_eigenvector _ wPlus _ hPlus, exp_mulVec_of_eigenvector _ wMinus _ hMinus]
  ext i
  simp only [wPlus, wMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin]
  have hneg : -(Complex.I * (θ : ℂ)) = -(↑θ * Complex.I) := by ring
  have hpos : Complex.I * (θ : ℂ) = ↑θ * Complex.I := by ring
  rw [hneg, hpos, neg_mul]
  ring

/-- Exact action of `givensUnitary μ θ = exp(i θ μ)` on the reference state `|φ₀⟩` for any
transfer generator `μ` (`eq:9`–`eq:11`). -/
theorem givensUnitary_mulVec_ref {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Matrix ι ι ℂ} {φ₀ φ₁ : ι} (h : IsTransferGenerator μ φ₀ φ₁) (θ : ℝ) :
    givensUnitary μ θ *ᵥ (ket φ₀).ofLp =
      (Real.cos θ : ℂ) • (ket φ₀).ofLp + (Real.sin θ : ℂ) • (ket φ₁).ofLp := by
  rw [givensUnitary_eq_exp]
  have hsmul : (Complex.I * (θ : ℂ)) • μ = (θ : ℂ) • (Complex.I • μ) := by
    rw [smul_smul, mul_comm]
  rw [hsmul]
  exact exp_smul_mulVec_of_twoLevel (Complex.I • μ) (ket φ₀).ofLp (ket φ₁).ofLp
    h.mulVec_ref h.mulVec_target θ

private lemma star_dotProduct_conjTranspose_mulVec {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (x v : ι → ℂ) :
    star x ⬝ᵥ (Uᴴ *ᵥ v) = star (U *ᵥ x) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
    Pi.star_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma star_ket_dotProduct_mulVec_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (a b : ι) :
    star (ket a).ofLp ⬝ᵥ (H *ᵥ (ket b).ofLp) = H a b := by
  rw [dotProduct, Finset.sum_eq_single a]
  · simp only [Pi.star_apply, ket_apply, ite_true, star_one, one_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ b) hmem
  · intro i _ hi; simp [ket_apply, hi]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

/-- **Quantum Jacobi diagonal measurement formula (`eq:Ekmu`, `main.tex:430`)**:
`⟨Φ₀ | e^{-i (π/2) μ̄} H̄ e^{i (π/2) μ̄} | Φ₀⟩ = ⟨Φ_{μ̄} | H̄ | Φ_{μ̄}⟩ = E_{μ̄}`. -/
theorem quantumJacobi_diag_measurement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hbar : Matrix ι ι ℂ) {μ : Matrix ι ι ℂ} {φ₀ φ₁ : ι}
    (h : IsTransferGenerator μ φ₀ φ₁) :
    star (ket φ₀).ofLp ⬝ᵥ
        (((givensUnitary μ (Real.pi / 2))ᴴ * Hbar * givensUnitary μ (Real.pi / 2)) *ᵥ
          (ket φ₀).ofLp) =
      matrixElem Hbar φ₁ φ₁ := by
  have hact : givensUnitary μ (Real.pi / 2) *ᵥ (ket φ₀).ofLp = (ket φ₁).ofLp := by
    rw [givensUnitary_mulVec_ref h, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  calc star (ket φ₀).ofLp ⬝ᵥ
          (((givensUnitary μ (Real.pi / 2))ᴴ * Hbar * givensUnitary μ (Real.pi / 2)) *ᵥ
            (ket φ₀).ofLp)
      = star (ket φ₀).ofLp ⬝ᵥ
          ((givensUnitary μ (Real.pi / 2))ᴴ *ᵥ
            (Hbar *ᵥ (givensUnitary μ (Real.pi / 2) *ᵥ (ket φ₀).ofLp))) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = star (ket φ₁).ofLp ⬝ᵥ (Hbar *ᵥ (ket φ₁).ofLp) := by
          rw [star_dotProduct_conjTranspose_mulVec, hact]
    _ = matrixElem Hbar φ₁ φ₁ := star_ket_dotProduct_mulVec_ket Hbar φ₁ φ₁

/-- **Quantum Jacobi off-diagonal measurement formula (`eq:cmu`, `main.tex:431`)**:
for any Hermitian `Hbar` and transfer generator `μ`,
`⟨Φ₀ | e^{-i (π/4) μ̄} H̄ e^{i (π/4) μ̄} | Φ₀⟩ - (E₀ + E₁) / 2 = Re(c_{μ̄})`,
and when `c_{μ̄}` is real (`main.tex:321`) it equals `c_{μ̄}` identically. -/
theorem quantumJacobi_offDiag_measurement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hbar : Matrix ι ι ℂ) (hH : Hbar.IsHermitian) {μ : Matrix ι ι ℂ} {φ₀ φ₁ : ι}
    (h : IsTransferGenerator μ φ₀ φ₁) :
    star (ket φ₀).ofLp ⬝ᵥ
        (((givensUnitary μ (Real.pi / 4))ᴴ * Hbar * givensUnitary μ (Real.pi / 4)) *ᵥ
          (ket φ₀).ofLp) -
      (energy Hbar φ₀ + matrixElem Hbar φ₁ φ₁) / 2 =
      ((matrixElem Hbar φ₁ φ₀).re : ℂ) := by
  have hact : givensUnitary μ (Real.pi / 4) *ᵥ (ket φ₀).ofLp =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ket φ₀).ofLp +
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ket φ₁).ofLp := by
    rw [givensUnitary_mulVec_ref h, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hreal : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = (1 / 2 : ℝ) := by
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linarith [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 4 by ring]
    rw [hreal]; push_cast; rfl
  have hsym : Hbar φ₀ φ₁ = star (Hbar φ₁ φ₀) := by
    have := congrFun (congrFun hH φ₀) φ₁
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hre : (Hbar φ₁ φ₀ + star (Hbar φ₁ φ₀)) / 2 = ((Hbar φ₁ φ₀).re : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
    push_cast; ring
  set s : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hs_star : star s = s := by simp [s, Complex.conj_ofReal]
  calc star (ket φ₀).ofLp ⬝ᵥ
          (((givensUnitary μ (Real.pi / 4))ᴴ * Hbar * givensUnitary μ (Real.pi / 4)) *ᵥ
            (ket φ₀).ofLp) -
        (energy Hbar φ₀ + matrixElem Hbar φ₁ φ₁) / 2
      = star (s • (ket φ₀).ofLp + s • (ket φ₁).ofLp) ⬝ᵥ
          (Hbar *ᵥ (s • (ket φ₀).ofLp + s • (ket φ₁).ofLp)) -
        (Hbar φ₀ φ₀ + Hbar φ₁ φ₁) / 2 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            star_dotProduct_conjTranspose_mulVec, hact]
          rfl
    _ = (s * s) * (Hbar φ₀ φ₀ + Hbar φ₀ φ₁ + Hbar φ₁ φ₀ + Hbar φ₁ φ₁) -
        (Hbar φ₀ φ₀ + Hbar φ₁ φ₁) / 2 := by
          rw [star_add, star_smul, star_smul, hs_star, Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
            dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
            star_ket_dotProduct_mulVec_ket, star_ket_dotProduct_mulVec_ket,
            star_ket_dotProduct_mulVec_ket, star_ket_dotProduct_mulVec_ket]
          simp only [smul_eq_mul]
          ring
    _ = ((matrixElem Hbar φ₁ φ₀).re : ℂ) := by
          rw [hsq, hsym, matrixElem_eq_entry]
          linear_combination hre

/-- Real-coupling corollary of `quantumJacobi_offDiag_measurement` (`eq:cmu`, `main.tex:321,431`):
when `(matrixElem Hbar φ₁ φ₀).im = 0`, the measurement difference recovers `c_{μ̄}` identically. -/
theorem quantumJacobi_offDiag_measurement_of_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hbar : Matrix ι ι ℂ) (hH : Hbar.IsHermitian) {μ : Matrix ι ι ℂ} {φ₀ φ₁ : ι}
    (h : IsTransferGenerator μ φ₀ φ₁) (hreal : (matrixElem Hbar φ₁ φ₀).im = 0) :
    star (ket φ₀).ofLp ⬝ᵥ
        (((givensUnitary μ (Real.pi / 4))ᴴ * Hbar * givensUnitary μ (Real.pi / 4)) *ᵥ
          (ket φ₀).ofLp) -
      (energy Hbar φ₀ + matrixElem Hbar φ₁ φ₁) / 2 =
      matrixElem Hbar φ₁ φ₀ := by
  rw [quantumJacobi_offDiag_measurement Hbar hH h]
  apply Complex.ext <;> simp [hreal]

/-! ### Section 2.4: Short-time SPQE residual expansion (`Residual_SPQE`, `main.tex:438-442`) -/

/-- Unitary similarity of short-time evolution (`Residual_SPQE`, `main.tex:439`):
`Uᴴ * exp(-i Δt H) * U = exp(-i Δt (Uᴴ * H * U))`. -/
theorem spqe_short_time_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (Δt : ℝ) :
    Uᴴ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) * U =
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • (Uᴴ * H * U)) := by
  let u : (Matrix ι ι ℂ)ˣ :=
    ⟨U, Uᴴ, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff'.mp hU⟩
  have hconj := Matrix.exp_units_conj' u ((-Complex.I * (Δt : ℂ)) • H)
  have h1 : (u⁻¹ : (Matrix ι ι ℂ)ˣ) = Uᴴ := rfl
  have h2 : (u : Matrix ι ι ℂ) = U := rfl
  simpa [h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] using hconj.symm

/-- Second-order remainder bound for `exp(t • A) - 1 - t • A` in any Banach algebra
(giving `O(t^2)` as `t → 0`). -/
private lemma exp_sub_one_sub_smul_isBigO {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    (fun t : ℝ ↦ NormedSpace.exp (t • A) - 1 - t • A) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  have hbound : ∀ t : ℝ, |t| * ‖A‖ ≤ 1 →
      ‖NormedSpace.exp (t • A) - 1 - t • A‖ ≤ ‖A‖ ^ 2 * |t| ^ 2 := by
    intro t ht
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hpow_le : ∀ n : ℕ, 1 ≤ n → ‖(t • A) ^ n‖ ≤ ‖t • A‖ ^ n :=
      fun n hn ↦ norm_pow_le' (t • A) (Nat.pos_of_ne_zero (by omega))
    have htail_sum : Summable (fun n : ℕ ↦ ((n + 2).factorial : ℝ)⁻¹ * ‖t • A‖ ^ (n + 2)) := by
      have h0 : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖t • A‖ ^ n) := by
        simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖t • A‖
      have hinj : Function.Injective (fun n : ℕ ↦ n + 2) := fun _ _ hab ↦ Nat.add_right_cancel hab
      exact h0.comp_injective hinj
    have htail_norm : Summable (fun n : ℕ ↦ ‖((n + 2).factorial : ℝ)⁻¹ • (t • A) ^ (n + 2)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htail_sum
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hpow_le (n + 2) (by omega)) (by positivity)
    have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (t • A) ^ n)) := by
      rw [← summable_nat_add_iff 2]
      exact htail_norm.of_norm
    have hsplit : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • (t • A) ^ n)) - 1 - t • A =
        ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • (t • A) ^ (n + 2) := by
      have h1 := hsum.tsum_eq_zero_add
      have h2 := (hsum.comp_injective Nat.succ_injective).tsum_eq_zero_add
      dsimp only [Function.comp_def] at h2
      rw [h1, h2]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
        Nat.factorial_one, pow_one]
      abel
    rw [hsplit]
    have hnorm_ta : ‖t • A‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]; exact ht
    calc ‖∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • (t • A) ^ (n + 2)‖
        ≤ ∑' n : ℕ, ‖((n + 2).factorial : ℝ)⁻¹ • (t • A) ^ (n + 2)‖ :=
          norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ * ‖t • A‖ ^ (n + 2) := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) htail_norm htail_sum
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hpow_le (n + 2) (by omega)) (by positivity)
      _ = Real.exp ‖t • A‖ - 1 - ‖t • A‖ := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
          have hr : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖t • A‖ ^ n) := by
            simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖t • A‖
          have h1 := hr.tsum_eq_zero_add
          have h2 := (hr.comp_injective Nat.succ_injective).tsum_eq_zero_add
          dsimp only [Function.comp_def] at h2
          change ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ * ‖t • A‖ ^ (n + 2) =
            (∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ‖t • A‖ ^ n) - 1 - ‖t • A‖
          rw [h1, h2]
          simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
            Nat.factorial_one, pow_one]
          ring
      _ ≤ ‖t • A‖ ^ 2 := by
          have := Real.abs_exp_sub_one_sub_id_le (x := ‖t • A‖)
            (by rw [abs_of_nonneg (norm_nonneg _)]; exact hnorm_ta)
          exact le_trans (le_abs_self _) this
      _ = ‖A‖ ^ 2 * |t| ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs]; ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖A‖ ^ 2, ?_⟩
  have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < (‖A‖ + 1)⁻¹ := by
    have hpos : (0 : ℝ) < (‖A‖ + 1)⁻¹ := inv_pos.mpr (by positivity)
    exact Metric.eventually_nhds_iff.mpr ⟨(‖A‖ + 1)⁻¹, hpos, fun y hy ↦ by
      simpa [Real.dist_eq] using hy⟩
  filter_upwards [hnhds] with t ht
  have hle : |t| * ‖A‖ ≤ 1 := by
    have hApos : 0 < ‖A‖ + 1 := by positivity
    have h1 : |t| * (‖A‖ + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right ht.le hApos.le
      rwa [inv_mul_cancel₀ hApos.ne'] at this
    nlinarith [abs_nonneg t]
  simpa [Real.norm_eq_abs, sq_abs] using hbound t hle

/-- **Short-time SPQE residual expansion (`Residual_SPQE`, `main.tex:438-442`)**:
`|R^(k)⟩ = Uᴴ e^{-i Δt H} U |Φ₀⟩ = |Φ₀⟩ - i Δt H̄ |Φ₀⟩ + O(Δt^2)` as `Δt → 0` in
`EuclideanSpace ℂ ι`. -/
theorem spqe_residual_state_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (φ₀ : ι) :
    (fun Δt : ℝ ↦
      WithLp.toLp 2 ((Uᴴ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) * U) *ᵥ (ket φ₀).ofLp) -
      (ket φ₀ - (Complex.I * (Δt : ℂ)) • WithLp.toLp 2 ((Uᴴ * H * U) *ᵥ (ket φ₀).ofLp)))
      =O[𝓝 (0 : ℝ)] (fun Δt : ℝ ↦ Δt ^ 2) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  set Hbar := Uᴴ * H * U
  set A : Matrix ι ι ℂ := (-Complex.I) • Hbar
  have hmat := exp_sub_one_sub_smul_isBigO A
  have hrew : ∀ Δt : ℝ,
      Uᴴ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) * U -
        (1 - (Complex.I * (Δt : ℂ)) • Hbar) =
        NormedSpace.exp (Δt • A) - 1 - Δt • A := by
    intro Δt
    rw [spqe_short_time_conjugation H U hU Δt]
    have hsm : (-Complex.I * (Δt : ℂ)) • Hbar = Δt • A := by
      ext i j; simp [A, Complex.real_smul]; ring
    have hsm2 : -((Complex.I * (Δt : ℂ)) • Hbar) = Δt • A := by
      ext i j; simp [A, Complex.real_smul]; ring
    rw [hsm, sub_sub, ← hsm2]
    abel
  let L : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ (ket φ₀).ofLp)
        map_add' := fun M N ↦ by ext i; simp [Matrix.add_mulVec]
        map_smul' := fun r M ↦ by
          ext i
          simp [Matrix.mulVec, dotProduct, Complex.real_smul] }
  have hL : (fun Δt : ℝ ↦ L (NormedSpace.exp (Δt • A) - 1 - Δt • A)) =O[𝓝 (0 : ℝ)]
      (fun Δt : ℝ ↦ Δt ^ 2) :=
    (L.isBigO_comp _ _).trans hmat
  refine hL.congr' (Eventually.of_forall fun Δt ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [← hrew Δt]
  ext i
  simp [L, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Off-diagonal projection of the SPQE residual state (`main.tex:444`):
for every `μ ≠ φ₀`, `⟨Φ_μ | R^(k)⟩ = -i Δt c_μ^(k) + O(Δt^2)` as `Δt → 0`. -/
theorem spqe_offDiag_overlap_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) {φ₀ μ : ι} (hμ : μ ≠ φ₀) :
    (fun Δt : ℝ ↦
      ((Uᴴ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) * U) *ᵥ (ket φ₀).ofLp) μ -
      (-Complex.I * (Δt : ℂ) * residualAmp (Uᴴ * H * U) φ₀ μ))
      =O[𝓝 (0 : ℝ)] (fun Δt : ℝ ↦ Δt ^ 2) := by
  have hvec := spqe_residual_state_isBigO H U hU φ₀
  let proj : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v.ofLp μ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hproj := (proj.isBigO_comp _ _).trans hvec
  refine hproj.congr' (Eventually.of_forall fun Δt ↦ ?_) EventuallyEq.rfl
  have hcol : ((Uᴴ * H * U) *ᵥ (ket φ₀).ofLp) μ = (Uᴴ * H * U) μ φ₀ := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single φ₀]
    · simp [ket_apply]
    · intro ν _ hν; simp [ket_apply, hν]
    · intro h; exact absurd (Finset.mem_univ φ₀) h
  change (WithLp.toLp 2
      ((Uᴴ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) * U) *ᵥ (ket φ₀).ofLp) -
      (ket φ₀ - (Complex.I * (Δt : ℂ)) • WithLp.toLp 2 ((Uᴴ * H * U) *ᵥ (ket φ₀).ofLp))).ofLp μ = _
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, ket_apply, hμ,
    ite_false, hcol, residualAmp_of_ne _ hμ, smul_eq_mul]
  ring

end Papers.arxiv_2603_08025
