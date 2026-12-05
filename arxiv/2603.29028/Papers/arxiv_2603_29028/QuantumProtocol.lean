module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Dilho Alves, João Carlos Alves
   Barata, "The Contextual Modal Logic of a Wigner's Friend Generalization", arXiv:2603.29028
   (v1), https://arxiv.org/abs/2603.29028v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantum Protocol, Born's Rule (Q), and Global State Factorizations

This module formalizes Section II ("Generalized Wigner's Friend Gedankenexperiment",
`ArticleQuantumContextualLogic.tex`, lines 66–155) and the Hilbert-space / Born-rule calculations
of Section IV ("Frauchinger-Renner No-Go Result", lines 250–304 and 366–372) of Felipe Dilho Alves
and João Carlos Alves Barata, *The Contextual Modal Logic of a Wigner's Friend Generalization*
(`arXiv:2603.29028v1`), on canonical Mathlib complex Hilbert spaces (`InnerProductSpace ℂ`,
`EuclideanSpace ℂ`, `ContinuousLinearMap`, `InnerProductSpace.rankOne`, `IsStarProjection`):

- **Condition (Q) (Born's rule, Section IV, line 252)**: rank-1 orthogonal projection
  `rankOneProj ξ := InnerProductSpace.rankOne ℂ ξ ξ`, Born probability
  `bornProb P ψ := (⟪ψ, P ψ⟫_ℂ).re`, certainty `bornProb (rankOneProj ξ) ψ = 1` when
  `rankOneProj ξ ψ = ψ` for a unit vector `‖ψ‖ = 1` (`inner_rankOneProj_self_of_fixed`,
  `bornProb_rankOneProj_of_fixed`), and impossibility `bornProb (rankOneProj ξ) ψ = 0` when
  `⟪ξ, ψ⟫_ℂ = 0` (`rankOneProj_eq_zero_of_ortho`, `bornProb_rankOneProj_of_ortho`).
- **Condition (S) (Hilbert-space operator univaluation, Section IV, line 256)**:
  if $P_\xi \psi = \psi$, then $(\id - P_\xi)\psi = 0$ (`one_sub_apply_eq_zero_iff`).
- **Two-level quantum systems $\mathscr{H}_S$ and $\mathscr{H}_F$ (Section II, lines 138–150)**:
  canonical 2-dimensional complex Hilbert space `QubitSpace := EuclideanSpace ℂ (Fin 2)` with
  orthonormal basis $\{\varphi, \psi\}$ (`ketPhi`, `ketPsi`) and $\{\xi, \zeta\}$ (`ketXi`,
  `ketZeta`), Step $t^{[n]} = 0$ initial state $\sqrt{1/3}\,\varphi + \sqrt{2/3}\,\psi$
  (`initialStateS1`) with Born probabilities $1/3$ and $2/3$, and conditional $S_2$ states
  `stateS2GivenPhi = φ` (with zero $\psi$-probability, justifying Eq. 10 `\label{prop2}`) and
  `stateS2GivenPsi = √(1/2)(φ + ψ)` (with equal $1/2$ probabilities for $\varphi$ and $\psi$).
- **Laboratory Hilbert space $\mathscr{H}_L = \mathscr{H}_S \otimes \mathscr{H}_F$ and $W_1, W_2$
  measurement basis (Steps $t^{[n]} = 2, 3$, lines 145–147, 283–286)**:
  `LabSpace := EuclideanSpace ℂ (Fin 2 × Fin 2)`, orthonormal product basis
  $\{\varphi \otimes \xi, \varphi \otimes \zeta, \psi \otimes \xi, \psi \otimes \zeta\}$,
  the 4-element entangled measurement basis
  $\{\sqrt{1/2}(\varphi \otimes \xi \pm \psi \otimes \zeta),
  \sqrt{1/2}(\psi \otimes \xi \pm \varphi \otimes \zeta)\}$ (`labBasisPlus`, `ketChi`,
  `labBasisCrossPlus`, `labBasisCrossMinus`), star-projection $P_\chi$ (`projChi`), and
  orthogonality $P_\chi \Psi_{L_2 \mid \psi} = 0$ justifying Eq. (9).
- **Global two-laboratory state $\Psi_{\mathrm{global}} \in \mathscr{H}_{L_1} \otimes
  \mathscr{H}_{L_2}$, Eqs. (11), (12), (29), and halting probability $1/12$ (lines 293–303,
  366–372)**:
  `GlobalSpace := EuclideanSpace ℂ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))`, bilinear tensor product
  `labTensor : LabSpace → LabSpace → GlobalSpace` preserving inner products
  (`inner_labTensor`), global state `globalState` (Eq. 11, line 295), $W_1$-basis factorization
  `globalState_eq_w1_factorization` (Eq. 12, line 299) and orthogonality justifying Eq. (13),
  3-term global decomposition `globalState_eq_three_term_decomposition`
  (Eq. 29, line 368), halting inner product
  $\langle \chi_{L_1} \otimes \chi_{L_2}, \Psi_{\mathrm{global}} \rangle = \frac{1}{2\sqrt{3}}$,
  and halting Born probability $\left|\frac{1}{2\sqrt{3}}\right|^2 = \frac{1}{12} > 0$
  (`bornProb_halting_globalState`).
-/

public section

namespace Papers.arxiv_2603_29028

open scoped ComplexOrder InnerProductSpace

/-! ### Condition (Q) (Born's Rule) and Condition (S) (Operator Univaluation) -/

section GeneralHilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rank-1 orthogonal projection operator $P_\xi = |\xi\rangle\langle\xi| : H \toL[\mathbb{C}] H$
associated with a vector $\xi \in H$ (`InnerProductSpace.rankOne ℂ ξ ξ`). -/
noncomputable def rankOneProj (ξ : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ ξ ξ

@[simp]
theorem rankOneProj_apply (ξ ψ : H) :
    rankOneProj ξ ψ = ⟪ξ, ψ⟫_ℂ • ξ :=
  InnerProductSpace.rankOne_apply ξ ξ ψ

/-- For any unit vector $\|\xi\| = 1$, $P_\xi$ is a self-adjoint projection (`IsStarProjection`). -/
theorem isStarProjection_rankOneProj [CompleteSpace H] {ξ : H} (hξ : ‖ξ‖ = 1) :
    IsStarProjection (rankOneProj ξ) :=
  InnerProductSpace.isStarProjection_rankOne_self hξ

/-- Born expectation / probability $\mathrm{Re}\,\langle \psi, P \psi \rangle$ of an operator
$P : H \toL[\mathbb{C}] H$ in state $\psi \in H$ (Condition **(Q)**, Section IV, line 252). -/
def bornProb (P : H →L[ℂ] H) (ψ : H) : ℝ :=
  (⟪ψ, P ψ⟫_ℂ).re

@[simp]
theorem bornProb_apply (P : H →L[ℂ] H) (ψ : H) :
    bornProb P ψ = (⟪ψ, P ψ⟫_ℂ).re := by rfl

/-- Complex Born amplitude identity
$\langle \psi, P_\xi \psi \rangle = |\langle \xi, \psi \rangle|^2$. -/
theorem inner_rankOneProj_self (ξ ψ : H) :
    ⟪ψ, rankOneProj ξ ψ⟫_ℂ = ((‖⟪ξ, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankOneProj_apply, inner_smul_right, ← inner_conj_symm ξ ψ, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.norm_conj]

/-- Born's rule for a rank-1 projection $P_\xi$:
$\mathrm{bornProb}(P_\xi, \psi) = \|\langle \xi, \psi \rangle\|^2$. -/
theorem bornProb_rankOneProj (ξ ψ : H) :
    bornProb (rankOneProj ξ) ψ = ‖⟪ξ, ψ⟫_ℂ‖ ^ 2 := by
  rw [bornProb_apply, inner_rankOneProj_self, Complex.ofReal_re]

/-- **Condition (Q) (Born's rule certainty, Section IV, line 252)**:
for a normalized vector $\|\psi\| = 1$, if $P_\xi \psi = \psi$, then $\psi$ is a scalar multiple
of $\xi$ ($\psi = \langle \xi, \psi \rangle \xi$), $\langle \psi, P_\xi \psi \rangle = 1$, and
$\mathrm{bornProb}(P_\xi, \psi) = 1$. -/
theorem inner_rankOneProj_self_of_fixed {ξ ψ : H} (hψ : ‖ψ‖ = 1)
    (hfix : rankOneProj ξ ψ = ψ) :
    ⟪ψ, rankOneProj ξ ψ⟫_ℂ = 1 := by
  rw [hfix, inner_self_eq_norm_sq_to_K, hψ]
  norm_num

/-- Real Born probability form of **Condition (Q)** (Section IV, line 252):
if $\|\psi\| = 1$ and $P_\xi \psi = \psi$, then $\mathrm{bornProb}(P_\xi, \psi) = 1$. -/
theorem bornProb_rankOneProj_of_fixed {ξ ψ : H} (hψ : ‖ψ‖ = 1)
    (hfix : rankOneProj ξ ψ = ψ) :
    bornProb (rankOneProj ξ) ψ = 1 := by
  rw [bornProb_apply, inner_rankOneProj_self_of_fixed hψ hfix, Complex.one_re]

/-- If $\langle \xi, \psi \rangle = 0$, then $P_\xi \psi = 0$. -/
theorem rankOneProj_eq_zero_of_ortho {ξ ψ : H} (horth : ⟪ξ, ψ⟫_ℂ = 0) :
    rankOneProj ξ ψ = 0 := by
  rw [rankOneProj_apply, horth, zero_smul]

/-- If $\langle \xi, \psi \rangle = 0$, then $\mathrm{bornProb}(P_\xi, \psi) = 0$. -/
theorem bornProb_rankOneProj_of_ortho {ξ ψ : H} (horth : ⟪ξ, ψ⟫_ℂ = 0) :
    bornProb (rankOneProj ξ) ψ = 0 := by
  rw [bornProb_rankOneProj, horth, norm_zero, sq, mul_zero]

/-- **Condition (S) (Operator univaluation, Section IV, line 256)**:
$P_\xi \psi = \psi$ at time $t$ if and only if $(\id - P_\xi)\psi = 0$ at time $t$. -/
theorem one_sub_apply_eq_zero_iff (P : H →L[ℂ] H) (ψ : H) :
    (1 - P) ψ = 0 ↔ P ψ = ψ := by
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

end GeneralHilbertSpace

/-! ### Section II: Two-Level Quantum Systems $\mathscr{H}_S$ and $\mathscr{H}_F$ (lines 138–144) -/

/-- Canonical two-level complex Hilbert space $\mathbb{C}^2$ representing the system state spaces
$\mathscr{H}_{S_i}$ and experimenter memory spaces $\mathscr{H}_{F_i}$ (Section II, lines 138–140).
-/
abbrev QubitSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- Basis vector $\varphi = |0\rangle \in \mathscr{H}_S$ (Section II, line 138). -/
noncomputable def ketPhi : QubitSpace :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

/-- Basis vector $\psi = |1\rangle \in \mathscr{H}_S$ (Section II, line 138). -/
noncomputable def ketPsi : QubitSpace :=
  EuclideanSpace.single (1 : Fin 2) (1 : ℂ)

/-- Basis vector $\xi = |0\rangle \in \mathscr{H}_F$ recording outcome $\varphi$
(Section II, line 138). -/
noncomputable abbrev ketXi : QubitSpace := ketPhi

/-- Basis vector $\zeta = |1\rangle \in \mathscr{H}_F$ recording outcome $\psi$
(Section II, line 138). -/
noncomputable abbrev ketZeta : QubitSpace := ketPsi

private lemma inner_single_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) :
    ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ = 0 := by
  simp [EuclideanSpace.single, PiLp.inner_apply, hij]

theorem inner_ketPhi_self : ⟪ketPhi, ketPhi⟫_ℂ = 1 := by
  simp [ketPhi]

theorem inner_ketPsi_self : ⟪ketPsi, ketPsi⟫_ℂ = 1 := by
  simp [ketPsi]

@[simp]
theorem inner_ketPhi_ketPsi : ⟪ketPhi, ketPsi⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)

@[simp]
theorem inner_ketPsi_ketPhi : ⟪ketPsi, ketPhi⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)

@[simp]
theorem norm_ketPhi : ‖ketPhi‖ = 1 := by
  simp [ketPhi]

@[simp]
theorem norm_ketPsi : ‖ketPsi‖ = 1 := by
  simp [ketPsi]

/-- Step $t^{[n]} = 0$ initial state of system $S_1$ prepared by agent $F_1$
(Section II, line 141): $\sqrt{\frac{1}{3}}\,\varphi + \sqrt{\frac{2}{3}}\,\psi \in \mathscr{H}_S$.
-/
noncomputable def initialStateS1 : QubitSpace :=
  (Real.sqrt (1 / 3 : ℝ) : ℂ) • ketPhi + (Real.sqrt (2 / 3 : ℝ) : ℂ) • ketPsi

/-- In Step $t^{[n]} = 0$, the Born probability that $F_1$ measures $\varphi$ on $S_1$ is $1/3$. -/
theorem bornProb_ketPhi_initialStateS1 :
    bornProb (rankOneProj ketPhi) initialStateS1 = 1 / 3 := by
  rw [bornProb_rankOneProj]
  have hinner : ⟪ketPhi, initialStateS1⟫_ℂ = (Real.sqrt (1 / 3 : ℝ) : ℂ) := by
    simp [initialStateS1, inner_add_right, inner_smul_right]
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

/-- In Step $t^{[n]} = 0$, the Born probability that $F_1$ measures $\psi$ on $S_1$ is $2/3$. -/
theorem bornProb_ketPsi_initialStateS1 :
    bornProb (rankOneProj ketPsi) initialStateS1 = 2 / 3 := by
  rw [bornProb_rankOneProj]
  have hinner : ⟪ketPsi, initialStateS1⟫_ℂ = (Real.sqrt (2 / 3 : ℝ) : ℂ) := by
    simp [initialStateS1, inner_add_right, inner_smul_right]
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

/-- State of $S_2$ prepared by $F_1$ when $F_1$ measures $\varphi$ on $S_1$
(Step $t^{[n]} = 0$, line 141): $S_2 = \varphi$. -/
noncomputable def stateS2GivenPhi : QubitSpace := ketPhi

/-- State of $S_2$ prepared by $F_1$ when $F_1$ measures $\psi$ on $S_1$
(Step $t^{[n]} = 0$, line 141): $S_2 = \sqrt{\frac{1}{2}}(\varphi + \psi)$. -/
noncomputable def stateS2GivenPsi : QubitSpace :=
  (Real.sqrt (1 / 2 : ℝ) : ℂ) • (ketPhi + ketPsi)

/-- Quantum justification of Eq. (10) (`\label{prop2}`, Section IV, lines 288–291):
if $F_1$ measured $\varphi$, $S_2$ is sent in state $\varphi$, for which the Born probability of
$F_2$ measuring $\psi$ is strictly zero ($P_\psi \varphi = 0$); hence if $F_2$ measures
$S_2 = \psi$, $F_1$ cannot have measured $\varphi$ and must have measured $S_1 = \psi$. -/
theorem rankOneProj_ketPsi_stateS2GivenPhi :
    rankOneProj ketPsi stateS2GivenPhi = 0 :=
  rankOneProj_eq_zero_of_ortho inner_ketPsi_ketPhi

theorem bornProb_ketPsi_stateS2GivenPhi :
    bornProb (rankOneProj ketPsi) stateS2GivenPhi = 0 :=
  bornProb_rankOneProj_of_ortho inner_ketPsi_ketPhi

/-- Equal $1/2$ Born probabilities when $F_1$ measures $S_1 = \psi$ (Section IV, line 283:
"after $F_2$ measures $S_2 = \sqrt{\frac{1}{2}}(\varphi + \psi)$ in the basis $\{\varphi, \psi\}$
it has as much chance of measuring $\varphi$ as it has for measuring $\psi$"). -/
theorem bornProb_ketPhi_stateS2GivenPsi :
    bornProb (rankOneProj ketPhi) stateS2GivenPsi = 1 / 2 := by
  rw [bornProb_rankOneProj]
  have hinner : ⟪ketPhi, stateS2GivenPsi⟫_ℂ = (Real.sqrt (1 / 2 : ℝ) : ℂ) := by
    simp [stateS2GivenPsi, inner_add_right, inner_smul_right]
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

theorem bornProb_ketPsi_stateS2GivenPsi :
    bornProb (rankOneProj ketPsi) stateS2GivenPsi = 1 / 2 := by
  rw [bornProb_rankOneProj]
  have hinner : ⟪ketPsi, stateS2GivenPsi⟫_ℂ = (Real.sqrt (1 / 2 : ℝ) : ℂ) := by
    simp [stateS2GivenPsi, inner_add_right, inner_smul_right]
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

/-! ### Single-Laboratory Space $\mathscr{H}_L = \mathscr{H}_S \otimes \mathscr{H}_F$ -/

/-- Canonical 4-dimensional complex Hilbert space $\mathscr{H}_L = \mathscr{H}_S \otimes
\mathscr{H}_F \cong \mathbb{C}^{\mathrm{Fin}\,2 \times \mathrm{Fin}\,2}$ of a single laboratory
$L_i = S_i \otimes F_i$ (Section II, lines 68, 95, 145). -/
abbrev LabSpace : Type := EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- Product basis vector $\varphi \otimes \xi \in \mathscr{H}_L$. -/
noncomputable def ketPhiXi : LabSpace :=
  EuclideanSpace.single ((0, 0) : Fin 2 × Fin 2) (1 : ℂ)

/-- Product basis vector $\varphi \otimes \zeta \in \mathscr{H}_L$. -/
noncomputable def ketPhiZeta : LabSpace :=
  EuclideanSpace.single ((0, 1) : Fin 2 × Fin 2) (1 : ℂ)

/-- Product basis vector $\psi \otimes \xi \in \mathscr{H}_L$. -/
noncomputable def ketPsiXi : LabSpace :=
  EuclideanSpace.single ((1, 0) : Fin 2 × Fin 2) (1 : ℂ)

/-- Product basis vector $\psi \otimes \zeta \in \mathscr{H}_L$. -/
noncomputable def ketPsiZeta : LabSpace :=
  EuclideanSpace.single ((1, 1) : Fin 2 × Fin 2) (1 : ℂ)

theorem inner_ketPhiXi_self : ⟪ketPhiXi, ketPhiXi⟫_ℂ = 1 := by simp [ketPhiXi]
theorem inner_ketPhiZeta_self : ⟪ketPhiZeta, ketPhiZeta⟫_ℂ = 1 := by simp [ketPhiZeta]
theorem inner_ketPsiXi_self : ⟪ketPsiXi, ketPsiXi⟫_ℂ = 1 := by simp [ketPsiXi]
theorem inner_ketPsiZeta_self : ⟪ketPsiZeta, ketPsiZeta⟫_ℂ = 1 := by simp [ketPsiZeta]

@[simp] theorem inner_ketPhiXi_ketPhiZeta : ⟪ketPhiXi, ketPhiZeta⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPhiXi_ketPsiXi : ⟪ketPhiXi, ketPsiXi⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPhiXi_ketPsiZeta : ⟪ketPhiXi, ketPsiZeta⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPhiZeta_ketPhiXi : ⟪ketPhiZeta, ketPhiXi⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPhiZeta_ketPsiXi : ⟪ketPhiZeta, ketPsiXi⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPhiZeta_ketPsiZeta : ⟪ketPhiZeta, ketPsiZeta⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPsiXi_ketPhiXi : ⟪ketPsiXi, ketPhiXi⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPsiXi_ketPhiZeta : ⟪ketPsiXi, ketPhiZeta⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPsiXi_ketPsiZeta : ⟪ketPsiXi, ketPsiZeta⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPsiZeta_ketPhiXi : ⟪ketPsiZeta, ketPhiXi⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPsiZeta_ketPhiZeta : ⟪ketPsiZeta, ketPhiZeta⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)
@[simp] theorem inner_ketPsiZeta_ketPsiXi : ⟪ketPsiZeta, ketPsiXi⟫_ℂ = 0 :=
  inner_single_of_ne (by decide)

/-- First vector $\sqrt{\frac{1}{2}}(\varphi \otimes \xi + \psi \otimes \zeta)$ of the orthogonal
measurement basis of $W_1$ and $W_2$ (Step $t^{[n]} = 2$, line 145), which is also the state of
laboratory $L_2$ after $F_2$'s measurement when $F_1$ measures $S_1 = \psi$
(Section IV, line 284). -/
noncomputable def labBasisPlus : LabSpace :=
  (Real.sqrt (1 / 2 : ℝ) : ℂ) • (ketPhiXi + ketPsiZeta)

/-- Second vector $\chi = \sqrt{\frac{1}{2}}(\varphi \otimes \xi - \psi \otimes \zeta)$ of the
orthogonal measurement basis of $W_1$ and $W_2$ (Step $t^{[n]} = 2$, line 145; Section IV,
lines 284 and 300). -/
noncomputable def ketChi : LabSpace :=
  (Real.sqrt (1 / 2 : ℝ) : ℂ) • (ketPhiXi - ketPsiZeta)

/-- Third vector $\sqrt{\frac{1}{2}}(\psi \otimes \xi + \varphi \otimes \zeta)$ of the orthogonal
measurement basis of $W_1$ and $W_2$ (Step $t^{[n]} = 2$, line 145). -/
noncomputable def labBasisCrossPlus : LabSpace :=
  (Real.sqrt (1 / 2 : ℝ) : ℂ) • (ketPsiXi + ketPhiZeta)

/-- Fourth vector $\sqrt{\frac{1}{2}}(\psi \otimes \xi - \varphi \otimes \zeta)$ of the orthogonal
measurement basis of $W_1$ and $W_2$ (Step $t^{[n]} = 2$, line 145). -/
noncomputable def labBasisCrossMinus : LabSpace :=
  (Real.sqrt (1 / 2 : ℝ) : ℂ) • (ketPsiXi - ketPhiZeta)

/-- Orthogonal projection $P_\chi \equiv P_{\sqrt{1/2}(\varphi \otimes \xi - \psi \otimes \zeta)}$
used by $W_1$ and $W_2$ to measure laboratories $L_1$ and $L_2$ (Steps $t^{[n]} = 2, 3$,
lines 145–147). -/
noncomputable def projChi : LabSpace →L[ℂ] LabSpace :=
  rankOneProj ketChi

@[simp]
theorem projChi_apply (v : LabSpace) :
    projChi v = ⟪ketChi, v⟫_ℂ • ketChi := by rfl

@[simp]
theorem ketPhiXi_ofLp_zero :
    ketPhiXi.ofLp (0, 0) = 1 := by
  simp [ketPhiXi, EuclideanSpace.single]

@[simp]
theorem ketPsiZeta_ofLp_zero :
    ketPsiZeta.ofLp (0, 0) = 0 := by
  simp [ketPsiZeta, EuclideanSpace.single]

@[simp]
theorem inner_ketChi_ketPsiZeta :
    ⟪ketChi, ketPsiZeta⟫_ℂ = -(Real.sqrt (1 / 2 : ℝ) : ℂ) := by
  simp only [ketChi, inner_smul_left, inner_sub_left, inner_ketPhiXi_ketPsiZeta,
    inner_ketPsiZeta_self, Complex.conj_ofReal]
  ring

@[simp]
theorem inner_ketPsiZeta_ketChi :
    ⟪ketPsiZeta, ketChi⟫_ℂ = -(Real.sqrt (1 / 2 : ℝ) : ℂ) := by
  simp only [ketChi, inner_smul_right, inner_sub_right, inner_ketPsiZeta_ketPhiXi,
    inner_ketPsiZeta_self]
  ring

theorem projChi_ketPsiZeta_ofLp_zero :
    (projChi ketPsiZeta).ofLp (0, 0) = -1 / 2 := by
  have hhalf : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [projChi_apply, inner_ketChi_ketPsiZeta, ketChi, smul_smul]
  simp only [PiLp.smul_apply, PiLp.sub_apply, ketPhiXi_ofLp_zero, ketPsiZeta_ofLp_zero,
    smul_eq_mul, sub_zero, mul_one]
  linear_combination -hhalf

private lemma csqrt_half_mul_self :
    (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 / 2)]
  norm_num

theorem inner_ketChi_self : ⟪ketChi, ketChi⟫_ℂ = 1 := by
  simp only [ketChi, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_ketPhiXi_self, inner_ketPhiXi_ketPsiZeta, inner_ketPsiZeta_ketPhiXi,
    inner_ketPsiZeta_self, Complex.conj_ofReal]
  linear_combination 2 * csqrt_half_mul_self

@[simp]
theorem norm_ketChi : ‖ketChi‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg ketChi), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_ketChi_self]
  simp

/-- $P_\chi$ is a self-adjoint projection (`IsStarProjection`) on $\mathscr{H}_L$. -/
theorem isStarProjection_projChi : IsStarProjection projChi :=
  isStarProjection_rankOneProj norm_ketChi

theorem inner_labBasisPlus_self : ⟪labBasisPlus, labBasisPlus⟫_ℂ = 1 := by
  simp only [labBasisPlus, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_ketPhiXi_self, inner_ketPhiXi_ketPsiZeta, inner_ketPsiZeta_ketPhiXi,
    inner_ketPsiZeta_self, Complex.conj_ofReal]
  linear_combination 2 * csqrt_half_mul_self

/-- Orthogonality of $\chi = \sqrt{\frac{1}{2}}(\varphi \otimes \xi - \psi \otimes \zeta)$ and
$\Psi_{L_2 \mid \psi} = \sqrt{\frac{1}{2}}(\varphi \otimes \xi + \psi \otimes \zeta)$
(Section IV, line 284). -/
@[simp]
theorem inner_ketChi_labBasisPlus : ⟪ketChi, labBasisPlus⟫_ℂ = 0 := by
  simp only [ketChi, labBasisPlus, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_add_right, inner_ketPhiXi_self, inner_ketPhiXi_ketPsiZeta, inner_ketPsiZeta_ketPhiXi,
    inner_ketPsiZeta_self, Complex.conj_ofReal]
  ring

/-- Orthogonality of $\chi$ with $\varphi \otimes \xi + \psi \otimes \zeta$. -/
@[simp]
theorem inner_ketChi_ketPhiXi_add_ketPsiZeta :
    ⟪ketChi, ketPhiXi + ketPsiZeta⟫_ℂ = 0 := by
  simp only [ketChi, inner_smul_left, inner_sub_left, inner_add_right, inner_ketPhiXi_self,
    inner_ketPhiXi_ketPsiZeta, inner_ketPsiZeta_ketPhiXi, inner_ketPsiZeta_self,
    Complex.conj_ofReal]
  ring

/-- Inner product of $\chi$ with $\varphi \otimes \xi - \psi \otimes \zeta$ equals $\sqrt{2}$. -/
theorem inner_ketChi_ketPhiXi_sub_ketPsiZeta :
    ⟪ketChi, ketPhiXi - ketPsiZeta⟫_ℂ = 2 * (Real.sqrt (1 / 2 : ℝ) : ℂ) := by
  simp only [ketChi, inner_smul_left, inner_sub_left, inner_sub_right, inner_ketPhiXi_self,
    inner_ketPhiXi_ketPsiZeta, inner_ketPsiZeta_ketPhiXi, inner_ketPsiZeta_self,
    Complex.conj_ofReal]
  ring

/-- Quantum justification of Eq. (9) (`\label{prop1}`, Section IV, lines 283–286):
when $F_1$ measures $S_1 = \psi$, laboratory $L_2$ is in state
$\Psi_{L_2 \mid \psi} = \sqrt{\frac{1}{2}}(\varphi \otimes \xi + \psi \otimes \zeta)$, which is
orthogonal to $\chi$, so $P_\chi \Psi_{L_2 \mid \psi} = 0$ and the Born probability of $W_2$
obtaining $P_\chi L_2 \neq 0$ is zero. -/
theorem projChi_labBasisPlus : projChi labBasisPlus = 0 :=
  rankOneProj_eq_zero_of_ortho inner_ketChi_labBasisPlus

theorem bornProb_projChi_labBasisPlus : bornProb projChi labBasisPlus = 0 :=
  bornProb_rankOneProj_of_ortho inner_ketChi_labBasisPlus

/-! ### Global Two-Laboratory Hilbert Space $\mathscr{H}_{L_1} \otimes \mathscr{H}_{L_2}$ -/

/-- Canonical 16-dimensional complex Hilbert space
$\mathscr{H}_{L_1} \otimes \mathscr{H}_{L_2} = \mathscr{H}_{S_1} \otimes \mathscr{H}_{F_1}
\otimes \mathscr{H}_{S_2} \otimes \mathscr{H}_{F_2}$ of the two-laboratory experiment
(Section IV, lines 295 and 367). -/
abbrev GlobalSpace : Type :=
  EuclideanSpace ℂ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))

/-- Tensor product $x \otimes y \in \mathscr{H}_{L_1} \otimes \mathscr{H}_{L_2}$ of two single-lab
state vectors $x, y \in \mathscr{H}_L$. -/
noncomputable def labTensor (x y : LabSpace) : GlobalSpace :=
  WithLp.toLp 2 fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ x.ofLp p.1 * y.ofLp p.2

@[simp]
theorem labTensor_ofLp (x y : LabSpace) (i j : Fin 2 × Fin 2) :
    (labTensor x y).ofLp (i, j) = x.ofLp i * y.ofLp j := by rfl

theorem labTensor_add_left (x₁ x₂ y : LabSpace) :
    labTensor (x₁ + x₂) y = labTensor x₁ y + labTensor x₂ y := by
  ext ⟨i, j⟩
  simp [labTensor, add_mul]

theorem labTensor_add_right (x y₁ y₂ : LabSpace) :
    labTensor x (y₁ + y₂) = labTensor x y₁ + labTensor x y₂ := by
  ext ⟨i, j⟩
  simp [labTensor, mul_add]

theorem labTensor_sub_left (x₁ x₂ y : LabSpace) :
    labTensor (x₁ - x₂) y = labTensor x₁ y - labTensor x₂ y := by
  ext ⟨i, j⟩
  simp [labTensor, sub_mul]

theorem labTensor_sub_right (x y₁ y₂ : LabSpace) :
    labTensor x (y₁ - y₂) = labTensor x y₁ - labTensor x y₂ := by
  ext ⟨i, j⟩
  simp [labTensor, mul_sub]

theorem labTensor_smul_left (c : ℂ) (x y : LabSpace) :
    labTensor (c • x) y = c • labTensor x y := by
  ext ⟨i, j⟩
  simp [labTensor, mul_assoc]

theorem labTensor_smul_right (c : ℂ) (x y : LabSpace) :
    labTensor x (c • y) = c • labTensor x y := by
  ext ⟨i, j⟩
  simp [labTensor, mul_left_comm]

/-- Multiplicativity of the inner product on tensor products in `GlobalSpace`:
$\langle x_1 \otimes y_1, x_2 \otimes y_2 \rangle =
\langle x_1, x_2 \rangle \langle y_1, y_2 \rangle$. -/
theorem inner_labTensor (x₁ y₁ x₂ y₂ : LabSpace) :
    ⟪labTensor x₁ y₁, labTensor x₂ y₂⟫_ℂ = ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [labTensor_ofLp, RCLike.inner_apply, map_mul]
  ring

/-! ### Equations (11), (12), (29), and the $1/12$ Halting Probability (lines 293–303, 366–372) -/

/-- The global 4-system state $\Psi_{\mathrm{global}} \in \mathscr{H}_{L_1} \otimes
\mathscr{H}_{L_2}$ before $W_1$ and $W_2$'s external measurements (Section IV, Eq. 11, line 295,
and line 367):
$$\frac{1}{\sqrt{3}}\bigl(\varphi_{S_1} \otimes \xi_{W_1} \otimes \varphi_{S_2} \otimes \xi_{W_2}
+ \psi_{S_1} \otimes \zeta_{W_1} \otimes \varphi_{S_2} \otimes \xi_{W_2}
+ \psi_{S_1} \otimes \zeta_{W_1} \otimes \psi_{S_2} \otimes \zeta_{W_2}\bigr).$$ -/
noncomputable def globalState : GlobalSpace :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) •
    (labTensor ketPhiXi ketPhiXi +
      labTensor ketPsiZeta ketPhiXi +
      labTensor ketPsiZeta ketPsiZeta)

/-- **Equation (12) ($W_1$-basis factorization of the global state, Section IV, line 299)**:
$$\Psi_{\mathrm{global}} = \sqrt{\frac{2}{3}}\,\frac{1}{\sqrt{2}}
(\varphi_{S_1} \otimes \xi_{W_1} + \psi_{S_1} \otimes \zeta_{W_1}) \otimes
(\varphi_{S_2} \otimes \xi_{W_2})
+ \frac{1}{\sqrt{3}}(\psi_{S_1} \otimes \zeta_{W_1}) \otimes (\psi_{S_2} \otimes \zeta_{W_2}).$$ -/
theorem globalState_eq_w1_factorization :
    globalState =
      ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) • labTensor labBasisPlus ketPhiXi +
        ((1 / Real.sqrt 3 : ℝ) : ℂ) • labTensor ketPsiZeta ketPsiZeta := by
  have hsqrt : (Real.sqrt (2 / 3 : ℝ) : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / 3)]
    have hmul : (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 := by ring
    rw [hmul, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hcsqrt : ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
    exact_mod_cast hsqrt
  rw [globalState, labBasisPlus, labTensor_smul_left, labTensor_add_left, smul_smul, hcsqrt,
    smul_add, smul_add, add_assoc]

/-- Quantum justification of Eq. (13) (`\label{prop8}`, Section IV, lines 293–303):
the first term $\sqrt{\frac{2}{3}}\,\mathrm{labBasisPlus} \otimes (\varphi_{S_2} \otimes \xi_{W_2})$
of Eq. (12) is orthogonal to $\chi_{L_1} \otimes v$ for every $v \in \mathscr{H}_{L_2}$, so
$\langle \chi_{L_1} \otimes (\varphi_{S_2} \otimes \xi_{W_2}), \Psi_{\mathrm{global}} \rangle = 0$;
when $W_1$ obtains $P_\chi L_1 \neq 0$, only the $\psi_{S_2} \otimes \zeta_{W_2}$ branch overlaps
with $W_1$'s observation, making $W_1$ certain that $F_2$ measured $S_2 = \psi$. -/
theorem inner_ketChi_ketPhiXi_globalState :
    ⟪labTensor ketChi ketPhiXi, globalState⟫_ℂ = 0 := by
  rw [globalState_eq_w1_factorization, inner_add_right, inner_smul_right, inner_smul_right,
    inner_labTensor, inner_labTensor, inner_ketChi_labBasisPlus, inner_ketPhiXi_ketPsiZeta]
  ring

/-- Nonzero overlap of $\Psi_{\mathrm{global}}$ with the $\chi_{L_1} \otimes (\psi_{S_2} \otimes
\zeta_{W_2})$ branch (Section IV, line 300). -/
theorem inner_ketChi_ketPsiZeta_globalState :
    ⟪labTensor ketChi ketPsiZeta, globalState⟫_ℂ =
      -((1 / Real.sqrt 3 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) := by
  rw [globalState_eq_w1_factorization, inner_add_right, inner_smul_right, inner_smul_right,
    inner_labTensor, inner_labTensor, inner_ketChi_labBasisPlus, inner_ketPsiZeta_self]
  have hchi : ⟪ketChi, ketPsiZeta⟫_ℂ = -(Real.sqrt (1 / 2 : ℝ) : ℂ) := by
    simp only [ketChi, inner_smul_left, inner_sub_left, inner_ketPhiXi_ketPsiZeta,
      inner_ketPsiZeta_self, Complex.conj_ofReal]
    ring
  rw [hchi]
  ring

/-- **Equation (29) (Three-term decomposition of $\Psi_{\mathrm{global}}$, Section IV, line 368)**:
$$\Psi_{\mathrm{global}} = \frac{1}{\sqrt{3}}\bigl[(\varphi_{S_1} \otimes \xi_{W_1} +
\psi_{S_1} \otimes \zeta_{W_1}) \otimes (\varphi_{S_2} \otimes \xi_{W_2} +
\tfrac{1}{2}\psi_{S_2} \otimes \zeta_{W_2})\bigr]$$
$$- \frac{1}{4\sqrt{3}}(\varphi_{S_1} \otimes \xi_{W_1} - \psi_{S_1} \otimes \zeta_{W_1}) \otimes
(\varphi_{S_2} \otimes \xi_{W_2} + \psi_{S_2} \otimes \zeta_{W_2})
+ \frac{1}{2\sqrt{3}}\,\chi_{L_1} \otimes \chi_{L_2}.$$ -/
theorem globalState_eq_three_term_decomposition :
    globalState =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        labTensor (ketPhiXi + ketPsiZeta) (ketPhiXi + (1 / 2 : ℂ) • ketPsiZeta) -
      ((1 / (4 * Real.sqrt 3) : ℝ) : ℂ) •
        labTensor (ketPhiXi - ketPsiZeta) (ketPhiXi + ketPsiZeta) +
      ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) •
        labTensor ketChi ketChi := by
  have hchi : labTensor ketChi ketChi =
      (1 / 2 : ℂ) • labTensor (ketPhiXi - ketPsiZeta) (ketPhiXi - ketPsiZeta) := by
    rw [ketChi, labTensor_smul_left, labTensor_smul_right, smul_smul, csqrt_half_mul_self]
  rw [hchi, globalState]
  simp only [labTensor_add_left, labTensor_add_right, labTensor_sub_left, labTensor_sub_right,
    labTensor_smul_right, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ext ⟨i, j⟩
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Halting state vector $\chi_{L_1} \otimes \chi_{L_2} \in \mathscr{H}_{L_1} \otimes
\mathscr{H}_{L_2}$ corresponding to both $W_1$ and $W_2$ obtaining non-null $P_\chi$ outcomes
(Section IV, lines 366–369). -/
noncomputable def haltingState : GlobalSpace :=
  labTensor ketChi ketChi

/-- Joint halting projection $P_{\chi_{L_1} \otimes \chi_{L_2}}$ on $\mathscr{H}_{L_1} \otimes
\mathscr{H}_{L_2}$. -/
noncomputable def haltingProj : GlobalSpace →L[ℂ] GlobalSpace :=
  rankOneProj haltingState

/-- From the 3-term decomposition of Eq. (29) (line 368), the inner product of the halting state
$\chi_{L_1} \otimes \chi_{L_2}$ with $\Psi_{\mathrm{global}}$ is $\frac{1}{2\sqrt{3}}$
(Section IV, line 369). -/
theorem inner_haltingState_globalState :
    ⟪haltingState, globalState⟫_ℂ = ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) := by
  rw [haltingState, globalState_eq_three_term_decomposition, inner_add_right, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_labTensor, inner_labTensor,
    inner_labTensor, inner_ketChi_ketPhiXi_add_ketPsiZeta, inner_ketChi_self]
  simp

/-- **Halting probability $= 1/12$** (Section I, line 62; Section IV, line 369):
the Born probability of the halting outcome $(P_\chi L_1 \neq 0) \wedge (P_\chi L_2 \neq 0)$ in
the global state $\Psi_{\mathrm{global}}$ is
$$\left|\frac{1}{2\sqrt{3}}\right|^2 = \frac{1}{12}.$$ -/
theorem bornProb_halting_globalState :
    bornProb haltingProj globalState = 1 / 12 := by
  rw [haltingProj, bornProb_rankOneProj, inner_haltingState_globalState, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hsq : (1 / (2 * Real.sqrt 3) : ℝ) ^ 2 = 1 / 12 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
    norm_num
  exact hsq

/-- The halting Born probability $1/12$ is strictly positive, justifying by Born's rule **(Q)** the
existence of the halting outcome scenario $s \in \Sigma$ in Eq. (30) (Section IV, line 371). -/
theorem bornProb_halting_globalState_pos :
    0 < bornProb haltingProj globalState := by
  rw [bornProb_halting_globalState]
  norm_num

end Papers.arxiv_2603_29028
