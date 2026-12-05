module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Core Definitions for Hamiltonian Normal Forms

This module formalizes the foundational objects from Sections 1 and 2 of
D. Treschev, *Combinatorics of Hamiltonian Normal Forms* (`arXiv:2605.02839` v2):

- Phase-space formal power series $\mathbb{C}\llbracket x_1,\ldots,x_n,y_1,\ldots,y_n\rrbracket$
  modeled on `MvPowerSeries (Fin n ⊕ Fin n) ℂ`.
- Multi-index helpers $(\alpha,\beta) \in \mathbb{N}^n \times \mathbb{N}^n$, degree
  $|\alpha| + |\beta|$, resonance difference
  $\delta(\alpha,\beta) = \beta - \alpha \in \mathbb{Z}^n$
  (Definition 2.1), and resonance condition $\langle \lambda, \beta - \alpha \rangle = 0$.
- The space $\mathcal{F}$ of formal series $F = O_3(x,y)$ (`HigherOrderSeries n`).
- The canonical Poisson bracket
  $\{F_1, F_2\} = \sum_{j=1}^n (\partial_{y_j} F_1 \partial_{x_j} F_2 -
  \partial_{x_j} F_1 \partial_{y_j} F_2)$.
- The semisimple quadratic Hamiltonian $H_2 = \sum_{j=1}^n \lambda_j x_j y_j$ and the three
  linear operators $\mathcal{D}$, $\mathcal{A}$, and $\mathcal{B}$ on formal power series and on
  $\mathcal{F}$.
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators
open MvPowerSeries

public section

/-- Variable index type for the $2n$ phase-space coordinates $(x_1,\ldots,x_n,y_1,\ldots,y_n)$,
where `Sum.inl j` represents $x_j$ and `Sum.inr j` represents $y_j$. -/
abbrev PhaseVar (n : ℕ) : Type := Fin n ⊕ Fin n

/-- The algebra of formal power series in $2n$ complex phase-space variables
$(x_1,\ldots,x_n,y_1,\ldots,y_n)$. -/
abbrev FormalSeries (n : ℕ) : Type := MvPowerSeries (PhaseVar n) ℂ

/-- Multi-index $(\alpha, \beta) \in \mathbb{N}^n \times \mathbb{N}^n$ encoded as a finitely
supported exponent function on `PhaseVar n = Fin n ⊕ Fin n`. -/
noncomputable def phaseMultiIndex {n : ℕ} (α β : Fin n → ℕ) : PhaseVar n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim α β)

@[simp]
theorem phaseMultiIndex_inl {n : ℕ} (α β : Fin n → ℕ) (j : Fin n) :
    phaseMultiIndex α β (Sum.inl j) = α j := by
  rfl

@[simp]
theorem phaseMultiIndex_inr {n : ℕ} (α β : Fin n → ℕ) (j : Fin n) :
    phaseMultiIndex α β (Sum.inr j) = β j := by
  rfl

/-- Extract the $x$-exponent multi-index $\alpha \in \mathbb{N}^n$ from a phase-space exponent
$d : \mathrm{PhaseVar}\ n \to_0 \mathbb{N}$. -/
def alphaOf {n : ℕ} (d : PhaseVar n →₀ ℕ) (j : Fin n) : ℕ :=
  d (Sum.inl j)

/-- Extract the $y$-exponent multi-index $\beta \in \mathbb{N}^n$ from a phase-space exponent
$d : \mathrm{PhaseVar}\ n \to_0 \mathbb{N}$. -/
def betaOf {n : ℕ} (d : PhaseVar n →₀ ℕ) (j : Fin n) : ℕ :=
  d (Sum.inr j)

@[simp]
theorem alphaOf_apply {n : ℕ} (d : PhaseVar n →₀ ℕ) (j : Fin n) :
    alphaOf d j = d (Sum.inl j) := by
  rfl

@[simp]
theorem betaOf_apply {n : ℕ} (d : PhaseVar n →₀ ℕ) (j : Fin n) :
    betaOf d j = d (Sum.inr j) := by
  rfl

@[simp]
theorem alphaOf_phaseMultiIndex {n : ℕ} (α β : Fin n → ℕ) :
    alphaOf (phaseMultiIndex α β) = α := by
  rfl

@[simp]
theorem betaOf_phaseMultiIndex {n : ℕ} (α β : Fin n → ℕ) :
    betaOf (phaseMultiIndex α β) = β := by
  rfl

@[simp]
theorem phaseMultiIndex_alphaOf_betaOf {n : ℕ} (d : PhaseVar n →₀ ℕ) :
    phaseMultiIndex (alphaOf d) (betaOf d) = d := by
  ext v
  rcases v with j | j <;> rfl

@[simp]
theorem phaseMultiIndex_zero {n : ℕ} :
    phaseMultiIndex (0 : Fin n → ℕ) (0 : Fin n → ℕ) = 0 := by
  ext v
  rcases v with j | j <;> rfl

@[simp]
theorem phaseMultiIndex_add {n : ℕ} (α₁ β₁ α₂ β₂ : Fin n → ℕ) :
    phaseMultiIndex (α₁ + α₂) (β₁ + β₂) = phaseMultiIndex α₁ β₁ + phaseMultiIndex α₂ β₂ := by
  ext v
  rcases v with j | j <;> rfl

/-- Total degree $|\alpha| = \sum_{j=1}^n \alpha_j$ of a multi-index $\alpha \in \mathbb{N}^n$. -/
def multiIndexNorm {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n, α j

theorem multiIndexNorm_def {n : ℕ} (α : Fin n → ℕ) :
    multiIndexNorm α = ∑ j : Fin n, α j := by
  rfl

@[simp]
theorem multiIndexNorm_zero {n : ℕ} :
    multiIndexNorm (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexNorm]

@[simp]
theorem multiIndexNorm_add {n : ℕ} (α β : Fin n → ℕ) :
    multiIndexNorm (α + β) = multiIndexNorm α + multiIndexNorm β := by
  simp [multiIndexNorm, Finset.sum_add_distrib]

/-- Total degree $\deg(d) = |\alpha| + |\beta|$ of a phase-space multi-index $d$. -/
def totalDeg {n : ℕ} (d : PhaseVar n →₀ ℕ) : ℕ :=
  multiIndexNorm (alphaOf d) + multiIndexNorm (betaOf d)

theorem totalDeg_def {n : ℕ} (d : PhaseVar n →₀ ℕ) :
    totalDeg d = multiIndexNorm (alphaOf d) + multiIndexNorm (betaOf d) := by
  rfl

@[simp]
theorem totalDeg_phaseMultiIndex {n : ℕ} (α β : Fin n → ℕ) :
    totalDeg (phaseMultiIndex α β) = multiIndexNorm α + multiIndexNorm β := by
  rfl

@[simp]
theorem totalDeg_zero {n : ℕ} : totalDeg (0 : PhaseVar n →₀ ℕ) = 0 := by
  simp [totalDeg, multiIndexNorm, alphaOf, betaOf]

@[simp]
theorem totalDeg_add {n : ℕ} (d₁ d₂ : PhaseVar n →₀ ℕ) :
    totalDeg (d₁ + d₂) = totalDeg d₁ + totalDeg d₂ := by
  simp only [totalDeg, multiIndexNorm, alphaOf, betaOf, Finsupp.add_apply,
    Finset.sum_add_distrib]
  omega

theorem totalDeg_eq_sum_univ {n : ℕ} (d : PhaseVar n →₀ ℕ) :
    totalDeg d = ∑ v : PhaseVar n, d v := by
  simp [totalDeg, multiIndexNorm, alphaOf, betaOf, Fintype.sum_sum_type]

@[simp]
theorem totalDeg_single_inl {n : ℕ} (j : Fin n) (k : ℕ) :
    totalDeg (Finsupp.single (Sum.inl j : PhaseVar n) k) = k := by
  rw [totalDeg_eq_sum_univ]
  simp

@[simp]
theorem totalDeg_single_inr {n : ℕ} (j : Fin n) (k : ℕ) :
    totalDeg (Finsupp.single (Sum.inr j : PhaseVar n) k) = k := by
  rw [totalDeg_eq_sum_univ]
  simp

/-- The difference operator $\delta(\alpha, \beta) = \beta - \alpha \in \mathbb{Z}^n$
(Definition 2.1). -/
def delta {n : ℕ} (α β : Fin n → ℕ) (j : Fin n) : ℤ :=
  (β j : ℤ) - (α j : ℤ)

@[simp]
theorem delta_apply {n : ℕ} (α β : Fin n → ℕ) (j : Fin n) :
    delta α β j = (β j : ℤ) - (α j : ℤ) := by
  rfl

/-- The difference operator $\delta(d) = \beta - \alpha \in \mathbb{Z}^n$ on a phase-space
multi-index $d$. -/
def deltaOf {n : ℕ} (d : PhaseVar n →₀ ℕ) : Fin n → ℤ :=
  delta (alphaOf d) (betaOf d)

@[simp]
theorem deltaOf_apply {n : ℕ} (d : PhaseVar n →₀ ℕ) (j : Fin n) :
    deltaOf d j = (d (Sum.inr j) : ℤ) - (d (Sum.inl j) : ℤ) := by
  rfl

@[simp]
theorem deltaOf_phaseMultiIndex {n : ℕ} (α β : Fin n → ℕ) :
    deltaOf (phaseMultiIndex α β) = delta α β := by
  rfl

@[simp]
theorem deltaOf_add {n : ℕ} (d₁ d₂ : PhaseVar n →₀ ℕ) :
    deltaOf (d₁ + d₂) = deltaOf d₁ + deltaOf d₂ := by
  ext j
  simp only [deltaOf_apply, Finsupp.add_apply, Pi.add_apply, Nat.cast_add]
  omega

/-- The bilinear pairing
$\langle \alpha - \beta, \lambda \rangle = \sum_{j=1}^n (\alpha_j - \beta_j)\lambda_j$
appearing in
$\mathcal{D}(x^\alpha y^\beta) = \langle \alpha - \beta, \lambda \rangle x^\alpha y^\beta$. -/
def freqPairing {n : ℕ} (lam : Fin n → ℂ) (d : PhaseVar n →₀ ℕ) : ℂ :=
  ∑ j : Fin n, ((d (Sum.inl j) : ℂ) - (d (Sum.inr j) : ℂ)) * lam j

theorem freqPairing_def {n : ℕ} (lam : Fin n → ℂ) (d : PhaseVar n →₀ ℕ) :
    freqPairing lam d = ∑ j : Fin n, ((d (Sum.inl j) : ℂ) - (d (Sum.inr j) : ℂ)) * lam j := by
  rfl

@[simp]
theorem freqPairing_phaseMultiIndex {n : ℕ} (lam : Fin n → ℂ) (α β : Fin n → ℕ) :
    freqPairing lam (phaseMultiIndex α β) =
      ∑ j : Fin n, ((α j : ℂ) - (β j : ℂ)) * lam j := by
  rfl

/-- The resonance pairing
$\langle \lambda, \beta - \alpha \rangle = \sum_{j=1}^n \lambda_j (\beta_j - \alpha_j)
= -\langle \alpha - \beta, \lambda \rangle$. -/
def resPairing {n : ℕ} (lam : Fin n → ℂ) (α β : Fin n → ℕ) : ℂ :=
  ∑ j : Fin n, lam j * (delta α β j : ℂ)

theorem resPairing_eq_neg_freqPairing {n : ℕ} (lam : Fin n → ℂ) (α β : Fin n → ℕ) :
    resPairing lam α β = -freqPairing lam (phaseMultiIndex α β) := by
  simp only [resPairing, delta_apply, freqPairing_phaseMultiIndex, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- A multi-index $(\alpha, \beta)$ is resonant with respect to $\lambda \in \mathbb{C}^n$ if
$\langle \lambda, \beta - \alpha \rangle = 0$ (equivalently
$\langle \alpha - \beta, \lambda \rangle = 0$). -/
def IsResonant {n : ℕ} (lam : Fin n → ℂ) (d : PhaseVar n →₀ ℕ) : Prop :=
  freqPairing lam d = 0

@[simp]
theorem isResonant_iff {n : ℕ} (lam : Fin n → ℂ) (d : PhaseVar n →₀ ℕ) :
    IsResonant lam d ↔ freqPairing lam d = 0 := by
  rfl

/-- Coordinate variable $x_j$ in `FormalSeries n`. -/
noncomputable def varX {n : ℕ} (j : Fin n) : FormalSeries n :=
  MvPowerSeries.X (Sum.inl j)

/-- Coordinate variable $y_j$ in `FormalSeries n`. -/
noncomputable def varY {n : ℕ} (j : Fin n) : FormalSeries n :=
  MvPowerSeries.X (Sum.inr j)

/-- Partial derivative $\partial / \partial x_j$ on `FormalSeries n`. -/
noncomputable def pderivX {n : ℕ} (j : Fin n) :
    Derivation ℂ (FormalSeries n) (FormalSeries n) :=
  MvPowerSeries.pderiv (Sum.inl j)

/-- Partial derivative $\partial / \partial y_j$ on `FormalSeries n`. -/
noncomputable def pderivY {n : ℕ} (j : Fin n) :
    Derivation ℂ (FormalSeries n) (FormalSeries n) :=
  MvPowerSeries.pderiv (Sum.inr j)

@[simp]
theorem coeff_pderivX {n : ℕ} (j : Fin n) (F : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (pderivX j F) =
      coeff (d + Finsupp.single (Sum.inl j) 1) F * ((d (Sum.inl j) : ℂ) + 1) := by
  simp [pderivX, MvPowerSeries.coeff_pderiv]

@[simp]
theorem coeff_pderivY {n : ℕ} (j : Fin n) (F : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (pderivY j F) =
      coeff (d + Finsupp.single (Sum.inr j) 1) F * ((d (Sum.inr j) : ℂ) + 1) := by
  simp [pderivY, MvPowerSeries.coeff_pderiv]

/-- The canonical Poisson bracket associated with the symplectic form $dy \wedge dx$
(Section 1, page 1):
$$\{F_1, F_2\} = \sum_{j=1}^n \left(
  \frac{\partial F_1}{\partial y_j}\frac{\partial F_2}{\partial x_j} -
  \frac{\partial F_1}{\partial x_j}\frac{\partial F_2}{\partial y_j}\right).$$ -/
noncomputable def poissonBracket {n : ℕ} (F₁ F₂ : FormalSeries n) : FormalSeries n :=
  ∑ j : Fin n, (pderivY j F₁ * pderivX j F₂ - pderivX j F₁ * pderivY j F₂)

theorem poissonBracket_def {n : ℕ} (F₁ F₂ : FormalSeries n) :
    poissonBracket F₁ F₂ =
      ∑ j : Fin n, (pderivY j F₁ * pderivX j F₂ - pderivX j F₁ * pderivY j F₂) := by
  rfl

@[simp]
theorem poissonBracket_zero_left {n : ℕ} (F : FormalSeries n) :
    poissonBracket 0 F = 0 := by
  simp [poissonBracket]

@[simp]
theorem poissonBracket_zero_right {n : ℕ} (F : FormalSeries n) :
    poissonBracket F 0 = 0 := by
  simp [poissonBracket]

@[simp]
theorem poissonBracket_self {n : ℕ} (F : FormalSeries n) :
    poissonBracket F F = 0 := by
  simp [poissonBracket, mul_comm]

theorem poissonBracket_swap {n : ℕ} (F₁ F₂ : FormalSeries n) :
    poissonBracket F₁ F₂ = -poissonBracket F₂ F₁ := by
  simp only [poissonBracket, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem poissonBracket_add_left {n : ℕ} (F₁ F₂ G : FormalSeries n) :
    poissonBracket (F₁ + F₂) G = poissonBracket F₁ G + poissonBracket F₂ G := by
  simp only [poissonBracket, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem poissonBracket_add_right {n : ℕ} (F G₁ G₂ : FormalSeries n) :
    poissonBracket F (G₁ + G₂) = poissonBracket F G₁ + poissonBracket F G₂ := by
  simp only [poissonBracket, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem poissonBracket_sub_left {n : ℕ} (F₁ F₂ G : FormalSeries n) :
    poissonBracket (F₁ - F₂) G = poissonBracket F₁ G - poissonBracket F₂ G := by
  simp only [poissonBracket, map_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem poissonBracket_sub_right {n : ℕ} (F G₁ G₂ : FormalSeries n) :
    poissonBracket F (G₁ - G₂) = poissonBracket F G₁ - poissonBracket F G₂ := by
  simp only [poissonBracket, map_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

@[simp]
theorem poissonBracket_neg_left {n : ℕ} (F G : FormalSeries n) :
    poissonBracket (-F) G = -poissonBracket F G := by
  have h := poissonBracket_sub_left 0 F G
  simpa using h

@[simp]
theorem poissonBracket_neg_right {n : ℕ} (F G : FormalSeries n) :
    poissonBracket F (-G) = -poissonBracket F G := by
  have h := poissonBracket_sub_right F 0 G
  simpa using h

theorem poissonBracket_smul_left {n : ℕ} (c : ℂ) (F G : FormalSeries n) :
    poissonBracket (c • F) G = c • poissonBracket F G := by
  simp only [poissonBracket, Derivation.map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, smul_sub]

theorem poissonBracket_smul_right {n : ℕ} (c : ℂ) (F G : FormalSeries n) :
    poissonBracket F (c • G) = c • poissonBracket F G := by
  simp only [poissonBracket, Derivation.map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, mul_smul_comm, smul_sub]

theorem poissonBracket_mul_right {n : ℕ} (F G₁ G₂ : FormalSeries n) :
    poissonBracket F (G₁ * G₂) =
      poissonBracket F G₁ * G₂ + G₁ * poissonBracket F G₂ := by
  simp only [poissonBracket, Derivation.leibniz, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul]
  ring

theorem poissonBracket_pow_right {n : ℕ} (F G : FormalSeries n) (m : ℕ) :
    poissonBracket F (G ^ m) = (m : ℂ) • (poissonBracket F G * G ^ (m - 1)) := by
  induction m with
  | zero =>
    simp [poissonBracket, pderivX, pderivY]
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [pow_succ G (m + 1), poissonBracket_mul_right, ih]
      simp only [Nat.add_sub_cancel]
      rw [smul_mul_assoc, mul_assoc, ← pow_succ G m, mul_comm (G ^ (m + 1))]
      rw [Nat.cast_add (m + 1) 1, Nat.cast_one, add_smul, one_smul]

/-- The semisimple quadratic Hamiltonian $H_2 = \sum_{j=1}^n \lambda_j x_j y_j$ in
linearly normal (LN) coordinates (equation (1.3)). -/
noncomputable def quadHamiltonian {n : ℕ} (lam : Fin n → ℂ) : FormalSeries n :=
  ∑ j : Fin n, lam j • (varX j * varY j)

theorem quadHamiltonian_def {n : ℕ} (lam : Fin n → ℂ) :
    quadHamiltonian lam = ∑ j : Fin n, lam j • (varX j * varY j) := by
  rfl

/-- The vector space $\mathcal{F}$ of formal series $F = O_3(x,y)$ whose Taylor coefficients
of total degree $< 3$ vanish (Section 1, page 2). -/
def HigherOrderSeries (n : ℕ) : Submodule ℂ (FormalSeries n) where
  carrier := {F : FormalSeries n | ∀ d : PhaseVar n →₀ ℕ, totalDeg d < 3 → coeff d F = 0}
  add_mem' {F G} hF hG d hd := by
    rw [map_add, hF d hd, hG d hd, add_zero]
  zero_mem' d _ := by
    simp
  smul_mem' c {F} hF d hd := by
    rw [map_smul, hF d hd, smul_zero]

@[simp]
theorem mem_higherOrderSeries_iff {n : ℕ} {F : FormalSeries n} :
    F ∈ HigherOrderSeries n ↔ ∀ d : PhaseVar n →₀ ℕ, totalDeg d < 3 → coeff d F = 0 := by
  rfl

/-- Homogeneous degree-$m$ projection
$F_m = \sum_{|\alpha|+|\beta|=m} F_{\alpha\beta} x^\alpha y^\beta$ on `FormalSeries n`. -/
noncomputable def homPart {n : ℕ} (m : ℕ) : FormalSeries n →ₗ[ℂ] FormalSeries n where
  toFun F d := if totalDeg d = m then coeff d F else 0
  map_add' F G := by
    ext d
    change (if totalDeg d = m then coeff d (F + G) else 0) =
      (if totalDeg d = m then coeff d F else 0) + (if totalDeg d = m then coeff d G else 0)
    rw [map_add]
    split_ifs <;> simp
  map_smul' c F := by
    ext d
    change (if totalDeg d = m then coeff d (c • F) else 0) =
      c * (if totalDeg d = m then coeff d F else 0)
    rw [map_smul, smul_eq_mul]
    split_ifs <;> simp

@[simp]
theorem coeff_homPart {n : ℕ} (m : ℕ) (F : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (homPart m F) = if totalDeg d = m then coeff d F else 0 := by
  rfl

/-- A formal series $F$ is homogeneous of total degree $m$ if all its nonzero coefficients
have total degree $m$. -/
def IsHomogeneousDeg {n : ℕ} (m : ℕ) (F : FormalSeries n) : Prop :=
  ∀ d : PhaseVar n →₀ ℕ, totalDeg d ≠ m → coeff d F = 0

@[simp]
theorem isHomogeneousDeg_iff {n : ℕ} (m : ℕ) (F : FormalSeries n) :
    IsHomogeneousDeg m F ↔ ∀ d : PhaseVar n →₀ ℕ, totalDeg d ≠ m → coeff d F = 0 := by
  rfl

theorem isHomogeneousDeg_homPart {n : ℕ} (m : ℕ) (F : FormalSeries n) :
    IsHomogeneousDeg m (homPart m F) := by
  intro d hd
  simp [hd]

theorem mem_higherOrderSeries_of_isHomogeneousDeg {n : ℕ} {m : ℕ} (hm : 3 ≤ m)
    {F : FormalSeries n} (hF : IsHomogeneousDeg m F) :
    F ∈ HigherOrderSeries n := by
  intro d hd
  exact hF d (by omega)

/-- The operator $\mathcal{D} : F \mapsto \{H_2, F\}$ on `FormalSeries n`
(Section 2.3, page 4), given in LN coordinates by multiplying each $(x^\alpha y^\beta)$-coefficient
by $\langle \alpha - \beta, \lambda \rangle$. -/
noncomputable def opD {n : ℕ} (lam : Fin n → ℂ) : FormalSeries n →ₗ[ℂ] FormalSeries n where
  toFun F d := freqPairing lam d * coeff d F
  map_add' F G := by
    ext d
    change freqPairing lam d * coeff d (F + G) =
      freqPairing lam d * coeff d F + freqPairing lam d * coeff d G
    rw [map_add, mul_add]
  map_smul' c F := by
    ext d
    change freqPairing lam d * coeff d (c • F) = c * (freqPairing lam d * coeff d F)
    rw [map_smul, smul_eq_mul, mul_left_comm]

@[simp]
theorem coeff_opD {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (opD lam F) = freqPairing lam d * coeff d F := by
  rfl

/-- The averaging operator $\mathcal{A}$ on `FormalSeries n` (Section 2.3, page 5),
retaining resonant terms ($\langle \alpha - \beta, \lambda \rangle = 0$) and annihilating
non-resonant terms. -/
noncomputable def opA {n : ℕ} (lam : Fin n → ℂ) : FormalSeries n →ₗ[ℂ] FormalSeries n where
  toFun F d := if freqPairing lam d = 0 then coeff d F else 0
  map_add' F G := by
    ext d
    change (if freqPairing lam d = 0 then coeff d (F + G) else 0) =
      (if freqPairing lam d = 0 then coeff d F else 0) +
        (if freqPairing lam d = 0 then coeff d G else 0)
    rw [map_add]
    split_ifs <;> simp
  map_smul' c F := by
    ext d
    change (if freqPairing lam d = 0 then coeff d (c • F) else 0) =
      c * (if freqPairing lam d = 0 then coeff d F else 0)
    rw [map_smul, smul_eq_mul]
    split_ifs <;> simp

@[simp]
theorem coeff_opA {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (opA lam F) = if freqPairing lam d = 0 then coeff d F else 0 := by
  rfl

/-- The partial inverse operator $\mathcal{B}$ on `FormalSeries n` (Corollary 2.1, page 5),
dividing each non-resonant coefficient ($\langle \alpha - \beta, \lambda \rangle \ne 0$) by
$\langle \alpha - \beta, \lambda \rangle$ and annihilating resonant terms. -/
noncomputable def opB {n : ℕ} (lam : Fin n → ℂ) : FormalSeries n →ₗ[ℂ] FormalSeries n where
  toFun F d :=
    if freqPairing lam d = 0 then 0 else coeff d F / freqPairing lam d
  map_add' F G := by
    ext d
    change (if freqPairing lam d = 0 then 0 else coeff d (F + G) / freqPairing lam d) =
      (if freqPairing lam d = 0 then 0 else coeff d F / freqPairing lam d) +
        (if freqPairing lam d = 0 then 0 else coeff d G / freqPairing lam d)
    rw [map_add]
    split_ifs
    · simp
    · ring
  map_smul' c F := by
    ext d
    change (if freqPairing lam d = 0 then 0 else coeff d (c • F) / freqPairing lam d) =
      c * (if freqPairing lam d = 0 then 0 else coeff d F / freqPairing lam d)
    rw [map_smul, smul_eq_mul]
    split_ifs
    · simp
    · ring

@[simp]
theorem coeff_opB {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (opB lam F) =
      if freqPairing lam d = 0 then 0 else coeff d F / freqPairing lam d := by
  rfl

/-- Action $F \circ \phi^t$ of the time-$t$ flow $\phi^t(x, y) = (e^{\lambda_1 t} x_1, \ldots,
e^{\lambda_n t} x_n, e^{-\lambda_1 t} y_1, \ldots, e^{-\lambda_n t} y_n)$ of the quadratic
Hamiltonian $H_2$ on `FormalSeries n` (Lemma 2.2, page 5). -/
noncomputable def linearFlowAction {n : ℕ} (lam : Fin n → ℂ) (t : ℝ) :
    FormalSeries n →ₗ[ℂ] FormalSeries n where
  toFun F d := Complex.exp (freqPairing lam d * (t : ℂ)) * coeff d F
  map_add' F G := by
    ext d
    change Complex.exp (freqPairing lam d * (t : ℂ)) * coeff d (F + G) =
      Complex.exp (freqPairing lam d * (t : ℂ)) * coeff d F +
        Complex.exp (freqPairing lam d * (t : ℂ)) * coeff d G
    rw [map_add, mul_add]
  map_smul' c F := by
    ext d
    change Complex.exp (freqPairing lam d * (t : ℂ)) * coeff d (c • F) =
      c * (Complex.exp (freqPairing lam d * (t : ℂ)) * coeff d F)
    rw [map_smul, smul_eq_mul, mul_left_comm]

@[simp]
theorem coeff_linearFlowAction {n : ℕ} (lam : Fin n → ℂ) (t : ℝ) (F : FormalSeries n)
    (d : PhaseVar n →₀ ℕ) :
    coeff d (linearFlowAction lam t F) =
      Complex.exp (freqPairing lam d * (t : ℂ)) * coeff d F := by
  rfl

end

end Papers.arxiv_2605_02839
