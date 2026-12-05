module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kaczorowski, Alberto Perelli, "A note
   on the invariants of the $L$-functions", arXiv:2603.13889v1, https://arxiv.org/abs/2603.13889v1,
   DOI: https://doi.org/10.7169/facm/240908-15-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SelbergClass.ConreyGhosh
public import PaperLib.NumberTheory.SelbergClass.ExtendedClass
public import Mathlib.FieldTheory.RatFunc.Basic

import PaperLib.NumberTheory.SelbergClass.BasicInvariants

/-!
# Functional Equation Data, Rational Extensions, and Formula Stability

Core definitions for J. Kaczorowski and A. Perelli, *A note on the invariants of the
$L$-functions* (`arXiv:2603.13889v1`, Funct. Approx. Comment. Math. 73 (2025), no. 1, 91–96):

- Tuple-indexed functional equation data $(\omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$ and
  its canonical representation as a `SelbergClass.GammaFactor`.
- Functional-equation equivalence of admissible Gamma factors and the notion of an invariant of
  functional-equation data (globally across admissible Gamma factors, across $\mathcal{S}^\sharp$,
  and relative to a fixed $F \in \mathcal{S}^\sharp$).
- Factored rational-extended Gamma factors $R(s)\gamma(s)$ with
  $R(s) = \kappa \prod_{j=1}^l (s - \alpha_j) / \prod_{j=1}^m (s - \beta_j)$ ($\kappa \ne 0$),
  canonical projection to `RatFunc ℂ`, rational extensions
  $I^*(R, \omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$, and the extended Bernoulli
  invariants $H^*(n; R\gamma)$.
- Elementary transformation steps corresponding to the Legendre–Gauss multiplication formula
  (leaving $R(s)$ unchanged as in eq. (1.5)) and the expanding and contracting Euler factorial
  formulae, together with stability of rational extensions under these formulae.

## Main declarations

- `gammaFactorOfData`: converts tuple data $(\omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$
  into `SelbergClass.GammaFactor`.
- `BasicInvariants`, `basicInvariantsOfGammaFactor`: Kaczorowski–Perelli basic invariant triple
  $(\omega^*, q, (H_n)_{n \in \mathbb{N}})$.
- `FunctionalEquationEquiv`, `IsInvariant`, `IsInvariantFor`, `IsSelbergInvariant`: equivalence of
  admissible Gamma factors up to nonzero constant scaling and functional-equation invariance.
- `RationalGammaFactor`, `toRatFunc`, `hStarInvariant`, `RationalExtension`: rational-extended
  Gamma factors $R(s)\gamma(s)$, projection to `RatFunc ℂ`, extended $H^*$-invariants, and
  rational extensions of invariants.
- `MultStep`, `FactExpandStep`, `FactContractStep`, `FormulaStep`, `FormulaReachable`,
  `IsStableUnderFormulae`: multiplication and factorial transformation steps and stability.

## Source correspondence

- `note-invar.tex` (`arXiv:2603.13889v1`):
  - Section 1: `gammaFactorOfData`,
    `FunctionalEquationEquiv`, `IsInvariant`, `IsInvariantFor`, `IsSelbergInvariant`.
  - Section 1: `RationalGammaFactor`,
    `RationalGammaFactor.IsConstant`, `RationalGammaFactor.toRatFunc`, `RationalExtension`,
    `MultStep`, `FactExpandStep`, `FactContractStep`, `IsStableUnderFormulae`.
  - Section 2: `RationalGammaFactor.eval`,
    `RationalGammaFactor.hStarInvariant`.

## Formalization Notes

None.
-/

public section

open Complex Filter Polynomial Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2603_13889

open SelbergClass

/-! ### 1. Tuple Data and `GammaFactor` Bridge -/

/-- Construct a `SelbergClass.GammaFactor` from tuple-indexed functional equation data
$(\omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$ with $\boldsymbol{\lambda} \in \mathbb{R}^r$
and $\boldsymbol{\mu} \in \mathbb{C}^r$. -/
def gammaFactorOfData {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ) (mu : Fin r → ℂ) :
    GammaFactor where
  omega := ω
  conductor := Q
  factors := Finset.univ.val.map fun j ↦ (lam j, mu j)

@[simp, grind =]
theorem gammaFactorOfData_omega {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ)
    (mu : Fin r → ℂ) : (gammaFactorOfData ω Q lam mu).omega = ω := by rfl

@[simp, grind =]
theorem gammaFactorOfData_conductor {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ)
    (mu : Fin r → ℂ) : (gammaFactorOfData ω Q lam mu).conductor = Q := by rfl

@[simp, grind =]
theorem gammaFactorOfData_factors {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ)
    (mu : Fin r → ℂ) :
    (gammaFactorOfData ω Q lam mu).factors = Finset.univ.val.map fun j ↦ (lam j, mu j) := by rfl

/-- Admissibility criterion for tuple-indexed functional equation data. -/
theorem isAdmissible_gammaFactorOfData {r : ℕ} {ω : ℂ} {Q : ℝ} {lam : Fin r → ℝ}
    {mu : Fin r → ℂ} (hω : ‖ω‖ = 1) (hQ : 0 < Q) (hlam : ∀ j, 0 < lam j)
    (hmu : ∀ j, 0 ≤ (mu j).re) : (gammaFactorOfData ω Q lam mu).IsAdmissible := by
  rw [GammaFactor.isAdmissible_def]
  refine ⟨hω, hQ, fun p hp ↦ ?_⟩
  rw [gammaFactorOfData_factors] at hp
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hp
  exact ⟨hlam j, hmu j⟩

/-- Evaluation formula $\gamma(s) = Q^s \prod_{j=1}^r \Gamma(\lambda_j s + \mu_j)$ for
tuple-indexed functional equation data. -/
theorem eval_gammaFactorOfData {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ) (mu : Fin r → ℂ)
    (s : ℂ) :
    (gammaFactorOfData ω Q lam mu).eval s =
      (Q : ℂ) ^ s * ∏ j : Fin r, Complex.Gamma ((lam j : ℂ) * s + mu j) := by
  rw [GammaFactor.eval_def, gammaFactorOfData_conductor, gammaFactorOfData_factors,
    Multiset.map_map]
  rfl

/-- Degree formula $d = 2 \sum_{j=1}^r \lambda_j$ on tuple-indexed functional equation data. -/
theorem degree_gammaFactorOfData {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ) (mu : Fin r → ℂ) :
    (gammaFactorOfData ω Q lam mu).degree = 2 * ∑ j : Fin r, lam j := by
  rw [GammaFactor.degree_def, gammaFactorOfData_factors, Multiset.map_map]
  rfl

/-- Structural conductor formula $q = (2\pi)^d Q^2 \prod_{j=1}^r \lambda_j^{2\lambda_j}$ on
tuple-indexed functional equation data. -/
theorem structuralConductor_gammaFactorOfData {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ)
    (mu : Fin r → ℂ) :
    (gammaFactorOfData ω Q lam mu).structuralConductor =
      (2 * Real.pi) ^ (2 * ∑ j : Fin r, lam j) * Q ^ 2 * ∏ j : Fin r, lam j ^ (2 * lam j) := by
  rw [GammaFactor.structuralConductor_def, degree_gammaFactorOfData, gammaFactorOfData_conductor,
    GammaFactor.archLambdaProd_def, gammaFactorOfData_factors, Multiset.map_map]
  rfl

/-- Invariant root number formula
$\omega^* = \omega \prod_{j=1}^r \lambda_j^{-2\mathrm{i}\,\mathrm{Im}(\mu_j)}$
on tuple-indexed functional equation data. -/
theorem invRootNumber_gammaFactorOfData {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ)
    (mu : Fin r → ℂ) :
    (gammaFactorOfData ω Q lam mu).invRootNumber =
      ω * ∏ j : Fin r, (lam j : ℂ) ^ (-(2 * Complex.I * ((mu j).im : ℂ))) := by
  rw [GammaFactor.invRootNumber_def, gammaFactorOfData_omega, gammaFactorOfData_factors,
    Multiset.map_map]
  rfl

/-- $H$-invariant formula $H(n) = 2 \sum_{j=1}^r B_n(\mu_j) / \lambda_j^{n-1}$ on tuple-indexed
functional equation data. -/
theorem hInvariant_gammaFactorOfData {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ)
    (mu : Fin r → ℂ) (n : ℕ) :
    (gammaFactorOfData ω Q lam mu).hInvariant n =
      2 * ∑ j : Fin r,
        Polynomial.aeval (mu j) (Polynomial.bernoulli n) / ((lam j : ℂ) ^ ((n : ℤ) - 1)) := by
  rw [GammaFactor.hInvariant_def, gammaFactorOfData_factors, Multiset.map_map]
  rfl

/-! ### 2. Basic Invariants and Functional-Equation Equivalence -/

/-- The triple $(\omega^*, q, (H_n)_{n \in \mathbb{N}})$ of Kaczorowski–Perelli basic invariants
characterizing an admissible Gamma factor up to functional-equation equivalence. -/
@[ext] structure BasicInvariants where
  /-- Invariant root number $\omega^*$. -/
  invRootNumber : ℂ
  /-- Structural conductor $q$. -/
  structuralConductor : ℝ
  /-- Sequence of Bernoulli $H$-invariants $(H_n)_{n \in \mathbb{N}}$. -/
  hInvariant : ℕ → ℂ

/-- Extract the basic invariants $(\omega^*, q, (H_n)_{n \in \mathbb{N}})$ of a `GammaFactor`. -/
noncomputable def basicInvariantsOfGammaFactor (g : GammaFactor) : BasicInvariants where
  invRootNumber := g.invRootNumber
  structuralConductor := g.structuralConductor
  hInvariant := g.hInvariant

@[simp, grind =]
theorem basicInvariantsOfGammaFactor_invRootNumber (g : GammaFactor) :
    (basicInvariantsOfGammaFactor g).invRootNumber = g.invRootNumber := by rfl

@[simp, grind =]
theorem basicInvariantsOfGammaFactor_structuralConductor (g : GammaFactor) :
    (basicInvariantsOfGammaFactor g).structuralConductor = g.structuralConductor := by rfl

@[simp, grind =]
theorem basicInvariantsOfGammaFactor_hInvariant (g : GammaFactor) (n : ℕ) :
    (basicInvariantsOfGammaFactor g).hInvariant n = g.hInvariant n := by rfl

/-- Two Gamma factors $g_1, g_2$ are functional-equation equivalent when $g_1(s) = c\,g_2(s)$
identically on $\mathbb{C}$ for some $c \in \mathbb{C}^\times$ with
$\omega_2 = \omega_1 \overline{c} / c$. -/
def FunctionalEquationEquiv (g₁ g₂ : GammaFactor) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ (∀ s : ℂ, g₁.eval s = c * g₂.eval s) ∧
    g₂.omega = g₁.omega * starRingEnd ℂ c / c

theorem functionalEquationEquiv_def (g₁ g₂ : GammaFactor) :
    FunctionalEquationEquiv g₁ g₂ ↔
      ∃ c : ℂ, c ≠ 0 ∧ (∀ s : ℂ, g₁.eval s = c * g₂.eval s) ∧
        g₂.omega = g₁.omega * starRingEnd ℂ c / c := by rfl

/-- Reflexivity of `FunctionalEquationEquiv`. -/
theorem FunctionalEquationEquiv.refl (g : GammaFactor) : FunctionalEquationEquiv g g :=
  ⟨1, one_ne_zero, fun _ ↦ by simp, by simp⟩

/-- Symmetry of `FunctionalEquationEquiv`. -/
theorem FunctionalEquationEquiv.symm {g₁ g₂ : GammaFactor} (h : FunctionalEquationEquiv g₁ g₂) :
    FunctionalEquationEquiv g₂ g₁ := by
  obtain ⟨c, hc, heval, hω⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, fun s ↦ ?_, ?_⟩
  · rw [heval s, inv_mul_cancel_left₀ hc]
  · rw [hω, map_inv₀]
    field_simp [hc, (map_ne_zero (starRingEnd ℂ)).mpr hc]

/-- Transitivity of `FunctionalEquationEquiv`. -/
theorem FunctionalEquationEquiv.trans {g₁ g₂ g₃ : GammaFactor}
    (h₁₂ : FunctionalEquationEquiv g₁ g₂) (h₂₃ : FunctionalEquationEquiv g₂ g₃) :
    FunctionalEquationEquiv g₁ g₃ := by
  obtain ⟨c₁, hc₁, heval₁, hω₁⟩ := h₁₂
  obtain ⟨c₂, hc₂, heval₂, hω₂⟩ := h₂₃
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun s ↦ ?_, ?_⟩
  · rw [heval₁ s, heval₂ s, mul_assoc]
  · rw [hω₂, hω₁, map_mul]
    field_simp [hc₁, hc₂]

/-- Kaczorowski–Perelli (2002) Theorem 1: two admissible Gamma factors sharing identical
`BasicInvariants` are functional-equation equivalent. -/
theorem functionalEquationEquiv_of_basicInvariants_eq {g₁ g₂ : GammaFactor}
    (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible)
    (hd : basicInvariantsOfGammaFactor g₁ = basicInvariantsOfGammaFactor g₂) :
    FunctionalEquationEquiv g₁ g₂ :=
  GammaFactor.eq_const_mul_of_invariants_eq hg₁ hg₂
    (congrArg BasicInvariants.invRootNumber hd)
    (congrArg BasicInvariants.structuralConductor hd)
    (fun n ↦ congrFun (congrArg BasicInvariants.hInvariant hd) n)

/-- Transfer of `HasFunctionalEquation` across `FunctionalEquationEquiv` Gamma factors. -/
theorem HasFunctionalEquation.of_functionalEquationEquiv {F : ℂ → ℂ} {g₁ g₂ : GammaFactor}
    (hfe : HasFunctionalEquation F g₁) (heq : FunctionalEquationEquiv g₁ g₂) :
    HasFunctionalEquation F g₂ := by
  obtain ⟨c, hc, hceval, hcomega⟩ := heq
  rw [hasFunctionalEquation_def] at hfe ⊢
  intro s hs0 hs1
  have h1 := hfe s hs0 hs1
  rw [hceval s, show g₁.conjEval (1 - s) = starRingEnd ℂ c * g₂.conjEval (1 - s) by
    simp [GammaFactor.conjEval_def, hceval]] at h1
  rw [hcomega]
  field_simp [hc]
  linear_combination h1

/-- A function $I$ of admissible Gamma-factor data is an invariant if it takes equal values on
all functional-equation-equivalent admissible Gamma factors. -/
def IsInvariant (I : GammaFactor → ℂ) : Prop :=
  ∀ {g₁ g₂ : GammaFactor}, g₁.IsAdmissible → g₂.IsAdmissible →
    FunctionalEquationEquiv g₁ g₂ → I g₁ = I g₂

theorem isInvariant_def (I : GammaFactor → ℂ) :
    IsInvariant I ↔
      ∀ {g₁ g₂ : GammaFactor}, g₁.IsAdmissible → g₂.IsAdmissible →
        FunctionalEquationEquiv g₁ g₂ → I g₁ = I g₂ := by rfl

/-- A function $I$ of admissible Gamma-factor data is an invariant for a specific $L$-function
$F \in \mathcal{S}^\sharp$ if its value is independent of the choice of admissible Gamma factor
in the functional equation of $F$. -/
def IsInvariantFor (F : ExtendedSelbergFunction) (I : GammaFactor → ℂ) : Prop :=
  ∀ {g₁ g₂ : GammaFactor}, g₁.IsAdmissible → g₂.IsAdmissible →
    HasFunctionalEquation F.funVal g₁ → HasFunctionalEquation F.funVal g₂ → I g₁ = I g₂

theorem isInvariantFor_def (F : ExtendedSelbergFunction) (I : GammaFactor → ℂ) :
    IsInvariantFor F I ↔
      ∀ {g₁ g₂ : GammaFactor}, g₁.IsAdmissible → g₂.IsAdmissible →
        HasFunctionalEquation F.funVal g₁ → HasFunctionalEquation F.funVal g₂ → I g₁ = I g₂ :=
  Iff.rfl

/-- A function $I$ of admissible Gamma-factor data is an invariant across the extended Selberg
class $\mathcal{S}^\sharp$ if `IsInvariantFor F I` holds for every $F \in \mathcal{S}^\sharp$. -/
def IsSelbergInvariant (I : GammaFactor → ℂ) : Prop :=
  ∀ {F : ExtendedSelbergFunction}, F.IsExtendedSelbergClass → IsInvariantFor F I

theorem isSelbergInvariant_def (I : GammaFactor → ℂ) :
    IsSelbergInvariant I ↔
      ∀ {F : ExtendedSelbergFunction}, F.IsExtendedSelbergClass → IsInvariantFor F I := by rfl

/-- Every global functional-equation invariant `IsInvariant I` is an invariant `IsInvariantFor F I`
for every $F \in \mathcal{S}^\sharp$, by Conrey–Ghosh uniqueness. -/
theorem IsInvariant.isInvariantFor {F : ExtendedSelbergFunction}
    (hF : F.IsExtendedSelbergClass) {I : GammaFactor → ℂ} (hI : IsInvariant I) :
    IsInvariantFor F I :=
  fun hg₁ hg₂ hfe₁ hfe₂ ↦ hI hg₁ hg₂ (hF.gammaFactor_eq_const_mul hg₁ hg₂ hfe₁ hfe₂)

/-- Every global functional-equation invariant `IsInvariant I` satisfies `IsSelbergInvariant I`. -/
theorem IsInvariant.isSelbergInvariant {I : GammaFactor → ℂ} (hI : IsInvariant I) :
    IsSelbergInvariant I :=
  fun hF ↦ hI.isInvariantFor hF

/-! ### 3. Rational-Extended Gamma Factors, `RatFunc ℂ` Bridge, and $H^*$-Invariants -/

/-- A rational-extended Gamma factor $R(s)\gamma(s)$ where
$R(s) = \kappa \frac{\prod_{j=1}^l (s - \alpha_j)}{\prod_{j=1}^m (s - \beta_j)}$ is represented
by its leading constant $\kappa$, multiset of zeros $\{\alpha_j\}$, and multiset of poles
$\{\beta_j\}$, paired with an archimedean `GammaFactor` $\gamma(s)$. -/
@[ext] structure RationalGammaFactor where
  /-- Leading nonzero constant $\kappa \in \mathbb{C}^\times$ of $R(s)$. -/
  leadCoeff : ℂ
  /-- Multiset of numerator roots $\alpha_1, \dots, \alpha_l$ of $R(s)$. -/
  zeros : Multiset ℂ
  /-- Multiset of denominator poles $\beta_1, \dots, \beta_m$ of $R(s)$. -/
  poles : Multiset ℂ
  /-- Underlying archimedean Gamma factor $\gamma(s)$ and root number $\omega$. -/
  gamma : GammaFactor

namespace RationalGammaFactor

/-- Embed a pure `GammaFactor` $g$ as the trivial rational extension $1 \cdot g(s)$. -/
def ofGammaFactor (g : GammaFactor) : RationalGammaFactor where
  leadCoeff := 1
  zeros := 0
  poles := 0
  gamma := g

@[simp, grind =]
theorem ofGammaFactor_leadCoeff (g : GammaFactor) : (ofGammaFactor g).leadCoeff = 1 := by rfl

@[simp, grind =]
theorem ofGammaFactor_zeros (g : GammaFactor) : (ofGammaFactor g).zeros = 0 := by rfl

@[simp, grind =]
theorem ofGammaFactor_poles (g : GammaFactor) : (ofGammaFactor g).poles = 0 := by rfl

@[simp, grind =]
theorem ofGammaFactor_gamma (g : GammaFactor) : (ofGammaFactor g).gamma = g := by rfl

/-- Admissibility of a rational-extended Gamma factor: $\kappa \ne 0$ and `gamma.IsAdmissible`. -/
def IsAdmissible (rg : RationalGammaFactor) : Prop :=
  rg.leadCoeff ≠ 0 ∧ rg.gamma.IsAdmissible

theorem isAdmissible_def (rg : RationalGammaFactor) :
    rg.IsAdmissible ↔ rg.leadCoeff ≠ 0 ∧ rg.gamma.IsAdmissible := by rfl

theorem isAdmissible_iff (rg : RationalGammaFactor) :
    rg.IsAdmissible ↔ rg.leadCoeff ≠ 0 ∧ rg.gamma.IsAdmissible := by rfl

/-- Nonvanishing $\kappa \ne 0$ for an admissible `RationalGammaFactor`. -/
theorem IsAdmissible.leadCoeff_ne_zero {rg : RationalGammaFactor} (h : rg.IsAdmissible) :
    rg.leadCoeff ≠ 0 := h.1

/-- Admissibility of the underlying `GammaFactor` of an admissible `RationalGammaFactor`. -/
theorem IsAdmissible.gamma_isAdmissible {rg : RationalGammaFactor} (h : rg.IsAdmissible) :
    rg.gamma.IsAdmissible := h.2

@[simp]
theorem isAdmissible_ofGammaFactor_iff (g : GammaFactor) :
    (ofGammaFactor g).IsAdmissible ↔ g.IsAdmissible :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨one_ne_zero, h⟩⟩

/-- Numerator polynomial $\kappa \prod_{\alpha \in \mathrm{zeros}} (X - \alpha) \in \mathbb{C}[X]$.
-/
noncomputable def numPoly (rg : RationalGammaFactor) : ℂ[X] :=
  Polynomial.C rg.leadCoeff * (rg.zeros.map fun α ↦ Polynomial.X - Polynomial.C α).prod

theorem numPoly_def (rg : RationalGammaFactor) :
    rg.numPoly = Polynomial.C rg.leadCoeff *
      (rg.zeros.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by rfl

/-- Denominator polynomial $\prod_{\beta \in \mathrm{poles}} (X - \beta) \in \mathbb{C}[X]$. -/
noncomputable def denomPoly (rg : RationalGammaFactor) : ℂ[X] :=
  (rg.poles.map fun β ↦ Polynomial.X - Polynomial.C β).prod

theorem denomPoly_def (rg : RationalGammaFactor) :
    rg.denomPoly = (rg.poles.map fun β ↦ Polynomial.X - Polynomial.C β).prod := by rfl

/-- Monicity of `rg.denomPoly`. -/
theorem monic_denomPoly (rg : RationalGammaFactor) : rg.denomPoly.Monic :=
  Polynomial.monic_multiset_prod_of_monic _ _ fun β _ ↦ Polynomial.monic_X_sub_C β

/-- Leading coefficient of `rg.numPoly` equals `rg.leadCoeff`. -/
@[simp, grind =]
theorem leadingCoeff_numPoly (rg : RationalGammaFactor) :
    rg.numPoly.leadingCoeff = rg.leadCoeff := by
  rw [numPoly_def]
  have hm : (rg.zeros.map fun α ↦ Polynomial.X - Polynomial.C α).prod.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun α _ ↦ Polynomial.monic_X_sub_C α
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hm.leadingCoeff, mul_one]

/-- Roots multiset of `rg.numPoly` equals `rg.zeros` when `rg.leadCoeff ≠ 0`. -/
theorem roots_numPoly {rg : RationalGammaFactor} (hlead : rg.leadCoeff ≠ 0) :
    rg.numPoly.roots = rg.zeros := by
  rw [numPoly_def, Polynomial.roots_C_mul _ hlead, Polynomial.roots_multiset_prod_X_sub_C]

/-- Roots multiset of `rg.denomPoly` equals `rg.poles`. -/
@[simp, grind =]
theorem roots_denomPoly (rg : RationalGammaFactor) : rg.denomPoly.roots = rg.poles := by
  rw [denomPoly_def, Polynomial.roots_multiset_prod_X_sub_C]

/-- Canonical rational function $R(X) \in \mathrm{RatFunc}\,\mathbb{C}$ represented by `rg`. -/
noncomputable def toRatFunc (rg : RationalGammaFactor) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) rg.numPoly / algebraMap ℂ[X] (RatFunc ℂ) rg.denomPoly

theorem toRatFunc_def (rg : RationalGammaFactor) :
    rg.toRatFunc =
      algebraMap ℂ[X] (RatFunc ℂ) rg.numPoly / algebraMap ℂ[X] (RatFunc ℂ) rg.denomPoly := by rfl

@[simp, grind =]
theorem toRatFunc_ofGammaFactor (g : GammaFactor) : (ofGammaFactor g).toRatFunc = 1 := by
  simp [toRatFunc_def, numPoly_def, denomPoly_def]

/-- Nonvanishing of `rg.toRatFunc` whenever `rg.leadCoeff ≠ 0`. -/
theorem toRatFunc_ne_zero {rg : RationalGammaFactor} (hlead : rg.leadCoeff ≠ 0) :
    rg.toRatFunc ≠ 0 := by
  rw [toRatFunc_def]
  have hnum : rg.numPoly ≠ 0 := by
    intro h0
    have hlc := congrArg Polynomial.leadingCoeff h0
    rw [leadingCoeff_numPoly, Polynomial.leadingCoeff_zero] at hlc
    exact hlead hlc
  have hden : rg.denomPoly ≠ 0 := rg.monic_denomPoly.ne_zero
  exact div_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hnum)
    ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hden)

/-- Predicate asserting that the rational factor $R(s)$ is a constant rational function
(`rg.zeros = rg.poles`, meaning numerator and denominator linear factors cancel completely in
$\mathbb{C}(s)$). -/
def IsConstant (rg : RationalGammaFactor) : Prop :=
  rg.zeros = rg.poles

theorem isConstant_def (rg : RationalGammaFactor) :
    rg.IsConstant ↔ rg.zeros = rg.poles := by rfl

theorem isConstant_iff (rg : RationalGammaFactor) :
    rg.IsConstant ↔ rg.zeros = rg.poles := by rfl

@[simp]
theorem isConstant_ofGammaFactor (g : GammaFactor) : (ofGammaFactor g).IsConstant := by rfl

/-- Exact equivalence with `RatFunc ℂ`: for $\kappa \ne 0$, `rg.IsConstant` holds if and only if
`rg.toRatFunc` is a nonzero constant `algebraMap ℂ (RatFunc ℂ) c`. -/
theorem isConstant_iff_exists_toRatFunc_eq_const {rg : RationalGammaFactor}
    (hlead : rg.leadCoeff ≠ 0) :
    rg.IsConstant ↔ ∃ c : ℂ, c ≠ 0 ∧ rg.toRatFunc = algebraMap ℂ (RatFunc ℂ) c := by
  have hden_ne : algebraMap ℂ[X] (RatFunc ℂ) rg.denomPoly ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr rg.monic_denomPoly.ne_zero
  have halg : ∀ c : ℂ, algebraMap ℂ (RatFunc ℂ) c = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c) :=
    fun c ↦ by rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) c, Polynomial.algebraMap_eq]
  constructor
  · intro hzp
    refine ⟨rg.leadCoeff, hlead, ?_⟩
    rw [toRatFunc_def, halg, div_eq_iff hden_ne, ← map_mul]
    congr 1
    rw [numPoly_def, denomPoly_def, hzp]
  · rintro ⟨c, hc, hrat⟩
    rw [toRatFunc_def, halg, div_eq_iff hden_ne, ← map_mul] at hrat
    have hpoly := (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) hrat
    have hrt := congrArg Polynomial.roots hpoly
    rw [roots_numPoly hlead, Polynomial.roots_C_mul _ hc, roots_denomPoly] at hrt
    exact hrt

/-- Evaluation of $R(s)\gamma(s)$ at $s \in \mathbb{C}$. -/
noncomputable def eval (rg : RationalGammaFactor) (s : ℂ) : ℂ :=
  rg.leadCoeff *
    ((rg.zeros.map fun α ↦ s - α).prod / (rg.poles.map fun β ↦ s - β).prod) *
    rg.gamma.eval s

theorem eval_def (rg : RationalGammaFactor) (s : ℂ) :
    rg.eval s = rg.leadCoeff *
      ((rg.zeros.map fun α ↦ s - α).prod / (rg.poles.map fun β ↦ s - β).prod) *
      rg.gamma.eval s := by rfl

@[simp, grind =]
theorem eval_ofGammaFactor (g : GammaFactor) (s : ℂ) :
    (ofGammaFactor g).eval s = g.eval s := by
  simp [eval_def]

/-- The extended Kaczorowski–Perelli invariant $H^*(n; R\gamma)$:
$H^*(0; R\gamma) = d_{\boldsymbol{\lambda}}$, and for $n \ge 1$,
$$H^*(n; R\gamma) = 2 \sum_{j=1}^r \frac{B_n(\mu_j)}{\lambda_j^{n-1}}
  + (-1)^n 2n \left(\sum_{j=1}^m \beta_j^{n-1} - \sum_{j=1}^l \alpha_j^{n-1}\right).$$ -/
noncomputable def hStarInvariant (rg : RationalGammaFactor) : ℕ → ℂ
  | 0 => (rg.gamma.degree : ℂ)
  | k + 1 =>
      rg.gamma.hInvariant (k + 1) +
        (-1 : ℂ) ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℂ)) *
          ((rg.poles.map fun β : ℂ ↦ β ^ k).sum - (rg.zeros.map fun α : ℂ ↦ α ^ k).sum)

@[simp, grind =]
theorem hStarInvariant_zero (rg : RationalGammaFactor) :
    rg.hStarInvariant 0 = (rg.gamma.degree : ℂ) := by rfl

theorem hStarInvariant_succ (rg : RationalGammaFactor) (k : ℕ) :
    rg.hStarInvariant (k + 1) =
      rg.gamma.hInvariant (k + 1) +
        (-1 : ℂ) ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℂ)) *
          ((rg.poles.map fun β : ℂ ↦ β ^ k).sum - (rg.zeros.map fun α : ℂ ↦ α ^ k).sum) := by rfl

/-- On any constant rational factor (`rg.IsConstant`, including cancelled linear factors),
$H^*(n; R\gamma)$ coincides with $H(n; \gamma)$ for all $n \in \mathbb{N}$. -/
theorem hStarInvariant_eq_hInvariant_of_isConstant {rg : RationalGammaFactor}
    (hc : rg.IsConstant) (n : ℕ) :
    rg.hStarInvariant n = rg.gamma.hInvariant n := by
  rw [isConstant_def] at hc
  cases n with
  | zero => simp [hStarInvariant_zero]
  | succ k => simp [hStarInvariant_succ, hc]

/-- Extract the basic invariants $(\omega^*, q, (H^*(n; R\gamma))_{n \in \mathbb{N}})$
of a rational-extended Gamma factor. -/
noncomputable def basicInvariants (rg : RationalGammaFactor) : BasicInvariants where
  invRootNumber := rg.gamma.invRootNumber
  structuralConductor := rg.gamma.structuralConductor
  hInvariant := rg.hStarInvariant

@[simp, grind =]
theorem basicInvariants_invRootNumber (rg : RationalGammaFactor) :
    rg.basicInvariants.invRootNumber = rg.gamma.invRootNumber := by rfl

@[simp, grind =]
theorem basicInvariants_structuralConductor (rg : RationalGammaFactor) :
    rg.basicInvariants.structuralConductor = rg.gamma.structuralConductor := by rfl

@[simp, grind =]
theorem basicInvariants_hInvariant (rg : RationalGammaFactor) (n : ℕ) :
    rg.basicInvariants.hInvariant n = rg.hStarInvariant n := by rfl

/-- On any constant rational factor, `rg.basicInvariants` coincides with
`basicInvariantsOfGammaFactor rg.gamma`. -/
theorem basicInvariants_eq_of_isConstant {rg : RationalGammaFactor} (hc : rg.IsConstant) :
    rg.basicInvariants = basicInvariantsOfGammaFactor rg.gamma := by
  ext n <;> simp [hStarInvariant_eq_hInvariant_of_isConstant hc]

end RationalGammaFactor

/-- A function $I^*$ on rational-extended Gamma factors is a **rational extension** of $I$ if
$I^*(R, \omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu}) = I(\omega, Q, \boldsymbol{\lambda},
\boldsymbol{\mu})$ whenever $R(s)$ is a nonzero constant rational function. -/
def RationalExtension (I : GammaFactor → ℂ) (IStar : RationalGammaFactor → ℂ) : Prop :=
  ∀ {rg : RationalGammaFactor}, rg.IsAdmissible → rg.IsConstant → IStar rg = I rg.gamma

theorem rationalExtension_def (I : GammaFactor → ℂ) (IStar : RationalGammaFactor → ℂ) :
    RationalExtension I IStar ↔
      ∀ {rg : RationalGammaFactor}, rg.IsAdmissible → rg.IsConstant → IStar rg = I rg.gamma :=
  Iff.rfl

/-! ### 4. Multiplication and Factorial Transformation Steps -/

/-- The scalar multiplier $c = m^{\mu - 1/2} (2\pi)^{(1 - m)/2}$ arising in the Legendre–Gauss
multiplication formula for $\Gamma(\lambda s + \mu)$ of order $m \ge 1$. -/
noncomputable def multFormulaConst (m : ℕ) (mu : ℂ) : ℂ :=
  (m : ℂ) ^ (mu - 1 / 2) * (2 * Real.pi : ℂ) ^ ((1 - (m : ℂ)) / 2)

theorem multFormulaConst_def (m : ℕ) (mu : ℂ) :
    multFormulaConst m mu =
      (m : ℂ) ^ (mu - 1 / 2) * (2 * Real.pi : ℂ) ^ ((1 - (m : ℂ)) / 2) := by rfl

/-- Nonvanishing of `multFormulaConst m mu` for every $m \ne 0$. -/
theorem multFormulaConst_ne_zero {m : ℕ} (hm : m ≠ 0) (mu : ℂ) :
    multFormulaConst m mu ≠ 0 := by
  rw [multFormulaConst_def]
  refine mul_ne_zero ?_ ?_
  · rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm)]
    exact Complex.exp_ne_zero _
  · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
    exact Complex.exp_ne_zero _

/-- One application of the Legendre–Gauss multiplication formula of order $m \ge 1$ to a factor
$(\lambda, \mu)$ in `rg.gamma.factors` (`\label{mult}` in `arXiv:2603.13889v1`): $R(s)$ is
unchanged, while $\gamma(s) = c\,\gamma'(s)$ updates $\omega \mapsto \omega \overline{c} / c$,
$Q \mapsto Q m^\lambda$, and replaces $(\lambda, \mu)$ by
$\{(\lambda/m, (\mu + k)/m)\}_{k=0}^{m-1}$. -/
def MultStep (rg rg' : RationalGammaFactor) : Prop :=
  ∃ (lam : ℝ) (mu : ℂ) (M : Multiset (ℝ × ℂ)) (m : ℕ),
    0 < lam ∧ 0 ≤ mu.re ∧ m ≠ 0 ∧
    rg.gamma.factors = (lam, mu) ::ₘ M ∧
    rg'.leadCoeff = rg.leadCoeff ∧
    rg'.zeros = rg.zeros ∧
    rg'.poles = rg.poles ∧
    rg'.gamma.omega =
      rg.gamma.omega * starRingEnd ℂ (multFormulaConst m mu) / multFormulaConst m mu ∧
    rg'.gamma.conductor = rg.gamma.conductor * (m : ℝ) ^ lam ∧
    rg'.gamma.factors =
      ((Finset.range m).val.map fun k : ℕ ↦ (lam / m, (mu + k) / m)) + M

theorem multStep_def (rg rg' : RationalGammaFactor) :
    MultStep rg rg' ↔
      ∃ (lam : ℝ) (mu : ℂ) (M : Multiset (ℝ × ℂ)) (m : ℕ),
        0 < lam ∧ 0 ≤ mu.re ∧ m ≠ 0 ∧
        rg.gamma.factors = (lam, mu) ::ₘ M ∧
        rg'.leadCoeff = rg.leadCoeff ∧
        rg'.zeros = rg.zeros ∧
        rg'.poles = rg.poles ∧
        rg'.gamma.omega =
          rg.gamma.omega * starRingEnd ℂ (multFormulaConst m mu) / multFormulaConst m mu ∧
        rg'.gamma.conductor = rg.gamma.conductor * (m : ℝ) ^ lam ∧
        rg'.gamma.factors =
          ((Finset.range m).val.map fun k : ℕ ↦ (lam / m, (mu + k) / m)) + M := by rfl

/-- One application of the **expanding** Euler factorial formula
$\Gamma(\lambda s + \mu) = (\lambda s + \mu - 1)\Gamma(\lambda s + \mu - 1)$
(when $\mathrm{Re}(\mu) \ge 1$ so $\mathrm{Re}(\mu - 1) \ge 0$), multiplying $R(s)$ by
$\lambda s + \mu - 1$. -/
def FactExpandStep (rg rg' : RationalGammaFactor) : Prop :=
  ∃ (lam : ℝ) (mu : ℂ) (M : Multiset (ℝ × ℂ)),
    0 < lam ∧ 1 ≤ mu.re ∧
    rg.gamma.factors = (lam, mu) ::ₘ M ∧
    rg'.leadCoeff = (lam : ℂ) * rg.leadCoeff ∧
    rg'.zeros = ((1 - mu) / (lam : ℂ)) ::ₘ rg.zeros ∧
    rg'.poles = rg.poles ∧
    rg'.gamma.omega = rg.gamma.omega ∧
    rg'.gamma.conductor = rg.gamma.conductor ∧
    rg'.gamma.factors = (lam, mu - 1) ::ₘ M

theorem factExpandStep_def (rg rg' : RationalGammaFactor) :
    FactExpandStep rg rg' ↔
      ∃ (lam : ℝ) (mu : ℂ) (M : Multiset (ℝ × ℂ)),
        0 < lam ∧ 1 ≤ mu.re ∧
        rg.gamma.factors = (lam, mu) ::ₘ M ∧
        rg'.leadCoeff = (lam : ℂ) * rg.leadCoeff ∧
        rg'.zeros = ((1 - mu) / (lam : ℂ)) ::ₘ rg.zeros ∧
        rg'.poles = rg.poles ∧
        rg'.gamma.omega = rg.gamma.omega ∧
        rg'.gamma.conductor = rg.gamma.conductor ∧
        rg'.gamma.factors = (lam, mu - 1) ::ₘ M := by rfl

/-- One application of the **contracting** Euler factorial formula
$\Gamma(\lambda s + \mu) = (\lambda s + \mu)^{-1}\Gamma(\lambda s + \mu + 1)$, multiplying $R(s)$
by $(\lambda s + \mu)^{-1}$. -/
def FactContractStep (rg rg' : RationalGammaFactor) : Prop :=
  ∃ (lam : ℝ) (mu : ℂ) (M : Multiset (ℝ × ℂ)),
    0 < lam ∧ 0 ≤ mu.re ∧
    rg.gamma.factors = (lam, mu) ::ₘ M ∧
    rg'.leadCoeff = (lam : ℂ)⁻¹ * rg.leadCoeff ∧
    rg'.zeros = rg.zeros ∧
    rg'.poles = (-mu / (lam : ℂ)) ::ₘ rg.poles ∧
    rg'.gamma.omega = rg.gamma.omega ∧
    rg'.gamma.conductor = rg.gamma.conductor ∧
    rg'.gamma.factors = (lam, mu + 1) ::ₘ M

theorem factContractStep_def (rg rg' : RationalGammaFactor) :
    FactContractStep rg rg' ↔
      ∃ (lam : ℝ) (mu : ℂ) (M : Multiset (ℝ × ℂ)),
        0 < lam ∧ 0 ≤ mu.re ∧
        rg.gamma.factors = (lam, mu) ::ₘ M ∧
        rg'.leadCoeff = (lam : ℂ)⁻¹ * rg.leadCoeff ∧
        rg'.zeros = rg.zeros ∧
        rg'.poles = (-mu / (lam : ℂ)) ::ₘ rg.poles ∧
        rg'.gamma.omega = rg.gamma.omega ∧
        rg'.gamma.conductor = rg.gamma.conductor ∧
        rg'.gamma.factors = (lam, mu + 1) ::ₘ M := by rfl

/-- A single elementary transformation step: multiplication formula, expanding factorial formula,
or contracting factorial formula (in either direction). -/
def FormulaStep (rg rg' : RationalGammaFactor) : Prop :=
  MultStep rg rg' ∨ MultStep rg' rg ∨
  FactExpandStep rg rg' ∨ FactExpandStep rg' rg ∨
  FactContractStep rg rg' ∨ FactContractStep rg' rg

theorem formulaStep_def (rg rg' : RationalGammaFactor) :
    FormulaStep rg rg' ↔
      MultStep rg rg' ∨ MultStep rg' rg ∨
      FactExpandStep rg rg' ∨ FactExpandStep rg' rg ∨
      FactContractStep rg rg' ∨ FactContractStep rg' rg := by rfl

/-- Reachability by a finite sequence of multiplication and factorial formula applications. -/
def FormulaReachable : RationalGammaFactor → RationalGammaFactor → Prop :=
  Relation.ReflTransGen FormulaStep

theorem formulaReachable_def (rg rg' : RationalGammaFactor) :
    FormulaReachable rg rg' ↔ Relation.ReflTransGen FormulaStep rg rg' := by rfl

/-- Symmetry of `FormulaStep`. -/
theorem FormulaStep.symm {rg₁ rg₂ : RationalGammaFactor} (h : FormulaStep rg₁ rg₂) :
    FormulaStep rg₂ rg₁ := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- Symmetry of `FormulaReachable`. -/
theorem FormulaReachable.symm {rg₁ rg₂ : RationalGammaFactor} (h : FormulaReachable rg₁ rg₂) :
    FormulaReachable rg₂ rg₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- Transitivity of `FormulaReachable`. -/
theorem FormulaReachable.trans {rg₁ rg₂ rg₃ : RationalGammaFactor}
    (h₁₂ : FormulaReachable rg₁ rg₂) (h₂₃ : FormulaReachable rg₂ rg₃) :
    FormulaReachable rg₁ rg₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Stability of a rational extension $I^*$ under the Legendre–Gauss multiplication formula and
the Euler factorial formulae. -/
def IsStableUnderFormulae (IStar : RationalGammaFactor → ℂ) : Prop :=
  (∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → MultStep rg rg' → IStar rg = IStar rg') ∧
  (∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → FactExpandStep rg rg' →
    IStar rg = IStar rg') ∧
  (∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → FactContractStep rg rg' →
    IStar rg = IStar rg')

theorem isStableUnderFormulae_def (IStar : RationalGammaFactor → ℂ) :
    IsStableUnderFormulae IStar ↔
      (∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → MultStep rg rg' → IStar rg = IStar rg') ∧
      (∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → FactExpandStep rg rg' →
        IStar rg = IStar rg') ∧
      (∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → FactContractStep rg rg' →
        IStar rg = IStar rg') := by rfl

end Papers.arxiv_2603_13889
