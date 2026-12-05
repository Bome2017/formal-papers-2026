module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Particle Sector, Exponential Protocol, and RG Correspondence

Formalization of Section 3.1 and Section 3.2 of
Parameshwar R. Pasnoori, *Generalized Coordinate Bethe Ansatz and Quantum Integrability of the
Time-Dependent Massive Thirring Model* (`arXiv:2610.29998v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_29998.SatisfiesDiracPDE`,
  `Papers.arxiv_2610_29998.SatisfiesDiracMatrixPDE`,
  `Papers.arxiv_2610_29998.satisfiesDiracMatrixPDE_iff_satisfiesDiracPDE`: matrix and chiral
  forms of the one-particle time-dependent Dirac equation.
* `Papers.arxiv_2610_29998.two_smul_deriv_nullPullback_zBar`,
  `Papers.arxiv_2610_29998.two_smul_deriv_nullPullback_z`: null-coordinate chain rule
  identities $2\partial_{\bar z} = \partial_x + \partial_t$ and
  $2\partial_z = \partial_x - \partial_t$.
* `Papers.arxiv_2610_29998.rapidityAnsatz`,
  `Papers.arxiv_2610_29998.satisfiesNullGEqs_of_rapidityAnsatz`,
  `Papers.arxiv_2610_29998.mass_factorization_of_rapidityAnsatz`,
  `Papers.arxiv_2610_29998.protocol_of_rapidityAnsatz`: derivation of the exponential bare
  mass protocol $m_b(t) = m_* e^{\kappa t}$ from compatibility of a smooth nonzero
  rapidity-factorized family.
* `Papers.arxiv_2610_29998.hatSpinor_satisfiesDiracPDE`,
  `Papers.arxiv_2610_29998.expMass_compatibility`: direct verification that `hatSpinor` and
  `hatG` solve the one-particle Dirac equations for `expMass`.
* `Papers.arxiv_2610_29998.hatSpinor_winding`,
  `Papers.arxiv_2610_29998.hatSpinor_not_periodic_of_ne_zero`,
  `Papers.arxiv_2610_29998.hatSpinor_lattice_shift`,
  `Papers.arxiv_2610_29998.tsum_hatSpinor_winding`: spatial winding translation and rapidity
  lattice periodicity.
* `Papers.arxiv_2610_29998.rgCoupling`,
  `Papers.arxiv_2610_29998.rgCoupling_eq_expMass_reparam`,
  `Papers.arxiv_2610_29998.hltMassSq_factorization`,
  `Papers.arxiv_2610_29998.hltMassSq_of_factorization`: RG trajectory reparameterization and
  Hoare--Levine--Tseytlin null-coordinate factorization equivalence.

## Source correspondence

Formalizes lines 502--678 of `NewversionMT_JHEP.tex`
(`arXiv:2610.29998v1`):
* `\label{eq:Diracmatrix}`, `\label{eq:Dirac}`: `SatisfiesDiracMatrixPDE`,
  `SatisfiesDiracPDE`, `satisfiesDiracMatrixPDE_iff_satisfiesDiracPDE`.
* `\label{eq:null}`, `\label{eq:Geq}`: null chain rule,
  `rapidityAnsatz`, `SatisfiesNullGEqs`, `satisfiesNullGEqs_of_rapidityAnsatz`.
* `\label{eq:massfactorization}`, `\label{eq:protocol}`:
  `mass_factorization_of_rapidityAnsatz`, `deriv_deriv_log_abs_mass_eq_zero`,
  `protocol_of_rapidityAnsatz`.
* `\label{eq:Gexplicit}`, `\label{eq:fhat}`: `hatG_satisfiesNullGEqs`,
  `hatSpinor_satisfiesDiracPDE`, `expMass_compatibility`.
* `\label{eq:step}`, `\label{eq:oneparticlelattice}`:
  `hatSpinor_winding`, `hatSpinor_not_periodic_of_ne_zero`, `rapidityLattice`,
  `hatSpinor_lattice_shift`, `sum_hatSpinor_lattice_winding`, `tsum_hatSpinor_winding`.
* `\label{eq:massRG}`, `\label{eq:HLTbeta}`: `rgCoupling`,
  `deriv_rgCoupling`, `rgCoupling_eq_expMass_reparam`, `hltBeta`, `hltMassSq`,
  `hltMassSq_factorization`, `hltMassSq_of_factorization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

/-! ### One-Particle Dirac Equations -/

/-- Chiral-component formulation of the one-particle time-dependent Dirac PDE:
$(\partial_x + \partial_t) f^R = m_b(t) f^L$ and $(\partial_x - \partial_t) f^L = m_b(t) f^R$,
together with pointwise differentiability in space and time. -/
def SatisfiesDiracPDE (mb : ℝ → ℝ) (f : ℝ → ℝ → SpinorComp → ℂ) : Prop :=
  (∀ x t c, DifferentiableAt ℝ (fun x' ↦ f x' t c) x) ∧
  (∀ x t c, DifferentiableAt ℝ (fun t' ↦ f x t' c) t) ∧
  (∀ x t, deriv (fun x' ↦ f x' t .R) x + deriv (fun t' ↦ f x t' .R) t =
    (mb t : ℂ) * f x t .L) ∧
  (∀ x t, deriv (fun x' ↦ f x' t .L) x - deriv (fun t' ↦ f x t' .L) t =
    (mb t : ℂ) * f x t .R)

theorem satisfiesDiracPDE_def (mb : ℝ → ℝ) (f : ℝ → ℝ → SpinorComp → ℂ) :
    SatisfiesDiracPDE mb f ↔
      (∀ x t c, DifferentiableAt ℝ (fun x' ↦ f x' t c) x) ∧
      (∀ x t c, DifferentiableAt ℝ (fun t' ↦ f x t' c) t) ∧
      (∀ x t, deriv (fun x' ↦ f x' t .R) x + deriv (fun t' ↦ f x t' .R) t =
        (mb t : ℂ) * f x t .L) ∧
      (∀ x t, deriv (fun x' ↦ f x' t .L) x - deriv (fun t' ↦ f x t' .L) t =
        (mb t : ℂ) * f x t .R) := by rfl

theorem SatisfiesDiracPDE.differentiableAt_x {mb : ℝ → ℝ} {f : ℝ → ℝ → SpinorComp → ℂ}
    (h : SatisfiesDiracPDE mb f) (x t : ℝ) (c : SpinorComp) :
    DifferentiableAt ℝ (fun x' ↦ f x' t c) x :=
  (satisfiesDiracPDE_def mb f).mp h |>.1 x t c

theorem SatisfiesDiracPDE.differentiableAt_t {mb : ℝ → ℝ} {f : ℝ → ℝ → SpinorComp → ℂ}
    (h : SatisfiesDiracPDE mb f) (x t : ℝ) (c : SpinorComp) :
    DifferentiableAt ℝ (fun t' ↦ f x t' c) t :=
  (satisfiesDiracPDE_def mb f).mp h |>.2.1 x t c

theorem SatisfiesDiracPDE.eq_R {mb : ℝ → ℝ} {f : ℝ → ℝ → SpinorComp → ℂ}
    (h : SatisfiesDiracPDE mb f) (x t : ℝ) :
    deriv (fun x' ↦ f x' t .R) x + deriv (fun t' ↦ f x t' .R) t = (mb t : ℂ) * f x t .L :=
  (satisfiesDiracPDE_def mb f).mp h |>.2.2.1 x t

theorem SatisfiesDiracPDE.eq_L {mb : ℝ → ℝ} {f : ℝ → ℝ → SpinorComp → ℂ}
    (h : SatisfiesDiracPDE mb f) (x t : ℝ) :
    deriv (fun x' ↦ f x' t .L) x - deriv (fun t' ↦ f x t' .L) t = (mb t : ℂ) * f x t .R :=
  (satisfiesDiracPDE_def mb f).mp h |>.2.2.2 x t

/-- Matrix Schrödinger form of the one-particle time-dependent Dirac PDE:
$\mathrm{i}\partial_t f^R = -\mathrm{i}\partial_x f^R + \mathrm{i} m_b(t) f^L$ and
$\mathrm{i}\partial_t f^L = -\mathrm{i} m_b(t) f^R + \mathrm{i}\partial_x f^L$. -/
def SatisfiesDiracMatrixPDE (mb : ℝ → ℝ) (f : ℝ → ℝ → SpinorComp → ℂ) : Prop :=
  (∀ x t c, DifferentiableAt ℝ (fun x' ↦ f x' t c) x) ∧
  (∀ x t c, DifferentiableAt ℝ (fun t' ↦ f x t' c) t) ∧
  (∀ x t, Complex.I * deriv (fun t' ↦ f x t' .R) t =
    -Complex.I * deriv (fun x' ↦ f x' t .R) x + Complex.I * (mb t : ℂ) * f x t .L) ∧
  (∀ x t, Complex.I * deriv (fun t' ↦ f x t' .L) t =
    -Complex.I * (mb t : ℂ) * f x t .R + Complex.I * deriv (fun x' ↦ f x' t .L) x)

theorem satisfiesDiracMatrixPDE_def (mb : ℝ → ℝ) (f : ℝ → ℝ → SpinorComp → ℂ) :
    SatisfiesDiracMatrixPDE mb f ↔
      (∀ x t c, DifferentiableAt ℝ (fun x' ↦ f x' t c) x) ∧
      (∀ x t c, DifferentiableAt ℝ (fun t' ↦ f x t' c) t) ∧
      (∀ x t, Complex.I * deriv (fun t' ↦ f x t' .R) t =
        -Complex.I * deriv (fun x' ↦ f x' t .R) x + Complex.I * (mb t : ℂ) * f x t .L) ∧
      (∀ x t, Complex.I * deriv (fun t' ↦ f x t' .L) t =
        -Complex.I * (mb t : ℂ) * f x t .R + Complex.I * deriv (fun x' ↦ f x' t .L) x) := by
  rfl

/-- Equivalence between the matrix Dirac equation and its chiral-component form. -/
theorem satisfiesDiracMatrixPDE_iff_satisfiesDiracPDE (mb : ℝ → ℝ)
    (f : ℝ → ℝ → SpinorComp → ℂ) :
    SatisfiesDiracMatrixPDE mb f ↔ SatisfiesDiracPDE mb f := by
  rw [satisfiesDiracMatrixPDE_def, satisfiesDiracPDE_def]
  constructor
  · rintro ⟨hx, ht, hR, hL⟩
    refine ⟨hx, ht, fun x t ↦ mul_left_cancel₀ Complex.I_ne_zero ?_,
      fun x t ↦ mul_left_cancel₀ Complex.I_ne_zero ?_⟩
    · linear_combination hR x t
    · linear_combination -hL x t
  · rintro ⟨hx, ht, hR, hL⟩
    refine ⟨hx, ht, fun x t ↦ ?_, fun x t ↦ ?_⟩
    · linear_combination Complex.I * hR x t
    · linear_combination -Complex.I * hL x t

/-! ### Null Coordinates and Chain Rule -/

theorem hasDerivAt_xOfNull_left (z zBar : ℝ) :
    HasDerivAt (fun z' ↦ xOfNull z' zBar) (1 / 2 : ℝ) z := by
  rw [show (fun z' ↦ xOfNull z' zBar) = fun z' ↦ (z' + zBar) / 2 from
    funext fun z' ↦ xOfNull_def z' zBar]
  simpa using ((hasDerivAt_id z).add_const zBar).div_const 2

theorem hasDerivAt_xOfNull_right (z zBar : ℝ) :
    HasDerivAt (fun zBar' ↦ xOfNull z zBar') (1 / 2 : ℝ) zBar := by
  rw [show (fun zBar' ↦ xOfNull z zBar') = fun zBar' ↦ (z + zBar') / 2 from
    funext fun zBar' ↦ xOfNull_def z zBar']
  simpa using ((hasDerivAt_id zBar).const_add z).div_const 2

theorem hasDerivAt_tOfNull_left (z zBar : ℝ) :
    HasDerivAt (fun z' ↦ tOfNull z' zBar) (-(1 / 2 : ℝ)) z := by
  rw [show (fun z' ↦ tOfNull z' zBar) = fun z' ↦ (zBar - z') / 2 from
    funext fun z' ↦ tOfNull_def z' zBar]
  simpa [neg_div] using ((hasDerivAt_id z).const_sub zBar).div_const 2

theorem hasDerivAt_tOfNull_right (z zBar : ℝ) :
    HasDerivAt (fun zBar' ↦ tOfNull z zBar') (1 / 2 : ℝ) zBar := by
  rw [show (fun zBar' ↦ tOfNull z zBar') = fun zBar' ↦ (zBar' - z) / 2 from
    funext fun zBar' ↦ tOfNull_def z zBar']
  simpa using ((hasDerivAt_id zBar).sub_const z).div_const 2

theorem deriv_tOfNull_left (z zBar : ℝ) :
    deriv (fun z' ↦ tOfNull z' zBar) z = -(1 / 2 : ℝ) :=
  (hasDerivAt_tOfNull_left z zBar).deriv

theorem deriv_tOfNull_right (z zBar : ℝ) :
    deriv (fun zBar' ↦ tOfNull z zBar') zBar = (1 / 2 : ℝ) :=
  (hasDerivAt_tOfNull_right z zBar).deriv

private lemma hasDerivAt_pair_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {D : ℝ × ℝ →L[ℝ] E} {x t : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) D (x, t)) :
    HasDerivAt (fun x' ↦ u x' t) (D (1, 0)) x := by
  have hline : HasDerivAt (fun x' ↦ (x', t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact hu.comp_hasDerivAt x hline

private lemma hasDerivAt_pair_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {D : ℝ × ℝ →L[ℝ] E} {x t : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) D (x, t)) :
    HasDerivAt (fun t' ↦ u x t') (D (0, 1)) t := by
  have hline : HasDerivAt (fun t' ↦ (x, t')) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hu.comp_hasDerivAt t hline

/-- Null-coordinate derivative $\partial_{\bar z} \tilde u = \frac{1}{2}(\partial_x u +
\partial_t u)$ expressed as a `HasDerivAt` statement. -/
theorem nullPullback_hasDerivAt_zBar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {D : ℝ × ℝ →L[ℝ] E} {z zBar : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) D (xOfNull z zBar, tOfNull z zBar)) :
    HasDerivAt (fun zBar' ↦ u (xOfNull z zBar') (tOfNull z zBar'))
      ((1 / 2 : ℝ) • (D (1, 0) + D (0, 1))) zBar := by
  have hcurve :
      HasDerivAt (fun zBar' ↦ (xOfNull z zBar', tOfNull z zBar')) ((1 / 2 : ℝ), (1 / 2 : ℝ))
        zBar :=
    (hasDerivAt_xOfNull_right z zBar).prodMk (hasDerivAt_tOfNull_right z zBar)
  have hcomp := hu.comp_hasDerivAt zBar hcurve
  have hlin : D ((1 / 2 : ℝ), (1 / 2 : ℝ)) = (1 / 2 : ℝ) • (D (1, 0) + D (0, 1)) := by
    have hvec : ((1 / 2 : ℝ), (1 / 2 : ℝ)) = (1 / 2 : ℝ) • ((1, 0) + (0, 1)) := by
      ext <;> norm_num
    rw [hvec, map_smul, map_add]
  rw [hlin] at hcomp
  exact hcomp

/-- Null-coordinate derivative $\partial_z \tilde u = \frac{1}{2}(\partial_x u -
\partial_t u)$ expressed as a `HasDerivAt` statement. -/
theorem nullPullback_hasDerivAt_z {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {D : ℝ × ℝ →L[ℝ] E} {z zBar : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) D (xOfNull z zBar, tOfNull z zBar)) :
    HasDerivAt (fun z' ↦ u (xOfNull z' zBar) (tOfNull z' zBar))
      ((1 / 2 : ℝ) • (D (1, 0) - D (0, 1))) z := by
  have hcurve :
      HasDerivAt (fun z' ↦ (xOfNull z' zBar, tOfNull z' zBar)) ((1 / 2 : ℝ), -(1 / 2 : ℝ)) z :=
    (hasDerivAt_xOfNull_left z zBar).prodMk (hasDerivAt_tOfNull_left z zBar)
  have hcomp := hu.comp_hasDerivAt z hcurve
  have hlin : D ((1 / 2 : ℝ), -(1 / 2 : ℝ)) = (1 / 2 : ℝ) • (D (1, 0) - D (0, 1)) := by
    have hvec : ((1 / 2 : ℝ), -(1 / 2 : ℝ)) = (1 / 2 : ℝ) • ((1, 0) - (0, 1)) := by
      ext <;> norm_num
    rw [hvec, map_smul, map_sub]
  rw [hlin] at hcomp
  exact hcomp

/-- Null-coordinate chain rule $2\partial_{\bar z}\tilde u = \partial_x u + \partial_t u$. -/
theorem two_smul_deriv_nullPullback_zBar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {D : ℝ × ℝ →L[ℝ] E} {z zBar : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) D (xOfNull z zBar, tOfNull z zBar)) :
    (2 : ℝ) • deriv (fun zBar' ↦ u (xOfNull z zBar') (tOfNull z zBar')) zBar =
      deriv (fun x' ↦ u x' (tOfNull z zBar)) (xOfNull z zBar) +
        deriv (fun t' ↦ u (xOfNull z zBar) t') (tOfNull z zBar) := by
  rw [(nullPullback_hasDerivAt_zBar hu).deriv, (hasDerivAt_pair_x hu).deriv,
    (hasDerivAt_pair_t hu).deriv, ← mul_smul]
  norm_num

/-- Null-coordinate chain rule $2\partial_z\tilde u = \partial_x u - \partial_t u$. -/
theorem two_smul_deriv_nullPullback_z {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {D : ℝ × ℝ →L[ℝ] E} {z zBar : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) D (xOfNull z zBar, tOfNull z zBar)) :
    (2 : ℝ) • deriv (fun z' ↦ u (xOfNull z' zBar) (tOfNull z' zBar)) z =
      deriv (fun x' ↦ u x' (tOfNull z zBar)) (xOfNull z zBar) -
        deriv (fun t' ↦ u (xOfNull z zBar) t') (tOfNull z zBar) := by
  rw [(nullPullback_hasDerivAt_z hu).deriv, (hasDerivAt_pair_x hu).deriv,
    (hasDerivAt_pair_t hu).deriv, ← mul_smul]
  norm_num

/-- Complex-valued null-coordinate chain rule
$2\partial_{\bar z}\tilde u = \partial_x u + \partial_t u$. -/
theorem two_mul_deriv_nullPullback_zBar {u : ℝ → ℝ → ℂ} {D : ℝ × ℝ →L[ℝ] ℂ} {z zBar : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) D (xOfNull z zBar, tOfNull z zBar)) :
    2 * deriv (fun zBar' ↦ u (xOfNull z zBar') (tOfNull z zBar')) zBar =
      deriv (fun x' ↦ u x' (tOfNull z zBar)) (xOfNull z zBar) +
        deriv (fun t' ↦ u (xOfNull z zBar) t') (tOfNull z zBar) := by
  simpa [Complex.real_smul] using two_smul_deriv_nullPullback_zBar hu

/-- Complex-valued null-coordinate chain rule
$2\partial_z\tilde u = \partial_x u - \partial_t u$. -/
theorem two_mul_deriv_nullPullback_z {u : ℝ → ℝ → ℂ} {D : ℝ × ℝ →L[ℝ] ℂ} {z zBar : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) D (xOfNull z zBar, tOfNull z zBar)) :
    2 * deriv (fun z' ↦ u (xOfNull z' zBar) (tOfNull z' zBar)) z =
      deriv (fun x' ↦ u x' (tOfNull z zBar)) (xOfNull z zBar) -
        deriv (fun t' ↦ u (xOfNull z zBar) t') (tOfNull z zBar) := by
  simpa [Complex.real_smul] using two_smul_deriv_nullPullback_z hu

/-! ### Rapidity-Factorized Ansatz and Exponential Protocol Selection -/

/-- Rapidity-factorized one-particle ansatz:
$\widehat f_\beta^R = e^{\beta/2} F(z) \widehat G_\beta(z, \bar z)$ and
$\widehat f_\beta^L = -\mathrm{i} e^{-\beta/2} \bar F(\bar z) \widehat G_\beta(z, \bar z)$. -/
noncomputable def rapidityAnsatz (F Fbar : ℝ → ℂ) (G : ℝ → ℝ → ℝ → ℂ)
    (β x t : ℝ) : SpinorComp → ℂ
  | .R => Complex.exp ((β : ℂ) / 2) * F (nullZ x t) * G β (nullZ x t) (nullZBar x t)
  | .L => -Complex.I * Complex.exp (-((β : ℂ) / 2)) *
      Fbar (nullZBar x t) * G β (nullZ x t) (nullZBar x t)

theorem rapidityAnsatz_def (F Fbar : ℝ → ℂ) (G : ℝ → ℝ → ℝ → ℂ)
    (β x t : ℝ) (c : SpinorComp) :
    rapidityAnsatz F Fbar G β x t c = match c with
      | .R => Complex.exp ((β : ℂ) / 2) * F (nullZ x t) * G β (nullZ x t) (nullZBar x t)
      | .L => -Complex.I * Complex.exp (-((β : ℂ) / 2)) *
          Fbar (nullZBar x t) * G β (nullZ x t) (nullZBar x t) := by
  cases c <;> rfl

@[simp]
theorem rapidityAnsatz_apply_R (F Fbar : ℝ → ℂ) (G : ℝ → ℝ → ℝ → ℂ) (β x t : ℝ) :
    rapidityAnsatz F Fbar G β x t .R =
      Complex.exp ((β : ℂ) / 2) * F (nullZ x t) * G β (nullZ x t) (nullZBar x t) := by rfl

@[simp]
theorem rapidityAnsatz_apply_L (F Fbar : ℝ → ℂ) (G : ℝ → ℝ → ℝ → ℂ) (β x t : ℝ) :
    rapidityAnsatz F Fbar G β x t .L =
      -Complex.I * Complex.exp (-((β : ℂ) / 2)) *
        Fbar (nullZBar x t) * G β (nullZ x t) (nullZBar x t) := by rfl

/-- Identification of the explicit spinor `hatSpinor` with `rapidityAnsatz` evaluated at
`nullFactorF`, `nullFactorFBar`, and `hatG` pulled back to null coordinates. -/
theorem hatSpinor_eq_rapidityAnsatz_null {m₀ κ : ℝ} (hκ : κ ≠ 0) (β x t : ℝ)
    (c : SpinorComp) :
    hatSpinor m₀ κ β x t c =
      rapidityAnsatz (nullFactorF κ) (nullFactorFBar κ)
        (fun β' z zBar ↦ hatG m₀ κ β' (xOfNull z zBar) (tOfNull z zBar)) β x t c := by
  rw [hatSpinor_eq_rapidityAnsatz hκ β x t c]
  cases c <;>
    simp only [rapidityAnsatz_apply_R, rapidityAnsatz_apply_L,
      xOfNull_nullZ_nullZBar, tOfNull_nullZ_nullZBar]

/-- Coupled null-coordinate first-order system for the rapidity-dependent factor $G_\beta$:
$2\partial_{\bar z} G_\beta / G_\beta = -\mathrm{i} e^{-\beta} m_b \bar F / F$ and
$2\partial_z G_\beta / G_\beta = \mathrm{i} e^{\beta} m_b F / \bar F$. -/
def SatisfiesNullGEqs (mb : ℝ → ℝ) (F Fbar : ℝ → ℂ) (G : ℝ → ℝ → ℝ → ℂ) (β : ℝ) : Prop :=
  (∀ z zBar, 2 * deriv (fun zBar' ↦ G β z zBar') zBar / G β z zBar =
    -Complex.I * Complex.exp (-(β : ℂ)) * (mb (tOfNull z zBar) : ℂ) * Fbar zBar / F z) ∧
  (∀ z zBar, 2 * deriv (fun z' ↦ G β z' zBar) z / G β z zBar =
    Complex.I * Complex.exp (β : ℂ) * (mb (tOfNull z zBar) : ℂ) * F z / Fbar zBar)

theorem satisfiesNullGEqs_def (mb : ℝ → ℝ) (F Fbar : ℝ → ℂ) (G : ℝ → ℝ → ℝ → ℂ) (β : ℝ) :
    SatisfiesNullGEqs mb F Fbar G β ↔
      (∀ z zBar, 2 * deriv (fun zBar' ↦ G β z zBar') zBar / G β z zBar =
        -Complex.I * Complex.exp (-(β : ℂ)) * (mb (tOfNull z zBar) : ℂ) *
          Fbar zBar / F z) ∧
      (∀ z zBar, 2 * deriv (fun z' ↦ G β z' zBar) z / G β z zBar =
        Complex.I * Complex.exp (β : ℂ) * (mb (tOfNull z zBar) : ℂ) * F z / Fbar zBar) := by
  rfl

private lemma nullCoord_differentiableAt (x t : ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (nullZ p.1 p.2, nullZBar p.1 p.2)) (x, t) := by
  have heq : (fun p : ℝ × ℝ ↦ (nullZ p.1 p.2, nullZBar p.1 p.2)) =
      fun p ↦ (p.1 - p.2, p.1 + p.2) := by
    ext p <;> [exact nullZ_def p.1 p.2; exact nullZBar_def p.1 p.2]
  rw [heq]
  exact (differentiableAt_fst.sub differentiableAt_snd).prodMk
    (differentiableAt_fst.add differentiableAt_snd)

private lemma rapidityAnsatz_R_differentiable_uncurry {F Fbar : ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    {β : ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ (Function.uncurry (G β))) :
    Differentiable ℝ (Function.uncurry (fun x t ↦ rapidityAnsatz F Fbar G β x t .R)) := by
  intro ⟨x, t⟩
  have hz : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ nullZ p.1 p.2) (x, t) := by
    rw [show (fun p : ℝ × ℝ ↦ nullZ p.1 p.2) = fun p ↦ p.1 - p.2 from
      funext fun p ↦ nullZ_def p.1 p.2]
    exact differentiableAt_fst.sub differentiableAt_snd
  have hGcomp : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ G β (nullZ p.1 p.2) (nullZBar p.1 p.2)) (x, t) := by
    change DifferentiableAt ℝ
      (Function.uncurry (G β) ∘ fun p : ℝ × ℝ ↦ (nullZ p.1 p.2, nullZBar p.1 p.2)) (x, t)
    exact (hG (nullZ x t, nullZBar x t)).comp (x, t) (nullCoord_differentiableAt x t)
  have heq :
      Function.uncurry (fun x' t' ↦ rapidityAnsatz F Fbar G β x' t' .R) =
        fun p : ℝ × ℝ ↦ Complex.exp ((β : ℂ) / 2) * F (nullZ p.1 p.2) *
          G β (nullZ p.1 p.2) (nullZBar p.1 p.2) := by
    ext p; exact rapidityAnsatz_apply_R F Fbar G β p.1 p.2
  rw [heq]
  exact ((differentiableAt_const _).mul ((hF _).comp (x, t) hz)).mul hGcomp

private lemma rapidityAnsatz_L_differentiable_uncurry {F Fbar : ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    {β : ℝ} (hFbar : Differentiable ℝ Fbar) (hG : Differentiable ℝ (Function.uncurry (G β))) :
    Differentiable ℝ (Function.uncurry (fun x t ↦ rapidityAnsatz F Fbar G β x t .L)) := by
  intro ⟨x, t⟩
  have hzBar : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ nullZBar p.1 p.2) (x, t) := by
    rw [show (fun p : ℝ × ℝ ↦ nullZBar p.1 p.2) = fun p ↦ p.1 + p.2 from
      funext fun p ↦ nullZBar_def p.1 p.2]
    exact differentiableAt_fst.add differentiableAt_snd
  have hGcomp : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ G β (nullZ p.1 p.2) (nullZBar p.1 p.2)) (x, t) := by
    change DifferentiableAt ℝ
      (Function.uncurry (G β) ∘ fun p : ℝ × ℝ ↦ (nullZ p.1 p.2, nullZBar p.1 p.2)) (x, t)
    exact (hG (nullZ x t, nullZBar x t)).comp (x, t) (nullCoord_differentiableAt x t)
  have heq :
      Function.uncurry (fun x' t' ↦ rapidityAnsatz F Fbar G β x' t' .L) =
        fun p : ℝ × ℝ ↦ -Complex.I * Complex.exp (-((β : ℂ) / 2)) *
          Fbar (nullZBar p.1 p.2) * G β (nullZ p.1 p.2) (nullZBar p.1 p.2) := by
    ext p; exact rapidityAnsatz_apply_L F Fbar G β p.1 p.2
  rw [heq]
  exact ((differentiableAt_const _).mul ((hFbar _).comp (x, t) hzBar)).mul hGcomp

private lemma rapidityAnsatz_null_deriv_R (F Fbar : ℝ → ℂ) (G : ℝ → ℝ → ℝ → ℂ)
    {β z zBar : ℝ} (hu : HasFDerivAt
      (Function.uncurry (fun x' t' ↦ rapidityAnsatz F Fbar G β x' t' .R))
      (fderiv ℝ (Function.uncurry (fun x' t' ↦ rapidityAnsatz F Fbar G β x' t' .R))
        (xOfNull z zBar, tOfNull z zBar))
      (xOfNull z zBar, tOfNull z zBar)) :
    deriv (fun x' ↦ rapidityAnsatz F Fbar G β x' (tOfNull z zBar) .R) (xOfNull z zBar) +
      deriv (fun t' ↦ rapidityAnsatz F Fbar G β (xOfNull z zBar) t' .R) (tOfNull z zBar) =
        2 * (Complex.exp ((β : ℂ) / 2) * F z * deriv (fun zBar' ↦ G β z zBar') zBar) := by
  have hchain := (two_mul_deriv_nullPullback_zBar hu).symm
  have hpull :
      (fun zBar' ↦ rapidityAnsatz F Fbar G β (xOfNull z zBar') (tOfNull z zBar') .R) =
        fun zBar' ↦ (Complex.exp ((β : ℂ) / 2) * F z) * G β z zBar' := by
    ext zBar'
    simp only [rapidityAnsatz_apply_R, nullZ_xOfNull_tOfNull, nullZBar_xOfNull_tOfNull]
  rw [hchain, hpull, deriv_const_mul_field']

private lemma rapidityAnsatz_null_deriv_L (F Fbar : ℝ → ℂ) (G : ℝ → ℝ → ℝ → ℂ)
    {β z zBar : ℝ} (hu : HasFDerivAt
      (Function.uncurry (fun x' t' ↦ rapidityAnsatz F Fbar G β x' t' .L))
      (fderiv ℝ (Function.uncurry (fun x' t' ↦ rapidityAnsatz F Fbar G β x' t' .L))
        (xOfNull z zBar, tOfNull z zBar))
      (xOfNull z zBar, tOfNull z zBar)) :
    deriv (fun x' ↦ rapidityAnsatz F Fbar G β x' (tOfNull z zBar) .L) (xOfNull z zBar) -
      deriv (fun t' ↦ rapidityAnsatz F Fbar G β (xOfNull z zBar) t' .L) (tOfNull z zBar) =
        2 * (-Complex.I * Complex.exp (-((β : ℂ) / 2)) * Fbar zBar *
          deriv (fun z' ↦ G β z' zBar) z) := by
  have hchain := (two_mul_deriv_nullPullback_z hu).symm
  have hpull :
      (fun z' ↦ rapidityAnsatz F Fbar G β (xOfNull z' zBar) (tOfNull z' zBar) .L) =
        fun z' ↦ (-Complex.I * Complex.exp (-((β : ℂ) / 2)) * Fbar zBar) * G β z' zBar := by
    ext z'
    simp only [rapidityAnsatz_apply_L, nullZ_xOfNull_tOfNull, nullZBar_xOfNull_tOfNull]
  rw [hchain, hpull, deriv_const_mul_field']

private lemma exp_eq_mul_half (β : ℝ) :
    Complex.exp (β : ℂ) = Complex.exp ((β : ℂ) / 2) * Complex.exp ((β : ℂ) / 2) := by
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma exp_neg_eq_inv_mul_half (β : ℝ) :
    Complex.exp (-(β : ℂ)) = (Complex.exp ((β : ℂ) / 2) * Complex.exp ((β : ℂ) / 2))⁻¹ := by
  rw [Complex.exp_neg, exp_eq_mul_half]

/-- Reduction of the Dirac PDE on the rapidity-factorized ansatz to the first-order null
system `SatisfiesNullGEqs`. -/
theorem satisfiesNullGEqs_of_rapidityAnsatz {mb : ℝ → ℝ} {F Fbar : ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    {β : ℝ} (hF : Differentiable ℝ F) (hF₀ : ∀ z, F z ≠ 0)
    (hFbar : Differentiable ℝ Fbar) (hFbar₀ : ∀ zBar, Fbar zBar ≠ 0)
    (hG : Differentiable ℝ (Function.uncurry (G β))) (hG₀ : ∀ z zBar, G β z zBar ≠ 0)
    (hpde : SatisfiesDiracPDE mb (rapidityAnsatz F Fbar G β)) :
    SatisfiesNullGEqs mb F Fbar G β := by
  rw [satisfiesNullGEqs_def]
  have hdiffR := rapidityAnsatz_R_differentiable_uncurry (Fbar := Fbar) hF hG
  have hdiffL := rapidityAnsatz_L_differentiable_uncurry (F := F) hFbar hG
  have hexp : Complex.exp ((β : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · intro z zBar
    have h1 := rapidityAnsatz_null_deriv_R F Fbar G
      (hdiffR (xOfNull z zBar, tOfNull z zBar)).hasFDerivAt
    rw [hpde.eq_R (xOfNull z zBar) (tOfNull z zBar), rapidityAnsatz_apply_L,
      nullZ_xOfNull_tOfNull, nullZBar_xOfNull_tOfNull] at h1
    have hFz : F z ≠ 0 := hF₀ z
    have hGz : G β z zBar ≠ 0 := hG₀ z zBar
    rw [Complex.exp_neg] at h1
    field_simp [hexp] at h1
    rw [exp_neg_eq_inv_mul_half]
    field_simp [hFz, hGz, hexp]
    linear_combination -h1
  · intro z zBar
    have h1 := rapidityAnsatz_null_deriv_L F Fbar G
      (hdiffL (xOfNull z zBar, tOfNull z zBar)).hasFDerivAt
    rw [hpde.eq_L (xOfNull z zBar) (tOfNull z zBar), rapidityAnsatz_apply_R,
      nullZ_xOfNull_tOfNull, nullZBar_xOfNull_tOfNull] at h1
    have hFbarz : Fbar zBar ≠ 0 := hFbar₀ zBar
    have hGz : G β z zBar ≠ 0 := hG₀ z zBar
    rw [Complex.exp_neg] at h1
    field_simp [hexp] at h1
    rw [exp_eq_mul_half]
    field_simp [hFbarz, hGz]
    linear_combination -Complex.I * h1 +
      (2 * Fbar zBar * deriv (fun z' ↦ G β z' zBar) z) * hI2

/-- Converse to `satisfiesNullGEqs_of_rapidityAnsatz`: any differentiable solution of
`SatisfiesNullGEqs` yields a `rapidityAnsatz` solving `SatisfiesDiracPDE`. -/
theorem rapidityAnsatz_satisfiesDiracPDE_of_nullGEqs {mb : ℝ → ℝ} {F Fbar : ℝ → ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {β : ℝ} (hF : Differentiable ℝ F) (hF₀ : ∀ z, F z ≠ 0)
    (hFbar : Differentiable ℝ Fbar) (hFbar₀ : ∀ zBar, Fbar zBar ≠ 0)
    (hG : Differentiable ℝ (Function.uncurry (G β))) (hG₀ : ∀ z zBar, G β z zBar ≠ 0)
    (hGeq : SatisfiesNullGEqs mb F Fbar G β) :
    SatisfiesDiracPDE mb (rapidityAnsatz F Fbar G β) := by
  have hdiffR := rapidityAnsatz_R_differentiable_uncurry (Fbar := Fbar) hF hG
  have hdiffL := rapidityAnsatz_L_differentiable_uncurry (F := F) hFbar hG
  have hexp : Complex.exp ((β : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [satisfiesDiracPDE_def]
  refine ⟨fun x t c ↦ ?_, fun x t c ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_⟩
  · cases c
    · exact (hasDerivAt_pair_x (hdiffR (x, t)).hasFDerivAt).differentiableAt
    · exact (hasDerivAt_pair_x (hdiffL (x, t)).hasFDerivAt).differentiableAt
  · cases c
    · exact (hasDerivAt_pair_t (hdiffR (x, t)).hasFDerivAt).differentiableAt
    · exact (hasDerivAt_pair_t (hdiffL (x, t)).hasFDerivAt).differentiableAt
  · set z := nullZ x t
    set zBar := nullZBar x t
    have hx : xOfNull z zBar = x := xOfNull_nullZ_nullZBar x t
    have ht : tOfNull z zBar = t := tOfNull_nullZ_nullZBar x t
    have h1 := rapidityAnsatz_null_deriv_R F Fbar G
      (hdiffR (xOfNull z zBar, tOfNull z zBar)).hasFDerivAt
    rw [hx, ht] at h1
    have hGeqR := ((satisfiesNullGEqs_def mb F Fbar G β).mp hGeq).1 z zBar
    rw [ht] at hGeqR
    rw [h1, rapidityAnsatz_apply_L]
    dsimp only [z, zBar] at hGeqR ⊢
    rw [exp_neg_eq_inv_mul_half] at hGeqR
    rw [Complex.exp_neg]
    have hmul := congrArg (· * (Complex.exp ((β : ℂ) / 2) * F (nullZ x t) *
      G β (nullZ x t) (nullZBar x t))) hGeqR
    have hlhs :
        2 * deriv (fun zBar' ↦ G β (nullZ x t) zBar') (nullZBar x t) /
            G β (nullZ x t) (nullZBar x t) *
            (Complex.exp ((β : ℂ) / 2) * F (nullZ x t) * G β (nullZ x t) (nullZBar x t)) =
          2 * (Complex.exp ((β : ℂ) / 2) * F (nullZ x t) *
            deriv (fun zBar' ↦ G β (nullZ x t) zBar') (nullZBar x t)) := by
      field_simp [hG₀ (nullZ x t) (nullZBar x t)]
    have hrhs :
        -Complex.I * (Complex.exp ((β : ℂ) / 2) * Complex.exp ((β : ℂ) / 2))⁻¹ *
            (mb t : ℂ) * Fbar (nullZBar x t) / F (nullZ x t) *
            (Complex.exp ((β : ℂ) / 2) * F (nullZ x t) * G β (nullZ x t) (nullZBar x t)) =
          (mb t : ℂ) * (-Complex.I * (Complex.exp ((β : ℂ) / 2))⁻¹ *
            Fbar (nullZBar x t) * G β (nullZ x t) (nullZBar x t)) := by
      field_simp [hF₀ (nullZ x t), hexp]
    exact hlhs.symm.trans (hmul.trans hrhs)
  · set z := nullZ x t
    set zBar := nullZBar x t
    have hx : xOfNull z zBar = x := xOfNull_nullZ_nullZBar x t
    have ht : tOfNull z zBar = t := tOfNull_nullZ_nullZBar x t
    have h1 := rapidityAnsatz_null_deriv_L F Fbar G
      (hdiffL (xOfNull z zBar, tOfNull z zBar)).hasFDerivAt
    rw [hx, ht] at h1
    have hGeqL := ((satisfiesNullGEqs_def mb F Fbar G β).mp hGeq).2 z zBar
    rw [ht] at hGeqL
    rw [h1, rapidityAnsatz_apply_R]
    dsimp only [z, zBar] at hGeqL ⊢
    rw [exp_eq_mul_half] at hGeqL
    rw [Complex.exp_neg]
    have hmul := congrArg (· * (-Complex.I * (Complex.exp ((β : ℂ) / 2))⁻¹ *
      Fbar (nullZBar x t) * G β (nullZ x t) (nullZBar x t))) hGeqL
    have hlhs :
        2 * deriv (fun z' ↦ G β z' (nullZBar x t)) (nullZ x t) /
            G β (nullZ x t) (nullZBar x t) *
            (-Complex.I * (Complex.exp ((β : ℂ) / 2))⁻¹ * Fbar (nullZBar x t) *
              G β (nullZ x t) (nullZBar x t)) =
          2 * (-Complex.I * (Complex.exp ((β : ℂ) / 2))⁻¹ * Fbar (nullZBar x t) *
            deriv (fun z' ↦ G β z' (nullZBar x t)) (nullZ x t)) := by
      field_simp [hG₀ (nullZ x t) (nullZBar x t)]
    have hrhs :
        Complex.I * (Complex.exp ((β : ℂ) / 2) * Complex.exp ((β : ℂ) / 2)) *
            (mb t : ℂ) * F (nullZ x t) / Fbar (nullZBar x t) *
            (-Complex.I * (Complex.exp ((β : ℂ) / 2))⁻¹ * Fbar (nullZBar x t) *
              G β (nullZ x t) (nullZBar x t)) =
          (mb t : ℂ) * (Complex.exp ((β : ℂ) / 2) * F (nullZ x t) *
            G β (nullZ x t) (nullZBar x t)) := by
      field_simp [hFbar₀ (nullZBar x t), hexp]
      linear_combination
        -((mb t : ℂ) * F (nullZ x t) * G β (nullZ x t) (nullZBar x t)) * hI2
    exact hlhs.symm.trans (hmul.trans hrhs)

private lemma mixed_log_deriv_G_eq {G : ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ 2 (Function.uncurry G)) (hG₀ : ∀ z zBar, G z zBar ≠ 0) (z zBar : ℝ) :
    deriv (fun z' ↦ 2 * deriv (fun w ↦ G z' w) zBar / G z' zBar) z =
      deriv (fun zBar' ↦ 2 * deriv (fun u ↦ G u zBar') z / G z zBar') zBar := by
  set g := Function.uncurry G
  have hg_diff : Differentiable ℝ g := hG.differentiable (by simp)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hG.fderiv_right (by norm_num)
  have hg1_diff : Differentiable ℝ (fderiv ℝ g) := hg1.differentiable (by simp)
  have hsymm :
      fderiv ℝ (fderiv ℝ g) (z, zBar) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ g) (z, zBar) (0, 1) (1, 0) :=
    second_derivative_symmetric (fun p ↦ (hg_diff p).hasFDerivAt)
      ((hg1_diff (z, zBar)).hasFDerivAt) (1, 0) (0, 1)
  have hd_w : ∀ z' w', HasDerivAt (fun w ↦ G z' w) (fderiv ℝ g (z', w') (0, 1)) w' := by
    intro z' w'
    have hline : HasDerivAt (fun w ↦ (z', w)) (0, 1) w' :=
      (hasDerivAt_const w' z').prodMk (hasDerivAt_id w')
    exact (hg_diff (z', w')).hasFDerivAt.comp_hasDerivAt w' hline
  have hd_u : ∀ u' zBar', HasDerivAt (fun u ↦ G u zBar') (fderiv ℝ g (u', zBar') (1, 0)) u' := by
    intro u' zBar'
    have hline : HasDerivAt (fun u ↦ (u, zBar')) (1, 0) u' :=
      (hasDerivAt_id u').prodMk (hasDerivAt_const u' zBar')
    exact (hg_diff (u', zBar')).hasFDerivAt.comp_hasDerivAt u' hline
  have hmixed_z :
      HasDerivAt (fun z' ↦ deriv (fun w ↦ G z' w) zBar)
        (fderiv ℝ (fderiv ℝ g) (z, zBar) (1, 0) (0, 1)) z := by
    have heq : (fun z' ↦ deriv (fun w ↦ G z' w) zBar) =
        fun z' ↦ ContinuousLinearMap.apply ℝ ℂ (0, 1) (fderiv ℝ g (z', zBar)) := by
      ext z'; exact (hd_w z' zBar).deriv
    rw [heq]
    have hline : HasDerivAt (fun z' ↦ (z', zBar)) (1, 0) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z zBar)
    exact (ContinuousLinearMap.apply ℝ ℂ (0, 1)).hasFDerivAt.comp_hasDerivAt z
      ((hg1_diff (z, zBar)).hasFDerivAt.comp_hasDerivAt z hline)
  have hmixed_zBar :
      HasDerivAt (fun zBar' ↦ deriv (fun u ↦ G u zBar') z)
        (fderiv ℝ (fderiv ℝ g) (z, zBar) (0, 1) (1, 0)) zBar := by
    have heq : (fun zBar' ↦ deriv (fun u ↦ G u zBar') z) =
        fun zBar' ↦ ContinuousLinearMap.apply ℝ ℂ (1, 0) (fderiv ℝ g (z, zBar')) := by
      ext zBar'; exact (hd_u z zBar').deriv
    rw [heq]
    have hline : HasDerivAt (fun zBar' ↦ (z, zBar')) (0, 1) zBar :=
      (hasDerivAt_const zBar z).prodMk (hasDerivAt_id zBar)
    exact (ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt.comp_hasDerivAt zBar
      ((hg1_diff (z, zBar)).hasFDerivAt.comp_hasDerivAt zBar hline)
  have hL :
      HasDerivAt (fun z' ↦ 2 * deriv (fun w ↦ G z' w) zBar / G z' zBar)
        ((2 * fderiv ℝ (fderiv ℝ g) (z, zBar) (1, 0) (0, 1) * G z zBar -
          2 * deriv (fun w ↦ G z w) zBar * fderiv ℝ g (z, zBar) (1, 0)) /
          G z zBar ^ 2) z :=
    (hmixed_z.const_mul 2).fun_div (hd_u z zBar) (hG₀ z zBar)
  have hR :
      HasDerivAt (fun zBar' ↦ 2 * deriv (fun u ↦ G u zBar') z / G z zBar')
        ((2 * fderiv ℝ (fderiv ℝ g) (z, zBar) (0, 1) (1, 0) * G z zBar -
          2 * deriv (fun u ↦ G u zBar) z * fderiv ℝ g (z, zBar) (0, 1)) /
          G z zBar ^ 2) zBar :=
    (hmixed_zBar.const_mul 2).fun_div (hd_w z zBar) (hG₀ z zBar)
  rw [hL.deriv, hR.deriv, hsymm, (hd_w z zBar).deriv, (hd_u z zBar).deriv]
  ring

private lemma deriv_null_ratio_eq_zero {mb : ℝ → ℝ} {F Fbar : ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ 2 F) (hF₀ : ∀ z, F z ≠ 0)
    (hFbar : ContDiff ℝ 2 Fbar) (hFbar₀ : ∀ zBar, Fbar zBar ≠ 0)
    (hG : ∀ β, ContDiff ℝ 2 (Function.uncurry (G β))) (hG₀ : ∀ β z zBar, G β z zBar ≠ 0)
    (hpde : ∀ β, SatisfiesDiracPDE mb (rapidityAnsatz F Fbar G β)) (z zBar : ℝ) :
    deriv (fun z' ↦ (mb (tOfNull z' zBar) : ℂ) * Fbar zBar / F z') z = 0 ∧
      deriv (fun zBar' ↦ (mb (tOfNull z zBar') : ℂ) * F z / Fbar zBar') zBar = 0 := by
  have hGeq : ∀ β, SatisfiesNullGEqs mb F Fbar G β := fun β ↦
    satisfiesNullGEqs_of_rapidityAnsatz (hF.differentiable (by simp)) hF₀
      (hFbar.differentiable (by simp)) hFbar₀
      ((hG β).differentiable (by simp)) (hG₀ β) (hpde β)
  have hbeta : ∀ β : ℝ,
      -Complex.exp (-(β : ℂ)) *
          deriv (fun z' ↦ (mb (tOfNull z' zBar) : ℂ) * Fbar zBar / F z') z =
        Complex.exp (β : ℂ) *
          deriv (fun zBar' ↦ (mb (tOfNull z zBar') : ℂ) * F z / Fbar zBar') zBar := by
    intro β
    have hmixed := mixed_log_deriv_G_eq (hG β) (hG₀ β) z zBar
    have hLfun :
        (fun z' ↦ 2 * deriv (fun w ↦ G β z' w) zBar / G β z' zBar) =
          fun z' ↦ (-Complex.I * Complex.exp (-(β : ℂ))) *
            ((mb (tOfNull z' zBar) : ℂ) * Fbar zBar / F z') := by
      ext z'
      rw [((satisfiesNullGEqs_def mb F Fbar G β).mp (hGeq β)).1 z' zBar]
      ring
    have hRfun :
        (fun zBar' ↦ 2 * deriv (fun u ↦ G β u zBar') z / G β z zBar') =
          fun zBar' ↦ (Complex.I * Complex.exp (β : ℂ)) *
            ((mb (tOfNull z zBar') : ℂ) * F z / Fbar zBar') := by
      ext zBar'
      rw [((satisfiesNullGEqs_def mb F Fbar G β).mp (hGeq β)).2 z zBar']
      ring
    rw [hLfun, hRfun, deriv_const_mul_field', deriv_const_mul_field'] at hmixed
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hmixed
  set A := deriv (fun z' ↦ (mb (tOfNull z' zBar) : ℂ) * Fbar zBar / F z') z
  set B := deriv (fun zBar' ↦ (mb (tOfNull z zBar') : ℂ) * F z / Fbar zBar') zBar
  have h0 := hbeta 0
  simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero] at h0
  have h1 := hbeta 1
  simp only [Complex.ofReal_one] at h1
  have hB : (Complex.exp (1 : ℂ) - Complex.exp (-1 : ℂ)) * B = 0 := by
    linear_combination -h1 + Complex.exp (-1 : ℂ) * h0
  have hne : Complex.exp (1 : ℂ) - Complex.exp (-1 : ℂ) ≠ 0 := by
    intro h0'
    have hmul : Complex.exp (1 : ℂ) * Complex.exp (-1 : ℂ) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hsq : Complex.exp (1 : ℂ) ^ 2 = 1 := by
      calc
        Complex.exp (1 : ℂ) ^ 2 = Complex.exp (1 : ℂ) * Complex.exp (1 : ℂ) := by ring
        _ = Complex.exp (1 : ℂ) * Complex.exp (-1 : ℂ) := by rw [sub_eq_zero.mp h0']
        _ = 1 := hmul
    have hre1 : Complex.exp (1 : ℂ) = (Real.exp 1 : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_one]
    have hre : (Complex.exp (1 : ℂ) ^ 2).re = Real.exp 1 ^ 2 := by
      rw [hre1, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsq, Complex.one_re] at hre
    have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    nlinarith
  have hB0 : B = 0 := (mul_eq_zero.mp hB).resolve_left hne
  have hA0 : A = 0 := by
    rw [hB0] at h0
    linear_combination -h0
  exact ⟨hA0, hB0⟩

/-- Null-coordinate mass factorization: compatibility of the
rapidity ansatz across all rapidities implies $m_b(t)^2 = a_+(\bar z) a_-(z)$ for smooth
nonvanishing functions $a_+(\bar z)$ and $a_-(z)$. -/
theorem mass_factorization_of_rapidityAnsatz {mb : ℝ → ℝ} {F Fbar : ℝ → ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} (hmb : ContDiff ℝ 2 mb) (hmb₀ : ∀ t, mb t ≠ 0)
    (hF : ContDiff ℝ 2 F) (hF₀ : ∀ z, F z ≠ 0)
    (hFbar : ContDiff ℝ 2 Fbar) (hFbar₀ : ∀ zBar, Fbar zBar ≠ 0)
    (hG : ∀ β, ContDiff ℝ 2 (Function.uncurry (G β))) (hG₀ : ∀ β z zBar, G β z zBar ≠ 0)
    (hpde : ∀ β, SatisfiesDiracPDE mb (rapidityAnsatz F Fbar G β)) :
    ∃ aPlus aMinus : ℝ → ℂ,
      ContDiff ℝ 2 aPlus ∧ ContDiff ℝ 2 aMinus ∧
      (∀ zBar, aPlus zBar ≠ 0) ∧ (∀ z, aMinus z ≠ 0) ∧
      (∀ z zBar, (mb (tOfNull z zBar) : ℂ) * Fbar zBar / F z = aPlus zBar) ∧
      (∀ z zBar, (mb (tOfNull z zBar) : ℂ) * F z / Fbar zBar = aMinus z) ∧
      (∀ z zBar, (mb (tOfNull z zBar) : ℂ) ^ 2 = aPlus zBar * aMinus z) := by
  let aPlus : ℝ → ℂ := fun zBar ↦ (mb (tOfNull 0 zBar) : ℂ) * Fbar zBar / F 0
  let aMinus : ℝ → ℂ := fun z ↦ (mb (tOfNull z 0) : ℂ) * F z / Fbar 0
  have hmb_c : ContDiff ℝ 2 (fun s ↦ (mb s : ℂ)) := Complex.ofRealCLM.contDiff.comp hmb
  have ht₀ : ContDiff ℝ 2 (fun zBar ↦ tOfNull 0 zBar) := by
    have heq : (fun zBar ↦ tOfNull 0 zBar) = fun zBar ↦ (zBar - 0) / 2 := by
      ext zBar; exact tOfNull_def 0 zBar
    rw [heq]; exact (contDiff_id.sub contDiff_const).div_const 2
  have hz₀ : ContDiff ℝ 2 (fun z ↦ tOfNull z 0) := by
    have heq : (fun z ↦ tOfNull z 0) = fun z ↦ (0 - z) / 2 := by
      ext z; exact tOfNull_def z 0
    rw [heq]; exact (contDiff_const.sub contDiff_id).div_const 2
  have hmb_diff : Differentiable ℝ mb := hmb.differentiable (by simp)
  have hF_diff : Differentiable ℝ F := hF.differentiable (by simp)
  have hFbar_diff : Differentiable ℝ Fbar := hFbar.differentiable (by simp)
  have h1 : ∀ z zBar, (mb (tOfNull z zBar) : ℂ) * Fbar zBar / F z = aPlus zBar := by
    intro z zBar
    let g : ℝ → ℂ := fun z' ↦ (mb (tOfNull z' zBar) : ℂ) * Fbar zBar / F z'
    have hg_diff : Differentiable ℝ g := fun z' ↦ by
      have hm1 : DifferentiableAt ℝ (fun w ↦ (mb (tOfNull w zBar) : ℂ)) z' :=
        ((hmb_diff _).hasDerivAt.comp z'
          (hasDerivAt_tOfNull_left z' zBar)).ofReal_comp.differentiableAt
      exact (hm1.mul (differentiableAt_const _)).div (hF_diff z') (hF₀ z')
    exact is_const_of_deriv_eq_zero hg_diff
      (fun z' ↦ (deriv_null_ratio_eq_zero hF hF₀ hFbar hFbar₀ hG hG₀ hpde z' zBar).1) z 0
  have h2 : ∀ z zBar, (mb (tOfNull z zBar) : ℂ) * F z / Fbar zBar = aMinus z := by
    intro z zBar
    let g : ℝ → ℂ := fun zBar' ↦ (mb (tOfNull z zBar') : ℂ) * F z / Fbar zBar'
    have hg_diff : Differentiable ℝ g := fun zBar' ↦ by
      have hm1 : DifferentiableAt ℝ (fun w ↦ (mb (tOfNull z w) : ℂ)) zBar' :=
        ((hmb_diff _).hasDerivAt.comp zBar'
          (hasDerivAt_tOfNull_right z zBar')).ofReal_comp.differentiableAt
      exact (hm1.mul (differentiableAt_const _)).div (hFbar_diff zBar') (hFbar₀ zBar')
    exact is_const_of_deriv_eq_zero hg_diff
      (fun zBar' ↦ (deriv_null_ratio_eq_zero hF hF₀ hFbar hFbar₀ hG hG₀ hpde z zBar').2) zBar 0
  refine ⟨aPlus, aMinus, ((hmb_c.comp ht₀).mul hFbar).div_const (F 0),
    ((hmb_c.comp hz₀).mul hF).div_const (Fbar 0),
    fun zBar ↦ div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hmb₀ _)) (hFbar₀ zBar))
      (hF₀ 0),
    fun z ↦ div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hmb₀ _)) (hF₀ z)) (hFbar₀ 0),
    h1, h2, fun z zBar ↦ ?_⟩
  have hFz : F z ≠ 0 := hF₀ z
  have hFbarz : Fbar zBar ≠ 0 := hFbar₀ zBar
  have hmul := congrArg₂ (· * ·) (h1 z zBar) (h2 z zBar)
  have hsq :
      ((mb (tOfNull z zBar) : ℂ) * Fbar zBar / F z) *
          ((mb (tOfNull z zBar) : ℂ) * F z / Fbar zBar) =
        (mb (tOfNull z zBar) : ℂ) ^ 2 := by
    field_simp [hFz, hFbarz]
  exact hsq.symm.trans hmul

/-- Logarithmic norm form of the null-coordinate mass factorization:
$2\log |m_b((\bar z - z)/2)| = \log \|a_+(\bar z)\| + \log \|a_-(z)\|$. -/
theorem two_mul_log_abs_eq_add_of_mass_factorization {mb : ℝ → ℝ} {aPlus aMinus : ℝ → ℂ}
    (haPlus₀ : ∀ zBar, aPlus zBar ≠ 0) (haMinus₀ : ∀ z, aMinus z ≠ 0)
    (hsq : ∀ z zBar, (mb (tOfNull z zBar) : ℂ) ^ 2 = aPlus zBar * aMinus z) (z zBar : ℝ) :
    2 * Real.log |mb (tOfNull z zBar)| = Real.log ‖aPlus zBar‖ + Real.log ‖aMinus z‖ := by
  have hnorm := congrArg norm (hsq z zBar)
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul] at hnorm
  have hlog := congrArg Real.log hnorm
  rw [Real.log_pow, Real.log_mul (norm_ne_zero_iff.mpr (haPlus₀ zBar))
    (norm_ne_zero_iff.mpr (haMinus₀ z))] at hlog
  simpa using hlog

private lemma continuous_ne_zero_const_sign {f : ℝ → ℝ} (hf : Continuous f)
    (hf₀ : ∀ t, f t ≠ 0) :
    (∀ t, 0 < f t) ∨ (∀ t, f t < 0) := by
  rcases lt_or_gt_of_ne (hf₀ 0) with hneg | hpos
  · right; intro t; by_contra hge; push Not at hge
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hf.continuousOn
      (Set.mem_uIcc.mpr (Or.inl ⟨hneg.le, hge⟩))
    exact hf₀ s hs
  · left; intro t; by_contra hle; push Not at hle
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hf.continuousOn
      (Set.mem_uIcc.mpr (Or.inl ⟨hle, hpos.le⟩))
    exact hf₀ s hs

private lemma contDiff_log_abs {mb : ℝ → ℝ} (hmb : ContDiff ℝ 2 mb) (hmb₀ : ∀ t, mb t ≠ 0) :
    ContDiff ℝ 2 (fun t ↦ Real.log |mb t|) := by
  rw [show (fun t ↦ Real.log |mb t|) = fun t ↦ Real.log (mb t) from
    funext fun t ↦ Real.log_abs (mb t)]
  exact hmb.log hmb₀

private lemma differentiable_normSq_comp {a : ℝ → ℂ} (ha : Differentiable ℝ a) :
    Differentiable ℝ (fun w ↦ Complex.normSq (a w)) := by
  have heq : (fun w ↦ Complex.normSq (a w)) =
      fun w ↦ (Complex.reCLM (a w)) ^ 2 + (Complex.imCLM (a w)) ^ 2 := by
    ext w; simp [Complex.normSq_apply, sq]
  rw [heq]
  intro w
  exact ((Complex.reCLM.differentiableAt.comp w (ha w)).pow 2).add
    ((Complex.imCLM.differentiableAt.comp w (ha w)).pow 2)

/-- Mixed-derivative mass equation:
$\frac{\mathrm{d}^2}{\mathrm{d} t^2} \log |m_b(t)| = 0$. -/
theorem deriv_deriv_log_abs_mass_eq_zero {mb : ℝ → ℝ} {F Fbar : ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hmb : ContDiff ℝ 2 mb) (hmb₀ : ∀ t, mb t ≠ 0)
    (hF : ContDiff ℝ 2 F) (hF₀ : ∀ z, F z ≠ 0)
    (hFbar : ContDiff ℝ 2 Fbar) (hFbar₀ : ∀ zBar, Fbar zBar ≠ 0)
    (hG : ∀ β, ContDiff ℝ 2 (Function.uncurry (G β))) (hG₀ : ∀ β z zBar, G β z zBar ≠ 0)
    (hpde : ∀ β, SatisfiesDiracPDE mb (rapidityAnsatz F Fbar G β)) (t : ℝ) :
    deriv (deriv (fun s ↦ Real.log |mb s|)) t = 0 := by
  obtain ⟨aPlus, aMinus, haPlus_cd, _, haPlus₀, haMinus₀, _, _, hsq⟩ :=
    mass_factorization_of_rapidityAnsatz hmb hmb₀ hF hF₀ hFbar hFbar₀ hG hG₀ hpde
  let φ : ℝ → ℝ := fun s ↦ Real.log |mb s|
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_log_abs hmb hmb₀
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
  have hdφ_diff : Differentiable ℝ (deriv φ) := hφ_cd.differentiable_deriv_two
  let cPlus : ℝ → ℝ := fun zBar ↦ deriv (fun w ↦ Real.log (Complex.normSq (aPlus w))) zBar
  have hlog_normSq_diff : Differentiable ℝ (fun w ↦ Real.log (Complex.normSq (aPlus w))) :=
    (differentiable_normSq_comp (haPlus_cd.differentiable (by simp))).log fun w ↦
      (Complex.normSq_pos.mpr (haPlus₀ w)).ne'
  have hfirst : ∀ z zBar, 2 * deriv φ (tOfNull z zBar) = cPlus zBar := by
    intro z zBar
    have hid : ∀ zBar',
        4 * φ (tOfNull z zBar') =
          Real.log (Complex.normSq (aPlus zBar')) + Real.log (Complex.normSq (aMinus z)) := by
      intro zBar'
      have h2 := two_mul_log_abs_eq_add_of_mass_factorization haPlus₀ haMinus₀ hsq z zBar'
      rw [Complex.normSq_eq_norm_sq, Real.log_pow, Complex.normSq_eq_norm_sq, Real.log_pow]
      push_cast
      dsimp only [φ]
      linarith
    have hL0 :
        HasDerivAt (fun zBar' ↦ 4 * φ (tOfNull z zBar'))
          (4 * (deriv φ (tOfNull z zBar) * (1 / 2 : ℝ))) zBar :=
      ((hφ_diff (tOfNull z zBar)).hasDerivAt.comp zBar
        (hasDerivAt_tOfNull_right z zBar)).const_mul (4 : ℝ)
    have hL :
        HasDerivAt (fun zBar' ↦ 4 * φ (tOfNull z zBar'))
          (2 * deriv φ (tOfNull z zBar)) zBar := by
      rwa [show 4 * (deriv φ (tOfNull z zBar) * (1 / 2 : ℝ)) =
        2 * deriv φ (tOfNull z zBar) by ring] at hL0
    have hR :
        HasDerivAt
          (fun zBar' ↦
            Real.log (Complex.normSq (aPlus zBar')) + Real.log (Complex.normSq (aMinus z)))
          (cPlus zBar) zBar :=
      (hlog_normSq_diff zBar).hasDerivAt.add_const _
    rw [funext hid] at hL
    exact hL.unique hR
  have hsecond : ∀ z zBar, deriv (deriv φ) (tOfNull z zBar) = 0 := by
    intro z zBar
    have hL0 :=
      ((hdφ_diff (tOfNull z zBar)).hasDerivAt.comp z
        (hasDerivAt_tOfNull_left z zBar)).const_mul (2 : ℝ)
    have hL :
        HasDerivAt (fun z' ↦ 2 * deriv φ (tOfNull z' zBar))
          (-deriv (deriv φ) (tOfNull z zBar)) z := by
      rwa [show 2 * (deriv (deriv φ) (tOfNull z zBar) * -(1 / 2 : ℝ)) =
        -deriv (deriv φ) (tOfNull z zBar) by ring] at hL0
    rw [funext fun z' ↦ hfirst z' zBar] at hL
    linarith [hL.unique (hasDerivAt_const z (cPlus zBar))]
  have ht : tOfNull (-t) t = t := by rw [tOfNull_def]; ring
  have hres := hsecond (-t) t
  rw [ht] at hres
  exact hres

/-- Exponential mass protocol selection: within the smooth nonzero
rapidity-factorized ansatz, compatibility of the one-particle Dirac equations across all
rapidities forces $m_b(t) = m_* e^{\kappa t}$ with $m_* \ne 0$. -/
theorem protocol_of_rapidityAnsatz {mb : ℝ → ℝ} {F Fbar : ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hmb : ContDiff ℝ 2 mb) (hmb₀ : ∀ t, mb t ≠ 0)
    (hF : ContDiff ℝ 2 F) (hF₀ : ∀ z, F z ≠ 0)
    (hFbar : ContDiff ℝ 2 Fbar) (hFbar₀ : ∀ zBar, Fbar zBar ≠ 0)
    (hG : ∀ β, ContDiff ℝ 2 (Function.uncurry (G β))) (hG₀ : ∀ β z zBar, G β z zBar ≠ 0)
    (hpde : ∀ β, SatisfiesDiracPDE mb (rapidityAnsatz F Fbar G β)) :
    ∃ m₀ κ : ℝ, m₀ ≠ 0 ∧ ∀ t, mb t = expMass m₀ κ t := by
  let φ : ℝ → ℝ := fun s ↦ Real.log |mb s|
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_log_abs hmb hmb₀
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
  have hdφ_diff : Differentiable ℝ (deriv φ) := hφ_cd.differentiable_deriv_two
  let κ : ℝ := deriv φ 0
  have hdφ_const : ∀ s, deriv φ s = κ := fun s ↦
    is_const_of_deriv_eq_zero hdφ_diff
      (deriv_deriv_log_abs_mass_eq_zero hmb hmb₀ hF hF₀ hFbar hFbar₀ hG hG₀ hpde) s 0
  let ψ : ℝ → ℝ := fun s ↦ φ s - κ * s
  have hψ_diff : Differentiable ℝ ψ := fun s ↦
    (hφ_diff s).sub (differentiableAt_id.const_mul κ)
  have hψ_deriv : ∀ s, deriv ψ s = 0 := by
    intro s
    have h1 : HasDerivAt ψ (deriv φ s - κ * 1) s :=
      (hφ_diff s).hasDerivAt.fun_sub ((hasDerivAt_id s).const_mul κ)
    rw [h1.deriv, hdφ_const s, mul_one, sub_self]
  have hlog_lin : ∀ s, φ s = φ 0 + κ * s := by
    intro s
    have hEq := is_const_of_deriv_eq_zero hψ_diff hψ_deriv s 0
    dsimp only [ψ] at hEq
    linarith
  have habs : ∀ s, |mb s| = |mb 0| * Real.exp (κ * s) := by
    intro s
    have hexp := congrArg Real.exp (hlog_lin s)
    dsimp only [φ] at hexp
    rw [Real.exp_log (abs_pos.mpr (hmb₀ s)), Real.exp_add,
      Real.exp_log (abs_pos.mpr (hmb₀ 0))] at hexp
    exact hexp
  refine ⟨mb 0, κ, hmb₀ 0, fun t ↦ ?_⟩
  rw [expMass_def]
  rcases continuous_ne_zero_const_sign hmb.continuous hmb₀ with hpos | hneg
  · have ht := habs t; rwa [abs_of_pos (hpos t), abs_of_pos (hpos 0)] at ht
  · have ht := habs t; rw [abs_of_neg (hneg t), abs_of_neg (hneg 0), neg_mul, neg_inj] at ht
    exact ht

/-! ### Explicit Exponential Solution and Direct Verification -/

/-- Null-coordinate factorization identity for the explicit factors `nullFactorF` and
`nullFactorFBar` under the exponential mass protocol `expMass`. -/
theorem expMass_nullFactor_factorization (m₀ κ z zBar : ℝ) :
    ((expMass m₀ κ (tOfNull z zBar) : ℂ) * nullFactorFBar κ zBar / nullFactorF κ z =
      (m₀ : ℂ) * Complex.exp ((κ : ℂ) * (zBar : ℂ))) ∧
    ((expMass m₀ κ (tOfNull z zBar) : ℂ) * nullFactorF κ z / nullFactorFBar κ zBar =
      (m₀ : ℂ) * Complex.exp (-((κ : ℂ) * (z : ℂ)))) ∧
    ((expMass m₀ κ (tOfNull z zBar) : ℂ) ^ 2 =
      ((m₀ : ℂ) * Complex.exp ((κ : ℂ) * (zBar : ℂ))) *
        ((m₀ : ℂ) * Complex.exp (-((κ : ℂ) * (z : ℂ))))) := by
  rw [expMass_def, tOfNull_def, nullFactorF_def, nullFactorFBar_def, Complex.ofReal_mul,
    Complex.ofReal_exp]
  push_cast
  have hexp1 :
      Complex.exp ((κ : ℂ) * (((zBar : ℂ) - (z : ℂ)) / 2)) *
          Complex.exp ((κ : ℂ) * (zBar : ℂ) / 2) /
          Complex.exp (-((κ : ℂ) * (z : ℂ) / 2)) =
        Complex.exp ((κ : ℂ) * (zBar : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
  have hexp2 :
      Complex.exp ((κ : ℂ) * (((zBar : ℂ) - (z : ℂ)) / 2)) *
          Complex.exp (-((κ : ℂ) * (z : ℂ) / 2)) /
          Complex.exp ((κ : ℂ) * (zBar : ℂ) / 2) =
        Complex.exp (-((κ : ℂ) * (z : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc, mul_assoc, ← mul_div_assoc, hexp1]
  · rw [mul_div_assoc, mul_assoc, ← mul_div_assoc, hexp2]
  · rw [mul_pow, ← Complex.exp_nsmul, nsmul_eq_mul, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    · ring
    · rw [Nat.cast_ofNat]; ring

/-- Verification that `hatG` pulled back to null coordinates solves `SatisfiesNullGEqs` for
`expMass` whenever $\kappa \ne 0$. -/
theorem hatG_satisfiesNullGEqs {m₀ κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    SatisfiesNullGEqs (expMass m₀ κ) (nullFactorF κ) (nullFactorFBar κ)
      (fun β' z zBar ↦ hatG m₀ κ β' (xOfNull z zBar) (tOfNull z zBar)) β := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [satisfiesNullGEqs_def]
  have hhatG : ∀ z zBar,
      hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar) =
        Complex.exp (-(Complex.I * (m₀ : ℂ) / (2 * (κ : ℂ))) *
          (Complex.exp (-(β : ℂ) + (κ : ℂ) * (zBar : ℂ)) +
            Complex.exp ((β : ℂ) - (κ : ℂ) * (z : ℂ)))) := by
    intro z zBar; rw [hatG_def, nullZ_xOfNull_tOfNull, nullZBar_xOfNull_tOfNull]
  let c : ℂ := -(Complex.I * (m₀ : ℂ) / (2 * (κ : ℂ)))
  constructor
  · intro z zBar
    have hid : HasDerivAt (fun w : ℝ ↦ (w : ℂ)) 1 zBar := (hasDerivAt_id zBar).ofReal_comp
    have hd_exp :
        HasDerivAt (fun w : ℝ ↦ Complex.exp (-(β : ℂ) + (κ : ℂ) * (w : ℂ)))
          ((κ : ℂ) * Complex.exp (-(β : ℂ) + (κ : ℂ) * (zBar : ℂ))) zBar := by
      simpa [mul_comm] using
        ((hid.const_mul (κ : ℂ)).const_add (-(β : ℂ))).cexp
    have hd_G_raw :=
      ((hd_exp.add_const (Complex.exp ((β : ℂ) - (κ : ℂ) * (z : ℂ)))).const_mul c).cexp
    have hd_G :
        HasDerivAt (fun w : ℝ ↦ hatG m₀ κ β (xOfNull z w) (tOfNull z w))
          (c * ((κ : ℂ) * Complex.exp (-(β : ℂ) + (κ : ℂ) * (zBar : ℂ))) *
            hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar)) zBar := by
      rw [funext (hhatG z), hhatG z zBar]
      convert hd_G_raw using 1
      ring
    have hGne : hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar) ≠ 0 := hatG_ne_zero _ _ _ _ _
    rw [hd_G.deriv, show 2 * (c * ((κ : ℂ) * Complex.exp (-(β : ℂ) + (κ : ℂ) * (zBar : ℂ))) *
        hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar)) /
        hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar) =
        2 * (c * ((κ : ℂ) * Complex.exp (-(β : ℂ) + (κ : ℂ) * (zBar : ℂ)))) by
      field_simp [hGne]]
    rw [mul_assoc (-Complex.I * Complex.exp (-(β : ℂ))), mul_div_assoc,
      (expMass_nullFactor_factorization m₀ κ z zBar).1]
    dsimp only [c]
    rw [Complex.exp_add]
    field_simp [hκC]
  · intro z zBar
    have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 z := (hasDerivAt_id z).ofReal_comp
    have hd_exp :
        HasDerivAt (fun u : ℝ ↦ Complex.exp ((β : ℂ) - (κ : ℂ) * (u : ℂ)))
          (-(κ : ℂ) * Complex.exp ((β : ℂ) - (κ : ℂ) * (z : ℂ))) z := by
      simpa [mul_comm] using ((hid.const_mul (κ : ℂ)).const_sub (β : ℂ)).cexp
    have hd_G_raw :=
      ((hd_exp.const_add (Complex.exp (-(β : ℂ) + (κ : ℂ) * (zBar : ℂ)))).const_mul c).cexp
    have hd_G :
        HasDerivAt (fun u : ℝ ↦ hatG m₀ κ β (xOfNull u zBar) (tOfNull u zBar))
          (c * (-(κ : ℂ) * Complex.exp ((β : ℂ) - (κ : ℂ) * (z : ℂ))) *
            hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar)) z := by
      rw [funext fun u ↦ hhatG u zBar, hhatG z zBar]
      convert hd_G_raw using 1
      ring
    have hGne : hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar) ≠ 0 := hatG_ne_zero _ _ _ _ _
    rw [hd_G.deriv, show 2 * (c * (-(κ : ℂ) * Complex.exp ((β : ℂ) - (κ : ℂ) * (z : ℂ))) *
        hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar)) /
        hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar) =
        2 * (c * (-(κ : ℂ) * Complex.exp ((β : ℂ) - (κ : ℂ) * (z : ℂ)))) by
      field_simp [hGne]]
    rw [mul_assoc (Complex.I * Complex.exp (β : ℂ)), mul_div_assoc,
      (expMass_nullFactor_factorization m₀ κ z zBar).2.1]
    dsimp only [c]
    rw [sub_eq_add_neg, Complex.exp_add]
    field_simp [hκC]

/-- The explicit one-particle spinor `hatSpinor` solves the chiral Dirac PDE for `expMass` for
all $m_*, \beta \in \mathbb{R}$ and $\kappa \ne 0$. -/
theorem hatSpinor_satisfiesDiracPDE {m₀ κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    SatisfiesDiracPDE (expMass m₀ κ) (hatSpinor m₀ κ β) := by
  have heq : hatSpinor m₀ κ β =
      rapidityAnsatz (nullFactorF κ) (nullFactorFBar κ)
        (fun β' z zBar ↦ hatG m₀ κ β' (xOfNull z zBar) (tOfNull z zBar)) β := by
    ext x t c; exact hatSpinor_eq_rapidityAnsatz_null hκ β x t c
  rw [heq]
  have hF_diff : Differentiable ℝ (nullFactorF κ) := fun z ↦ by
    have hf : nullFactorF κ = fun w : ℝ ↦ Complex.exp (-((κ : ℂ) * (w : ℂ) / 2)) :=
      funext (nullFactorF_def κ)
    rw [hf]
    exact (((Complex.ofRealCLM.differentiableAt.const_mul (κ : ℂ)).div_const 2).neg).cexp
  have hFbar_diff : Differentiable ℝ (nullFactorFBar κ) := fun zBar ↦ by
    have hf : nullFactorFBar κ = fun w : ℝ ↦ Complex.exp ((κ : ℂ) * (w : ℂ) / 2) :=
      funext (nullFactorFBar_def κ)
    rw [hf]
    exact ((Complex.ofRealCLM.differentiableAt.const_mul (κ : ℂ)).div_const 2).cexp
  have hG_diff : Differentiable ℝ
      (Function.uncurry (fun z zBar ↦ hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar))) := by
    have hf :
        Function.uncurry (fun z zBar ↦ hatG m₀ κ β (xOfNull z zBar) (tOfNull z zBar)) =
          fun p : ℝ × ℝ ↦ Complex.exp (-(Complex.I * (m₀ : ℂ) / (2 * (κ : ℂ))) *
            (Complex.exp (-(β : ℂ) + (κ : ℂ) * (p.2 : ℂ)) +
              Complex.exp ((β : ℂ) - (κ : ℂ) * (p.1 : ℂ)))) := by
      ext p; dsimp only [Function.uncurry]
      rw [hatG_def, nullZ_xOfNull_tOfNull, nullZBar_xOfNull_tOfNull]
    rw [hf]
    intro p
    have hp1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) p :=
      Complex.ofRealCLM.differentiableAt.comp p differentiableAt_fst
    have hp2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p :=
      Complex.ofRealCLM.differentiableAt.comp p differentiableAt_snd
    exact ((differentiableAt_const _).mul
      (((differentiableAt_const _).add ((differentiableAt_const _).mul hp2)).cexp.add
        (((differentiableAt_const _).sub ((differentiableAt_const _).mul hp1)).cexp))).cexp
  exact rapidityAnsatz_satisfiesDiracPDE_of_nullGEqs
    hF_diff (nullFactorF_ne_zero κ) hFbar_diff (nullFactorFBar_ne_zero κ)
    hG_diff (fun _ _ ↦ hatG_ne_zero m₀ κ β _ _) (hatG_satisfiesNullGEqs hκ β)

/-- The explicit one-particle spinor `hatSpinor` solves `SatisfiesDiracMatrixPDE` for
`expMass` whenever $\kappa \ne 0$. -/
theorem hatSpinor_satisfiesDiracMatrixPDE {m₀ κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    SatisfiesDiracMatrixPDE (expMass m₀ κ) (hatSpinor m₀ κ β) :=
  (satisfiesDiracMatrixPDE_iff_satisfiesDiracPDE _ _).mpr (hatSpinor_satisfiesDiracPDE hκ β)

/-- Bundled converse compatibility theorem for the exponential protocol `expMass`: null
factorization, null `G`-equations, and chiral/matrix Dirac PDEs. -/
theorem expMass_compatibility {m₀ κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    (∀ z zBar,
      ((expMass m₀ κ (tOfNull z zBar) : ℂ) * nullFactorFBar κ zBar / nullFactorF κ z =
        (m₀ : ℂ) * Complex.exp ((κ : ℂ) * (zBar : ℂ))) ∧
      ((expMass m₀ κ (tOfNull z zBar) : ℂ) * nullFactorF κ z / nullFactorFBar κ zBar =
        (m₀ : ℂ) * Complex.exp (-((κ : ℂ) * (z : ℂ))))) ∧
    SatisfiesNullGEqs (expMass m₀ κ) (nullFactorF κ) (nullFactorFBar κ)
      (fun β' z zBar ↦ hatG m₀ κ β' (xOfNull z zBar) (tOfNull z zBar)) β ∧
    SatisfiesDiracPDE (expMass m₀ κ) (hatSpinor m₀ κ β) ∧
    SatisfiesDiracMatrixPDE (expMass m₀ κ) (hatSpinor m₀ κ β) :=
  ⟨fun z zBar ↦ ⟨(expMass_nullFactor_factorization m₀ κ z zBar).1,
      (expMass_nullFactor_factorization m₀ κ z zBar).2.1⟩,
    hatG_satisfiesNullGEqs hκ β,
    hatSpinor_satisfiesDiracPDE hκ β,
    hatSpinor_satisfiesDiracMatrixPDE hκ β⟩

/-! ### Spatial Winding and the Rapidity Lattice -/

/-- Discrete physical rapidity lattice $\beta_n = \widetilde\beta + p n$ with $p = \kappa L$. -/
def rapidityLattice (βtilde κ L : ℝ) (n : ℤ) : ℝ :=
  βtilde + rapidityStep κ L * (n : ℝ)

theorem rapidityLattice_def (βtilde κ L : ℝ) (n : ℤ) :
    rapidityLattice βtilde κ L n = βtilde + rapidityStep κ L * (n : ℝ) := by rfl

@[simp]
theorem rapidityLattice_zero (βtilde κ L : ℝ) :
    rapidityLattice βtilde κ L 0 = βtilde := by
  simp [rapidityLattice_def]

theorem rapidityLattice_sub_one (βtilde κ L : ℝ) (n : ℤ) :
    rapidityLattice βtilde κ L n - rapidityStep κ L = rapidityLattice βtilde κ L (n - 1) := by
  rw [rapidityLattice_def, rapidityLattice_def]; push_cast; ring

/-- Spatial winding translation:
$\widehat f_\beta(x + L, t) = \widehat f_{\beta - \kappa L}(x, t)$. -/
theorem hatSpinor_winding (m₀ κ L β x t : ℝ) (c : SpinorComp) :
    hatSpinor m₀ κ β (x + L) t c = hatSpinor m₀ κ (β - rapidityStep κ L) x t c := by
  have hdiff : β - κ * (x + L) = (β - rapidityStep κ L) - κ * x := by
    rw [rapidityStep_def]; ring
  have hdiffC :
      (β : ℂ) - (κ : ℂ) * ((x + L : ℝ) : ℂ) =
        ((β - rapidityStep κ L : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ) := by
    rw [rapidityStep_def]; push_cast; ring
  cases c
  · rw [hatSpinor_apply_R, hatSpinor_apply_R, hdiff]
    simp only [Complex.ofReal_add] at hdiffC ⊢; rw [hdiffC]
  · rw [hatSpinor_apply_L, hatSpinor_apply_L, hdiff]
    simp only [Complex.ofReal_add] at hdiffC ⊢; rw [hdiffC]

/-- Exact modulus of the right-moving component `hatSpinor ... .R`. -/
theorem norm_hatSpinor_R (m₀ κ β x t : ℝ) :
    ‖hatSpinor m₀ κ β x t .R‖ = Real.exp (κ * t / 2) * Real.exp ((β - κ * x) / 2) := by
  rw [hatSpinor_apply_R, norm_mul, norm_mul]
  have h1 : ((κ : ℂ) * (t : ℂ) / 2) = ((κ * t / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) = (((β - κ * x) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have h3 : -(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ) =
      Complex.I * ((-(1 / κ) * expMass m₀ κ t * Real.cosh (β - κ * x) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, h3, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Exact modulus of the left-moving component `hatSpinor ... .L`. -/
theorem norm_hatSpinor_L (m₀ κ β x t : ℝ) :
    ‖hatSpinor m₀ κ β x t .L‖ = Real.exp (κ * t / 2) * Real.exp (-((β - κ * x) / 2)) := by
  rw [hatSpinor_apply_L, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h1 : ((κ : ℂ) * (t : ℂ) / 2) = ((κ * t / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : -((β : ℂ) - (κ : ℂ) * (x : ℂ)) / 2 = ((-((β - κ * x) / 2) : ℝ) : ℂ) := by
    push_cast; ring
  have h3 : -(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) * (Real.cosh (β - κ * x) : ℂ) =
      Complex.I * ((-(1 / κ) * expMass m₀ κ t * Real.cosh (β - κ * x) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, h3, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Failure of naive single-rapidity periodicity whenever $p = \kappa L \ne 0$: for every
$(m_*, \beta, x, t)$, $\widehat f_\beta^R(x + L, t) \ne \widehat f_\beta^R(x, t)$. -/
theorem hatSpinor_not_periodic_of_ne_zero {κ L : ℝ} (hp : rapidityStep κ L ≠ 0)
    (m₀ β x t : ℝ) :
    hatSpinor m₀ κ β (x + L) t .R ≠ hatSpinor m₀ κ β x t .R := by
  intro h
  have hn := congrArg norm h
  rw [norm_hatSpinor_R, norm_hatSpinor_R] at hn
  have hinj := Real.exp_injective (mul_left_cancel₀ (Real.exp_ne_zero _) hn)
  apply hp; rw [rapidityStep_def]; linarith

/-- Explicit concrete witness showing failure of single-rapidity periodicity. -/
theorem hatSpinor_not_periodic_witness :
    hatSpinor 1 1 0 (0 + 1) 0 .R ≠ hatSpinor 1 1 0 0 0 .R :=
  hatSpinor_not_periodic_of_ne_zero (by simp [rapidityStep_def]) 1 0 0 0

/-- Rapidity-lattice shift under spatial winding: shifting $x \mapsto x + L$ maps lattice index
$n$ to $n - 1$. -/
theorem hatSpinor_lattice_shift (m₀ κ L βtilde x t : ℝ) (n : ℤ) (c : SpinorComp) :
    hatSpinor m₀ κ (rapidityLattice βtilde κ L n) (x + L) t c =
      hatSpinor m₀ κ (rapidityLattice βtilde κ L (n - 1)) x t c := by
  rw [hatSpinor_winding, rapidityLattice_sub_one]

/-- Finite-sum winding identity over any `Finset ℤ` shifted by `Equiv.subRight (1 : ℤ)`. -/
theorem sum_hatSpinor_lattice_winding (s : Finset ℤ) (m₀ κ L βtilde x t : ℝ)
    (c : SpinorComp) :
    (∑ n ∈ s, hatSpinor m₀ κ (rapidityLattice βtilde κ L n) (x + L) t c) =
      ∑ m ∈ s.map (Equiv.subRight (1 : ℤ)).toEmbedding,
        hatSpinor m₀ κ (rapidityLattice βtilde κ L m) x t c := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun n _ ↦ hatSpinor_lattice_shift m₀ κ L βtilde x t n c

/-- Symmetric finite-cutoff winding identity on `Finset.Icc (-N : ℤ) N`, exposing the
boundary shift terms. -/
theorem sum_Icc_hatSpinor_lattice_winding (N : ℕ) (m₀ κ L βtilde x t : ℝ)
    (c : SpinorComp) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        hatSpinor m₀ κ (rapidityLattice βtilde κ L n) (x + L) t c) =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        hatSpinor m₀ κ (rapidityLattice βtilde κ L n) x t c) +
        hatSpinor m₀ κ (rapidityLattice βtilde κ L (-(N : ℤ) - 1)) x t c -
        hatSpinor m₀ κ (rapidityLattice βtilde κ L (N : ℤ)) x t c := by
  have h1 :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          hatSpinor m₀ κ (rapidityLattice βtilde κ L n) (x + L) t c) =
        ∑ m ∈ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) - 1),
          hatSpinor m₀ κ (rapidityLattice βtilde κ L m) x t c := by
    rw [sum_hatSpinor_lattice_winding]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.subRight_apply, Finset.mem_Icc]
    exact ⟨fun ⟨n, ⟨h1, h2⟩, hn⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨h1, h2⟩ ↦ ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩⟩
  rw [h1]
  have hsplitL :
      Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) - 1) =
        insert (-(N : ℤ) - 1) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotL : -(N : ℤ) - 1 ∉ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hsplitR :
      Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert (N : ℤ) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotR : (N : ℤ) ∉ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplitL, Finset.sum_insert hnotL, hsplitR, Finset.sum_insert hnotR]
  ring

/-- Infinite rapidity-lattice sum invariance under $x \mapsto x + L$ via the bijection
`Equiv.subRight (1 : ℤ)` on $\mathbb{Z}$. -/
theorem tsum_hatSpinor_winding (w : ℤ → ℂ) (m₀ κ L βtilde x t : ℝ) (c : SpinorComp) :
    (∑' n : ℤ, w (n - 1) * hatSpinor m₀ κ (rapidityLattice βtilde κ L n) (x + L) t c) =
      ∑' n : ℤ, w n * hatSpinor m₀ κ (rapidityLattice βtilde κ L n) x t c := by
  have hcongr :
      (fun n : ℤ ↦ w (n - 1) * hatSpinor m₀ κ (rapidityLattice βtilde κ L n) (x + L) t c) =
        fun n : ℤ ↦
          w ((Equiv.subRight (1 : ℤ)) n) *
            hatSpinor m₀ κ (rapidityLattice βtilde κ L ((Equiv.subRight (1 : ℤ)) n)) x t c := by
    ext n; simp only [Equiv.subRight_apply, hatSpinor_lattice_shift]
  rw [hcongr]
  exact Equiv.tsum_eq (Equiv.subRight (1 : ℤ))
    fun n ↦ w n * hatSpinor m₀ κ (rapidityLattice βtilde κ L n) x t c

/-- Non-vacuity witness: Gaussian-damped rapidity-lattice sums are unconditionally summable. -/
theorem summable_gaussian_mul_hatSpinor (m₀ κ L βtilde x t : ℝ) (c : SpinorComp) :
    Summable fun n : ℤ ↦
      (Real.exp (-(n : ℝ) ^ 2) : ℂ) *
        hatSpinor m₀ κ (rapidityLattice βtilde κ L n) x t c := by
  have hgeom : Summable (fun n : ℤ ↦ Real.exp (-|(n : ℝ)|)) := by
    have hr : Summable (fun k : ℕ ↦ Real.exp (-1) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · simpa [abs_of_nonneg, ← Real.exp_nat_mul] using hr
    · convert hr using 1; ext k; rw [← Real.exp_nat_mul]; simp
  refine Summable.of_norm_bounded_eventually
    (hgeom.mul_left (Real.exp (κ * t / 2) *
      Real.exp (|βtilde - κ * x| / 2 + 1 + (|rapidityStep κ L| / 2) ^ 2))) ?_
  filter_upwards with n
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hnorm_hat :
      ‖hatSpinor m₀ κ (rapidityLattice βtilde κ L n) x t c‖ ≤
        Real.exp (κ * t / 2) * Real.exp (|βtilde - κ * x| / 2 +
          (|rapidityStep κ L| / 2) * |(n : ℝ)|) := by
    cases c
    · rw [norm_hatSpinor_R, rapidityLattice_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      rw [show (βtilde + rapidityStep κ L * (n : ℝ) - κ * x) / 2 =
          (βtilde - κ * x) / 2 + (rapidityStep κ L / 2) * (n : ℝ) by ring]
      calc
        (βtilde - κ * x) / 2 + (rapidityStep κ L / 2) * (n : ℝ)
            ≤ |(βtilde - κ * x) / 2| + |(rapidityStep κ L / 2) * (n : ℝ)| :=
          add_le_add (le_abs_self _) (le_abs_self _)
        _ = |βtilde - κ * x| / 2 + (|rapidityStep κ L| / 2) * |(n : ℝ)| := by
          simp [abs_div, abs_mul]
    · rw [norm_hatSpinor_L, rapidityLattice_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      rw [show -((βtilde + rapidityStep κ L * (n : ℝ) - κ * x) / 2) =
          -((βtilde - κ * x) / 2) - (rapidityStep κ L / 2) * (n : ℝ) by ring]
      calc
        -((βtilde - κ * x) / 2) - (rapidityStep κ L / 2) * (n : ℝ)
            ≤ |-((βtilde - κ * x) / 2)| + |-((rapidityStep κ L / 2) * (n : ℝ))| :=
          add_le_add (le_abs_self _) (le_abs_self _)
        _ = |βtilde - κ * x| / 2 + (|rapidityStep κ L| / 2) * |(n : ℝ)| := by
          simp [abs_neg, abs_div, abs_mul]
  have habsn : 0 ≤ |(n : ℝ)| := abs_nonneg _
  have hsq1 : 0 ≤ (|(n : ℝ)| - (|rapidityStep κ L| / 2 + 1 / 2)) ^ 2 := sq_nonneg _
  have hn2 : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
  have hquad :
      -(n : ℝ) ^ 2 + (|rapidityStep κ L| / 2) * |(n : ℝ)| ≤
        1 + (|rapidityStep κ L| / 2) ^ 2 - |(n : ℝ)| := by nlinarith
  calc
    Real.exp (-(n : ℝ) ^ 2) * ‖hatSpinor m₀ κ (rapidityLattice βtilde κ L n) x t c‖
        ≤ Real.exp (-(n : ℝ) ^ 2) *
            (Real.exp (κ * t / 2) *
              Real.exp (|βtilde - κ * x| / 2 + (|rapidityStep κ L| / 2) * |(n : ℝ)|)) :=
      mul_le_mul_of_nonneg_left hnorm_hat (Real.exp_pos _).le
    _ = Real.exp (κ * t / 2 +
          (|βtilde - κ * x| / 2 + (-(n : ℝ) ^ 2 + (|rapidityStep κ L| / 2) * |(n : ℝ)|))) := by
      rw [mul_comm (Real.exp (-(n : ℝ) ^ 2)), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    _ ≤ Real.exp (κ * t / 2 +
          (|βtilde - κ * x| / 2 + (1 + (|rapidityStep κ L| / 2) ^ 2 - |(n : ℝ)|))) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (κ * t / 2) *
          Real.exp (|βtilde - κ * x| / 2 + 1 + (|rapidityStep κ L| / 2) ^ 2) *
          Real.exp (-|(n : ℝ)|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ### RG Trajectory and Hoare--Levine--Tseytlin Lax Factorization -/

private lemma eq_mul_exp_of_deriv_eq {f : ℝ → ℝ} (c t₀ : ℝ) (hf : Differentiable ℝ f)
    (hode : ∀ t, deriv f t = c * f t) (t : ℝ) :
    f t = f t₀ * Real.exp (c * (t - t₀)) := by
  let g : ℝ → ℝ := fun u ↦ f u * Real.exp (-(c * (u - t₀)))
  have hg_diff : Differentiable ℝ g := fun u ↦
    (hf u).mul (((differentiableAt_id.sub_const t₀).const_mul c).neg.exp)
  have hg_deriv : ∀ u, deriv g u = 0 := by
    intro u
    have harg : HasDerivAt (fun v ↦ -(c * (v - t₀))) (-c) u := by
      simpa using (((hasDerivAt_id u).sub_const t₀).const_mul c).fun_neg
    have hprod : HasDerivAt g
        (deriv f u * Real.exp (-(c * (u - t₀))) +
          f u * (Real.exp (-(c * (u - t₀))) * -c)) u :=
      (hf u).hasDerivAt.mul harg.exp
    rw [hprod.deriv, hode u]
    ring
  have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv t t₀
  simp only [g, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at hconst
  have hmul := congrArg (· * Real.exp (c * (t - t₀))) hconst
  simpa [mul_assoc, ← Real.exp_add] using hmul

/-- Renormalization-group trajectory $h(\ell) = h_0 e^{y_m (\ell - \ell_*)}$ along the
sine-Gordon mass direction with exponent $y_m = 2 - \Delta$. -/
noncomputable def rgCoupling (h₀ βSG ℓ₀ ℓ : ℝ) : ℝ :=
  h₀ * Real.exp (massRGExp βSG * (ℓ - ℓ₀))

theorem rgCoupling_def (h₀ βSG ℓ₀ ℓ : ℝ) :
    rgCoupling h₀ βSG ℓ₀ ℓ = h₀ * Real.exp (massRGExp βSG * (ℓ - ℓ₀)) := by rfl

@[simp]
theorem rgCoupling_at_ref (h₀ βSG ℓ₀ : ℝ) :
    rgCoupling h₀ βSG ℓ₀ ℓ₀ = h₀ := by
  simp [rgCoupling_def]

/-- Differentiability and RG flow ODE $\frac{\mathrm{d}h}{\mathrm{d}\ell} = y_m h$. -/
theorem hasDerivAt_rgCoupling (h₀ βSG ℓ₀ ℓ : ℝ) :
    HasDerivAt (rgCoupling h₀ βSG ℓ₀) (massRGExp βSG * rgCoupling h₀ βSG ℓ₀ ℓ) ℓ := by
  have harg : HasDerivAt (fun u ↦ massRGExp βSG * (u - ℓ₀)) (massRGExp βSG) ℓ := by
    simpa using ((hasDerivAt_id ℓ).sub_const ℓ₀).const_mul (massRGExp βSG)
  convert harg.exp.const_mul h₀ using 1
  · ext u; exact (rgCoupling_def h₀ βSG ℓ₀ u).symm
  · rw [rgCoupling_def]; ring

/-- Derivative form of the RG flow equation $\frac{\mathrm{d}h}{\mathrm{d}\ell} = y_m h$. -/
theorem deriv_rgCoupling (h₀ βSG ℓ₀ ℓ : ℝ) :
    deriv (rgCoupling h₀ βSG ℓ₀) ℓ = massRGExp βSG * rgCoupling h₀ βSG ℓ₀ ℓ :=
  (hasDerivAt_rgCoupling h₀ βSG ℓ₀ ℓ).deriv

/-- Uniqueness of the RG trajectory solving $h'(\ell) = y_m h(\ell)$. -/
theorem eq_rgCoupling_of_deriv_eq {h : ℝ → ℝ} (βSG ℓ₀ : ℝ) (hh : Differentiable ℝ h)
    (hode : ∀ ℓ, deriv h ℓ = massRGExp βSG * h ℓ) (ℓ : ℝ) :
    h ℓ = rgCoupling (h ℓ₀) βSG ℓ₀ ℓ := by
  rw [rgCoupling_def]
  exact eq_mul_exp_of_deriv_eq (massRGExp βSG) ℓ₀ hh hode ℓ

/-- Matching between the sine-Gordon RG flow and the exponential mass protocol under
$\ell - \ell_* = (\kappa / y_m)(t - t_*)$ and $h_0 = \mathcal{C}_{\mathrm{UV}} m_b(t_*)$. -/
theorem rgCoupling_eq_expMass_reparam {βSG : ℝ} (hy : massRGExp βSG ≠ 0)
    (h₀ CUV m₀ κ ℓ₀ t₀ ℓ t : ℝ)
    (hℓ : ℓ - ℓ₀ = (κ / massRGExp βSG) * (t - t₀))
    (hh₀ : h₀ = CUV * expMass m₀ κ t₀) :
    rgCoupling h₀ βSG ℓ₀ ℓ = CUV * expMass m₀ κ t := by
  rw [rgCoupling_def, hh₀, expMass_def, expMass_def, hℓ]
  rw [show massRGExp βSG * ((κ / massRGExp βSG) * (t - t₀)) = κ * (t - t₀) by field_simp [hy]]
  rw [mul_assoc CUV, mul_assoc m₀, ← Real.exp_add]
  congr 2; ring

/-- Functional reparameterization form of `rgCoupling_eq_expMass_reparam`. -/
theorem rgCoupling_reparam_fun {βSG : ℝ} (hy : massRGExp βSG ≠ 0)
    (CUV m₀ κ ℓ₀ t₀ t : ℝ) :
    rgCoupling (CUV * expMass m₀ κ t₀) βSG ℓ₀ (ℓ₀ + (κ / massRGExp βSG) * (t - t₀)) =
      CUV * expMass m₀ κ t :=
  rgCoupling_eq_expMass_reparam hy _ CUV m₀ κ ℓ₀ t₀ _ t (by ring) rfl

/-- Hoare--Levine--Tseytlin one-loop exponent $\beta_{\mathrm{H}} = -2 + g_{\mathrm{H}}^2$. -/
def hltBeta (gH : ℝ) : ℝ := -2 + gH ^ 2

theorem hltBeta_def (gH : ℝ) : hltBeta gH = -2 + gH ^ 2 := by rfl

/-- Hoare--Levine--Tseytlin null coordinate $\xi^+ = (\tau + \sigma) / 2$. -/
noncomputable def hltXiPlus (τ σ : ℝ) : ℝ := (τ + σ) / 2

theorem hltXiPlus_def (τ σ : ℝ) : hltXiPlus τ σ = (τ + σ) / 2 := by rfl

/-- Hoare--Levine--Tseytlin null coordinate $\xi^- = (\tau - \sigma) / 2$. -/
noncomputable def hltXiMinus (τ σ : ℝ) : ℝ := (τ - σ) / 2

theorem hltXiMinus_def (τ σ : ℝ) : hltXiMinus τ σ = (τ - σ) / 2 := by rfl

@[simp]
theorem hltXiPlus_add_hltXiMinus (τ σ : ℝ) : hltXiPlus τ σ + hltXiMinus τ σ = τ := by
  rw [hltXiPlus_def, hltXiMinus_def]; ring

/-- Hoare--Levine--Tseytlin exponential mass-squared profile
$m_{\mathrm{SG}}^2(\tau) = m_{\mathrm{SG},0}^2 e^{\beta_{\mathrm{H}}\tau}$. -/
noncomputable def hltMassSq (mSG0 βH τ : ℝ) : ℝ :=
  mSG0 ^ 2 * Real.exp (βH * τ)

theorem hltMassSq_def (mSG0 βH τ : ℝ) :
    hltMassSq mSG0 βH τ = mSG0 ^ 2 * Real.exp (βH * τ) := by rfl

/-- Null-coordinate factor $v(\xi) = m_{\mathrm{SG},0} e^{\beta_{\mathrm{H}}\xi}$. -/
noncomputable def hltFactor (mSG0 βH ξ : ℝ) : ℝ :=
  mSG0 * Real.exp (βH * ξ)

theorem hltFactor_def (mSG0 βH ξ : ℝ) : hltFactor mSG0 βH ξ = mSG0 * Real.exp (βH * ξ) := by rfl

/-- Null-coordinate factorization of the homogeneous
Hoare--Levine--Tseytlin exponential profile $m_{\mathrm{SG}}^2(\tau) = v_+(\xi^+) v_-(\xi^-)$. -/
theorem hltMassSq_factorization (mSG0 βH τ σ : ℝ) :
    hltMassSq mSG0 βH τ =
      hltFactor mSG0 βH (hltXiPlus τ σ) * hltFactor mSG0 βH (hltXiMinus τ σ) := by
  rw [hltMassSq_def, hltFactor_def, hltFactor_def, hltXiPlus_def, hltXiMinus_def,
    mul_mul_mul_comm, ← Real.exp_add, ← sq]
  congr 2; ring

/-- Converse to `hltMassSq_factorization`: any differentiable strictly positive homogeneous
profile $m_{\mathrm{SG}}^2(\tau)$ that factors across $\xi^\pm = (\tau \pm \sigma) / 2$ has
exponential form $m_{\mathrm{SG},0}^2 e^{\beta_{\mathrm{H}} \tau}$ with
$m_{\mathrm{SG},0} > 0$. -/
theorem hltMassSq_of_factorization {mSq : ℝ → ℝ} (hmSq : Differentiable ℝ mSq)
    (hmSq_pos : ∀ τ, 0 < mSq τ)
    (hfact : ∃ vPlus vMinus : ℝ → ℝ,
      ∀ τ σ, mSq τ = vPlus (hltXiPlus τ σ) * vMinus (hltXiMinus τ σ)) :
    ∃ mSG0 βH : ℝ, 0 < mSG0 ∧ ∀ τ, mSq τ = hltMassSq mSG0 βH τ := by
  obtain ⟨vPlus, vMinus, hv⟩ := hfact
  have hv0 : mSq 0 = vPlus 0 * vMinus 0 := by
    simpa [hltXiPlus_def, hltXiMinus_def] using hv 0 0
  have hvPlus0 : vPlus 0 ≠ 0 := fun h0 ↦
    (hmSq_pos 0).ne' (by simpa [h0] using hv0)
  have hvMinus0 : vMinus 0 ≠ 0 := fun h0 ↦
    (hmSq_pos 0).ne' (by simpa [h0] using hv0)
  have hvPlus_eq : ∀ a, vPlus a = mSq a / vMinus 0 := fun a ↦
    (eq_div_iff hvMinus0).mpr (by
      simpa [hltXiPlus_def, hltXiMinus_def] using (hv a a).symm)
  have hvMinus_eq : ∀ b, vMinus b = mSq b / vPlus 0 := fun b ↦
    (eq_div_iff hvPlus0).mpr (by
      have h := hv b (-b)
      simp only [hltXiPlus_def, hltXiMinus_def, add_neg_cancel, zero_div,
        sub_neg_eq_add] at h
      rw [show (b + b) / 2 = b by ring] at h
      rw [h, mul_comm])
  have hcauchy : ∀ a b : ℝ, mSq (a + b) * mSq 0 = mSq a * mSq b := by
    intro a b
    have h := hv (a + b) (a - b)
    have hp : hltXiPlus (a + b) (a - b) = a := by rw [hltXiPlus_def]; ring
    have hm : hltXiMinus (a + b) (a - b) = b := by rw [hltXiMinus_def]; ring
    rw [hp, hm, hvPlus_eq a, hvMinus_eq b] at h
    rw [h, hv0]; field_simp [hvPlus0, hvMinus0]
  let βH : ℝ := deriv mSq 0 / mSq 0
  have hode : ∀ τ, deriv mSq τ = βH * mSq τ := by
    intro τ
    have hL : HasDerivAt (fun a ↦ mSq (a + τ) * mSq 0) (deriv mSq τ * mSq 0) 0 := by
      have hcomp : HasDerivAt (fun a ↦ mSq (a + τ)) (deriv mSq τ) 0 := by
        have h := (hmSq (0 + τ)).hasDerivAt.scomp 0 ((hasDerivAt_id 0).add_const τ)
        rw [zero_add, one_smul] at h
        exact h
      exact hcomp.mul_const (mSq 0)
    have hR : HasDerivAt (fun a ↦ mSq a * mSq τ) (deriv mSq 0 * mSq τ) 0 :=
      (hmSq 0).hasDerivAt.mul_const (mSq τ)
    rw [funext fun a ↦ hcauchy a τ] at hL
    exact (eq_div_iff (hmSq_pos 0).ne').mpr (hL.unique hR) |>.trans (by dsimp only [βH]; ring)
  refine ⟨Real.sqrt (mSq 0), βH, Real.sqrt_pos.mpr (hmSq_pos 0), fun τ ↦ ?_⟩
  rw [hltMassSq_def, Real.sq_sqrt (hmSq_pos 0).le]
  simpa using eq_mul_exp_of_deriv_eq βH 0 hmSq hode τ

end Papers.arxiv_2610_29998
