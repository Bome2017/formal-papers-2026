module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson M. Silva, "Finite
   Rodriguez-Villegas Approximants to the Riemann $ξ$-Function", arXiv:2609.25564 (v1),
   https://arxiv.org/abs/2609.25564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.RiemannXi.MellinTheta
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Definitions for *Finite Rodríguez-Villegas Approximants to the Riemann $\xi$-Function*

This module defines the analytic, polynomial, and fermionic Fock-space objects studied in
Alisson M. Silva, *Finite Rodríguez-Villegas Approximants to the Riemann $\xi$-Function*
(`arXiv:2609.25564v1`), under standard Lean axioms:

1. **Theta--logistic profile (`§2`)**:
   - `thetaLogKernel`: the positive even logarithmic Riemann theta kernel
     $\Phi(u) = e^{u/2} \Phi_{\mathrm{Mellin}}(e^u)$ built from `riemannXiKernel`, normalized by
     $\Xi(t) = \int_{\mathbb{R}} \Phi(u) e^{itu}\,\mathrm{d}u$.
   - `sechKernel` and `sechFourierKernel`: the hyperbolic-secant kernel
     $k(u) = (2\cosh(u/2))^{-1}$ and its Fourier transform $\widehat{k}(t) = \pi / \cosh(\pi t)$.
   - `xiConvolvedWeight`: the convolution $w_\xi = \Phi * k$ via `MeasureTheory.convolution`.
   - `logitCoord`: the inverse logistic coordinate $u(x) = \log(x / (1 - x))$.
   - `thetaLogisticProfileOpen` and `thetaLogisticProfile`: the open-interval profile
     $P_\xi(x) = w_\xi(\log(x / (1 - x))) / \sqrt{x(1 - x)}$ on $(0, 1)$ and its canonical
     neighborhood-limit extension `limUnder (𝓝[Ioo 0 1] x) thetaLogisticProfileOpen` on $[0, 1]$.
   - `stieltjesDensity`, `stieltjesRate`, and `stieltjesProfile`: the Stieltjes representation
     components $\rho(v) = 2\Phi(v)\cosh(v/2)$, $\lambda(v) = 4\sinh^2(v/2)$, and
     $G(p) = \int_0^\infty \rho(v) / (1 + p\lambda(v))\,\mathrm{d}v$.
2. **Finite Rodríguez-Villegas approximants (`§3`)**:
   - `bernsteinProfilePoly`: the Bernstein polynomial $B_E P_\xi \in \mathbb{R}[X]$.
   - `rvNumeratorCoeff`, `rvNumeratorPoly`: the reciprocal numerator coefficients
     $u_{E, j} = (-1)^j \binom{E}{j} P_\xi(j / E)$ and polynomial $U_E(q) \in \mathbb{R}[q]$.
   - `genBinomPoly`: the generalized binomial polynomial $\binom{a - X}{E} \in \mathbb{C}[X]$.
   - `rvGeneratingSeries`: the Hilbert--Poincaré power series
     $U_E(q) / (1 - q)^{E + 1} \in \mathbb{C}\llbracket q \rrbracket$ built with
     `PowerSeries.invOneSubPow`.
   - `finiteRVPoly`, `finiteRVTransform`, and `rvHilbertPoly`: the finite Rodríguez-Villegas
     polynomial, transform $Z_E(s) = \sum_{j=0}^E u_{E, j} \binom{E - j - s}{E}$, and canonical
     eventual Hilbert polynomial `Polynomial.hilbertPoly` of $U_E(q) / (1 - q)^{E + 1}$.
3. **Fermionic Fock-space realization (`§4` and `§5`)**:
   - `FermionFock`: the $E$-mode fermionic Fock space
     $\mathcal{F}_E = \bigwedge^\bullet \mathbb{C}^E$.
   - `fermionFockBasis`: the canonical occupation-set basis of $\mathcal{F}_E$ indexed by
     `Finset (Fin E)` via `Module.Basis.ExteriorAlgebra`.
   - `fermionDiagonalOp`: diagonal operator $f(N)$ acting on the $S$-occupation state by $f(|S|)$.
   - `fermionNumberOp`: the fermion-number operator $N$ on $\mathcal{F}_E$.
   - `fermionParityOp`: the parity operator $(-1)^N$ on $\mathcal{F}_E$.
   - `fermionSupertrace`: the supertrace $\mathrm{Str}_{\mathcal{F}_E}(A) = \mathrm{Tr}((-1)^N A)$.
   - `fermionProfileOp`, `fermionFugacityOp`, `fermionBoltzmannOp`, and `fermionGibbsState`:
     the operators $P_\xi(N / E)$, $q^N$, $e^{u N}$, and grand-canonical Gibbs state
     $\varrho_{E, u} = e^{u N} / (1 + e^u)^E$.
   - `oneModeGibbsOp` and `fermionTensorGibbsOp`: the one-mode state
     $\varrho_x = (1 - x)|0\rangle\langle 0| + x|1\rangle\langle 1|$ on $\mathbb{C}^2$ and its
     $E$-fold tensor power $\varrho_x^{\otimes E}$ on
     $\bigotimes_{i : \mathrm{Fin}\,E} \mathbb{C}^2$, linked to $\mathcal{F}_E$ via the occupation
     isomorphism `fermionTensorEquiv`.
   - `particleHoleInvolution`: the particle--hole involution $C_E : \mathcal{F}_E \simeq_\mathbb{C}
     \mathcal{F}_E$ sending the occupation basis vector of $S$ to that of $S^{\mathrm{c}}$.

## Source correspondence

- `main.tex` (`arXiv:2609.25564v1`):
  - Equations `(eq:rv-generating-function)`--`(eq:xi-definition)` (`§1`, lines 54--101)
  - Equations `(eq:riemann-fourier)`--`(eq:rho-lambda)` (`§2`, lines 115--174)
  - Equations `(eq:bernstein-polynomial)`--`(eq:finite-rv-transform)` (`§3`, lines 219--241)
  - Equations `(eq:supertrace)`--`(eq:gibbs-trace)` and Fock-space operators (`§4`, lines 311--374)
  - Equation `(eq:gibbs-state)` (`§5`, lines 391--395)
-/

public section

namespace Papers.arxiv_2609_25564

open Complex Real Filter MeasureTheory Set Topology Polynomial TensorProduct PiTensorProduct
open scoped BigOperators ContDiff Convolution Topology

/-! ### 1. Theta--logistic profile definitions (`§2`) -/

/-- The positive even logarithmic Riemann theta kernel $\Phi(u) = e^{u / 2} \Phi_{\mathrm{M}}(e^u)$
on $\mathbb{R}$, normalized so that $\Xi(t) = \int_{\mathbb{R}} \Phi(u) e^{i t u}\,\mathrm{d}u$. -/
noncomputable def thetaLogKernel (u : ℝ) : ℝ :=
  Real.exp (u / 2) * riemannXiKernel (Real.exp u)

theorem thetaLogKernel_def :
    thetaLogKernel = fun u : ℝ ↦ Real.exp (u / 2) * riemannXiKernel (Real.exp u) := by
  rfl

@[simp, grind =]
theorem thetaLogKernel_apply (u : ℝ) :
    thetaLogKernel u = Real.exp (u / 2) * riemannXiKernel (Real.exp u) := by
  rfl

/-- The hyperbolic-secant kernel $k(u) = \frac{1}{2\cosh(u / 2)}$ on $\mathbb{R}$. -/
noncomputable def sechKernel (u : ℝ) : ℝ :=
  1 / (2 * Real.cosh (u / 2))

theorem sechKernel_def :
    sechKernel = fun u : ℝ ↦ 1 / (2 * Real.cosh (u / 2)) := by
  rfl

@[simp, grind =]
theorem sechKernel_apply (u : ℝ) :
    sechKernel u = 1 / (2 * Real.cosh (u / 2)) := by
  rfl

/-- The Fourier transform $\widehat{k}(t) = \frac{\pi}{\cosh(\pi t)}$ of `sechKernel`. -/
noncomputable def sechFourierKernel (t : ℝ) : ℝ :=
  Real.pi / Real.cosh (Real.pi * t)

theorem sechFourierKernel_def :
    sechFourierKernel = fun t : ℝ ↦ Real.pi / Real.cosh (Real.pi * t) := by
  rfl

@[simp, grind =]
theorem sechFourierKernel_apply (t : ℝ) :
    sechFourierKernel t = Real.pi / Real.cosh (Real.pi * t) := by
  rfl

/-- The convolved theta--secant weight $w_\xi = \Phi * k$ on $\mathbb{R}$, defined using Mathlib's
additive convolution `MeasureTheory.convolution` with respect to Lebesgue measure. -/
noncomputable def xiConvolvedWeight : ℝ → ℝ :=
  thetaLogKernel ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] sechKernel

theorem xiConvolvedWeight_def :
    xiConvolvedWeight = thetaLogKernel ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] sechKernel := by
  rfl

@[simp, grind =]
theorem xiConvolvedWeight_apply (u : ℝ) :
    xiConvolvedWeight u = ∫ v : ℝ, thetaLogKernel v * sechKernel (u - v) := by
  rfl

/-- The inverse logistic (logit) coordinate $u(x) = \log(x / (1 - x))$. The forward logistic map
$u \mapsto e^u / (1 + e^u)$ is Mathlib's `Real.sigmoid` (`unitInterval.sigmoid`). -/
noncomputable def logitCoord (x : ℝ) : ℝ :=
  Real.log (x / (1 - x))

theorem logitCoord_def :
    logitCoord = fun x : ℝ ↦ Real.log (x / (1 - x)) := by
  rfl

@[simp, grind =]
theorem logitCoord_apply (x : ℝ) :
    logitCoord x = Real.log (x / (1 - x)) := by
  rfl

/-- The raw theta--logistic profile formula on $(0, 1)$:
$$P_{\xi,\mathrm{open}}(x) = \frac{w_\xi(\log(x / (1 - x)))}{\sqrt{x(1 - x)}}.$$ -/
noncomputable def thetaLogisticProfileOpen (x : ℝ) : ℝ :=
  xiConvolvedWeight (logitCoord x) / Real.sqrt (x * (1 - x))

theorem thetaLogisticProfileOpen_def :
    thetaLogisticProfileOpen =
      fun x : ℝ ↦ xiConvolvedWeight (logitCoord x) / Real.sqrt (x * (1 - x)) := by
  rfl

@[simp, grind =]
theorem thetaLogisticProfileOpen_apply (x : ℝ) :
    thetaLogisticProfileOpen x = xiConvolvedWeight (logitCoord x) / Real.sqrt (x * (1 - x)) := by
  rfl

/-- The theta--logistic profile $P_\xi : \mathbb{R} \to \mathbb{R}$ extended from $(0, 1)$ to
$[0, 1]$ by topological limit along `𝓝[Ioo 0 1] x` (`limUnder`). On $(0, 1)$ this agrees with
`thetaLogisticProfileOpen`, and at the endpoints $0$ and $1$ it captures the unique continuous
extension without baking in the target integral representation. -/
noncomputable def thetaLogisticProfile (x : ℝ) : ℝ :=
  limUnder (𝓝[Ioo (0 : ℝ) 1] x) thetaLogisticProfileOpen

theorem thetaLogisticProfile_def :
    thetaLogisticProfile =
      fun x : ℝ ↦ limUnder (𝓝[Ioo (0 : ℝ) 1] x) thetaLogisticProfileOpen := by
  rfl

theorem thetaLogisticProfile_apply (x : ℝ) :
    thetaLogisticProfile x = limUnder (𝓝[Ioo (0 : ℝ) 1] x) thetaLogisticProfileOpen := by
  rfl

/-- The Stieltjes weight density $\rho(v) = 2\Phi(v)\cosh(v / 2)$ on $[0, \infty)$. -/
noncomputable def stieltjesDensity (v : ℝ) : ℝ :=
  2 * thetaLogKernel v * Real.cosh (v / 2)

theorem stieltjesDensity_def :
    stieltjesDensity = fun v : ℝ ↦ 2 * thetaLogKernel v * Real.cosh (v / 2) := by
  rfl

@[simp, grind =]
theorem stieltjesDensity_apply (v : ℝ) :
    stieltjesDensity v = 2 * thetaLogKernel v * Real.cosh (v / 2) := by
  rfl

/-- The Stieltjes spectral rate $\lambda(v) = 4\sinh^2(v / 2)$ on $[0, \infty)$. -/
noncomputable def stieltjesRate (v : ℝ) : ℝ :=
  4 * Real.sinh (v / 2) ^ 2

theorem stieltjesRate_def :
    stieltjesRate = fun v : ℝ ↦ 4 * Real.sinh (v / 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem stieltjesRate_apply (v : ℝ) :
    stieltjesRate v = 4 * Real.sinh (v / 2) ^ 2 := by
  rfl

/-- The Stieltjes profile $G(p) = \int_0^\infty \frac{\rho(v)}{1 + p \lambda(v)}\,\mathrm{d}v$
for $p \in [0, \infty)$. -/
noncomputable def stieltjesProfile (p : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), stieltjesDensity v / (1 + p * stieltjesRate v)

theorem stieltjesProfile_def :
    stieltjesProfile =
      fun p : ℝ ↦ ∫ v in Ioi (0 : ℝ), stieltjesDensity v / (1 + p * stieltjesRate v) := by
  rfl

@[simp, grind =]
theorem stieltjesProfile_apply (p : ℝ) :
    stieltjesProfile p = ∫ v in Ioi (0 : ℝ), stieltjesDensity v / (1 + p * stieltjesRate v) := by
  rfl

/-! ### 2. Finite Rodríguez-Villegas approximant definitions (`§3`) -/

/-- The degree-$E$ Bernstein polynomial $B_E P_\xi \in \mathbb{R}[X]$ of the theta--logistic
profile $P_\xi$, defined on Mathlib's `bernsteinPolynomial ℝ E j`:
$$B_E P_\xi(X) = \sum_{j=0}^E P_\xi(j / E) \binom{E}{j} X^j (1 - X)^{E - j}.$$ -/
noncomputable def bernsteinProfilePoly (E : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (E + 1), C (thetaLogisticProfile ((j : ℝ) / (E : ℝ))) *
    bernsteinPolynomial ℝ E j

theorem bernsteinProfilePoly_def (E : ℕ) :
    bernsteinProfilePoly E =
      ∑ j ∈ Finset.range (E + 1), C (thetaLogisticProfile ((j : ℝ) / (E : ℝ))) *
        bernsteinPolynomial ℝ E j := by
  rfl

/-- The $j$-th coefficient $u_{E, j} = (-1)^j \binom{E}{j} P_\xi(j / E)$ of the finite
Rodríguez-Villegas numerator $U_E(q)$. -/
noncomputable def rvNumeratorCoeff (E j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (E.choose j : ℝ) * thetaLogisticProfile ((j : ℝ) / (E : ℝ))

theorem rvNumeratorCoeff_def (E j : ℕ) :
    rvNumeratorCoeff E j =
      (-1 : ℝ) ^ j * (E.choose j : ℝ) * thetaLogisticProfile ((j : ℝ) / (E : ℝ)) := by
  rfl

@[simp, grind =]
theorem rvNumeratorCoeff_apply (E j : ℕ) :
    rvNumeratorCoeff E j =
      (-1 : ℝ) ^ j * (E.choose j : ℝ) * thetaLogisticProfile ((j : ℝ) / (E : ℝ)) := by
  rfl

/-- The finite Rodríguez-Villegas numerator polynomial
$U_E(q) = \sum_{j=0}^E u_{E, j} q^j \in \mathbb{R}[q]$. -/
noncomputable def rvNumeratorPoly (E : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (E + 1), C (rvNumeratorCoeff E j) * X ^ j

theorem rvNumeratorPoly_def (E : ℕ) :
    rvNumeratorPoly E = ∑ j ∈ Finset.range (E + 1), C (rvNumeratorCoeff E j) * X ^ j := by
  rfl

/-- The generalized binomial coefficient $\binom{a - X}{E} \in \mathbb{C}[X]$ as a polynomial in
the variable $X$, built from Mathlib's descending Pochhammer polynomial `descPochhammer ℂ E`:
$$\binom{a - X}{E} = \frac{1}{E!} \prod_{k=0}^{E-1} (a - X - k).$$ -/
noncomputable def genBinomPoly (a : ℂ) (E : ℕ) : ℂ[X] :=
  C ((E.factorial : ℂ)⁻¹) * (descPochhammer ℂ E).comp (C a - X)

theorem genBinomPoly_def (a : ℂ) (E : ℕ) :
    genBinomPoly a E = C ((E.factorial : ℂ)⁻¹) * (descPochhammer ℂ E).comp (C a - X) := by
  rfl

/-- The finite Rodríguez-Villegas transform as a polynomial in $\mathbb{C}[X]$:
$$Z_E(X) = \sum_{j=0}^E u_{E, j} \binom{E - j - X}{E}.$$ -/
noncomputable def finiteRVPoly (E : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (E + 1), C (rvNumeratorCoeff E j : ℂ) *
    genBinomPoly ((E : ℂ) - (j : ℂ)) E

theorem finiteRVPoly_def (E : ℕ) :
    finiteRVPoly E =
      ∑ j ∈ Finset.range (E + 1), C (rvNumeratorCoeff E j : ℂ) *
        genBinomPoly ((E : ℂ) - (j : ℂ)) E := by
  rfl

/-- Evaluation of the finite Rodríguez-Villegas transform $Z_E(s)$ for $s \in \mathbb{C}$:
$$Z_E(s) = \sum_{j=0}^E u_{E, j} \binom{E - j - s}{E}.$$ -/
noncomputable def finiteRVTransform (E : ℕ) (s : ℂ) : ℂ :=
  (finiteRVPoly E).eval s

theorem finiteRVTransform_def (E : ℕ) :
    finiteRVTransform E = fun s : ℂ ↦ (finiteRVPoly E).eval s := by
  rfl

@[simp, grind =]
theorem finiteRVTransform_apply (E : ℕ) (s : ℂ) :
    finiteRVTransform E s = (finiteRVPoly E).eval s := by
  rfl

/-- The Hilbert--Poincaré formal power series
$$\frac{U_E(q)}{(1 - q)^{E + 1}}
  = \sum_{n \ge 0} h_{E, n} q^n \in \mathbb{C}\llbracket q\rrbracket$$
associated with the numerator $U_E(q)$, built using Mathlib's `PowerSeries.invOneSubPow`. -/
noncomputable def rvGeneratingSeries (E : ℕ) : PowerSeries ℂ :=
  (((rvNumeratorPoly E).map (Complex.ofRealHom : ℝ →+* ℂ) : ℂ[X]) : PowerSeries ℂ) *
    (PowerSeries.invOneSubPow ℂ (E + 1) : PowerSeries ℂ)

theorem rvGeneratingSeries_def (E : ℕ) :
    rvGeneratingSeries E =
      (((rvNumeratorPoly E).map (Complex.ofRealHom : ℝ →+* ℂ) : ℂ[X]) : PowerSeries ℂ) *
        (PowerSeries.invOneSubPow ℂ (E + 1) : PowerSeries ℂ) := by
  rfl

/-- The eventual Hilbert polynomial $H_E \in \mathbb{C}[X]$ of the rational generating series
$U_E(q) / (1 - q)^{E + 1}$, defined directly via Mathlib's canonical `Polynomial.hilbertPoly`. -/
noncomputable def rvHilbertPoly (E : ℕ) : ℂ[X] :=
  ((rvNumeratorPoly E).map (Complex.ofRealHom : ℝ →+* ℂ)).hilbertPoly (E + 1)

theorem rvHilbertPoly_def (E : ℕ) :
    rvHilbertPoly E =
      ((rvNumeratorPoly E).map (Complex.ofRealHom : ℝ →+* ℂ)).hilbertPoly (E + 1) := by
  rfl

/-! ### 3. Fermionic Fock-space definitions (`§4` and `§5`) -/

/-- The $E$-mode fermionic Fock space $\mathcal{F}_E = \bigwedge^\bullet \mathbb{C}^E$, realized
directly as Mathlib's `ExteriorAlgebra ℂ (Fin E → ℂ)`. -/
abbrev FermionFock (E : ℕ) : Type :=
  ExteriorAlgebra ℂ (Fin E → ℂ)

/-- The canonical occupation-number basis of $\mathcal{F}_E = \bigwedge^\bullet \mathbb{C}^E$
indexed by subsets $S \subseteq \{0, \dots, E - 1\}$ (`Finset (Fin E)`), constructed via
`Module.Basis.ExteriorAlgebra` from the standard basis `Pi.basisFun ℂ (Fin E)` of $\mathbb{C}^E$. -/
noncomputable def fermionFockBasis (E : ℕ) :
    Module.Basis (Finset (Fin E)) ℂ (FermionFock E) :=
  (Pi.basisFun ℂ (Fin E)).ExteriorAlgebra

theorem fermionFockBasis_def (E : ℕ) :
    fermionFockBasis E = (Pi.basisFun ℂ (Fin E)).ExteriorAlgebra := by
  rfl

/-- Functional calculus $f(N)$ of the fermion-number operator on $\mathcal{F}_E$: the unique
$\mathbb{C}$-linear endomorphism scaling each occupation basis vector $e_S$ ($S \subseteq
\{0, \dots, E - 1\}$) by $f(|S|)$. -/
noncomputable def fermionDiagonalOp (E : ℕ) (f : ℕ → ℂ) :
    FermionFock E →ₗ[ℂ] FermionFock E :=
  (fermionFockBasis E).constr ℂ fun S : Finset (Fin E) ↦ f S.card • fermionFockBasis E S

theorem fermionDiagonalOp_def (E : ℕ) (f : ℕ → ℂ) :
    fermionDiagonalOp E f =
      (fermionFockBasis E).constr ℂ fun S : Finset (Fin E) ↦ f S.card • fermionFockBasis E S := by
  rfl

@[simp, grind =]
theorem fermionDiagonalOp_basis (E : ℕ) (f : ℕ → ℂ) (S : Finset (Fin E)) :
    fermionDiagonalOp E f (fermionFockBasis E S) = f S.card • fermionFockBasis E S := by
  simp [fermionDiagonalOp_def]

/-- The fermion-number (total occupation) operator $N : \mathcal{F}_E \to \mathcal{F}_E$, acting on
the $j$-particle sector $\bigwedge^j \mathbb{C}^E$ as multiplication by $j$. -/
noncomputable def fermionNumberOp (E : ℕ) : FermionFock E →ₗ[ℂ] FermionFock E :=
  fermionDiagonalOp E fun j : ℕ ↦ (j : ℂ)

theorem fermionNumberOp_def (E : ℕ) :
    fermionNumberOp E = fermionDiagonalOp E fun j : ℕ ↦ (j : ℂ) := by
  rfl

/-- The fermion parity operator $(-1)^N : \mathcal{F}_E \to \mathcal{F}_E$, acting on the
$j$-particle sector $\bigwedge^j \mathbb{C}^E$ by $(-1)^j$. -/
noncomputable def fermionParityOp (E : ℕ) : FermionFock E →ₗ[ℂ] FermionFock E :=
  fermionDiagonalOp E fun j : ℕ ↦ (-1 : ℂ) ^ j

theorem fermionParityOp_def (E : ℕ) :
    fermionParityOp E = fermionDiagonalOp E fun j : ℕ ↦ (-1 : ℂ) ^ j := by
  rfl

/-- The fermionic supertrace $\mathrm{Str}_{\mathcal{F}_E}(A) = \mathrm{Tr}((-1)^N A)$ on
$\mathcal{F}_E$, defined as a $\mathbb{C}$-linear functional on endomorphisms of $\mathcal{F}_E$. -/
noncomputable def fermionSupertrace (E : ℕ) :
    (FermionFock E →ₗ[ℂ] FermionFock E) →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ (FermionFock E)).comp (LinearMap.mulLeft ℂ (fermionParityOp E))

theorem fermionSupertrace_def (E : ℕ) :
    fermionSupertrace E =
      (LinearMap.trace ℂ (FermionFock E)).comp (LinearMap.mulLeft ℂ (fermionParityOp E)) := by
  rfl

@[simp, grind =]
theorem fermionSupertrace_apply (E : ℕ) (A : FermionFock E →ₗ[ℂ] FermionFock E) :
    fermionSupertrace E A = LinearMap.trace ℂ (FermionFock E) (fermionParityOp E ∘ₗ A) := by
  rfl

/-- The observable $P_\xi(N / E)$ on the fermionic Fock space $\mathcal{F}_E$. -/
noncomputable def fermionProfileOp (E : ℕ) : FermionFock E →ₗ[ℂ] FermionFock E :=
  fermionDiagonalOp E fun j : ℕ ↦ (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ)

theorem fermionProfileOp_def (E : ℕ) :
    fermionProfileOp E =
      fermionDiagonalOp E fun j : ℕ ↦ (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) := by
  rfl

/-- The fugacity operator $q^N$ on $\mathcal{F}_E$ for $q \in \mathbb{C}$. -/
noncomputable def fermionFugacityOp (E : ℕ) (q : ℂ) : FermionFock E →ₗ[ℂ] FermionFock E :=
  fermionDiagonalOp E fun j : ℕ ↦ q ^ j

theorem fermionFugacityOp_def (E : ℕ) (q : ℂ) :
    fermionFugacityOp E q = fermionDiagonalOp E fun j : ℕ ↦ q ^ j := by
  rfl

/-- The unnormalized grand-canonical Boltzmann operator $e^{u N}$ on $\mathcal{F}_E$ for
chemical potential $u \in \mathbb{R}$. -/
noncomputable def fermionBoltzmannOp (E : ℕ) (u : ℝ) : FermionFock E →ₗ[ℂ] FermionFock E :=
  fermionDiagonalOp E fun j : ℕ ↦ (Real.exp (u * (j : ℝ)) : ℂ)

theorem fermionBoltzmannOp_def (E : ℕ) (u : ℝ) :
    fermionBoltzmannOp E u = fermionDiagonalOp E fun j : ℕ ↦ (Real.exp (u * (j : ℝ)) : ℂ) := by
  rfl

/-- The grand-canonical Gibbs density operator $\varrho_{E, u} = \frac{e^{u N}}{(1 + e^u)^E}$ on
$\mathcal{F}_E$ for $u \in \mathbb{R}$. -/
noncomputable def fermionGibbsState (E : ℕ) (u : ℝ) : FermionFock E →ₗ[ℂ] FermionFock E :=
  (((1 + Real.exp u) ^ E : ℝ)⁻¹ : ℂ) • fermionBoltzmannOp E u

theorem fermionGibbsState_def (E : ℕ) (u : ℝ) :
    fermionGibbsState E u = (((1 + Real.exp u) ^ E : ℝ)⁻¹ : ℂ) • fermionBoltzmannOp E u := by
  rfl

/-- The one-mode fermionic density operator
$$\varrho_x = (1 - x)\lvert 0\rangle\langle 0\rvert + x\lvert 1\rangle\langle 1\rvert$$
on the two-dimensional one-mode space $\mathrm{Fin}\,2 \to \mathbb{C}$, acting by multiplication
by $1 - x$ on $|0\rangle$ and by $x$ on $|1\rangle$. -/
noncomputable def oneModeGibbsOp (x : ℝ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  (Pi.basisFun ℂ (Fin 2)).constr ℂ fun b : Fin 2 ↦
    if b = 0 then ((1 - x : ℝ) : ℂ) • Pi.basisFun ℂ (Fin 2) 0
    else (x : ℂ) • Pi.basisFun ℂ (Fin 2) 1

theorem oneModeGibbsOp_def (x : ℝ) :
    oneModeGibbsOp x =
      (Pi.basisFun ℂ (Fin 2)).constr ℂ fun b : Fin 2 ↦
        if b = 0 then ((1 - x : ℝ) : ℂ) • Pi.basisFun ℂ (Fin 2) 0
        else (x : ℂ) • Pi.basisFun ℂ (Fin 2) 1 := by
  rfl

/-- The $E$-fold tensor-product space $\bigotimes_{i : \mathrm{Fin}\,E} (\mathrm{Fin}\,2 \to
\mathbb{C})$ of one-mode fermionic spaces. -/
abbrev FermionModeTensor (E : ℕ) : Type :=
  ⨂[ℂ] _ : Fin E, (Fin 2 → ℂ)

/-- The $E$-fold tensor-product density operator $\varrho_x^{\otimes E}$ on
$\bigotimes_{i : \mathrm{Fin}\,E} (\mathrm{Fin}\,2 \to \mathbb{C})$, constructed via
`PiTensorProduct.map`. -/
noncomputable def fermionTensorGibbsOp (E : ℕ) (x : ℝ) :
    FermionModeTensor E →ₗ[ℂ] FermionModeTensor E :=
  PiTensorProduct.map fun _ : Fin E ↦ oneModeGibbsOp x

theorem fermionTensorGibbsOp_def (E : ℕ) (x : ℝ) :
    fermionTensorGibbsOp E x = PiTensorProduct.map fun _ : Fin E ↦ oneModeGibbsOp x := by
  rfl

/-- Equivalence between subsets $S \subseteq \mathrm{Fin}\,E$ and binary occupation configurations
$\mathrm{Fin}\,E \to \mathrm{Fin}\,2$ ($i \mapsto 1$ iff $i \in S$). -/
def occupationConfigEquiv (E : ℕ) : Finset (Fin E) ≃ (Fin E → Fin 2) where
  toFun S i := if i ∈ S then 1 else 0
  invFun cfg := Finset.univ.filter fun i : Fin E ↦ cfg i = 1
  left_inv S := by
    ext i
    simp
  right_inv cfg := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : cfg i = 1
    · simp [h]
    · simp only [h, ite_false]
      omega

@[simp, grind =]
theorem occupationConfigEquiv_apply (E : ℕ) (S : Finset (Fin E)) (i : Fin E) :
    occupationConfigEquiv E S i = if i ∈ S then 1 else 0 := by
  rfl

@[simp, grind =]
theorem occupationConfigEquiv_symm_apply (E : ℕ) (cfg : Fin E → Fin 2) :
    (occupationConfigEquiv E).symm cfg = Finset.univ.filter (fun i : Fin E ↦ cfg i = 1) := by
  rfl

/-- Canonical occupation-basis linear isomorphism identifying $\mathcal{F}_E = \bigwedge^\bullet
\mathbb{C}^E$ with the $E$-fold tensor product $\bigotimes_{i : \mathrm{Fin}\,E} \mathbb{C}^2$ of
one-mode spaces, sending the basis vector $e_S$ to $\bigotimes_i |1_{i \in S}\rangle$. -/
noncomputable def fermionTensorEquiv (E : ℕ) :
    FermionFock E ≃ₗ[ℂ] FermionModeTensor E :=
  (fermionFockBasis E).equiv
    (Basis.piTensorProduct fun _ : Fin E ↦ Pi.basisFun ℂ (Fin 2))
    (occupationConfigEquiv E)

theorem fermionTensorEquiv_def (E : ℕ) :
    fermionTensorEquiv E =
      (fermionFockBasis E).equiv
        (Basis.piTensorProduct fun _ : Fin E ↦ Pi.basisFun ℂ (Fin 2))
        (occupationConfigEquiv E) := by
  rfl

/-- Complement involution on subsets of $\mathrm{Fin}\,E$. -/
def finsetComplPerm (E : ℕ) : Equiv.Perm (Finset (Fin E)) where
  toFun S := Sᶜ
  invFun S := Sᶜ
  left_inv := compl_compl
  right_inv := compl_compl

@[simp, grind =]
theorem finsetComplPerm_apply (E : ℕ) (S : Finset (Fin E)) :
    finsetComplPerm E S = Sᶜ := by
  rfl

@[simp, grind =]
theorem finsetComplPerm_symm (E : ℕ) :
    (finsetComplPerm E).symm = finsetComplPerm E := by
  rfl

/-- The particle--hole involution $C_E : \mathcal{F}_E \simeq_\mathbb{C} \mathcal{F}_E$ sending
each occupation basis vector $e_S$ ($S \subseteq \{0, \dots, E - 1\}$) to the complementary
occupation basis vector $e_{S^{\mathrm{c}}}$. -/
noncomputable def particleHoleInvolution (E : ℕ) :
    FermionFock E ≃ₗ[ℂ] FermionFock E :=
  (fermionFockBasis E).equiv (fermionFockBasis E) (finsetComplPerm E)

theorem particleHoleInvolution_def (E : ℕ) :
    particleHoleInvolution E =
      (fermionFockBasis E).equiv (fermionFockBasis E) (finsetComplPerm E) := by
  rfl

@[simp, grind =]
theorem particleHoleInvolution_basis (E : ℕ) (S : Finset (Fin E)) :
    particleHoleInvolution E (fermionFockBasis E S) = fermionFockBasis E Sᶜ := by
  simp [particleHoleInvolution_def]

end Papers.arxiv_2609_25564
