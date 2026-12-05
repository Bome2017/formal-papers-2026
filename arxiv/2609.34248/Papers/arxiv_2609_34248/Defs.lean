/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "RG Limit Cycles
   in BKT Flows $\equiv$ Periodic Real-Time Dynamics in the Current-Current Perturbed $SU(2)_1$
   WZW Model", arXiv:2609.34248 (v1), https://arxiv.org/abs/2609.34248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Core Definitions for the Perturbed $SU(2)_1$ WZW / $U(1)$ Thirring BKT-Limit-Cycle System

Defines the shared real and complex parameters, beta functions, Pauli matrices, anisotropic
four-fermion interaction matrix, Bethe-ansatz crossing and spectral relations, and weak-coupling
as well as exact cyclic time-dependent couplings used across the formalization of
`arXiv:2609.34248v1`.

## Main declarations

* `Papers.arxiv_2609_34248.bktBetaParallel`, `Papers.arxiv_2609_34248.bktBetaPerp`,
  `Papers.arxiv_2609_34248.rgInvariant`, `Papers.arxiv_2609_34248.IsBKTFlowOn`:
  one-loop BKT beta functions, RG invariant $Q = g_\parallel^2 - g_\perp^2$, and flow predicate.
* `Papers.arxiv_2609_34248.pauliX`, `Papers.arxiv_2609_34248.pauliY`,
  `Papers.arxiv_2609_34248.pauliZ`, `Papers.arxiv_2609_34248.anisoMatrix`,
  `Papers.arxiv_2609_34248.anisoTensor`: Pauli matrices (via `TauCeti.pauli`) and anisotropic
  four-fermion interaction matrix $\mathcal{A}(g_\parallel, g_\perp)$.
* `Papers.arxiv_2609_34248.SatisfiesCrossingRel`,
  `Papers.arxiv_2609_34248.SatisfiesSpectralRel`,
  `Papers.arxiv_2609_34248.arccothReal`, `Papers.arxiv_2609_34248.massGap`:
  exact Bethe-ansatz crossing and spectral parameter relations and dynamically generated mass gap.
* `Papers.arxiv_2609_34248.weakCyclicParallel`, `Papers.arxiv_2609_34248.weakCyclicPerp`,
  `Papers.arxiv_2609_34248.exactPerp`, `Papers.arxiv_2609_34248.exactParallel`:
  weak-coupling ($\pi/|\alpha_I|$-periodic) and exact ($2\pi/|\alpha_I|$-periodic) cyclic
  time-dependent coupling trajectories.

## Source correspondence

Items correspond to equations in `RGcycle.tex` (`arXiv:2609.34248v1`):
* , , , :
  `bktBetaParallel`, `bktBetaPerp`, `rgInvariant`, `IsBKTFlowOn`, `oneLoopPeriod`,
  `allOrdersPeriod`.
* : `pauliX`, `pauliY`, `pauliZ`, `anisoMatrix`, `anisoTensor`.
* , , : `SatisfiesCrossingRel`,
  `SatisfiesSpectralRel`, `massGap`.
* , , ,
  , : `weakCyclicParallel`,
  `weakCyclicPerp`, `weakPhysicalPeriod`, `exactPerp`, `exactParallel`, `exactPhysicalPeriod`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2609_34248

/-! ### 1. BKT RG beta functions, invariant, and periods -/

/-- One-loop longitudinal BKT beta function
$\beta_\parallel(g_\parallel, g_\perp) = -4 g_\perp^2$. -/
noncomputable def bktBetaParallel (_gPar gPerp : ℝ) : ℝ :=
  -4 * gPerp ^ 2

theorem bktBetaParallel_def (gPar gPerp : ℝ) :
    bktBetaParallel gPar gPerp = -4 * gPerp ^ 2 := rfl

@[simp, grind =]
theorem bktBetaParallel_apply (gPar gPerp : ℝ) :
    bktBetaParallel gPar gPerp = -4 * gPerp ^ 2 := rfl

/-- One-loop transverse BKT beta function
$\beta_\perp(g_\parallel, g_\perp) = -4 g_\perp g_\parallel$. -/
noncomputable def bktBetaPerp (gPar gPerp : ℝ) : ℝ :=
  -4 * gPerp * gPar

theorem bktBetaPerp_def (gPar gPerp : ℝ) :
    bktBetaPerp gPar gPerp = -4 * gPerp * gPar := rfl

@[simp, grind =]
theorem bktBetaPerp_apply (gPar gPerp : ℝ) :
    bktBetaPerp gPar gPerp = -4 * gPerp * gPar := rfl

/-- RG invariant $Q(g_\parallel, g_\perp) = g_\parallel^2 - g_\perp^2$. -/
noncomputable def rgInvariant (gPar gPerp : ℝ) : ℝ :=
  gPar ^ 2 - gPerp ^ 2

theorem rgInvariant_def (gPar gPerp : ℝ) :
    rgInvariant gPar gPerp = gPar ^ 2 - gPerp ^ 2 := rfl

@[simp, grind =]
theorem rgInvariant_apply (gPar gPerp : ℝ) :
    rgInvariant gPar gPerp = gPar ^ 2 - gPerp ^ 2 := rfl

/-- Differentiable solution $(g_\parallel, g_\perp)$ of the one-loop BKT RG flow on a set `s`. -/
def IsBKTFlowOn (s : Set ℝ) (gPar gPerp : ℝ → ℝ) : Prop :=
  ∀ ℓ ∈ s, HasDerivAt gPar (bktBetaParallel (gPar ℓ) (gPerp ℓ)) ℓ ∧
    HasDerivAt gPerp (bktBetaPerp (gPar ℓ) (gPerp ℓ)) ℓ

theorem isBKTFlowOn_iff (s : Set ℝ) (gPar gPerp : ℝ → ℝ) :
    IsBKTFlowOn s gPar gPerp ↔
      ∀ ℓ ∈ s, HasDerivAt gPar (-4 * gPerp ℓ ^ 2) ℓ ∧
        HasDerivAt gPerp (-4 * gPerp ℓ * gPar ℓ) ℓ := by
  simp [IsBKTFlowOn]

/-- One-loop RG limit-cycle period $\lambda_{\mathrm{1-loop}} = \pi / h$ for $Q = -h^2/16$. -/
noncomputable def oneLoopPeriod (h : ℝ) : ℝ :=
  Real.pi / h

theorem oneLoopPeriod_def (h : ℝ) : oneLoopPeriod h = Real.pi / h := rfl

@[simp, grind =]
theorem oneLoopPeriod_apply (h : ℝ) : oneLoopPeriod h = Real.pi / h := rfl

/-- All-orders RG limit-cycle period $\lambda_{\mathrm{all-orders}} = 2\pi / h$. -/
noncomputable def allOrdersPeriod (h : ℝ) : ℝ :=
  2 * Real.pi / h

theorem allOrdersPeriod_def (h : ℝ) : allOrdersPeriod h = 2 * Real.pi / h := rfl

@[simp, grind =]
theorem allOrdersPeriod_apply (h : ℝ) : allOrdersPeriod h = 2 * Real.pi / h := rfl

/-! ### 2. Pauli matrices and anisotropic four-fermion interaction -/

/-- First Pauli matrix $\sigma^x$ via `TauCeti.pauli`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Second Pauli matrix $\sigma^y$ via `TauCeti.pauli`. -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Third Pauli matrix $\sigma^z$ via `TauCeti.pauli`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Raising Pauli matrix $\sigma^+ = \sigma^x + i \sigma^y$. -/
noncomputable def pauliPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliX + Complex.I • pauliY

/-- Lowering Pauli matrix $\sigma^- = \sigma^x - i \sigma^y$. -/
noncomputable def pauliMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliX - Complex.I • pauliY

theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := rfl
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := rfl
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := rfl
theorem pauliPlus_def : pauliPlus = pauliX + Complex.I • pauliY := rfl
theorem pauliMinus_def : pauliMinus = pauliX - Complex.I • pauliY := rfl

/-- Anisotropic four-fermion interaction matrix
$\mathcal{A} = g_\perp (\sigma^x \otimes \sigma^x + \sigma^y \otimes \sigma^y)
+ g_\parallel \sigma^z \otimes \sigma^z$. -/
noncomputable def anisoMatrix (gPar gPerp : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  gPerp • (pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY) + gPar • (pauliZ ⊗ₖ pauliZ)

theorem anisoMatrix_def (gPar gPerp : ℂ) :
    anisoMatrix gPar gPerp =
      gPerp • (pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY) + gPar • (pauliZ ⊗ₖ pauliZ) := rfl

/-- Component tensor $\mathcal{A}_{ab,cd} = g_\perp (\sigma^x_{ab}\sigma^x_{cd} +
\sigma^y_{ab}\sigma^y_{cd}) + g_\parallel \sigma^z_{ab}\sigma^z_{cd}$. -/
noncomputable def anisoTensor (gPar gPerp : ℂ) (a b c d : Fin 2) : ℂ :=
  gPerp * (pauliX a b * pauliX c d + pauliY a b * pauliY c d) + gPar * (pauliZ a b * pauliZ c d)

theorem anisoTensor_def (gPar gPerp : ℂ) (a b c d : Fin 2) :
    anisoTensor gPar gPerp a b c d =
      gPerp * (pauliX a b * pauliX c d + pauliY a b * pauliY c d) +
        gPar * (pauliZ a b * pauliZ c d) := rfl

@[simp, grind =]
theorem anisoMatrix_apply (gPar gPerp : ℂ) (a c b d : Fin 2) :
    anisoMatrix gPar gPerp (a, c) (b, d) = anisoTensor gPar gPerp a b c d := by
  simp only [anisoMatrix, anisoTensor, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul]

/-! ### 3. Bethe-ansatz parameter relations, `arccoth`, and mass gap -/

/-- Cleared-denominator crossing relation $\cos u \cos g_\perp = \cos g_\parallel$. -/
def SatisfiesCrossingRel (u gPar gPerp : ℂ) : Prop :=
  Complex.cos u * Complex.cos gPerp = Complex.cos gPar

theorem satisfiesCrossingRel_def (u gPar gPerp : ℂ) :
    SatisfiesCrossingRel u gPar gPerp ↔
      Complex.cos u * Complex.cos gPerp = Complex.cos gPar := Iff.rfl

/-- Cleared-denominator spectral relation
$\sin u \cosh f \cos g_\perp = \sin g_\parallel \sinh f$. -/
def SatisfiesSpectralRel (u f gPar gPerp : ℂ) : Prop :=
  Complex.sin u * Complex.cosh f * Complex.cos gPerp = Complex.sin gPar * Complex.sinh f

theorem satisfiesSpectralRel_def (u f gPar gPerp : ℂ) :
    SatisfiesSpectralRel u f gPar gPerp ↔
      Complex.sin u * Complex.cosh f * Complex.cos gPerp =
        Complex.sin gPar * Complex.sinh f := Iff.rfl

/-- Real inverse hyperbolic cotangent $\mathrm{arccoth}(x) = \frac{1}{2}\ln\frac{x+1}{x-1}$
for $|x| > 1$. -/
noncomputable def arccothReal (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((x + 1) / (x - 1))

theorem arccothReal_def (x : ℝ) :
    arccothReal x = (1 / 2 : ℝ) * Real.log ((x + 1) / (x - 1)) := rfl

/-- Squared argument of $\mathrm{arccoth}$ in the Bethe spectral parameter:
$\sin^2 g_\parallel / (\sin(g_\parallel - g_\perp)\sin(g_\parallel + g_\perp))$. -/
noncomputable def spectralCothSq (gPar gPerp : ℝ) : ℝ :=
  Real.sin gPar ^ 2 / (Real.sin (gPar - gPerp) * Real.sin (gPar + gPerp))

theorem spectralCothSq_def (gPar gPerp : ℝ) :
    spectralCothSq gPar gPerp =
      Real.sin gPar ^ 2 / (Real.sin (gPar - gPerp) * Real.sin (gPar + gPerp)) := rfl

/-- Dynamical mass scale $m = \Lambda \arctan(1 / \sinh(\pi f / (2 u)))$ in the AF regime. -/
noncomputable def massGap (Λ u f : ℝ) : ℝ :=
  Λ * Real.arctan (1 / Real.sinh (Real.pi * f / (2 * u)))

theorem massGap_def (Λ u f : ℝ) :
    massGap Λ u f = Λ * Real.arctan (1 / Real.sinh (Real.pi * f / (2 * u))) := rfl

@[simp, grind =]
theorem massGap_apply (Λ u f : ℝ) :
    massGap Λ u f = Λ * Real.arctan (1 / Real.sinh (Real.pi * f / (2 * u))) := rfl

/-! ### 4. Weak-coupling and exact cyclic real-time coupling trajectories -/

/-- Weak-coupling cyclic longitudinal coupling $g_\parallel^{\mathrm{weak}}(t) =
\frac{h}{4}\cot(\alpha_I t + \beta_I)$. -/
noncomputable def weakCyclicParallel (h αI βI t : ℝ) : ℝ :=
  (h / 4) * (Real.cos (αI * t + βI) / Real.sin (αI * t + βI))

theorem weakCyclicParallel_def (h αI βI t : ℝ) :
    weakCyclicParallel h αI βI t =
      (h / 4) * (Real.cos (αI * t + βI) / Real.sin (αI * t + βI)) := rfl

@[simp, grind =]
theorem weakCyclicParallel_apply (h αI βI t : ℝ) :
    weakCyclicParallel h αI βI t =
      (h / 4) * (Real.cos (αI * t + βI) / Real.sin (αI * t + βI)) := rfl

/-- Weak-coupling cyclic transverse coupling $g_\perp^{\mathrm{weak}}(t) =
\frac{h}{4}|\csc(\alpha_I t + \beta_I)|$. -/
noncomputable def weakCyclicPerp (h αI βI t : ℝ) : ℝ :=
  (h / 4) * |1 / Real.sin (αI * t + βI)|

theorem weakCyclicPerp_def (h αI βI t : ℝ) :
    weakCyclicPerp h αI βI t = (h / 4) * |1 / Real.sin (αI * t + βI)| := rfl

@[simp, grind =]
theorem weakCyclicPerp_apply (h αI βI t : ℝ) :
    weakCyclicPerp h αI βI t = (h / 4) * |1 / Real.sin (αI * t + βI)| := rfl

/-- Weak-coupling temporal period $T_{\mathrm{weak}} = \pi / |\alpha_I|$. -/
noncomputable def weakPhysicalPeriod (αI : ℝ) : ℝ :=
  Real.pi / |αI|

theorem weakPhysicalPeriod_def (αI : ℝ) : weakPhysicalPeriod αI = Real.pi / |αI| := rfl

@[simp, grind =]
theorem weakPhysicalPeriod_apply (αI : ℝ) : weakPhysicalPeriod αI = Real.pi / |αI| := rfl

/-- Exact temporal period $T_{\mathrm{exact}} = 2\pi / |\alpha_I|$. -/
noncomputable def exactPhysicalPeriod (αI : ℝ) : ℝ :=
  2 * Real.pi / |αI|

theorem exactPhysicalPeriod_def (αI : ℝ) : exactPhysicalPeriod αI = 2 * Real.pi / |αI| := rfl

@[simp, grind =]
theorem exactPhysicalPeriod_apply (αI : ℝ) : exactPhysicalPeriod αI = 2 * Real.pi / |αI| := rfl

/-- Cosine argument $\sin\theta / \sqrt{\sinh^2 \bar{u} + \sin^2\theta}$ for $g_\perp(t)$. -/
noncomputable def exactPerpCosArg (uBar θ : ℝ) : ℝ :=
  Real.sin θ / Real.sqrt (Real.sinh uBar ^ 2 + Real.sin θ ^ 2)

theorem exactPerpCosArg_def (uBar θ : ℝ) :
    exactPerpCosArg uBar θ = Real.sin θ / Real.sqrt (Real.sinh uBar ^ 2 + Real.sin θ ^ 2) := rfl

@[simp, grind =]
theorem exactPerpCosArg_apply (uBar θ : ℝ) :
    exactPerpCosArg uBar θ = Real.sin θ / Real.sqrt (Real.sinh uBar ^ 2 + Real.sin θ ^ 2) := rfl

/-- Cosine argument $\cosh\bar{u}\,\sin\theta / \sqrt{\sinh^2\bar{u} + \sin^2\theta}$
for $g_\parallel(t)$. -/
noncomputable def exactParallelCosArg (uBar θ : ℝ) : ℝ :=
  Real.cosh uBar * Real.sin θ / Real.sqrt (Real.sinh uBar ^ 2 + Real.sin θ ^ 2)

theorem exactParallelCosArg_def (uBar θ : ℝ) :
    exactParallelCosArg uBar θ =
      Real.cosh uBar * Real.sin θ / Real.sqrt (Real.sinh uBar ^ 2 + Real.sin θ ^ 2) := rfl

@[simp, grind =]
theorem exactParallelCosArg_apply (uBar θ : ℝ) :
    exactParallelCosArg uBar θ =
      Real.cosh uBar * Real.sin θ / Real.sqrt (Real.sinh uBar ^ 2 + Real.sin θ ^ 2) := rfl

/-- Exact cyclic transverse coupling $g_\perp(t) = \arccos(\mathrm{exactPerpCosArg})$. -/
noncomputable def exactPerp (uBar αI βI t : ℝ) : ℝ :=
  Real.arccos (exactPerpCosArg uBar (αI * t + βI))

theorem exactPerp_def (uBar αI βI t : ℝ) :
    exactPerp uBar αI βI t = Real.arccos (exactPerpCosArg uBar (αI * t + βI)) := rfl

@[simp, grind =]
theorem exactPerp_apply (uBar αI βI t : ℝ) :
    exactPerp uBar αI βI t = Real.arccos (exactPerpCosArg uBar (αI * t + βI)) := rfl

/-- Exact cyclic longitudinal coupling $g_\parallel(t) = \arccos(\mathrm{exactParallelCosArg})$. -/
noncomputable def exactParallel (uBar αI βI t : ℝ) : ℝ :=
  Real.arccos (exactParallelCosArg uBar (αI * t + βI))

theorem exactParallel_def (uBar αI βI t : ℝ) :
    exactParallel uBar αI βI t = Real.arccos (exactParallelCosArg uBar (αI * t + βI)) := rfl

@[simp, grind =]
theorem exactParallel_apply (uBar αI βI t : ℝ) :
    exactParallel uBar αI βI t = Real.arccos (exactParallelCosArg uBar (αI * t + βI)) := rfl

end Papers.arxiv_2609_34248
