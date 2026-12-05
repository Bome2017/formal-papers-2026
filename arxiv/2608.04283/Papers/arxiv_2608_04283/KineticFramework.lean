module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Brown, Jehanzeb Chaudhry, John
   N. Shadid, "A Weighted Upwind Vector Kinetic Lattice Boltzmann Method For Hyperbolic
   Conservation Laws", arXiv:2608.04283 (v1), https://arxiv.org/abs/2608.04283v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Vector Kinetic Lattice Boltzmann Framework and Weighted Upwind Equilibria

Formalization of the vector kinetic lattice Boltzmann (VKLB) equations, discrete moment constraints,
collision--streaming algorithm, and centered, discontinuous upwind, and weighted upwind equilibrium
distribution sets in 1D ($D = 1, Q = 3$) and 2D ($D = 2, Q = 5$).

## Main declarations

* `HasFirstMoment`, `HasSecondMoment`, `IsFluxSplitting`: discrete velocity moment constraints and
  flux vector splitting.
* `IsHyperbolicConservationSol`, `IsSemiDiscreteBGKSol`, `IsSemiDiscreteBGKSol.firstMomentEquation`,
  `IsSemiDiscreteBGKSol.macroscopic_moment_balance`,
  `firstMoment_equilibrium_iff_hyperbolicConservationSol`, `recovers_conservation_of_bgk_limit`,
  `sinusoidal_advection_centeredEq1D_witness`: semi-discrete BGK kinetic system and macroscopic
  recovery of the conservation law via moment substitution and the $\varepsilon \to 0^+$ relaxation
  limit.
* `vklbStep`, `vklbCollide`, `vklbStream`, `vklbStream_vklbCollide_eq_vklbStep`: method of
  characteristics update and collision--streaming decomposition.
* `d1q3Velocities`, `d1q3Offsets`, `centeredEq1D`, `upwindEq1D`, `weightedUpwindEq1D`: 1D ($Q = 3$)
  equilibrium sets, moment preservation, and specializations at $c = 1 / 3$ and $c = 0$.
* `d2q5Velocities`, `centeredEq2D`, `upwindEq2D`, `weightedUpwindEq2D`: 2D ($Q = 5$) equilibrium
  sets, moment preservation, and specializations at $c = 1 / 5$ and $c = 0$.

## Source correspondence

* Section `\label{s:2}` (`Rough_Draft_Weighted_Upwinding.tex`, `arXiv:2608.04283v1`):
  `\eqref{eq: hyperbolic-system}`, `\eqref{eq: discrete-kinetic-equation}`,
  `\eqref{eq: discrete-first-moment}`, `\eqref{eq: kinetic-first-moment}`,
  `\eqref{eq: discrete-second-moment}`, `\eqref{lattice-boltzmann-algorithm}`,
  `\eqref{eq: centered-f1}`--`\eqref{eq: centered-f3}`, `\eqref{eq:flux-splitting-definition}`,
  `\eqref{eq: upwinding-f1}`--`\eqref{eq: upwinding-f3}`.
* Section `\label{s:3}`: `\eqref{eq: adjusted-f1}`--`\eqref{eq: adjusted-f3}`
  (`ss: weighted_upwinding_set`), `\eqref{eq: general_velocity_vectors}`,
  `\eqref{eq: 2d_centered_flux}`, `\eqref{eq: 2d_discontinuous_upwind}`,
  `\eqref{eq: 2d_weighted_upwind}` (`ss: higher_dimensions`),
  `\eqref{eq: collision_operation}`--`\eqref{eq: streaming_operation}` (`s: algorithm_VKLB`).

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Matrix
export PaperLib.Matrix (IsDiagonalizable)
end Matrix

namespace Papers.arxiv_2608_04283

/-! ### Discrete Moments and Flux Splitting -/

section Moments

section FluxSplittingDefs

variable {E : Type*} [Add E]

/-- A flux vector splitting decomposes $F(U) = F^{(+)}(U) + F^{(-)}(U)$. -/
def IsFluxSplitting (F FPos FNeg : E → E) : Prop :=
  ∀ U : E, FPos U + FNeg U = F U

theorem isFluxSplitting_def (F FPos FNeg : E → E) :
    IsFluxSplitting F FPos FNeg ↔ ∀ U : E, FPos U + FNeg U = F U :=
  Iff.rfl

@[simp]
theorem isFluxSplitting_iff (F FPos FNeg : E → E) :
    IsFluxSplitting F FPos FNeg ↔ ∀ U : E, FPos U + FNeg U = F U :=
  Iff.rfl

end FluxSplittingDefs

/-- Centered trivial flux splitting $F^{(+)}(U) = F^{(-)}(U) = \frac{1}{2} F(U)$. -/
theorem isFluxSplitting_half {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) :
    IsFluxSplitting F (fun U ↦ (1 / 2 : ℝ) • F U) (fun U ↦ (1 / 2 : ℝ) • F U) := by
  intro U
  rw [← add_smul]
  norm_num

section FirstMomentDef

variable {E : Type*} [AddCommMonoid E]

/-- First discrete moment condition $\sum_{q=1}^Q f_q^{\mathrm{eq}}(U) = U$. -/
def HasFirstMoment {Q : ℕ} (fEq : E → Fin Q → E) : Prop :=
  ∀ U : E, ∑ q : Fin Q, fEq U q = U

theorem hasFirstMoment_def {Q : ℕ} (fEq : E → Fin Q → E) :
    HasFirstMoment fEq ↔ ∀ U : E, ∑ q : Fin Q, fEq U q = U :=
  Iff.rfl

@[simp]
theorem hasFirstMoment_iff {Q : ℕ} (fEq : E → Fin Q → E) :
    HasFirstMoment fEq ↔ ∀ U : E, ∑ q : Fin Q, fEq U q = U :=
  Iff.rfl

end FirstMomentDef

/-- Second discrete moment condition $\sum_{q=1}^Q v_q^d f_q^{\mathrm{eq}}(U) = F^{(d)}(U)$ for
every coordinate direction $d \in \{1, \dots, D\}$. -/
def HasSecondMoment {D Q : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin Q → Fin D → ℝ) (fEq : E → Fin Q → E) (F : E → Fin D → E) : Prop :=
  ∀ (U : E) (d : Fin D), ∑ q : Fin Q, v q d • fEq U q = F U d

theorem hasSecondMoment_def {D Q : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin Q → Fin D → ℝ) (fEq : E → Fin Q → E) (F : E → Fin D → E) :
    HasSecondMoment v fEq F ↔ ∀ (U : E) (d : Fin D), ∑ q : Fin Q, v q d • fEq U q = F U d :=
  Iff.rfl

@[simp]
theorem hasSecondMoment_iff {D Q : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin Q → Fin D → ℝ) (fEq : E → Fin Q → E) (F : E → Fin D → E) :
    HasSecondMoment v fEq F ↔ ∀ (U : E) (d : Fin D), ∑ q : Fin Q, v q d • fEq U q = F U d :=
  Iff.rfl

end Moments

/-! ### Semi-Discrete BGK Kinetic System and Macroscopic Conservation Law -/

section SemiDiscreteBGK

variable {D Q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Classical solution of the hyperbolic conservation law system
$\partial_t U + \sum_{d=1}^D \partial_{x_d} F^{(d)}(U) = 0$ on $\Omega \times I$ with initial
datum $U(\mathbf{x}, 0) = U_0(\mathbf{x})$. -/
def IsHyperbolicConservationSol (F : E → Fin D → E) (Ω : Set (Fin D → ℝ)) (I : Set ℝ)
    (U₀ : (Fin D → ℝ) → E) (U : (Fin D → ℝ) → ℝ → E) : Prop :=
  (∀ x ∈ Ω, U x 0 = U₀ x) ∧
    ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (U x) t ∧
        (∀ d : Fin D, DifferentiableAt ℝ (fun y ↦ F (U y t) d) x) ∧
        deriv (U x) t + ∑ d : Fin D, fderiv ℝ (fun y ↦ F (U y t) d) x (Pi.single d 1) = 0

theorem isHyperbolicConservationSol_def (F : E → Fin D → E) (Ω : Set (Fin D → ℝ)) (I : Set ℝ)
    (U₀ : (Fin D → ℝ) → E) (U : (Fin D → ℝ) → ℝ → E) :
    IsHyperbolicConservationSol F Ω I U₀ U ↔
      (∀ x ∈ Ω, U x 0 = U₀ x) ∧
        ∀ x ∈ Ω, ∀ t ∈ I,
          DifferentiableAt ℝ (U x) t ∧
            (∀ d : Fin D, DifferentiableAt ℝ (fun y ↦ F (U y t) d) x) ∧
            deriv (U x) t +
              ∑ d : Fin D, fderiv ℝ (fun y ↦ F (U y t) d) x (Pi.single d 1) = 0 :=
  Iff.rfl

/-- Classical solution of the semi-discrete BGK vector kinetic equations
$\partial_t f_q + \sum_{d=1}^D \partial_{x_d}(v_q^d f_q) =
-\varepsilon^{-1}(f_q - f_q^{\mathrm{eq}}(U))$ on $\Omega \times I$ with initial condition
$f_q(\mathbf{x}, 0) = f_q^{\mathrm{eq}}(U(\mathbf{x}, 0))$.
-/
def IsSemiDiscreteBGKSol (v : Fin Q → Fin D → ℝ) (fEq : E → Fin Q → E) (ε : ℝ)
    (Ω : Set (Fin D → ℝ)) (I : Set ℝ) (U : (Fin D → ℝ) → ℝ → E)
    (f : Fin Q → (Fin D → ℝ) → ℝ → E) : Prop :=
  (∀ q : Fin Q, ∀ x ∈ Ω, f q x 0 = fEq (U x 0) q) ∧
    ∀ q : Fin Q, ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (f q x) t ∧
        (∀ d : Fin D, DifferentiableAt ℝ (fun y ↦ v q d • f q y t) x) ∧
        deriv (f q x) t +
            ∑ d : Fin D, fderiv ℝ (fun y ↦ v q d • f q y t) x (Pi.single d 1) =
          -(ε⁻¹) • (f q x t - fEq (U x t) q)

theorem isSemiDiscreteBGKSol_def (v : Fin Q → Fin D → ℝ) (fEq : E → Fin Q → E) (ε : ℝ)
    (Ω : Set (Fin D → ℝ)) (I : Set ℝ) (U : (Fin D → ℝ) → ℝ → E)
    (f : Fin Q → (Fin D → ℝ) → ℝ → E) :
    IsSemiDiscreteBGKSol v fEq ε Ω I U f ↔
      (∀ q : Fin Q, ∀ x ∈ Ω, f q x 0 = fEq (U x 0) q) ∧
        ∀ q : Fin Q, ∀ x ∈ Ω, ∀ t ∈ I,
          DifferentiableAt ℝ (f q x) t ∧
            (∀ d : Fin D, DifferentiableAt ℝ (fun y ↦ v q d • f q y t) x) ∧
            deriv (f q x) t +
                ∑ d : Fin D, fderiv ℝ (fun y ↦ v q d • f q y t) x (Pi.single d 1) =
              -(ε⁻¹) • (f q x t - fEq (U x t) q) :=
  Iff.rfl

private lemma deriv_finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → ℝ → E) (t : ℝ)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) t) :
    deriv (fun τ ↦ ∑ i ∈ s, g i τ) t = ∑ i ∈ s, deriv (g i) t := by
  have hfun : (fun τ ↦ ∑ i ∈ s, g i τ) = ∑ i ∈ s, g i := by
    ext τ; simp
  rw [hfun, deriv_sum hg]

private lemma fderiv_finset_sum_apply {ι : Type*} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (s : Finset ι) (g : ι → G → E) (x : G)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, fderiv ℝ (g i) x := by
  have hfun : (fun y ↦ ∑ i ∈ s, g i y) = ∑ i ∈ s, g i := by
    ext y; simp
  rw [hfun]
  exact (HasFDerivAt.sum fun i hi ↦ (hg i hi).hasFDerivAt).fderiv

/-- Summing the semi-discrete BGK equations over all discrete velocities yields the first moment
equation. -/
theorem IsSemiDiscreteBGKSol.firstMomentEquation
    {v : Fin Q → Fin D → ℝ} {fEq : E → Fin Q → E} {ε : ℝ} {Ω : Set (Fin D → ℝ)} {I : Set ℝ}
    {U : (Fin D → ℝ) → ℝ → E} {f : Fin Q → (Fin D → ℝ) → ℝ → E}
    (hsol : IsSemiDiscreteBGKSol v fEq ε Ω I U f)
    {x : Fin D → ℝ} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ ↦ ∑ q : Fin Q, f q x τ) t +
        ∑ d : Fin D, fderiv ℝ (fun y ↦ ∑ q : Fin Q, v q d • f q y t) x (Pi.single d 1) =
      -(ε⁻¹) • ((∑ q : Fin Q, f q x t) - ∑ q : Fin Q, fEq (U x t) q) := by
  have hdt : ∀ q ∈ (Finset.univ : Finset (Fin Q)), DifferentiableAt ℝ (f q x) t :=
    fun q _ ↦ (hsol.2 q x hx t ht).1
  have hdx : ∀ (d : Fin D), ∀ q ∈ (Finset.univ : Finset (Fin Q)),
      DifferentiableAt ℝ (fun y ↦ v q d • f q y t) x :=
    fun d q _ ↦ (hsol.2 q x hx t ht).2.1 d
  rw [deriv_finset_sum_apply Finset.univ (fun q τ ↦ f q x τ) t hdt]
  simp_rw [fderiv_finset_sum_apply Finset.univ (fun q y ↦ v q _ • f q y t) x (hdx _),
    sum_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
  have hsum : ∑ q : Fin Q, (deriv (f q x) t +
        ∑ d : Fin D, fderiv ℝ (fun y ↦ v q d • f q y t) x (Pi.single d 1)) =
      ∑ q : Fin Q, -(ε⁻¹) • (f q x t - fEq (U x t) q) := by
    refine Finset.sum_congr rfl fun q _ ↦ (hsol.2 q x hx t ht).2.2
  rw [hsum, ← Finset.smul_sum, Finset.sum_sub_distrib]

/-- For any semi-discrete BGK solution on an open domain $\Omega \times I$ satisfying the first
moment relation $\sum_q f_q = U$ and `HasFirstMoment fEq`, the BGK collision term vanishes
identically for every relaxation scale $\varepsilon$, yielding the exact macroscopic moment balance
$\partial_t U + \sum_{d=1}^D \partial_{x_d}\!\left(\sum_{q=1}^Q v_q^d f_q\right) = 0$. -/
theorem IsSemiDiscreteBGKSol.macroscopic_moment_balance
    {v : Fin Q → Fin D → ℝ} {fEq : E → Fin Q → E} {ε : ℝ}
    {Ω : Set (Fin D → ℝ)} {I : Set ℝ} (hI : IsOpen I)
    {U : (Fin D → ℝ) → ℝ → E} {f : Fin Q → (Fin D → ℝ) → ℝ → E}
    (hsol : IsSemiDiscreteBGKSol v fEq ε Ω I U f)
    (hm1 : HasFirstMoment fEq)
    (hU : ∀ x ∈ Ω, ∀ t ∈ I, ∑ q : Fin Q, f q x t = U x t)
    {x : Fin D → ℝ} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ (U x) t ∧
      (∀ d : Fin D, DifferentiableAt ℝ (fun y ↦ ∑ q : Fin Q, v q d • f q y t) x) ∧
      deriv (U x) t +
        ∑ d : Fin D, fderiv ℝ (fun y ↦ ∑ q : Fin Q, v q d • f q y t) x (Pi.single d 1) = 0 := by
  have hmom_t : (fun τ ↦ ∑ q : Fin Q, f q x τ) =ᶠ[nhds t] U x := by
    filter_upwards [hI.mem_nhds ht] with τ hτ
    exact hU x hx τ hτ
  have hdiff_sum_t : DifferentiableAt ℝ (fun τ ↦ ∑ q : Fin Q, f q x τ) t :=
    DifferentiableAt.fun_sum fun q _ ↦ (hsol.2 q x hx t ht).1
  have hdiff_sum_x : ∀ d : Fin D,
      DifferentiableAt ℝ (fun y ↦ ∑ q : Fin Q, v q d • f q y t) x :=
    fun d ↦ DifferentiableAt.fun_sum fun q _ ↦ (hsol.2 q x hx t ht).2.1 d
  refine ⟨hdiff_sum_t.congr_of_eventuallyEq hmom_t.symm, hdiff_sum_x, ?_⟩
  have h1 := hsol.firstMomentEquation hx ht
  have hrhs : (∑ q : Fin Q, f q x t) - ∑ q : Fin Q, fEq (U x t) q = 0 := by
    rw [hU x hx t ht, hm1 (U x t), sub_self]
  rw [hrhs, smul_zero, hmom_t.deriv_eq] at h1
  exact h1

/-- Substituting local equilibrium $f_q = f_q^{\mathrm{eq}}(U)$ into the summed first-moment
equation under `HasFirstMoment fEq` and `HasSecondMoment v fEq F` is equivalent to `U` solving the
macroscopic hyperbolic conservation law `IsHyperbolicConservationSol F Ω I U₀ U`. -/
theorem firstMoment_equilibrium_iff_hyperbolicConservationSol
    {v : Fin Q → Fin D → ℝ} {fEq : E → Fin Q → E} {F : E → Fin D → E}
    {Ω : Set (Fin D → ℝ)} {I : Set ℝ}
    {U₀ : (Fin D → ℝ) → E} {U : (Fin D → ℝ) → ℝ → E}
    (hm1 : HasFirstMoment fEq) (hm2 : HasSecondMoment v fEq F) :
    ((∀ x ∈ Ω, ∑ q : Fin Q, fEq (U x 0) q = U₀ x) ∧
      ∀ x ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (fun τ ↦ ∑ q : Fin Q, fEq (U x τ) q) t ∧
          (∀ d : Fin D, DifferentiableAt ℝ (fun y ↦ ∑ q : Fin Q, v q d • fEq (U y t) q) x) ∧
          deriv (fun τ ↦ ∑ q : Fin Q, fEq (U x τ) q) t +
              ∑ d : Fin D,
                fderiv ℝ (fun y ↦ ∑ q : Fin Q, v q d • fEq (U y t) q) x (Pi.single d 1) =
            0) ↔
      IsHyperbolicConservationSol F Ω I U₀ U := by
  have hm1_fun : ∀ x, (fun τ ↦ ∑ q : Fin Q, fEq (U x τ) q) = U x :=
    fun x ↦ funext fun τ ↦ hm1 (U x τ)
  have hm2_fun : ∀ t d, (fun y ↦ ∑ q : Fin Q, v q d • fEq (U y t) q) = fun y ↦ F (U y t) d :=
    fun t d ↦ funext fun y ↦ hm2 (U y t) d
  simp_rw [isHyperbolicConservationSol_def, hm1_fun, hm2_fun, (hasFirstMoment_iff fEq).mp hm1]

/-- Relaxation limit ($\varepsilon \to 0^+$): if a family of semi-discrete BGK solutions
$(U_\varepsilon, f_\varepsilon)$ on $\Omega \times I$ ($I$ open) satisfies the first moment
constraint for $\varepsilon > 0$ sufficiently small, and its macroscopic time derivatives and
kinetic flux spatial derivatives converge pointwise on $\Omega \times I$ to those of the
equilibrium moments of $U$, then $U$ solves `IsHyperbolicConservationSol F Ω I U₀ U`. -/
theorem recovers_conservation_of_bgk_limit
    {v : Fin Q → Fin D → ℝ} {fEq : E → Fin Q → E} {F : E → Fin D → E}
    {Ω : Set (Fin D → ℝ)} {I : Set ℝ} (hI : IsOpen I)
    {U₀ : (Fin D → ℝ) → E} {U : (Fin D → ℝ) → ℝ → E}
    {Uε : ℝ → (Fin D → ℝ) → ℝ → E} {fε : ℝ → Fin Q → (Fin D → ℝ) → ℝ → E}
    (hm1 : HasFirstMoment fEq) (hm2 : HasSecondMoment v fEq F)
    (hU0 : ∀ x ∈ Ω, U x 0 = U₀ x)
    (hdiff_t : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (U x) t)
    (hdiff_x : ∀ x ∈ Ω, ∀ t ∈ I, ∀ d : Fin D,
      DifferentiableAt ℝ (fun y ↦ ∑ q : Fin Q, v q d • fEq (U y t) q) x)
    (hbgk : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsSemiDiscreteBGKSol v fEq ε Ω I (Uε ε) (fε ε) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, ∑ q : Fin Q, fε ε q x t = Uε ε x t)
    (hlim_t : ∀ x ∈ Ω, ∀ t ∈ I,
      Filter.Tendsto (fun ε ↦ deriv (Uε ε x) t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (deriv (U x) t)))
    (hlim_x : ∀ x ∈ Ω, ∀ t ∈ I, ∀ d : Fin D,
      Filter.Tendsto
        (fun ε ↦ fderiv ℝ (fun y ↦ ∑ q : Fin Q, v q d • fε ε q y t) x (Pi.single d 1))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (fderiv ℝ (fun y ↦ ∑ q : Fin Q, v q d • fEq (U y t) q) x (Pi.single d 1)))) :
    IsHyperbolicConservationSol F Ω I U₀ U := by
  have hm2_fun : ∀ t d, (fun y ↦ ∑ q : Fin Q, v q d • fEq (U y t) q) = fun y ↦ F (U y t) d :=
    fun t d ↦ funext fun y ↦ hm2 (U y t) d
  refine ⟨hU0, fun x hx t ht ↦ ?_⟩
  have hdxF : ∀ d : Fin D, DifferentiableAt ℝ (fun y ↦ F (U y t) d) x := by
    intro d
    simpa only [hm2_fun t d] using hdiff_x x hx t ht d
  refine ⟨hdiff_t x hx t ht, hdxF, ?_⟩
  have hlim_sum :
      Filter.Tendsto
        (fun ε ↦ deriv (Uε ε x) t +
          ∑ d : Fin D, fderiv ℝ (fun y ↦ ∑ q : Fin Q, v q d • fε ε q y t) x (Pi.single d 1))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (deriv (U x) t +
          ∑ d : Fin D, fderiv ℝ (fun y ↦ F (U y t) d) x (Pi.single d 1))) := by
    refine (hlim_t x hx t ht).add (tendsto_finsetSum Finset.univ fun d _ ↦ ?_)
    simpa only [hm2_fun t d] using hlim_x x hx t ht d
  have hev_zero :
      (fun ε ↦ deriv (Uε ε x) t +
        ∑ d : Fin D, fderiv ℝ (fun y ↦ ∑ q : Fin Q, v q d • fε ε q y t) x (Pi.single d 1))
        =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] fun _ ↦ (0 : E) := by
    filter_upwards [hbgk] with ε hε
    exact (hε.1.macroscopic_moment_balance hI hm1 hε.2 hx ht).2.2
  exact tendsto_nhds_unique hlim_sum (tendsto_const_nhds.congr' hev_zero.symm)

end SemiDiscreteBGK

/-! ### Discrete Lattice Boltzmann Step and Collision--Streaming Decomposition -/

section CollisionStreaming

variable {D Q : ℕ}

/-- Single-step method-of-characteristics lattice Boltzmann update:
$f_q(\mathbf{x}, t) = (1 - \omega) f_q(\mathbf{x} - \mathbf{v}_q \Delta t, t - \Delta t) +
\omega f_q^{\mathrm{eq}}(U(\mathbf{x} - \mathbf{v}_q \Delta t, t - \Delta t))$. -/
@[expose]
def vklbStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω Δt : ℝ) (v : Fin Q → Fin D → ℝ) (fEq : E → Fin Q → E)
    (f : Fin Q → (Fin D → ℝ) → E) (U : (Fin D → ℝ) → E)
    (q : Fin Q) (x : Fin D → ℝ) : E :=
  (1 - ω) • f q (x - Δt • v q) + ω • fEq (U (x - Δt • v q)) q

theorem vklbStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω Δt : ℝ) (v : Fin Q → Fin D → ℝ) (fEq : E → Fin Q → E)
    (f : Fin Q → (Fin D → ℝ) → E) (U : (Fin D → ℝ) → E) :
    vklbStep ω Δt v fEq f U =
      fun q x ↦ (1 - ω) • f q (x - Δt • v q) + ω • fEq (U (x - Δt • v q)) q :=
  rfl

@[simp]
theorem vklbStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω Δt : ℝ) (v : Fin Q → Fin D → ℝ) (fEq : E → Fin Q → E)
    (f : Fin Q → (Fin D → ℝ) → E) (U : (Fin D → ℝ) → E)
    (q : Fin Q) (x : Fin D → ℝ) :
    vklbStep ω Δt v fEq f U q x =
      (1 - ω) • f q (x - Δt • v q) + ω • fEq (U (x - Δt • v q)) q :=
  rfl

/-- Local BGK collision step:
$f_q^*(\mathbf{x}, t) =
f_q(\mathbf{x}, t) - \omega (f_q(\mathbf{x}, t) - f_q^{\mathrm{eq}}(U(\mathbf{x}, t)))$. -/
@[expose]
def vklbCollide {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (fEq : E → Fin Q → E) (f : Fin Q → (Fin D → ℝ) → E)
    (U : (Fin D → ℝ) → E) (q : Fin Q) (x : Fin D → ℝ) : E :=
  f q x - ω • (f q x - fEq (U x) q)

theorem vklbCollide_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (fEq : E → Fin Q → E) (f : Fin Q → (Fin D → ℝ) → E)
    (U : (Fin D → ℝ) → E) :
    vklbCollide ω fEq f U = fun q x ↦ f q x - ω • (f q x - fEq (U x) q) :=
  rfl

@[simp]
theorem vklbCollide_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (fEq : E → Fin Q → E) (f : Fin Q → (Fin D → ℝ) → E)
    (U : (Fin D → ℝ) → E) (q : Fin Q) (x : Fin D → ℝ) :
    vklbCollide ω fEq f U q x = f q x - ω • (f q x - fEq (U x) q) :=
  rfl

/-- Exact advection (streaming) step along $\mathbf{v}_q \Delta t$:
$f_q^{\mathrm{new}}(\mathbf{x}) = f_q^*(\mathbf{x} - \mathbf{v}_q \Delta t)$. -/
@[expose]
def vklbStream {E : Type*} (Δt : ℝ) (v : Fin Q → Fin D → ℝ) (fStar : Fin Q → (Fin D → ℝ) → E)
    (q : Fin Q) (x : Fin D → ℝ) : E :=
  fStar q (x - Δt • v q)

theorem vklbStream_def {E : Type*} (Δt : ℝ) (v : Fin Q → Fin D → ℝ)
    (fStar : Fin Q → (Fin D → ℝ) → E) :
    vklbStream Δt v fStar = fun q x ↦ fStar q (x - Δt • v q) :=
  rfl

@[simp]
theorem vklbStream_apply {E : Type*} (Δt : ℝ) (v : Fin Q → Fin D → ℝ)
    (fStar : Fin Q → (Fin D → ℝ) → E) (q : Fin Q) (x : Fin D → ℝ) :
    vklbStream Δt v fStar q x = fStar q (x - Δt • v q) :=
  rfl

/-- Streaming forward by $+\Delta t \mathbf{v}_q$ evaluates `vklbStream` at
$\mathbf{x} + \Delta t \mathbf{v}_q$. -/
theorem vklbStream_add {E : Type*} (Δt : ℝ) (v : Fin Q → Fin D → ℝ)
    (fStar : Fin Q → (Fin D → ℝ) → E) (q : Fin Q) (x : Fin D → ℝ) :
    vklbStream Δt v fStar q (x + Δt • v q) = fStar q x := by
  simp

/-- The collision--streaming two-stage update equals the single-step characteristic lattice
Boltzmann equation. -/
theorem vklbStream_vklbCollide_eq_vklbStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω Δt : ℝ) (v : Fin Q → Fin D → ℝ) (fEq : E → Fin Q → E)
    (f : Fin Q → (Fin D → ℝ) → E) (U : (Fin D → ℝ) → E) :
    vklbStream Δt v (vklbCollide ω fEq f U) = vklbStep ω Δt v fEq f U := by
  ext q x
  simp only [vklbStream_apply, vklbCollide_apply, vklbStep_apply]
  module

/-- Post-collision distributions preserve the first moment whenever $f$ and $f^{\mathrm{eq}}(U)$
have matching sum $U$. -/
theorem sum_vklbCollide_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (fEq : E → Fin Q → E) (f : Fin Q → (Fin D → ℝ) → E)
    (U : (Fin D → ℝ) → E) (hf : ∀ x, ∑ q : Fin Q, f q x = U x) (hm1 : HasFirstMoment fEq)
    (x : Fin D → ℝ) :
    ∑ q : Fin Q, vklbCollide ω fEq f U q x = U x := by
  simp only [vklbCollide_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, hf x, hm1 (U x),
    sub_self, smul_zero, sub_zero]

end CollisionStreaming

/-! ### 1D ($D = 1, Q = 3$) Equilibrium Distribution Sets -/

section Equilibrium1D

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One-dimensional D1Q3 discrete velocity vector $\mathbf{v} = (\xi, 0, -\xi)$ (zero-indexed
$q \in \{0, 1, 2\}$ corresponding to $f_1, f_2, f_3$). -/
@[expose]
def d1q3Velocities (ξ : ℝ) : Fin 3 → ℝ :=
  ![ξ, 0, -ξ]

theorem d1q3Velocities_def (ξ : ℝ) : d1q3Velocities ξ = ![ξ, 0, -ξ] := rfl

@[simp]
theorem d1q3Velocities_zero (ξ : ℝ) : d1q3Velocities ξ 0 = ξ := rfl

@[simp]
theorem d1q3Velocities_one (ξ : ℝ) : d1q3Velocities ξ 1 = 0 := rfl

@[simp]
theorem d1q3Velocities_two (ξ : ℝ) : d1q3Velocities ξ 2 = -ξ := rfl

/-- Integer lattice shift offsets $m = (1, 0, -1)$ for the D1Q3 velocity set. -/
@[expose]
def d1q3Offsets : Fin 3 → ℤ :=
  ![1, 0, -1]

theorem d1q3Offsets_def : d1q3Offsets = ![1, 0, -1] := rfl

@[simp]
theorem d1q3Offsets_zero : d1q3Offsets 0 = 1 := rfl

@[simp]
theorem d1q3Offsets_one : d1q3Offsets 1 = 0 := rfl

@[simp]
theorem d1q3Offsets_two : d1q3Offsets 2 = -1 := rfl

/-- D1Q3 centered flux equilibrium distribution set:
$f_1^{\mathrm{eq}}(U) = \frac{1}{3}U + \frac{1}{2\xi}F(U)$,
$f_2^{\mathrm{eq}}(U) = \frac{1}{3}U$,
$f_3^{\mathrm{eq}}(U) = \frac{1}{3}U - \frac{1}{2\xi}F(U)$. -/
@[expose]
noncomputable def centeredEq1D (ξ : ℝ) (F : E → E) (U : E) : Fin 3 → E :=
  ![(1 / 3 : ℝ) • U + (2 * ξ)⁻¹ • F U,
    (1 / 3 : ℝ) • U,
    (1 / 3 : ℝ) • U - (2 * ξ)⁻¹ • F U]

theorem centeredEq1D_def (ξ : ℝ) (F : E → E) (U : E) :
    centeredEq1D ξ F U =
      ![(1 / 3 : ℝ) • U + (2 * ξ)⁻¹ • F U,
        (1 / 3 : ℝ) • U,
        (1 / 3 : ℝ) • U - (2 * ξ)⁻¹ • F U] := rfl

@[simp]
theorem centeredEq1D_zero (ξ : ℝ) (F : E → E) (U : E) :
    centeredEq1D ξ F U 0 = (1 / 3 : ℝ) • U + (2 * ξ)⁻¹ • F U := rfl

@[simp]
theorem centeredEq1D_one (ξ : ℝ) (F : E → E) (U : E) :
    centeredEq1D ξ F U 1 = (1 / 3 : ℝ) • U := rfl

@[simp]
theorem centeredEq1D_two (ξ : ℝ) (F : E → E) (U : E) :
    centeredEq1D ξ F U 2 = (1 / 3 : ℝ) • U - (2 * ξ)⁻¹ • F U := rfl

/-- First discrete moment of the D1Q3 centered flux equilibrium distribution set. -/
theorem centeredEq1D_firstMoment (ξ : ℝ) (F : E → E) :
    HasFirstMoment (centeredEq1D ξ F) := by
  intro U
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, centeredEq1D_zero, centeredEq1D_one, centeredEq1D_two]
  module

/-- Second discrete moment of the D1Q3 centered flux equilibrium distribution set for
$\xi \neq 0$. -/
theorem centeredEq1D_secondMoment {ξ : ℝ} (hξ : ξ ≠ 0) (F : E → E) :
    HasSecondMoment (fun q (_ : Fin 1) ↦ d1q3Velocities ξ q)
      (centeredEq1D ξ F) (fun U (_ : Fin 1) ↦ F U) := by
  intro U _
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, d1q3Velocities_zero, d1q3Velocities_one, d1q3Velocities_two,
    centeredEq1D_zero, centeredEq1D_one, centeredEq1D_two, zero_smul, add_zero]
  have hhalf : ξ * (2 * ξ)⁻¹ = (1 / 2 : ℝ) := by field_simp
  simp only [smul_add, smul_sub, smul_smul, neg_mul, hhalf]
  module

/-- D1Q3 upwind equilibrium distribution set for a flux splitting $(F^{(+)}, F^{(-)})$:
$f_1^{\mathrm{eq}}(U) = \xi^{-1} F^{(+)}(U)$,
$f_2^{\mathrm{eq}}(U) = U - \xi^{-1}[F^{(+)}(U) - F^{(-)}(U)]$,
$f_3^{\mathrm{eq}}(U) = -\xi^{-1} F^{(-)}(U)$. -/
@[expose]
noncomputable def upwindEq1D (ξ : ℝ) (FPos FNeg : E → E) (U : E) : Fin 3 → E :=
  ![ξ⁻¹ • FPos U,
    U - ξ⁻¹ • (FPos U - FNeg U),
    -(ξ⁻¹ • FNeg U)]

theorem upwindEq1D_def (ξ : ℝ) (FPos FNeg : E → E) (U : E) :
    upwindEq1D ξ FPos FNeg U =
      ![ξ⁻¹ • FPos U,
        U - ξ⁻¹ • (FPos U - FNeg U),
        -(ξ⁻¹ • FNeg U)] := rfl

@[simp]
theorem upwindEq1D_zero (ξ : ℝ) (FPos FNeg : E → E) (U : E) :
    upwindEq1D ξ FPos FNeg U 0 = ξ⁻¹ • FPos U := rfl

@[simp]
theorem upwindEq1D_one (ξ : ℝ) (FPos FNeg : E → E) (U : E) :
    upwindEq1D ξ FPos FNeg U 1 = U - ξ⁻¹ • (FPos U - FNeg U) := rfl

@[simp]
theorem upwindEq1D_two (ξ : ℝ) (FPos FNeg : E → E) (U : E) :
    upwindEq1D ξ FPos FNeg U 2 = -(ξ⁻¹ • FNeg U) := rfl

/-- First discrete moment of the D1Q3 upwind equilibrium distribution set. -/
theorem upwindEq1D_firstMoment (ξ : ℝ) (FPos FNeg : E → E) :
    HasFirstMoment (upwindEq1D ξ FPos FNeg) := by
  intro U
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, upwindEq1D_zero, upwindEq1D_one, upwindEq1D_two]
  module

/-- Second discrete moment of the D1Q3 upwind equilibrium distribution set for $\xi \neq 0$ and
any flux splitting $F^{(+)} + F^{(-)} = F$. -/
theorem upwindEq1D_secondMoment {ξ : ℝ} (hξ : ξ ≠ 0) {F FPos FNeg : E → E}
    (hsplit : IsFluxSplitting F FPos FNeg) :
    HasSecondMoment (fun q (_ : Fin 1) ↦ d1q3Velocities ξ q)
      (upwindEq1D ξ FPos FNeg) (fun U (_ : Fin 1) ↦ F U) := by
  intro U _
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, d1q3Velocities_zero, d1q3Velocities_one, d1q3Velocities_two,
    upwindEq1D_zero, upwindEq1D_one, upwindEq1D_two, zero_smul, add_zero]
  simp only [smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, mul_inv_cancel₀ hξ, one_smul]
  exact hsplit U

/-- D1Q3 **weighted upwind equilibrium distribution set** with parameter $c \in \mathbb{R}$ and
flux splitting $(\mathcal{F}^{(+)}, \mathcal{F}^{(-)})$:
$f_1^{\mathrm{eq}}(U) = c U + \xi^{-1} \mathcal{F}^{(+)}(U)$,
$f_2^{\mathrm{eq}}(U) = (1 - 2c) U - \xi^{-1} [\mathcal{F}^{(+)}(U) - \mathcal{F}^{(-)}(U)]$,
$f_3^{\mathrm{eq}}(U) = c U - \xi^{-1} \mathcal{F}^{(-)}(U)$. -/
@[expose]
noncomputable def weightedUpwindEq1D (c ξ : ℝ) (FPos FNeg : E → E) (U : E) : Fin 3 → E :=
  ![c • U + ξ⁻¹ • FPos U,
    (1 - 2 * c) • U - ξ⁻¹ • (FPos U - FNeg U),
    c • U - ξ⁻¹ • FNeg U]

theorem weightedUpwindEq1D_def (c ξ : ℝ) (FPos FNeg : E → E) (U : E) :
    weightedUpwindEq1D c ξ FPos FNeg U =
      ![c • U + ξ⁻¹ • FPos U,
        (1 - 2 * c) • U - ξ⁻¹ • (FPos U - FNeg U),
        c • U - ξ⁻¹ • FNeg U] := rfl

@[simp]
theorem weightedUpwindEq1D_zero (c ξ : ℝ) (FPos FNeg : E → E) (U : E) :
    weightedUpwindEq1D c ξ FPos FNeg U 0 = c • U + ξ⁻¹ • FPos U := rfl

@[simp]
theorem weightedUpwindEq1D_one (c ξ : ℝ) (FPos FNeg : E → E) (U : E) :
    weightedUpwindEq1D c ξ FPos FNeg U 1 =
      (1 - 2 * c) • U - ξ⁻¹ • (FPos U - FNeg U) := rfl

@[simp]
theorem weightedUpwindEq1D_two (c ξ : ℝ) (FPos FNeg : E → E) (U : E) :
    weightedUpwindEq1D c ξ FPos FNeg U 2 = c • U - ξ⁻¹ • FNeg U := rfl

/-- First discrete moment of the D1Q3 weighted upwind equilibrium distribution set for all
$c \in \mathbb{R}$. -/
theorem weightedUpwindEq1D_firstMoment (c ξ : ℝ) (FPos FNeg : E → E) :
    HasFirstMoment (weightedUpwindEq1D c ξ FPos FNeg) := by
  intro U
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, weightedUpwindEq1D_zero, weightedUpwindEq1D_one, weightedUpwindEq1D_two]
  module

/-- Second discrete moment of the D1Q3 weighted upwind equilibrium distribution set for $\xi \neq 0$
and any flux splitting $\mathcal{F}^{(+)} + \mathcal{F}^{(-)} = F$. -/
theorem weightedUpwindEq1D_secondMoment (c : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) {F FPos FNeg : E → E}
    (hsplit : IsFluxSplitting F FPos FNeg) :
    HasSecondMoment (fun q (_ : Fin 1) ↦ d1q3Velocities ξ q)
      (weightedUpwindEq1D c ξ FPos FNeg) (fun U (_ : Fin 1) ↦ F U) := by
  intro U _
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, d1q3Velocities_zero, d1q3Velocities_one, d1q3Velocities_two,
    weightedUpwindEq1D_zero, weightedUpwindEq1D_one, weightedUpwindEq1D_two, zero_smul, add_zero]
  simp only [smul_add, smul_sub, smul_smul, neg_mul, neg_smul, mul_inv_cancel₀ hξ, one_smul]
  calc
    (ξ * c) • U + FPos U + (-((ξ * c) • U) - -FNeg U) = FPos U + FNeg U := by module
    _ = F U := hsplit U

/-- Setting $c = 1/3$ and $\mathcal{F}^{(\pm)}(U) = \frac{1}{2} F(U)$ in `weightedUpwindEq1D`
recovers the D1Q3 centered flux equilibrium distribution set `centeredEq1D`. -/
theorem weightedUpwindEq1D_eq_centeredEq1D (ξ : ℝ) (F : E → E) :
    weightedUpwindEq1D (1 / 3 : ℝ) ξ
        (fun U ↦ (1 / 2 : ℝ) • F U) (fun U ↦ (1 / 2 : ℝ) • F U) =
      centeredEq1D ξ F := by
  ext U q
  rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · simp [smul_smul, mul_inv_rev, mul_comm]
  · simp only [weightedUpwindEq1D_one, centeredEq1D_one, sub_self, smul_zero, sub_zero]
    congr 1; norm_num
  · simp [smul_smul, mul_inv_rev, mul_comm]

/-- Setting $c = 0$ in `weightedUpwindEq1D` recovers the D1Q3 upwind equilibrium distribution set
`upwindEq1D`. -/
theorem weightedUpwindEq1D_zero_eq_upwindEq1D (ξ : ℝ) (FPos FNeg : E → E) :
    weightedUpwindEq1D 0 ξ FPos FNeg = upwindEq1D ξ FPos FNeg := by
  ext U q
  rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;> simp

/-- Non-constant smooth traveling-wave witness $U(x, t) = \sin(x_0 - t)$ showing that the D1Q3
centered equilibrium set ($\xi = 2$, $F(u) = u$) simultaneously satisfies `HasFirstMoment`,
`HasSecondMoment`, `IsHyperbolicConservationSol`, and the summed equilibrium first-moment equation
globally on $\mathbb{R} \times \mathbb{R}$. -/
theorem sinusoidal_advection_centeredEq1D_witness :
    let U : (Fin 1 → ℝ) → ℝ → ℝ := fun x t ↦ Real.sin (x 0 - t)
    let U₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.sin (x 0)
    let fEq : ℝ → Fin 3 → ℝ := centeredEq1D 2 id
    let v : Fin 3 → Fin 1 → ℝ := fun q _ ↦ d1q3Velocities 2 q
    let F : ℝ → Fin 1 → ℝ := fun u _ ↦ u
    U ![Real.pi / 2] 0 ≠ U 0 0 ∧
      HasFirstMoment fEq ∧
      HasSecondMoment v fEq F ∧
      IsHyperbolicConservationSol F Set.univ Set.univ U₀ U ∧
      ((∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), ∑ q : Fin 3, fEq (U x 0) q = U₀ x) ∧
        ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), ∀ t ∈ (Set.univ : Set ℝ),
          DifferentiableAt ℝ (fun τ ↦ ∑ q : Fin 3, fEq (U x τ) q) t ∧
            (∀ d : Fin 1, DifferentiableAt ℝ (fun y ↦ ∑ q : Fin 3, v q d • fEq (U y t) q) x) ∧
            deriv (fun τ ↦ ∑ q : Fin 3, fEq (U x τ) q) t +
                ∑ d : Fin 1,
                  fderiv ℝ (fun y ↦ ∑ q : Fin 3, v q d • fEq (U y t) q) x (Pi.single d 1) =
              0) := by
  intro U U₀ fEq v F
  have hm1 : HasFirstMoment fEq := centeredEq1D_firstMoment 2 id
  have hm2 : HasSecondMoment v fEq F := centeredEq1D_secondMoment (by norm_num : (2 : ℝ) ≠ 0) id
  have hne : U ![Real.pi / 2] 0 ≠ U 0 0 := by
    simp [U, Real.sin_pi_div_two]
  have hsol : IsHyperbolicConservationSol F Set.univ Set.univ U₀ U := by
    refine ⟨fun x _ ↦ by simp [U, U₀], fun x _ t _ ↦ ?_⟩
    have hdt : HasDerivAt (fun τ : ℝ ↦ Real.sin (x 0 - τ)) (Real.cos (x 0 - t) * (0 - 1)) t :=
      ((hasDerivAt_const t (x 0)).sub (hasDerivAt_id t)).sin
    let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hdx0 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ Real.sin (y 0 - t))
        (Real.cos (x 0 - t) • proj0) x := by
      have hp : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0 - t) proj0 x :=
        (proj0.hasFDerivAt (x := x)).sub_const t
      exact (Real.hasDerivAt_sin (x 0 - t)).comp_hasFDerivAt x hp
    refine ⟨hdt.differentiableAt, fun _ ↦ hdx0.differentiableAt, ?_⟩
    change deriv (fun τ : ℝ ↦ Real.sin (x 0 - τ)) t +
        ∑ d : Fin 1,
          (fderiv ℝ (fun y : Fin 1 → ℝ ↦ Real.sin (y 0 - t)) x) (Pi.single d 1) = 0
    rw [hdt.deriv, Fin.sum_univ_one, hdx0.fderiv]
    simp only [smul_apply, proj0, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      smul_eq_mul]
    ring
  exact ⟨hne, hm1, hm2, hsol,
    (firstMoment_equilibrium_iff_hyperbolicConservationSol hm1 hm2).mpr hsol⟩

end Equilibrium1D

/-! ### 2D ($D = 2, Q = 5$) Equilibrium Distribution Sets -/

section Equilibrium2D

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-dimensional D2Q5 discrete velocity vectors:
$\mathbf{v}_1 = (\xi, 0)$, $\mathbf{v}_2 = (-\xi, 0)$, $\mathbf{v}_3 = (0, 0)$,
$\mathbf{v}_4 = (0, \xi)$, $\mathbf{v}_5 = (0, -\xi)$ (zero-indexed $q \in \{0,\dots,4\}$). -/
@[expose]
def d2q5Velocities (ξ : ℝ) : Fin 5 → Fin 2 → ℝ :=
  ![![ξ, 0], ![-ξ, 0], ![0, 0], ![0, ξ], ![0, -ξ]]

theorem d2q5Velocities_def (ξ : ℝ) :
    d2q5Velocities ξ = ![![ξ, 0], ![-ξ, 0], ![0, 0], ![0, ξ], ![0, -ξ]] := rfl

@[simp] theorem d2q5Velocities_0 (ξ : ℝ) : d2q5Velocities ξ 0 = ![ξ, 0] := rfl
@[simp] theorem d2q5Velocities_1 (ξ : ℝ) : d2q5Velocities ξ 1 = ![-ξ, 0] := rfl
@[simp] theorem d2q5Velocities_2 (ξ : ℝ) : d2q5Velocities ξ 2 = ![0, 0] := rfl
@[simp] theorem d2q5Velocities_3 (ξ : ℝ) : d2q5Velocities ξ 3 = ![0, ξ] := rfl
@[simp] theorem d2q5Velocities_4 (ξ : ℝ) : d2q5Velocities ξ 4 = ![0, -ξ] := rfl

/-- D2Q5 centered flux equilibrium distribution set for directional fluxes
$F : E \to \mathrm{Fin}\,2 \to E$. -/
@[expose]
noncomputable def centeredEq2D (ξ : ℝ) (F : E → Fin 2 → E) (U : E) : Fin 5 → E :=
  ![(1 / 5 : ℝ) • U + (2 * ξ)⁻¹ • F U 0,
    (1 / 5 : ℝ) • U - (2 * ξ)⁻¹ • F U 0,
    (1 / 5 : ℝ) • U,
    (1 / 5 : ℝ) • U + (2 * ξ)⁻¹ • F U 1,
    (1 / 5 : ℝ) • U - (2 * ξ)⁻¹ • F U 1]

theorem centeredEq2D_def (ξ : ℝ) (F : E → Fin 2 → E) (U : E) :
    centeredEq2D ξ F U =
      ![(1 / 5 : ℝ) • U + (2 * ξ)⁻¹ • F U 0,
        (1 / 5 : ℝ) • U - (2 * ξ)⁻¹ • F U 0,
        (1 / 5 : ℝ) • U,
        (1 / 5 : ℝ) • U + (2 * ξ)⁻¹ • F U 1,
        (1 / 5 : ℝ) • U - (2 * ξ)⁻¹ • F U 1] := rfl

@[simp] theorem centeredEq2D_0 (ξ : ℝ) (F : E → Fin 2 → E) (U : E) :
    centeredEq2D ξ F U 0 = (1 / 5 : ℝ) • U + (2 * ξ)⁻¹ • F U 0 := rfl
@[simp] theorem centeredEq2D_1 (ξ : ℝ) (F : E → Fin 2 → E) (U : E) :
    centeredEq2D ξ F U 1 = (1 / 5 : ℝ) • U - (2 * ξ)⁻¹ • F U 0 := rfl
@[simp] theorem centeredEq2D_2 (ξ : ℝ) (F : E → Fin 2 → E) (U : E) :
    centeredEq2D ξ F U 2 = (1 / 5 : ℝ) • U := rfl
@[simp] theorem centeredEq2D_3 (ξ : ℝ) (F : E → Fin 2 → E) (U : E) :
    centeredEq2D ξ F U 3 = (1 / 5 : ℝ) • U + (2 * ξ)⁻¹ • F U 1 := rfl
@[simp] theorem centeredEq2D_4 (ξ : ℝ) (F : E → Fin 2 → E) (U : E) :
    centeredEq2D ξ F U 4 = (1 / 5 : ℝ) • U - (2 * ξ)⁻¹ • F U 1 := rfl

/-- First discrete moment of the D2Q5 centered flux equilibrium distribution set. -/
theorem centeredEq2D_firstMoment (ξ : ℝ) (F : E → Fin 2 → E) :
    HasFirstMoment (centeredEq2D ξ F) := by
  intro U
  rw [Fin.sum_univ_five]
  simp only [Fin.isValue, centeredEq2D_0, centeredEq2D_1, centeredEq2D_2, centeredEq2D_3,
    centeredEq2D_4]
  module

/-- Second discrete moment of the D2Q5 centered flux equilibrium distribution set for
$\xi \neq 0$. -/
theorem centeredEq2D_secondMoment {ξ : ℝ} (hξ : ξ ≠ 0) (F : E → Fin 2 → E) :
    HasSecondMoment (d2q5Velocities ξ) (centeredEq2D ξ F) F := by
  intro U d
  rw [Fin.sum_univ_five]
  have hhalf : ξ * (2 * ξ)⁻¹ = (1 / 2 : ℝ) := by field_simp
  rcases (by fin_cases d <;> decide : d = 0 ∨ d = 1) with rfl | rfl
  · simp only [Fin.isValue, d2q5Velocities_0, d2q5Velocities_1, d2q5Velocities_2, d2q5Velocities_3,
      d2q5Velocities_4, Matrix.cons_val_zero, centeredEq2D_0, centeredEq2D_1, centeredEq2D_2,
      centeredEq2D_3, centeredEq2D_4, zero_smul, add_zero]
    simp only [smul_add, smul_sub, smul_smul, neg_mul, hhalf]
    module
  · simp only [Fin.isValue, d2q5Velocities_0, d2q5Velocities_1, d2q5Velocities_2, d2q5Velocities_3,
      d2q5Velocities_4, Matrix.cons_val_one, Matrix.cons_val_zero, centeredEq2D_0, centeredEq2D_1,
      centeredEq2D_2, centeredEq2D_3, centeredEq2D_4, zero_smul, zero_add, add_zero]
    simp only [smul_add, smul_sub, smul_smul, neg_mul, hhalf]
    module

/-- D2Q5 discontinuous upwind equilibrium distribution set along coordinate axes. -/
@[expose]
noncomputable def upwindEq2D (ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) : Fin 5 → E :=
  ![ξ⁻¹ • FPos 0 U,
    -(ξ⁻¹ • FNeg 0 U),
    U - ξ⁻¹ • (FPos 0 U + FPos 1 U - FNeg 0 U - FNeg 1 U),
    ξ⁻¹ • FPos 1 U,
    -(ξ⁻¹ • FNeg 1 U)]

theorem upwindEq2D_def (ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    upwindEq2D ξ FPos FNeg U =
      ![ξ⁻¹ • FPos 0 U,
        -(ξ⁻¹ • FNeg 0 U),
        U - ξ⁻¹ • (FPos 0 U + FPos 1 U - FNeg 0 U - FNeg 1 U),
        ξ⁻¹ • FPos 1 U,
        -(ξ⁻¹ • FNeg 1 U)] := rfl

@[simp] theorem upwindEq2D_0 (ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    upwindEq2D ξ FPos FNeg U 0 = ξ⁻¹ • FPos 0 U := rfl
@[simp] theorem upwindEq2D_1 (ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    upwindEq2D ξ FPos FNeg U 1 = -(ξ⁻¹ • FNeg 0 U) := rfl
@[simp] theorem upwindEq2D_2 (ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    upwindEq2D ξ FPos FNeg U 2 = U - ξ⁻¹ • (FPos 0 U + FPos 1 U - FNeg 0 U - FNeg 1 U) := rfl
@[simp] theorem upwindEq2D_3 (ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    upwindEq2D ξ FPos FNeg U 3 = ξ⁻¹ • FPos 1 U := rfl
@[simp] theorem upwindEq2D_4 (ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    upwindEq2D ξ FPos FNeg U 4 = -(ξ⁻¹ • FNeg 1 U) := rfl

/-- D2Q5 **weighted upwind equilibrium distribution set** with parameter $c \in \mathbb{R}$ and
directional flux splittings $(\mathcal{F}^{(d,+)}, \mathcal{F}^{(d,-)})$. -/
@[expose]
noncomputable def weightedUpwindEq2D (c ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    Fin 5 → E :=
  ![c • U + ξ⁻¹ • FPos 0 U,
    c • U - ξ⁻¹ • FNeg 0 U,
    (1 - 4 * c) • U - ξ⁻¹ • (FPos 0 U + FPos 1 U - FNeg 0 U - FNeg 1 U),
    c • U + ξ⁻¹ • FPos 1 U,
    c • U - ξ⁻¹ • FNeg 1 U]

theorem weightedUpwindEq2D_def (c ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    weightedUpwindEq2D c ξ FPos FNeg U =
      ![c • U + ξ⁻¹ • FPos 0 U,
        c • U - ξ⁻¹ • FNeg 0 U,
        (1 - 4 * c) • U - ξ⁻¹ • (FPos 0 U + FPos 1 U - FNeg 0 U - FNeg 1 U),
        c • U + ξ⁻¹ • FPos 1 U,
        c • U - ξ⁻¹ • FNeg 1 U] := rfl

@[simp] theorem weightedUpwindEq2D_0 (c ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    weightedUpwindEq2D c ξ FPos FNeg U 0 = c • U + ξ⁻¹ • FPos 0 U := rfl
@[simp] theorem weightedUpwindEq2D_1 (c ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    weightedUpwindEq2D c ξ FPos FNeg U 1 = c • U - ξ⁻¹ • FNeg 0 U := rfl
@[simp] theorem weightedUpwindEq2D_2 (c ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    weightedUpwindEq2D c ξ FPos FNeg U 2 =
      (1 - 4 * c) • U - ξ⁻¹ • (FPos 0 U + FPos 1 U - FNeg 0 U - FNeg 1 U) := rfl
@[simp] theorem weightedUpwindEq2D_3 (c ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    weightedUpwindEq2D c ξ FPos FNeg U 3 = c • U + ξ⁻¹ • FPos 1 U := rfl
@[simp] theorem weightedUpwindEq2D_4 (c ξ : ℝ) (FPos FNeg : Fin 2 → E → E) (U : E) :
    weightedUpwindEq2D c ξ FPos FNeg U 4 = c • U - ξ⁻¹ • FNeg 1 U := rfl

/-- First discrete moment of the D2Q5 weighted upwind equilibrium distribution set. -/
theorem weightedUpwindEq2D_firstMoment (c ξ : ℝ) (FPos FNeg : Fin 2 → E → E) :
    HasFirstMoment (weightedUpwindEq2D c ξ FPos FNeg) := by
  intro U
  rw [Fin.sum_univ_five]
  simp only [Fin.isValue, weightedUpwindEq2D_0, weightedUpwindEq2D_1, weightedUpwindEq2D_2,
    weightedUpwindEq2D_3, weightedUpwindEq2D_4]
  module

/-- Second discrete moment of the D2Q5 weighted upwind equilibrium distribution set for $\xi \neq 0$
and directional flux splittings $\mathcal{F}^{(d,+)} + \mathcal{F}^{(d,-)} = F^{(d)}$. -/
theorem weightedUpwindEq2D_secondMoment (c : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0)
    {F : E → Fin 2 → E} {FPos FNeg : Fin 2 → E → E}
    (hsplit : ∀ d : Fin 2, IsFluxSplitting (fun U ↦ F U d) (FPos d) (FNeg d)) :
    HasSecondMoment (d2q5Velocities ξ) (weightedUpwindEq2D c ξ FPos FNeg) F := by
  intro U d
  rw [Fin.sum_univ_five]
  rcases (by fin_cases d <;> decide : d = 0 ∨ d = 1) with rfl | rfl
  · simp only [Fin.isValue, d2q5Velocities_0, d2q5Velocities_1, d2q5Velocities_2, d2q5Velocities_3,
      d2q5Velocities_4, Matrix.cons_val_zero, weightedUpwindEq2D_0, weightedUpwindEq2D_1,
      weightedUpwindEq2D_2, weightedUpwindEq2D_3, weightedUpwindEq2D_4, zero_smul, add_zero]
    simp only [smul_add, smul_sub, smul_smul, neg_mul, neg_smul, mul_inv_cancel₀ hξ, one_smul]
    calc
      (ξ * c) • U + FPos 0 U + (-((ξ * c) • U) - -FNeg 0 U) = FPos 0 U + FNeg 0 U := by module
      _ = F U 0 := hsplit 0 U
  · simp only [Fin.isValue, d2q5Velocities_0, d2q5Velocities_1, d2q5Velocities_2, d2q5Velocities_3,
      d2q5Velocities_4, Matrix.cons_val_one, Matrix.cons_val_zero, weightedUpwindEq2D_0,
      weightedUpwindEq2D_1, weightedUpwindEq2D_2, weightedUpwindEq2D_3, weightedUpwindEq2D_4,
      zero_smul, zero_add, add_zero]
    simp only [smul_add, smul_sub, smul_smul, neg_mul, neg_smul, mul_inv_cancel₀ hξ, one_smul]
    calc
      (ξ * c) • U + FPos 1 U + (-((ξ * c) • U) - -FNeg 1 U) = FPos 1 U + FNeg 1 U := by module
      _ = F U 1 := hsplit 1 U

/-- Setting $c = 1/5$ and $\mathcal{F}^{(d,\pm)}(U) = \frac{1}{2} F^{(d)}(U)$ in
`weightedUpwindEq2D` recovers the D2Q5 centered flux equilibrium distribution set `centeredEq2D`. -/
theorem weightedUpwindEq2D_eq_centeredEq2D (ξ : ℝ) (F : E → Fin 2 → E) :
    weightedUpwindEq2D (1 / 5 : ℝ) ξ
        (fun d U ↦ (1 / 2 : ℝ) • F U d) (fun d U ↦ (1 / 2 : ℝ) • F U d) =
      centeredEq2D ξ F := by
  ext U q
  rcases (by fin_cases q <;> decide :
      q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
  · simp [smul_smul, mul_inv_rev, mul_comm]
  · simp [smul_smul, mul_inv_rev, mul_comm]
  · simp only [weightedUpwindEq2D_2, centeredEq2D_2]
    have h0 : (1 / 2 : ℝ) • F U 0 + (1 / 2 : ℝ) • F U 1 - (1 / 2 : ℝ) • F U 0 -
        (1 / 2 : ℝ) • F U 1 = 0 := by module
    rw [h0, smul_zero, sub_zero]
    congr 1; norm_num
  · simp [smul_smul, mul_inv_rev, mul_comm]
  · simp [smul_smul, mul_inv_rev, mul_comm]

/-- Setting $c = 0$ in `weightedUpwindEq2D` recovers the D2Q5 discontinuous upwind equilibrium
distribution set `upwindEq2D`. -/
theorem weightedUpwindEq2D_zero_eq_upwindEq2D (ξ : ℝ) (FPos FNeg : Fin 2 → E → E) :
    weightedUpwindEq2D 0 ξ FPos FNeg = upwindEq2D ξ FPos FNeg := by
  ext U q
  rcases (by fin_cases q <;> decide :
      q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl <;> simp

/-- First discrete moment of the D2Q5 discontinuous upwind equilibrium distribution set. -/
theorem upwindEq2D_firstMoment (ξ : ℝ) (FPos FNeg : Fin 2 → E → E) :
    HasFirstMoment (upwindEq2D ξ FPos FNeg) := by
  rw [← weightedUpwindEq2D_zero_eq_upwindEq2D]
  exact weightedUpwindEq2D_firstMoment 0 ξ FPos FNeg

/-- Second discrete moment of the D2Q5 discontinuous upwind equilibrium distribution set for
$\xi \neq 0$ and directional flux splittings $F^{(d,+)} + F^{(d,-)} = F^{(d)}$. -/
theorem upwindEq2D_secondMoment {ξ : ℝ} (hξ : ξ ≠ 0)
    {F : E → Fin 2 → E} {FPos FNeg : Fin 2 → E → E}
    (hsplit : ∀ d : Fin 2, IsFluxSplitting (fun U ↦ F U d) (FPos d) (FNeg d)) :
    HasSecondMoment (d2q5Velocities ξ) (upwindEq2D ξ FPos FNeg) F := by
  rw [← weightedUpwindEq2D_zero_eq_upwindEq2D]
  exact weightedUpwindEq2D_secondMoment 0 hξ hsplit

end Equilibrium2D

end Papers.arxiv_2608_04283
