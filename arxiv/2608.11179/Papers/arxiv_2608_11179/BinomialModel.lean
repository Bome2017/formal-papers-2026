module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Aydogmus, Mustafa Mullahasanoglu,
   "Arithmetic selection rules in dispersionless Hamiltonian systems", arXiv:2608.11179 (v1),
   https://arxiv.org/abs/2608.11179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11179.Framework
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Binomial Hamiltonian Model and Dispersionless DNLS Reduction

Formalizes Section 4 (`\label{sec:binomial}`, equations `\eqref{BinomialHierarchy}`–
`\eqref{Factorization}`) and Section 4.1 (`\eqref{eq:dnls1}`–`\eqref{eq:dnls3}`) of Fatma Aydogmus
and Mustafa Mullahasanoglu, *Arithmetic selection rules in dispersionless Hamiltonian systems*
(`arXiv:2608.11179v1`).

## Main declarations

- `Papers.arxiv_2608_11179.binomialVar`, `Papers.arxiv_2608_11179.shiftedBinomialVar`:
  Composite binomial field $P = cuv + au + bv$ and shifted variable $\bar{P} = P + k$.
- `Papers.arxiv_2608_11179.binomialChargeDensity`,
  `Papers.arxiv_2608_11179.shiftedBinomialChargeDensity`: Charge densities $P^n$ and $\bar{P}^n$
  (`\eqref{BinomialHierarchy}`, `\eqref{ShiftedHierarchy}`).
- `Papers.arxiv_2608_11179.binomialLagrangian`,
  `Papers.arxiv_2608_11179.shiftedBinomialLagrangian`: Lagrangian densities whose Legendre
  transform yields $P^2$ and $\bar{P}^2$.
- `Papers.arxiv_2608_11179.IsBinomialHydrodynamic`,
  `Papers.arxiv_2608_11179.IsShiftedBinomialHydrodynamic`: Hydrodynamic equations of motion
  `\eqref{binomequations}`.
- `Papers.arxiv_2608_11179.shiftedBinomialChargeDensity_dt_flux`,
  `Papers.arxiv_2608_11179.shiftedBinomialChargeDensity_involution_flux`,
  `Papers.arxiv_2608_11179.isLiouvilleIntegrable_binomial`,
  `Papers.arxiv_2608_11179.isLiouvilleIntegrable_shiftedBinomial`: Exact conservation and
  involution fluxes (`\eqref{InvolutionResult}`, `\eqref{ShiftedConservation}`,
  `\eqref{ShiftedInvolution}`) and Liouville integrability.
- `Papers.arxiv_2608_11179.affineFactorizedDensity_discriminant_eq_zero`,
  `Papers.arxiv_2608_11179.shiftedAffineFactorizedDensity_discriminant`: Proof that an
  unshifted affine factorization $K = (c_1 \pi + c_2)(c_3 \phi' + c_4)$ (`\eqref{Factorization}`)
  forces $ab - ck = 0$, whereas $\bar{K} = K + c_5$ restores $ab - c(k + c_5) = -c c_5$.
- `Papers.arxiv_2608_11179.isBinomialHydrodynamic_iff_isDispersionlessDNLSI_reduction`:
  Equivalence between the binomial hydrodynamic system and dispersionless DNLS-I
  (`\eqref{eq:dnls1}`) for $c \ne 0$ via affine field shift, moving frame, and time rescaling.

## Source correspondence

- `\eqref{BinomialHierarchy}`: `binomialChargeDensity`, `binomialHamiltonianDensity`
- `\eqref{binomequations}`: `IsBinomialHydrodynamic`, `isHydrodynamicSystem_binomial_iff`
- `\eqref{InvolutionResult}`: `binomialInvolutionFlux`,
  `binomialChargeDensity_poissonBracket_eq_zero`
- `\eqref{ShiftedHierarchy}`–`\eqref{ShiftedInvolution}`: `shiftedBinomialVar`,
  `shiftedBinomialChargeDensity_dt_flux`, `shiftedBinomialChargeDensity_involution_flux`
- `\eqref{Factorization}`: `affineFactorizedDensity`,
  `affineFactorizedDensity_discriminant_eq_zero`, `shiftedAffineFactorizedDensity_discriminant`
- `\eqref{eq:dnls1}`–`\eqref{eq:dnls3}`: `IsParametricDNLSI`, `IsParametricDNLSII`,
  `IsParametricDNLSIII`, `isBinomialHydrodynamic_iff_isDispersionlessDNLSI_reduction`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11179

open MeasureTheory intervalIntegral

/-! ### 1. Binomial Composite Variable and Charge Hierarchy -/

/-- Binomial composite variable $P(u, v) = c u v + a u + b v$. -/
def binomialVar (a b c u v : ℝ) : ℝ :=
  c * u * v + a * u + b * v

/-- Definitional unfolding of `binomialVar`. -/
theorem binomialVar_def (a b c u v : ℝ) :
    binomialVar a b c u v = c * u * v + a * u + b * v := by
  unfold binomialVar; rfl

/-- Shifted binomial composite variable $\bar{P}(u, v) = c u v + a u + b v + k$. -/
def shiftedBinomialVar (a b c k u v : ℝ) : ℝ :=
  c * u * v + a * u + b * v + k

/-- Definitional unfolding of `shiftedBinomialVar`. -/
theorem shiftedBinomialVar_def (a b c k u v : ℝ) :
    shiftedBinomialVar a b c k u v = c * u * v + a * u + b * v + k := by
  unfold shiftedBinomialVar; rfl

/-- Zero shift recovers `binomialVar`. -/
@[simp]
theorem shiftedBinomialVar_zero (a b c u v : ℝ) :
    shiftedBinomialVar a b c 0 u v = binomialVar a b c u v := by
  simp [shiftedBinomialVar_def, binomialVar_def]

/-- $n$-th binomial charge density $P(\pi, \phi')^n$. -/
def binomialChargeDensity (a b c : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (binomialVar a b c p.1 p.2) ^ n

/-- Definitional unfolding of `binomialChargeDensity`. -/
theorem binomialChargeDensity_def (a b c : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    binomialChargeDensity a b c n p = (binomialVar a b c p.1 p.2) ^ n := by
  unfold binomialChargeDensity; rfl

/-- $n$-th shifted binomial charge density $\bar{P}(\pi, \phi')^n$. -/
def shiftedBinomialChargeDensity (a b c k : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (shiftedBinomialVar a b c k p.1 p.2) ^ n

/-- Definitional unfolding of `shiftedBinomialChargeDensity`. -/
theorem shiftedBinomialChargeDensity_def (a b c k : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    shiftedBinomialChargeDensity a b c k n p = (shiftedBinomialVar a b c k p.1 p.2) ^ n := by
  unfold shiftedBinomialChargeDensity; rfl

/-- Zero shift recovers `binomialChargeDensity`. -/
@[simp]
theorem shiftedBinomialChargeDensity_zero (a b c : ℝ) (n : ℕ) :
    shiftedBinomialChargeDensity a b c 0 n = binomialChargeDensity a b c n := by
  ext p
  simp [shiftedBinomialChargeDensity_def, binomialChargeDensity_def]

/-- Binomial Hamiltonian density $\mathcal{H} = P^2$. -/
def binomialHamiltonianDensity (a b c : ℝ) : ℝ × ℝ → ℝ :=
  binomialChargeDensity a b c 2

/-- Definitional unfolding of `binomialHamiltonianDensity`. -/
theorem binomialHamiltonianDensity_def (a b c : ℝ) :
    binomialHamiltonianDensity a b c = binomialChargeDensity a b c 2 := by
  unfold binomialHamiltonianDensity; rfl

/-- Shifted binomial Hamiltonian density $\bar{\mathcal{H}} = \bar{P}^2$. -/
def shiftedBinomialHamiltonianDensity (a b c k : ℝ) : ℝ × ℝ → ℝ :=
  shiftedBinomialChargeDensity a b c k 2

/-- Definitional unfolding of `shiftedBinomialHamiltonianDensity`. -/
theorem shiftedBinomialHamiltonianDensity_def (a b c k : ℝ) :
    shiftedBinomialHamiltonianDensity a b c k = shiftedBinomialChargeDensity a b c k 2 := by
  unfold shiftedBinomialHamiltonianDensity; rfl

/-- Smoothness of `(u, v) ↦ shiftedBinomialVar a b c k u v`. -/
theorem contDiff_shiftedBinomialVar (a b c k : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ shiftedBinomialVar a b c k p.1 p.2) := by
  unfold shiftedBinomialVar
  exact (((contDiff_const.mul contDiff_fst).mul contDiff_snd).add
    (contDiff_const.mul contDiff_fst)).add
    (contDiff_const.mul contDiff_snd) |>.add contDiff_const

/-- Smoothness of `(u, v) ↦ binomialVar a b c u v`. -/
theorem contDiff_binomialVar (a b c : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ binomialVar a b c p.1 p.2) := by
  simpa using contDiff_shiftedBinomialVar a b c 0 (m := m)

/-- Smoothness of `shiftedBinomialChargeDensity a b c k n`. -/
theorem contDiff_shiftedBinomialChargeDensity (a b c k : ℝ) (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (shiftedBinomialChargeDensity a b c k n) :=
  (contDiff_shiftedBinomialVar a b c k).pow n

/-- Smoothness of `binomialChargeDensity a b c n`. -/
theorem contDiff_binomialChargeDensity (a b c : ℝ) (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (binomialChargeDensity a b c n) :=
  (contDiff_binomialVar a b c).pow n

private lemma hasDerivAt_shiftedBinomialVar_fst (a b c k u v : ℝ) :
    HasDerivAt (fun u' ↦ shiftedBinomialVar a b c k u' v) (c * v + a) u := by
  have hd1 := ((hasDerivAt_id' u).const_mul c).mul_const v
  have hd2 := (hasDerivAt_id' u).const_mul a
  have hd3 := HasDerivAt.add_const k (HasDerivAt.add_const (b * v) (HasDerivAt.add hd1 hd2))
  convert hd3 using 1
  · ext u'; rw [shiftedBinomialVar_def]; simp only [Pi.add_apply]
  · ring

private lemma hasDerivAt_shiftedBinomialVar_snd (a b c k u v : ℝ) :
    HasDerivAt (fun v' ↦ shiftedBinomialVar a b c k u v') (c * u + b) v := by
  have hd1 := HasDerivAt.add_const (a * u) ((hasDerivAt_id' v).const_mul (c * u))
  have hd2 := (hasDerivAt_id' v).const_mul b
  have hd3 := HasDerivAt.add_const k (HasDerivAt.add hd1 hd2)
  convert hd3 using 1
  · ext v'; rw [shiftedBinomialVar_def]; simp only [Pi.add_apply]
  · ring

/-- First partial derivative $\partial_u (\bar{P}^n) = n \bar{P}^{n-1}(cv + a)$. -/
theorem deriv_shiftedBinomialChargeDensity_fst (a b c k : ℝ) (n : ℕ) (u v : ℝ) :
    deriv (fun u' ↦ shiftedBinomialChargeDensity a b c k n (u', v)) u =
      (n : ℝ) * (shiftedBinomialVar a b c k u v) ^ (n - 1) * (c * v + a) :=
  ((hasDerivAt_shiftedBinomialVar_fst a b c k u v).pow n).deriv

/-- Second partial derivative $\partial_v (\bar{P}^n) = n \bar{P}^{n-1}(cu + b)$. -/
theorem deriv_shiftedBinomialChargeDensity_snd (a b c k : ℝ) (n : ℕ) (u v : ℝ) :
    deriv (fun v' ↦ shiftedBinomialChargeDensity a b c k n (u, v')) v =
      (n : ℝ) * (shiftedBinomialVar a b c k u v) ^ (n - 1) * (c * u + b) :=
  ((hasDerivAt_shiftedBinomialVar_snd a b c k u v).pow n).deriv

/-- Product identity $(cu + b)(cv + a) = c \bar{P} + (ab - ck)$. -/
theorem shiftedBinomial_factor_prod (a b c k u v : ℝ) :
    (c * u + b) * (c * v + a) = c * shiftedBinomialVar a b c k u v + (a * b - c * k) := by
  rw [shiftedBinomialVar_def]
  ring

/-- Spatial derivative $\partial_x \bar{P}(u(x), v(x)) = (cv + a)u_x + (cu + b)v_x$. -/
theorem dx_shiftedBinomialVar_comp (a b c k : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : ℝ) :
    dx (fun y ↦ shiftedBinomialVar a b c k (u y) (v y)) x =
      (c * v x + a) * dx u x + (c * u x + b) * dx v x := by
  rw [dx_comp_pair (contDiff_shiftedBinomialVar a b c k) hu hv x,
    (hasDerivAt_shiftedBinomialVar_fst a b c k (u x) (v x)).deriv,
    (hasDerivAt_shiftedBinomialVar_snd a b c k (u x) (v x)).deriv]

/-- Temporal derivative $\partial_t \bar{P}(u(x, t), v(x, t)) = (cv + a)u_t + (cu + b)v_t$. -/
theorem dt_shiftedBinomialVar_comp (a b c k : ℝ) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v)) (x t : ℝ) :
    dt (fun y s ↦ shiftedBinomialVar a b c k (u y s) (v y s)) x t =
      (c * v x t + a) * dt u x t + (c * u x t + b) * dt v x t := by
  have hu_t : ContDiff ℝ 1 (fun s ↦ u x s) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hv_t : ContDiff ℝ 1 (fun s ↦ v x s) := hv.comp (contDiff_const.prodMk contDiff_id)
  have h := dx_shiftedBinomialVar_comp a b c k hu_t hv_t t
  simpa only [dt_def, dx_def] using h

/-! ### 2. Lagrangian Density and Legendre Transformation -/

/-- Lagrangian density $\mathcal{L}(v, \dot{\phi}) =
$\frac{\dot{\phi}^2}{4(cv + a)^2} - \frac{bv\dot{\phi}}{cv + a}$ of the binomial model. -/
noncomputable def binomialLagrangian (a b c v φt : ℝ) : ℝ :=
  φt ^ 2 / (4 * (c * v + a) ^ 2) - b * v * φt / (c * v + a)

/-- Definitional unfolding of `binomialLagrangian`. -/
theorem binomialLagrangian_def (a b c v φt : ℝ) :
    binomialLagrangian a b c v φt =
      φt ^ 2 / (4 * (c * v + a) ^ 2) - b * v * φt / (c * v + a) := by
  unfold binomialLagrangian; rfl

/-- Shifted Lagrangian density $\bar{\mathcal{L}}(v, \dot{\phi}) =
$\frac{\dot{\phi}^2}{4(cv + a)^2} - \frac{(bv + k)\dot{\phi}}{cv + a}$. -/
noncomputable def shiftedBinomialLagrangian (a b c k v φt : ℝ) : ℝ :=
  φt ^ 2 / (4 * (c * v + a) ^ 2) - (b * v + k) * φt / (c * v + a)

/-- Definitional unfolding of `shiftedBinomialLagrangian`. -/
theorem shiftedBinomialLagrangian_def (a b c k v φt : ℝ) :
    shiftedBinomialLagrangian a b c k v φt =
      φt ^ 2 / (4 * (c * v + a) ^ 2) - (b * v + k) * φt / (c * v + a) := by
  unfold shiftedBinomialLagrangian; rfl

/-- Velocity derivative $\partial \bar{\mathcal{L}} / \partial \dot{\phi} =
$\frac{\dot{\phi}}{2(cv + a)^2} - \frac{bv + k}{cv + a}$. -/
theorem hasDerivAt_shiftedBinomialLagrangian_vel (a b c k v φt : ℝ) :
    HasDerivAt (shiftedBinomialLagrangian a b c k v)
      (φt / (2 * (c * v + a) ^ 2) - (b * v + k) / (c * v + a)) φt := by
  have h1 : HasDerivAt (fun w ↦ w ^ 2 / (4 * (c * v + a) ^ 2))
      ((2 * φt ^ 1) / (4 * (c * v + a) ^ 2)) φt :=
    (hasDerivAt_pow 2 φt).div_const (4 * (c * v + a) ^ 2)
  have h2 : HasDerivAt (fun w ↦ (b * v + k) * w / (c * v + a))
      (((b * v + k) * 1) / (c * v + a)) φt :=
    ((hasDerivAt_id' φt).const_mul (b * v + k)).div_const (c * v + a)
  convert HasDerivAt.sub h1 h2 using 1
  · ext w; rw [shiftedBinomialLagrangian_def]; simp only [Pi.sub_apply]
  · field_simp; ring

/-- Velocity derivative $\partial \mathcal{L} / \partial \dot{\phi} =
$\frac{\dot{\phi}}{2(cv + a)^2} - \frac{bv}{cv + a}$. -/
theorem hasDerivAt_binomialLagrangian_vel (a b c v φt : ℝ) :
    HasDerivAt (binomialLagrangian a b c v)
      (φt / (2 * (c * v + a) ^ 2) - b * v / (c * v + a)) φt := by
  have heq : binomialLagrangian a b c v = shiftedBinomialLagrangian a b c 0 v := by
    ext w; simp [binomialLagrangian_def, shiftedBinomialLagrangian_def]
  rw [heq]
  simpa using hasDerivAt_shiftedBinomialLagrangian_vel a b c 0 v φt

/-- Legendre transform $\pi \dot{\phi} - \bar{\mathcal{L}} = \bar{P}^2$ for the shifted
binomial Lagrangian whenever $cv + a \ne 0$ and
$\pi = \partial \bar{\mathcal{L}} / \partial \dot{\phi}$. -/
theorem shiftedBinomialLagrangian_legendre {a b c k v φt π : ℝ} (hden : c * v + a ≠ 0)
    (hπ : π = deriv (shiftedBinomialLagrangian a b c k v) φt) :
    π * φt - shiftedBinomialLagrangian a b c k v φt = (shiftedBinomialVar a b c k π v) ^ 2 := by
  rw [(hasDerivAt_shiftedBinomialLagrangian_vel a b c k v φt).deriv] at hπ
  rw [hπ, shiftedBinomialLagrangian_def, shiftedBinomialVar_def]
  field_simp [hden]
  ring

/-- Legendre transform $\pi \dot{\phi} - \mathcal{L} = P^2$ for the binomial Lagrangian
whenever $cv + a \ne 0$ and $\pi = \partial \mathcal{L} / \partial \dot{\phi}$. -/
theorem binomialLagrangian_legendre {a b c v φt π : ℝ} (hden : c * v + a ≠ 0)
    (hπ : π = deriv (binomialLagrangian a b c v) φt) :
    π * φt - binomialLagrangian a b c v φt = (binomialVar a b c π v) ^ 2 := by
  have heq : binomialLagrangian a b c v = shiftedBinomialLagrangian a b c 0 v := by
    ext w; simp [binomialLagrangian_def, shiftedBinomialLagrangian_def]
  rw [heq] at hπ ⊢
  simpa using shiftedBinomialLagrangian_legendre (k := 0) hden hπ

/-! ### 3. Hydrodynamic Equations of Motion -/

/-- Binomial hydrodynamic system:
$u_t = 2[(cuv + au + bv)(cu + b)]_x$, $v_t = 2[(cuv + au + bv)(cv + a)]_x$. -/
def IsBinomialHydrodynamic (a b c : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = dx (fun y ↦ 2 * (binomialVar a b c (u y t) (v y t) * (c * u y t + b))) x ∧
    dt v x t = dx (fun y ↦ 2 * (binomialVar a b c (u y t) (v y t) * (c * v y t + a))) x

/-- Definitional unfolding of `IsBinomialHydrodynamic`. -/
theorem isBinomialHydrodynamic_iff (a b c : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsBinomialHydrodynamic a b c u v ↔
      ∀ x t : ℝ,
        dt u x t = dx (fun y ↦ 2 * (binomialVar a b c (u y t) (v y t) * (c * u y t + b))) x ∧
        dt v x t = dx (fun y ↦ 2 * (binomialVar a b c (u y t) (v y t) * (c * v y t + a))) x :=
  Iff.rfl

/-- Shifted binomial hydrodynamic system:
$u_t = 2[\bar{P}(cu + b)]_x$, $v_t = 2[\bar{P}(cv + a)]_x$. -/
def IsShiftedBinomialHydrodynamic (a b c k : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t =
      dx (fun y ↦ 2 * (shiftedBinomialVar a b c k (u y t) (v y t) * (c * u y t + b))) x ∧
    dt v x t =
      dx (fun y ↦ 2 * (shiftedBinomialVar a b c k (u y t) (v y t) * (c * v y t + a))) x

/-- Definitional unfolding of `IsShiftedBinomialHydrodynamic`. -/
theorem isShiftedBinomialHydrodynamic_iff (a b c k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsShiftedBinomialHydrodynamic a b c k u v ↔
      ∀ x t : ℝ,
        dt u x t =
          dx (fun y ↦ 2 * (shiftedBinomialVar a b c k (u y t) (v y t) * (c * u y t + b))) x ∧
        dt v x t =
          dx (fun y ↦ 2 * (shiftedBinomialVar a b c k (u y t) (v y t) * (c * v y t + a))) x :=
  Iff.rfl

/-- Equivalence between `IsHydrodynamicSystem` for $\bar{\mathcal{H}} = \bar{P}^2$ and
`IsShiftedBinomialHydrodynamic`. -/
theorem isHydrodynamicSystem_shiftedBinomial_iff (a b c k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsHydrodynamicSystem (shiftedBinomialHamiltonianDensity a b c k) u v ↔
      IsShiftedBinomialHydrodynamic a b c k u v := by
  rw [isHydrodynamicSystem_iff, isShiftedBinomialHydrodynamic_iff]
  refine forall₂_congr fun x t ↦ ?_
  have h1 : (fun y ↦ deriv (fun b' ↦ shiftedBinomialHamiltonianDensity a b c k (u y t, b'))
      (v y t)) =
      fun y ↦ 2 * (shiftedBinomialVar a b c k (u y t) (v y t) * (c * u y t + b)) := by
    ext y
    rw [shiftedBinomialHamiltonianDensity_def, deriv_shiftedBinomialChargeDensity_snd]
    norm_num
    ring
  have h2 : (fun y ↦ deriv (fun a' ↦ shiftedBinomialHamiltonianDensity a b c k (a', v y t))
      (u y t)) =
      fun y ↦ 2 * (shiftedBinomialVar a b c k (u y t) (v y t) * (c * v y t + a)) := by
    ext y
    rw [shiftedBinomialHamiltonianDensity_def, deriv_shiftedBinomialChargeDensity_fst]
    norm_num
    ring
  rw [h1, h2]

/-- Equivalence between `IsHydrodynamicSystem` for $\mathcal{H} = P^2$ and
`IsBinomialHydrodynamic`. -/
theorem isHydrodynamicSystem_binomial_iff (a b c : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsHydrodynamicSystem (binomialHamiltonianDensity a b c) u v ↔
      IsBinomialHydrodynamic a b c u v := by
  simpa [binomialHamiltonianDensity_def, shiftedBinomialHamiltonianDensity_def,
    isBinomialHydrodynamic_iff, isShiftedBinomialHydrodynamic_iff] using
    isHydrodynamicSystem_shiftedBinomial_iff a b c 0 u v

/-! ### 4. Conservation Laws, Involution Fluxes, and Liouville Integrability -/

/-- Conservation flux $\frac{6nc}{n+1}\bar{P}^{n+1} + 4(ab - ck)\bar{P}^n$ for the shifted
binomial charge $I_n = \int_0^L \bar{P}^n\,dx$. -/
noncomputable def shiftedBinomialConservationFlux (a b c k : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  let Pbar := shiftedBinomialVar a b c k p.1 p.2
  6 * (n : ℝ) * c / ((n : ℝ) + 1) * Pbar ^ (n + 1) + 4 * (a * b - c * k) * Pbar ^ n

/-- Definitional unfolding of `shiftedBinomialConservationFlux`. -/
theorem shiftedBinomialConservationFlux_def (a b c k : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    shiftedBinomialConservationFlux a b c k n p =
      6 * (n : ℝ) * c / ((n : ℝ) + 1) * (shiftedBinomialVar a b c k p.1 p.2) ^ (n + 1) +
        4 * (a * b - c * k) * (shiftedBinomialVar a b c k p.1 p.2) ^ n := by
  unfold shiftedBinomialConservationFlux; rfl

/-- Conservation flux $\frac{6nc}{n+1}P^{n+1} + 4ab P^n$ for the unshifted binomial charge. -/
noncomputable def binomialConservationFlux (a b c : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  shiftedBinomialConservationFlux a b c 0 n p

/-- Definitional unfolding of `binomialConservationFlux`. -/
theorem binomialConservationFlux_def (a b c : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    binomialConservationFlux a b c n p =
      6 * (n : ℝ) * c / ((n : ℝ) + 1) * (binomialVar a b c p.1 p.2) ^ (n + 1) +
        4 * (a * b) * (binomialVar a b c p.1 p.2) ^ n := by
  simp [binomialConservationFlux, shiftedBinomialConservationFlux_def]

private lemma hasDerivAt_affine_mul {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (c d x : ℝ) :
    HasDerivAt (fun y ↦ c * w y + d) (c * dx w x) x := by
  have hd : HasDerivAt w (dx w x) x := (hw.differentiable one_ne_zero x).hasDerivAt
  exact HasDerivAt.add_const d (hd.const_mul c)

/-- Exact flux identity $n \bar{P}^{n-1} \bar{P}_t =
\left[\frac{6nc}{n+1}\bar{P}^{n+1} + 4(ab - ck)\bar{P}^n\right]_x$ along the shifted binomial
hydrodynamic flow. -/
theorem shiftedBinomialChargeDensity_dt_flux {a b c k : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hhydro : IsShiftedBinomialHydrodynamic a b c k u v) (n : ℕ) (x t : ℝ) :
    (n : ℝ) * (shiftedBinomialVar a b c k (u x t) (v x t)) ^ (n - 1) *
        dt (fun y s ↦ shiftedBinomialVar a b c k (u y s) (v y s)) x t =
      dx (fun y ↦ shiftedBinomialConservationFlux a b c k n (u y t, v y t)) x := by
  have hu_x : ContDiff ℝ 1 (fun y ↦ u y t) :=
    (hu.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  have hv_x : ContDiff ℝ 1 (fun y ↦ v y t) :=
    (hv.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  let P : ℝ → ℝ → ℝ := fun y s ↦ shiftedBinomialVar a b c k (u y s) (v y s)
  have hP_x : ContDiff ℝ 1 (fun y ↦ P y t) :=
    (contDiff_shiftedBinomialVar a b c k).comp (hu_x.prodMk hv_x)
  have hP1 : HasDerivAt (fun y ↦ P y t) (dx (fun y ↦ P y t) x) x :=
    (hP_x.differentiable one_ne_zero x).hasDerivAt
  have hd_u_flux : dx (fun y ↦ 2 * (P y t * (c * u y t + b))) x =
      2 * (dx (fun y ↦ P y t) x * (c * u x t + b) + P x t * (c * dx (fun y ↦ u y t) x)) := by
    rw [dx_def]
    exact ((hP1.mul (hasDerivAt_affine_mul hu_x c b x)).const_mul 2).deriv
  have hd_v_flux : dx (fun y ↦ 2 * (P y t * (c * v y t + a))) x =
      2 * (dx (fun y ↦ P y t) x * (c * v x t + a) + P x t * (c * dx (fun y ↦ v y t) x)) := by
    rw [dx_def]
    exact ((hP1.mul (hasDerivAt_affine_mul hv_x c a x)).const_mul 2).deriv
  have hPx : dx (fun y ↦ P y t) x =
      (c * v x t + a) * dx (fun y ↦ u y t) x + (c * u x t + b) * dx (fun y ↦ v y t) x :=
    dx_shiftedBinomialVar_comp a b c k hu_x hv_x x
  have hPt_simp : dt P x t = (6 * c * P x t + 4 * (a * b - c * k)) * dx (fun y ↦ P y t) x := by
    rw [dt_shiftedBinomialVar_comp a b c k (hu.of_le one_le_two) (hv.of_le one_le_two) x t,
      (hhydro x t).1, (hhydro x t).2, hd_u_flux, hd_v_flux]
    have hprod := shiftedBinomial_factor_prod a b c k (u x t) (v x t)
    calc
      (c * v x t + a) *
          (2 * (dx (fun y ↦ P y t) x * (c * u x t + b) + P x t * (c * dx (fun y ↦ u y t) x))) +
        (c * u x t + b) *
          (2 * (dx (fun y ↦ P y t) x * (c * v x t + a) + P x t * (c * dx (fun y ↦ v y t) x)))
        = 4 * ((c * u x t + b) * (c * v x t + a)) * dx (fun y ↦ P y t) x +
            2 * c * P x t *
              ((c * v x t + a) * dx (fun y ↦ u y t) x +
                (c * u x t + b) * dx (fun y ↦ v y t) x) := by ring
      _ = 4 * (c * P x t + (a * b - c * k)) * dx (fun y ↦ P y t) x +
            2 * c * P x t * dx (fun y ↦ P y t) x := by
          rw [hprod, ← hPx]
      _ = (6 * c * P x t + 4 * (a * b - c * k)) * dx (fun y ↦ P y t) x := by ring
  have hd_flux : dx (fun y ↦ shiftedBinomialConservationFlux a b c k n (u y t, v y t)) x =
      (6 * (n : ℝ) * c * (P x t) ^ n +
        4 * (n : ℝ) * (a * b - c * k) * (P x t) ^ (n - 1)) * dx (fun y ↦ P y t) x := by
    have hd1 := (hP1.pow (n + 1)).const_mul (6 * (n : ℝ) * c / ((n : ℝ) + 1))
    have hd2 := (hP1.pow n).const_mul (4 * (a * b - c * k))
    have hsum : HasDerivAt (fun y ↦ shiftedBinomialConservationFlux a b c k n (u y t, v y t))
        (6 * (n : ℝ) * c / ((n : ℝ) + 1) *
            (((n + 1 : ℕ) : ℝ) * (P x t) ^ (n + 1 - 1) * dx (fun y ↦ P y t) x) +
          4 * (a * b - c * k) * ((n : ℝ) * (P x t) ^ (n - 1) * dx (fun y ↦ P y t) x)) x := by
      convert HasDerivAt.add hd1 hd2 using 1
      ext y; rw [shiftedBinomialConservationFlux_def]; simp only [Pi.add_apply, Pi.pow_apply]; rfl
    rw [dx_def, hsum.deriv]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  rw [hd_flux]
  change (n : ℝ) * (P x t) ^ (n - 1) * dt P x t = _
  rw [hPt_simp]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Exact Poisson bracket involution flux for two shifted binomial charges $\bar{I}_n$ and
$\bar{I}_m$ (including the $m = n = 1$ case, where the flux vanishes identically). -/
noncomputable def shiftedBinomialInvolutionFlux (a b c k : ℝ) (n m : ℕ) (p : ℝ × ℝ) : ℝ :=
  let Pbar := shiftedBinomialVar a b c k p.1 p.2
  let coeff : ℝ := ((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ)
  coeff / ((m : ℝ) + (n : ℝ) - 1) * c * Pbar ^ (m + n - 1) +
    coeff / ((m : ℝ) + (n : ℝ) - 2) * (a * b - c * k) * Pbar ^ (m + n - 2)

/-- Definitional unfolding of `shiftedBinomialInvolutionFlux`. -/
theorem shiftedBinomialInvolutionFlux_def (a b c k : ℝ) (n m : ℕ) (p : ℝ × ℝ) :
    shiftedBinomialInvolutionFlux a b c k n m p =
      ((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 1) * c *
          (shiftedBinomialVar a b c k p.1 p.2) ^ (m + n - 1) +
        ((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 2) * (a * b - c * k) *
          (shiftedBinomialVar a b c k p.1 p.2) ^ (m + n - 2) := by
  unfold shiftedBinomialInvolutionFlux; rfl

/-- Exact Poisson bracket involution flux for two binomial charges $I_n$ and $I_m$. -/
noncomputable def binomialInvolutionFlux (a b c : ℝ) (n m : ℕ) (p : ℝ × ℝ) : ℝ :=
  shiftedBinomialInvolutionFlux a b c 0 n m p

/-- Definitional unfolding of `binomialInvolutionFlux`. -/
theorem binomialInvolutionFlux_def (a b c : ℝ) (n m : ℕ) (p : ℝ × ℝ) :
    binomialInvolutionFlux a b c n m p =
      ((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 1) * c *
          (binomialVar a b c p.1 p.2) ^ (m + n - 1) +
        ((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 2) * (a * b) *
          (binomialVar a b c p.1 p.2) ^ (m + n - 2) := by
  simp [binomialInvolutionFlux, shiftedBinomialInvolutionFlux_def]

/-- Pointwise exact-flux identity for the Poisson bracket integrand of two shifted binomial
charge densities $\bar{P}^n$ and $\bar{P}^m$, valid for all $n, m \in \mathbb{N}$ (including
$m = n = 1$). -/
theorem shiftedBinomialChargeDensity_involution_flux (a b c k : ℝ) (n m : ℕ) {φ π : ℝ → ℝ}
    (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ)) (x : ℝ) :
    varDerivPhi (shiftedBinomialChargeDensity a b c k n) φ π x *
        varDerivPi (shiftedBinomialChargeDensity a b c k m) φ π x -
      varDerivPi (shiftedBinomialChargeDensity a b c k n) φ π x *
        varDerivPhi (shiftedBinomialChargeDensity a b c k m) φ π x =
      dx (fun y ↦ shiftedBinomialInvolutionFlux a b c k n m (π y, dx φ y)) x := by
  let P : ℝ → ℝ := fun y ↦ shiftedBinomialVar a b c k (π y) (dx φ y)
  have hP_cd : ContDiff ℝ 1 P :=
    (contDiff_shiftedBinomialVar a b c k).comp (hπ.prodMk hv)
  have hP1 : HasDerivAt P (dx P x) x := (hP_cd.differentiable one_ne_zero x).hasDerivAt
  have hvarPi : ∀ r : ℕ, varDerivPi (shiftedBinomialChargeDensity a b c k r) φ π x =
      (r : ℝ) * (P x) ^ (r - 1) * (c * dx φ x + a) := by
    intro r
    rw [varDerivPi_def, deriv_shiftedBinomialChargeDensity_fst]
  have hvarPhi : ∀ r : ℕ, varDerivPhi (shiftedBinomialChargeDensity a b c k r) φ π x =
      -((r : ℝ) * (((r - 1 : ℕ) : ℝ) * (P x) ^ (r - 2) * dx P x) * (c * π x + b) +
        (r : ℝ) * (P x) ^ (r - 1) * (c * dx π x)) := by
    intro r
    rw [varDerivPhi_def]
    congr 1
    have hrew : (fun y ↦ deriv (fun v' ↦ shiftedBinomialChargeDensity a b c k r (π y, v'))
        (dx φ y)) =
        fun y ↦ (r : ℝ) * (P y) ^ (r - 1) * (c * π y + b) := by
      ext y; rw [deriv_shiftedBinomialChargeDensity_snd]
    rw [hrew, dx_def]
    have htot := ((hP1.pow (r - 1)).const_mul (r : ℝ)).mul (hasDerivAt_affine_mul hπ c b x)
    convert htot.deriv using 1
  rw [hvarPi n, hvarPi m, hvarPhi n, hvarPhi m]
  have hprod : (c * π x + b) * (c * dx φ x + a) = c * P x + (a * b - c * k) :=
    shiftedBinomial_factor_prod a b c k (π x) (dx φ x)
  have htot_flux : dx (fun y ↦ shiftedBinomialInvolutionFlux a b c k n m (π y, dx φ y)) x =
      (((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 1) * c *
          (((m + n - 1 : ℕ) : ℝ) * (P x) ^ (m + n - 2)) +
        ((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 2) * (a * b - c * k) *
          (((m + n - 2 : ℕ) : ℝ) * (P x) ^ (m + n - 3))) * dx P x := by
    have hd1 := (hP1.pow (m + n - 1)).const_mul
      (((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 1) * c)
    have hd2 := (hP1.pow (m + n - 2)).const_mul
      (((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 2) * (a * b - c * k))
    have hsum : HasDerivAt (fun y ↦ shiftedBinomialInvolutionFlux a b c k n m (π y, dx φ y))
        (((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 1) * c *
            (((m + n - 1 : ℕ) : ℝ) * (P x) ^ (m + n - 1 - 1) * dx P x) +
          ((m : ℝ) - (n : ℝ)) * (n : ℝ) * (m : ℝ) / ((m : ℝ) + (n : ℝ) - 2) * (a * b - c * k) *
            (((m + n - 2 : ℕ) : ℝ) * (P x) ^ (m + n - 2 - 1) * dx P x)) x := by
      convert HasDerivAt.add hd1 hd2 using 1
      ext y; rw [shiftedBinomialInvolutionFlux_def]; simp only [Pi.add_apply, Pi.pow_apply]; rfl
    rw [dx_def, hsum.deriv]
    have hs1 : m + n - 1 - 1 = m + n - 2 := by omega
    have hs2 : m + n - 2 - 1 = m + n - 3 := by omega
    rw [hs1, hs2]
    ring
  rw [htot_flux]
  cases n with
  | zero => simp
  | succ n' =>
    cases m with
    | zero => simp
    | succ m' =>
      by_cases h11 : n' = 0 ∧ m' = 0
      · rcases h11 with ⟨rfl, rfl⟩
        simp only [Nat.cast_zero, sub_self, pow_zero, mul_one, zero_mul,
          zero_div, add_zero, Nat.add_sub_cancel]
        ring
      · have hpos : 1 ≤ n' + m' := by
          by_cases hn0 : n' = 0 <;> by_cases hm0 : m' = 0 <;> simp_all <;> omega
        have hposR : (1 : ℝ) ≤ (n' : ℝ) + (m' : ℝ) := by exact_mod_cast hpos
        have hne1 : ((m' + 1 : ℕ) : ℝ) + ((n' + 1 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
        have hne2 : ((m' + 1 : ℕ) : ℝ) + ((n' + 1 : ℕ) : ℝ) - 2 ≠ 0 := by push_cast; linarith
        have hcast1 : (((m' + 1) + (n' + 1) - 1 : ℕ) : ℝ) =
            ((m' + 1 : ℕ) : ℝ) + ((n' + 1 : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcast2 : (((m' + 1) + (n' + 1) - 2 : ℕ) : ℝ) =
            ((m' + 1 : ℕ) : ℝ) + ((n' + 1 : ℕ) : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hp1 : (P x) ^ ((m' + 1) + (n' + 1) - 2) = (P x) ^ (n' + m') := by congr 1; omega
        have hp2 : (P x) ^ ((m' + 1) + (n' + 1) - 3) = (P x) ^ (n' + m' - 1) := by congr 1; omega
        have hn_sub2 : n' + 1 - 2 = n' - 1 := by omega
        have hm_sub2 : m' + 1 - 2 = m' - 1 := by omega
        have hpow_a : (n' : ℝ) * ((P x) ^ (n' - 1) * (P x) ^ m') =
            (n' : ℝ) * (P x) ^ (n' + m' - 1) := by
          cases n' with
          | zero => simp
          | succ k' => rw [← pow_add]; congr 2; omega
        have hpow_b : (m' : ℝ) * ((P x) ^ n' * (P x) ^ (m' - 1)) =
            (m' : ℝ) * (P x) ^ (n' + m' - 1) := by
          cases m' with
          | zero => simp
          | succ k' => rw [← pow_add]; congr 2
        have hpow_c : (P x) ^ (n' + m' - 1) * P x = (P x) ^ (n' + m') := by
          rw [← pow_succ]; congr 1; omega
        rw [hcast1, hcast2, hp1, hp2, hn_sub2, hm_sub2]
        simp only [Nat.add_sub_cancel]
        have hstep1 :
            -(((n' + 1 : ℕ) : ℝ) * ((n' : ℝ) * (P x) ^ (n' - 1) * dx P x) * (c * π x + b) +
                ((n' + 1 : ℕ) : ℝ) * (P x) ^ n' * (c * dx π x)) *
              (((m' + 1 : ℕ) : ℝ) * (P x) ^ m' * (c * dx φ x + a)) -
            ((n' + 1 : ℕ) : ℝ) * (P x) ^ n' * (c * dx φ x + a) *
              -(((m' + 1 : ℕ) : ℝ) * ((m' : ℝ) * (P x) ^ (m' - 1) * dx P x) * (c * π x + b) +
                ((m' + 1 : ℕ) : ℝ) * (P x) ^ m' * (c * dx π x)) =
              (((m' + 1 : ℕ) : ℝ) - ((n' + 1 : ℕ) : ℝ)) * ((n' + 1 : ℕ) : ℝ) *
                ((m' + 1 : ℕ) : ℝ) *
                (c * (P x) ^ (n' + m') + (a * b - c * k) * (P x) ^ (n' + m' - 1)) * dx P x := by
          calc
            -(((n' + 1 : ℕ) : ℝ) * ((n' : ℝ) * (P x) ^ (n' - 1) * dx P x) * (c * π x + b) +
                ((n' + 1 : ℕ) : ℝ) * (P x) ^ n' * (c * dx π x)) *
              (((m' + 1 : ℕ) : ℝ) * (P x) ^ m' * (c * dx φ x + a)) -
            ((n' + 1 : ℕ) : ℝ) * (P x) ^ n' * (c * dx φ x + a) *
              -(((m' + 1 : ℕ) : ℝ) * ((m' : ℝ) * (P x) ^ (m' - 1) * dx P x) * (c * π x + b) +
                ((m' + 1 : ℕ) : ℝ) * (P x) ^ m' * (c * dx π x))
              = ((m' + 1 : ℕ) : ℝ) * ((n' + 1 : ℕ) : ℝ) *
                  ((m' : ℝ) * ((P x) ^ n' * (P x) ^ (m' - 1))) *
                  ((c * π x + b) * (c * dx φ x + a)) * dx P x -
                ((m' + 1 : ℕ) : ℝ) * ((n' + 1 : ℕ) : ℝ) *
                  ((n' : ℝ) * ((P x) ^ (n' - 1) * (P x) ^ m')) *
                  ((c * π x + b) * (c * dx φ x + a)) * dx P x := by ring
            _ = (((m' + 1 : ℕ) : ℝ) - ((n' + 1 : ℕ) : ℝ)) * ((n' + 1 : ℕ) : ℝ) *
                  ((m' + 1 : ℕ) : ℝ) *
                  ((P x) ^ (n' + m' - 1) * ((c * π x + b) * (c * dx φ x + a))) * dx P x := by
                rw [hpow_a, hpow_b]; push_cast; ring
            _ = (((m' + 1 : ℕ) : ℝ) - ((n' + 1 : ℕ) : ℝ)) * ((n' + 1 : ℕ) : ℝ) *
                  ((m' + 1 : ℕ) : ℝ) *
                  (c * ((P x) ^ (n' + m' - 1) * P x) + (a * b - c * k) * (P x) ^ (n' + m' - 1)) *
                  dx P x := by rw [hprod]; ring
            _ = (((m' + 1 : ℕ) : ℝ) - ((n' + 1 : ℕ) : ℝ)) * ((n' + 1 : ℕ) : ℝ) *
                  ((m' + 1 : ℕ) : ℝ) *
                  (c * (P x) ^ (n' + m') + (a * b - c * k) * (P x) ^ (n' + m' - 1)) * dx P x := by
                rw [hpow_c]
        rw [hstep1]
        field_simp [hne1, hne2]

/-- Mutual Poisson bracket involution $\{\bar{I}_n, \bar{I}_m\} = 0$ for all shifted binomial
charges on $L$-periodic $C^1$ fields. -/
theorem shiftedBinomialChargeDensity_poissonBracket_eq_zero {L a b c k : ℝ} (n m : ℕ)
    {φ π : ℝ → ℝ} (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L) :
    functionalPoissonBracket L (shiftedBinomialChargeDensity a b c k n)
      (shiftedBinomialChargeDensity a b c k m) φ π = 0 := by
  have hflux_cd : ContDiff ℝ 1 (shiftedBinomialInvolutionFlux a b c k n m) := by
    unfold shiftedBinomialInvolutionFlux
    exact ((contDiff_const.mul ((contDiff_shiftedBinomialVar a b c k).pow (m + n - 1))).add
      (contDiff_const.mul ((contDiff_shiftedBinomialVar a b c k).pow (m + n - 2))))
  exact functionalPoissonBracket_eq_zero_of_flux hflux_cd hπ hv hπ_per hv_per
    (shiftedBinomialChargeDensity_involution_flux a b c k n m hπ hv)

/-- Mutual Poisson bracket involution $\{I_n, I_m\} = 0$ for all unshifted binomial charges
on $L$-periodic $C^1$ fields. -/
theorem binomialChargeDensity_poissonBracket_eq_zero {L a b c : ℝ} (n m : ℕ)
    {φ π : ℝ → ℝ} (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L) :
    functionalPoissonBracket L (binomialChargeDensity a b c n)
      (binomialChargeDensity a b c m) φ π = 0 := by
  simpa using shiftedBinomialChargeDensity_poissonBracket_eq_zero (k := 0) n m hπ hv hπ_per hv_per

private lemma periodic_dx2_of_periodic {L : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (t : ℝ) : Function.Periodic (fun x ↦ dx2 φ x t) L := by
  intro x
  change dx2 φ (x + L) t = dx2 φ x t
  rw [dx2_def, dx2_def]
  have hshift : (fun y ↦ φ y t) = fun y ↦ φ (y + L) t := funext fun y ↦ (hφ_per t y).symm
  conv_rhs => rw [hshift]
  have hd : HasDerivAt (fun y ↦ φ (y + L) t) (deriv (fun y ↦ φ y t) (x + L)) x := by
    have hd0 : HasDerivAt (fun y ↦ φ y t) (deriv (fun y ↦ φ y t) (x + L)) (x + L) :=
      ((hφ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const) |>.differentiable
        one_ne_zero (x + L)).hasDerivAt
    exact (hd0.comp x ((hasDerivAt_id' x).add_const L)).congr_deriv (mul_one _)
  exact hd.deriv.symm

private lemma contDiff_dx2_slice {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t : ℝ) :
    ContDiff ℝ 1 (fun x ↦ dx2 φ x t) := by
  have h1 : (fun x ↦ dx2 φ x t) = fun x ↦ fderiv ℝ (Function.uncurry φ) (x, t) (1, 0) := by
    ext x
    have hfg := (hφ.differentiable two_ne_zero (x, t)).hasFDerivAt
    have hpair : HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
    have hd : HasDerivAt (Function.uncurry φ ∘ fun z ↦ (z, t))
        (fderiv ℝ (Function.uncurry φ) (x, t) (1, 0)) x :=
      hfg.comp_hasDerivAt x hpair
    rw [dx2_def]
    exact hd.deriv
  rw [h1]
  exact ((hφ.fderiv_right (m := 1) (by decide)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- Complete Liouville integrability of the shifted binomial hierarchy on $L$-periodic $C^2$
solutions of Hamilton's equations for $\bar{\mathcal{H}} = \bar{P}^2$. -/
theorem isLiouvilleIntegrable_shiftedBinomial {L a b c k : ℝ} {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution (shiftedBinomialHamiltonianDensity a b c k) φ π) :
    IsLiouvilleIntegrable L (shiftedBinomialChargeDensity a b c k) φ π := by
  have hinv : ∀ n m : ℕ, ∀ t : ℝ,
      functionalPoissonBracket L (shiftedBinomialChargeDensity a b c k n)
        (shiftedBinomialChargeDensity a b c k m) (fun y ↦ φ y t) (fun y ↦ π y t) = 0 := by
    intro n m t
    have hπ_cd : ContDiff ℝ 1 (fun y ↦ π y t) :=
      (hπ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
    have hv_eq : dx (fun y ↦ φ y t) = fun y ↦ dx2 φ y t := rfl
    have hv_cd : ContDiff ℝ 1 (dx (fun y ↦ φ y t)) := by
      rw [hv_eq]; exact contDiff_dx2_slice hφ t
    have hv_per : Function.Periodic (dx (fun y ↦ φ y t)) L := by
      rw [hv_eq]; exact periodic_dx2_of_periodic hφ hφ_per t
    exact shiftedBinomialChargeDensity_poissonBracket_eq_zero n m hπ_cd hv_cd (hπ_per t) hv_per
  refine ⟨fun n t ↦ ?_, hinv⟩
  exact deriv_chargeFunctional_eq_zero_of_involution
    (contDiff_shiftedBinomialChargeDensity a b c k n)
    (contDiff_shiftedBinomialChargeDensity a b c k 2)
    hφ hπ hφ_per hπ_per heom (hinv n 2) t

/-- Complete Liouville integrability of the unshifted binomial hierarchy on $L$-periodic $C^2$
solutions of Hamilton's equations for $\mathcal{H} = P^2$. -/
theorem isLiouvilleIntegrable_binomial {L a b c : ℝ} {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution (binomialHamiltonianDensity a b c) φ π) :
    IsLiouvilleIntegrable L (binomialChargeDensity a b c) φ π := by
  have heom' : IsHamiltonianEvolution (shiftedBinomialHamiltonianDensity a b c 0) φ π := by
    simpa [binomialHamiltonianDensity_def, shiftedBinomialHamiltonianDensity_def] using heom
  have heq : shiftedBinomialChargeDensity a b c 0 = binomialChargeDensity a b c := by
    ext n p; simp
  rw [← heq]
  exact isLiouvilleIntegrable_shiftedBinomial (k := 0) hφ hπ hφ_per hπ_per heom'

/-! ### 5. Affine Factorization of Shifted Binomial Densities -/

/-- Affine factorized density $K(u, v) = (c_1 u + c_2)(c_3 v + c_4)$. -/
def affineFactorizedDensity (c₁ c₂ c₃ c₄ u v : ℝ) : ℝ :=
  (c₁ * u + c₂) * (c₃ * v + c₄)

/-- Definitional unfolding of `affineFactorizedDensity`. -/
theorem affineFactorizedDensity_def (c₁ c₂ c₃ c₄ u v : ℝ) :
    affineFactorizedDensity c₁ c₂ c₃ c₄ u v = (c₁ * u + c₂) * (c₃ * v + c₄) := by
  unfold affineFactorizedDensity; rfl

/-- Shifted affine factorized density $\bar{K}(u, v) = (c_1 u + c_2)(c_3 v + c_4) + c_5$. -/
def shiftedAffineFactorizedDensity (c₁ c₂ c₃ c₄ c₅ u v : ℝ) : ℝ :=
  (c₁ * u + c₂) * (c₃ * v + c₄) + c₅

/-- Definitional unfolding of `shiftedAffineFactorizedDensity`. -/
theorem shiftedAffineFactorizedDensity_def (c₁ c₂ c₃ c₄ c₅ u v : ℝ) :
    shiftedAffineFactorizedDensity c₁ c₂ c₃ c₄ c₅ u v =
      (c₁ * u + c₂) * (c₃ * v + c₄) + c₅ := by
  unfold shiftedAffineFactorizedDensity; rfl

/-- Expanding $K = (c_1 u + c_2)(c_3 v + c_4)$ matches `shiftedBinomialVar` with
$a = c_1 c_4$, $b = c_2 c_3$, $c = c_1 c_3$, and $k = c_2 c_4$. -/
theorem affineFactorizedDensity_eq_shiftedBinomialVar (c₁ c₂ c₃ c₄ u v : ℝ) :
    affineFactorizedDensity c₁ c₂ c₃ c₄ u v =
      shiftedBinomialVar (c₁ * c₄) (c₂ * c₃) (c₁ * c₃) (c₂ * c₄) u v := by
  rw [affineFactorizedDensity_def, shiftedBinomialVar_def]
  ring

/-- If an unshifted affine product $(c_1 u + c_2)(c_3 v + c_4)$ coincides identically with
$\bar{P}(u, v) = c u v + a u + b v + k$, then $ab - ck = 0$. -/
theorem affineFactorizedDensity_discriminant_eq_zero {a b c k c₁ c₂ c₃ c₄ : ℝ}
    (h : ∀ u v : ℝ, affineFactorizedDensity c₁ c₂ c₃ c₄ u v = shiftedBinomialVar a b c k u v) :
    a * b - c * k = 0 := by
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp only [affineFactorizedDensity_def, shiftedBinomialVar_def, mul_zero, add_zero, zero_add,
    mul_one] at h00 h10 h01 h11
  have hk : k = c₂ * c₄ := h00.symm
  have ha : a = c₁ * c₄ := by linarith
  have hb : b = c₂ * c₃ := by linarith
  have hc : c = c₁ * c₃ := by linarith
  rw [ha, hb, hc, hk]
  ring

/-- Adding $c_5$ to $(c_1 u + c_2)(c_3 v + c_4)$ yields $ab - c(k + c_5) = -c c_5$. -/
theorem shiftedAffineFactorizedDensity_discriminant (c₁ c₂ c₃ c₄ c₅ : ℝ) :
    (c₁ * c₄) * (c₂ * c₃) - (c₁ * c₃) * (c₂ * c₄ + c₅) = -(c₁ * c₃) * c₅ := by
  ring

/-! ### 6. Dispersionless DNLS Systems and Reduction -/

/-- $\epsilon$-parameterized DNLS-I (Kaup–Newell) system:
$u_t = \epsilon u_{xx} + 2(u^2 v)_x$, $v_t = -\epsilon v_{xx} + 2(u v^2)_x$. -/
def IsParametricDNLSI (ε : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = ε * dx (fun y ↦ dx2 u y t) x + dx (fun y ↦ 2 * (u y t ^ 2 * v y t)) x ∧
    dt v x t = -ε * dx (fun y ↦ dx2 v y t) x + dx (fun y ↦ 2 * (u y t * v y t ^ 2)) x

/-- Definitional unfolding of `IsParametricDNLSI`. -/
theorem isParametricDNLSI_iff (ε : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsParametricDNLSI ε u v ↔
      ∀ x t : ℝ,
        dt u x t = ε * dx (fun y ↦ dx2 u y t) x + dx (fun y ↦ 2 * (u y t ^ 2 * v y t)) x ∧
        dt v x t = -ε * dx (fun y ↦ dx2 v y t) x + dx (fun y ↦ 2 * (u y t * v y t ^ 2)) x :=
  Iff.rfl

/-- Dispersionless DNLS-I system $u_t = 2(u^2 v)_x$, $v_t = 2(u v^2)_x$. -/
def IsDispersionlessDNLSI (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = dx (fun y ↦ 2 * (u y t ^ 2 * v y t)) x ∧
    dt v x t = dx (fun y ↦ 2 * (u y t * v y t ^ 2)) x

/-- Definitional unfolding of `IsDispersionlessDNLSI`. -/
theorem isDispersionlessDNLSI_iff (u v : ℝ → ℝ → ℝ) :
    IsDispersionlessDNLSI u v ↔
      ∀ x t : ℝ,
        dt u x t = dx (fun y ↦ 2 * (u y t ^ 2 * v y t)) x ∧
        dt v x t = dx (fun y ↦ 2 * (u y t * v y t ^ 2)) x :=
  Iff.rfl

/-- At $\epsilon = 0$, the Kaup–Newell DNLS-I system reduces to `IsDispersionlessDNLSI`. -/
theorem isParametricDNLSI_zero_iff (u v : ℝ → ℝ → ℝ) :
    IsParametricDNLSI 0 u v ↔ IsDispersionlessDNLSI u v := by
  simp [isParametricDNLSI_iff, isDispersionlessDNLSI_iff]

/-- $\epsilon$-parameterized DNLS-II (Chen–Lee–Liu) system:
$u_t = \epsilon u_{xx} + 2 u v u_x$, $v_t = -\epsilon v_{xx} + 2 u v v_x$. -/
def IsParametricDNLSII (ε : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = ε * dx (fun y ↦ dx2 u y t) x + 2 * u x t * v x t * dx2 u x t ∧
    dt v x t = -ε * dx (fun y ↦ dx2 v y t) x + 2 * u x t * v x t * dx2 v x t

/-- Definitional unfolding of `IsParametricDNLSII`. -/
theorem isParametricDNLSII_iff (ε : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsParametricDNLSII ε u v ↔
      ∀ x t : ℝ,
        dt u x t = ε * dx (fun y ↦ dx2 u y t) x + 2 * u x t * v x t * dx2 u x t ∧
        dt v x t = -ε * dx (fun y ↦ dx2 v y t) x + 2 * u x t * v x t * dx2 v x t :=
  Iff.rfl

/-- Dispersionless DNLS-II system $u_t = 2 u v u_x$, $v_t = 2 u v v_x$. -/
def IsDispersionlessDNLSII (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = 2 * u x t * v x t * dx2 u x t ∧
    dt v x t = 2 * u x t * v x t * dx2 v x t

/-- Definitional unfolding of `IsDispersionlessDNLSII`. -/
theorem isDispersionlessDNLSII_iff (u v : ℝ → ℝ → ℝ) :
    IsDispersionlessDNLSII u v ↔
      ∀ x t : ℝ,
        dt u x t = 2 * u x t * v x t * dx2 u x t ∧
        dt v x t = 2 * u x t * v x t * dx2 v x t :=
  Iff.rfl

/-- At $\epsilon = 0$, the Chen–Lee–Liu DNLS-II system reduces to `IsDispersionlessDNLSII`. -/
theorem isParametricDNLSII_zero_iff (u v : ℝ → ℝ → ℝ) :
    IsParametricDNLSII 0 u v ↔ IsDispersionlessDNLSII u v := by
  simp [isParametricDNLSII_iff, isDispersionlessDNLSII_iff]

/-- $\epsilon$-parameterized DNLS-III (Gerdjikov–Ivanov) system:
$u_t = \epsilon u_{xx} - 2 u^2 v_x + \frac{1}{2} u^3 v^2$,
$v_t = -\epsilon v_{xx} - 2 v^2 u_x - \frac{1}{2} u^2 v^3$. -/
def IsParametricDNLSIII (ε : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = ε * dx (fun y ↦ dx2 u y t) x - 2 * u x t ^ 2 * dx2 v x t +
        (1 / 2 : ℝ) * u x t ^ 3 * v x t ^ 2 ∧
    dt v x t = -ε * dx (fun y ↦ dx2 v y t) x - 2 * v x t ^ 2 * dx2 u x t -
        (1 / 2 : ℝ) * u x t ^ 2 * v x t ^ 3

/-- Definitional unfolding of `IsParametricDNLSIII`. -/
theorem isParametricDNLSIII_iff (ε : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsParametricDNLSIII ε u v ↔
      ∀ x t : ℝ,
        dt u x t = ε * dx (fun y ↦ dx2 u y t) x - 2 * u x t ^ 2 * dx2 v x t +
            (1 / 2 : ℝ) * u x t ^ 3 * v x t ^ 2 ∧
        dt v x t = -ε * dx (fun y ↦ dx2 v y t) x - 2 * v x t ^ 2 * dx2 u x t -
            (1 / 2 : ℝ) * u x t ^ 2 * v x t ^ 3 :=
  Iff.rfl

/-- Dispersionless DNLS-III system. -/
def IsDispersionlessDNLSIII (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = -2 * u x t ^ 2 * dx2 v x t + (1 / 2 : ℝ) * u x t ^ 3 * v x t ^ 2 ∧
    dt v x t = -2 * v x t ^ 2 * dx2 u x t - (1 / 2 : ℝ) * u x t ^ 2 * v x t ^ 3

/-- Definitional unfolding of `IsDispersionlessDNLSIII`. -/
theorem isDispersionlessDNLSIII_iff (u v : ℝ → ℝ → ℝ) :
    IsDispersionlessDNLSIII u v ↔
      ∀ x t : ℝ,
        dt u x t = -2 * u x t ^ 2 * dx2 v x t + (1 / 2 : ℝ) * u x t ^ 3 * v x t ^ 2 ∧
        dt v x t = -2 * v x t ^ 2 * dx2 u x t - (1 / 2 : ℝ) * u x t ^ 2 * v x t ^ 3 :=
  Iff.rfl

/-- At $\epsilon = 0$, the Gerdjikov–Ivanov DNLS-III system reduces to `IsDispersionlessDNLSIII`. -/
theorem isParametricDNLSIII_zero_iff (u v : ℝ → ℝ → ℝ) :
    IsParametricDNLSIII 0 u v ↔ IsDispersionlessDNLSIII u v := by
  simp [isParametricDNLSIII_iff, isDispersionlessDNLSIII_iff]

/-- Direct equivalence at $a = b = 0, c = 1$ between the binomial hydrodynamic equations and
dispersionless DNLS-I. -/
theorem isBinomialHydrodynamic_unit_iff_dispersionlessDNLSI (u v : ℝ → ℝ → ℝ) :
    IsBinomialHydrodynamic 0 0 1 u v ↔ IsDispersionlessDNLSI u v := by
  rw [isBinomialHydrodynamic_iff, isDispersionlessDNLSI_iff]
  refine forall₂_congr fun x t ↦ ?_
  have h1 : (fun y ↦ 2 * (binomialVar 0 0 1 (u y t) (v y t) * (1 * u y t + 0))) =
      fun y ↦ 2 * (u y t ^ 2 * v y t) := by
    ext y; rw [binomialVar_def]; ring
  have h2 : (fun y ↦ 2 * (binomialVar 0 0 1 (u y t) (v y t) * (1 * v y t + 0))) =
      fun y ↦ 2 * (u y t * v y t ^ 2) := by
    ext y; rw [binomialVar_def]; ring
  rw [h1, h2]

/-- Affine-shifted and moving-frame rescaled field $\tilde{u}(\xi, \tau) = u(x, t) + b/c$
with $x = \xi + \frac{2ab}{c^2}\tau$ and $t = \tau / c^2$. -/
@[expose] noncomputable def dnlsReductionFieldU (a b c : ℝ) (u : ℝ → ℝ → ℝ) (ξ τ : ℝ) : ℝ :=
  u (ξ + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) + b / c

/-- Affine-shifted and moving-frame rescaled field $\tilde{v}(\xi, \tau) = v(x, t) + a/c$
with $x = \xi + \frac{2ab}{c^2}\tau$ and $t = \tau / c^2$. -/
@[expose] noncomputable def dnlsReductionFieldV (a b c : ℝ) (v : ℝ → ℝ → ℝ) (ξ τ : ℝ) : ℝ :=
  v (ξ + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) + a / c

/-- Definitional unfolding of `dnlsReductionFieldU`. -/
theorem dnlsReductionFieldU_def (a b c : ℝ) (u : ℝ → ℝ → ℝ) (ξ τ : ℝ) :
    dnlsReductionFieldU a b c u ξ τ = u (ξ + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) + b / c := rfl

/-- Definitional unfolding of `dnlsReductionFieldV`. -/
theorem dnlsReductionFieldV_def (a b c : ℝ) (v : ℝ → ℝ → ℝ) (ξ τ : ℝ) :
    dnlsReductionFieldV a b c v ξ τ = v (ξ + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) + a / c := rfl

private lemma dnlsReduction_dt_eq {a b c : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (shift : ℝ) (ξ τ : ℝ) :
    dt (fun ξ' τ' ↦ f (ξ' + 2 * a * b / c ^ 2 * τ') (τ' / c ^ 2) + shift) ξ τ =
      (2 * a * b / c ^ 2) * dx2 f (ξ + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) +
        (1 / c ^ 2) * dt f (ξ + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) := by
  let x := ξ + 2 * a * b / c ^ 2 * τ
  let t := τ / c ^ 2
  have hfg := (hf.differentiable one_ne_zero (x, t)).hasFDerivAt
  have hpair_x : HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
  have hpair_t : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have hd_x : HasDerivAt (Function.uncurry f ∘ fun z ↦ (z, t))
      (fderiv ℝ (Function.uncurry f) (x, t) (1, 0)) x :=
    hfg.comp_hasDerivAt x hpair_x
  have hd_t : HasDerivAt (Function.uncurry f ∘ fun s ↦ (x, s))
      (fderiv ℝ (Function.uncurry f) (x, t) (0, 1)) t :=
    hfg.comp_hasDerivAt t hpair_t
  have h1 : HasDerivAt (fun τ' : ℝ ↦ ξ + 2 * a * b / c ^ 2 * τ') (2 * a * b / c ^ 2) τ := by
    have h0 := HasDerivAt.const_add ξ ((hasDerivAt_id' τ).const_mul (2 * a * b / c ^ 2))
    convert h0 using 1
    ring
  have h2 : HasDerivAt (fun τ' : ℝ ↦ τ' / c ^ 2) (1 / c ^ 2) τ := by
    simpa using (hasDerivAt_id' τ).div_const (c ^ 2)
  have hpath : HasDerivAt (fun τ' : ℝ ↦ (ξ + 2 * a * b / c ^ 2 * τ', τ' / c ^ 2))
      (2 * a * b / c ^ 2, 1 / c ^ 2) τ := h1.prodMk h2
  have hcomp0 : HasDerivAt (fun τ' ↦ f (ξ + 2 * a * b / c ^ 2 * τ') (τ' / c ^ 2))
      (fderiv ℝ (Function.uncurry f) (x, t) (2 * a * b / c ^ 2, 1 / c ^ 2)) τ := by
    simpa [Function.comp_def] using hfg.comp_hasDerivAt τ hpath
  have hcomp : HasDerivAt
      (fun τ' ↦ f (ξ + 2 * a * b / c ^ 2 * τ') (τ' / c ^ 2) + shift)
      (fderiv ℝ (Function.uncurry f) (x, t) (2 * a * b / c ^ 2, 1 / c ^ 2)) τ :=
    HasDerivAt.add_const shift hcomp0
  have hvec : (2 * a * b / c ^ 2, 1 / c ^ 2) =
      (2 * a * b / c ^ 2) • ((1 : ℝ), (0 : ℝ)) + (1 / c ^ 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [dt_def, dx2_def, dt_def, hcomp.deriv, hvec, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ← hd_x.deriv, ← hd_t.deriv]
  rfl

private lemma dx_linear_combo_shift {F g : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g)
    (α β δ C ξ : ℝ) :
    dx (fun ξ' ↦ α * F (ξ' + δ) + β * g (ξ' + δ) + C) ξ =
      α * dx F (ξ + δ) + β * dx g (ξ + δ) := by
  have hdF : HasDerivAt (fun ξ' ↦ F (ξ' + δ)) (dx F (ξ + δ)) ξ := by
    have hd0 : HasDerivAt F (deriv F (ξ + δ)) (ξ + δ) :=
      (hF.differentiable one_ne_zero (ξ + δ)).hasDerivAt
    rw [dx_def]
    exact (hd0.comp ξ ((hasDerivAt_id' ξ).add_const δ)).congr_deriv (mul_one _)
  have hdg : HasDerivAt (fun ξ' ↦ g (ξ' + δ)) (dx g (ξ + δ)) ξ := by
    have hd0 : HasDerivAt g (deriv g (ξ + δ)) (ξ + δ) :=
      (hg.differentiable one_ne_zero (ξ + δ)).hasDerivAt
    rw [dx_def]
    exact (hd0.comp ξ ((hasDerivAt_id' ξ).add_const δ)).congr_deriv (mul_one _)
  have htot := HasDerivAt.add_const C (HasDerivAt.add (hdF.const_mul α) (hdg.const_mul β))
  rw [dx_def]
  exact htot.deriv

/-- Equivalence between the binomial hydrodynamic system `\eqref{binomequations}` (with $c \ne 0$)
and the dispersionless DNLS-I system for $(\tilde{u}, \tilde{v})$ under the affine field shift
$\tilde{u} = u + b/c$, $\tilde{v} = v + a/c$, moving frame $\xi = x - 2ab t$, and rescaled time
$\tau = c^2 t$. -/
theorem isBinomialHydrodynamic_iff_isDispersionlessDNLSI_reduction {a b c : ℝ} (hc : c ≠ 0)
    {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    IsBinomialHydrodynamic a b c u v ↔
      IsDispersionlessDNLSI (dnlsReductionFieldU a b c u) (dnlsReductionFieldV a b c v) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hdxU : ∀ ξ τ,
      dx (fun ξ' ↦ 2 * (dnlsReductionFieldU a b c u ξ' τ ^ 2 *
          dnlsReductionFieldV a b c v ξ' τ)) ξ =
        (2 * a * b / c ^ 2) * dx2 u (ξ + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) +
          (1 / c ^ 2) * dx (fun y ↦ 2 * (binomialVar a b c (u y (τ / c ^ 2)) (v y (τ / c ^ 2)) *
            (c * u y (τ / c ^ 2) + b))) (ξ + 2 * a * b / c ^ 2 * τ) := by
    intro ξ τ
    have hu_t : ContDiff ℝ 1 (fun y ↦ u y (τ / c ^ 2)) :=
      hu.comp (contDiff_id.prodMk contDiff_const)
    have hv_t : ContDiff ℝ 1 (fun y ↦ v y (τ / c ^ 2)) :=
      hv.comp (contDiff_id.prodMk contDiff_const)
    have hF_t : ContDiff ℝ 1 (fun y ↦ 2 * (binomialVar a b c (u y (τ / c ^ 2)) (v y (τ / c ^ 2)) *
        (c * u y (τ / c ^ 2) + b))) :=
      contDiff_const.mul (((contDiff_binomialVar a b c).comp (hu_t.prodMk hv_t)).mul
        ((contDiff_const.mul hu_t).add contDiff_const))
    have hfun : (fun ξ' ↦
        2 * (dnlsReductionFieldU a b c u ξ' τ ^ 2 * dnlsReductionFieldV a b c v ξ' τ)) =
        fun ξ' ↦ (1 / c ^ 2) *
          (2 * (binomialVar a b c (u (ξ' + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2))
              (v (ξ' + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2)) *
            (c * u (ξ' + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) + b))) +
          (2 * a * b / c ^ 2) * u (ξ' + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) +
          2 * a * b ^ 2 / c ^ 3 := by
      ext ξ'; rw [dnlsReductionFieldU_def, dnlsReductionFieldV_def, binomialVar_def]
      field_simp [hc]; ring
    rw [hfun, dx_linear_combo_shift hF_t hu_t, dx2_def]
    simp only [dx_def]
    ring
  have hdxV : ∀ ξ τ,
      dx (fun ξ' ↦ 2 * (dnlsReductionFieldU a b c u ξ' τ *
          dnlsReductionFieldV a b c v ξ' τ ^ 2)) ξ =
        (2 * a * b / c ^ 2) * dx2 v (ξ + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) +
          (1 / c ^ 2) * dx (fun y ↦ 2 * (binomialVar a b c (u y (τ / c ^ 2)) (v y (τ / c ^ 2)) *
            (c * v y (τ / c ^ 2) + a))) (ξ + 2 * a * b / c ^ 2 * τ) := by
    intro ξ τ
    have hu_t : ContDiff ℝ 1 (fun y ↦ u y (τ / c ^ 2)) :=
      hu.comp (contDiff_id.prodMk contDiff_const)
    have hv_t : ContDiff ℝ 1 (fun y ↦ v y (τ / c ^ 2)) :=
      hv.comp (contDiff_id.prodMk contDiff_const)
    have hF_t : ContDiff ℝ 1 (fun y ↦ 2 * (binomialVar a b c (u y (τ / c ^ 2)) (v y (τ / c ^ 2)) *
        (c * v y (τ / c ^ 2) + a))) :=
      contDiff_const.mul (((contDiff_binomialVar a b c).comp (hu_t.prodMk hv_t)).mul
        ((contDiff_const.mul hv_t).add contDiff_const))
    have hfun : (fun ξ' ↦
        2 * (dnlsReductionFieldU a b c u ξ' τ * dnlsReductionFieldV a b c v ξ' τ ^ 2)) =
        fun ξ' ↦ (1 / c ^ 2) *
          (2 * (binomialVar a b c (u (ξ' + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2))
              (v (ξ' + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2)) *
            (c * v (ξ' + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) + a))) +
          (2 * a * b / c ^ 2) * v (ξ' + 2 * a * b / c ^ 2 * τ) (τ / c ^ 2) +
          2 * a ^ 2 * b / c ^ 3 := by
      ext ξ'; rw [dnlsReductionFieldU_def, dnlsReductionFieldV_def, binomialVar_def]
      field_simp [hc]; ring
    rw [hfun, dx_linear_combo_shift hF_t hv_t, dx2_def]
    simp only [dx_def]
    ring
  constructor
  · intro hbinom ξ τ
    change dt (fun ξ' τ' ↦ u (ξ' + 2 * a * b / c ^ 2 * τ') (τ' / c ^ 2) + b / c) ξ τ = _ ∧
      dt (fun ξ' τ' ↦ v (ξ' + 2 * a * b / c ^ 2 * τ') (τ' / c ^ 2) + a / c) ξ τ = _
    rw [dnlsReduction_dt_eq hu (b / c) ξ τ, dnlsReduction_dt_eq hv (a / c) ξ τ, hdxU ξ τ, hdxV ξ τ,
      (hbinom _ _).1, (hbinom _ _).2]
    exact ⟨rfl, rfl⟩
  · intro hdnls x t
    let τ := c ^ 2 * t
    let ξ := x - 2 * a * b * t
    have hx : ξ + 2 * a * b / c ^ 2 * τ = x := by dsimp [ξ, τ]; field_simp [hc2]; ring
    have ht : τ / c ^ 2 = t := by dsimp [τ]; field_simp [hc2]
    have h1 : dt (fun ξ' τ' ↦ u (ξ' + 2 * a * b / c ^ 2 * τ') (τ' / c ^ 2) + b / c) ξ τ =
        dx (fun ξ' ↦ 2 * (dnlsReductionFieldU a b c u ξ' τ ^ 2 * dnlsReductionFieldV a b c v ξ' τ))
          ξ := (hdnls ξ τ).1
    have h2 : dt (fun ξ' τ' ↦ v (ξ' + 2 * a * b / c ^ 2 * τ') (τ' / c ^ 2) + a / c) ξ τ =
        dx (fun ξ' ↦ 2 * (dnlsReductionFieldU a b c u ξ' τ * dnlsReductionFieldV a b c v ξ' τ ^ 2))
          ξ := (hdnls ξ τ).2
    rw [dnlsReduction_dt_eq hu (b / c) ξ τ, hdxU ξ τ, hx, ht] at h1
    rw [dnlsReduction_dt_eq hv (a / c) ξ τ, hdxV ξ τ, hx, ht] at h2
    refine ⟨mul_left_cancel₀ (one_div_ne_zero hc2) (by linarith),
      mul_left_cancel₀ (one_div_ne_zero hc2) (by linarith)⟩

/-- Forward corollary: any $C^1$ solution of `\eqref{binomequations}` with $c \ne 0$ reduces to a
solution of dispersionless DNLS-I. -/
theorem isDispersionlessDNLSI_of_isBinomialHydrodynamic {a b c : ℝ} (hc : c ≠ 0)
    {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hbinom : IsBinomialHydrodynamic a b c u v) :
    IsDispersionlessDNLSI (dnlsReductionFieldU a b c u) (dnlsReductionFieldV a b c v) :=
  (isBinomialHydrodynamic_iff_isDispersionlessDNLSI_reduction hc hu hv).mp hbinom

end Papers.arxiv_2608_11179
