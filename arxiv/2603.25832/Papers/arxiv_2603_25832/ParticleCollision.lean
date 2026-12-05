module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Ilin, Jingwei Hu, "A Neural
   Score-Based Particle Method for the Vlasov-Maxwell-Landau System", arXiv:2603.25832 (v1),
   https://arxiv.org/abs/2603.25832v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25832.Kernels
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Score-Based Particle Collision Force, Conservation Laws, Diagnostics, and ISM

Discrete particle-in-cell (PIC) Landau collision operator, conservation and entropy dissipation
theorems, semi-discrete electromagnetic energy balance, diagnostic functionals, and implicit score
matching (ISM) with Hutchinson's Rademacher trace estimator for the Vlasov--Maxwell--Landau
(VML) system on $\mathbb{R} \times \mathbb{R}^d$:
1. The discrete pairwise Landau collision force $U^\eta(x_p, v_p)$ and its weak symmetrized
   bilinear identity obtained by swapping particle indices $p \leftrightarrow q$.
2. Exact discrete conservation of total momentum $\sum_p w_p U^\eta(x_p, v_p) = 0$ and kinetic
   energy $\sum_p w_p \langle v_p, U^\eta(x_p, v_p) \rangle = 0$, together with non-positive
   estimated entropy dissipation
   $-\nu \sum_p w_p \langle s(x_p, v_p), U^\eta(x_p, v_p) \rangle \le 0$.
3. Discrete PIC kinetic, electric, magnetic, and total energies, estimated entropy production
   $\dot{\mathcal{H}}$, symmetric B-spline charge/current deposition and field interpolation,
   the adjoint duality
   $\sum_p w_p \langle v_p, E(x_p) \rangle = \eta \sum_j \langle E_j, J_j \rangle$,
   and semi-discrete total energy conservation $\frac{d}{dt}\mathcal{E}(t) = 0$.
4. The velocity divergence $\nabla_v \cdot s(x, v)$, empirical ISM loss $\mathcal{L}$, quadratic
   error expansion and Hyvärinen integration-by-parts equivalence, and exact unbiasedness of
   Hutchinson's Rademacher trace estimator over $\{\pm 1\}^d$.
5. Concrete 2-particle non-vacuity verification in $d = 3$ demonstrating a strictly nonzero
   collision force for an anisotropic Gaussian score while preserving momentum and kinetic energy
   and strictly dissipating estimated entropy.

## Main declarations
* `discreteCollisionForce`, `discreteCollisionForce_def`, `weak_collision_symmetrized`
* `discreteCollisionForce_momentum_consv`, `discreteCollisionForce_energy_consv`,
  `discreteCollisionForce_entropy_dissipation`
* `discreteKineticEnergy`, `discreteElectricEnergy`, `discreteMagneticEnergy`,
  `discreteTotalEnergy`, `estimatedEntropyProduction`, `estimatedEntropyProduction_nonneg`
* `depositCharge`, `depositCurrent`, `interpolateField`,
  `sum_particle_dot_interpolateField_eq`, `semiDiscrete_totalEnergy_deriv_eq_zero`
* `velDivergence`, `ismEmpiricalLoss`, `ism_quadratic_expansion`, `ism_ibp_cross_term`,
  `ism_expected_sq_error_eq`, `rademacherVec`, `hutchinson_rademacher_trace_eq`

## Source correspondence
* Reference: V. Ilin and J. Hu, `arXiv:2603.25832v1`, `sections/background-method.tex` and
  `main_journal.tex`.
* `\eqref{eq:Landau_particle}` — discrete pairwise collision force `discreteCollisionForce`.
* `\eqref{eq:deposit}`--`\eqref{eq:interpolate}` — symmetric B-spline deposition `depositCharge`,
  `depositCurrent` and field interpolation `interpolateField`.
* `\eqref{eq:D_symmetrized}` — weak symmetrized identity `weak_collision_symmetrized`.
* `\label{thm:collision}` — discrete momentum conservation
  `discreteCollisionForce_momentum_consv`, discrete kinetic energy conservation
  `discreteCollisionForce_energy_consv`, and discrete entropy dissipation
  `discreteCollisionForce_entropy_dissipation`.
* `\label{remark-cons}` — particle-grid inner product duality
  `sum_particle_dot_interpolateField_eq` and semi-discrete total energy conservation
  `semiDiscrete_totalEnergy_deriv_eq_zero`.
* `\eqref{eq:ism_ibp}`--`\eqref{eq:hutchinson}` — velocity divergence `velDivergence`,
  empirical ISM loss `ismEmpiricalLoss`, ISM expected squared error identity
  `ism_expected_sq_error_eq`, and Hutchinson Rademacher trace identity
  `hutchinson_rademacher_trace_eq`.
* `\eqref{eq:diagnostics}`--`\eqref{eq:entropy_production}` — discrete energy diagnostics
  `discreteKineticEnergy`, `discreteElectricEnergy`, `discreteMagneticEnergy`,
  `discreteTotalEnergy`, and entropy production `estimatedEntropyProduction` with
  `estimatedEntropyProduction_nonneg`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2603_25832

open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Discrete PIC Landau collision force and weak symmetrized identity -/

section CollisionForce

/-- Discrete particle-in-cell Landau collision force
$U^\eta(x_p, v_p) = \sum_q w_q \psi_\eta(x_p - x_q) A(v_p - v_q)[s(x_p, v_p) - s(x_q, v_q)]$
on `EuclideanSpace ℝ (Fin d)`. -/
def discreteCollisionForce {ι : Type*} [Fintype ι] {d : ℕ} (γ η : ℝ)
    (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ι) : EuclideanSpace ℝ (Fin d) :=
  ∑ q : ι, (w q * hatKernel η (x p - x q)) •
    landauKernelApply γ (v p - v q) (s (x p) (v p) - s (x q) (v q))

/-- Definitional unfolding of `discreteCollisionForce`. -/
lemma discreteCollisionForce_def {ι : Type*} [Fintype ι] {d : ℕ} (γ η : ℝ)
    (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ι) :
    discreteCollisionForce γ η x v w s p =
      ∑ q : ι, (w q * hatKernel η (x p - x q)) •
        landauKernelApply γ (v p - v q) (s (x p) (v p) - s (x q) (v q)) := rfl

/-- Vanishing of `discreteCollisionForce` when the score function is identically zero. -/
@[simp] lemma discreteCollisionForce_zero_score {ι : Type*} [Fintype ι] {d : ℕ} (γ η : ℝ)
    (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (p : ι) :
    discreteCollisionForce γ η x v w (fun _ _ ↦ 0) p = 0 := by
  simp [discreteCollisionForce]

/-- Weak symmetrized collision identity obtained by exchanging particle indices
$p \leftrightarrow q$ and averaging:
$\nu \sum_p w_p \langle \phi(x_p, v_p), U^\eta(x_p, v_p) \rangle =
\frac{\nu}{2} \sum_{p, q} w_p w_q \psi_\eta(x_p - x_q)
\langle \phi(x_p, v_p) - \phi(x_q, v_q), A(v_p - v_q)[s(x_p, v_p) - s(x_q, v_q)] \rangle$. -/
theorem weak_collision_symmetrized {ι : Type*} [Fintype ι] {d : ℕ} (γ ν η : ℝ)
    (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (s ϕ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ν * ∑ p : ι, w p * ⟪ϕ (x p) (v p), discreteCollisionForce γ η x v w s p⟫_ℝ =
      (ν / 2) * ∑ p : ι, ∑ q : ι,
        (w p * w q * hatKernel η (x p - x q)) *
          ⟪ϕ (x p) (v p) - ϕ (x q) (v q),
            landauKernelApply γ (v p - v q) (s (x p) (v p) - s (x q) (v q))⟫_ℝ := by
  let term : ι → ι → ℝ := fun p q ↦
    (w p * w q * hatKernel η (x p - x q)) *
      ⟪ϕ (x p) (v p), landauKernelApply γ (v p - v q) (s (x p) (v p) - s (x q) (v q))⟫_ℝ
  have hraw : ∑ p : ι, w p * ⟪ϕ (x p) (v p), discreteCollisionForce γ η x v w s p⟫_ℝ =
      ∑ p : ι, ∑ q : ι, term p q := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [discreteCollisionForce_def, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_smul_right]; dsimp [term]; ring
  have hanti : ∀ p q : ι, term q p =
      -(w p * w q * hatKernel η (x p - x q)) *
        ⟪ϕ (x q) (v q), landauKernelApply γ (v p - v q) (s (x p) (v p) - s (x q) (v q))⟫_ℝ := by
    intro p q; dsimp [term]
    have hA : landauKernelApply γ (v q - v p) (s (x q) (v q) - s (x p) (v p)) =
        -landauKernelApply γ (v p - v q) (s (x p) (v p) - s (x q) (v q)) := by
      rw [← neg_sub (v p) (v q), landauKernelApply_neg, ← neg_sub (s (x p) (v p)),
        ← zero_sub (s (x p) (v p) - s (x q) (v q)), landauKernelApply_sub,
        landauKernelApply_zero_right, zero_sub]
    rw [hatKernel_sub_symm η (x q) (x p), hA, inner_neg_right]; ring
  have hpair : (∑ p : ι, ∑ q : ι, term p q) + (∑ p : ι, ∑ q : ι, term q p) =
      ∑ p : ι, ∑ q : ι, (w p * w q * hatKernel η (x p - x q)) *
        ⟪ϕ (x p) (v p) - ϕ (x q) (v q),
          landauKernelApply γ (v p - v q) (s (x p) (v p) - s (x q) (v q))⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hanti p q, inner_sub_left]; dsimp [term]; ring
  have hdouble : 2 * ∑ p : ι, ∑ q : ι, term p q =
      (∑ p : ι, ∑ q : ι, term p q) + (∑ p : ι, ∑ q : ι, term q p) := by
    conv_lhs => rw [two_mul]
    congr 1; exact Finset.sum_comm
  rw [hraw]
  calc
    ν * ∑ p : ι, ∑ q : ι, term p q = (ν / 2) * (2 * ∑ p : ι, ∑ q : ι, term p q) := by ring
    _ = (ν / 2) * ((∑ p : ι, ∑ q : ι, term p q) + (∑ p : ι, ∑ q : ι, term q p)) := by
      rw [hdouble]
    _ = _ := by rw [hpair]

end CollisionForce

/-! ### 2. Discrete momentum conservation, energy conservation, and entropy dissipation -/

section CollisionConservation

/-- Exact discrete momentum conservation $\sum_p w_p U^\eta(x_p, v_p) = 0$ for any score
approximation $s(x, v)$. -/
theorem discreteCollisionForce_momentum_consv {ι : Type*} [Fintype ι] {d : ℕ} (γ η : ℝ)
    (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∑ p : ι, w p • discreteCollisionForce γ η x v w s p = 0 := by
  refine ext_inner_right ℝ fun c ↦ ?_
  rw [inner_zero_left, sum_inner]
  have hrew : ∑ p : ι, ⟪w p • discreteCollisionForce γ η x v w s p, c⟫_ℝ =
      1 * ∑ p : ι, w p * ⟪c, discreteCollisionForce γ η x v w s p⟫_ℝ := by
    rw [one_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_smul_left, conj_trivial, real_inner_comm]
  rw [hrew, weak_collision_symmetrized γ 1 η x v w s (fun _ _ ↦ c)]
  simp

/-- Exact discrete kinetic energy conservation
$\sum_p w_p \langle v_p, U^\eta(x_p, v_p) \rangle = 0$ for any score approximation $s(x, v)$,
following from radial annihilation $A(v_p - v_q)(v_p - v_q) = 0$. -/
theorem discreteCollisionForce_energy_consv {ι : Type*} [Fintype ι] {d : ℕ} (γ η : ℝ)
    (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∑ p : ι, w p * ⟪v p, discreteCollisionForce γ η x v w s p⟫_ℝ = 0 := by
  have hrew : ∑ p : ι, w p * ⟪v p, discreteCollisionForce γ η x v w s p⟫_ℝ =
      1 * ∑ p : ι, w p * ⟪v p, discreteCollisionForce γ η x v w s p⟫_ℝ := (one_mul _).symm
  rw [hrew, weak_collision_symmetrized γ 1 η x v w s (fun _ vel ↦ vel)]
  simp

/-- Discrete estimated entropy dissipation
$-\nu \sum_p w_p \langle s(x_p, v_p), U^\eta(x_p, v_p) \rangle \le 0$ for any score
approximation $s(x, v)$, collision frequency $\nu \ge 0$, kernel width $\eta \ge 0$, and
nonnegative particle weights $w_p \ge 0$. -/
theorem discreteCollisionForce_entropy_dissipation {ι : Type*} [Fintype ι] {d : ℕ}
    {γ ν η : ℝ} (hν : 0 ≤ ν) (hη : 0 ≤ η) (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d))
    {w : ι → ℝ} (hw : ∀ p, 0 ≤ w p)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    -(ν * ∑ p : ι, w p * ⟪s (x p) (v p), discreteCollisionForce γ η x v w s p⟫_ℝ) ≤ 0 := by
  rw [weak_collision_symmetrized γ ν η x v w s s, neg_nonpos]
  refine mul_nonneg (div_nonneg hν (by norm_num)) ?_
  refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (hw p) (hw q)) (hatKernel_nonneg hη _))
    (inner_landauKernelApply_nonneg γ _ _)

end CollisionConservation

/-! ### 3. Discrete diagnostics and semi-discrete total energy conservation -/

section DiagnosticsAndSemiDiscrete

/-- Discrete particle kinetic energy $\mathcal{E}_K = \frac{1}{2} \sum_p w_p \|v_p\|^2$. -/
def discreteKineticEnergy {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : ι, w p * ‖v p‖ ^ 2

/-- Discrete grid electric field energy $\mathcal{E}_E = \frac{\eta}{2} \sum_j \|E_j\|^2$. -/
def discreteElectricEnergy {J : Type*} [Fintype J] {d : ℕ}
    (η : ℝ) (Egrid : J → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (η / 2) * ∑ j : J, ‖Egrid j‖ ^ 2

/-- Discrete grid magnetic field energy $\mathcal{E}_B = \frac{\eta}{2} \sum_j \|B_j\|^2$. -/
def discreteMagneticEnergy {J : Type*} [Fintype J] {d : ℕ}
    (η : ℝ) (Bgrid : J → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (η / 2) * ∑ j : J, ‖Bgrid j‖ ^ 2

/-- Discrete total Vlasov--Maxwell--Landau energy
$\mathcal{E} = \mathcal{E}_K + \mathcal{E}_E + \mathcal{E}_B$. -/
def discreteTotalEnergy {ι J : Type*} [Fintype ι] [Fintype J] {d : ℕ}
    (η : ℝ) (w : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d))
    (Egrid Bgrid : J → EuclideanSpace ℝ (Fin d)) : ℝ :=
  discreteKineticEnergy w v + discreteElectricEnergy η Egrid + discreteMagneticEnergy η Bgrid

/-- Discrete estimated entropy production
$\dot{\mathcal{H}} = \sum_p w_p \langle s(x_p, v_p), U^\eta(x_p, v_p) \rangle$. -/
def estimatedEntropyProduction {ι : Type*} [Fintype ι] {d : ℕ}
    (γ η : ℝ) (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p : ι, w p * ⟪s (x p) (v p), discreteCollisionForce γ η x v w s p⟫_ℝ

/-- Nonnegativity $\dot{\mathcal{H}} \ge 0$ of the discrete estimated entropy production for
$\eta \ge 0$ and $w_p \ge 0$. -/
theorem estimatedEntropyProduction_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    {γ η : ℝ} (hη : 0 ≤ η) (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d))
    {w : ι → ℝ} (hw : ∀ p, 0 ≤ w p)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ estimatedEntropyProduction γ η x v w s := by
  have h := discreteCollisionForce_entropy_dissipation (γ := γ) zero_le_one hη x v hw s
  simpa [estimatedEntropyProduction] using h

/-- Particle-to-grid charge deposition $\rho_j = \sum_p w_p \psi_\eta(x_j - x_p)$. -/
def depositCharge {ι J : Type*} [Fintype ι]
    (η : ℝ) (xgrid : J → ℝ) (x : ι → ℝ) (w : ι → ℝ) (j : J) : ℝ :=
  ∑ p : ι, w p * hatKernel η (xgrid j - x p)

/-- Particle-to-grid current deposition
$J_j = \sum_p w_p \psi_\eta(x_j - x_p) v_p$. -/
def depositCurrent {ι J : Type*} [Fintype ι] {d : ℕ}
    (η : ℝ) (xgrid : J → ℝ) (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d))
    (w : ι → ℝ) (j : J) : EuclideanSpace ℝ (Fin d) :=
  ∑ p : ι, (w p * hatKernel η (xgrid j - x p)) • v p

/-- Grid-to-particle field interpolation
$F(x_p) = \eta \sum_j \psi_\eta(x_p - x_j) F_j$. -/
def interpolateField {J : Type*} [Fintype J] {d : ℕ}
    (η : ℝ) (xgrid : J → ℝ) (Fgrid : J → EuclideanSpace ℝ (Fin d))
    (pos : ℝ) : EuclideanSpace ℝ (Fin d) :=
  η • ∑ j : J, hatKernel η (pos - xgrid j) • Fgrid j

/-- Symmetric deposition-interpolation adjoint identity: using the same even kernel $\psi_\eta$
for grid-to-particle interpolation and particle-to-grid current deposition yields
$\sum_p w_p \langle v_p, E(x_p) \rangle = \eta \sum_j \langle E_j, J_j \rangle$. -/
theorem sum_particle_dot_interpolateField_eq {ι J : Type*} [Fintype ι] [Fintype J] {d : ℕ}
    (η : ℝ) (xgrid : J → ℝ) (Egrid : J → EuclideanSpace ℝ (Fin d))
    (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) :
    ∑ p : ι, w p * ⟪v p, interpolateField η xgrid Egrid (x p)⟫_ℝ =
      η * ∑ j : J, ⟪Egrid j, depositCurrent η xgrid x v w j⟫_ℝ := by
  have hlhs : ∑ p : ι, w p * ⟪v p, interpolateField η xgrid Egrid (x p)⟫_ℝ =
      ∑ p : ι, ∑ j : J,
        η * ((w p * hatKernel η (xgrid j - x p)) * ⟪Egrid j, v p⟫_ℝ) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [interpolateField, inner_smul_right, inner_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, hatKernel_sub_symm η (x p) (xgrid j), real_inner_comm (v p) (Egrid j)]
    ring
  have hrhs : η * ∑ j : J, ⟪Egrid j, depositCurrent η xgrid x v w j⟫_ℝ =
      ∑ j : J, ∑ p : ι,
        η * ((w p * hatKernel η (xgrid j - x p)) * ⟪Egrid j, v p⟫_ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [depositCurrent, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_smul_right]
  rw [hlhs, hrhs]
  exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)

/-- Semi-discrete total energy conservation for the coupled Vlasov--Maxwell--Landau PIC ODEs:
when particle velocities evolve under Lorentz plus Landau collision forces and the grid
electromagnetic energy satisfies $\frac{d}{dt}(\mathcal{E}_E + \mathcal{E}_B) =
-\eta \sum_j \langle E_j, J_j \rangle$, the total energy $\mathcal{E}(t)$ has zero time
derivative. -/
theorem semiDiscrete_totalEnergy_deriv_eq_zero {ι J : Type*} [Fintype ι] [Fintype J]
    (γ ν η : ℝ) (xgrid : J → ℝ) (w : ι → ℝ)
    (s : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : ℝ → ι → ℝ) (v : ℝ → ι → EuclideanSpace ℝ (Fin 3))
    (Egrid Bgrid : ℝ → J → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hv : ∀ p : ι, HasDerivAt (fun τ ↦ v τ p)
      (interpolateField η xgrid (Egrid t) (x t p) +
        cross3 (v t p) (interpolateField η xgrid (Bgrid t) (x t p)) -
        ν • discreteCollisionForce γ η (x t) (v t) w (s t) p) t)
    (hem : HasDerivAt
      (fun τ ↦ discreteElectricEnergy η (Egrid τ) + discreteMagneticEnergy η (Bgrid τ))
      (-η * ∑ j : J, ⟪Egrid t j, depositCurrent η xgrid (x t) (v t) w j⟫_ℝ) t) :
    HasDerivAt (fun τ ↦ discreteTotalEnergy η w (v τ) (Egrid τ) (Bgrid τ)) 0 t := by
  let F : ι → EuclideanSpace ℝ (Fin 3) := fun p ↦
    interpolateField η xgrid (Egrid t) (x t p) +
      cross3 (v t p) (interpolateField η xgrid (Bgrid t) (x t p)) -
      ν • discreteCollisionForce γ η (x t) (v t) w (s t) p
  have hkin_term : ∀ p : ι,
      HasDerivAt (fun τ ↦ w p * ‖v τ p‖ ^ 2) (2 * (w p * ⟪v t p, F p⟫_ℝ)) t := by
    intro p
    have hinner := HasDerivAt.inner ℝ (hv p) (hv p)
    rw [real_inner_comm (F p) (v t p), ← two_mul] at hinner
    have hmul := hinner.const_mul (w p)
    have hfun : (fun y ↦ w p * ⟪v y p, v y p⟫_ℝ) = (fun τ ↦ w p * ‖v τ p‖ ^ 2) :=
      funext fun τ ↦ by rw [real_inner_self_eq_norm_sq]
    rw [hfun] at hmul
    convert hmul using 1
    rw [real_inner_comm (v t p) (F p)]
    ring
  have hkin : HasDerivAt (fun τ ↦ discreteKineticEnergy w (v τ))
      (∑ p : ι, w p * ⟪v t p, F p⟫_ℝ) t := by
    convert (HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦ hkin_term p).const_mul (1 / 2 : ℝ) using 2
    · simp [discreteKineticEnergy]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hkin_val : ∑ p : ι, w p * ⟪v t p, F p⟫_ℝ =
      η * ∑ j : J, ⟪Egrid t j, depositCurrent η xgrid (x t) (v t) w j⟫_ℝ := by
    have hsplit : ∑ p : ι, w p * ⟪v t p, F p⟫_ℝ =
        (∑ p : ι, w p * ⟪v t p, interpolateField η xgrid (Egrid t) (x t p)⟫_ℝ) -
          ν * (∑ p : ι, w p * ⟪v t p, discreteCollisionForce γ η (x t) (v t) w (s t) p⟫_ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [F]
      rw [inner_sub_right, inner_add_right, inner_cross3_left, add_zero, inner_smul_right]; ring
    rw [hsplit, discreteCollisionForce_energy_consv, mul_zero, sub_zero,
      sum_particle_dot_interpolateField_eq]
  convert hkin.add hem using 2
  · simp [discreteTotalEnergy, add_assoc]
  · rw [hkin_val]; ring

end DiagnosticsAndSemiDiscrete

/-! ### 4. Implicit Score Matching (ISM) and Hutchinson Rademacher trace estimator -/

section ImplicitScoreMatching

open MeasureTheory Filter Topology

/-- Velocity divergence $\nabla_v \cdot s(x, v) = \sum_{i=1}^d \partial_{v_i} s_i(x, v)$
computed via the Fréchet derivative of $v \mapsto s(x, v)$ along the canonical orthonormal
basis vectors `EuclideanSpace.single i 1`. -/
def velDivergence {d : ℕ}
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (s x) v (EuclideanSpace.single i 1) i

/-- Empirical implicit score matching (ISM) loss
$\mathcal{L} = \sum_p w_p \big(\|s(x_p, v_p)\|^2 + 2 \nabla_v \cdot s(x_p, v_p)\big)$. -/
def ismEmpiricalLoss {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p : ι, w p * (‖s (x p) (v p)‖ ^ 2 + 2 * velDivergence s (x p) (v p))

/-- Quadratic expansion of the expected squared score-matching error
$\mathbb{E}_f[\|s - s^*\|^2] = \mathbb{E}_f[\|s\|^2] - 2\,\mathbb{E}_f[\langle s, s^* \rangle]
+ \mathbb{E}_f[\|s^*\|^2]$ under a spatial measure $\mu$ and velocity Lebesgue measure. -/
theorem ism_quadratic_expansion {d : ℕ} (μ : Measure ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s scoreTrue : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hs_int : Integrable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖s z.1 z.2‖ ^ 2 * f z.1 z.2)
      (μ.prod volume))
    (hcross_int : Integrable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ⟪s z.1 z.2, scoreTrue z.1 z.2⟫_ℝ * f z.1 z.2)
      (μ.prod volume))
    (htrue_int : Integrable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖scoreTrue z.1 z.2‖ ^ 2 * f z.1 z.2)
      (μ.prod volume)) :
    ∫ z : ℝ × EuclideanSpace ℝ (Fin d),
        ‖s z.1 z.2 - scoreTrue z.1 z.2‖ ^ 2 * f z.1 z.2 ∂(μ.prod volume) =
      (∫ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖s z.1 z.2‖ ^ 2 * f z.1 z.2 ∂(μ.prod volume)) -
        2 * (∫ z : ℝ × EuclideanSpace ℝ (Fin d),
          ⟪s z.1 z.2, scoreTrue z.1 z.2⟫_ℝ * f z.1 z.2 ∂(μ.prod volume)) +
        (∫ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖scoreTrue z.1 z.2‖ ^ 2 * f z.1 z.2 ∂(μ.prod volume)) := by
  let g₁ := fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖s z.1 z.2‖ ^ 2 * f z.1 z.2
  let g₂ := fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
    2 * (⟪s z.1 z.2, scoreTrue z.1 z.2⟫_ℝ * f z.1 z.2)
  let g₃ := fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖scoreTrue z.1 z.2‖ ^ 2 * f z.1 z.2
  have hpt : (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖s z.1 z.2 - scoreTrue z.1 z.2‖ ^ 2 * f z.1 z.2) = g₁ - g₂ + g₃ := by
    ext z; simp only [g₁, g₂, g₃, Pi.add_apply, Pi.sub_apply]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (scoreTrue z.1 z.2) (s z.1 z.2)]
    ring
  have hlin : integral (μ.prod volume) (g₁ - g₂ + g₃) =
      integral (μ.prod volume) g₁ -
        2 * integral (μ.prod volume) (fun z ↦ ⟪s z.1 z.2, scoreTrue z.1 z.2⟫_ℝ * f z.1 z.2) +
        integral (μ.prod volume) g₃ := by
    have h1 : integral (μ.prod volume) (g₁ - g₂ + g₃) =
        integral (μ.prod volume) (g₁ - g₂) + integral (μ.prod volume) g₃ :=
      integral_add (hs_int.sub (hcross_int.const_mul 2)) htrue_int
    have h2 : integral (μ.prod volume) (g₁ - g₂) =
        integral (μ.prod volume) g₁ - integral (μ.prod volume) g₂ :=
      integral_sub hs_int (hcross_int.const_mul 2)
    rw [h1, h2]
    simp only [g₂, integral_const_mul]
  rw [hpt]
  exact hlin

private lemma line_coord_hasDerivAt {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hg : DifferentiableAt ℝ g v) :
    HasDerivAt (fun r : ℝ ↦ g (v + r • EuclideanSpace.single i 1))
      (fderiv ℝ g v (EuclideanSpace.single i 1)) 0 := by
  have hline : HasDerivAt (fun r : ℝ ↦ v + r • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add v
  have hcomp : HasDerivAt (g ∘ fun r : ℝ ↦ v + r • EuclideanSpace.single i 1)
      (fderiv ℝ g v (EuclideanSpace.single i 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by simpa using hg.hasFDerivAt) hline
  exact hcomp

private lemma coord_ibp_slice {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin d)
    (hf_diff : Differentiable ℝ f)
    (hs_diff : Differentiable ℝ s)
    (h1_int : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        s v i * fderiv ℝ f v (EuclideanSpace.single i 1)))
    (h2_int : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ s v (EuclideanSpace.single i 1) i * f v))
    (hprod_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ s v i * f v)) :
    ∫ v : EuclideanSpace ℝ (Fin d),
        s v i * fderiv ℝ f v (EuclideanSpace.single i 1) =
      - ∫ v : EuclideanSpace ℝ (Fin d),
          fderiv ℝ s v (EuclideanSpace.single i 1) i * f v := by
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (fun j : Fin d ↦ j = i)
  let e_head : ({j : Fin d // j = i} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.piUnique (fun _ : {j : Fin d // j = i} ↦ ℝ)
  let Φ : EuclideanSpace ℝ (Fin d) ≃ᵐ ℝ × ({j : Fin d // j ≠ i} → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.trans
      (e_split.trans (e_head.prodCongr (MeasurableEquiv.refl _)))
  have hmp : MeasurePreserving Φ volume volume := by
    have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
      PiLp.volume_preserving_ofLp (Fin d)
    have hmp2 : MeasurePreserving e_split volume volume := by
      convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd
        (fun _ : Fin d ↦ ℝ) (fun j : Fin d ↦ j = i)
    have hmp3 : MeasurePreserving
        (e_head.prodCongr (MeasurableEquiv.refl ({j : Fin d // j ≠ i} → ℝ))) volume volume :=
      (MeasureTheory.volume_preserving_piUnique (fun _ : {j : Fin d // j = i} ↦ ℝ)).prod
        (MeasurePreserving.id volume)
    exact hmp1.trans (hmp2.trans hmp3)
  let vecOf : ℝ × ({j : Fin d // j ≠ i} → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun rw ↦ WithLp.toLp 2 fun j ↦ if h : j = i then rw.1 else rw.2 ⟨j, h⟩
  have hΦ_symm : ∀ rw : ℝ × ({j : Fin d // j ≠ i} → ℝ), Φ.symm rw = vecOf rw := by
    intro rw
    refine Φ.symm_apply_eq.mpr ?_
    apply Prod.ext
    · change rw.1 = e_head (fun x ↦ if h : (x : Fin d) = i then rw.1 else rw.2 ⟨x, _⟩)
      simp only [e_head, MeasurableEquiv.piUnique_apply]
      rw [dite_eq_left (default : {j : Fin d // j = i}).property]
    · ext ⟨j, hj⟩
      change rw.2 ⟨j, hj⟩ = if h : j = i then rw.1 else rw.2 ⟨j, h⟩
      simp [hj]
  have hvec_shift : ∀ (w : {j : Fin d // j ≠ i} → ℝ) (r δ : ℝ),
      vecOf (r + δ, w) = vecOf (r, w) + δ • EuclideanSpace.single i 1 := by
    intro w r δ; ext j
    simp only [vecOf, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h1_prod : Integrable (fun rw ↦ s (vecOf rw) i *
      fderiv ℝ f (vecOf rw) (EuclideanSpace.single i 1)) volume := by
    have hcomp := (hmp.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr h1_int
    simpa only [Function.comp_def, hΦ_symm] using hcomp
  have h2_prod : Integrable (fun rw ↦
      fderiv ℝ s (vecOf rw) (EuclideanSpace.single i 1) i * f (vecOf rw)) volume := by
    have hcomp := (hmp.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr h2_int
    simpa only [Function.comp_def, hΦ_symm] using hcomp
  have h0_prod : Integrable (fun rw ↦ s (vecOf rw) i * f (vecOf rw)) volume := by
    have hcomp := (hmp.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hprod_int
    simpa only [Function.comp_def, hΦ_symm] using hcomp
  rw [← hmp.symm.integral_comp', ← hmp.symm.integral_comp']
  simp only [hΦ_symm]
  rw [Measure.volume_eq_prod ℝ ({j : Fin d // j ≠ i} → ℝ),
    MeasureTheory.integral_prod_symm _ h1_prod,
    MeasureTheory.integral_prod_symm _ h2_prod, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h1_prod.prod_left_ae, h2_prod.prod_left_ae, h0_prod.prod_left_ae]
    with w hw1 hw2 hw0
  have hu : ∀ r : ℝ, HasDerivAt (fun r ↦ s (vecOf (r, w)) i)
      (fderiv ℝ s (vecOf (r, w)) (EuclideanSpace.single i 1) i) r := by
    intro r
    have hcomp : (fun δ : ℝ ↦ s (vecOf (r + δ, w)) i) =
        (fun δ : ℝ ↦ (fun v ↦ s v i) (vecOf (r, w) + δ • EuclideanSpace.single i 1)) :=
      funext fun δ ↦ by rw [hvec_shift]
    have hproj_diff :
        DifferentiableAt ℝ (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i) (s (vecOf (r, w))) :=
      ContinuousLinearMap.differentiableAt _
    have hcoord : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin d) ↦ s v i) (vecOf (r, w)) :=
      hproj_diff.comp (vecOf (r, w)) (hs_diff (vecOf (r, w)))
    have hd0 := line_coord_hasDerivAt (fun v ↦ s v i) (vecOf (r, w)) i hcoord
    have hfderiv_proj : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin d) ↦ s v i) (vecOf (r, w))
        (EuclideanSpace.single i 1) =
        fderiv ℝ s (vecOf (r, w)) (EuclideanSpace.single i 1) i := by
      have hproj := (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp
        (vecOf (r, w)) (hs_diff (vecOf (r, w))).hasFDerivAt
      exact DFunLike.congr_fun hproj.fderiv (EuclideanSpace.single i 1)
    have hsub : HasDerivAt (fun t : ℝ ↦ t - r) 1 r := by simpa using (hasDerivAt_id r).sub_const r
    rw [hfderiv_proj, ← hcomp, ← sub_self r] at hd0
    simpa [Function.comp_def, add_sub_cancel] using hd0.comp (h := fun t : ℝ ↦ t - r) r hsub
  have hv : ∀ r : ℝ, HasDerivAt (fun r ↦ f (vecOf (r, w)))
      (fderiv ℝ f (vecOf (r, w)) (EuclideanSpace.single i 1)) r := by
    intro r
    have hcomp : (fun δ : ℝ ↦ f (vecOf (r + δ, w))) =
        (fun δ : ℝ ↦ f (vecOf (r, w) + δ • EuclideanSpace.single i 1)) :=
      funext fun δ ↦ by rw [hvec_shift]
    have hd0 := line_coord_hasDerivAt f (vecOf (r, w)) i (hf_diff (vecOf (r, w)))
    have hsub : HasDerivAt (fun t : ℝ ↦ t - r) 1 r := by simpa using (hasDerivAt_id r).sub_const r
    rw [← hcomp, ← sub_self r] at hd0
    simpa [Function.comp_def, add_sub_cancel] using hd0.comp (h := fun t : ℝ ↦ t - r) r hsub
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun r _ ↦ hu r) (fun r _ ↦ hv r) hw1 hw2 hw0

private lemma integrable_finset_sum_euclid {d : ℕ} (S : Finset (Fin d))
    (g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i ∈ S, Integrable (g i)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ S, g i v) := by
  induction S using Finset.induction_on with
  | empty => exact integrable_zero (EuclideanSpace ℝ (Fin d)) ℝ volume
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_euclid {d : ℕ} (S : Finset (Fin d))
    (g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i ∈ S, Integrable (g i)) :
    (∫ v : EuclideanSpace ℝ (Fin d), ∑ i ∈ S, g i v) =
      ∑ i ∈ S, ∫ v : EuclideanSpace ℝ (Fin d), g i v := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h1 : Integrable (g a) := hg a (Finset.mem_insert_self a S)
    have hS : ∀ i ∈ S, Integrable (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_finset_sum_euclid S g hS), ih hS]

/-- Hyvärinen integration-by-parts identity for the ISM cross term: when $f \cdot s^* = \nabla_v f$
and $s(x, \cdot), f(x, \cdot)$ are differentiable with integrable coordinate products and
derivatives,
$\iint \langle s(x, v), s^*(x, v) \rangle f(x, v) \, dv \, dx =
-\iint (\nabla_v \cdot s(x, v)) f(x, v) \, dv \, dx$. -/
theorem ism_ibp_cross_term {d : ℕ} (μ : Measure ℝ) [SFinite μ]
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s scoreTrue : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : ∀ x v i, f x v * scoreTrue x v i = fderiv ℝ (f x) v (EuclideanSpace.single i 1))
    (hf_diff : ∀ x, Differentiable ℝ (f x))
    (hs_diff : ∀ x, Differentiable ℝ (s x))
    (h1_int : ∀ x i, Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        s x v i * fderiv ℝ (f x) v (EuclideanSpace.single i 1)))
    (h2_int : ∀ x i, Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (s x) v (EuclideanSpace.single i 1) i * f x v))
    (hprod_int : ∀ x i, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ s x v i * f x v))
    (hcross_prod : Integrable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ⟪s z.1 z.2, scoreTrue z.1 z.2⟫_ℝ * f z.1 z.2)
      (μ.prod volume))
    (hdiv_prod : Integrable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        velDivergence s z.1 z.2 * f z.1 z.2)
      (μ.prod volume)) :
    ∫ z : ℝ × EuclideanSpace ℝ (Fin d),
        ⟪s z.1 z.2, scoreTrue z.1 z.2⟫_ℝ * f z.1 z.2 ∂(μ.prod volume) =
      - ∫ z : ℝ × EuclideanSpace ℝ (Fin d),
          velDivergence s z.1 z.2 * f z.1 z.2 ∂(μ.prod volume) := by
  rw [MeasureTheory.integral_prod _ hcross_prod, MeasureTheory.integral_prod _ hdiv_prod,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hinner_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦
      ⟪s x v, scoreTrue x v⟫_ℝ * f x v) =
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, s x v i * fderiv ℝ (f x) v (EuclideanSpace.single i 1)) := by
    ext v; rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    calc
      scoreTrue x v i * s x v i * f x v = s x v i * (f x v * scoreTrue x v i) := by ring
      _ = s x v i * fderiv ℝ (f x) v (EuclideanSpace.single i 1) := by rw [hscore]
  have hdiv_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ velDivergence s x v * f x v) =
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, fderiv ℝ (s x) v (EuclideanSpace.single i 1) i * f x v) := by
    ext v; rw [velDivergence, Finset.sum_mul]
  rw [hinner_eq, hdiv_eq,
    integral_finset_sum_euclid Finset.univ _ (fun i _ ↦ h1_int x i),
    integral_finset_sum_euclid Finset.univ _ (fun i _ ↦ h2_int x i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact coord_ibp_slice (f x) (s x) i (hf_diff x) (hs_diff x)
    (h1_int x i) (h2_int x i) (hprod_int x i)

/-- Complete implicit score matching (ISM) identity combining quadratic expansion and
Hyvärinen integration by parts:
$\mathbb{E}_f[\|s - s^*\|^2] =
\mathbb{E}_f[\|s\|^2 + 2 \nabla_v \cdot s] + \mathbb{E}_f[\|s^*\|^2]$. -/
theorem ism_expected_sq_error_eq {d : ℕ} (μ : Measure ℝ) [SFinite μ]
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s scoreTrue : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : ∀ x v i, f x v * scoreTrue x v i = fderiv ℝ (f x) v (EuclideanSpace.single i 1))
    (hf_diff : ∀ x, Differentiable ℝ (f x))
    (hs_diff : ∀ x, Differentiable ℝ (s x))
    (h1_int : ∀ x i, Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        s x v i * fderiv ℝ (f x) v (EuclideanSpace.single i 1)))
    (h2_int : ∀ x i, Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (s x) v (EuclideanSpace.single i 1) i * f x v))
    (hprod_int : ∀ x i, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ s x v i * f x v))
    (hs_int : Integrable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖s z.1 z.2‖ ^ 2 * f z.1 z.2)
      (μ.prod volume))
    (hcross_int : Integrable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ⟪s z.1 z.2, scoreTrue z.1 z.2⟫_ℝ * f z.1 z.2)
      (μ.prod volume))
    (hdiv_int : Integrable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        velDivergence s z.1 z.2 * f z.1 z.2)
      (μ.prod volume))
    (htrue_int : Integrable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖scoreTrue z.1 z.2‖ ^ 2 * f z.1 z.2)
      (μ.prod volume)) :
    ∫ z : ℝ × EuclideanSpace ℝ (Fin d),
        ‖s z.1 z.2 - scoreTrue z.1 z.2‖ ^ 2 * f z.1 z.2 ∂(μ.prod volume) =
      (∫ z : ℝ × EuclideanSpace ℝ (Fin d),
          (‖s z.1 z.2‖ ^ 2 + 2 * velDivergence s z.1 z.2) * f z.1 z.2 ∂(μ.prod volume)) +
        (∫ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖scoreTrue z.1 z.2‖ ^ 2 * f z.1 z.2 ∂(μ.prod volume)) := by
  let g₁ := fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖s z.1 z.2‖ ^ 2 * f z.1 z.2
  let g₂ := fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ 2 * (velDivergence s z.1 z.2 * f z.1 z.2)
  have hcombine : (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (‖s z.1 z.2‖ ^ 2 + 2 * velDivergence s z.1 z.2) * f z.1 z.2) = g₁ + g₂ := by
    ext z; simp only [g₁, g₂, Pi.add_apply]; ring
  rw [ism_quadratic_expansion μ f s scoreTrue hs_int hcross_int htrue_int,
    ism_ibp_cross_term μ f s scoreTrue hscore hf_diff hs_diff h1_int h2_int hprod_int
      hcross_int hdiv_int,
    hcombine]
  have hlin : integral (μ.prod volume) (g₁ + g₂) =
      integral (μ.prod volume) g₁ +
        2 * integral (μ.prod volume) (fun z ↦ velDivergence s z.1 z.2 * f z.1 z.2) := by
    convert integral_add hs_int (hdiv_int.const_mul 2) using 2
    exact (integral_const_mul 2 _).symm
  change integral (μ.prod volume) g₁ -
      2 * -integral (μ.prod volume) (fun z ↦ velDivergence s z.1 z.2 * f z.1 z.2) +
      integral (μ.prod volume) _ =
    integral (μ.prod volume) (g₁ + g₂) + integral (μ.prod volume) _
  rw [hlin]
  ring

/-- Rademacher random sign vector $z \in \{\pm 1\}^d$ represented in `EuclideanSpace ℝ (Fin d)`
from Boolean signs `z : Fin d → Bool`. -/
def rademacherVec {d : ℕ} (z : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if z i then (1 : ℝ) else -1

/-- Coordinate evaluation of `rademacherVec z`. -/
@[simp] lemma rademacherVec_apply {d : ℕ} (z : Fin d → Bool) (i : Fin d) :
    rademacherVec z i = if z i then (1 : ℝ) else -1 := rfl

private lemma rademacherVec_eq_sum_single {d : ℕ} (z : Fin d → Bool) :
    rademacherVec z = ∑ i : Fin d, rademacherVec z i • EuclideanSpace.single i 1 := by
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, EuclideanSpace.single,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

private lemma sum_rademacherVec_mul_self {d : ℕ} (i : Fin d) :
    ∑ z : Fin d → Bool, rademacherVec z i * rademacherVec z i = (2 ^ d : ℝ) := by
  have hsq : ∀ z : Fin d → Bool, rademacherVec z i * rademacherVec z i = 1 := by
    intro z; dsimp [rademacherVec]; split_ifs <;> norm_num
  simp_rw [hsq]; simp

private lemma sum_rademacherVec_mul_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∑ z : Fin d → Bool, rademacherVec z i * rademacherVec z j = 0 := by
  let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun z ↦ Function.update z i (!z i)
      invFun := fun z ↦ Function.update z i (!z i)
      left_inv := fun z ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun z ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
  have hanti : ∀ z : Fin d → Bool,
      rademacherVec (flip z) i * rademacherVec (flip z) j =
        -(rademacherVec z i * rademacherVec z j) := by
    intro z
    have hi : rademacherVec (flip z) i = -rademacherVec z i := by
      cases hz : z i <;> simp [flip, rademacherVec, hz]
    have hj : rademacherVec (flip z) j = rademacherVec z j := by
      simp [flip, rademacherVec, hij.symm]
    rw [hi, hj, neg_mul]
  have hsum_eq : ∑ z : Fin d → Bool, rademacherVec z i * rademacherVec z j =
      ∑ z : Fin d → Bool, rademacherVec (flip z) i * rademacherVec (flip z) j :=
    (Equiv.sum_comp flip (fun z ↦ rademacherVec z i * rademacherVec z j)).symm
  have hdouble : 2 * ∑ z : Fin d → Bool, rademacherVec z i * rademacherVec z j = 0 := by
    calc
      2 * ∑ z : Fin d → Bool, rademacherVec z i * rademacherVec z j =
          (∑ z : Fin d → Bool, rademacherVec z i * rademacherVec z j) +
            (∑ z : Fin d → Bool, rademacherVec (flip z) i * rademacherVec (flip z) j) := by
        rw [← hsum_eq, two_mul]
      _ = ∑ z : Fin d → Bool,
            (rademacherVec z i * rademacherVec z j +
              rademacherVec (flip z) i * rademacherVec (flip z) j) := by
        rw [← Finset.sum_add_distrib]
      _ = 0 := by simp_rw [hanti]; simp
  exact (mul_eq_zero.mp hdouble).resolve_left (by norm_num)

/-- Exact unbiasedness of Hutchinson's Rademacher trace estimator: the uniform average over
$z \in \{\pm 1\}^d$ of $z^\top (\nabla_v s(x, v)) z$ equals the velocity divergence
$\nabla_v \cdot s(x, v)$. -/
theorem hutchinson_rademacher_trace_eq {d : ℕ}
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ((2 ^ d : ℝ))⁻¹ * ∑ z : Fin d → Bool,
      ⟪rademacherVec z, fderiv ℝ (s x) v (rademacherVec z)⟫_ℝ =
      velDivergence s x v := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fderiv ℝ (s x) v
  have hquad : ∀ z : Fin d → Bool,
      ⟪rademacherVec z, L (rademacherVec z)⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d,
          (rademacherVec z i * rademacherVec z j) * (L (EuclideanSpace.single j 1) i) := by
    intro z
    conv_lhs => rw [rademacherVec_eq_sum_single z]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    have hsingle : ⟪EuclideanSpace.single i (1 : ℝ), L (EuclideanSpace.single j 1)⟫_ℝ =
        L (EuclideanSpace.single j 1) i := by
      rw [PiLp.inner_apply]; simp [PiLp.single_apply, eq_comm]
    rw [hsingle]; ring
  have hsum_z : ∑ z : Fin d → Bool, ⟪rademacherVec z, L (rademacherVec z)⟫_ℝ =
      (2 ^ d : ℝ) * velDivergence s x v := by
    simp_rw [hquad]
    rw [Finset.sum_comm]
    have hswap2 : ∑ i : Fin d, ∑ z : Fin d → Bool, ∑ j : Fin d,
        (rademacherVec z i * rademacherVec z j) * (L (EuclideanSpace.single j 1) i) =
        ∑ i : Fin d, ∑ j : Fin d,
          (∑ z : Fin d → Bool, rademacherVec z i * rademacherVec z j) *
            (L (EuclideanSpace.single j 1) i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hswap2, velDivergence, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [sum_rademacherVec_mul_self]
    · intro j _ hji; rw [sum_rademacherVec_mul_of_ne hji.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpow_ne : (2 ^ d : ℝ) ≠ 0 := pow_ne_zero d (by norm_num)
  rw [hsum_z, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]

end ImplicitScoreMatching

/-! ### 5. Intended-domain non-vacuity check in 3D velocity space -/

section NonVacuity

/-- Intended-domain non-vacuity witness in $d = 3$ with two distinct particles at
$x_0 = 0, x_1 = 1/2$, distinct velocities $v_0 = (1, 0, 0), v_1 = (0, 1, 0)$, unit weights,
kernel width $\eta = 1$, Coulomb exponent $\gamma = -3$, collision frequency $\nu = 1$, and
anisotropic Gaussian score $s(x, v) = (-v_0, -2 v_1, -v_2)$: the discrete collision force on
particle $0$ is strictly nonzero, total momentum and kinetic energy are conserved, and
estimated entropy dissipation is strictly negative. -/
theorem twoParticle_coulomb_nonvacuity :
    let x : Fin 2 → ℝ := ![0, 1 / 2]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let s : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ vel ↦ WithLp.toLp 2 ![-vel 0, -2 * vel 1, -vel 2]
    x 0 ≠ x 1 ∧
    v 0 ≠ v 1 ∧
    discreteCollisionForce (-3) 1 x v w s 0 ≠ 0 ∧
    ∑ p : Fin 2, w p • discreteCollisionForce (-3) 1 x v w s p = 0 ∧
    ∑ p : Fin 2, w p * ⟪v p, discreteCollisionForce (-3) 1 x v w s p⟫_ℝ = 0 ∧
    -(1 * ∑ p : Fin 2, w p *
      ⟪s (x p) (v p), discreteCollisionForce (-3) 1 x v w s p⟫_ℝ) < 0 := by
  dsimp only
  let x : Fin 2 → ℝ := ![0, 1 / 2]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let s : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ vel ↦ WithLp.toLp 2 ![-vel 0, -2 * vel 1, -vel 2]
  have hx : x 0 ≠ x 1 := by simp [x]
  have hv : v 0 ≠ v 1 := by
    intro h
    have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h
    simp [v] at h0
  let z : EuclideanSpace ℝ (Fin 3) := v 0 - v 1
  let y : EuclideanSpace ℝ (Fin 3) := s (x 0) (v 0) - s (x 1) (v 1)
  have hz_coords : z 0 = 1 ∧ z 1 = -1 ∧ z 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [z, v]
  have hy_coords : y 0 = -1 ∧ y 1 = 2 ∧ y 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [y, s, v]
  have hz_ne : z ≠ 0 := by
    intro h
    have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h
    simp [hz_coords.1] at h0
  have hy_not_collinear : ¬∃ c : ℝ, y = c • z := by
    rintro ⟨c, hc⟩
    have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hc
    have h1 := congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hc
    simp [hy_coords.1, hy_coords.2.1, hz_coords.1, hz_coords.2.1] at h0 h1
    linarith
  have hhat : hatKernel 1 (x 0 - x 1) = 1 / 2 := by
    rw [hatKernel_def]
    have habs : |x 0 - x 1| = 1 / 2 := by simp [x]
    rw [habs]; norm_num
  have hforce0 : discreteCollisionForce (-3) 1 x v w s 0 ≠ 0 := by
    rw [discreteCollisionForce_def, Fin.sum_univ_two]
    simp only [sub_self, landauKernelApply_zero_left, smul_zero, zero_add]
    change (w 1 * hatKernel 1 (x 0 - x 1)) • landauKernelApply (-3) z y ≠ 0
    rw [hhat]; simp only [w, one_mul]
    intro hzero
    have hA0 : landauKernelApply (-3) z y = 0 :=
      (smul_eq_zero.mp hzero).resolve_left (by norm_num)
    exact hy_not_collinear ((landauKernelApply_eq_zero_iff hz_ne).mp hA0)
  have hquad_pos : 0 < ⟪y, landauKernelApply (-3) z y⟫_ℝ := by
    have hnonneg := inner_landauKernelApply_nonneg (-3) z y
    have hne : ⟪y, landauKernelApply (-3) z y⟫_ℝ ≠ 0 := by
      intro h0; exact hy_not_collinear ((inner_landauKernelApply_eq_zero_iff hz_ne).mp h0)
    exact lt_of_le_of_ne hnonneg hne.symm
  have hdiss : -(1 * ∑ p : Fin 2, w p *
      ⟪s (x p) (v p), discreteCollisionForce (-3) 1 x v w s p⟫_ℝ) < 0 := by
    rw [weak_collision_symmetrized (-3) 1 1 x v w s s,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sub_self, landauKernelApply_zero_left, inner_zero_right, mul_zero,
      zero_add, add_zero]
    have hhat10 : hatKernel 1 (x 1 - x 0) = 1 / 2 := by rw [hatKernel_sub_symm]; exact hhat
    have h10 : ⟪s (x 1) (v 1) - s (x 0) (v 0),
        landauKernelApply (-3) (v 1 - v 0) (s (x 1) (v 1) - s (x 0) (v 0))⟫_ℝ =
        ⟪y, landauKernelApply (-3) z y⟫_ℝ := by
      have hsc : s (x 1) (v 1) - s (x 0) (v 0) = -y := (neg_sub _ _).symm
      have hvel : v 1 - v 0 = -z := (neg_sub _ _).symm
      rw [hsc, hvel, landauKernelApply_neg, show -y = (-1 : ℝ) • y by simp,
        landauKernelApply_smul, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    change -((1 / 2 : ℝ) *
      ((w 0 * w 1 * hatKernel 1 (x 0 - x 1)) * ⟪y, landauKernelApply (-3) z y⟫_ℝ +
        (w 1 * w 0 * hatKernel 1 (x 1 - x 0)) *
          ⟪s (x 1) (v 1) - s (x 0) (v 0),
            landauKernelApply (-3) (v 1 - v 0) (s (x 1) (v 1) - s (x 0) (v 0))⟫_ℝ)) < 0
    rw [hhat, hhat10, h10]
    simp only [w, one_mul]
    linarith
  exact ⟨hx, hv, hforce0,
    discreteCollisionForce_momentum_consv (-3) 1 x v w s,
    discreteCollisionForce_energy_consv (-3) 1 x v w s,
    hdiss⟩

end NonVacuity

end Papers.arxiv_2603_25832
