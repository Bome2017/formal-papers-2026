module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.Defs
public import PaperLib.Geometry.Euclidean.RigidMotion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Homographic Reduction in Arbitrary Dimension

Formalization of Section 2 of `arXiv:2610.04136v1`
(*Continuous Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł
Nurowski), stated on an arbitrary open convex time interval $I \subseteq \mathbb{R}$ so that
local homothetic and finite-time blow-up trajectories are included without global-time vacuity:

1. **Center-of-mass conservation and relative coordinates**: pairwise cancellation
   $\sum_i m_i F_i^{(\sigma)}(q) = 0$, free linear motion $c(t) = c_0 + v t$ on $I$, and
   invariance of the homogeneous $N$-body ODEs in centered relative coordinates $y_i = x_i - c$.
2. **Moment of inertia and central multiplier sign**:
   $\lambda I(q) = -\sum_{i < j} m_i m_j \|q_i - q_j\|^\sigma$ and $\lambda < 0$ ($N \ge 2$).
3. **Homographic equivariance and Proposition 2.1**:
   $F_i^{(\sigma)}(\rho R q) = \rho^{\sigma - 1} R F_i^{(\sigma)}(q)$, evenness of $\dim V$ from
   an orthogonal complex structure, bidirectional separation on $I$ into
   $(\rho^2 \Omega = L,\; L^2 = -h^2 I_V,\; \ddot\rho - h^2/\rho^3 = \kappa\lambda\rho^{\sigma-1})$,
   homothetic ($h = 0$, forced for odd $\dim V$) and isoclinic rotational ($h > 0$,
   $J = L/h$, $\theta(t) = \int_{t_0}^t h/\rho(s)^2\,ds$) branches, power-law and logarithmic
   reduced energy first integrals, and relative equilibrium frequencies
   $\omega^2 = -\kappa\lambda\rho_0^{\sigma-2}$.

## Main declarations

* `Dynamics.IsHomogeneousSolution`, `Dynamics.sum_smul_homogeneousAccel_eq_zero`,
  `Dynamics.barycenter_second_deriv_eq_zero`,
  `Dynamics.isHomogeneousSolution_relative_of_linear_barycenter`.
* `Dynamics.lambda_mul_massNormSq_eq`, `Dynamics.centralMultiplier_neg`.
* `Dynamics.homogeneousAccel_smul_linearIsometry`, `Dynamics.IsOrthogonalOp`,
  `Dynamics.IsOrthogonalComplexStructure`, `Dynamics.even_finrank_of_isOrthogonalComplexStructure`,
  `Dynamics.central_homographic_reduction`, `Dynamics.homothetic_branch_of_h_eq_zero`,
  `Dynamics.homothetic_of_odd_finrank`, `Dynamics.rotational_branch_isoclinic`,
  `Dynamics.isoclinic_rotation_solves_reduced_system`, `Dynamics.reducedEnergy_const`,
  `Dynamics.reducedEnergy_log_const`, `Dynamics.relativeEquilibrium_freq_sq_iff`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{sec:homographic-reduction}`,
  `\label{prop:central-homographic-reduction-general-d}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Finset Set EuclideanGeometry
open _root_.Dynamics
open scoped RealInnerProductSpace Topology

namespace Dynamics

/-! ### 1. Center-of-mass conservation and relative coordinates -/

section CenterOfMass

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A trajectory `x : Fin N → ℝ → V` satisfies the homogeneous $N$-body equations of motion
`\label{eq:homogeneous-equations-body}` on a time domain $I \subseteq \mathbb{R}$ if each $x_i$ is
twice differentiable at every $t \in I$ with $\ddot x_i(t) = \kappa F_i^{(\sigma)}(x(t))$. -/
def IsHomogeneousSolution (I : Set ℝ) (κ σ : ℝ) (m : Fin N → ℝ) (x : Fin N → ℝ → V) : Prop :=
  ∀ (i : Fin N), ∀ t ∈ I,
    HasDerivAt (x i) (deriv (x i) t) t ∧
    HasDerivAt (fun s ↦ deriv (x i) s) (κ • homogeneousAccel σ m (fun j ↦ x j t) i) t

@[grind =]
theorem isHomogeneousSolution_iff {I : Set ℝ} {κ σ : ℝ} {m : Fin N → ℝ} {x : Fin N → ℝ → V} :
    IsHomogeneousSolution I κ σ m x ↔
      ∀ (i : Fin N), ∀ t ∈ I,
        HasDerivAt (x i) (deriv (x i) t) t ∧
        HasDerivAt (fun s ↦ deriv (x i) s) (κ • homogeneousAccel σ m (fun j ↦ x j t) i) t := by
  rfl

/-- Pairwise cancellation of internal homogeneous forces:
$\sum_{i=1}^n m_i F_i^{(\sigma)}(q) = 0$. -/
theorem sum_smul_homogeneousAccel_eq_zero (σ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) :
    ∑ i : Fin N, m i • homogeneousAccel σ m q i = 0 := by
  let f : Fin N → Fin N → V := fun i j ↦
    if j = i then 0 else (m i * m j * ‖q j - q i‖ ^ (σ - 2)) • (q j - q i)
  have hsum : ∑ i : Fin N, m i • homogeneousAccel σ m q i = ∑ i : Fin N, ∑ j : Fin N, f i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [homogeneousAccel_apply, Finset.smul_sum, ← Finset.sum_erase_add Finset.univ (f i)
      (Finset.mem_univ i)]
    have hdiag : f i i = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    rw [hdiag, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hfj : f i j = (m i * m j * ‖q j - q i‖ ^ (σ - 2)) • (q j - q i) :=
      ite_eq_right_iff.mpr fun h ↦ (hji h).elim
    rw [hfj, smul_smul, mul_assoc]
  have hanti : ∀ i j : Fin N, f j i = -f i j := by
    intro i j
    by_cases hij : j = i
    · subst hij; simp [f]
    · have hji : i ≠ j := Ne.symm hij
      have h1 : f j i = (m j * m i * ‖q i - q j‖ ^ (σ - 2)) • (q i - q j) :=
        ite_eq_right_iff.mpr fun h ↦ (hji h).elim
      have h2 : f i j = (m i * m j * ‖q j - q i‖ ^ (σ - 2)) • (q j - q i) :=
        ite_eq_right_iff.mpr fun h ↦ (hij h).elim
      rw [h1, h2, norm_sub_rev, mul_comm (m j) (m i), ← neg_sub (q j) (q i), smul_neg]
  have hdouble :
      (∑ i : Fin N, ∑ j : Fin N, f i j) + (∑ i : Fin N, ∑ j : Fin N, f i j) = 0 := by
    calc
      (∑ i : Fin N, ∑ j : Fin N, f i j) + (∑ i : Fin N, ∑ j : Fin N, f i j)
        = (∑ i : Fin N, ∑ j : Fin N, f i j) + (∑ i : Fin N, ∑ j : Fin N, f j i) := by
            congr 1; exact Finset.sum_comm
      _ = ∑ i : Fin N, ((∑ j : Fin N, f i j) + (∑ j : Fin N, f j i)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin N, ∑ j : Fin N, (f i j + f j i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
            rw [hanti i j, add_neg_cancel]
  rw [hsum]
  rw [← two_smul ℝ (∑ i : Fin N, ∑ j : Fin N, f i j)] at hdouble
  exact (smul_eq_zero.mp hdouble).resolve_left two_ne_zero

/-- Translation invariance of the homogeneous acceleration field:
$F_i^{(\sigma)}(q + c) = F_i^{(\sigma)}(q)$. -/
theorem homogeneousAccel_add_const (σ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) (c : V) (i : Fin N) :
    homogeneousAccel σ m (fun j ↦ q j + c) i = homogeneousAccel σ m q i := by
  simp only [homogeneousAccel_apply, add_sub_add_right_eq_sub]

/-- Translation invariance of the homogeneous acceleration field under subtraction:
$F_i^{(\sigma)}(q - c) = F_i^{(\sigma)}(q)$. -/
theorem homogeneousAccel_sub_const (σ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) (c : V) (i : Fin N) :
    homogeneousAccel σ m (fun j ↦ q j - c) i = homogeneousAccel σ m q i := by
  simp only [homogeneousAccel_apply, sub_sub_sub_cancel_right]

/-- Center-of-mass free motion: for any solution
$x_i(t)$ of the homogeneous $N$-body equations on an open time domain $I$, $\ddot c(t) = 0$ for
every $t \in I$. -/
theorem barycenter_second_deriv_eq_zero {I : Set ℝ} (hI_open : IsOpen I)
    {κ σ : ℝ} {m : Fin N → ℝ} {x : Fin N → ℝ → V}
    (hx : IsHomogeneousSolution I κ σ m x) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ barycenter m (fun j ↦ x j u)) s) 0 t ∧
      deriv (fun s ↦ deriv (fun u ↦ barycenter m (fun j ↦ x j u)) s) t = 0 := by
  have hd1 : ∀ s ∈ I,
      deriv (fun u ↦ barycenter m (fun j ↦ x j u)) s =
        (totalMass m)⁻¹ • ∑ j : Fin N, m j • deriv (x j) s := fun s hs ↦ by
    have hsum : HasDerivAt (fun u ↦ ∑ j : Fin N, m j • x j u)
        (∑ j : Fin N, m j • deriv (x j) s) s :=
      HasDerivAt.fun_sum fun j _ ↦ (hx j s hs).1.fun_const_smul (m j)
    have h1 : HasDerivAt (fun u ↦ barycenter m (fun j ↦ x j u))
        ((totalMass m)⁻¹ • ∑ j : Fin N, m j • deriv (x j) s) s := by
      simpa only [barycenter_def] using hsum.fun_const_smul (totalMass m)⁻¹
    exact h1.deriv
  have h2 : HasDerivAt (fun s ↦ (totalMass m)⁻¹ • ∑ j : Fin N, m j • deriv (x j) s) 0 t := by
    have hsum2 : HasDerivAt (fun s ↦ ∑ j : Fin N, m j • deriv (x j) s)
        (∑ j : Fin N, m j • (κ • homogeneousAccel σ m (fun k ↦ x k t) j)) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hx j t ht).2.fun_const_smul (m j)
    have hzero :
        (totalMass m)⁻¹ • ∑ j : Fin N, m j • (κ • homogeneousAccel σ m (fun k ↦ x k t) j) = 0 := by
      have hcomm :
          ∑ j : Fin N, m j • (κ • homogeneousAccel σ m (fun k ↦ x k t) j) =
            κ • ∑ j : Fin N, m j • homogeneousAccel σ m (fun k ↦ x k t) j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_comm, ← smul_smul]
      rw [hcomm, sum_smul_homogeneousAccel_eq_zero, smul_zero, smul_zero]
    simpa only [hzero] using hsum2.fun_const_smul (totalMass m)⁻¹
  have h2' : HasDerivAt (fun s ↦ deriv (fun u ↦ barycenter m (fun j ↦ x j u)) s) 0 t :=
    h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds ht) hd1)
  exact ⟨h2', h2'.deriv⟩

private theorem hasDerivAt_linear_motion (c₀ v : V) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c₀ + u • v) v s := by
  simpa using (hasDerivAt_const s c₀).fun_add ((hasDerivAt_id s).smul_const v)

/-- Adding a uniform linear center-of-mass motion $c_0 + v t$ preserves solutions of the
homogeneous $N$-body equations on an open time domain $I$. -/
theorem isHomogeneousSolution_add_linear_iff {I : Set ℝ} (hI_open : IsOpen I)
    {κ σ : ℝ} {m : Fin N → ℝ} (c₀ v : V) (y : Fin N → ℝ → V) :
    IsHomogeneousSolution I κ σ m (fun i t ↦ c₀ + t • v + y i t) ↔
      IsHomogeneousSolution I κ σ m y := by
  have hacc : ∀ (t : ℝ) (i : Fin N),
      homogeneousAccel σ m (fun j ↦ c₀ + t • v + y j t) i =
        homogeneousAccel σ m (fun j ↦ y j t) i := fun t i ↦ by
    simpa only [add_comm (c₀ + t • v)] using
      homogeneousAccel_add_const σ m (fun j ↦ y j t) (c₀ + t • v) i
  constructor
  · intro hx i t ht
    have hy1 : ∀ s ∈ I,
        HasDerivAt (fun u ↦ y i u) (deriv (fun u ↦ c₀ + u • v + y i u) s - v) s := fun s hs ↦ by
      simpa only [add_sub_cancel_left] using (hx i s hs).1.fun_sub (hasDerivAt_linear_motion c₀ v s)
    have hdy : ∀ s ∈ I, deriv (y i) s = deriv (fun u ↦ c₀ + u • v + y i u) s - v :=
      fun s hs ↦ (hy1 s hs).deriv
    have hy2 : HasDerivAt (fun s ↦ deriv (y i) s)
        (κ • homogeneousAccel σ m (fun j ↦ y j t) i) t := by
      have hsub2 := ((hx i t ht).2.fun_sub (hasDerivAt_const t v)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI_open.mem_nhds ht) hdy)
      simpa only [sub_zero, hacc t i] using hsub2
    exact ⟨(hy1 t ht).congr_deriv (hdy t ht).symm, hy2⟩
  · intro hy i t ht
    have hx1 : ∀ s ∈ I, HasDerivAt (fun u ↦ c₀ + u • v + y i u) (v + deriv (y i) s) s :=
      fun s hs ↦ (hasDerivAt_linear_motion c₀ v s).fun_add (hy i s hs).1
    have hdx : ∀ s ∈ I, deriv (fun u ↦ c₀ + u • v + y i u) s = v + deriv (y i) s :=
      fun s hs ↦ (hx1 s hs).deriv
    have hx2 : HasDerivAt (fun s ↦ deriv (fun u ↦ c₀ + u • v + y i u) s)
        (κ • homogeneousAccel σ m (fun j ↦ c₀ + t • v + y j t) i) t := by
      have hadd2 := ((hasDerivAt_const t v).fun_add (hy i t ht).2).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI_open.mem_nhds ht) hdx)
      simpa only [zero_add, hacc t i] using hadd2
    exact ⟨(hx1 t ht).congr_deriv (hdx t ht).symm, hx2⟩

/-- Passing to centered relative coordinates $y_i(t) := x_i(t) - (c_0 + v t)$ along a linear
center-of-mass trajectory $c(t) = c_0 + v t$ on an open time domain $I$ preserves the homogeneous
$N$-body equations and centers the configuration at the origin. -/
theorem isHomogeneousSolution_relative_of_linear_barycenter {I : Set ℝ} (hI_open : IsOpen I)
    {κ σ : ℝ} {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {x : Fin N → ℝ → V} (hx : IsHomogeneousSolution I κ σ m x)
    {c₀ v : V} (hc : ∀ t ∈ I, barycenter m (fun j ↦ x j t) = c₀ + t • v) :
    (∀ t ∈ I, barycenter m (fun j ↦ x j t - (c₀ + t • v)) = 0) ∧
      IsHomogeneousSolution I κ σ m (fun i t ↦ x i t - (c₀ + t • v)) := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [barycenter_sub_const hm, hc t ht, sub_self]
  · have heq : x = fun i t ↦ c₀ + t • v + (x i t - (c₀ + t • v)) := by ext i t; abel
    rw [heq] at hx
    exact (isHomogeneousSolution_add_linear_iff hI_open c₀ v
      (fun i t ↦ x i t - (c₀ + t • v))).mp hx

end CenterOfMass

/-! ### 2. Moment of inertia and sign of the central multiplier -/

section MultiplierSign

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Virial / moment-of-inertia identity: for a centered
central configuration with multiplier $\lambda$,
$\lambda \|q\|_M^2 = -\sum_{i < j} m_i m_j \|q_i - q_j\|^\sigma$. -/
theorem lambda_mul_massNormSq_eq {σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V} {lam : ℝ}
    (hc : barycenter m q = 0) (hq : IsHomogeneousCentralConfigWith σ m q lam) :
    lam * massNormSq m q =
      -∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ σ := by
  have hlhs : (∑ i : Fin N, inner ℝ (m i • q i) (homogeneousAccel σ m q i)) =
      lam * massNormSq m q := by
    rw [massNormSq_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hq.accel_eq i, hc, sub_zero, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  let g : Fin N → Fin N → ℝ := fun i j ↦
    if j = i then 0 else m i * m j * ‖q j - q i‖ ^ (σ - 2) * inner ℝ (q i) (q j - q i)
  have hrhs : (∑ i : Fin N, inner ℝ (m i • q i) (homogeneousAccel σ m q i)) =
      ∑ i : Fin N, ∑ j : Fin N, g i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [homogeneousAccel_apply, inner_sum, ← Finset.sum_erase_add Finset.univ (g i)
      (Finset.mem_univ i)]
    have hdiag : g i i = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    rw [hdiag, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hgj : g i j = m i * m j * ‖q j - q i‖ ^ (σ - 2) * inner ℝ (q i) (q j - q i) :=
      ite_eq_right_iff.mpr fun h ↦ (hji h).elim
    rw [hgj, real_inner_smul_left, real_inner_smul_right]
    ring
  have hpair : ∀ {i j : Fin N}, i ≠ j →
      g i j + g j i = -(m i * m j * ‖q i - q j‖ ^ σ) := by
    intro i j hij
    have hji : j ≠ i := Ne.symm hij
    have h1 : g i j = m i * m j * ‖q j - q i‖ ^ (σ - 2) * inner ℝ (q i) (q j - q i) :=
      ite_eq_right_iff.mpr fun h ↦ (hji h).elim
    have h2 : g j i = m j * m i * ‖q i - q j‖ ^ (σ - 2) * inner ℝ (q j) (q i - q j) :=
      ite_eq_right_iff.mpr fun h ↦ (hij h).elim
    have hinner : inner ℝ (q i) (q j - q i) + inner ℝ (q j) (q i - q j) = -‖q i - q j‖ ^ 2 := by
      have hsub : inner ℝ (q i) (q j - q i) = -inner ℝ (q i) (q i - q j) := by
        rw [← neg_sub (q i) (q j), inner_neg_right]
      rw [hsub, ← real_inner_self_eq_norm_sq, inner_sub_left]
      ring
    have hpos : 0 < ‖q i - q j‖ := hq.isCollisionFree.norm_sub_pos hij
    have hrpow : ‖q i - q j‖ ^ (σ - 2) * ‖q i - q j‖ ^ 2 = ‖q i - q j‖ ^ σ := by
      calc ‖q i - q j‖ ^ (σ - 2) * ‖q i - q j‖ ^ 2
          = ‖q i - q j‖ ^ (σ - 2) * ‖q i - q j‖ ^ ((2 : ℕ) : ℝ) := by norm_num
        _ = ‖q i - q j‖ ^ ((σ - 2) + 2) := (Real.rpow_add hpos (σ - 2) 2).symm
        _ = ‖q i - q j‖ ^ σ := by ring_nf
    calc g i j + g j i
        = m i * m j * ‖q i - q j‖ ^ (σ - 2) *
            (inner ℝ (q i) (q j - q i) + inner ℝ (q j) (q i - q j)) := by
            rw [h1, h2, norm_sub_rev]; ring
      _ = -(m i * m j * (‖q i - q j‖ ^ (σ - 2) * ‖q i - q j‖ ^ 2)) := by rw [hinner]; ring
      _ = -(m i * m j * ‖q i - q j‖ ^ σ) := by rw [hrpow]
  let S := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, g i j = ∑ p ∈ S, (g p.1 p.2 + g p.2 p.1) := by
    rw [← Finset.sum_product (f := fun p : Fin N × Fin N ↦ g p.1 p.2),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
        (fun p : Fin N × Fin N ↦ p.1 < p.2)]
    set S_not := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ ¬p.1 < p.2)
    rw [← Finset.sum_filter_add_sum_filter_not S_not (fun p : Fin N × Fin N ↦ p.2 < p.1)]
    have hdiag0 : ∑ p ∈ S_not.filter (fun p : Fin N × Fin N ↦ ¬p.2 < p.1), g p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp1 : ¬p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp2 : ¬p.2 < p.1 := (Finset.mem_filter.mp hp).2
      have heq : p.2 = p.1 := le_antisymm (not_lt.mp hp1) (not_lt.mp hp2)
      exact ite_eq_left_iff.mpr fun _ ↦ by simp [heq]
    have hswap : ∑ p ∈ S_not.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), g p.1 p.2 =
        ∑ p ∈ S, g p.2 p.1 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (Finset.mem_filter.mp hp).2⟩)
        (fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h ↦ by cases h; rfl)
        (fun q' hq' ↦ ⟨(q'.2, q'.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            not_lt.mpr (Finset.mem_filter.mp hq').2.le⟩, (Finset.mem_filter.mp hq').2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hdiag0, add_zero, hswap, ← Finset.sum_add_distrib]
  rw [← hlhs, hrhs, hsplit, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p hp ↦ hpair (ne_of_lt (Finset.mem_filter.mp hp).2)

/-- Negativity of the central multiplier: for $N \ge 2$ bodies with
positive masses, any centered non-collision central configuration has $\lambda < 0$. -/
theorem centralMultiplier_neg {σ : ℝ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hN : 2 ≤ N)
    {q : Fin N → V} {lam : ℝ} (hc : barycenter m q = 0)
    (hq : IsHomogeneousCentralConfigWith σ m q lam) :
    lam < 0 := by
  have hI : 0 < massNormSq m q := by
    simpa only [hc, sub_zero] using massNormSq_recenter_pos hm hN hq.isCollisionFree
  let S := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  have hS_nonempty : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      show (0 : ℕ) < 1 by omega⟩⟩
  have hS_pos : 0 < ∑ p ∈ S, m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ σ :=
    Finset.sum_pos (fun p hp ↦ mul_pos (mul_pos (hm p.1) (hm p.2))
      (Real.rpow_pos_of_pos (hq.isCollisionFree.norm_sub_pos
        (ne_of_lt (Finset.mem_filter.mp hp).2)) σ)) hS_nonempty
  have hid := lambda_mul_massNormSq_eq hc hq
  nlinarith

end MultiplierSign

/-! ### 3. Homographic equivariance, skew-adjoint operators, and Proposition 2.1 -/

section HomographicEquivariance

/-- Homographic equivariance of the homogeneous acceleration field: for $\rho > 0$ and any linear
isometry $R : V \simeq_{\mathrm{li}} V$,
$F_i^{(\sigma)}(\rho R q) = \rho^{\sigma - 1} R(F_i^{(\sigma)}(q))$. -/
theorem homogeneousAccel_smul_linearIsometry {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ρ : ℝ} (hρ : 0 < ρ) (R : V ≃ₗᵢ[ℝ] V) (σ : ℝ) (m : Fin N → ℝ)
    (q : Fin N → V) (i : Fin N) :
    homogeneousAccel σ m (fun j ↦ ρ • R (q j)) i =
      (ρ ^ (σ - 1)) • R (homogeneousAccel σ m q i) := by
  simp only [homogeneousAccel_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : q j = q i
  · simp [hji]
  · have hsub : q j - q i ≠ 0 := sub_ne_zero.mpr hji
    have hnorm : 0 < ‖q j - q i‖ := norm_pos_iff.mpr hsub
    have hdiff : ρ • R (q j) - ρ • R (q i) = ρ • R (q j - q i) := by
      rw [← smul_sub, ← map_sub]
    have hnorm_eq : ‖ρ • R (q j - q i)‖ = ρ * ‖q j - q i‖ := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le, R.norm_map]
    rw [hdiff, hnorm_eq, Real.mul_rpow hρ.le hnorm.le, map_smul, smul_smul, smul_smul]
    congr 1
    calc
      m j * (ρ ^ (σ - 2) * ‖q j - q i‖ ^ (σ - 2)) * ρ
        = (ρ ^ (σ - 2) * ρ ^ (1 : ℝ)) * (m j * ‖q j - q i‖ ^ (σ - 2)) := by
            rw [Real.rpow_one]; ring
      _ = ρ ^ ((σ - 2) + 1) * (m j * ‖q j - q i‖ ^ (σ - 2)) := by
            rw [← Real.rpow_add hρ]
      _ = ρ ^ (σ - 1) * (m j * ‖q j - q i‖ ^ (σ - 2)) := by
            ring_nf

end HomographicEquivariance

section OrthogonalAndComplexStructures

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthogonal endomorphism $Q \in O(V)$ on a real inner product space $V$:
$\langle Q u, Q v \rangle = \langle u, v \rangle$ for all $u, v \in V$. -/
def IsOrthogonalOp (Q : V →ₗ[ℝ] V) : Prop :=
  ∀ u v : V, inner ℝ (Q u) (Q v) = inner ℝ u v

@[grind =]
theorem isOrthogonalOp_iff {Q : V →ₗ[ℝ] V} :
    IsOrthogonalOp Q ↔ ∀ u v : V, inner ℝ (Q u) (Q v) = inner ℝ u v := by
  rfl

/-- An orthogonal complex structure $J$ on a real inner product space $V$: $J \in \mathfrak{so}(V)$
and $J^2 = -\mathrm{id}_V$. -/
def IsOrthogonalComplexStructure (J : V →ₗ[ℝ] V) : Prop :=
  IsSkewSymmetricLinearMap J ∧ J ∘ₗ J = -LinearMap.id

@[grind =]
theorem isOrthogonalComplexStructure_iff {J : V →ₗ[ℝ] V} :
    IsOrthogonalComplexStructure J ↔ IsSkewSymmetricLinearMap J ∧ J ∘ₗ J = -LinearMap.id := by
  rfl

/-- Any finite-dimensional real inner product space admitting an orthogonal complex structure has
even dimension. -/
theorem even_finrank_of_isOrthogonalComplexStructure {J : V →ₗ[ℝ] V}
    (hJ : IsOrthogonalComplexStructure J) :
    Even (Module.finrank ℝ V) := by
  have hdet : (LinearMap.det J) ^ 2 = (-1 : ℝ) ^ Module.finrank ℝ V := by
    calc
      (LinearMap.det J) ^ 2 = LinearMap.det (J ∘ₗ J) := by rw [sq, LinearMap.det_comp]
      _ = LinearMap.det ((-1 : ℝ) • LinearMap.id : V →ₗ[ℝ] V) := by rw [hJ.2, neg_one_smul]
      _ = (-1 : ℝ) ^ Module.finrank ℝ V := by rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  by_contra hnot
  have hodd : Odd (Module.finrank ℝ V) := Nat.not_even_iff_odd.mp hnot
  rw [hodd.neg_one_pow] at hdet
  linarith [sq_nonneg (LinearMap.det J)]

private theorem isOrthogonalOp_norm {Q : V →ₗ[ℝ] V} (hQ : IsOrthogonalOp Q) (u : V) :
    ‖Q u‖ = ‖u‖ := by
  have hsq : ‖Q u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hQ u u]
  nlinarith [norm_nonneg (Q u), norm_nonneg u]

private theorem isOrthogonalOp_injective {Q : V →ₗ[ℝ] V} (hQ : IsOrthogonalOp Q) :
    Function.Injective Q := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu; rw [LinearMap.mem_ker] at hu
  exact norm_eq_zero.mp (by rw [← isOrthogonalOp_norm hQ u, hu, norm_zero])

private def isOrthogonalOp_linearIsometryEquiv [FiniteDimensional ℝ V] {Q : V →ₗ[ℝ] V}
    (hQ : IsOrthogonalOp Q) : V ≃ₗᵢ[ℝ] V :=
  let hinj := isOrthogonalOp_injective hQ
  { LinearEquiv.ofBijective Q ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩ with
    norm_map' := isOrthogonalOp_norm hQ }

private theorem isOrthogonalCLM_adjoint_comp_self [FiniteDimensional ℝ V] {Q : V →L[ℝ] V}
    (hQ : IsOrthogonalOp (Q : V →ₗ[ℝ] V)) :
    ContinuousLinearMap.adjoint Q ∘L Q = ContinuousLinearMap.id ℝ V := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.id_apply]
  exact hQ u v

private theorem isOrthogonalCLM_self_comp_adjoint [FiniteDimensional ℝ V] {Q : V →L[ℝ] V}
    (hQ : IsOrthogonalOp (Q : V →ₗ[ℝ] V)) :
    Q ∘L ContinuousLinearMap.adjoint Q = ContinuousLinearMap.id ℝ V := by
  let Qiso := isOrthogonalOp_linearIsometryEquiv hQ
  have hadj : ∀ u : V, ContinuousLinearMap.adjoint Q u = Qiso.symm u := fun u ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    calc
      inner ℝ u (Q v) = inner ℝ (Qiso (Qiso.symm u)) (Qiso v) := by rw [Qiso.apply_symm_apply]; rfl
      _ = inner ℝ (Qiso.symm u) v := Qiso.inner_map_map _ _
  ext u
  rw [ContinuousLinearMap.comp_apply, hadj u, ContinuousLinearMap.id_apply]
  exact Qiso.apply_symm_apply u

private theorem isSkewSymmetricCLM_iff_adjoint_eq_neg [FiniteDimensional ℝ V] {L : V →L[ℝ] V} :
    IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V) ↔ ContinuousLinearMap.adjoint L = -L := by
  rw [isSkewSymmetricLinearMap_iff]
  constructor
  · intro hL
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    have hu : inner ℝ (L u) v + inner ℝ u (L v) = 0 := hL u v
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    linarith
  · intro hadj u v
    change inner ℝ (L u) v + inner ℝ u (L v) = 0
    rw [← ContinuousLinearMap.adjoint_inner_right L u v, hadj, neg_apply, inner_neg_right,
      neg_add_cancel]

private theorem isSkewSymmetricCLM_eq_zero_of_comp_self_eq_zero {L : V →L[ℝ] V}
    (hL : IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V)) (hL2 : L ∘L L = 0) : L = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have h1 := (isSkewSymmetricLinearMap_iff.mp hL) (L u) u
  have hLuu : inner ℝ ((L ∘L L) u) u = 0 := by rw [hL2, zero_apply, inner_zero_left]
  change inner ℝ (L (L u)) u + inner ℝ (L u) (L u) = 0 at h1
  change inner ℝ (L (L u)) u = 0 at hLuu
  rw [hLuu, zero_add, real_inner_self_eq_norm_sq, sq_eq_zero_iff] at h1
  exact norm_eq_zero.mp h1

private theorem hasDerivAt_clm_adjoint [FiniteDimensional ℝ V]
    {R : ℝ → (V →L[ℝ] V)} {R' : V →L[ℝ] V} {t : ℝ} (hR : HasDerivAt R R' t) :
    HasDerivAt (fun s ↦ ContinuousLinearMap.adjoint (R s)) (ContinuousLinearMap.adjoint R') t :=
  (ContinuousLinearMap.adjoint : (V →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] V))
    |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hR

private theorem hasDerivAt_clm_comp
    {A B : ℝ → (V →L[ℝ] V)} {A' B' : V →L[ℝ] V} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s ∘L B s) (A' ∘L B t + A t ∘L B') t :=
  hA.mul hB

private theorem hasDerivAt_clm_apply
    {A : ℝ → (V →L[ℝ] V)} {A' : V →L[ℝ] V} {t : ℝ} (hA : HasDerivAt A A' t) (u : V) :
    HasDerivAt (fun s ↦ A s u) (A' u) t :=
  (ContinuousLinearMap.apply ℝ V u).hasFDerivAt.comp_hasDerivAt t hA

private theorem isSkewSymmetricCLM_smul (c : ℝ) {L : V →L[ℝ] V}
    (hL : IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V)) :
    IsSkewSymmetricLinearMap (((c • L : V →L[ℝ] V) : V →ₗ[ℝ] V)) := by
  rw [isSkewSymmetricLinearMap_iff]; intro u v
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination c * (isSkewSymmetricLinearMap_iff.mp hL u v)

private theorem isOrthogonalComplexStructure_inv_smul {h : ℝ} (hh : h ≠ 0) {L : V →L[ℝ] V}
    (hL_skew : IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V))
    (hL2 : L ∘L L = -(h ^ 2) • ContinuousLinearMap.id ℝ V) :
    IsOrthogonalComplexStructure (((h⁻¹ • L : V →L[ℝ] V) : V →ₗ[ℝ] V)) := by
  refine ⟨isSkewSymmetricCLM_smul h⁻¹ hL_skew, ?_⟩
  ext u
  have hclm : (h⁻¹ • L) ∘L (h⁻¹ • L) = -ContinuousLinearMap.id ℝ V := by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, hL2, smul_smul,
      show h⁻¹ * h⁻¹ * -(h ^ 2) = -1 by field_simp [hh], neg_one_smul]
  simpa using DFunLike.congr_fun hclm u

end OrthogonalAndComplexStructures

section HomographicReduction

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem is_const_on_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → E}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f t₁ = f t₂ := by
  have hle := hI.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (φ := 0) (C := 0)
    (fun s hs ↦ (hf s hs).hasFDerivAt.hasFDerivWithinAt)
    (fun s _ ↦ by simp) ht₂ ht₁
  simpa [sub_eq_zero] using hle

private theorem hasDerivAt_kinetic_plus_centrifugal {h : ℝ} {ρ : ℝ → ℝ} {s : ℝ}
    (hρ_pos : 0 < ρ s) (hρ1 : HasDerivAt ρ (deriv ρ s) s)
    (hρ2 : HasDerivAt (fun w ↦ deriv ρ w) (deriv (deriv ρ) s) s) :
    HasDerivAt (fun w ↦ (1 / 2 : ℝ) * deriv ρ w ^ 2 + h ^ 2 / (2 * ρ w ^ 2))
      (deriv ρ s * (deriv (deriv ρ) s - h ^ 2 / ρ s ^ 3)) s := by
  have hρs_ne : ρ s ≠ 0 := hρ_pos.ne'
  have hk : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * deriv ρ w ^ 2)
      ((1 / 2 : ℝ) * (2 * deriv ρ s ^ 1 * deriv (deriv ρ) s)) s :=
    (hρ2.fun_pow 2).const_mul (1 / 2 : ℝ)
  have hρsq : HasDerivAt (fun w ↦ 2 * ρ w ^ 2) (2 * (2 * ρ s ^ 1 * deriv ρ s)) s :=
    (hρ1.fun_pow 2).const_mul 2
  have hcent : HasDerivAt (fun w ↦ h ^ 2 / (2 * ρ w ^ 2))
      (h ^ 2 * (-(2 * (2 * ρ s ^ 1 * deriv ρ s)) / (2 * ρ s ^ 2) ^ 2)) s := by
    have hinv := (hρsq.inv (by positivity)).const_mul (h ^ 2)
    exact hinv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv])
  have hsum := hk.fun_add hcent
  have heq : (1 / 2 : ℝ) * (2 * deriv ρ s ^ 1 * deriv (deriv ρ) s) +
      h ^ 2 * (-(2 * (2 * ρ s ^ 1 * deriv ρ s)) / (2 * ρ s ^ 2) ^ 2) =
      deriv ρ s * (deriv (deriv ρ) s - h ^ 2 / ρ s ^ 3) := by
    field_simp [hρs_ne]; ring
  rwa [heq] at hsum

private theorem bodyAngularVelocity_isSkewSymmetric {I : Set ℝ} (hI_open : IsOpen I)
    {R : ℝ → (V →L[ℝ] V)} (hR_orth : ∀ t ∈ I, IsOrthogonalOp (R t : V →ₗ[ℝ] V))
    (hR1 : ∀ t ∈ I, HasDerivAt R (deriv R t) t) {t : ℝ} (ht : t ∈ I) :
    IsSkewSymmetricLinearMap
      ((ContinuousLinearMap.adjoint (R t) ∘L deriv R t : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  have hzero : ∀ u v : V, inner ℝ (R t u) (deriv R t v) + inner ℝ (deriv R t u) (R t v) = 0 := by
    intro u v
    have hconst := (hasDerivAt_clm_apply (hR1 t ht) u).inner ℝ (hasDerivAt_clm_apply (hR1 t ht) v)
    have hconst' := hconst.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦ (hR_orth s hs u v).symm)
    exact hconst'.unique (hasDerivAt_const t (inner ℝ u v))
  rw [isSkewSymmetricLinearMap_iff]; intro u v
  have hRΩ : R t ((ContinuousLinearMap.adjoint (R t) ∘L deriv R t) v) = deriv R t v := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_assoc,
      isOrthogonalCLM_self_comp_adjoint (hR_orth t ht), ContinuousLinearMap.id_comp]
  have h1 : inner ℝ ((ContinuousLinearMap.adjoint (R t) ∘L deriv R t) u) v =
      inner ℝ (deriv R t u) (R t v) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have h2 : inner ℝ u ((ContinuousLinearMap.adjoint (R t) ∘L deriv R t) v) =
      inner ℝ (R t u) (deriv R t v) := by
    rw [← hRΩ]
    exact (hR_orth t ht u ((ContinuousLinearMap.adjoint (R t) ∘L deriv R t) v)).symm
  change inner ℝ ((ContinuousLinearMap.adjoint (R t) ∘L deriv R t) u) v +
    inner ℝ u ((ContinuousLinearMap.adjoint (R t) ∘L deriv R t) v) = 0
  linarith [hzero u v]

private theorem homographic_ansatz_second_deriv {I : Set ℝ} (hI_open : IsOpen I)
    {ρ : ℝ → ℝ} (hρ1 : ∀ t ∈ I, HasDerivAt ρ (deriv ρ t) t)
    (hρ2 : ∀ t ∈ I, HasDerivAt (fun s ↦ deriv ρ s) (deriv (deriv ρ) t) t)
    {R : ℝ → (V →L[ℝ] V)} (hR_orth : ∀ t ∈ I, IsOrthogonalOp (R t : V →ₗ[ℝ] V))
    (hR1 : ∀ t ∈ I, HasDerivAt R (deriv R t) t)
    (hR2 : ∀ t ∈ I, HasDerivAt (fun s ↦ deriv R s) (deriv (deriv R) t) t)
    (u : V) {t : ℝ} (ht : t ∈ I) :
    let Ω : ℝ → (V →L[ℝ] V) := fun s ↦ ContinuousLinearMap.adjoint (R s) ∘L deriv R s
    HasDerivAt (fun s ↦ ρ s • R s u) (deriv (fun s ↦ ρ s • R s u) t) t ∧
      HasDerivAt (fun s ↦ deriv (fun w ↦ ρ w • R w u) s)
        (R t ((deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V + (2 * deriv ρ t) • Ω t +
          ρ t • deriv Ω t + ρ t • (Ω t ∘L Ω t)) u)) t := by
  intro Ω
  have hΩ_deriv : ∀ s ∈ I,
      HasDerivAt Ω (ContinuousLinearMap.adjoint (deriv R s) ∘L deriv R s +
        ContinuousLinearMap.adjoint (R s) ∘L deriv (deriv R) s) s := fun s hs ↦
    hasDerivAt_clm_comp (hasDerivAt_clm_adjoint (hR1 s hs)) (hR2 s hs)
  have hΩ_val : deriv Ω t = ContinuousLinearMap.adjoint (deriv R t) ∘L deriv R t +
      ContinuousLinearMap.adjoint (R t) ∘L deriv (deriv R) t :=
    (hΩ_deriv t ht).deriv
  have hRΩ_eq : ∀ s ∈ I, R s ∘L Ω s = deriv R s := fun s hs ↦ by
    dsimp only [Ω]
    rw [← ContinuousLinearMap.comp_assoc, isOrthogonalCLM_self_comp_adjoint (hR_orth s hs),
      ContinuousLinearMap.id_comp]
  have hR2_eq : deriv (deriv R) t = R t ∘L (Ω t ∘L Ω t + deriv Ω t) := by
    have hd_comp := hasDerivAt_clm_comp (hR1 t ht) (hΩ_deriv t ht)
    have hd_eq := (hR2 t ht).unique (hd_comp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦ (hRΩ_eq s hs).symm))
    rw [← hΩ_val, ← hRΩ_eq t ht, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_add] at hd_eq
    exact hd_eq
  have hd1_fn : ∀ s ∈ I,
      HasDerivAt (fun w ↦ ρ w • R w u) (deriv ρ s • R s u + ρ s • deriv R s u) s := by
    intro s hs
    have h := (hρ1 s hs).fun_smul (hasDerivAt_clm_apply (hR1 s hs) u)
    rwa [add_comm] at h
  have hd1_val : ∀ s ∈ I,
      deriv (fun w ↦ ρ w • R w u) s = deriv ρ s • R s u + ρ s • deriv R s u := fun s hs ↦
    (hd1_fn s hs).deriv
  have hd2_a : HasDerivAt (fun s ↦ deriv ρ s • R s u)
      (deriv (deriv ρ) t • R t u + deriv ρ t • deriv R t u) t := by
    have h := (hρ2 t ht).fun_smul (hasDerivAt_clm_apply (hR1 t ht) u)
    rwa [add_comm] at h
  have hd2_b : HasDerivAt (fun s ↦ ρ s • deriv R s u)
      (deriv ρ t • deriv R t u + ρ t • deriv (deriv R) t u) t := by
    have h := (hρ1 t ht).fun_smul (hasDerivAt_clm_apply (hR2 t ht) u)
    rwa [add_comm] at h
  have hd2_raw := (hd2_a.fun_add hd2_b).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hI_open.mem_nhds ht) hd1_val)
  have hvec :
      (deriv (deriv ρ) t • R t u + deriv ρ t • deriv R t u) +
        (deriv ρ t • deriv R t u + ρ t • deriv (deriv R) t u) =
      R t ((deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V + (2 * deriv ρ t) • Ω t +
        ρ t • deriv Ω t + ρ t • (Ω t ∘L Ω t)) u) := by
    have hRu : deriv R t u = R t (Ω t u) := by
      rw [← ContinuousLinearMap.comp_apply, hRΩ_eq t ht]
    have hR2u : deriv (deriv R) t u = R t ((Ω t ∘L Ω t + deriv Ω t) u) := by
      rw [hR2_eq, ContinuousLinearMap.comp_apply]
    rw [hRu, hR2u]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
    module
  rw [hvec] at hd2_raw
  exact ⟨(hd1_fn t ht).congr_deriv (hd1_fn t ht).deriv.symm, hd2_raw⟩

/-- **Proposition 2.1 (Central homographic separation in arbitrary dimension)**:
Let $q = (q_1, \ldots, q_n)$ be a non-collision central configuration ($n \ge 2$), centered at
the origin ($c(m, q) = 0$) and spanning $V$
($\mathrm{span}_{\mathbb{R}}\{q_1, \ldots, q_n\} = \top$), with central multiplier $\lambda$. For
$C^2$ curves $\rho : I \to \mathbb{R}_{>0}$ and $R : I \to O(V)$ on an open convex time interval
$I \subseteq \mathbb{R}$, the homographic motion $x_i(t) = c_0 + t v + \rho(t) R(t) q_i$ solves
the homogeneous $N$-body equations `IsHomogeneousSolution I κ σ m x` if and only if there exist a
constant skew-adjoint endomorphism $L \in \mathfrak{so}(V)$ and a constant $h \ge 0$ such that
$\rho(t)^2 R(t)^{\dagger} \dot R(t) = L$, $L^2 = -h^2 \mathrm{id}_V$, and
$\ddot\rho(t) - h^2 / \rho(t)^3 = \kappa \lambda \rho(t)^{\sigma - 1}$ for all $t \in I$. -/
theorem central_homographic_reduction (hN : 2 ≤ N)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {κ σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V} {lam : ℝ}
    (hc : barycenter m q = 0) (hq : IsHomogeneousCentralConfigWith σ m q lam)
    (hspan : Submodule.span ℝ (Set.range q) = ⊤)
    (c₀ v : V) {ρ : ℝ → ℝ} (hρ_pos : ∀ t ∈ I, 0 < ρ t)
    (hρ1 : ∀ t ∈ I, HasDerivAt ρ (deriv ρ t) t)
    (hρ2 : ∀ t ∈ I, HasDerivAt (fun s ↦ deriv ρ s) (deriv (deriv ρ) t) t)
    {R : ℝ → (V →L[ℝ] V)} (hR_orth : ∀ t ∈ I, IsOrthogonalOp (R t : V →ₗ[ℝ] V))
    (hR1 : ∀ t ∈ I, HasDerivAt R (deriv R t) t)
    (hR2 : ∀ t ∈ I, HasDerivAt (fun s ↦ deriv R s) (deriv (deriv R) t) t) :
    IsHomogeneousSolution I κ σ m (fun i t ↦ c₀ + t • v + ρ t • R t (q i)) ↔
      ∃ (L : V →L[ℝ] V) (h : ℝ),
        IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V) ∧ 0 ≤ h ∧
        L ∘L L = -(h ^ 2) • ContinuousLinearMap.id ℝ V ∧
        (∀ t ∈ I, (ρ t ^ 2) • (ContinuousLinearMap.adjoint (R t) ∘L deriv R t) = L) ∧
        (∀ t ∈ I, deriv (deriv ρ) t - h ^ 2 / ρ t ^ 3 = κ * lam * ρ t ^ (σ - 1)) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · constructor
    · intro _
      refine ⟨0, 0, by simp [isSkewSymmetricLinearMap_iff], le_rfl, by simp,
        fun _ ht ↦ ht.elim, fun _ ht ↦ ht.elim⟩
    · intro _ i t ht; exact ht.elim
  let Ω : ℝ → (V →L[ℝ] V) := fun s ↦ ContinuousLinearMap.adjoint (R s) ∘L deriv R s
  have hΩ_skew : ∀ t ∈ I, IsSkewSymmetricLinearMap (Ω t : V →ₗ[ℝ] V) := fun t ht ↦
    bodyAngularVelocity_isSkewSymmetric hI_open hR_orth hR1 ht
  have hΩ_deriv : ∀ t ∈ I,
      HasDerivAt Ω (ContinuousLinearMap.adjoint (deriv R t) ∘L deriv R t +
        ContinuousLinearMap.adjoint (R t) ∘L deriv (deriv R) t) t := fun t ht ↦
    hasDerivAt_clm_comp (hasDerivAt_clm_adjoint (hR1 t ht)) (hR2 t ht)
  have hforce : ∀ t ∈ I, ∀ (i : Fin N),
      κ • homogeneousAccel σ m (fun j ↦ ρ t • R t (q j)) i =
        R t (((κ * lam * ρ t ^ (σ - 1)) • ContinuousLinearMap.id ℝ V) (q i)) := by
    intro t ht i
    let Riso := isOrthogonalOp_linearIsometryEquiv (hR_orth t ht)
    have hacc : homogeneousAccel σ m (fun j ↦ ρ t • R t (q j)) i =
        (ρ t ^ (σ - 1)) • R t (homogeneousAccel σ m q i) :=
      homogeneousAccel_smul_linearIsometry (hρ_pos t ht) Riso σ m q i
    rw [hacc, hq.accel_eq i, hc, sub_zero, map_smul, smul_smul, smul_smul,
      smul_apply, ContinuousLinearMap.id_apply, map_smul]
    congr 1; ring
  rw [isHomogeneousSolution_add_linear_iff hI_open]
  constructor
  · intro hsol
    have hop : ∀ t ∈ I,
        deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V + (2 * deriv ρ t) • Ω t +
          ρ t • deriv Ω t + ρ t • (Ω t ∘L Ω t) =
        (κ * lam * ρ t ^ (σ - 1)) • ContinuousLinearMap.id ℝ V := by
      intro t ht; ext u
      have hmem : u ∈ Submodule.span ℝ (Set.range q) := by rw [hspan]; trivial
      induction hmem using Submodule.span_induction with
      | mem _ hq_mem =>
        rcases hq_mem with ⟨i, rfl⟩
        have heq := (hsol i t ht).2.unique
          (homographic_ansatz_second_deriv hI_open hρ1 hρ2 hR_orth hR1 hR2 (q i) ht).2
        rw [hforce t ht i] at heq
        exact isOrthogonalOp_injective (hR_orth t ht) heq.symm
      | zero => simp
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
      | smul a x _ hx => simp only [map_smul, hx]
    have hskew_part : ∀ t ∈ I, (2 * deriv ρ t) • Ω t + ρ t • deriv Ω t = 0 := by
      intro t ht
      have hadj_op := congr_arg ContinuousLinearMap.adjoint (hop t ht)
      have hadj_Ω : ContinuousLinearMap.adjoint (Ω t) = -Ω t :=
        isSkewSymmetricCLM_iff_adjoint_eq_neg.mp (hΩ_skew t ht)
      have hadj_dΩ : ContinuousLinearMap.adjoint (deriv Ω t) = -deriv Ω t := by
        have hΩ1 : HasDerivAt Ω (deriv Ω t) t :=
          (hΩ_deriv t ht).congr_deriv (hΩ_deriv t ht).deriv.symm
        have h1 : HasDerivAt (fun s ↦ -Ω s) (ContinuousLinearMap.adjoint (deriv Ω t)) t :=
          (hasDerivAt_clm_adjoint hΩ1).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦
              (isSkewSymmetricCLM_iff_adjoint_eq_neg.mp (hΩ_skew s hs)).symm)
        exact h1.unique hΩ1.neg
      simp only [map_add, map_smul, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.adjoint_comp, hadj_Ω, hadj_dΩ,
        ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg] at hadj_op
      have hdiff := congr_arg₂ (· - ·) (hop t ht) hadj_op
      rw [sub_self, add_sub_add_right_eq_sub,
        add_assoc (deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V),
        add_assoc (deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V),
        add_sub_add_left_eq_sub] at hdiff
      have htwo : (2 : ℝ) • ((2 * deriv ρ t) • Ω t + ρ t • deriv Ω t) = 0 := by
        rw [two_smul, ← sub_neg_eq_add, neg_add, ← smul_neg, ← smul_neg]
        exact hdiff
      exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
    have hsym_part : ∀ t ∈ I,
        deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V + ρ t • (Ω t ∘L Ω t) =
          (κ * lam * ρ t ^ (σ - 1)) • ContinuousLinearMap.id ℝ V := by
      intro t ht; have h := hop t ht
      rw [add_assoc (deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V),
        add_right_comm _ _ (ρ t • (Ω t ∘L Ω t)), hskew_part t ht, add_zero] at h
      exact h
    have hL_deriv : ∀ t ∈ I, HasDerivAt (fun s ↦ (ρ s ^ 2) • Ω s) 0 t := by
      intro t ht
      have hρsq : HasDerivAt (fun s ↦ ρ s ^ 2) (2 * ρ t * deriv ρ t) t := by
        simpa [pow_one] using (hρ1 t ht).fun_pow 2
      have hprod := hρsq.fun_smul (hΩ_deriv t ht)
      rw [← (hΩ_deriv t ht).deriv] at hprod
      have hzero : ρ t ^ 2 • deriv Ω t + (2 * ρ t * deriv ρ t) • Ω t = 0 := by
        calc ρ t ^ 2 • deriv Ω t + (2 * ρ t * deriv ρ t) • Ω t
            = ρ t • ((2 * deriv ρ t) • Ω t + ρ t • deriv Ω t) := by
                rw [add_comm, smul_add, smul_smul, smul_smul, sq]; ring_nf
          _ = 0 := by rw [hskew_part t ht, smul_zero]
      rwa [hzero] at hprod
    let L : V →L[ℝ] V := (ρ t₀ ^ 2) • Ω t₀
    have hL_eq : ∀ t ∈ I, (ρ t ^ 2) • Ω t = L := fun t ht ↦
      is_const_on_of_hasDerivAt_zero hI_conv hL_deriv ht ht₀
    have hL_skew : IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V) :=
      isSkewSymmetricCLM_smul (ρ t₀ ^ 2) (hΩ_skew t₀ ht₀)
    have hΩ_from_L : ∀ t ∈ I, Ω t = (ρ t ^ 2)⁻¹ • L := fun t ht ↦ by
      rw [← hL_eq t ht, inv_smul_smul₀ (pow_ne_zero 2 (hρ_pos t ht).ne')]
    let w : V := q ⟨1, by omega⟩ - q ⟨0, by omega⟩
    have hw_ne : w ≠ 0 := hq.isCollisionFree.sub_ne_zero (by simp [Fin.ext_iff])
    let u : V := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    let c : ℝ := ρ t₀ ^ 3 * (κ * lam * ρ t₀ ^ (σ - 1) - deriv (deriv ρ) t₀)
    have hL2_c : L ∘L L = c • ContinuousLinearMap.id ℝ V := by
      have hs0 := hsym_part t₀ ht₀
      rw [hΩ_from_L t₀ ht₀, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        smul_smul] at hs0
      have hρ0_ne : ρ t₀ ≠ 0 := (hρ_pos t₀ ht₀).ne'
      have hmul := congr_arg (fun T : V →L[ℝ] V ↦ (ρ t₀ ^ 3) • T) hs0
      rw [smul_add, smul_smul, smul_smul, smul_smul] at hmul
      have hcoeff : ρ t₀ ^ 3 * (ρ t₀ * (ρ t₀ ^ 2)⁻¹) * (ρ t₀ ^ 2)⁻¹ = 1 := by field_simp [hρ0_ne]
      rw [hcoeff, one_smul] at hmul
      calc L ∘L L = (ρ t₀ ^ 3 * deriv (deriv ρ) t₀) • ContinuousLinearMap.id ℝ V + L ∘L L -
            (ρ t₀ ^ 3 * deriv (deriv ρ) t₀) • ContinuousLinearMap.id ℝ V := by abel
        _ = (ρ t₀ ^ 3 * (κ * lam * ρ t₀ ^ (σ - 1))) • ContinuousLinearMap.id ℝ V -
            (ρ t₀ ^ 3 * deriv (deriv ρ) t₀) • ContinuousLinearMap.id ℝ V := by rw [hmul, smul_smul]
        _ = c • ContinuousLinearMap.id ℝ V := by rw [← sub_smul]; dsimp only [c]; congr 1; ring
    have hc_le : c ≤ 0 := by
      have hcu : inner ℝ ((L ∘L L) u) u = c := by
        rw [hL2_c, smul_apply, ContinuousLinearMap.id_apply,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      have hLu : inner ℝ ((L ∘L L) u) u = -‖L u‖ ^ 2 := by
        have h1 := (isSkewSymmetricLinearMap_iff.mp hL_skew) (L u) u
        change inner ℝ (L (L u)) u + inner ℝ (L u) (L u) = 0 at h1
        change inner ℝ (L (L u)) u = -‖L u‖ ^ 2
        rw [real_inner_self_eq_norm_sq] at h1; linarith
      nlinarith [sq_nonneg ‖L u‖]
    let h : ℝ := Real.sqrt (-c)
    have hL2 : L ∘L L = -(h ^ 2) • ContinuousLinearMap.id ℝ V := by
      rw [hL2_c, Real.sq_sqrt (by linarith), neg_neg]
    refine ⟨L, h, hL_skew, Real.sqrt_nonneg _, hL2, hL_eq, fun t ht ↦ ?_⟩
    have hst := hsym_part t ht
    rw [hΩ_from_L t ht, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_smul, hL2, smul_smul, smul_smul] at hst
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have happly : deriv (deriv ρ) t +
        ρ t * ((ρ t ^ 2)⁻¹ * (ρ t ^ 2)⁻¹ * -(h ^ 2)) = κ * lam * ρ t ^ (σ - 1) := by
      have h1 := congr_arg (fun T : V →L[ℝ] V ↦ inner ℝ (T u) u) hst
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
        real_inner_smul_left, huu, mul_one] at h1
      linarith
    have hρt_ne : ρ t ≠ 0 := (hρ_pos t ht).ne'
    have hsimp : ρ t * ((ρ t ^ 2)⁻¹ * (ρ t ^ 2)⁻¹ * -(h ^ 2)) = -(h ^ 2 / ρ t ^ 3) := by
      field_simp [hρt_ne]
    linarith
  · rintro ⟨L, h, _, _, hL2, hL_eq, hρ_ode⟩ i t ht
    have hΩ_eq : ∀ s ∈ I, Ω s = (ρ s ^ 2)⁻¹ • L := fun s hs ↦ by
      rw [← hL_eq s hs, inv_smul_smul₀ (pow_ne_zero 2 (hρ_pos s hs).ne')]
    have hdΩ_val : deriv Ω t = (-2 * deriv ρ t / ρ t ^ 3) • L := by
      have hρsq : HasDerivAt (fun s ↦ ρ s ^ 2) (2 * ρ t * deriv ρ t) t := by
        simpa [pow_one] using (hρ1 t ht).fun_pow 2
      have hd_fn := ((hρsq.inv (pow_ne_zero 2 (hρ_pos t ht).ne')).smul_const L)
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds ht) hΩ_eq)
      have hdrv : deriv Ω t = (-(2 * ρ t * deriv ρ t) / (ρ t ^ 2) ^ 2) • L := by
        simpa [Pi.inv_def] using hd_fn.deriv
      rw [hdrv]
      have hρt_ne : ρ t ≠ 0 := (hρ_pos t ht).ne'
      congr 1; field_simp [hρt_ne]
    have hans := homographic_ansatz_second_deriv hI_open hρ1 hρ2 hR_orth hR1 hR2 (q i) ht
    dsimp only at hans
    have hρt_ne : ρ t ≠ 0 := (hρ_pos t ht).ne'
    have hop_eq :
        deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V + (2 * deriv ρ t) • Ω t +
          ρ t • deriv Ω t + ρ t • (Ω t ∘L Ω t) =
        (κ * lam * ρ t ^ (σ - 1)) • ContinuousLinearMap.id ℝ V := by
      rw [hΩ_eq t ht, hdΩ_val, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        smul_smul, hL2, smul_smul, smul_smul, smul_smul,
        add_assoc (deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V),
        ← add_smul (2 * deriv ρ t * (ρ t ^ 2)⁻¹)]
      have hskew0 : (2 * deriv ρ t * (ρ t ^ 2)⁻¹ + ρ t * (-2 * deriv ρ t / ρ t ^ 3)) = 0 := by
        field_simp [hρt_ne]; ring
      have hsym0 : ρ t * (ρ t ^ 2)⁻¹ * (ρ t ^ 2)⁻¹ * -(h ^ 2) = -(h ^ 2 / ρ t ^ 3) := by
        field_simp [hρt_ne]
      rw [hskew0, zero_smul, add_zero, smul_smul, hsym0, ← add_smul]
      congr 1; linarith [hρ_ode t ht]
    have hacc_eq :
        R t ((deriv (deriv ρ) t • ContinuousLinearMap.id ℝ V + (2 * deriv ρ t) • Ω t +
          ρ t • deriv Ω t + ρ t • (Ω t ∘L Ω t)) (q i)) =
        κ • homogeneousAccel σ m (fun j ↦ ρ t • R t (q j)) i := by
      rw [hop_eq, hforce t ht i]
    rwa [hacc_eq] at hans

/-- Homothetic branch ($h = 0$) of Proposition 2.1 on a
convex time interval $I \subseteq \mathbb{R}$ containing $t_0$: when $h = 0$, $L = 0$,
$R(t) = R(t_0)$ is constant on $I$, and $\ddot\rho = \kappa \lambda \rho^{\sigma - 1}$ on $I$. -/
theorem homothetic_branch_of_h_eq_zero {I : Set ℝ} (hI_conv : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {κ σ lam : ℝ}
    {L : V →L[ℝ] V} (hL_skew : IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V))
    (hL2 : L ∘L L = -((0 : ℝ) ^ 2) • ContinuousLinearMap.id ℝ V)
    {ρ : ℝ → ℝ} (hρ_pos : ∀ t ∈ I, 0 < ρ t)
    {R : ℝ → (V →L[ℝ] V)} (hR_orth : ∀ t ∈ I, IsOrthogonalOp (R t : V →ₗ[ℝ] V))
    (hR1 : ∀ t ∈ I, HasDerivAt R (deriv R t) t)
    (hL_eq : ∀ t ∈ I, (ρ t ^ 2) • (ContinuousLinearMap.adjoint (R t) ∘L deriv R t) = L)
    (hρ_ode : ∀ t ∈ I, deriv (deriv ρ) t - (0 : ℝ) ^ 2 / ρ t ^ 3 = κ * lam * ρ t ^ (σ - 1)) :
    L = 0 ∧ (∀ t ∈ I, R t = R t₀) ∧
      (∀ t ∈ I, deriv (deriv ρ) t = κ * lam * ρ t ^ (σ - 1)) := by
  have hL_zero : L = 0 :=
    isSkewSymmetricCLM_eq_zero_of_comp_self_eq_zero hL_skew (by simpa using hL2)
  have hR_zero : ∀ s ∈ I, HasDerivAt R 0 s := fun s hs ↦ by
    have h := hL_eq s hs
    rw [hL_zero] at h
    have hΩ0 : ContinuousLinearMap.adjoint (R s) ∘L deriv R s = 0 :=
      (smul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (hρ_pos s hs).ne')
    have hd0 : deriv R s = 0 := by
      rw [← ContinuousLinearMap.id_comp (deriv R s),
        ← isOrthogonalCLM_self_comp_adjoint (hR_orth s hs),
        ContinuousLinearMap.comp_assoc, hΩ0, ContinuousLinearMap.comp_zero]
    exact hd0 ▸ hR1 s hs
  refine ⟨hL_zero, fun t ht ↦ is_const_on_of_hasDerivAt_zero hI_conv hR_zero ht ht₀,
    fun t ht ↦ by simpa using hρ_ode t ht⟩

/-- Odd-dimensional rigidity: when
$\dim V$ is odd, every solution of the reduced homographic system on a convex time interval
$I \subseteq \mathbb{R}$ containing $t_0$ lies in the homothetic branch
($h = 0$, $L = 0$, $R(t) = R(t_0)$ constant on $I$, and
$\ddot\rho = \kappa\lambda\rho^{\sigma - 1}$ on $I$). -/
theorem homothetic_of_odd_finrank {I : Set ℝ} (hI_conv : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {κ σ lam h : ℝ} (hodd : Odd (Module.finrank ℝ V))
    {L : V →L[ℝ] V} (hL_skew : IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V))
    (hL2 : L ∘L L = -(h ^ 2) • ContinuousLinearMap.id ℝ V)
    {ρ : ℝ → ℝ} (hρ_pos : ∀ t ∈ I, 0 < ρ t)
    {R : ℝ → (V →L[ℝ] V)} (hR_orth : ∀ t ∈ I, IsOrthogonalOp (R t : V →ₗ[ℝ] V))
    (hR1 : ∀ t ∈ I, HasDerivAt R (deriv R t) t)
    (hL_eq : ∀ t ∈ I, (ρ t ^ 2) • (ContinuousLinearMap.adjoint (R t) ∘L deriv R t) = L)
    (hρ_ode : ∀ t ∈ I, deriv (deriv ρ) t - h ^ 2 / ρ t ^ 3 = κ * lam * ρ t ^ (σ - 1)) :
    h = 0 ∧ L = 0 ∧ (∀ t ∈ I, R t = R t₀) ∧
      (∀ t ∈ I, deriv (deriv ρ) t = κ * lam * ρ t ^ (σ - 1)) := by
  have hh0 : h = 0 := by
    by_contra hh_ne
    exact (Nat.not_even_iff_odd.mpr hodd) (even_finrank_of_isOrthogonalComplexStructure
      (isOrthogonalComplexStructure_inv_smul hh_ne hL_skew hL2))
  subst hh0
  exact ⟨rfl, homothetic_branch_of_h_eq_zero hI_conv ht₀ hL_skew hL2 hρ_pos hR_orth hR1
    hL_eq hρ_ode⟩

/-- Isoclinic rotational branch ($h > 0$) of Proposition 2.1 on an open convex time interval $I
\subseteq \mathbb{R}$
containing $t_0$: $J = h^{-1} L$ is an orthogonal complex structure, $\dim V$ is even, and
constructing $\theta(t) = \int_{t_0}^t h / \rho(s)^2 \, ds$ gives
$R(t) = R(t_0)(\cos\theta(t)\,I + \sin\theta(t)\,J)$ together with the planar-type two-scalar
system for $(\rho, \theta)$ on $I$. -/
theorem rotational_branch_isoclinic {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {κ σ lam h : ℝ} (hh : 0 < h)
    {L : V →L[ℝ] V} (hL_skew : IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V))
    (hL2 : L ∘L L = -(h ^ 2) • ContinuousLinearMap.id ℝ V)
    {ρ : ℝ → ℝ} (hρ_pos : ∀ t ∈ I, 0 < ρ t)
    (hρ1 : ∀ t ∈ I, HasDerivAt ρ (deriv ρ t) t)
    {R : ℝ → (V →L[ℝ] V)} (hR_orth : ∀ t ∈ I, IsOrthogonalOp (R t : V →ₗ[ℝ] V))
    (hR1 : ∀ t ∈ I, HasDerivAt R (deriv R t) t)
    (hL_eq : ∀ t ∈ I, (ρ t ^ 2) • (ContinuousLinearMap.adjoint (R t) ∘L deriv R t) = L)
    (hρ_ode : ∀ t ∈ I, deriv (deriv ρ) t - h ^ 2 / ρ t ^ 3 = κ * lam * ρ t ^ (σ - 1)) :
    let J : V →L[ℝ] V := h⁻¹ • L
    IsOrthogonalComplexStructure (J : V →ₗ[ℝ] V) ∧
      Even (Module.finrank ℝ V) ∧
      ∃ θ : ℝ → ℝ,
        θ t₀ = 0 ∧
        (∀ t ∈ I, HasDerivAt θ (h / ρ t ^ 2) t) ∧
        (∀ t ∈ I, R t = R t₀ ∘L (Real.cos (θ t) • ContinuousLinearMap.id ℝ V +
          Real.sin (θ t) • J)) ∧
        (∀ t ∈ I,
          deriv (deriv ρ) t - ρ t * (deriv θ t) ^ 2 = κ * lam * ρ t ^ (σ - 1) ∧
          2 * deriv ρ t * deriv θ t + ρ t * deriv (deriv θ) t = 0) := by
  intro J
  let θ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, h / ρ s ^ 2
  have hθ0 : θ t₀ = 0 := intervalIntegral.integral_same
  have hρ_cont : ContinuousOn ρ I := fun s hs ↦ (hρ1 s hs).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn (fun s : ℝ ↦ h / ρ s ^ 2) I :=
    continuousOn_const.div (hρ_cont.pow 2) fun s hs ↦ pow_ne_zero 2 (hρ_pos s hs).ne'
  have hθ_hasDeriv : ∀ t ∈ I, HasDerivAt θ (h / ρ t ^ 2) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.mono (hI_conv.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hI_open hf_cont t ht)
      (hf_cont.continuousAt (hI_open.mem_nhds ht))
  have hθ_ode : ∀ t ∈ I, deriv θ t = h / ρ t ^ 2 := fun t ht ↦ (hθ_hasDeriv t ht).deriv
  have hθ1 : ∀ t ∈ I, HasDerivAt θ (deriv θ t) t := fun t ht ↦
    (hθ_ode t ht) ▸ hθ_hasDeriv t ht
  have hJ : IsOrthogonalComplexStructure (J : V →ₗ[ℝ] V) :=
    isOrthogonalComplexStructure_inv_smul hh.ne' hL_skew hL2
  have heven : Even (Module.finrank ℝ V) := even_finrank_of_isOrthogonalComplexStructure hJ
  have hR_form : ∀ t ∈ I,
      R t = R t₀ ∘L (Real.cos (θ t) • ContinuousLinearMap.id ℝ V + Real.sin (θ t) • J) := by
    let Q : ℝ → (V →L[ℝ] V) := fun s ↦
      Real.cos (θ s) • ContinuousLinearMap.id ℝ V + Real.sin (θ s) • J
    let Qinv : ℝ → (V →L[ℝ] V) := fun s ↦
      Real.cos (θ s) • ContinuousLinearMap.id ℝ V - Real.sin (θ s) • J
    have hQinvQ : ∀ s : ℝ, Qinv s ∘L Q s = ContinuousLinearMap.id ℝ V := by
      intro s; ext u
      simp only [Q, Qinv, ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_add, map_smul]
      have hJu : J (J u) = -u := by simpa using LinearMap.congr_fun hJ.2 u
      rw [hJu]
      calc Real.cos (θ s) • (Real.cos (θ s) • u - Real.sin (θ s) • J u) +
            Real.sin (θ s) • (Real.cos (θ s) • J u - Real.sin (θ s) • (-u))
          = (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) • u := by
            rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_neg,
              sub_neg_eq_add, add_smul, sq, sq, mul_comm (Real.sin (θ s)) (Real.cos (θ s))]; abel
        _ = u := by rw [Real.cos_sq_add_sin_sq (θ s), one_smul]
    have hdR_eq : ∀ s ∈ I, deriv R s = (deriv θ s) • (R s ∘L J) := by
      intro s hs
      have hρ2_ne : ρ s ^ 2 ≠ 0 := pow_ne_zero 2 (hρ_pos s hs).ne'
      have hΩ : ContinuousLinearMap.adjoint (R s) ∘L deriv R s = (ρ s ^ 2)⁻¹ • L := by
        rw [← hL_eq s hs, inv_smul_smul₀ hρ2_ne]
      have hdR : deriv R s = R s ∘L ((ρ s ^ 2)⁻¹ • L) := by
        rw [← ContinuousLinearMap.id_comp (deriv R s),
          ← isOrthogonalCLM_self_comp_adjoint (hR_orth s hs), ContinuousLinearMap.comp_assoc, hΩ]
      have hsmul_J : (deriv θ s) • J = (ρ s ^ 2)⁻¹ • L := by
        dsimp only [J]; rw [hθ_ode s hs, smul_smul]
        congr 1; have hh_ne : h ≠ 0 := hh.ne'; field_simp [hh_ne, hρ2_ne]
      rw [hdR, ← hsmul_J, ContinuousLinearMap.comp_smul]
    have hdQinv : ∀ s ∈ I, HasDerivAt Qinv (-(deriv θ s) • (J ∘L Qinv s)) s := by
      intro s hs
      have hcos : HasDerivAt (fun w ↦ Real.cos (θ w)) (-Real.sin (θ s) * deriv θ s) s :=
        (Real.hasDerivAt_cos (θ s)).comp s (hθ1 s hs)
      have hsin : HasDerivAt (fun w ↦ Real.sin (θ w)) (Real.cos (θ s) * deriv θ s) s :=
        (Real.hasDerivAt_sin (θ s)).comp s (hθ1 s hs)
      have hcomb := (hcos.smul_const (ContinuousLinearMap.id ℝ V)).fun_sub (hsin.smul_const J)
      have hvec : (-Real.sin (θ s) * deriv θ s) • ContinuousLinearMap.id ℝ V -
          (Real.cos (θ s) * deriv θ s) • J = -(deriv θ s) • (J ∘L Qinv s) := by
        ext u
        simp only [Qinv, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, map_sub, map_smul]
        have hJu : J (J u) = -u := by simpa using LinearMap.congr_fun hJ.2 u
        rw [hJu]; module
      rwa [hvec] at hcomb
    have hd_prod : ∀ s ∈ I, HasDerivAt (fun w ↦ R w ∘L Qinv w) 0 s := by
      intro s hs
      have hp := hasDerivAt_clm_comp (hR1 s hs) (hdQinv s hs)
      have h1 : deriv R s ∘L Qinv s = (deriv θ s) • (R s ∘L (J ∘L Qinv s)) := by
        rw [hdR_eq s hs, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
      have h2 : R s ∘L (-(deriv θ s) • (J ∘L Qinv s)) =
          -((deriv θ s) • (R s ∘L (J ∘L Qinv s))) := by
        rw [ContinuousLinearMap.comp_smul, neg_smul]
      rwa [h1, h2, add_neg_cancel] at hp
    have hconst_prod : ∀ t ∈ I, R t ∘L Qinv t = R t₀ ∘L Qinv t₀ := fun t ht ↦
      is_const_on_of_hasDerivAt_zero hI_conv hd_prod ht ht₀
    have hQinv0 : Qinv t₀ = ContinuousLinearMap.id ℝ V := by
      dsimp only [Qinv]; rw [hθ0, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero]
    intro t ht
    calc R t = (R t ∘L Qinv t) ∘L Q t := by
          rw [ContinuousLinearMap.comp_assoc, hQinvQ t, ContinuousLinearMap.comp_id]
      _ = (R t₀ ∘L Qinv t₀) ∘L Q t := by rw [hconst_prod t ht]
      _ = R t₀ ∘L Q t := by rw [hQinv0, ContinuousLinearMap.comp_id]
  refine ⟨hJ, heven, θ, hθ0, hθ_hasDeriv, hR_form, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hρt_ne : ρ t ≠ 0 := (hρ_pos t ht).ne'
    have hcent : ρ t * (deriv θ t) ^ 2 = h ^ 2 / ρ t ^ 3 := by
      rw [hθ_ode t ht]; field_simp [hρt_ne]
    rw [hcent]; exact hρ_ode t ht
  · have hρ2_ne : ρ t ^ 2 ≠ 0 := pow_ne_zero 2 (hρ_pos t ht).ne'
    have hρsq : HasDerivAt (fun s ↦ ρ s ^ 2) (2 * ρ t * deriv ρ t) t := by
      simpa [pow_one] using (hρ1 t ht).fun_pow 2
    have hinv : HasDerivAt (fun s ↦ (ρ s ^ 2)⁻¹)
        (-(2 * ρ t * deriv ρ t) / (ρ t ^ 2) ^ 2) t := hρsq.inv hρ2_ne
    have hdθ2 : deriv (deriv θ) t = h * (-(2 * ρ t * deriv ρ t) / (ρ t ^ 2) ^ 2) := by
      have hd_fn : HasDerivAt (fun s ↦ h / ρ s ^ 2)
          (h * (-(2 * ρ t * deriv ρ t) / (ρ t ^ 2) ^ 2)) t := by
        simpa only [div_eq_mul_inv] using hinv.const_mul h
      exact (hd_fn.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI_open.mem_nhds ht) hθ_ode)).deriv
    rw [hθ_ode t ht, hdθ2]
    have hρt_ne : ρ t ≠ 0 := (hρ_pos t ht).ne'
    field_simp [hρt_ne]; ring

/-- Converse for the isoclinic rotational branch on a convex time interval $I \subseteq \mathbb{R}$
containing $t_0$: given an orthogonal complex structure $J$, an orthogonal initial frame $R_0$, and
scalar functions $(\rho, \theta)$ solving the two-scalar system on $I$ with
$h = \rho(t_0)^2 \dot\theta(t_0)$, the isoclinic curve
$R(t) = R_0(\cos\theta(t)\,I + \sin\theta(t)\,J)$ and $L = h J$ solve the reduced operator system
of Proposition 2.1 on $I$. -/
theorem isoclinic_rotation_solves_reduced_system {I : Set ℝ} (hI_conv : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {κ σ lam : ℝ}
    {J : V →L[ℝ] V} (hJ : IsOrthogonalComplexStructure (J : V →ₗ[ℝ] V))
    {R₀ : V →L[ℝ] V} (hR₀ : IsOrthogonalOp (R₀ : V →ₗ[ℝ] V))
    {ρ θ : ℝ → ℝ} (hρ_pos : ∀ t ∈ I, 0 < ρ t)
    (hρ1 : ∀ t ∈ I, HasDerivAt ρ (deriv ρ t) t)
    (hθ1 : ∀ t ∈ I, HasDerivAt θ (deriv θ t) t)
    (hθ2 : ∀ t ∈ I, HasDerivAt (fun s ↦ deriv θ s) (deriv (deriv θ) t) t)
    (h_sys1 : ∀ t ∈ I, deriv (deriv ρ) t - ρ t * (deriv θ t) ^ 2 = κ * lam * ρ t ^ (σ - 1))
    (h_sys2 : ∀ t ∈ I, 2 * deriv ρ t * deriv θ t + ρ t * deriv (deriv θ) t = 0) :
    let h : ℝ := ρ t₀ ^ 2 * deriv θ t₀
    let L : V →L[ℝ] V := h • J
    let R : ℝ → (V →L[ℝ] V) := fun t ↦
      R₀ ∘L (Real.cos (θ t) • ContinuousLinearMap.id ℝ V + Real.sin (θ t) • J)
    IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V) ∧
      L ∘L L = -(h ^ 2) • ContinuousLinearMap.id ℝ V ∧
      (∀ t ∈ I, IsOrthogonalOp (R t : V →ₗ[ℝ] V)) ∧
      (∀ t ∈ I, HasDerivAt R (deriv R t) t) ∧
      (∀ t ∈ I, (ρ t ^ 2) • (ContinuousLinearMap.adjoint (R t) ∘L deriv R t) = L) ∧
      (∀ t ∈ I, deriv (deriv ρ) t - h ^ 2 / ρ t ^ 3 = κ * lam * ρ t ^ (σ - 1)) := by
  intro h L R
  have hJ2_clm : J ∘L J = -ContinuousLinearMap.id ℝ V := by
    ext u; simpa using LinearMap.congr_fun hJ.2 u
  have hL_skew : IsSkewSymmetricLinearMap (L : V →ₗ[ℝ] V) := isSkewSymmetricCLM_smul h hJ.1
  have hL2 : L ∘L L = -(h ^ 2) • ContinuousLinearMap.id ℝ V := by
    dsimp only [L]
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, hJ2_clm,
      smul_neg, ← neg_smul, sq]
  have hR_orth : ∀ t ∈ I, IsOrthogonalOp (R t : V →ₗ[ℝ] V) := by
    intro t _ u v
    have hJuJv : inner ℝ (J u) (J v) = inner ℝ u v := by
      have h1 := (isSkewSymmetricLinearMap_iff.mp hJ.1) u (J v)
      have hJJv : J (J v) = -v := by simpa using LinearMap.congr_fun hJ.2 v
      change inner ℝ (J u) (J v) + inner ℝ u (J (J v)) = 0 at h1
      rw [hJJv, inner_neg_right] at h1; linarith
    have hcross : inner ℝ u (J v) + inner ℝ (J u) v = 0 := by
      have h1 := (isSkewSymmetricLinearMap_iff.mp hJ.1) u v
      change inner ℝ (J u) v + inner ℝ u (J v) = 0 at h1; linarith
    change inner ℝ ((R₀ : V →ₗ[ℝ] V) (Real.cos (θ t) • u + Real.sin (θ t) • J u))
      ((R₀ : V →ₗ[ℝ] V) (Real.cos (θ t) • v + Real.sin (θ t) • J v)) = inner ℝ u v
    rw [hR₀ _ _, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hJuJv]
    linear_combination inner ℝ u v * Real.cos_sq_add_sin_sq (θ t) +
      Real.cos (θ t) * Real.sin (θ t) * hcross
  have hdR : ∀ t ∈ I, HasDerivAt R ((deriv θ t) • (R t ∘L J)) t := by
    intro t ht
    have hcos : HasDerivAt (fun w ↦ Real.cos (θ w)) (-Real.sin (θ t) * deriv θ t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t (hθ1 t ht)
    have hsin : HasDerivAt (fun w ↦ Real.sin (θ w)) (Real.cos (θ t) * deriv θ t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t (hθ1 t ht)
    have hQ := (hcos.smul_const (ContinuousLinearMap.id ℝ V)).fun_add (hsin.smul_const J)
    have hR_raw := (hasDerivAt_const t R₀).mul hQ
    rw [zero_mul, zero_add] at hR_raw
    have hvec : R₀ * ((-Real.sin (θ t) * deriv θ t) • ContinuousLinearMap.id ℝ V +
        (Real.cos (θ t) * deriv θ t) • J) = (deriv θ t) • (R t ∘L J) := by
      ext u
      change R₀ (((-Real.sin (θ t) * deriv θ t) • ContinuousLinearMap.id ℝ V +
        (Real.cos (θ t) * deriv θ t) • J) u) = ((deriv θ t) • (R t ∘L J)) u
      simp only [R, ContinuousLinearMap.comp_apply, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
      have hJu : J (J u) = -u := by simpa using LinearMap.congr_fun hJ.2 u
      rw [hJu, map_neg R₀]; module
    rwa [hvec] at hR_raw
  have hang_const : ∀ t ∈ I, ρ t ^ 2 * deriv θ t = h := by
    have hd_ang : ∀ s ∈ I, HasDerivAt (fun w ↦ ρ w ^ 2 * deriv θ w) 0 s := by
      intro s hs
      have hρsq : HasDerivAt (fun w ↦ ρ w ^ 2) (2 * ρ s * deriv ρ s) s := by
        simpa [pow_one] using (hρ1 s hs).fun_pow 2
      have hp := hρsq.fun_mul (hθ2 s hs)
      have hz : (2 * ρ s * deriv ρ s) * deriv θ s + ρ s ^ 2 * deriv (deriv θ) s = 0 := by
        calc (2 * ρ s * deriv ρ s) * deriv θ s + ρ s ^ 2 * deriv (deriv θ) s
            = ρ s * (2 * deriv ρ s * deriv θ s + ρ s * deriv (deriv θ) s) := by ring
          _ = 0 := by rw [h_sys2 s hs, mul_zero]
      rwa [hz] at hp
    exact fun t ht ↦ is_const_on_of_hasDerivAt_zero hI_conv hd_ang ht ht₀
  refine ⟨hL_skew, hL2, hR_orth, fun t ht ↦ (hdR t ht).congr_deriv (hdR t ht).deriv.symm,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [(hdR t ht).deriv, ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc,
      isOrthogonalCLM_adjoint_comp_self (hR_orth t ht), ContinuousLinearMap.id_comp, smul_smul,
      hang_const t ht]
  · have hρt_ne : ρ t ≠ 0 := (hρ_pos t ht).ne'
    have hcent : h ^ 2 / ρ t ^ 3 = ρ t * (deriv θ t) ^ 2 := by
      rw [← hang_const t ht]; field_simp [hρt_ne]
    rw [hcent]; exact h_sys1 t ht

/-- Reduced energy first integral for $\sigma \ne 0$:
$\frac{1}{2}\dot\rho^2 + \frac{h^2}{2\rho^2} - \frac{\kappa\lambda}{\sigma}\rho^\sigma$ is
conserved along solutions of $\ddot\rho - h^2/\rho^3 = \kappa\lambda\rho^{\sigma - 1}$ on any
convex time interval $I \subseteq \mathbb{R}$. -/
theorem reducedEnergy_const {I : Set ℝ} (hI_conv : Convex ℝ I) {κ σ lam h : ℝ} (hσ : σ ≠ 0)
    {ρ : ℝ → ℝ} (hρ_pos : ∀ s ∈ I, 0 < ρ s)
    (hρ1 : ∀ s ∈ I, HasDerivAt ρ (deriv ρ s) s)
    (hρ2 : ∀ s ∈ I, HasDerivAt (fun w ↦ deriv ρ w) (deriv (deriv ρ) s) s)
    (hρ_ode : ∀ s ∈ I, deriv (deriv ρ) s - h ^ 2 / ρ s ^ 3 = κ * lam * ρ s ^ (σ - 1))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    (1 / 2 : ℝ) * deriv ρ t ^ 2 + h ^ 2 / (2 * ρ t ^ 2) - (κ * lam / σ) * ρ t ^ σ =
      (1 / 2 : ℝ) * deriv ρ t₀ ^ 2 + h ^ 2 / (2 * ρ t₀ ^ 2) - (κ * lam / σ) * ρ t₀ ^ σ := by
  let E : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * deriv ρ s ^ 2 + h ^ 2 / (2 * ρ s ^ 2) - (κ * lam / σ) * ρ s ^ σ
  have hE_deriv : ∀ s ∈ I, HasDerivAt E 0 s := by
    intro s hs
    have hkin := hasDerivAt_kinetic_plus_centrifugal (h := h)
      (hρ_pos s hs) (hρ1 s hs) (hρ2 s hs)
    have hpot : HasDerivAt (fun w ↦ (κ * lam / σ) * ρ w ^ σ)
        ((κ * lam / σ) * (deriv ρ s * σ * ρ s ^ (σ - 1))) s :=
      ((hρ1 s hs).rpow_const (Or.inl (hρ_pos s hs).ne')).const_mul (κ * lam / σ)
    have htot := hkin.fun_sub hpot
    have hzero : deriv ρ s * (deriv (deriv ρ) s - h ^ 2 / ρ s ^ 3) -
        (κ * lam / σ) * (deriv ρ s * σ * ρ s ^ (σ - 1)) = 0 := by
      rw [hρ_ode s hs]; field_simp [hσ]; ring
    rwa [hzero] at htot
  exact is_const_on_of_hasDerivAt_zero hI_conv hE_deriv ht ht₀

/-- Logarithmic reduced energy first integral for
$\sigma = 0$: $\frac{1}{2}\dot\rho^2 + \frac{h^2}{2\rho^2} - \kappa\lambda\log\rho$ is
conserved along solutions of $\ddot\rho - h^2/\rho^3 = \kappa\lambda\rho^{-1}$ on any convex
time interval $I \subseteq \mathbb{R}$. -/
theorem reducedEnergy_log_const {I : Set ℝ} (hI_conv : Convex ℝ I) {κ lam h : ℝ}
    {ρ : ℝ → ℝ} (hρ_pos : ∀ s ∈ I, 0 < ρ s)
    (hρ1 : ∀ s ∈ I, HasDerivAt ρ (deriv ρ s) s)
    (hρ2 : ∀ s ∈ I, HasDerivAt (fun w ↦ deriv ρ w) (deriv (deriv ρ) s) s)
    (hρ_ode : ∀ s ∈ I, deriv (deriv ρ) s - h ^ 2 / ρ s ^ 3 = κ * lam * ρ s ^ ((0 : ℝ) - 1))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    (1 / 2 : ℝ) * deriv ρ t ^ 2 + h ^ 2 / (2 * ρ t ^ 2) - κ * lam * Real.log (ρ t) =
      (1 / 2 : ℝ) * deriv ρ t₀ ^ 2 + h ^ 2 / (2 * ρ t₀ ^ 2) - κ * lam * Real.log (ρ t₀) := by
  let E : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * deriv ρ s ^ 2 + h ^ 2 / (2 * ρ s ^ 2) - κ * lam * Real.log (ρ s)
  have hE_deriv : ∀ s ∈ I, HasDerivAt E 0 s := by
    intro s hs
    have hkin := hasDerivAt_kinetic_plus_centrifugal (h := h)
      (hρ_pos s hs) (hρ1 s hs) (hρ2 s hs)
    have hpot : HasDerivAt (fun w ↦ κ * lam * Real.log (ρ w))
        ((κ * lam) * (deriv ρ s / ρ s)) s :=
      ((hρ1 s hs).log (hρ_pos s hs).ne').const_mul (κ * lam)
    have htot := hkin.fun_sub hpot
    have hzero : deriv ρ s * (deriv (deriv ρ) s - h ^ 2 / ρ s ^ 3) -
        (κ * lam) * (deriv ρ s / ρ s) = 0 := by
      rw [hρ_ode s hs, zero_sub, Real.rpow_neg_one, div_eq_mul_inv]; ring
    rwa [hzero] at htot
  exact is_const_on_of_hasDerivAt_zero hI_conv hE_deriv ht ht₀

/-- Rigidly rotating relative equilibrium frequency:
for constant radius $\rho(t) = \rho_0 > 0$ and uniform angular velocity
$\theta(t) = \theta_0 + \omega t$, the scalar reduced system holds if and only if
$\omega^2 = -\kappa \lambda \rho_0^{\sigma - 2}$. -/
theorem relativeEquilibrium_freq_sq_iff {κ σ lam ρ₀ ω θ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    (∀ t : ℝ,
      deriv (deriv (fun _ : ℝ ↦ ρ₀)) t - ρ₀ * (deriv (fun s : ℝ ↦ θ₀ + ω * s) t) ^ 2 =
        κ * lam * ρ₀ ^ (σ - 1) ∧
      2 * deriv (fun _ : ℝ ↦ ρ₀) t * deriv (fun s : ℝ ↦ θ₀ + ω * s) t +
        ρ₀ * deriv (deriv (fun s : ℝ ↦ θ₀ + ω * s)) t = 0) ↔
    ω ^ 2 = -κ * lam * ρ₀ ^ (σ - 2) := by
  have hdρ : deriv (fun _ : ℝ ↦ ρ₀) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have hd2ρ : deriv (deriv (fun _ : ℝ ↦ ρ₀)) = fun _ ↦ 0 := by
    rw [hdρ]; exact funext fun _ ↦ deriv_const _ _
  have hdθ : deriv (fun s : ℝ ↦ θ₀ + ω * s) = fun _ ↦ ω := by
    ext s; simp
  have hd2θ : deriv (deriv (fun s : ℝ ↦ θ₀ + ω * s)) = fun _ ↦ 0 := by
    rw [hdθ]; exact funext fun _ ↦ deriv_const _ _
  simp only [congr_fun hd2ρ, congr_fun hd2θ, congr_fun hdρ, congr_fun hdθ, zero_sub, zero_mul,
    mul_zero, add_zero, and_true, forall_const]
  have hρ_pow : ρ₀ ^ (σ - 1) = ρ₀ * ρ₀ ^ (σ - 2) := by
    calc ρ₀ ^ (σ - 1) = ρ₀ ^ ((1 : ℝ) + (σ - 2)) := by ring_nf
      _ = ρ₀ ^ (1 : ℝ) * ρ₀ ^ (σ - 2) := Real.rpow_add hρ₀ 1 (σ - 2)
      _ = ρ₀ * ρ₀ ^ (σ - 2) := by rw [Real.rpow_one]
  rw [hρ_pow]
  constructor
  · intro h
    have hsum := (mul_eq_zero.mp (by linarith : ρ₀ * (ω ^ 2 + κ * lam * ρ₀ ^ (σ - 2)) = 0))
      |>.resolve_left hρ₀.ne'
    linarith
  · intro hω; rw [hω]; ring

end HomographicReduction

end Dynamics

end Papers.arxiv_2610_04136
