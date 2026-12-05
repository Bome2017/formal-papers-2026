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
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Even-Power Central Configurations from Weighted Spherical Designs

Formalization of the general design-to-central-configuration mechanism of `arXiv:2610.04136v1`
(*Continuous Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł
Nurowski):

1. **First and second spherical moments of weighted spherical $k$-designs**
   (`weightedDesign_sum_smul_eq_zero`, `weightedDesign_barycenter_eq_zero`,
   `integral_sphere_inner_mul_inner`, `weightedDesign_second_moment`):
   every weighted spherical $k$-design with $k \ge 1$ has vanishing center of mass
   $\sum_i m_i q_i = 0$, and for $k \ge 2$ has isotropic quadratic moment
   $M^{-1} \sum_i m_i \langle u, q_i \rangle \langle v, q_i \rangle =
   \frac{R^2}{d}\langle u, v \rangle$.
2. **Even-power force kernel polynomial identity and quadrature reduction**
   (`evenForceKernel`, `evenForceKernel_eq_of_norm_eq`, `homogeneousAccel_even_eq_integral`):
   for $x, y \in S_R(V)$ and $k \ge 1$, the kernel
   $P_{k,x}(y) = \|y - x\|^{2k-2}(y - x) = 2^{k-1}(R^2 - \langle x, y \rangle)^{k-1}(y - x)$
   has scalar components of total degree at most $k$ in $y$, reducing the discrete force
   $F_i^{(2k)}(q)$ on a weighted spherical $k$-design to $M \int_{S_R(V)} P_{k,q_i}(y)\,d\nu_R(y)$.
3. **Orthogonal equivariance, radiality, and Beta/Pochhammer multiplier evaluation**
   (`sphereAvgForceKernel`, `sphereAvgForceKernel_linearIsometryEquiv`,
   `sphereAvgForceKernel_eq_smul`, `integral_one_sub_inner_pow_uniformSphereMeasure`,
   `evenPowerDesign_accel_eq`, `evenPowerDesign_isHomogeneousCentralConfigWith`,
   `evenPowerDesign_isHomogeneousCentralConfig`):
   $O(V)$-equivariance forces the spherical average $\mathcal{I}_k(x)$ to be radial on $S_R(V)$,
   and pushing forward along $y \mapsto \langle e, y \rangle$ evaluates the central multiplier
   $\lambda_{d,k}(M, R) = -2^{2k-1} M R^{2k-2} \frac{((d-1)/2)_k}{(d-1)_k}$.
4. **Closure of weighted spherical designs and relative-rotation central configurations**
   (`IsWeightedSphericalDesign.linearIsometryEquiv`, `weightedDesign_closure`,
   `relativeRotations_isHomogeneousCentralConfig`):
   positive weighted unions of orthogonally rotated weighted spherical $k$-designs on $S_R(V)$
   remain weighted spherical $k$-designs, hence yield central configurations for $\sigma = 2k$
   whenever collision-free.

## Main declarations

* `Papers.arxiv_2610_04136.weightedDesign_sum_smul_eq_zero`,
  `Papers.arxiv_2610_04136.weightedDesign_barycenter_eq_zero`,
  `Papers.arxiv_2610_04136.integral_sphere_inner_mul_inner`,
  `Papers.arxiv_2610_04136.weightedDesign_second_moment`.
* `Papers.arxiv_2610_04136.evenForceKernel`,
  `Papers.arxiv_2610_04136.evenForceKernel_eq_of_norm_eq`,
  `Papers.arxiv_2610_04136.homogeneousAccel_even_eq_integral`.
* `Papers.arxiv_2610_04136.sphereAvgForceKernel`,
  `Papers.arxiv_2610_04136.sphereAvgForceKernel_linearIsometryEquiv`,
  `Papers.arxiv_2610_04136.sphereAvgForceKernel_eq_smul`,
  `Papers.arxiv_2610_04136.integral_one_sub_inner_pow_uniformSphereMeasure`,
  `Papers.arxiv_2610_04136.evenPowerDesign_accel_eq`,
  `Papers.arxiv_2610_04136.evenPowerDesign_isHomogeneousCentralConfigWith`,
  `Papers.arxiv_2610_04136.evenPowerDesign_isHomogeneousCentralConfig`.
* `Papers.arxiv_2610_04136.IsWeightedSphericalDesign.linearIsometryEquiv`,
  `Papers.arxiv_2610_04136.weightedDesign_closure`,
  `Papers.arxiv_2610_04136.relativeRotations_isHomogeneousCentralConfig`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{eq:design-first-moment}`, `\label{cor:relative-rotations-designs}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric MvPolynomial Polynomial ProbabilityTheory Set Finset
open TauCeti TauCeti.Probability
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology

/-! ### 1. First and second moments of weighted spherical designs -/

section DesignMoments

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Every weighted spherical $k$-design with $k \ge 1$ has vanishing weighted vector sum
$\sum_{i=1}^n m_i q_i = 0$. -/
theorem weightedDesign_sum_smul_eq_zero {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 1 ≤ k) (hdes : IsWeightedSphericalDesign R k m q) :
    ∑ i : Fin N, m i • q i = 0 := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨_, hM, _, _, hquad⟩
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_zero_right]
  let L : Fin 1 → (V →ₗ[ℝ] ℝ) := fun _ ↦ ((innerSL ℝ u : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ)
  let P : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  have hdeg : P.totalDegree ≤ k :=
    (le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 1))).trans hk
  have hq0 := hquad 1 L P hdeg
  have heval : ∀ x : V, MvPolynomial.eval (fun j ↦ L j x) P = ⟪u, x⟫ := fun x ↦ by
    simp [P, L]
  simp_rw [heval] at hq0
  have hint_coe : Integrable (fun y : sphere (0 : V) 1 ↦ (y : V)) (uniformSphereMeasure V) :=
    (TauCeti.Probability.memLp_coe_uniformSphereMeasure (E := V) 1).integrable le_rfl
  have hint_smul :
      Integrable (fun y : sphere (0 : V) 1 ↦ R • (y : V)) (uniformSphereMeasure V) :=
    hint_coe.smul R
  have hrhs :
      ∫ y : sphere (0 : V) 1, ⟪u, R • (y : V)⟫ ∂uniformSphereMeasure V = 0 := by
    have hcomm := ((innerSL ℝ u).integral_comp_comm hint_smul).symm
    change (innerSL ℝ u) (∫ y : sphere (0 : V) 1, R • (y : V) ∂uniformSphereMeasure V) =
      ∫ y : sphere (0 : V) 1, ⟪u, R • (y : V)⟫ ∂uniformSphereMeasure V at hcomm
    rw [← hcomm, integral_smul, TauCeti.Probability.integral_coe_uniformSphereMeasure,
      smul_zero, map_zero]
  rw [hrhs, mul_eq_zero, inv_eq_zero] at hq0
  have hsum : ∑ i : Fin N, m i * ⟪u, q i⟫ = 0 := hq0.resolve_left hM.ne'
  calc
    ⟪u, ∑ i : Fin N, m i • q i⟫ = ∑ i : Fin N, ⟪u, m i • q i⟫ := inner_sum _ _ _
    _ = ∑ i : Fin N, m i * ⟪u, q i⟫ := by simp_rw [inner_smul_right]
    _ = 0 := hsum

/-- Every weighted spherical $k$-design with $k \ge 1$ is centered at the origin:
$c(m, q) = 0$. -/
theorem weightedDesign_barycenter_eq_zero {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 1 ≤ k) (hdes : IsWeightedSphericalDesign R k m q) :
    barycenter m q = 0 := by
  rw [barycenter_def, weightedDesign_sum_smul_eq_zero hk hdes, smul_zero]

/-- Isotropic second moment on the sphere $S_R(V)$:
$\int_{S_R(V)} \langle u, y \rangle \langle v, y \rangle \, d\nu_R(y) =
\frac{R^2}{d} \langle u, v \rangle$. -/
theorem integral_sphere_inner_mul_inner (R : ℝ) (u v : V) :
    ∫ y : sphere (0 : V) 1, ⟪u, R • (y : V)⟫ * ⟪v, R • (y : V)⟫ ∂uniformSphereMeasure V =
      (R ^ 2 / (Module.finrank ℝ V : ℝ)) * ⟪u, v⟫ := by
  have hrew :
      (fun y : sphere (0 : V) 1 ↦ ⟪u, R • (y : V)⟫ * ⟪v, R • (y : V)⟫) =
        fun y : sphere (0 : V) 1 ↦ R ^ 2 * (⟪u, (y : V)⟫ * ⟪v, (y : V)⟫) := by
    ext y
    rw [inner_smul_right, inner_smul_right]
    ring
  rw [hrew, integral_const_mul,
    TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure u v]
  ring

/-- Isotropic quadratic moment of a weighted spherical $k$-design with $k \ge 2$:
$M^{-1} \sum_{i=1}^n m_i \langle u, q_i \rangle \langle v, q_i \rangle =
\frac{R^2}{d} \langle u, v \rangle$. -/
theorem weightedDesign_second_moment {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 2 ≤ k) (hdes : IsWeightedSphericalDesign R k m q) (u v : V) :
    (totalMass m)⁻¹ * ∑ i : Fin N, m i * (⟪u, q i⟫ * ⟪v, q i⟫) =
      (R ^ 2 / (Module.finrank ℝ V : ℝ)) * ⟪u, v⟫ := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨_, _, _, _, hquad⟩
  let L : Fin 2 → (V →ₗ[ℝ] ℝ) :=
    ![((innerSL ℝ u : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ), ((innerSL ℝ v : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ)]
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hdeg0 : (MvPolynomial.X (R := ℝ) (0 : Fin 2)).totalDegree ≤ 1 :=
    le_of_eq (MvPolynomial.totalDegree_X 0)
  have hdeg1 : (MvPolynomial.X (R := ℝ) (1 : Fin 2)).totalDegree ≤ 1 :=
    le_of_eq (MvPolynomial.totalDegree_X 1)
  have hdeg : P.totalDegree ≤ k := by
    calc
      P.totalDegree ≤
          (MvPolynomial.X (R := ℝ) (0 : Fin 2)).totalDegree +
            (MvPolynomial.X (R := ℝ) (1 : Fin 2)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 1 := Nat.add_le_add hdeg0 hdeg1
      _ ≤ k := hk
  have hq0 := hquad 2 L P hdeg
  have heval : ∀ x : V, MvPolynomial.eval (fun j ↦ L j x) P = ⟪u, x⟫ * ⟪v, x⟫ := fun x ↦ by
    simp [P, L]
  simp_rw [heval] at hq0
  exact hq0.trans (integral_sphere_inner_mul_inner R u v)

end DesignMoments

/-! ### 2. Even-power force kernel as a polynomial and quadrature reduction -/

section ForceKernel

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Even-power pair force kernel $P_{k,x}(y) = \|y - x\|^{2k-2} (y - x)$ appearing in the
homogeneous acceleration field at exponent $\sigma = 2k$. -/
def evenForceKernel (k : ℕ) (x y : V) : V :=
  (‖y - x‖ ^ (2 * k - 2)) • (y - x)

theorem evenForceKernel_def (k : ℕ) (x y : V) :
    evenForceKernel k x y = (‖y - x‖ ^ (2 * k - 2)) • (y - x) := by
  rfl

@[grind =]
theorem evenForceKernel_apply (k : ℕ) (x y : V) :
    evenForceKernel k x y = (‖y - x‖ ^ (2 * k - 2)) • (y - x) := by
  rfl

theorem evenForceKernel_self (k : ℕ) (x : V) :
    evenForceKernel k x x = 0 := by
  rw [evenForceKernel_def, sub_self, smul_zero]

/-- Orthogonal equivariance $P_{k, Qx}(Qy) = Q P_{k,x}(y)$ for $Q \in O(V)$. -/
theorem evenForceKernel_linearIsometryEquiv (k : ℕ) (Q : V ≃ₗᵢ[ℝ] V) (x y : V) :
    evenForceKernel k (Q x) (Q y) = Q (evenForceKernel k x y) := by
  rw [evenForceKernel_def, evenForceKernel_def, ← map_sub, LinearIsometryEquiv.norm_map,
    map_smul]

/-- Polynomial representation of the even-power force kernel on $S_R(V)$: for $k \ge 1$ and
$\|x\| = \|y\| = R$,
$P_{k,x}(y) = 2^{k-1}(R^2 - \langle x, y \rangle)^{k-1}(y - x)$. -/
theorem evenForceKernel_eq_of_norm_eq {k : ℕ} (hk : 1 ≤ k) {R : ℝ} {x y : V}
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) :
    evenForceKernel k x y = (2 ^ (k - 1) * (R ^ 2 - ⟪x, y⟫) ^ (k - 1)) • (y - x) := by
  rw [evenForceKernel_def]
  congr 1
  have hexp : 2 * k - 2 = 2 * (k - 1) := by omega
  have hnorm_sq : ‖y - x‖ ^ 2 = 2 * (R ^ 2 - ⟪x, y⟫) := by
    rw [norm_sub_sq_real, hx, hy, real_inner_comm]
    ring
  rw [hexp, pow_mul, hnorm_sq, mul_pow]

/-- Spherical average $\mathcal{I}_k(x) = \int_{S_R(V)} P_{k,x}(y)\,d\nu_R(y)$ of the
even-power force kernel. -/
def sphereAvgForceKernel [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (k : ℕ) (R : ℝ) (x : V) : V :=
  ∫ y : sphere (0 : V) 1, evenForceKernel k x (R • (y : V)) ∂uniformSphereMeasure V

theorem sphereAvgForceKernel_def [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (k : ℕ) (R : ℝ) (x : V) :
    sphereAvgForceKernel k R x =
      ∫ y : sphere (0 : V) 1, evenForceKernel k x (R • (y : V)) ∂uniformSphereMeasure V := by
  rfl

@[grind =]
theorem sphereAvgForceKernel_apply [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (k : ℕ) (R : ℝ) (x : V) :
    sphereAvgForceKernel k R x =
      ∫ y : sphere (0 : V) 1, evenForceKernel k x (R • (y : V)) ∂uniformSphereMeasure V := by
  rfl

private lemma integrable_evenForceKernel_sphere
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (k : ℕ) (R : ℝ) (x : V) :
    Integrable (fun y : sphere (0 : V) 1 ↦ evenForceKernel k x (R • (y : V)))
      (uniformSphereMeasure V) := by
  have : CompactSpace (sphere (0 : V) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont : Continuous (fun y : sphere (0 : V) 1 ↦ evenForceKernel k x (R • (y : V))) := by
    unfold evenForceKernel
    fun_prop
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma totalDegree_neg_le {r : ℕ} (p : MvPolynomial (Fin r) ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  have hneg : -p = MvPolynomial.C (-(1 : ℝ)) * p := by simp
  rw [hneg]
  calc
    (MvPolynomial.C (-(1 : ℝ)) * p).totalDegree
      ≤ (MvPolynomial.C (-(1 : ℝ))).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = 0 + p.totalDegree := by rw [MvPolynomial.totalDegree_C]
    _ = p.totalDegree := zero_add _

/-- Quadrature reduction of the discrete force at exponent $\sigma = 2k$ on a weighted spherical
$k$-design:
$F_i^{(2k)}(q) = M \int_{S_R(V)} P_{k,q_i}(y)\,d\nu_R(y)$. -/
theorem homogeneousAccel_even_eq_integral
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 1 ≤ k) (hdes : IsWeightedSphericalDesign R k m q) (i : Fin N) :
    homogeneousAccel (2 * k) m q i = (totalMass m) • sphereAvgForceKernel k R (q i) := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨hR, hM, _, hq, hquad⟩
  have hexp : ((2 * k : ℕ) : ℝ) - 2 = ((2 * k - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]
    push_cast
    ring
  have hsum_all :
      homogeneousAccel (2 * k) m q i =
        ∑ j : Fin N, m j • evenForceKernel k (q i) (q j) := by
    rw [homogeneousAccel_apply]
    have hterm :
        ∀ j : Fin N,
          (m j * ‖q j - q i‖ ^ ((2 : ℝ) * (k : ℝ) - 2)) • (q j - q i) =
            m j • evenForceKernel k (q i) (q j) := fun j ↦ by
      have hcast : (2 : ℝ) * (k : ℝ) - 2 = ((2 * k : ℕ) : ℝ) - 2 := by
        push_cast
        ring
      rw [hcast, hexp, Real.rpow_natCast, evenForceKernel_def, smul_smul]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    have herase := Finset.sum_erase_add Finset.univ
      (fun j : Fin N ↦ m j • evenForceKernel k (q i) (q j)) (Finset.mem_univ i)
    rw [evenForceKernel_self, smul_zero, add_zero] at herase
    exact herase
  rw [hsum_all]
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial, sum_inner]
  have hsum_inner :
      ∑ j : Fin N, ⟪m j • evenForceKernel k (q i) (q j), u⟫ =
        ∑ j : Fin N, m j * ⟪evenForceKernel k (q i) (q j), u⟫ :=
    Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
  rw [hsum_inner]
  let L : Fin 2 → (V →ₗ[ℝ] ℝ) :=
    ![((innerSL ℝ (q i) : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ), ((innerSL ℝ u : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ)]
  let P : MvPolynomial (Fin 2) ℝ :=
    (MvPolynomial.C (2 : ℝ) * (MvPolynomial.C (R ^ 2) - MvPolynomial.X 0)) ^ (k - 1) *
      (MvPolynomial.X 1 - MvPolynomial.C ⟪q i, u⟫)
  have hdeg_sub1 :
      (MvPolynomial.C (R ^ 2) - MvPolynomial.X (0 : Fin 2)).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    calc
      (MvPolynomial.C (R ^ 2) + -MvPolynomial.X (0 : Fin 2)).totalDegree
        ≤ max (MvPolynomial.C (R ^ 2)).totalDegree
            (-MvPolynomial.X (R := ℝ) (0 : Fin 2)).totalDegree :=
          MvPolynomial.totalDegree_add _ _
      _ ≤ max 0 1 := by
          rw [MvPolynomial.totalDegree_C]
          exact max_le_max le_rfl
            ((totalDegree_neg_le _).trans (le_of_eq (MvPolynomial.totalDegree_X 0)))
      _ = 1 := by norm_num
  have hdeg1 :
      (MvPolynomial.C (2 : ℝ) * (MvPolynomial.C (R ^ 2) - MvPolynomial.X (0 : Fin 2))).totalDegree ≤
        1 := by
    calc
      (MvPolynomial.C (2 : ℝ) *
          (MvPolynomial.C (R ^ 2) - MvPolynomial.X (0 : Fin 2))).totalDegree
        ≤ (MvPolynomial.C (2 : ℝ)).totalDegree +
            (MvPolynomial.C (R ^ 2) - MvPolynomial.X (0 : Fin 2)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left hdeg_sub1 0
      _ = 1 := zero_add 1
  have hdeg2 : (MvPolynomial.X (R := ℝ) (1 : Fin 2) - MvPolynomial.C ⟪q i, u⟫).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    calc
      (MvPolynomial.X (R := ℝ) (1 : Fin 2) + -MvPolynomial.C ⟪q i, u⟫).totalDegree
        ≤ max (MvPolynomial.X (R := ℝ) (1 : Fin 2)).totalDegree
            (-MvPolynomial.C ⟪q i, u⟫).totalDegree := MvPolynomial.totalDegree_add _ _
      _ ≤ max 1 0 := by
          refine max_le_max (le_of_eq (MvPolynomial.totalDegree_X 1)) ?_
          exact (totalDegree_neg_le _).trans (le_of_eq (MvPolynomial.totalDegree_C _))
      _ = 1 := by norm_num
  have hdeg : P.totalDegree ≤ k := by
    calc
      P.totalDegree ≤
          ((MvPolynomial.C (2 : ℝ) *
              (MvPolynomial.C (R ^ 2) - MvPolynomial.X (0 : Fin 2))) ^ (k - 1)).totalDegree +
            (MvPolynomial.X (R := ℝ) (1 : Fin 2) - MvPolynomial.C ⟪q i, u⟫).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ (k - 1) *
            (MvPolynomial.C (2 : ℝ) *
              (MvPolynomial.C (R ^ 2) - MvPolynomial.X (0 : Fin 2))).totalDegree + 1 :=
          Nat.add_le_add (MvPolynomial.totalDegree_pow _ _) hdeg2
      _ ≤ (k - 1) * 1 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hdeg1) 1
      _ ≤ k := by omega
  have heval_inner :
      ∀ z : V, ‖z‖ = R → ⟪evenForceKernel k (q i) z, u⟫ = MvPolynomial.eval (fun j ↦ L j z) P :=
    fun z hz ↦ by
      rw [evenForceKernel_eq_of_norm_eq hk (hq i) hz, inner_smul_left, starRingEnd_apply,
        star_trivial, inner_sub_left, real_inner_comm u z]
      simp [P, L, mul_pow]
  have hquad_eval := hquad 2 L P hdeg
  have hlhs_eq :
      ∀ j : Fin N, MvPolynomial.eval (fun l ↦ L l (q j)) P = ⟪evenForceKernel k (q i) (q j), u⟫ :=
    fun j ↦ (heval_inner (q j) (hq j)).symm
  have hrhs_eq :
      ∀ y : sphere (0 : V) 1,
        MvPolynomial.eval (fun l ↦ L l (R • (y : V))) P =
          ⟪evenForceKernel k (q i) (R • (y : V)), u⟫ := fun y ↦ by
    refine (heval_inner (R • (y : V)) ?_).symm
    rw [norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp y.2, mul_one]
  simp_rw [hlhs_eq, hrhs_eq] at hquad_eval
  have hcomm :=
    ((innerSL ℝ u).integral_comp_comm (integrable_evenForceKernel_sphere k R (q i))).symm
  change (innerSL ℝ u) (sphereAvgForceKernel k R (q i)) =
    ∫ y : sphere (0 : V) 1, ⟪u, evenForceKernel k (q i) (R • (y : V))⟫ ∂uniformSphereMeasure V
    at hcomm
  have hcomm' :
      ⟪sphereAvgForceKernel k R (q i), u⟫ =
        ∫ y : sphere (0 : V) 1, ⟪evenForceKernel k (q i) (R • (y : V)), u⟫
          ∂uniformSphereMeasure V := by
    rw [real_inner_comm]
    simpa [real_inner_comm] using hcomm
  rw [hcomm', ← hquad_eval, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

end ForceKernel

/-! ### 3. Orthogonal equivariance, radiality, and central multiplier evaluation -/

section MultiplierEvaluation

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Orthogonal equivariance $\mathcal{I}_k(Qx) = Q \mathcal{I}_k(x)$
for every $Q \in O(V)$. -/
theorem sphereAvgForceKernel_linearIsometryEquiv (k : ℕ) (R : ℝ) (Q : V ≃ₗᵢ[ℝ] V) (x : V) :
    sphereAvgForceKernel k R (Q x) = Q (sphereAvgForceKernel k R x) := by
  let Qs : sphere (0 : V) 1 → sphere (0 : V) 1 :=
    Subtype.map Q (fun y hy ↦ by simpa using hy)
  have hQs_meas : Measurable Qs := Q.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure V).map Qs = uniformSphereMeasure V :=
    Q.map_uniformSphereMeasure
  have hint := integrable_evenForceKernel_sphere k R (Q x)
  have haes :
      AEStronglyMeasurable (fun y : sphere (0 : V) 1 ↦ evenForceKernel k (Q x) (R • (y : V)))
        ((uniformSphereMeasure V).map Qs) := by
    rw [hmap]
    exact hint.aestronglyMeasurable
  rw [sphereAvgForceKernel_def, ← hmap, integral_map hQs_meas.aemeasurable haes]
  have hpt :
      (fun y : sphere (0 : V) 1 ↦ evenForceKernel k (Q x) (R • (Qs y : V))) =
        fun y : sphere (0 : V) 1 ↦ Q (evenForceKernel k x (R • (y : V))) := by
    ext y
    have hQy : (Qs y : V) = Q (y : V) := rfl
    rw [hQy, ← map_smul, evenForceKernel_linearIsometryEquiv]
  rw [hpt]
  have hcomm :=
    Q.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
      (integrable_evenForceKernel_sphere k R x)
  exact hcomm

/-- Radiality of the spherically averaged force kernel (`\label{eq:Ikx-radial}` and
`\label{eq:alpha-spherical-moment}`): for $k \ge 1$, $R > 0$, and $x \in S_R(V)$,
$\mathcal{I}_k(x) = \alpha x$ with
$\alpha = -2^{k-1} R^{2k-2} \int_{S_1(V)} (1 - \langle R^{-1} x, y \rangle)^k \, d\nu_1(y)$. -/
theorem sphereAvgForceKernel_eq_smul {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) {x : V}
    (hx : ‖x‖ = R) :
    sphereAvgForceKernel k R x =
      (-(2 : ℝ) ^ (k - 1) * R ^ (2 * k - 2) *
        ∫ y : sphere (0 : V) 1, (1 - ⟪R⁻¹ • x, (y : V)⟫) ^ k ∂uniformSphereMeasure V) • x := by
  let K : Submodule ℝ V := ℝ ∙ x
  let refl : V ≃ₗᵢ[ℝ] V := K.reflection
  have hrefl_x : refl x = x := by
    have hxK : x ∈ K := Submodule.mem_span_singleton_self x
    have hproj : K.starProjection x = x := K.starProjection_eq_self_iff.mpr hxK
    have happ := DFunLike.congr_fun (Submodule.coe_reflection K) x
    change refl x = (2 : ℕ) • K.starProjection x - x at happ
    rw [happ, hproj, two_nsmul, add_sub_cancel_right]
  have hfix : refl (sphereAvgForceKernel k R x) = sphereAvgForceKernel k R x := by
    rw [← sphereAvgForceKernel_linearIsometryEquiv, hrefl_x]
  have hmemK : sphereAvgForceKernel k R x ∈ K := by
    have happ := DFunLike.congr_fun (Submodule.coe_reflection K) (sphereAvgForceKernel k R x)
    change refl (sphereAvgForceKernel k R x) =
      (2 : ℕ) • K.starProjection (sphereAvgForceKernel k R x) - sphereAvgForceKernel k R x at happ
    rw [hfix, two_nsmul, add_sub_assoc] at happ
    have hproj : K.starProjection (sphereAvgForceKernel k R x) = sphereAvgForceKernel k R x := by
      have h1 :
          sphereAvgForceKernel k R x - K.starProjection (sphereAvgForceKernel k R x) =
            K.starProjection (sphereAvgForceKernel k R x) - sphereAvgForceKernel k R x :=
        sub_eq_of_eq_add' happ
      have h2 :
          (2 : ℝ) •
              (K.starProjection (sphereAvgForceKernel k R x) - sphereAvgForceKernel k R x) =
            0 := by
        calc
          (2 : ℝ) •
              (K.starProjection (sphereAvgForceKernel k R x) - sphereAvgForceKernel k R x)
            = (K.starProjection (sphereAvgForceKernel k R x) - sphereAvgForceKernel k R x) -
                (sphereAvgForceKernel k R x - K.starProjection (sphereAvgForceKernel k R x)) := by
              module
          _ = 0 := by rw [h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
    rw [← hproj]
    exact K.starProjection_apply_mem _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmemK
  rw [← hc]
  congr 1
  have hinner_lhs : ⟪x, c • x⟫ = c * R ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hx, mul_comm]
  have hcomm := ((innerSL ℝ x).integral_comp_comm (integrable_evenForceKernel_sphere k R x)).symm
  change (innerSL ℝ x) (sphereAvgForceKernel k R x) =
    ∫ y : sphere (0 : V) 1, ⟪x, evenForceKernel k x (R • (y : V))⟫ ∂uniformSphereMeasure V
    at hcomm
  rw [← hc] at hcomm
  have hpt :
      ∀ y : sphere (0 : V) 1,
        ⟪x, evenForceKernel k x (R • (y : V))⟫ =
          R ^ 2 * (-(2 : ℝ) ^ (k - 1) * R ^ (2 * k - 2) * (1 - ⟪R⁻¹ • x, (y : V)⟫) ^ k) :=
    fun y ↦ by
      have hyR : ‖R • (y : V)‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp y.2, mul_one]
      rw [evenForceKernel_eq_of_norm_eq hk hx hyR, inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, hx]
      have hxy : ⟪x, R • (y : V)⟫ = R ^ 2 * ⟪R⁻¹ • x, (y : V)⟫ := by
        rw [inner_smul_right, inner_smul_left, starRingEnd_apply, star_trivial]
        have hRmul : R ^ 2 * R⁻¹ = R := by
          rw [sq, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]
        calc
          R * ⟪x, (y : V)⟫ = (R ^ 2 * R⁻¹) * ⟪x, (y : V)⟫ := by rw [hRmul]
          _ = R ^ 2 * (R⁻¹ * ⟪x, (y : V)⟫) := by ring
      rw [hxy]
      have hsub1 : R ^ 2 - R ^ 2 * ⟪R⁻¹ • x, (y : V)⟫ = R ^ 2 * (1 - ⟪R⁻¹ • x, (y : V)⟫) := by
        ring
      have hsub2 : R ^ 2 * ⟪R⁻¹ • x, (y : V)⟫ - R ^ 2 = -R ^ 2 * (1 - ⟪R⁻¹ • x, (y : V)⟫) := by
        ring
      have hRpow : (R ^ 2) ^ (k - 1) * R ^ 2 = R ^ 2 * R ^ (2 * k - 2) := by
        have hexp : 2 * (k - 1) = 2 * k - 2 := by omega
        rw [← pow_mul, hexp, mul_comm]
      rw [hsub1, hsub2, mul_pow]
      calc
        2 ^ (k - 1) * ((R ^ 2) ^ (k - 1) * (1 - ⟪R⁻¹ • x, (y : V)⟫) ^ (k - 1)) *
            (-R ^ 2 * (1 - ⟪R⁻¹ • x, (y : V)⟫))
          = -2 ^ (k - 1) * ((R ^ 2) ^ (k - 1) * R ^ 2) *
              ((1 - ⟪R⁻¹ • x, (y : V)⟫) ^ (k - 1) * (1 - ⟪R⁻¹ • x, (y : V)⟫)) := by ring
        _ = -2 ^ (k - 1) * (R ^ 2 * R ^ (2 * k - 2)) * (1 - ⟪R⁻¹ • x, (y : V)⟫) ^ k := by
            rw [hRpow, ← pow_succ, Nat.sub_add_cancel hk]
        _ = R ^ 2 * (-(2 : ℝ) ^ (k - 1) * R ^ (2 * k - 2) * (1 - ⟪R⁻¹ • x, (y : V)⟫) ^ k) := by
            ring
  simp_rw [hpt, integral_const_mul] at hcomm
  change ⟪x, c • x⟫ = _ at hcomm
  rw [hinner_lhs] at hcomm
  have hR2_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  exact mul_left_cancel₀ hR2_ne (by rw [mul_comm, hcomm])

private lemma gamma_add_nat_div_gamma_eq_ascPochhammer {z : ℝ} (hz : 0 < z) (k : ℕ) :
    Real.Gamma (z + k) / Real.Gamma z = (ascPochhammer ℝ k).eval z := by
  induction k with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos hz).ne']
  | succ m ih =>
    have hzm : 0 < z + (m : ℝ) := by positivity
    have hsucc : z + ((m + 1 : ℕ) : ℝ) = (z + (m : ℝ)) + 1 := by
      push_cast
      ring
    calc
      Real.Gamma (z + ((m + 1 : ℕ) : ℝ)) / Real.Gamma z
        = ((z + (m : ℝ)) * Real.Gamma (z + (m : ℝ))) / Real.Gamma z := by
            rw [hsucc, Real.Gamma_add_one hzm.ne']
      _ = (Real.Gamma (z + (m : ℝ)) / Real.Gamma z) * (z + (m : ℝ)) := by ring
      _ = (ascPochhammer ℝ (m + 1)).eval z := by
            rw [ih, ascPochhammer_succ_eval]

/-- Beta/Gamma/Pochhammer evaluation of the spherical moment
$\int_{S_1(V)} (1 - \langle e, y \rangle)^k \, d\nu_1(y) =
2^k \frac{((d-1)/2)_k}{(d-1)_k}$ for $d = \dim V \ge 2$ and $\|e\| = 1$. -/
theorem integral_one_sub_inner_pow_uniformSphereMeasure
    (hd : 2 ≤ Module.finrank ℝ V) {e : V} (he : ‖e‖ = 1) (k : ℕ) :
    ∫ y : sphere (0 : V) 1, (1 - ⟪e, (y : V)⟫) ^ k ∂uniformSphereMeasure V =
      2 ^ k *
        ((ascPochhammer ℝ k).eval (((Module.finrank ℝ V : ℝ) - 1) / 2) /
          (ascPochhammer ℝ k).eval ((Module.finrank ℝ V : ℝ) - 1)) := by
  let a : ℝ := ((Module.finrank ℝ V : ℝ) - 1) / 2
  have ha : 0 < a := by
    have hd2 : (2 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := Nat.cast_le.mpr hd
    dsimp [a]
    linarith
  have haa : a + a = (Module.finrank ℝ V : ℝ) - 1 := by
    dsimp [a]
    ring
  have hmap1 :
      (uniformSphereMeasure V).map (fun u : sphere (0 : V) 1 ↦ ⟪e, (u : V)⟫) =
        (betaMeasure a a).map (fun x : ℝ ↦ -1 + 2 * x) := by
    have hm := TauCeti.Probability.map_inner_uniformSphereMeasure hd e
    simpa [a, he] using hm
  have hcont_t : Continuous (fun t : ℝ ↦ (1 - t) ^ k) := by fun_prop
  have hcont_x : Continuous (fun x : ℝ ↦ -1 + 2 * x) := by fun_prop
  have hcont_inner : Continuous (fun u : sphere (0 : V) 1 ↦ ⟪e, (u : V)⟫) := by fun_prop
  have hint_beta : Integrable (fun u : ℝ ↦ u ^ k) (betaMeasure a a) :=
    TauCeti.Probability.integrable_pow_betaMeasure ha ha k
  have hmap2 : (betaMeasure a a).map (fun x : ℝ ↦ 1 - x) = betaMeasure a a :=
    TauCeti.Probability.betaMeasure_map_one_sub a a
  have hint_one_sub : Integrable (fun x : ℝ ↦ (1 - x) ^ k) (betaMeasure a a) := by
    refine (integrable_map_measure
      (by fun_prop : Continuous (fun u : ℝ ↦ u ^ k)).aestronglyMeasurable
      (by fun_prop : Continuous (fun x : ℝ ↦ 1 - x)).aemeasurable).mp ?_
    rw [hmap2]
    exact hint_beta
  have hrew_affine :
      (fun x : ℝ ↦ (1 - (-1 + 2 * x)) ^ k) = fun x : ℝ ↦ 2 ^ k * (1 - x) ^ k := by
    ext x
    have h1 : 1 - (-1 + 2 * x) = 2 * (1 - x) := by ring
    rw [h1, mul_pow]
  have hint_affine :
      Integrable (fun t : ℝ ↦ (1 - t) ^ k) ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) := by
    refine (integrable_map_measure hcont_t.aestronglyMeasurable hcont_x.aemeasurable).mpr ?_
    change Integrable (fun x : ℝ ↦ (1 - (-1 + 2 * x)) ^ k) (betaMeasure a a)
    rw [hrew_affine]
    exact hint_one_sub.const_mul ((2 : ℝ) ^ k)
  have hstep1 :
      ∫ y : sphere (0 : V) 1, (1 - ⟪e, (y : V)⟫) ^ k ∂uniformSphereMeasure V =
        ∫ x : ℝ, (1 - (-1 + 2 * x)) ^ k ∂betaMeasure a a := by
    have h1 := integral_map hcont_inner.aemeasurable
      (by rw [hmap1]; exact hint_affine.aestronglyMeasurable)
    have h2 := integral_map hcont_x.aemeasurable hint_affine.aestronglyMeasurable
    rw [← h1, hmap1, h2]
  have hstep2 :
      ∫ x : ℝ, (1 - (-1 + 2 * x)) ^ k ∂betaMeasure a a =
        2 ^ k * ∫ x : ℝ, (1 - x) ^ k ∂betaMeasure a a := by
    rw [hrew_affine, integral_const_mul]
  have hstep3 :
      ∫ x : ℝ, (1 - x) ^ k ∂betaMeasure a a = ∫ u : ℝ, u ^ k ∂betaMeasure a a := by
    have h1 := integral_map (by fun_prop : Continuous (fun x : ℝ ↦ 1 - x)).aemeasurable
      (by rw [hmap2]; exact hint_beta.aestronglyMeasurable)
    rw [← h1, hmap2]
  have hstep4 :
      ∫ u : ℝ, u ^ k ∂betaMeasure a a =
        (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval (a + a) := by
    rw [TauCeti.Probability.integral_pow_betaMeasure ha ha k]
    have hga := gamma_add_nat_div_gamma_eq_ascPochhammer ha k
    have hgaa := gamma_add_nat_div_gamma_eq_ascPochhammer (add_pos ha ha) k
    rw [← hga, ← hgaa]
    have hga_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hgaa_ne : Real.Gamma (a + a) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha ha)).ne'
    have hgaak_ne : Real.Gamma (a + a + k) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hga_ne, hgaa_ne, hgaak_ne]
  rw [hstep1, hstep2, hstep3, hstep4, haa]

/-- Force-eigenvalue identity for weighted spherical $k$-designs: for $d = \dim V \ge 2$, $k \ge
1$, and any weighted
spherical $k$-design $(q, m)$ on $S_R(V)$, $F_i^{(2k)}(q) = \lambda_{d,k}(M, R)\, q_i$ for every
$i$. -/
theorem evenPowerDesign_accel_eq
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 1 ≤ k) (hdes : IsWeightedSphericalDesign R k m q) (i : Fin N) :
    homogeneousAccel (2 * k) m q i =
      (evenDesignMultiplier (Module.finrank ℝ V) k (totalMass m) R) • q i := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨hR, _, _, hq, _⟩
  have hqi : ‖q i‖ = R := hq i
  have he : ‖R⁻¹ • q i‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, hqi, inv_mul_cancel₀ hR.ne']
  rw [homogeneousAccel_even_eq_integral hk hdes i, sphereAvgForceKernel_eq_smul hk hR hqi,
    integral_one_sub_inner_pow_uniformSphereMeasure hd he k, smul_smul, evenDesignMultiplier_def]
  congr 1
  have hpow2 : (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * k - 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    totalMass m *
        (-(2 : ℝ) ^ (k - 1) * R ^ (2 * k - 2) *
          (2 ^ k *
            ((ascPochhammer ℝ k).eval (((Module.finrank ℝ V : ℝ) - 1) / 2) /
              (ascPochhammer ℝ k).eval ((Module.finrank ℝ V : ℝ) - 1))))
      = -((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k) * totalMass m * R ^ (2 * k - 2) *
          ((ascPochhammer ℝ k).eval (((Module.finrank ℝ V : ℝ) - 1) / 2) /
            (ascPochhammer ℝ k).eval ((Module.finrank ℝ V : ℝ) - 1)) := by ring
    _ = -(2 : ℝ) ^ (2 * k - 1) * totalMass m * R ^ (2 * k - 2) *
          ((ascPochhammer ℝ k).eval (((Module.finrank ℝ V : ℝ) - 1) / 2) /
            (ascPochhammer ℝ k).eval ((Module.finrank ℝ V : ℝ) - 1)) := by rw [hpow2]

/-- Even-power design theorem: for $d = \dim V \ge 2$ and
$k \ge 1$, every collision-free weighted spherical $k$-design $(q, m)$ on $S_R(V)$ is a central
configuration for $\sigma = 2k$ with multiplier $\lambda_{d,k}(M, R)$. -/
theorem evenPowerDesign_isHomogeneousCentralConfigWith
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 1 ≤ k) (hdes : IsWeightedSphericalDesign R k m q) (hq : IsCollisionFree q) :
    IsHomogeneousCentralConfigWith (2 * k) m q
      (evenDesignMultiplier (Module.finrank ℝ V) k (totalMass m) R) := by
  rw [isHomogeneousCentralConfigWith_iff]
  refine ⟨hq, fun i ↦ ?_⟩
  rw [weightedDesign_barycenter_eq_zero hk hdes, sub_zero]
  exact evenPowerDesign_accel_eq hd hk hdes i

/-- Even-power design theorem (`\label{thm:even-power-design}`, multiplier-free form):
for $d = \dim V \ge 2$ and $k \ge 1$, every collision-free weighted spherical $k$-design $(q, m)$
on $S_R(V)$ is a central configuration for $\sigma = 2k$. -/
theorem evenPowerDesign_isHomogeneousCentralConfig
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 1 ≤ k) (hdes : IsWeightedSphericalDesign R k m q) (hq : IsCollisionFree q) :
    IsHomogeneousCentralConfig (2 * k) m q :=
  (evenPowerDesign_isHomogeneousCentralConfigWith hd hk hdes hq).isHomogeneousCentralConfig

end MultiplierEvaluation

/-! ### 4. Closure of weighted spherical designs and relative-rotation central configurations -/

section DesignClosure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private lemma continuous_mvPolynomial_eval {r : ℕ} (P : MvPolynomial (Fin r) ℝ) :
    Continuous (fun z : Fin r → ℝ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    fun_prop
  | monomial s a =>
    have hprod : Continuous (fun z : Fin r → ℝ ↦ ∏ j ∈ s.support, z j ^ s j) := by
      fun_prop
    have hrew :
        (fun z : Fin r → ℝ ↦ MvPolynomial.eval z (MvPolynomial.monomial s a)) =
          fun z : Fin r → ℝ ↦ a * ∏ j ∈ s.support, z j ^ s j := by
      ext z
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
    rw [hrew]
    exact continuous_const.mul hprod

/-- Orthogonal invariance of weighted spherical $k$-designs: if $(q, m)$ is a weighted spherical
$k$-design on $S_R(V)$ and $Q \in O(V)$, then $(Q \circ q, m)$ is also a weighted spherical
$k$-design on $S_R(V)$. -/
theorem IsWeightedSphericalDesign.linearIsometryEquiv {N : ℕ} {R : ℝ} {k : ℕ}
    {m : Fin N → ℝ} {q : Fin N → V}
    (hdes : IsWeightedSphericalDesign R k m q) (Q : V ≃ₗᵢ[ℝ] V) :
    IsWeightedSphericalDesign R k m (Q ∘ q) := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨hR, hM, hm, hq, hquad⟩
  rw [isWeightedSphericalDesign_iff]
  refine ⟨hR, hM, hm, fun i ↦ ?_, fun r L P hP ↦ ?_⟩
  · simp [hq i]
  · let L' : Fin r → (V →ₗ[ℝ] ℝ) := fun j ↦ (L j).comp Q.toLinearEquiv.toLinearMap
    have hcomp_q : ∀ i : Fin N, (fun j ↦ L j ((Q ∘ q) i)) = fun j ↦ L' j (q i) := fun _ ↦ rfl
    simp_rw [hcomp_q]
    rw [hquad r L' P hP]
    let Qs : sphere (0 : V) 1 → sphere (0 : V) 1 :=
      Subtype.map Q (fun y hy ↦ by simpa using hy)
    have hQs_meas : Measurable Qs := Q.continuous.measurable.subtype_map _
    have hmap : (uniformSphereMeasure V).map Qs = uniformSphereMeasure V :=
      Q.map_uniformSphereMeasure
    have : CompactSpace (sphere (0 : V) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have hcont :
        Continuous
          (fun u : sphere (0 : V) 1 ↦ MvPolynomial.eval (fun j ↦ L j (R • (u : V))) P) := by
      refine (continuous_mvPolynomial_eval P).comp (continuous_pi fun j ↦ ?_)
      have hLj : Continuous (L j) := (L j).continuous_of_finiteDimensional
      fun_prop
    have haes :
        AEStronglyMeasurable
          (fun u : sphere (0 : V) 1 ↦ MvPolynomial.eval (fun j ↦ L j (R • (u : V))) P)
          ((uniformSphereMeasure V).map Qs) := by
      rw [hmap]
      exact hcont.aestronglyMeasurable
    rw [← hmap, integral_map hQs_meas.aemeasurable haes]
    congr 1
    ext u
    have hQu : (Qs u : V) = Q (u : V) := rfl
    simp [L', hQu, map_smul]

private lemma totalMass_blockUnionMass {s : ℕ} {n : Fin s → ℕ}
    (c : Fin s → ℝ) (m : ∀ a : Fin s, Fin (n a) → ℝ) :
    totalMass (blockUnionMass c m) = ∑ a : Fin s, c a * totalMass (m a) := by
  rw [totalMass_def, ← (finBlockEquiv n).sum_comp, Fintype.sum_sigma]
  simp_rw [blockUnionMass_finBlockEquiv, ← Finset.mul_sum, totalMass_def]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma sum_blockUnionMass_mul {s : ℕ} {n : Fin s → ℕ}
    (c : Fin s → ℝ) (m : ∀ a : Fin s, Fin (n a) → ℝ)
    (Q : Fin s → (V ≃ₗᵢ[ℝ] V)) (q : ∀ a : Fin s, Fin (n a) → V) (f : V → ℝ) :
    ∑ i : Fin (∑ a, n a), blockUnionMass c m i * f (blockUnionConfig (fun a x ↦ Q a x) q i) =
      ∑ a : Fin s, c a * ∑ j : Fin (n a), m a j * f (Q a (q a j)) := by
  rw [← (finBlockEquiv n).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [blockUnionMass_finBlockEquiv, blockUnionConfig_finBlockEquiv, mul_assoc,
    ← Finset.mul_sum]

/-- Closure of weighted spherical $k$-designs under positive scaling and orthogonal rotations:
given $s \ge 1$ weighted spherical $k$-designs
$(q^{(a)}, m^{(a)})$ on $S_R(V)$, positive weights $c_a > 0$, and orthogonal transformations
$Q_a \in O(V)$, the assembled union $\bigsqcup_{a=1}^s Q_a X_a$ with weights $c_a m^{(a)}$ is a
weighted spherical $k$-design on $S_R(V)$. -/
theorem weightedDesign_closure {s : ℕ} (hs : 1 ≤ s) {n : Fin s → ℕ} {R : ℝ} {k : ℕ}
    {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    {Q : Fin s → (V ≃ₗᵢ[ℝ] V)}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    IsWeightedSphericalDesign R k (blockUnionMass c m)
      (blockUnionConfig (fun a x ↦ Q a x) q) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let a₀ : Fin s := Classical.arbitrary (Fin s)
  have hdes_all : ∀ a : Fin s,
      0 < R ∧ 0 < totalMass (m a) ∧ (∀ j : Fin (n a), 0 < m a j) ∧ (∀ j : Fin (n a), ‖q a j‖ = R) ∧
        ∀ (r : ℕ) (L : Fin r → (V →ₗ[ℝ] ℝ)) (P : MvPolynomial (Fin r) ℝ), P.totalDegree ≤ k →
          (totalMass (m a))⁻¹ * ∑ j : Fin (n a), m a j * MvPolynomial.eval (fun l ↦ L l (q a j)) P =
            ∫ u : sphere (0 : V) 1,
              MvPolynomial.eval (fun l ↦ L l (R • (u : V))) P ∂(uniformSphereMeasure V) :=
    fun a ↦ isWeightedSphericalDesign_iff.mp (hdes a)
  have hR : 0 < R := (hdes_all a₀).1
  have hM : 0 < totalMass (blockUnionMass c m) := by
    rw [totalMass_blockUnionMass]
    exact Finset.sum_pos (fun a _ ↦ mul_pos (hc a) (hdes_all a).2.1) Finset.univ_nonempty
  rw [isWeightedSphericalDesign_iff]
  refine ⟨hR, hM, fun i ↦ ?_, fun i ↦ ?_, fun r L P hP ↦ ?_⟩
  · have hi : finBlockEquiv n ((finBlockEquiv n).symm i) = i := (finBlockEquiv n).apply_symm_apply i
    rw [← hi, blockUnionMass_finBlockEquiv]
    exact mul_pos (hc _) ((hdes_all _).2.2.1 _)
  · have hi : finBlockEquiv n ((finBlockEquiv n).symm i) = i := (finBlockEquiv n).apply_symm_apply i
    rw [← hi, blockUnionConfig_finBlockEquiv, LinearIsometryEquiv.norm_map]
    exact (hdes_all _).2.2.2.1 _
  · let I : ℝ :=
      ∫ u : sphere (0 : V) 1, MvPolynomial.eval (fun l ↦ L l (R • (u : V))) P
        ∂uniformSphereMeasure V
    have hblock :
        ∀ a : Fin s,
          ∑ j : Fin (n a), m a j * MvPolynomial.eval (fun l ↦ L l (Q a (q a j))) P =
            totalMass (m a) * I := fun a ↦ by
      have hrot := isWeightedSphericalDesign_iff.mp
        (IsWeightedSphericalDesign.linearIsometryEquiv (hdes a) (Q a))
      have hq_a := hrot.2.2.2.2 r L P hP
      have hMa_ne : totalMass (m a) ≠ 0 := (hdes_all a).2.1.ne'
      calc
        ∑ j : Fin (n a), m a j * MvPolynomial.eval (fun l ↦ L l (Q a (q a j))) P
          = totalMass (m a) *
              ((totalMass (m a))⁻¹ *
                ∑ j : Fin (n a), m a j * MvPolynomial.eval (fun l ↦ L l ((Q a ∘ q a) j)) P) := by
            simp only [Function.comp_apply]
            rw [← mul_assoc, mul_inv_cancel₀ hMa_ne, one_mul]
        _ = totalMass (m a) * I := by rw [hq_a]
    rw [sum_blockUnionMass_mul c m Q q (fun x ↦ MvPolynomial.eval (fun l ↦ L l x) P)]
    simp_rw [hblock, ← mul_assoc, ← Finset.sum_mul, ← totalMass_blockUnionMass]
    rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

/-- Relative-rotation central configurations: for
$d = \dim V \ge 2$, $k \ge 1$, and $s \ge 1$, every collision-free union
$Q_1 X_1 \cup \cdots \cup Q_s X_s$ of orthogonally rotated and independently mass-rescaled
weighted spherical $k$-designs on $S_R(V)$ is a central configuration for $\sigma = 2k$ with
multiplier $\lambda_{d,k}(M, R)$. -/
theorem relativeRotations_isHomogeneousCentralConfig
    (hd : 2 ≤ Module.finrank ℝ V) {s : ℕ} (hs : 1 ≤ s) {n : Fin s → ℕ} {R : ℝ} {k : ℕ}
    (hk : 1 ≤ k) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    {Q : Fin s → (V ≃ₗᵢ[ℝ] V)}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    (hcf : IsCollisionFree (blockUnionConfig (fun a x ↦ Q a x) q)) :
    IsHomogeneousCentralConfigWith (2 * k) (blockUnionMass c m)
      (blockUnionConfig (fun a x ↦ Q a x) q)
      (evenDesignMultiplier (Module.finrank ℝ V) k
        (totalMass (blockUnionMass c m)) R) :=
  evenPowerDesign_isHomogeneousCentralConfigWith hd hk (weightedDesign_closure hs hc hdes) hcf

end DesignClosure

end Papers.arxiv_2610_04136
