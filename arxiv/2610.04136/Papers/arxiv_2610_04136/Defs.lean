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

public import PaperLib.Dynamics.NBody.WintnerConley
public import PaperLib.Dynamics.Hamiltonian.NBodyGeometry.PlanarConvex
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Convex.Extreme

/-!
# Core Definitions for Even-Power Central Configurations and Weighted Spherical Designs

Foundational definitions and equivalence/evaluation APIs for `arXiv:2610.04136v1` (*Continuous
Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski):

1. **Homogeneous $N$-body potentials, force fields, central configurations, and Hooke degeneracy**
   (`Dynamics.homogeneousPotential`, `Dynamics.logPotential`, `Dynamics.homogeneousAccel`,
   `Dynamics.IsHomogeneousCentralConfigWith`, `Dynamics.IsHomogeneousCentralConfig`,
   `Dynamics.isHomogeneousCentralConfigWith_two`, `Dynamics.GenericHomogeneousFinitenessProblem`):
   homogeneous pair potentials $U_\sigma$ ($\sigma \ne 0$) and $U_0$ ($\sigma = 0$), acceleration
   field $F_i^{(\sigma)}(q) = \sum_{j \ne i} m_j (q_j - q_i)\|q_j - q_i\|^{\sigma - 2}$, central
   configurations $F_i^{(\sigma)}(q) = \lambda (q_i - c(m, q))$, the Hooke case $\sigma = 2$, and
   Problem 1.1.
2. **Euclidean similarity, mass-preserving weighted similarity, and strict convexity**
   (`Dynamics.NBodyGeometry.IsSimilarConfig`, `Dynamics.configSimilarSetoid`,
   `Dynamics.IsWeightedSimilar`, `Dynamics.weightedSimilarSetoid`,
   `Dynamics.IsStrictlyConvexConfig`): labelled and mass-compatible unlabelled similarity
   equivalences $q'_i = a + s Q q_i$ ($s > 0$, $Q \in O(V)$) and strict planar convexity.
3. **Radius-$R$ sphere probability measure, weighted spherical $k$-designs, and block unions**
   (`Quadrature.sphereRadiusHomeomorph`, `Quadrature.sphereRadiusProbMeasure`,
   `Quadrature.IsWeightedSphericalDesign`, `Quadrature.evenDesignMultiplier`,
   `Quadrature.evenDesignMultiplier_two`, `Quadrature.evenDesignMultiplier_three`,
   `Dynamics.finBlockEquiv`, `Dynamics.blockUnionMass`, `Dynamics.blockUnionConfig`):
   coordinate-free weighted spherical $k$-designs on $S_R(V)$ with normalized rotation-invariant
   measure $\nu_R$, rising-factorial multiplier $\lambda_{d,k}$, and multi-block union indexing.

## Main declarations

* `Papers.arxiv_2610_04136.Dynamics.homogeneousPotential`,
  `Papers.arxiv_2610_04136.Dynamics.logPotential`,
  `Papers.arxiv_2610_04136.Dynamics.homogeneousAccel`,
  `Papers.arxiv_2610_04136.Dynamics.IsHomogeneousCentralConfigWith`,
  `Papers.arxiv_2610_04136.Dynamics.IsHomogeneousCentralConfig`,
  `Papers.arxiv_2610_04136.Dynamics.GenericHomogeneousFinitenessProblem`.
* `Papers.arxiv_2610_04136.Dynamics.configSimilarSetoid`,
  `Papers.arxiv_2610_04136.Dynamics.IsWeightedSimilar`,
  `Papers.arxiv_2610_04136.Dynamics.weightedSimilarSetoid`,
  `Papers.arxiv_2610_04136.Dynamics.IsStrictlyConvexConfig`.
* `Papers.arxiv_2610_04136.Dynamics.finBlockEquiv`,
  `Papers.arxiv_2610_04136.Dynamics.blockUnionMass`,
  `Papers.arxiv_2610_04136.Dynamics.blockUnionConfig`.
* `Papers.arxiv_2610_04136.Quadrature.sphereRadiusHomeomorph`,
  `Papers.arxiv_2610_04136.Quadrature.sphereRadiusProbMeasure`,
  `Papers.arxiv_2610_04136.Quadrature.IsWeightedSphericalDesign`,
  `Papers.arxiv_2610_04136.Quadrature.evenDesignMultiplier`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{eq:similarity-equivalence}`,
  `\label{eq:rotated-design-union}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric MvPolynomial Polynomial Set Finset TauCeti TauCeti.Probability
open _root_.Dynamics
open scoped RealInnerProductSpace Topology

namespace Dynamics

/-! ### 1. Homogeneous potentials, acceleration field, and central configurations -/

section PairPotentials

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V]

/-- Homogeneous $N$-body pair potential
$U_\sigma(q) = \frac{\kappa}{\sigma} \sum_{i < j} m_i m_j \|q_i - q_j\|^\sigma$
for $\sigma \ne 0$. -/
def homogeneousPotential (κ σ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) : ℝ :=
  (κ / σ) * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ σ

/-- Logarithmic $N$-body pair potential
$U_0(q) = \kappa \sum_{i < j} m_i m_j \log \|q_i - q_j\|$ corresponding to the limit
$\sigma \to 0$. -/
def logPotential (κ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) : ℝ :=
  κ * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    m p.1 * m p.2 * Real.log ‖q p.1 - q p.2‖

end PairPotentials

section HomogeneousPotentials

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Homogeneous $N$-body acceleration field
$F_i^{(\sigma)}(q) = \sum_{j \ne i} m_j \|q_j - q_i\|^{\sigma - 2} (q_j - q_i)$. -/
def homogeneousAccel (σ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) (i : Fin N) : V :=
  ∑ j ∈ Finset.univ.erase i, (m j * ‖q j - q i‖ ^ (σ - 2)) • (q j - q i)

@[grind =]
theorem homogeneousAccel_apply (σ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) (i : Fin N) :
    homogeneousAccel σ m q i =
      ∑ j ∈ Finset.univ.erase i, (m j * ‖q j - q i‖ ^ (σ - 2)) • (q j - q i) := by
  rfl

/-- Hooke acceleration identity: for $\sigma = 2$,
$F_i^{(2)}(q) = -M (q_i - c(m, q))$ whenever $M = \sum_j m_j \ne 0$. -/
theorem homogeneousAccel_two {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → V) (i : Fin N) :
    homogeneousAccel 2 m q i = (-totalMass m) • (q i - barycenter m q) := by
  rw [homogeneousAccel_apply, barycenter_def, totalMass_def]
  have hsum :
      ∑ j ∈ Finset.univ.erase i, (m j * ‖q j - q i‖ ^ ((2 : ℝ) - 2)) • (q j - q i) =
        (∑ j : Fin N, m j • q j) - (∑ j : Fin N, m j) • q i := by
    have h1 :
        ∑ j ∈ Finset.univ.erase i, (m j * ‖q j - q i‖ ^ ((2 : ℝ) - 2)) • (q j - q i) =
          ∑ j : Fin N, (m j • q j - m j • q i) := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      simp [smul_sub]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [hsum, smul_sub, neg_smul, smul_smul, neg_mul,
    mul_inv_cancel₀ (by simpa [totalMass_def] using hm), neg_one_smul]
  abel

/-- A collision-free configuration $q : \mathrm{Fin}\, N \to V$ is a central configuration with
central multiplier $\lambda \in \mathbb{R}$ for exponent $\sigma \in \mathbb{R}$ and mass vector
$m : \mathrm{Fin}\, N \to \mathbb{R}$ if $F_i^{(\sigma)}(q) = \lambda (q_i - c(m, q))$ for all
$i$. -/
def IsHomogeneousCentralConfigWith (σ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) (lam : ℝ) : Prop :=
  IsCollisionFree q ∧ ∀ i : Fin N, homogeneousAccel σ m q i = lam • (q i - barycenter m q)

@[grind =]
theorem isHomogeneousCentralConfigWith_iff {σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V} {lam : ℝ} :
    IsHomogeneousCentralConfigWith σ m q lam ↔
      IsCollisionFree q ∧
        ∀ i : Fin N, homogeneousAccel σ m q i = lam • (q i - barycenter m q) := by
  rfl

/-- Global Hooke degeneracy: for $\sigma = 2$ and $M \ne 0$,
every collision-free configuration is central with multiplier $\lambda = -M$. -/
theorem isHomogeneousCentralConfigWith_two {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : Fin N → V} (hq : IsCollisionFree q) :
    IsHomogeneousCentralConfigWith 2 m q (-totalMass m) :=
  ⟨hq, homogeneousAccel_two hm q⟩

/-- A collision-free configuration $q : \mathrm{Fin}\, N \to V$ is a central configuration for
exponent $\sigma \in \mathbb{R}$ and mass vector $m : \mathrm{Fin}\, N \to \mathbb{R}$ if there
exists a real multiplier $\lambda$ satisfying `Dynamics.IsHomogeneousCentralConfigWith σ m q lam`.
-/
def IsHomogeneousCentralConfig (σ : ℝ) (m : Fin N → ℝ) (q : Fin N → V) : Prop :=
  ∃ lam : ℝ, IsHomogeneousCentralConfigWith σ m q lam

@[grind =]
theorem isHomogeneousCentralConfig_iff {σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V} :
    IsHomogeneousCentralConfig σ m q ↔
      ∃ lam : ℝ, IsHomogeneousCentralConfigWith σ m q lam := by
  rfl

theorem IsHomogeneousCentralConfigWith.isCollisionFree {σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    {lam : ℝ} (h : IsHomogeneousCentralConfigWith σ m q lam) : IsCollisionFree q := h.1

theorem IsHomogeneousCentralConfigWith.accel_eq {σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    {lam : ℝ} (h : IsHomogeneousCentralConfigWith σ m q lam) (i : Fin N) :
    homogeneousAccel σ m q i = lam • (q i - barycenter m q) := h.2 i

theorem IsHomogeneousCentralConfigWith.isHomogeneousCentralConfig {σ : ℝ} {m : Fin N → ℝ}
    {q : Fin N → V} {lam : ℝ} (h : IsHomogeneousCentralConfigWith σ m q lam) :
    IsHomogeneousCentralConfig σ m q := ⟨lam, h⟩

theorem IsHomogeneousCentralConfig.isCollisionFree {σ : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    (h : IsHomogeneousCentralConfig σ m q) : IsCollisionFree q := h.choose_spec.1

end HomogeneousPotentials

/-! ### 2. Euclidean similarities, weighted similarities, and strict convexity -/

section SimilaritiesAndConvexity

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Two weighted configurations $(m, q)$ and $(m, q')$ with fixed mass vector
$m : \mathrm{Fin}\, N \to \mathbb{R}$ are similar modulo Euclidean similarities and mass-preserving
permutations if there exist $a \in V$, $s > 0$, $Q \in O(V)$, and $\pi \in S_N$ with
$m \circ \pi = m$ such that $q'_i = a + s Q(q_{\pi(i)})$ for every $i$. -/
def IsWeightedSimilar (m : Fin N → ℝ) (q q' : Fin N → V) : Prop :=
  ∃ (a : V) (s : ℝ) (Q : V ≃ₗᵢ[ℝ] V) (π : Equiv.Perm (Fin N)),
    0 < s ∧ (∀ i, m (π i) = m i) ∧ ∀ i : Fin N, q' i = a + s • Q (q (π i))

@[grind =]
theorem isWeightedSimilar_iff {m : Fin N → ℝ} {q q' : Fin N → V} :
    IsWeightedSimilar m q q' ↔
      ∃ (a : V) (s : ℝ) (Q : V ≃ₗᵢ[ℝ] V) (π : Equiv.Perm (Fin N)),
        0 < s ∧ (∀ i, m (π i) = m i) ∧ ∀ i : Fin N, q' i = a + s • Q (q (π i)) := by
  rfl

variable (N V) in
/-- Equivalence `Setoid` of labelled Euclidean similarity
`Dynamics.NBodyGeometry.IsSimilarConfig`. -/
@[expose] def configSimilarSetoid : Setoid (Fin N → V) where
  r := PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig
  iseqv := PaperLib.Dynamics.NBodyGeometry.equivalence_isSimilarConfig

theorem IsWeightedSimilar.refl (m : Fin N → ℝ) (q : Fin N → V) : IsWeightedSimilar m q q :=
  ⟨0, 1, LinearIsometryEquiv.refl ℝ V, Equiv.refl (Fin N), one_pos, fun _ ↦ rfl, fun i ↦ by simp⟩

theorem IsWeightedSimilar.symm {m : Fin N → ℝ} {q q' : Fin N → V}
    (h : IsWeightedSimilar m q q') : IsWeightedSimilar m q' q := by
  rcases h with ⟨a, s, Q, π, hs, hm, hq⟩
  refine ⟨-(s⁻¹ • Q.symm a), s⁻¹, Q.symm, π.symm, inv_pos.mpr hs,
    fun i ↦ by simpa using (hm (π.symm i)).symm, fun i ↦ ?_⟩
  have hi := congr_arg Q.symm (sub_eq_iff_eq_add'.mpr (hq (π.symm i)))
  simp only [map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply, Equiv.apply_symm_apply] at hi
  calc
    q i = s⁻¹ • (s • q i) := by rw [inv_smul_smul₀ hs.ne']
    _ = s⁻¹ • (Q.symm (q' (π.symm i)) - Q.symm a) := by rw [← hi]
    _ = -(s⁻¹ • Q.symm a) + s⁻¹ • Q.symm (q' (π.symm i)) := by rw [smul_sub, sub_eq_neg_add]

theorem IsWeightedSimilar.trans {m : Fin N → ℝ} {q₁ q₂ q₃ : Fin N → V}
    (h₁ : IsWeightedSimilar m q₁ q₂) (h₂ : IsWeightedSimilar m q₂ q₃) :
    IsWeightedSimilar m q₁ q₃ := by
  rcases h₁ with ⟨a₁, s₁, Q₁, π₁, hs₁, hm₁, hq₁⟩
  rcases h₂ with ⟨a₂, s₂, Q₂, π₂, hs₂, hm₂, hq₂⟩
  refine ⟨a₂ + s₂ • Q₂ a₁, s₂ * s₁, Q₁.trans Q₂, π₂.trans π₁, mul_pos hs₂ hs₁,
    fun i ↦ (hm₁ (π₂ i)).trans (hm₂ i), fun i ↦ ?_⟩
  rw [hq₂ i, hq₁ (π₂ i), map_add, map_smul, smul_add, smul_smul, add_assoc,
    LinearIsometryEquiv.trans_apply, Equiv.trans_apply]

variable (V) in
/-- Equivalence `Setoid` of mass-preserving weighted similarity `Dynamics.IsWeightedSimilar m`. -/
@[expose] def weightedSimilarSetoid (m : Fin N → ℝ) : Setoid (Fin N → V) where
  r := IsWeightedSimilar m
  iseqv := ⟨IsWeightedSimilar.refl m, IsWeightedSimilar.symm, IsWeightedSimilar.trans⟩

/-- A planar configuration $q : \mathrm{Fin}\, N \to V$ is strictly convex if it is collision-free,
has affine configuration dimension $2$, and every point $q_i$ is an extreme point (vertex) of the
convex hull $\mathrm{convexHull}\,\mathbb{R}\,(\mathrm{range}\, q)$. -/
def IsStrictlyConvexConfig (q : Fin N → V) : Prop :=
  PaperLib.Dynamics.NBodyGeometry.IsStrictlyConvexConfig q ∧ configDim q = 2

@[grind =]
theorem isStrictlyConvexConfig_iff {q : Fin N → V} :
    IsStrictlyConvexConfig q ↔
      IsCollisionFree q ∧ configDim q = 2 ∧
        ∀ i : Fin N, q i ∈ (convexHull ℝ (Set.range q)).extremePoints ℝ := by
  rw [IsStrictlyConvexConfig,
    PaperLib.Dynamics.NBodyGeometry.isStrictlyConvexConfig_iff_extremePoints]
  tauto

/-- Problem 1.1: Generic finiteness for homogeneous
potentials of exponent $\sigma$ for $n$ bodies of affine configuration dimension $d$
($1 \le d \le n - 1$): whether there exists a dense open subset of positive mass vectors
$m \in \mathbb{R}_{>0}^n$ for which the quotient of central configurations of dimension $d$ by
Euclidean similarity is finite. -/
def GenericHomogeneousFinitenessProblem (n d : ℕ) (σ : ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ Dense U ∧
    ∀ m ∈ U, (∀ i, 0 < m i) →
      Finite {c : Quotient (configSimilarSetoid n (EuclideanSpace ℝ (Fin d))) //
        ∃ q : Fin n → EuclideanSpace ℝ (Fin d),
          Quotient.mk (configSimilarSetoid n (EuclideanSpace ℝ (Fin d))) q = c ∧
          configDim q = d ∧ IsHomogeneousCentralConfig σ m q}

@[grind =]
theorem genericHomogeneousFinitenessProblem_iff {n d : ℕ} {σ : ℝ} :
    GenericHomogeneousFinitenessProblem n d σ ↔
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ Dense U ∧
        ∀ m ∈ U, (∀ i, 0 < m i) →
          Finite {c : Quotient (configSimilarSetoid n (EuclideanSpace ℝ (Fin d))) //
            ∃ q : Fin n → EuclideanSpace ℝ (Fin d),
              Quotient.mk (configSimilarSetoid n (EuclideanSpace ℝ (Fin d))) q = c ∧
              configDim q = d ∧ IsHomogeneousCentralConfig σ m q} := by
  rfl

end SimilaritiesAndConvexity

/-! ### 3. Multi-block disjoint union indexing for configurations and masses -/

section BlockUnion

private def sigmaSuccEquiv {s : ℕ} (n : Fin (s + 1) → ℕ) :
    (Σ a : Fin (s + 1), Fin (n a)) ≃ Fin (n 0) ⊕ (Σ a : Fin s, Fin (n a.succ)) where
  toFun p := Fin.cases (motive := fun a ↦ Fin (n a) → Fin (n 0) ⊕ (Σ b : Fin s, Fin (n b.succ)))
    Sum.inl (fun b j ↦ Sum.inr ⟨b, j⟩) p.1 p.2
  invFun x := Sum.elim (fun j ↦ Sigma.mk (0 : Fin (s + 1)) j)
    (fun q ↦ Sigma.mk q.1.succ q.2) x
  left_inv p := by rcases p with ⟨a, j⟩; exact Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) a j
  right_inv x := by rcases x with j | ⟨b, j⟩ <;> rfl

/-- Canonical block-flattening equivalence `(Σ a : Fin s, Fin (n a)) ≃ Fin (∑ a, n a)`. -/
def finBlockEquiv : ∀ {s : ℕ} (n : Fin s → ℕ), (Σ a : Fin s, Fin (n a)) ≃ Fin (∑ a, n a)
  | 0, _ =>
    { toFun := fun p ↦ p.1.elim0
      invFun := fun i ↦ i.elim0
      left_inv := fun p ↦ p.1.elim0
      right_inv := fun i ↦ i.elim0 }
  | _ + 1, n =>
    ((sigmaSuccEquiv n).trans
      (Equiv.sumCongr (Equiv.refl (Fin (n 0))) (finBlockEquiv (fun a ↦ n a.succ)))).trans
      (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ n).symm))

/-- Assembled mass vector on `Fin (∑ a, n a)` obtained by scaling each block $a$'s weight vector
`m a : Fin (n a) → ℝ` by `c a : ℝ`. -/
def blockUnionMass {s : ℕ} {n : Fin s → ℕ} (c : Fin s → ℝ) (m : ∀ a : Fin s, Fin (n a) → ℝ) :
    Fin (∑ a, n a) → ℝ :=
  fun i ↦
    let p := (finBlockEquiv n).symm i
    c p.1 * m p.1 p.2

theorem blockUnionMass_def {s : ℕ} {n : Fin s → ℕ} (c : Fin s → ℝ)
    (m : ∀ a : Fin s, Fin (n a) → ℝ) :
    blockUnionMass c m = fun i ↦
      let p := (finBlockEquiv n).symm i
      c p.1 * m p.1 p.2 := by
  rfl

@[simp, grind =]
theorem blockUnionMass_finBlockEquiv {s : ℕ} {n : Fin s → ℕ} (c : Fin s → ℝ)
    (m : ∀ a : Fin s, Fin (n a) → ℝ) (a : Fin s) (j : Fin (n a)) :
    blockUnionMass c m (finBlockEquiv n ⟨a, j⟩) = c a * m a j := by
  have hp : (finBlockEquiv n).symm (finBlockEquiv n ⟨a, j⟩) = ⟨a, j⟩ :=
    (finBlockEquiv n).symm_apply_apply ⟨a, j⟩
  rw [blockUnionMass_def]
  dsimp only
  rw [hp]

/-- Assembled configuration on `Fin (∑ a, n a)` obtained by applying a map `Q a : V → W` to each
block `q a : Fin (n a) → V`. -/
def blockUnionConfig {s : ℕ} {n : Fin s → ℕ} {V W : Type*} (Q : Fin s → (V → W))
    (q : ∀ a : Fin s, Fin (n a) → V) : Fin (∑ a, n a) → W :=
  fun i ↦
    let p := (finBlockEquiv n).symm i
    Q p.1 (q p.1 p.2)

theorem blockUnionConfig_def {s : ℕ} {n : Fin s → ℕ} {V W : Type*} (Q : Fin s → (V → W))
    (q : ∀ a : Fin s, Fin (n a) → V) :
    blockUnionConfig Q q = fun i ↦
      let p := (finBlockEquiv n).symm i
      Q p.1 (q p.1 p.2) := by
  rfl

@[simp, grind =]
theorem blockUnionConfig_finBlockEquiv {s : ℕ} {n : Fin s → ℕ} {V W : Type*}
    (Q : Fin s → (V → W)) (q : ∀ a : Fin s, Fin (n a) → V) (a : Fin s) (j : Fin (n a)) :
    blockUnionConfig Q q (finBlockEquiv n ⟨a, j⟩) = Q a (q a j) := by
  have hp : (finBlockEquiv n).symm (finBlockEquiv n ⟨a, j⟩) = ⟨a, j⟩ :=
    (finBlockEquiv n).symm_apply_apply ⟨a, j⟩
  rw [blockUnionConfig_def]
  dsimp only
  rw [hp]

end BlockUnion

end Dynamics

namespace Quadrature

/-! ### 4. Radius-$R$ sphere measure, weighted spherical $k$-designs, and design multiplier -/

section WeightedDesignDefs

/-- Homeomorphism $S_1(V) \simeq_t S_R(V)$ sending $u \mapsto R u$ for $R > 0$. -/
def sphereRadiusHomeomorph {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) :
    sphere (0 : V) 1 ≃ₜ sphere (0 : V) R where
  toFun u := ⟨R • (u : V), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.mp u.2, mul_one]⟩
  invFun x := ⟨R⁻¹ • (x : V), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le,
      mem_sphere_zero_iff_norm.mp x.2, inv_mul_cancel₀ hR.ne']⟩
  left_inv u := Subtype.ext (inv_smul_smul₀ hR.ne' (u : V))
  right_inv x := Subtype.ext (smul_inv_smul₀ hR.ne' (x : V))
  continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_sphereRadiusHomeomorph_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) (u : sphere (0 : V) 1) :
    ((sphereRadiusHomeomorph hR u : sphere (0 : V) R) : V) = R • (u : V) := by
  rfl

@[simp, grind =]
theorem coe_sphereRadiusHomeomorph_symm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) (x : sphere (0 : V) R) :
    (((sphereRadiusHomeomorph hR).symm x : sphere (0 : V) 1) : V) = R⁻¹ • (x : V) := by
  rfl

/-- Normalized rotation-invariant probability measure $\nu_R$ on $S_R(V)$ for $R > 0$, defined as
the pushforward of `uniformSphereMeasure V` under radial scaling $u \mapsto R u$. -/
def sphereRadiusProbMeasure (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {R : ℝ} (hR : 0 < R) :
    Measure (sphere (0 : V) R) :=
  (uniformSphereMeasure V).map (sphereRadiusHomeomorph hR)

/-- Coordinate-free **weighted spherical $k$-design**
on $S_R(V)$: a nonempty configuration $q : \mathrm{Fin}\, N \to V$ on $S_R(V)$ ($R > 0$) with
positive weights $m : \mathrm{Fin}\, N \to \mathbb{R}$ ($m_i > 0$, $M = \sum_i m_i > 0$) whose
normalized weighted average reproduces the spherical integral over $S_R(V)$ of every real
polynomial $p : V \to \mathbb{R}$ of total degree at most $k$. -/
def IsWeightedSphericalDesign {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (R : ℝ) (k : ℕ) (m : Fin N → ℝ) (q : Fin N → V) : Prop :=
  0 < R ∧ 0 < totalMass m ∧ (∀ i : Fin N, 0 < m i) ∧ (∀ i : Fin N, ‖q i‖ = R) ∧
    ∀ (r : ℕ) (L : Fin r → (V →ₗ[ℝ] ℝ)) (P : MvPolynomial (Fin r) ℝ), P.totalDegree ≤ k →
      (totalMass m)⁻¹ * ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q i)) P =
        ∫ u : sphere (0 : V) 1,
          MvPolynomial.eval (fun j ↦ L j (R • (u : V))) P ∂(uniformSphereMeasure V)

@[grind =]
theorem isWeightedSphericalDesign_iff {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {R : ℝ} {k : ℕ} {m : Fin N → ℝ} {q : Fin N → V} :
    IsWeightedSphericalDesign R k m q ↔
      0 < R ∧ 0 < totalMass m ∧ (∀ i : Fin N, 0 < m i) ∧ (∀ i : Fin N, ‖q i‖ = R) ∧
        ∀ (r : ℕ) (L : Fin r → (V →ₗ[ℝ] ℝ)) (P : MvPolynomial (Fin r) ℝ), P.totalDegree ≤ k →
          (totalMass m)⁻¹ * ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q i)) P =
            ∫ u : sphere (0 : V) 1,
              MvPolynomial.eval (fun j ↦ L j (R • (u : V))) P ∂(uniformSphereMeasure V) := by
  rfl

/-- Even-power spherical-design central multiplier
$\lambda_{d,k}(M, R) = -2^{2k-1} M R^{2k-2} \frac{((d-1)/2)_k}{(d-1)_k}$. -/
def evenDesignMultiplier (d k : ℕ) (M R : ℝ) : ℝ :=
  -(2 : ℝ) ^ (2 * k - 1) * M * R ^ (2 * k - 2) *
    ((ascPochhammer ℝ k).eval (((d : ℝ) - 1) / 2) / (ascPochhammer ℝ k).eval ((d : ℝ) - 1))

theorem evenDesignMultiplier_def (d k : ℕ) (M R : ℝ) :
    evenDesignMultiplier d k M R =
      -(2 : ℝ) ^ (2 * k - 1) * M * R ^ (2 * k - 2) *
        ((ascPochhammer ℝ k).eval (((d : ℝ) - 1) / 2) /
          (ascPochhammer ℝ k).eval ((d : ℝ) - 1)) := by
  rfl

/-- Planar ($d = 2$) specialization of `evenDesignMultiplier`:
$\lambda_{2,k}(M, R) = -\frac{1}{2} \binom{2k}{k} M R^{2k-2}$ for $k \ge 1$. -/
theorem evenDesignMultiplier_two {k : ℕ} (hk : 1 ≤ k) (M R : ℝ) :
    evenDesignMultiplier 2 k M R =
      -(1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ) * M * R ^ (2 * k - 2) := by
  rw [evenDesignMultiplier_def]
  have hd : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hd]
  have hp : (2 : ℝ) ^ (2 * k) * (ascPochhammer ℝ k).eval ((1 : ℝ) / 2) * (Nat.factorial k : ℝ) =
      (Nat.factorial (2 * k) : ℝ) := by
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · norm_num [ascPochhammer_succ_right]
      · have ih' := ih hm
        have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        have hpow2 : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
          rw [h2m, pow_succ, pow_succ]; ring
        rw [ascPochhammer_succ_eval, Nat.factorial_succ, hpow2, h2m, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast
        calc
          4 * (2 : ℝ) ^ (2 * m) *
              ((ascPochhammer ℝ m).eval (1 / 2) * (1 / 2 + (m : ℝ))) *
              (((m : ℝ) + 1) * (Nat.factorial m : ℝ))
            = (2 * (1 / 2 + (m : ℝ))) * (2 * ((m : ℝ) + 1)) *
                ((2 : ℝ) ^ (2 * m) * (ascPochhammer ℝ m).eval (1 / 2) *
                  (Nat.factorial m : ℝ)) := by ring
          _ = (2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1)) * (Nat.factorial (2 * m) : ℝ) := by
              rw [ih']; ring
          _ = ((2 * (m : ℝ) + 1) + 1) * ((2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ)) := by
              ring
  have hden : (ascPochhammer ℝ k).eval (1 : ℝ) = (Nat.factorial k : ℝ) := by
    rw [ascPochhammer_eval_one]
  have hnum :
      (2 : ℝ) ^ (2 * k - 1) * ((ascPochhammer ℝ k).eval ((1 : ℝ) / 2) / (Nat.factorial k : ℝ)) =
        (1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
    have hchoose :
        (Nat.choose (2 * k) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ) =
          (Nat.factorial (2 * k) : ℝ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
      have hsub : 2 * k - k = k := by omega
      rw [hsub] at hc
      exact_mod_cast hc
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpow : (2 : ℝ) ^ (2 * k - 1) * 2 = (2 : ℝ) ^ (2 * k) := by
      have hexp : (2 * k - 1) + 1 = 2 * k := by omega
      rw [← pow_succ, hexp]
    calc
      (2 : ℝ) ^ (2 * k - 1) * ((ascPochhammer ℝ k).eval (1 / 2) / (Nat.factorial k : ℝ))
        = ((2 : ℝ) ^ (2 * k - 1) * 2 * (ascPochhammer ℝ k).eval (1 / 2) * (Nat.factorial k : ℝ)) /
            (2 * (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) := by
          field_simp [hfac_ne]
      _ = ((2 : ℝ) ^ (2 * k) * (ascPochhammer ℝ k).eval (1 / 2) * (Nat.factorial k : ℝ)) /
            (2 * (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) := by
          rw [hpow]
      _ = (Nat.factorial (2 * k) : ℝ) /
            (2 * (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) := by
          rw [hp]
      _ = ((Nat.choose (2 * k) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) /
            (2 * (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) := by
          rw [hchoose]
      _ = (1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
          field_simp [hfac_ne]
  rw [hden]
  calc
    -(2 : ℝ) ^ (2 * k - 1) * M * R ^ (2 * k - 2) *
        ((ascPochhammer ℝ k).eval (1 / 2) / (Nat.factorial k : ℝ))
      = -((2 : ℝ) ^ (2 * k - 1) * ((ascPochhammer ℝ k).eval (1 / 2) / (Nat.factorial k : ℝ))) *
          M * R ^ (2 * k - 2) := by ring
    _ = -(1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ) * M * R ^ (2 * k - 2) := by
          rw [hnum]; ring

/-- Three-dimensional ($d = 3$) specialization of `evenDesignMultiplier`: $\lambda_{3,k}(M, R) =
-\frac{2^{2k-1}}{k+1} M R^{2k-2}$. -/
theorem evenDesignMultiplier_three (k : ℕ) (M R : ℝ) :
    evenDesignMultiplier 3 k M R =
      -((2 : ℝ) ^ (2 * k - 1) / ((k : ℝ) + 1)) * M * R ^ (2 * k - 2) := by
  rw [evenDesignMultiplier_def]
  have hd : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have hd2 : ((2 : ℝ)) / 2 = 1 := by norm_num
  rw [hd, hd2, ascPochhammer_eval_one]
  have hden : (ascPochhammer ℝ k).eval (2 : ℝ) = (Nat.factorial (k + 1) : ℝ) := by
    induction k with
    | zero => norm_num
    | succ m ih =>
      have hfac :
          (Nat.factorial (m + 1 + 1) : ℝ) = ((m : ℝ) + 2) * (Nat.factorial (m + 1) : ℝ) := by
        rw [Nat.factorial_succ (m + 1)]
        push_cast; ring
      rw [ascPochhammer_succ_eval, ih, hfac]
      ring
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hden, Nat.factorial_succ]
  push_cast
  field_simp [hk1, hfac_ne]

end WeightedDesignDefs

end Quadrature

end Papers.arxiv_2610_04136
