module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennon Stewart, "Geometric Factorization of
   Sufficient Harmonic Representations", arXiv:2606.07346, https://arxiv.org/abs/2606.07346v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sufficiency.HalmosSavage
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sufficiency and Minimal Sufficiency of Orbit Quotients

This module formalizes the orbit-quotient sufficiency results from Kennon Stewart,
*Geometric Factorization of Sufficient Harmonic Representations* (`arXiv:2606.07346`),
using canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2606_07346.orbitQuotientMap`: the orbit quotient map
  $\pi : X \to X/G$ with invariance, equality characterization, and measurability.
* `Papers.arxiv_2606_07346.orbitFactorDensity`: descent of a $G$-invariant density
  $p_\theta : X \to \mathbb{R}$ to $q_\theta : X/G \to \mathbb{R}$.
* `Papers.arxiv_2606_07346.sufficiency_of_orbitQuotient`: if every density $p_\theta$
  in a dominated statistical family is $G$-invariant, then $\pi$ is a sufficient statistic.
* `Papers.arxiv_2606_07346.orbitQuotient_eq_iff_likelihoodProportional`,
  `Papers.arxiv_2606_07346.minimalSufficiency_pointwise_of_orbitQuotient`: exact pointwise
  likelihood-ratio characterization and pointwise minimal sufficiency of $\pi$.
* `Papers.arxiv_2606_07346.minimalSufficiency_of_orbitQuotient_countable_subfamily`,
  `Papers.arxiv_2606_07346.minimalSufficiency_of_orbitQuotient_countable`,
  `Papers.arxiv_2606_07346.minimalSufficiency_of_orbitQuotient_separable`,
  `Papers.arxiv_2606_07346.minimalSufficiency_of_orbitQuotient_count`: sharp
  measure-theoretic minimal sufficiency theorems for $\pi$ under a countable separating
  subfamily, countable parameter space, separable parameter space with continuous densities,
  or countable discrete sample space.
* `Papers.arxiv_2606_07346.orbitQuotient_not_minimalSufficient_counterexample`: genuine
  counterexample on the rotation action of `Circle` on `ℂ` showing that pointwise orbit
  distinguishability over an uncountable parameter space without a countable separating
  subfamily does not imply measure-theoretic minimal sufficiency.
* `Papers.arxiv_2606_07346.orbitQuotient_witness_bool`: non-vacuous witness on two
  i.i.d. Bernoulli trials under the coordinate-swap action of `Equiv.Perm (Fin 2)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2606_07346

public section

/-! ### Orbit quotient map and orbit-invariant density descent -/

section OrbitQuotientDefs

/-- The orbit quotient map $\pi : X \to X/G$ sending each point to its $G$-orbit. -/
def orbitQuotientMap (G X : Type*) [Group G] [MulAction G X] :
    X → MulAction.orbitRel.Quotient G X :=
  Quotient.mk (MulAction.orbitRel G X)

/-- Definitional equality for `orbitQuotientMap`. -/
theorem orbitQuotientMap_def (G X : Type*) [Group G] [MulAction G X] :
    orbitQuotientMap G X = Quotient.mk (MulAction.orbitRel G X) := by rfl

/-- The orbit quotient map is $G$-invariant. -/
@[simp]
theorem orbitQuotientMap_smul {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    orbitQuotientMap G X (g • x) = orbitQuotientMap G X x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))

/-- Two points map to the same orbit iff one lies in the $G$-orbit of the other. -/
theorem orbitQuotientMap_eq_iff {G X : Type*} [Group G] [MulAction G X] {x x' : X} :
    orbitQuotientMap G X x = orbitQuotientMap G X x' ↔ ∃ g : G, g • x' = x := by
  rw [orbitQuotientMap_def, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

/-- The orbit quotient map is surjective. -/
theorem orbitQuotientMap_surjective (G X : Type*) [Group G] [MulAction G X] :
    Function.Surjective (orbitQuotientMap G X) :=
  Quotient.mk_surjective

/-- The orbit quotient map is measurable with respect to the quotient $\sigma$-algebra. -/
theorem measurable_orbitQuotientMap (G X : Type*) [Group G] [MulAction G X]
    [MeasurableSpace X] : Measurable (orbitQuotientMap G X) :=
  measurable_quotient_mk''

/-- Descent of a $G$-invariant function $f : X \to \mathbb{R}$ to the orbit quotient $X/G$. -/
def orbitFactorDensity {G X : Type*} [Group G] [MulAction G X]
    (f : X → ℝ) (hinv : ∀ (g : G) (x : X), f (g • x) = f x) :
    MulAction.orbitRel.Quotient G X → ℝ :=
  Quotient.lift f fun _ b hab ↦ by
    rcases MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab) with ⟨g, rfl⟩
    exact hinv g b

/-- Definitional equality for `orbitFactorDensity`. -/
theorem orbitFactorDensity_def {G X : Type*} [Group G] [MulAction G X]
    (f : X → ℝ) (hinv : ∀ (g : G) (x : X), f (g • x) = f x) :
    orbitFactorDensity f hinv =
      Quotient.lift f (fun _ b hab ↦ by
        rcases MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab) with ⟨g, rfl⟩
        exact hinv g b) := by rfl

/-- Evaluating the descended function at the orbit of $x$ recovers $f(x)$. -/
@[simp]
theorem orbitFactorDensity_apply {G X : Type*} [Group G] [MulAction G X]
    (f : X → ℝ) (hinv : ∀ (g : G) (x : X), f (g • x) = f x) (x : X) :
    orbitFactorDensity f hinv (orbitQuotientMap G X x) = f x := by rfl

/-- Nonnegativity of the descended function from nonnegativity of $f$. -/
theorem orbitFactorDensity_nonneg {G X : Type*} [Group G] [MulAction G X]
    {f : X → ℝ} (hinv : ∀ (g : G) (x : X), f (g • x) = f x)
    (hnn : ∀ x, 0 ≤ f x) (q : MulAction.orbitRel.Quotient G X) :
    0 ≤ orbitFactorDensity f hinv q :=
  Quotient.inductionOn q hnn

/-- Measurability of the descended function with respect to the quotient $\sigma$-algebra. -/
theorem measurable_orbitFactorDensity {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] {f : X → ℝ} (hinv : ∀ (g : G) (x : X), f (g • x) = f x)
    (hf : Measurable f) : Measurable (orbitFactorDensity f hinv) :=
  measurable_from_quotient.mpr hf

end OrbitQuotientDefs

/-! ### Sufficiency of the orbit quotient -/

section OrbitSufficiency

/-- **Sufficiency of the orbit quotient**: if $\{P_\theta : \theta \in \Theta\}$ is a dominated
family of probability measures on $X$ with measurable nonnegative densities $p_\theta$ that are
invariant along the orbits of a group action $G \curvearrowright X$, then the orbit quotient map
$\pi : X \to X/G$ is a sufficient statistic for $\theta$. -/
theorem sufficiency_of_orbitQuotient
    {G Θ X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    (hinv : ∀ θ (g : G) (x : X), p θ (g • x) = p θ x) :
    IsCondExpSufficient P (orbitQuotientMap G X) :=
  isCondExpSufficient_of_factorization hP (measurable_orbitQuotientMap G X)
    (h := fun _ ↦ (1 : ℝ)) measurable_const
    (g := fun θ ↦ orbitFactorDensity (p θ) (hinv θ))
    (fun θ ↦ measurable_orbitFactorDensity (hinv θ) (hp_meas θ))
    (fun θ q ↦ orbitFactorDensity_nonneg (hinv θ) (hp_nonneg θ) q)
    (fun θ ↦ Filter.Eventually.of_forall fun x ↦ by simp)

end OrbitSufficiency

/-! ### Pointwise likelihood-ratio equivalence and pointwise minimal sufficiency -/

section PointwiseMinimalSufficiency

/-- For strictly positive densities, likelihood proportionality is equivalent to constancy of the
likelihood ratio $p_\theta(x) / p_\theta(x')$ in $\theta$. -/
theorem likelihoodProportional_iff_exists_div_const
    {Θ X : Type*} {p : Θ → X → ℝ} (hp_pos : ∀ θ x, 0 < p θ x) (x x' : X) :
    LikelihoodProportional p x x' ↔ ∃ c : ℝ, ∀ θ, p θ x / p θ x' = c := by
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := (likelihoodProportional_iff_div (fun θ ↦ hp_pos θ x')).mp h
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    by_cases hΘ : Nonempty Θ
    · obtain ⟨θ₀⟩ := hΘ
      have hc_pos : 0 < c := by
        rw [← hc θ₀]
        exact div_pos (hp_pos θ₀ x) (hp_pos θ₀ x')
      exact (likelihoodProportional_iff_div (fun θ ↦ hp_pos θ x')).mpr ⟨c, hc_pos, hc⟩
    · have hE : IsEmpty Θ := not_nonempty_iff.mp hΘ
      exact likelihoodProportional_iff.mpr ⟨1, zero_lt_one, fun θ ↦ hE.elim θ⟩

/-- **Pointwise likelihood-ratio equivalence for the orbit quotient**: under $G$-invariance and
orbit distinguishability, two points lie in the same orbit if and only if their likelihoods are
proportional across $\Theta$. -/
theorem orbitQuotient_eq_iff_likelihoodProportional
    {G Θ X : Type*} [Group G] [MulAction G X]
    {p : Θ → X → ℝ}
    (hinv : ∀ θ (g : G) (x : X), p θ (g • x) = p θ x)
    (hsep : ∀ x x', orbitQuotientMap G X x ≠ orbitQuotientMap G X x' →
      ¬ LikelihoodProportional p x x')
    (x x' : X) :
    orbitQuotientMap G X x = orbitQuotientMap G X x' ↔ LikelihoodProportional p x x' := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := orbitQuotientMap_eq_iff.mp h
    exact likelihoodProportional_iff.mpr ⟨1, zero_lt_one, fun θ ↦ by rw [one_mul, hinv θ g x']⟩
  · intro hprop
    by_contra hne
    exact hsep x x' hne hprop

/-- Ratio form of `orbitQuotient_eq_iff_likelihoodProportional` for strictly positive densities:
two points lie in the same orbit if and only if the likelihood ratio $p_\theta(x) / p_\theta(x')$
is constant in $\theta$. -/
theorem orbitQuotient_eq_iff_likelihoodRatio_const
    {G Θ X : Type*} [Group G] [MulAction G X]
    {p : Θ → X → ℝ} (hp_pos : ∀ θ x, 0 < p θ x)
    (hinv : ∀ θ (g : G) (x : X), p θ (g • x) = p θ x)
    (hsep : ∀ x x', orbitQuotientMap G X x ≠ orbitQuotientMap G X x' →
      ¬ ∃ c : ℝ, ∀ θ, p θ x / p θ x' = c)
    (x x' : X) :
    orbitQuotientMap G X x = orbitQuotientMap G X x' ↔ ∃ c : ℝ, ∀ θ, p θ x / p θ x' = c := by
  rw [← likelihoodProportional_iff_exists_div_const hp_pos x x']
  refine orbitQuotient_eq_iff_likelihoodProportional hinv (fun y y' hne hprop ↦ ?_) x x'
  exact hsep y y' hne ((likelihoodProportional_iff_exists_div_const hp_pos y y').mp hprop)

/-- If distinct orbits are distinguished by likelihood proportionality, then the orbit quotient
factors through any statistic $U$ admitting a pointwise Fisher–Neyman factorization
$p_\theta(x) = g_\theta(U(x)) h(x)$ on the positive set $\{x \mid h(x) > 0\}$. -/
theorem exists_factor_of_pointwise_factorization
    {G Θ X Y : Type*} [Group G] [MulAction G X] [Nonempty X]
    {p : Θ → X → ℝ}
    (hsep : ∀ x x', orbitQuotientMap G X x ≠ orbitQuotientMap G X x' →
      ¬ LikelihoodProportional p x x')
    {U : X → Y} {g : Θ → Y → ℝ} {h : X → ℝ}
    (hfac : ∀ θ x, p θ x = g θ (U x) * h x) :
    ∃ φ : Y → MulAction.orbitRel.Quotient G X,
      ∀ x, 0 < h x → orbitQuotientMap G X x = φ (U x) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hEq : ∀ x x', 0 < h x → 0 < h x' → U x = U x' →
      orbitQuotientMap G X x = orbitQuotientMap G X x' := by
    intro x x' hx hx' hUx
    by_contra hne
    refine hsep x x' hne (likelihoodProportional_iff.mpr
      ⟨h x / h x', div_pos hx hx', fun θ ↦ ?_⟩)
    rw [hfac θ x, hfac θ x', hUx]
    field_simp [hx'.ne']
  refine ⟨fun y ↦ if hy : ∃ x : X, 0 < h x ∧ U x = y
    then orbitQuotientMap G X hy.choose else orbitQuotientMap G X x₀, fun x hx ↦ ?_⟩
  dsimp only
  split_ifs with hy
  · exact hEq x hy.choose hx hy.choose_spec.1 hy.choose_spec.2.symm
  · exact absurd ⟨x, hx, rfl⟩ hy

/-- **Pointwise minimal sufficiency of the orbit quotient**: under $G$-invariance and orbit
distinguishability (with no countability or continuity assumption on $\Theta$), the orbit quotient
both factorizes the likelihood $p_\theta(x) = q_\theta(\pi(x))$ and factors through any statistic
$U$ admitting a pointwise Fisher–Neyman factorization $p_\theta(x) = g_\theta(U(x)) h(x)$ on the
set $\{x \mid h(x) > 0\}$. -/
theorem minimalSufficiency_pointwise_of_orbitQuotient
    {G Θ X Y : Type*} [Group G] [MulAction G X] [Nonempty X]
    {p : Θ → X → ℝ}
    (hinv : ∀ θ (g : G) (x : X), p θ (g • x) = p θ x)
    (hsep : ∀ x x', orbitQuotientMap G X x ≠ orbitQuotientMap G X x' →
      ¬ LikelihoodProportional p x x')
    {U : X → Y} {g : Θ → Y → ℝ} {h : X → ℝ}
    (hfac : ∀ θ x, p θ x = g θ (U x) * h x) :
    (∃ q : Θ → MulAction.orbitRel.Quotient G X → ℝ,
      ∀ θ x, p θ x = q θ (orbitQuotientMap G X x)) ∧
    (∃ φ : Y → MulAction.orbitRel.Quotient G X,
      ∀ x, 0 < h x → orbitQuotientMap G X x = φ (U x)) :=
  ⟨⟨fun θ ↦ orbitFactorDensity (p θ) (hinv θ), fun _ _ ↦ rfl⟩,
    exists_factor_of_pointwise_factorization hsep hfac⟩

/-- Everywhere-positive specialization of `minimalSufficiency_pointwise_of_orbitQuotient`: when
$h(x) > 0$ for all $x \in X$, the orbit quotient factors globally through $U$. -/
theorem minimalSufficiency_pointwise_of_orbitQuotient_pos
    {G Θ X Y : Type*} [Group G] [MulAction G X] [Nonempty X]
    {p : Θ → X → ℝ}
    (hinv : ∀ θ (g : G) (x : X), p θ (g • x) = p θ x)
    (hsep : ∀ x x', orbitQuotientMap G X x ≠ orbitQuotientMap G X x' →
      ¬ LikelihoodProportional p x x')
    {U : X → Y} {g : Θ → Y → ℝ} {h : X → ℝ} (hh_pos : ∀ x, 0 < h x)
    (hfac : ∀ θ x, p θ x = g θ (U x) * h x) :
    (∃ q : Θ → MulAction.orbitRel.Quotient G X → ℝ,
      ∀ θ x, p θ x = q θ (orbitQuotientMap G X x)) ∧
    (∃ φ : Y → MulAction.orbitRel.Quotient G X,
      ∀ x, orbitQuotientMap G X x = φ (U x)) := by
  obtain ⟨hq, φ, hφ⟩ := minimalSufficiency_pointwise_of_orbitQuotient hinv hsep hfac
  exact ⟨hq, φ, fun x ↦ hφ x (hh_pos x)⟩

end PointwiseMinimalSufficiency

/-! ### Sharp measure-theoretic minimal sufficiency theorems -/

section MeasureTheoreticMinimalSufficiency

/-- **Measure-theoretic minimal sufficiency of the orbit quotient (countable separating
subfamily)**: if the densities $p_\theta$ are $G$-invariant and some countable subfamily
$\Theta_0 \subseteq \Theta$ distinguishes distinct orbits via likelihood proportionality, then
$\pi : X \to X/G$ is a minimal sufficient statistic. -/
theorem minimalSufficiency_of_orbitQuotient_countable_subfamily
    {G Θ X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [Nonempty Θ]
    {μ : Measure X} [SigmaFinite μ]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    (hinv : ∀ θ (g : G) (x : X), p θ (g • x) = p θ x)
    {Θ₀ : Set Θ} (hΘ₀ : Θ₀.Countable)
    (hsep : ∀ x x', orbitQuotientMap G X x ≠ orbitQuotientMap G X x' →
      ¬ LikelihoodProportionalOn p Θ₀ x x') :
    IsMinimalCondExpSufficient P (orbitQuotientMap G X) :=
  isMinimalCondExpSufficient_of_countable_likelihood_ratio hp_meas hp_nonneg hP
    (sufficiency_of_orbitQuotient hp_meas hp_nonneg hP hinv) hΘ₀
    (N₀ := ∅) (fun _ ↦ measure_empty) fun x x' _ _ hprop ↦ by
      by_contra hne
      exact hsep x x' hne hprop

/-- **Measure-theoretic minimal sufficiency of the orbit quotient (countable parameter space)**:
for countable $\Theta$, $G$-invariance and orbit distinguishability imply minimal sufficiency of
$\pi : X \to X/G$. -/
theorem minimalSufficiency_of_orbitQuotient_countable
    {G Θ X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [Nonempty Θ] [Countable Θ]
    {μ : Measure X} [SigmaFinite μ]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    (hinv : ∀ θ (g : G) (x : X), p θ (g • x) = p θ x)
    (hsep : ∀ x x', orbitQuotientMap G X x ≠ orbitQuotientMap G X x' →
      ¬ LikelihoodProportional p x x') :
    IsMinimalCondExpSufficient P (orbitQuotientMap G X) :=
  isMinimalCondExpSufficient_of_likelihood_ratio_countable hp_meas hp_nonneg hP
    (sufficiency_of_orbitQuotient hp_meas hp_nonneg hP hinv)
    (N₀ := ∅) (fun _ ↦ measure_empty) fun x x' _ _ hprop ↦ by
      by_contra hne
      exact hsep x x' hne hprop

/-- **Measure-theoretic minimal sufficiency of the orbit quotient (separable parameter space with
continuous densities)**: if $\Theta$ is separable and $\theta \mapsto p_\theta(x)$ is continuous
for every $x$, then $G$-invariance and orbit distinguishability imply minimal sufficiency of
$\pi : X \to X/G$. -/
theorem minimalSufficiency_of_orbitQuotient_separable
    {G Θ X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    [Nonempty Θ] [TopologicalSpace Θ] [TopologicalSpace.SeparableSpace Θ]
    {μ : Measure X} [SigmaFinite μ]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hp_cont : ∀ x, Continuous fun θ ↦ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    (hinv : ∀ θ (g : G) (x : X), p θ (g • x) = p θ x)
    (hsep : ∀ x x', orbitQuotientMap G X x ≠ orbitQuotientMap G X x' →
      ¬ LikelihoodProportional p x x') :
    IsMinimalCondExpSufficient P (orbitQuotientMap G X) :=
  isMinimalCondExpSufficient_of_likelihood_ratio_separable hp_meas hp_nonneg hp_cont hP
    (sufficiency_of_orbitQuotient hp_meas hp_nonneg hP hinv)
    (N₀ := ∅) (fun _ ↦ measure_empty) fun x x' _ _ hprop ↦ by
      by_contra hne
      exact hsep x x' hne hprop

/-- **Measure-theoretic minimal sufficiency of the orbit quotient (countable discrete sample
space)**: on a countable space dominated by counting measure, $G$-invariance and orbit
distinguishability imply minimal sufficiency of $\pi : X \to X/G$ with no countability or
continuity assumption on $\Theta$. -/
theorem minimalSufficiency_of_orbitQuotient_count
    {G Θ X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    [Nonempty Θ] [Countable X] [MeasurableSingletonClass X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = Measure.count.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    (hinv : ∀ θ (g : G) (x : X), p θ (g • x) = p θ x)
    (hsep : ∀ x x', orbitQuotientMap G X x ≠ orbitQuotientMap G X x' →
      ¬ LikelihoodProportional p x x') :
    IsMinimalCondExpSufficient P (orbitQuotientMap G X) :=
  isMinimalCondExpSufficient_of_likelihood_ratio_count hp_meas hp_nonneg hP
    (sufficiency_of_orbitQuotient hp_meas hp_nonneg hP hinv)
    (N₀ := ∅) (fun _ ↦ measure_empty) fun x x' _ _ hprop ↦ by
      by_contra hne
      exact hsep x x' hne hprop

end MeasureTheoreticMinimalSufficiency

/-! ### Counterexample to unconditional measure-theoretic minimal sufficiency -/

section Counterexample

/-- Normalized Lebesgue probability measure on the open unit disk in $\mathbb{C}$. -/
noncomputable def circleDiskProbMeasure : Measure ℂ :=
  (volume (Metric.ball (0 : ℂ) 1))⁻¹ • volume.restrict (Metric.ball (0 : ℂ) 1)

/-- Definitional equality for `circleDiskProbMeasure`. -/
theorem circleDiskProbMeasure_def :
    circleDiskProbMeasure =
      (volume (Metric.ball (0 : ℂ) 1))⁻¹ • volume.restrict (Metric.ball (0 : ℂ) 1) := by rfl

/-- Rotation-invariant strictly positive density on $\mathbb{C}$ taking value $2$ on the circle
of radius $\theta$ and $1$ elsewhere. -/
noncomputable def circleCounterexampleDensity (θ : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ = θ then 2 else 1

/-- Definitional equality for `circleCounterexampleDensity`. -/
theorem circleCounterexampleDensity_def :
    circleCounterexampleDensity = fun θ z ↦ if ‖z‖ = θ then (2 : ℝ) else 1 := by rfl

/-- Evaluation formula for `circleCounterexampleDensity`. -/
@[simp]
theorem circleCounterexampleDensity_apply (θ : ℝ) (z : ℂ) :
    circleCounterexampleDensity θ z = if ‖z‖ = θ then 2 else 1 := by rfl

private lemma volume_unitBall_ne_zero : volume (Metric.ball (0 : ℂ) 1) ≠ 0 := by
  rw [Complex.volume_ball]
  exact mul_ne_zero (by simp) (by exact_mod_cast NNReal.pi_ne_zero)

private lemma volume_unitBall_ne_top : volume (Metric.ball (0 : ℂ) 1) ≠ ∞ := by
  rw [Complex.volume_ball]
  simp

private lemma isProbabilityMeasure_circleDiskProbMeasure :
    IsProbabilityMeasure circleDiskProbMeasure := by
  constructor
  rw [circleDiskProbMeasure_def, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel volume_unitBall_ne_zero volume_unitBall_ne_top]

private lemma circleDiskProbMeasure_sphere (r : ℝ) :
    circleDiskProbMeasure (Metric.sphere (0 : ℂ) r) = 0 := by
  rw [circleDiskProbMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h0 : volume.restrict (Metric.ball (0 : ℂ) 1) (Metric.sphere (0 : ℂ) r) = 0 := by
    rw [Measure.restrict_apply Metric.isClosed_sphere.measurableSet]
    exact measure_mono_null Set.inter_subset_left (Measure.addHaar_sphere volume (0 : ℂ) r)
  simp [h0]

private lemma circle_smul_linearIsometryEquiv (g : Circle) :
    ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z : ℂ, e z = g • z := by
  refine ⟨{
    toFun := fun z ↦ (g : ℂ) * z
    map_add' := fun x y ↦ mul_add _ _ _
    map_smul' := fun r z ↦ by
      simp only [Complex.real_smul, RingHom.id_apply]
      ring
    invFun := fun z ↦ ((g⁻¹ : Circle) : ℂ) * z
    left_inv := fun z ↦ by
      dsimp only
      rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
    right_inv := fun z ↦ by
      dsimp only
      rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
    norm_map' := fun z ↦ by simp
  }, fun z ↦ rfl⟩

private lemma circleDiskProbMeasure_map_smul (g : Circle) :
    circleDiskProbMeasure.map (g • ·) = circleDiskProbMeasure := by
  obtain ⟨e, he⟩ := circle_smul_linearIsometryEquiv g
  have hfun : (fun z : ℂ ↦ g • z) = (e : ℂ → ℂ) := funext fun z ↦ (he z).symm
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hball : e ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [Metric.mem_ball, dist_zero_right]
  rw [circleDiskProbMeasure_def, hfun,
    Measure.map_smul _ e.continuous.measurable.aemeasurable]
  congr 1
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs,
    Measure.restrict_apply (e.continuous.measurable hs),
    Measure.restrict_apply hs,
    ← hmp.measure_preimage (hs.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet,
    Set.preimage_inter, hball]

private lemma circleOrbit_eq_iff_norm_eq (z w : ℂ) :
    orbitQuotientMap Circle ℂ z = orbitQuotientMap Circle ℂ w ↔ ‖z‖ = ‖w‖ := by
  rw [orbitQuotientMap_eq_iff]
  constructor
  · rintro ⟨g, rfl⟩
    change ‖(g : ℂ) * w‖ = ‖w‖
    simp
  · intro hnorm
    by_cases hw : w = 0
    · subst hw
      have hz : z = 0 := norm_eq_zero.mp (by simpa using hnorm)
      subst hz
      exact ⟨1, by simp⟩
    · have hmem : z / w ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hw)]
      refine ⟨⟨z / w, hmem⟩, ?_⟩
      change (z / w) * w = z
      exact div_mul_cancel₀ z hw

private lemma circleCounterexampleDensity_measurable (θ : ℝ) :
    Measurable (circleCounterexampleDensity θ) := by
  have hset : MeasurableSet {z : ℂ | ‖z‖ = θ} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  simpa [circleCounterexampleDensity_def] using
    measurable_const.ite hset measurable_const

private lemma circleCounterexampleDensity_withDensity (θ : ℝ) :
    circleDiskProbMeasure.withDensity
        (fun z ↦ ENNReal.ofReal (circleCounterexampleDensity θ z)) =
      circleDiskProbMeasure := by
  have hae : (fun z ↦ ENNReal.ofReal (circleCounterexampleDensity θ z)) =ᵐ[circleDiskProbMeasure]
      (1 : ℂ → ℝ≥0∞) := by
    have hnull : circleDiskProbMeasure {z : ℂ | ‖z‖ = θ} = 0 := by
      simpa [Metric.sphere, dist_zero_right] using circleDiskProbMeasure_sphere θ
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    have hne : ‖z‖ ≠ θ := hz
    simp [hne]
  rw [withDensity_congr_ae hae, withDensity_one]

/-- **Counterexample to unconditional measure-theoretic minimal sufficiency of the orbit
quotient**: for the compact Lie group `Circle` acting continuously and measurably by rotation
on `ℂ` with the rotation-invariant Borel probability measure `circleDiskProbMeasure` and
strictly positive `Circle`-invariant measurable densities `circleCounterexampleDensity θ` over
`Θ = ℝ`, distinct orbits are strictly separated by likelihood ratios (and by
`LikelihoodProportional`), yet `P θ = circleDiskProbMeasure` for all `θ`, so the constant
statistic `fun _ : ℂ ↦ ()` is sufficient and `orbitQuotientMap Circle ℂ` is neither a minimal
sufficient statistic nor generates a minimal sufficient $\sigma$-algebra. -/
theorem orbitQuotient_not_minimalSufficient_counterexample :
    let _ : MeasurableSpace Circle := borel Circle
    let P : ℝ → Measure ℂ := fun θ ↦
      circleDiskProbMeasure.withDensity
        (fun z ↦ ENNReal.ofReal (circleCounterexampleDensity θ z))
    CompactSpace Circle ∧
    IsTopologicalGroup Circle ∧
    Nontrivial Circle ∧
    ContinuousSMul Circle ℂ ∧
    Measurable (fun p : Circle × ℂ ↦ p.1 • p.2) ∧
    IsProbabilityMeasure circleDiskProbMeasure ∧
    (∀ g : Circle, circleDiskProbMeasure.map (g • ·) = circleDiskProbMeasure) ∧
    (∀ θ : ℝ, Measurable (circleCounterexampleDensity θ)) ∧
    (∀ θ : ℝ, ∀ z : ℂ, 0 < circleCounterexampleDensity θ z) ∧
    (∀ θ : ℝ, ∀ g : Circle, ∀ z : ℂ,
      circleCounterexampleDensity θ (g • z) = circleCounterexampleDensity θ z) ∧
    (∀ θ : ℝ, P θ = circleDiskProbMeasure) ∧
    (∀ z w : ℂ, orbitQuotientMap Circle ℂ z ≠ orbitQuotientMap Circle ℂ w →
      (¬ ∃ c : ℝ, ∀ θ : ℝ,
        circleCounterexampleDensity θ z / circleCounterexampleDensity θ w = c) ∧
      ¬ LikelihoodProportional circleCounterexampleDensity z w) ∧
    IsCondExpSufficient P (fun _ : ℂ ↦ ()) ∧
    ¬ IsMinimalCondExpSufficient P (orbitQuotientMap Circle ℂ) ∧
    ¬ IsMinimalSufficientSigma P
        (MeasurableSpace.comap (orbitQuotientMap Circle ℂ) inferInstance) := by
  intro _ P
  have : BorelSpace Circle := ⟨rfl⟩
  have hprob : IsProbabilityMeasure circleDiskProbMeasure :=
    isProbabilityMeasure_circleDiskProbMeasure
  have hP_eq : ∀ θ : ℝ, P θ = circleDiskProbMeasure := circleCounterexampleDensity_withDensity
  have hP_prob : ∀ θ : ℝ, IsProbabilityMeasure (P θ) := fun θ ↦ by
    rw [hP_eq θ]; exact hprob
  have hpos : ∀ θ : ℝ, ∀ z : ℂ, 0 < circleCounterexampleDensity θ z := fun θ z ↦ by
    simp only [circleCounterexampleDensity_apply]
    split_ifs <;> norm_num
  have hsep : ∀ z w : ℂ, orbitQuotientMap Circle ℂ z ≠ orbitQuotientMap Circle ℂ w →
      (¬ ∃ c : ℝ, ∀ θ : ℝ,
        circleCounterexampleDensity θ z / circleCounterexampleDensity θ w = c) ∧
      ¬ LikelihoodProportional circleCounterexampleDensity z w := by
    intro z w hne
    have hnorm_ne : ‖z‖ ≠ ‖w‖ := fun heq ↦ hne ((circleOrbit_eq_iff_norm_eq z w).mpr heq)
    have hnot_div : ¬ ∃ c : ℝ, ∀ θ : ℝ,
        circleCounterexampleDensity θ z / circleCounterexampleDensity θ w = c := by
      rintro ⟨c, hc⟩
      have h1 := hc ‖z‖
      have h2 := hc ‖w‖
      simp only [circleCounterexampleDensity_apply, ↓reduceIte, hnorm_ne, hnorm_ne.symm] at h1 h2
      linarith
    exact ⟨hnot_div, fun hprop ↦
      hnot_div ((likelihoodProportional_iff_exists_div_const hpos z w).mp hprop)⟩
  have hconst_suff : IsCondExpSufficient P (fun _ : ℂ ↦ ()) :=
    isCondExpSufficient_of_factorization (μ := circleDiskProbMeasure)
      (p := circleCounterexampleDensity) (fun _ ↦ rfl)
      measurable_const (h := fun _ ↦ (1 : ℝ)) measurable_const
      (g := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const) (fun _ _ ↦ zero_le_one)
      fun θ ↦ by
        have hnull : circleDiskProbMeasure {z : ℂ | ‖z‖ = θ} = 0 := by
          simpa [Metric.sphere, dist_zero_right] using circleDiskProbMeasure_sphere θ
        filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
        have hne : ‖z‖ ≠ θ := hz
        simp [hne]
  have hnot_minStat : ¬ IsMinimalCondExpSufficient P (orbitQuotientMap Circle ℂ) := by
    intro hmin
    obtain ⟨N, hN, φ, hφ⟩ := hmin.exists_factor hconst_suff
    have hμN : circleDiskProbMeasure N = 0 := by
      simpa [hP_eq 0] using hN 0
    have hμNc : circleDiskProbMeasure Nᶜ = 0 := by
      by_cases hne : Nᶜ.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hsub : Nᶜ ⊆ Metric.sphere (0 : ℂ) ‖z₀‖ := by
          intro z hz
          have hq : orbitQuotientMap Circle ℂ z = orbitQuotientMap Circle ℂ z₀ := by
            rw [hφ z hz, hφ z₀ hz₀]
          simpa [Metric.mem_sphere, dist_zero_right] using
            (circleOrbit_eq_iff_norm_eq z z₀).mp hq
        exact measure_mono_null hsub (circleDiskProbMeasure_sphere ‖z₀‖)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    have h1 : (1 : ℝ≥0∞) ≤ 0 := by
      calc (1 : ℝ≥0∞) = circleDiskProbMeasure Set.univ :=
            isProbabilityMeasure_circleDiskProbMeasure.measure_univ.symm
        _ = circleDiskProbMeasure (N ∪ Nᶜ) := by rw [Set.union_compl_self]
        _ ≤ circleDiskProbMeasure N + circleDiskProbMeasure Nᶜ := measure_union_le N Nᶜ
        _ = 0 := by rw [hμN, hμNc, add_zero]
    exact absurd h1 (by simp)
  have hnot_minSigma : ¬ IsMinimalSufficientSigma P
      (MeasurableSpace.comap (orbitQuotientMap Circle ℂ) inferInstance) := by
    intro hmin
    let normInv : ∀ (g : Circle) (z : ℂ), ‖g • z‖ = ‖z‖ := fun g z ↦ by
      change ‖(g : ℂ) * z‖ = ‖z‖; simp
    let qNorm : MulAction.orbitRel.Quotient Circle ℂ → ℝ :=
      orbitFactorDensity (fun z : ℂ ↦ ‖z‖) normInv
    have hqNorm_meas : Measurable qNorm :=
      measurable_orbitFactorDensity normInv continuous_norm.measurable
    let A : Set ℂ := Metric.ball (0 : ℂ) (1 / 2)
    have hA_pre : A = orbitQuotientMap Circle ℂ ⁻¹' (qNorm ⁻¹' Set.Iio (1 / 2 : ℝ)) := by
      ext z
      simp [A, Metric.mem_ball, dist_zero_right, qNorm]
    have hA_meas :
        MeasurableSet[MeasurableSpace.comap (orbitQuotientMap Circle ℂ) inferInstance] A := by
      rw [hA_pre]
      exact ⟨qNorm ⁻¹' Set.Iio (1 / 2 : ℝ), hqNorm_meas measurableSet_Iio, rfl⟩
    obtain ⟨B, hB_meas, hB_eq⟩ := hmin.exists_ae_eq hconst_suff.isSufficientSigma hA_meas
    obtain ⟨E, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB_meas
    have hdiff0 : circleDiskProbMeasure (symmDiff A ((fun _ : ℂ ↦ ()) ⁻¹' E)) = 0 := by
      simpa [hP_eq 0] using hB_eq 0
    have hball_sub : Metric.ball (0 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_ball (by norm_num)
    have hpi_ne0 : (NNReal.pi : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast NNReal.pi_ne_zero
    have hpi_neTop : (NNReal.pi : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hA_pos : 0 < circleDiskProbMeasure A := by
      rw [circleDiskProbMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hball_sub]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr volume_unitBall_ne_top) ?_
      rw [Complex.volume_ball]
      exact mul_ne_zero (by simp) hpi_ne0
    have hA_lt_one : circleDiskProbMeasure A < 1 := by
      rw [circleDiskProbMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hball_sub, Complex.volume_ball, Complex.volume_ball]
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) ^ 2 < 1 := by
        rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      calc ((ENNReal.ofReal 1 ^ 2 * (NNReal.pi : ℝ≥0∞))⁻¹ *
            (ENNReal.ofReal (1 / 2) ^ 2 * (NNReal.pi : ℝ≥0∞)))
          = ENNReal.ofReal (1 / 2) ^ 2 * ((NNReal.pi : ℝ≥0∞)⁻¹ * (NNReal.pi : ℝ≥0∞)) := by
              simp [ENNReal.ofReal_one]; ring
        _ = ENNReal.ofReal (1 / 2) ^ 2 := by
              rw [ENNReal.inv_mul_cancel hpi_ne0 hpi_neTop, mul_one]
        _ < 1 := hhalf
    by_cases hE : () ∈ E
    · have hpre : (fun _ : ℂ ↦ ()) ⁻¹' E = Set.univ := Set.ext fun _ ↦ by simp [hE]
      have hsymm : symmDiff A Set.univ = Aᶜ := by
        ext z; simp [Set.mem_symmDiff]
      rw [hpre, hsymm] at hdiff0
      have hA_eq : circleDiskProbMeasure A = 1 := by
        have hsum : circleDiskProbMeasure A + circleDiskProbMeasure Aᶜ = 1 := by
          rw [measure_add_measure_compl Metric.isOpen_ball.measurableSet]
          exact isProbabilityMeasure_circleDiskProbMeasure.measure_univ
        simpa [hdiff0] using hsum
      exact hA_lt_one.ne hA_eq
    · have hpre : (fun _ : ℂ ↦ ()) ⁻¹' E = ∅ := Set.ext fun _ ↦ by simp [hE]
      have hsymm : symmDiff A ∅ = A := by
        ext z; simp [Set.mem_symmDiff]
      rw [hpre, hsymm] at hdiff0
      exact hA_pos.ne' hdiff0
  have hnt : Nontrivial Circle := ⟨⟨1, -1, fun h ↦ by
    have hval := congrArg (fun z : Circle ↦ (z : ℂ)) h
    norm_num at hval⟩⟩
  refine ⟨inferInstance, inferInstance, hnt, inferInstance,
    continuous_smul.measurable, hprob, circleDiskProbMeasure_map_smul,
    circleCounterexampleDensity_measurable, hpos,
    fun θ g z ↦ by
      simp only [circleCounterexampleDensity_apply]
      have hn : ‖g • z‖ = ‖z‖ := by change ‖(g : ℂ) * z‖ = ‖z‖; simp
      rw [hn],
    hP_eq, hsep, hconst_suff, hnot_minStat, hnot_minSigma⟩

end Counterexample

/-! ### Positive non-vacuous intended-domain witness -/

section PositiveWitness

/-- Left coordinate-permutation action of `Equiv.Perm (Fin 2)` on `Fin 2 → Bool`, modelling two
exchangeable Bernoulli trials. -/
@[instance_reducible]
def permBoolAction : MulAction (Equiv.Perm (Fin 2)) (Fin 2 → Bool) where
  smul σ x := fun i ↦ x (σ⁻¹ i)
  one_smul x := by ext i; rfl
  mul_smul σ τ x := by ext i; rfl

/-- Evaluation formula for `permBoolAction`. -/
@[simp]
theorem permBoolAction_smul_apply (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → Bool) (i : Fin 2) :
    permBoolAction.smul σ x i = x (σ⁻¹ i) := by rfl

/-- Joint probability mass function of two i.i.d. Bernoulli($\theta$) trials. -/
def bernoulliTwoDensity (θ : Set.Ioo (0 : ℝ) 1) (x : Fin 2 → Bool) : ℝ :=
  (if x 0 then (θ : ℝ) else 1 - θ) * (if x 1 then (θ : ℝ) else 1 - θ)

/-- Definitional equality for `bernoulliTwoDensity`. -/
theorem bernoulliTwoDensity_def :
    bernoulliTwoDensity = fun (θ : Set.Ioo (0 : ℝ) 1) (x : Fin 2 → Bool) ↦
      (if x 0 then (θ : ℝ) else 1 - θ) * (if x 1 then (θ : ℝ) else 1 - θ) := by rfl

/-- Evaluation formula for `bernoulliTwoDensity`. -/
@[simp]
theorem bernoulliTwoDensity_apply (θ : Set.Ioo (0 : ℝ) 1) (x : Fin 2 → Bool) :
    bernoulliTwoDensity θ x =
      (if x 0 then (θ : ℝ) else 1 - θ) * (if x 1 then (θ : ℝ) else 1 - θ) := by rfl

private def bernoulliTwoCount (x : Fin 2 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 1 else 0)

private lemma bernoulliTwoDensity_nonneg (θ : Set.Ioo (0 : ℝ) 1) (x : Fin 2 → Bool) :
    0 ≤ bernoulliTwoDensity θ x := by
  simp only [bernoulliTwoDensity_apply]
  have h0 : 0 ≤ (θ : ℝ) := θ.2.1.le
  have h1 : 0 ≤ 1 - (θ : ℝ) := sub_nonneg.mpr θ.2.2.le
  cases x 0 <;> cases x 1 <;> positivity

private lemma bernoulliTwoDensity_inv (θ : Set.Ioo (0 : ℝ) 1) (σ : Equiv.Perm (Fin 2))
    (x : Fin 2 → Bool) :
    bernoulliTwoDensity θ (permBoolAction.smul σ x) = bernoulliTwoDensity θ x := by
  simp only [bernoulliTwoDensity_apply, permBoolAction_smul_apply]
  have hne : σ⁻¹ 0 ≠ σ⁻¹ 1 := fun h ↦ absurd (σ⁻¹.injective h) (by decide)
  have h0 : σ⁻¹ 0 = 0 ∨ σ⁻¹ 0 = 1 := by omega
  have h1 : σ⁻¹ 1 = 0 ∨ σ⁻¹ 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1]
  · rw [h0, h1, mul_comm]
  · exact absurd (h0.trans h1.symm) hne

private lemma bernoulliTwoCount_eq_iff_orbit (x y : Fin 2 → Bool) :
    @orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool) _ permBoolAction x =
      @orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool) _ permBoolAction y ↔
      bernoulliTwoCount x = bernoulliTwoCount y := by
  let _ := permBoolAction
  rw [orbitQuotientMap_eq_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    dsimp only [bernoulliTwoCount]
    change (if permBoolAction.smul σ y 0 then 1 else 0) +
      (if permBoolAction.smul σ y 1 then 1 else 0) =
      (if y 0 then 1 else 0) + (if y 1 then 1 else 0)
    simp only [permBoolAction_smul_apply]
    have hne : σ⁻¹ 0 ≠ σ⁻¹ 1 := fun h ↦ absurd (σ⁻¹.injective h) (by decide)
    have h0 : σ⁻¹ 0 = 0 ∨ σ⁻¹ 0 = 1 := by omega
    have h1 : σ⁻¹ 1 = 0 ∨ σ⁻¹ 1 = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
    · exact absurd (h0.trans h1.symm) hne
  · intro hsum
    have hx01 : ∀ b0 b1 c0 c1 : Bool,
        x 0 = b0 → x 1 = b1 → y 0 = c0 → y 1 = c1 →
        (if b0 then 1 else 0) + (if b1 then 1 else 0) =
          (if c0 then 1 else 0) + (if c1 then 1 else 0) →
        ∃ σ : Equiv.Perm (Fin 2), permBoolAction.smul σ y = x := by
      intro b0 b1 c0 c1 hx0 hx1 hy0 hy1 heq
      cases b0 <;> cases b1 <;> cases c0 <;> cases c1
      · exact ⟨1, by ext i; fin_cases i <;> simp [hx0, hx1, hy0, hy1]⟩
      · simp at heq
      · simp at heq
      · simp at heq
      · simp at heq
      · exact ⟨1, by ext i; fin_cases i <;> simp [hx0, hx1, hy0, hy1]⟩
      · refine ⟨Equiv.swap (0 : Fin 2) 1, by ext i; fin_cases i <;> simp [hx0, hx1, hy0, hy1]⟩
      · simp at heq
      · simp at heq
      · refine ⟨Equiv.swap (0 : Fin 2) 1, by ext i; fin_cases i <;> simp [hx0, hx1, hy0, hy1]⟩
      · exact ⟨1, by ext i; fin_cases i <;> simp [hx0, hx1, hy0, hy1]⟩
      · simp at heq
      · simp at heq
      · simp at heq
      · simp at heq
      · exact ⟨1, by ext i; fin_cases i <;> simp [hx0, hx1, hy0, hy1]⟩
    exact hx01 (x 0) (x 1) (y 0) (y 1) rfl rfl rfl rfl hsum

private lemma isProbabilityMeasure_bernoulliTwo (θ : Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure
      (Measure.count.withDensity fun x : Fin 2 → Bool ↦
        ENNReal.ofReal (bernoulliTwoDensity θ x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  have hsum : (∑' x : Fin 2 → Bool, ENNReal.ofReal (bernoulliTwoDensity θ x)) =
      ∑ x : Fin 2 → Bool, ENNReal.ofReal (bernoulliTwoDensity θ x) := tsum_fintype _
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ bernoulliTwoDensity_nonneg θ x]
  have hreal : ∑ x : Fin 2 → Bool, bernoulliTwoDensity θ x = 1 := by
    have hprod : ∑ x : Fin 2 → Bool, bernoulliTwoDensity θ x =
        ∏ _i : Fin 2, ∑ b : Bool, (if b then (θ : ℝ) else 1 - θ) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.prod_univ_two, bernoulliTwoDensity_apply]
    rw [hprod]
    simp
  rw [hreal, ENNReal.ofReal_one]

/-- **Positive non-vacuous witness on two exchangeable Bernoulli trials**: under the nontrivial
coordinate-permutation action `permBoolAction` of `Equiv.Perm (Fin 2)` on `Fin 2 → Bool`, all
hypotheses of `sufficiency_of_orbitQuotient`, `minimalSufficiency_of_orbitQuotient_separable`, and
`minimalSufficiency_of_orbitQuotient_count` hold jointly on `Θ = Set.Ioo (0 : ℝ) 1`, yielding both
sufficiency and minimal sufficiency of the orbit quotient (which collapses `(true, false)` and
`(false, true)` while separating the three orbits of sums `0, 1, 2`). -/
theorem orbitQuotient_witness_bool :
    let _ := permBoolAction
    let P : Set.Ioo (0 : ℝ) 1 → Measure (Fin 2 → Bool) := fun θ ↦
      Measure.count.withDensity fun x ↦ ENNReal.ofReal (bernoulliTwoDensity θ x)
    (∃ (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → Bool), σ • x ≠ x) ∧
    (∃ x y : Fin 2 → Bool, x ≠ y ∧
      orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool) x =
        orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool) y) ∧
    (∃ x y : Fin 2 → Bool,
      orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool) x ≠
        orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool) y) ∧
    IsCondExpSufficient P (orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool)) ∧
    IsMinimalCondExpSufficient P (orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool)) := by
  intro _ P
  have : ∀ θ, IsProbabilityMeasure (P θ) := isProbabilityMeasure_bernoulliTwo
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hp_meas : ∀ θ, Measurable (bernoulliTwoDensity θ) := fun _ ↦ measurable_of_countable _
  have hp_cont : ∀ x : Fin 2 → Bool, Continuous fun θ : Set.Ioo (0 : ℝ) 1 ↦
      bernoulliTwoDensity θ x := fun x ↦ by
    simp only [bernoulliTwoDensity_apply]
    cases x 0 <;> cases x 1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hsep : ∀ x y : Fin 2 → Bool,
      orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool) x ≠
        orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool) y →
      ¬ LikelihoodProportional bernoulliTwoDensity x y := by
    intro x y hne hprop
    have hsum_ne : bernoulliTwoCount x ≠ bernoulliTwoCount y := fun heq ↦
      hne ((bernoulliTwoCount_eq_iff_orbit x y).mpr heq)
    obtain ⟨c, _, hc⟩ := likelihoodProportional_iff.mp hprop
    have h1 := hc ⟨1 / 2, by norm_num, by norm_num⟩
    have h2 := hc ⟨1 / 4, by norm_num, by norm_num⟩
    simp only [bernoulliTwoDensity_apply] at h1 h2
    dsimp only [bernoulliTwoCount] at hsum_ne
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp [hx0, hx1, hy0, hy1] at hsum_ne h1 h2 <;> linarith
  have hsuff : IsCondExpSufficient P
      (orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool)) :=
    sufficiency_of_orbitQuotient hp_meas bernoulliTwoDensity_nonneg (fun _ ↦ rfl)
      bernoulliTwoDensity_inv
  have hmin : IsMinimalCondExpSufficient P
      (orbitQuotientMap (Equiv.Perm (Fin 2)) (Fin 2 → Bool)) :=
    minimalSufficiency_of_orbitQuotient_separable hp_meas bernoulliTwoDensity_nonneg hp_cont
      (fun _ ↦ rfl) bernoulliTwoDensity_inv hsep
  refine ⟨⟨Equiv.swap 0 1, fun i ↦ i = 0, ?_⟩,
    ⟨fun i ↦ i = 0, fun i ↦ i = 1, ?_, ?_⟩,
    ⟨fun _ ↦ false, fun _ ↦ true, ?_⟩, hsuff, hmin⟩
  · intro h
    have h0 := congrFun h 0
    change permBoolAction.smul (Equiv.swap 0 1) (fun i ↦ decide (i = 0)) 0 =
      decide ((0 : Fin 2) = 0) at h0
    simp at h0
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · exact (bernoulliTwoCount_eq_iff_orbit _ _).mpr (by decide)
  · intro heq
    exact absurd ((bernoulliTwoCount_eq_iff_orbit _ _).mp heq) (by decide)

end PositiveWitness

end

end Papers.arxiv_2606_07346
