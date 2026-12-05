module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Martin, "Dynamics of self-maps in
   their primal topologies", arXiv:2601.15264, https://arxiv.org/abs/2601.15264. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Compactness.Compact

/-!
# Dynamical Preliminaries

This module formalizes Section 2 (`sec-prel`, lines 80–143) of José C. Martín,
*"Dynamics of self-maps in their primal topologies"* (`arXiv:2601.15264`), together with
bridges to Mathlib and `PaperLib` dynamical predicates and Lean counterexamples/repairs for
two over-general statements in the preliminary section.

## Main declarations

- **Orbits, periodicity, and preperiodicity**: `orbit`,
  `ncard_orbit_eq_minimalPeriod_of_mem_periodicPts`, `finite_orbit_of_mem_periodicPts`,
  `minimalPeriod_eq_one_iff_isFixedPt`, `orbit_eq_singleton_of_isFixedPt`,
  `IsEventuallyFixedPt`, `eventuallyFixed_subset_singlePreperiodicSet`, and the bridge to
  `Dynamics.singlePreperiodicSet` via
  `Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts`.
- **Preorbits**: `PreorbitDomain`, `Preorbit`, `Preorbit.IsInfinite`, `Preorbit.IsComplete`,
  `Preorbit.range`, `Preorbit.infiniteOfSeq`, `Preorbit.applyNat`, `Preorbit.IsRestriction`,
  `Preorbit.IsStrictRestriction`, `Preorbit.isComplete_iff_not_exists_strictRestriction`, and
  `Preorbit.exists_complete_extension`.
- **Syndetic sets and almost periodicity**: `isAddSyndeticSet_nat_iff_Icc`,
  `isAddSyndeticSet_int_iff_Icc`, `isUniformlyRecurrentPt_iff_Icc`,
  `isUniformlyRecurrentPt_iff_iUnion_preimage`, and
  `erratum_almostPeriodic_iInter_counterexample`.
- **Transitivity, topological ergodicity, and mixing**: `IsQuasiPeriodicPt`,
  `IsMartinsTransitivePt`, `IsMartinsTransitive`, `IsMartinsTransitivePt.dense_orbit`,
  `IsTopologicallyErgodic`, `IsMartinsTransitive.isTopologicallyErgodic`, `IsWeaklyMixing`,
  `hittingTimes_prodMap`, `isWeaklyMixing_iff`, `IsStronglyMixing`,
  `IsStronglyMixing.isWeaklyMixing`, and `IsWeaklyMixing.isTopologicallyErgodic`.
- **Wandering points, limit sets, and recurrence**: `IsWanderingPt`, `IsNonwanderingPt`,
  `nonwanderingSet`, `IsNonwanderingPt.to_dynamics`, `omegaSet`, `omegaSet_eq_omegaLimit`,
  `isRecurrentPt_iff_mem_omegaSet`, `isRecurrentPt_iff_infinite_returnTimes`,
  `mem_omegaSet_of_tendsto_subseq`, `mem_omegaSet_iff_exists_tendsto_subseq`,
  `mem_omegaSet_iff_exists_strictMono_tendsto`, and
  `erratum_omegaSet_sequential_counterexample`.
- **Quasi-uniform stability, sensitivity, chaos, and proximal pairs**: `orbitStaySet`,
  `IsLyapunovStablePt`, `IsLyapunovStable`, `IsSensitiveToInitialConditions`, `IsAYChaotic`,
  `IsDChaotic`, `IsLyapunovStablePt.not_isSensitiveToInitialConditions`,
  `IsLyapunovStable.not_isSensitiveToInitialConditions`, `IsLyapunovStable.not_isAYChaotic`,
  `IsDChaotic.isAYChaotic`, `asymptoticSet`, `mem_asymptoticSet_iff_finite_compl_hittingTimes`,
  `proximalSet`, `syProximalSet`, `asymptoticSet_subset_syProximalSet`, and
  `syProximalSet_subset_proximalSet`.

## Source correspondence

- Line 84: `orbit`, `ncard_orbit_eq_minimalPeriod_of_mem_periodicPts`, `IsEventuallyFixedPt`,
  `Dynamics.singlePreperiodicSet`, `Function.periodicPts`, `Function.IsFixedPt`.
- Line 86: `PreorbitDomain`, `Preorbit`, `Preorbit.IsInfinite`, `Preorbit.IsComplete`,
  `Preorbit.IsRestriction`, `Preorbit.IsStrictRestriction`,
  `Preorbit.isComplete_iff_not_exists_strictRestriction`, `Preorbit.exists_complete_extension`.
- Lines 88–92: `Dynamics.hittingTimes`, `Dynamics.returnTimes`.
- Lines 94–96: `isAddSyndeticSet_nat_iff_Icc`, `isAddSyndeticSet_int_iff_Icc`,
  `Dynamics.IsUniformlyRecurrentPt`, `isUniformlyRecurrentPt_iff_Icc`,
  `isUniformlyRecurrentPt_iff_iUnion_preimage`, `erratum_almostPeriodic_iInter_counterexample`.
- Lines 98–107: `IsQuasiPeriodicPt`, `IsMartinsTransitivePt`, `IsMartinsTransitive`,
  `IsTopologicallyErgodic`, `IsWeaklyMixing`, `IsStronglyMixing`, and implications.
- Line 109: `Set.MapsTo`, `Dynamics.IsMinimalSubset`.
- Lines 111–123: `IsWanderingPt`, `IsNonwanderingPt`, `nonwanderingSet`, `omegaSet`,
  `isRecurrentPt_iff_mem_omegaSet`, `isRecurrentPt_iff_infinite_returnTimes`,
  `mem_omegaSet_of_tendsto_subseq`, `mem_omegaSet_iff_exists_tendsto_subseq`,
  `erratum_omegaSet_sequential_counterexample`.
- Lines 125–142: `orbitStaySet`, `IsLyapunovStablePt`, `IsLyapunovStable`,
  `IsSensitiveToInitialConditions`, `IsAYChaotic`, `IsDChaotic`, `asymptoticSet`, `proximalSet`,
  `syProximalSet`, and the asymptotic-to-proximal inclusions.

## Formalization Notes

1. **Line 96 (almost periodicity)**: The source states that $x$ is almost periodic if and only
   if for every neighborhood $U$ of $x$ there exists $m \in \mathbb{N}$ such that
   $\mathcal{O}(x) \subseteq \bigcap_{0 \le i \le m} f^{-i}(U)$, replacing $\bigcup$ with
   $\bigcap$. On $\mathrm{ZMod}\,2$ with $f(z) = z + 1$, $x = 0$ is uniformly recurrent and
   $U = \{0\}$ is a neighborhood of $0$, yet the intersection inclusion fails for every $m$
   (`erratum_almostPeriodic_iInter_counterexample`). The sharp equivalence replaces $\bigcap$ by
   $\bigcup$ (`isUniformlyRecurrentPt_iff_iUnion_preimage`).
2. **Lines 117–121 (sequential characterization of $\omega(x)$)**: The source states without
   countability hypotheses that $y \in \omega(x)$ if and only if some sequence $n_k \to \infty$
   satisfies $f^{n_k}(x) \to y$. While sufficiency holds in general
   (`mem_omegaSet_of_tendsto_subseq`), necessity requires first-countability
   (`mem_omegaSet_iff_exists_tendsto_subseq`), failing on the compact Hausdorff space
   $\mathrm{Set}\,\mathbb{N} \to \mathrm{Bool}$ (`erratum_omegaSet_sequential_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2601_15264

open Set Function Filter
open scoped Topology

section OrbitsAndPeriodicity

variable {X : Type*}

/-- The forward orbit $\mathcal{O}_f(x) = \{f^{[k]}(x) \mid k \in \mathbb{N}\}$ of $x \in X$
under $f : X \to X$. -/
def orbit (f : X → X) (x : X) : Set X := Set.range fun k : ℕ ↦ f^[k] x

lemma orbit_def (f : X → X) (x : X) : orbit f x = Set.range fun k : ℕ ↦ f^[k] x := rfl

@[simp, grind =]
lemma mem_orbit_iff {f : X → X} {x y : X} : y ∈ orbit f x ↔ ∃ k : ℕ, f^[k] x = y := Iff.rfl

/-- Every point belongs to its own forward orbit. -/
theorem mem_orbit_self (f : X → X) (x : X) : x ∈ orbit f x := ⟨0, rfl⟩

/-- Every forward iterate $f^{[k]}(x)$ belongs to $\mathcal{O}_f(x)$. -/
theorem iterate_mem_orbit (f : X → X) (x : X) (k : ℕ) : f^[k] x ∈ orbit f x := ⟨k, rfl⟩

/-- The forward orbit $\mathcal{O}_f(x)$ is $f$-invariant. -/
theorem orbit_mapsTo (f : X → X) (x : X) : Set.MapsTo f (orbit f x) (orbit f x) := by
  rintro _ ⟨k, rfl⟩; exact ⟨k + 1, Function.iterate_succ_apply' f k x⟩

/-- For a periodic point $x$ of minimal period $p$, $\mathcal{O}_f(x)$ is the range of
$k \mapsto f^{[k]}(x)$ on $\mathrm{Fin}\,p$. -/
theorem orbit_eq_range_fin_minimalPeriod {f : X → X} {x : X}
    (hx : x ∈ Function.periodicPts f) :
    orbit f x = Set.range fun k : Fin (Function.minimalPeriod f x) ↦ f^[k.1] x := by
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hx
  ext y
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k % Function.minimalPeriod f x, Nat.mod_lt k hpos⟩, ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩⟩
  simpa only [Function.iterate_mod_minimalPeriod_eq] using hk

/-- The forward orbit of any periodic point is finite. -/
theorem finite_orbit_of_mem_periodicPts {f : X → X} {x : X}
    (hx : x ∈ Function.periodicPts f) : (orbit f x).Finite := by
  rw [orbit_eq_range_fin_minimalPeriod hx]; exact Set.finite_range _

/-- For a periodic point $x$, $|\mathcal{O}_f(x)| = \mathrm{minimalPeriod}\,f\,x$. -/
theorem ncard_orbit_eq_minimalPeriod_of_mem_periodicPts {f : X → X} {x : X}
    (hx : x ∈ Function.periodicPts f) :
    (orbit f x).ncard = Function.minimalPeriod f x := by
  rw [orbit_eq_range_fin_minimalPeriod hx]
  have hinj : Function.Injective fun k : Fin (Function.minimalPeriod f x) ↦ f^[k.1] x :=
    fun a b hab ↦ Fin.ext <| Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- A point is fixed by $f$ if and only if its minimal period under $f$ equals $1$. -/
theorem minimalPeriod_eq_one_iff_isFixedPt {f : X → X} {x : X} :
    Function.minimalPeriod f x = 1 ↔ Function.IsFixedPt f x :=
  Function.minimalPeriod_eq_one_iff_isFixedPt

/-- A point is fixed by $f$ if and only if it is periodic with orbit cardinality $1$. -/
theorem ncard_orbit_eq_one_iff_isFixedPt {f : X → X} {x : X} :
    (x ∈ Function.periodicPts f ∧ (orbit f x).ncard = 1) ↔ Function.IsFixedPt f x := by
  refine ⟨fun ⟨hx, hcard⟩ ↦ ?_, fun hfix ↦ ?_⟩
  · rw [ncard_orbit_eq_minimalPeriod_of_mem_periodicPts hx] at hcard
    exact minimalPeriod_eq_one_iff_isFixedPt.mp hcard
  · have hx : x ∈ Function.periodicPts f := ⟨1, Nat.zero_lt_one, hfix⟩
    rw [ncard_orbit_eq_minimalPeriod_of_mem_periodicPts hx,
      minimalPeriod_eq_one_iff_isFixedPt.mpr hfix]
    exact ⟨hx, rfl⟩

/-- The forward orbit of a fixed point $x$ is $\{x\}$. -/
theorem orbit_eq_singleton_of_isFixedPt {f : X → X} {x : X} (hx : Function.IsFixedPt f x) :
    orbit f x = {x} := by
  ext y
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (hx.iterate k).eq, fun hy ↦ ⟨0, hy.symm⟩⟩

/-- A point $x$ is fixed by $f$ if and only if $\mathcal{O}_f(x) = \{x\}$. -/
theorem orbit_eq_singleton_iff_isFixedPt {f : X → X} {x : X} :
    orbit f x = {x} ↔ Function.IsFixedPt f x := by
  refine ⟨fun h ↦ ?_, orbit_eq_singleton_of_isFixedPt⟩
  have h1 : f x ∈ orbit f x := ⟨1, rfl⟩
  rwa [h, Set.mem_singleton_iff] at h1

/-- A point $x \in X$ is eventually fixed under $f : X \to X$ if $f^{[k]}(x)$ is a fixed point
for some $k \in \mathbb{N}$. -/
def IsEventuallyFixedPt (f : X → X) (x : X) : Prop :=
  ∃ k : ℕ, Function.IsFixedPt f (f^[k] x)

lemma isEventuallyFixedPt_def (f : X → X) (x : X) :
    IsEventuallyFixedPt f x = ∃ k : ℕ, Function.IsFixedPt f (f^[k] x) := rfl

@[simp, grind =]
lemma isEventuallyFixedPt_iff {f : X → X} {x : X} :
    IsEventuallyFixedPt f x ↔ ∃ k : ℕ, Function.IsFixedPt f (f^[k] x) := Iff.rfl

/-- Every fixed point of $f$ is eventually fixed. -/
theorem IsFixedPt.isEventuallyFixedPt {f : X → X} {x : X} (hx : Function.IsFixedPt f x) :
    IsEventuallyFixedPt f x := ⟨0, hx⟩

/-- Every eventually fixed point belongs to `Dynamics.singlePreperiodicSet` $f$ (the
eventually periodic points, characterized by
`Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts`). -/
theorem IsEventuallyFixedPt.mem_singlePreperiodicSet {f : X → X} {x : X}
    (hx : IsEventuallyFixedPt f x) : x ∈ Dynamics.singlePreperiodicSet f := by
  rcases hx with ⟨k, hk⟩
  rw [Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts]
  exact ⟨k, 1, Nat.zero_lt_one, hk⟩

/-- The set of eventually fixed points is contained in `Dynamics.singlePreperiodicSet` $f$. -/
theorem eventuallyFixed_subset_singlePreperiodicSet (f : X → X) :
    {x : X | IsEventuallyFixedPt f x} ⊆ Dynamics.singlePreperiodicSet f :=
  fun _ hx ↦ hx.mem_singlePreperiodicSet

end OrbitsAndPeriodicity

section Preorbits

variable {X : Type*}

/-- The domain shape of a preorbit: either all of $\mathbb{N}$ (`PreorbitDomain.inf`) or an
initial segment $\mathbb{N}_m = \{0, \dots, m\}$ with $m > 0$ (`PreorbitDomain.fin`). -/
inductive PreorbitDomain : Type
  | inf
  | fin (m : ℕ) (hm : 0 < m)

/-- Membership predicate on `PreorbitDomain` viewed as a subset of $\mathbb{N}$. -/
def PreorbitDomain.mem (k : ℕ) : PreorbitDomain → Prop
  | .inf => True
  | .fin m _ => k ≤ m

/-- The subset of $\mathbb{N}$ represented by a `PreorbitDomain`. -/
def PreorbitDomain.toSet (d : PreorbitDomain) : Set ℕ := {k : ℕ | d.mem k}

@[simp, grind =]
lemma PreorbitDomain.mem_toSet_iff {k : ℕ} {d : PreorbitDomain} :
    k ∈ d.toSet ↔ d.mem k := Iff.rfl

@[simp] lemma PreorbitDomain.toSet_inf : PreorbitDomain.inf.toSet = Set.univ := rfl

@[simp] lemma PreorbitDomain.toSet_fin (m : ℕ) (hm : 0 < m) :
    (PreorbitDomain.fin m hm).toSet = Set.Iic m := rfl

lemma PreorbitDomain.zero_mem : ∀ d : PreorbitDomain, 0 ∈ d.toSet
  | .inf => trivial
  | .fin m _ => Nat.zero_le m

lemma PreorbitDomain.mem_of_succ : ∀ {d : PreorbitDomain} {k : ℕ}, k + 1 ∈ d.toSet → k ∈ d.toSet
  | .inf, _, _ => trivial
  | .fin _ _, _, hk => Nat.le_of_succ_le hk

/-- Distinct `PreorbitDomain` values represent distinct subsets of $\mathbb{N}$. -/
theorem PreorbitDomain.toSet_injective : Function.Injective PreorbitDomain.toSet := by
  intro d₁ d₂ h
  cases d₁ with
  | inf =>
    cases d₂ with
    | inf => rfl
    | fin m₂ hm₂ =>
      have hmem : m₂ + 1 ∈ (PreorbitDomain.fin m₂ hm₂).toSet := h ▸ trivial
      change m₂ + 1 ≤ m₂ at hmem; omega
  | fin m₁ hm₁ =>
    cases d₂ with
    | inf =>
      have hmem : m₁ + 1 ∈ (PreorbitDomain.fin m₁ hm₁).toSet := h.symm ▸ trivial
      change m₁ + 1 ≤ m₁ at hmem; omega
    | fin m₂ hm₂ =>
      have h12 : m₁ ∈ (PreorbitDomain.fin m₂ hm₂).toSet := h ▸ Nat.le_refl m₁
      have h21 : m₂ ∈ (PreorbitDomain.fin m₁ hm₁).toSet := h.symm ▸ Nat.le_refl m₂
      change m₁ ≤ m₂ at h12; change m₂ ≤ m₁ at h21
      obtain rfl : m₁ = m₂ := le_antisymm h12 h21; rfl

/-- A preorbit of $x \in X$ under $f : X \to X$: a function on a `PreorbitDomain` starting at
$x$ with $f(\hat{x}(k + 1)) = \hat{x}(k)$. -/
structure Preorbit (f : X → X) (x : X) where
  /-- The domain shape (either $\mathbb{N}$ or an initial segment $\mathbb{N}_m$). -/
  domain : PreorbitDomain
  /-- The underlying sequence on `domain.toSet`. -/
  toFun : {k : ℕ // k ∈ domain.toSet} → X
  /-- Initial-point condition $\hat{x}(0) = x$. -/
  zero_eq : toFun ⟨0, domain.zero_mem⟩ = x
  /-- Preimage-step condition $f(\hat{x}(k + 1)) = \hat{x}(k)$ on `domain.toSet`. -/
  succ_eq : ∀ (k : ℕ) (hk : k + 1 ∈ domain.toSet),
    f (toFun ⟨k + 1, hk⟩) = toFun ⟨k, domain.mem_of_succ hk⟩

/-- Extensionality for `Preorbit` when domains agree and values agree at each index. -/
@[ext]
theorem Preorbit.ext {f : X → X} {x : X} {p q : Preorbit f x} (hdom : p.domain = q.domain)
    (hfun : ∀ (k : ℕ) (hp : k ∈ p.domain.toSet) (hq : k ∈ q.domain.toSet),
      p.toFun ⟨k, hp⟩ = q.toFun ⟨k, hq⟩) : p = q := by
  cases p with | mk dp fp _ _ => cases q with | mk dq fq _ _ =>
    dsimp at hdom hfun; subst hdom
    have hfeq : fp = fq := funext fun ⟨k, hk⟩ ↦ hfun k hk hk
    subst hfeq; rfl

/-- A preorbit `p` of $x$ is infinite if its domain is $\mathbb{N}$ (`PreorbitDomain.inf`). -/
def Preorbit.IsInfinite {f : X → X} {x : X} (p : Preorbit f x) : Prop := p.domain = .inf

lemma Preorbit.isInfinite_def {f : X → X} {x : X} (p : Preorbit f x) :
    p.IsInfinite = (p.domain = .inf) := rfl

@[simp, grind =]
lemma Preorbit.isInfinite_iff {f : X → X} {x : X} (p : Preorbit f x) :
    p.IsInfinite ↔ p.domain = .inf := Iff.rfl

/-- A preorbit `p` of $x$ is complete if it is infinite, or if its domain is $\mathbb{N}_m$ and
its terminal value $\hat{x}(m)$ has no $f$-preimage. -/
def Preorbit.IsComplete {f : X → X} {x : X} (p : Preorbit f x) : Prop :=
  p.IsInfinite ∨ ∃ (m : ℕ) (hm : 0 < m) (hmem : m ∈ p.domain.toSet),
    p.domain = .fin m hm ∧ p.toFun ⟨m, hmem⟩ ∉ Set.range f

lemma Preorbit.isComplete_def {f : X → X} {x : X} (p : Preorbit f x) :
    p.IsComplete = (p.IsInfinite ∨ ∃ (m : ℕ) (hm : 0 < m) (hmem : m ∈ p.domain.toSet),
      p.domain = .fin m hm ∧ p.toFun ⟨m, hmem⟩ ∉ Set.range f) := rfl

/-- Every infinite preorbit is complete. -/
theorem Preorbit.isComplete_of_isInfinite {f : X → X} {x : X} {p : Preorbit f x}
    (hp : p.IsInfinite) : p.IsComplete := Or.inl hp

/-- A finite preorbit on $\mathbb{N}_m$ is complete if and only if its terminal element has no
$f$-preimage. -/
theorem Preorbit.isComplete_fin_iff {f : X → X} {x : X} {m : ℕ} {hm : 0 < m}
    {fp : {k : ℕ // k ∈ (PreorbitDomain.fin m hm).toSet} → X} {hz hs} :
    (Preorbit.mk (.fin m hm) fp hz hs : Preorbit f x).IsComplete ↔
      fp ⟨m, Nat.le_refl m⟩ ∉ Set.range f := by
  refine ⟨?_, fun h ↦ Or.inr ⟨m, hm, Nat.le_refl m, rfl, h⟩⟩
  rintro (hinf | ⟨m', hm', hmem, hd, hnot⟩)
  · cases hinf
  · cases hd; exact hnot

/-- The image $\hat{x}(D_{\hat{x}})$ of a preorbit `p`. -/
def Preorbit.range {f : X → X} {x : X} (p : Preorbit f x) : Set X := Set.range p.toFun

lemma Preorbit.range_def {f : X → X} {x : X} (p : Preorbit f x) :
    p.range = Set.range p.toFun := rfl

@[simp, grind =]
lemma Preorbit.mem_range_iff {f : X → X} {x y : X} {p : Preorbit f x} :
    y ∈ p.range ↔ ∃ k : {k : ℕ // k ∈ p.domain.toSet}, p.toFun k = y := Iff.rfl

/-- Construct an infinite preorbit of $x$ from a sequence $s : \mathbb{N} \to X$ with
$s(0) = x$ and $f(s(k + 1)) = s(k)$. -/
def Preorbit.infiniteOfSeq {f : X → X} {x : X} (s : ℕ → X) (h0 : s 0 = x)
    (hsucc : ∀ k : ℕ, f (s (k + 1)) = s k) : Preorbit f x where
  domain := .inf
  toFun k := s k.1
  zero_eq := h0
  succ_eq k _ := hsucc k

/-- Evaluate an infinite preorbit at any natural number index $k \in \mathbb{N}$. -/
def Preorbit.applyNat {f : X → X} {x : X} (p : Preorbit f x) (hp : p.IsInfinite) (k : ℕ) : X :=
  p.toFun ⟨k, hp ▸ trivial⟩

@[simp] lemma Preorbit.domain_infiniteOfSeq {f : X → X} {x : X} (s : ℕ → X) (h0 : s 0 = x)
    (hsucc : ∀ k : ℕ, f (s (k + 1)) = s k) :
    (Preorbit.infiniteOfSeq s h0 hsucc).domain = .inf := rfl

lemma Preorbit.isInfinite_infiniteOfSeq {f : X → X} {x : X} (s : ℕ → X) (h0 : s 0 = x)
    (hsucc : ∀ k : ℕ, f (s (k + 1)) = s k) :
    (Preorbit.infiniteOfSeq s h0 hsucc).IsInfinite := rfl

@[simp] lemma Preorbit.isComplete_infiniteOfSeq {f : X → X} {x : X} (s : ℕ → X) (h0 : s 0 = x)
    (hsucc : ∀ k : ℕ, f (s (k + 1)) = s k) :
    (Preorbit.infiniteOfSeq s h0 hsucc).IsComplete := Or.inl rfl

@[simp] lemma Preorbit.applyNat_infiniteOfSeq {f : X → X} {x : X} (s : ℕ → X) (h0 : s 0 = x)
    (hsucc : ∀ k : ℕ, f (s (k + 1)) = s k) (k : ℕ) :
    (Preorbit.infiniteOfSeq s h0 hsucc).applyNat
      (Preorbit.isInfinite_infiniteOfSeq s h0 hsucc) k = s k := rfl

@[simp] lemma Preorbit.range_infiniteOfSeq {f : X → X} {x : X} (s : ℕ → X) (h0 : s 0 = x)
    (hsucc : ∀ k : ℕ, f (s (k + 1)) = s k) :
    (Preorbit.infiniteOfSeq s h0 hsucc).range = Set.range s := by
  ext y; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩, fun ⟨k, hk⟩ ↦ ⟨⟨k, trivial⟩, hk⟩⟩

@[simp] lemma Preorbit.applyNat_zero {f : X → X} {x : X} (p : Preorbit f x)
    (hp : p.IsInfinite) : p.applyNat hp 0 = x := by
  cases p with | mk dom fp hz hs => dsimp [Preorbit.IsInfinite] at hp; subst hp; exact hz

lemma Preorbit.applyNat_succ {f : X → X} {x : X} (p : Preorbit f x) (hp : p.IsInfinite)
    (k : ℕ) : f (p.applyNat hp (k + 1)) = p.applyNat hp k := by
  cases p with | mk dom fp hz hs => dsimp [Preorbit.IsInfinite] at hp; subst hp; exact hs k trivial

lemma Preorbit.applyNat_mem_range {f : X → X} {x : X} (p : Preorbit f x)
    (hp : p.IsInfinite) (k : ℕ) : p.applyNat hp k ∈ p.range :=
  ⟨⟨k, hp ▸ trivial⟩, rfl⟩

/-- The range of an infinite preorbit agrees with the range of `Preorbit.applyNat`. -/
theorem Preorbit.range_eq_range_applyNat {f : X → X} {x : X} (p : Preorbit f x)
    (hp : p.IsInfinite) : p.range = Set.range (p.applyNat hp) := by
  cases p with | mk dom fp hz hs =>
    dsimp [Preorbit.IsInfinite] at hp; subst hp
    ext y; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩, fun ⟨k, hk⟩ ↦ ⟨⟨k, trivial⟩, hk⟩⟩

/-- A preorbit `p` is a restriction of `q` when `p.domain.toSet ⊆ q.domain.toSet` and `p`
agrees with `q` on `p.domain.toSet`. -/
def Preorbit.IsRestriction {f : X → X} {x : X} (p q : Preorbit f x) : Prop :=
  p.domain.toSet ⊆ q.domain.toSet ∧
    ∀ (k : ℕ) (hp : k ∈ p.domain.toSet) (hq : k ∈ q.domain.toSet),
      p.toFun ⟨k, hp⟩ = q.toFun ⟨k, hq⟩

lemma Preorbit.isRestriction_def {f : X → X} {x : X} (p q : Preorbit f x) :
    p.IsRestriction q = (p.domain.toSet ⊆ q.domain.toSet ∧
      ∀ (k : ℕ) (hp : k ∈ p.domain.toSet) (hq : k ∈ q.domain.toSet),
        p.toFun ⟨k, hp⟩ = q.toFun ⟨k, hq⟩) := rfl

/-- Every preorbit is a restriction of itself. -/
theorem Preorbit.isRestriction_refl {f : X → X} {x : X} (p : Preorbit f x) :
    p.IsRestriction p := ⟨Subset.rfl, fun _ _ _ ↦ rfl⟩

/-- The restriction relation on preorbits is transitive. -/
theorem Preorbit.isRestriction_trans {f : X → X} {x : X} {p q r : Preorbit f x}
    (hpq : p.IsRestriction q) (hqr : q.IsRestriction r) : p.IsRestriction r :=
  ⟨hpq.1.trans hqr.1, fun k hp hr ↦
    (hpq.2 k hp (hpq.1 hp)).trans (hqr.2 k (hpq.1 hp) hr)⟩

/-- A preorbit `p` is a strict restriction of `q` when `p` is a restriction of `q` on a
strictly smaller domain. -/
def Preorbit.IsStrictRestriction {f : X → X} {x : X} (p q : Preorbit f x) : Prop :=
  p.IsRestriction q ∧ p.domain.toSet ⊂ q.domain.toSet

lemma Preorbit.isStrictRestriction_def {f : X → X} {x : X} (p q : Preorbit f x) :
    p.IsStrictRestriction q = (p.IsRestriction q ∧ p.domain.toSet ⊂ q.domain.toSet) := rfl

/-- A preorbit is a strict restriction of `q` if and only if it is a restriction on a distinct
domain. -/
theorem Preorbit.isStrictRestriction_iff {f : X → X} {x : X} (p q : Preorbit f x) :
    p.IsStrictRestriction q ↔ p.IsRestriction q ∧ p.domain ≠ q.domain := by
  refine ⟨fun ⟨hres, hss⟩ ↦ ⟨hres, fun h ↦ hss.2 (by rw [h])⟩, fun ⟨hres, hne⟩ ↦ ?_⟩
  refine ⟨hres, ⟨hres.1, fun hsub ↦ ?_⟩⟩
  exact hne <| PreorbitDomain.toSet_injective (Subset.antisymm hres.1 hsub)

/-- A preorbit is complete if and only if it is not a strict restriction of any other preorbit
of the same point. -/
theorem Preorbit.isComplete_iff_not_exists_strictRestriction {f : X → X} {x : X}
    (p : Preorbit f x) :
    p.IsComplete ↔ ¬ ∃ q : Preorbit f x, p.IsStrictRestriction q := by
  classical
  constructor
  · rintro (hinf | ⟨m, hm, hmem, hdom, hnot⟩) ⟨q, hres, hss⟩
    · rw [hinf, PreorbitDomain.toSet_inf] at hss
      exact hss.2 (Set.subset_univ _)
    · rw [hdom] at hss
      have hm1 : m + 1 ∈ q.domain.toSet := by
        cases hdq : q.domain with
        | inf => trivial
        | fin n hn =>
          rw [hdq, PreorbitDomain.toSet_fin, PreorbitDomain.toSet_fin] at hss
          have hnotle : ¬ n ≤ m := fun hle ↦ hss.2 (fun k hk ↦ le_trans hk hle)
          change m + 1 ≤ n; omega
      have hstep := q.succ_eq m hm1
      have heq := hres.2 m hmem (q.domain.mem_of_succ hm1)
      exact hnot ⟨q.toFun ⟨m + 1, hm1⟩, hstep.trans heq.symm⟩
  · intro hno
    cases p with | mk dp fp hzp hsp =>
      cases dp with
      | inf => exact Or.inl rfl
      | fin m hm =>
        by_contra hnot
        have hrange : fp ⟨m, Nat.le_refl m⟩ ∈ Set.range f := by
          by_contra hn
          exact hnot (Or.inr ⟨m, hm, Nat.le_refl m, rfl, hn⟩)
        rcases hrange with ⟨y, hy⟩
        let q : Preorbit f x :=
          { domain := .fin (m + 1) (Nat.succ_pos m)
            toFun := fun k ↦ if hk : k.1 ≤ m then fp ⟨k.1, hk⟩ else y
            zero_eq := by rw [dite_eq_left (Nat.zero_le m)]; exact hzp
            succ_eq := fun k hk ↦ by
              change k + 1 ≤ m + 1 at hk
              by_cases hkm : k + 1 ≤ m
              · rw [dite_eq_left hkm, dite_eq_left (Nat.le_of_succ_le hkm)]
                exact hsp k hkm
              · obtain rfl : k = m := by omega
                rw [dite_eq_right hkm, dite_eq_left (Nat.le_refl k)]
                exact hy }
        refine hno ⟨q, ⟨fun k hk ↦ ?_, fun k hp _ ↦ ?_⟩, fun k hk ↦ ?_, fun hsub ↦ ?_⟩
        · change k ≤ m at hk; change k ≤ m + 1; omega
        · change k ≤ m at hp; dsimp [q]; rw [dite_eq_left hp]
        · change k ≤ m at hk; change k ≤ m + 1; omega
        · have hmem : m + 1 ∈ (PreorbitDomain.fin m hm).toSet :=
            hsub (by change m + 1 ≤ m + 1; exact Nat.le_refl _)
          change m + 1 ≤ m at hmem; omega

private noncomputable def preorbitStep (f : X → X) : Option X → Option X
  | none => none
  | some y => by
    classical
    exact if h : y ∈ Set.range f then some h.choose else none

private lemma preorbitStep_iterate_some_add_one {f : X → X} {a : X} {j : ℕ} {z : X}
    (hj : (preorbitStep f)^[j + 1] (some a) = some z) :
    ∃ y : X, (preorbitStep f)^[j] (some a) = some y ∧ f z = y := by
  classical
  rw [Function.iterate_succ_apply'] at hj
  cases hprev : (preorbitStep f)^[j] (some a) with
  | none => rw [hprev, preorbitStep] at hj; cases hj
  | some y =>
    rw [hprev, preorbitStep] at hj
    by_cases hy : y ∈ Set.range f
    · rw [dite_eq_left hy] at hj
      injection hj with hz
      exact ⟨y, rfl, hz ▸ hy.choose_spec⟩
    · rw [dite_eq_right hy] at hj; cases hj

private lemma preorbitStep_isSome_prev {f : X → X} {a : X} {j : ℕ}
    (h1 : ((preorbitStep f)^[j + 1] (some a)).isSome) :
    ((preorbitStep f)^[j] (some a)).isSome := by
  rw [Option.isSome_iff_exists] at h1 ⊢
  rcases h1 with ⟨z, hz⟩
  rcases preorbitStep_iterate_some_add_one hz with ⟨y, hy, _⟩
  exact ⟨y, hy⟩

private lemma preorbitStep_succ_get {f : X → X} {a : X} {j : ℕ}
    (h1 : ((preorbitStep f)^[j + 1] (some a)).isSome)
    (h0 : ((preorbitStep f)^[j] (some a)).isSome := preorbitStep_isSome_prev h1) :
    f (((preorbitStep f)^[j + 1] (some a)).get h1) =
      ((preorbitStep f)^[j] (some a)).get h0 := by
  rcases preorbitStep_iterate_some_add_one (Option.some_get h1).symm with ⟨y, hy, hfy⟩
  have hyget : ((preorbitStep f)^[j] (some a)).get h0 = y :=
    Option.some.inj ((Option.some_get h0).trans hy)
  rw [hfy, hyget]

private noncomputable def extendFinitePreorbit {f : X → X} {x : X} (m : ℕ) (hm : 0 < m)
    (fp : {k : ℕ // k ∈ (PreorbitDomain.fin m hm).toSet} → X)
    (hzp : fp ⟨0, Nat.zero_le m⟩ = x)
    (hsp : ∀ (k : ℕ) (hk : k + 1 ∈ (PreorbitDomain.fin m hm).toSet),
      f (fp ⟨k + 1, hk⟩) = fp ⟨k, Nat.le_of_succ_le hk⟩)
    (dom : PreorbitDomain)
    (hsome : ∀ k ∈ dom.toSet, ¬ k ≤ m →
      ((preorbitStep f)^[k - m] (some (fp ⟨m, Nat.le_refl m⟩))).isSome) : Preorbit f x where
  domain := dom
  toFun k :=
    if hk : k.1 ≤ m then fp ⟨k.1, hk⟩
    else ((preorbitStep f)^[k.1 - m] (some (fp ⟨m, Nat.le_refl m⟩))).get (hsome k.1 k.2 hk)
  zero_eq := by rw [dite_eq_left (Nat.zero_le m)]; exact hzp
  succ_eq k hk := by
    by_cases hk1 : k + 1 ≤ m
    · rw [dite_eq_left hk1, dite_eq_left (Nat.le_of_succ_le hk1)]
      exact hsp k hk1
    · by_cases hkm : k = m
      · subst hkm
        rw [dite_eq_right hk1, dite_eq_left (Nat.le_refl k)]
        have h1 : k + 1 - k = 1 := by omega
        have hget := preorbitStep_succ_get (f := f) (a := fp ⟨k, Nat.le_refl k⟩) (j := 0)
          (by simpa [h1] using hsome (k + 1) hk hk1) rfl
        simpa [h1] using hget
      · have hnotk : ¬ k ≤ m := by omega
        rw [dite_eq_right hk1, dite_eq_right hnotk]
        have hsub : k + 1 - m = (k - m) + 1 := by omega
        have h0 : ((preorbitStep f)^[k - m] (some (fp ⟨m, Nat.le_refl m⟩))).isSome :=
          hsome k (dom.mem_of_succ hk) hnotk
        have h1 : ((preorbitStep f)^[(k - m) + 1] (some (fp ⟨m, Nat.le_refl m⟩))).isSome := by
          rw [← hsub]; exact hsome (k + 1) hk hk1
        have hget := preorbitStep_succ_get h1 h0
        simpa [hsub] using hget

/-- Every preorbit of $x$ is the restriction of a complete preorbit of $x$. -/
theorem Preorbit.exists_complete_extension {f : X → X} {x : X} (p : Preorbit f x) :
    ∃ q : Preorbit f x, q.IsComplete ∧ p.IsRestriction q := by
  classical
  cases p with | mk dp fp hzp hsp =>
    cases dp with
    | inf => exact ⟨⟨.inf, fp, hzp, hsp⟩, Or.inl rfl, Preorbit.isRestriction_refl _⟩
    | fin m hm =>
      let a : X := fp ⟨m, Nat.le_refl m⟩
      let seq : ℕ → Option X := fun j ↦ (preorbitStep f)^[j] (some a)
      by_cases hall : ∀ j : ℕ, (seq j).isSome
      · let q := extendFinitePreorbit m hm fp hzp hsp .inf fun k _ _ ↦ hall (k - m)
        refine ⟨q, Or.inl rfl, fun _ _ ↦ trivial, fun k hp _ ↦ ?_⟩
        change k ≤ m at hp; dsimp [q, extendFinitePreorbit]; rw [dite_eq_left hp]
      · push Not at hall
        have hex : ∃ j : ℕ, seq j = none := by
          rcases hall with ⟨j, hj⟩
          refine ⟨j, ?_⟩
          cases h : seq j with
          | none => rfl
          | some _ => exfalso; exact hj (by simp [h])
        let J : ℕ := Nat.find hex
        have hJ_spec : seq J = none := Nat.find_spec hex
        have hJ_pos : 0 < J := by
          by_contra h0
          have hJ0 : J = 0 := by omega
          rw [hJ0] at hJ_spec
          cases hJ_spec
        obtain ⟨r, hrJ⟩ := Nat.exists_eq_succ_of_ne_zero hJ_pos.ne'
        have hr_some : ∀ j ≤ r, (seq j).isSome := fun j hj ↦ by
          rw [← Option.ne_none_iff_isSome]
          intro hnone; have := Nat.find_min' hex hnone; omega
        let y : X := (seq r).get (hr_some r le_rfl)
        have hy_not_range : y ∉ Set.range f := fun hmem ↦ by
          have hsr : (preorbitStep f)^[r] (some a) = some y :=
            (Option.some_get (hr_some r le_rfl)).symm
          have hstep : seq (r + 1) = some hmem.choose := by
            change (preorbitStep f)^[r + 1] (some a) = some hmem.choose
            rw [Function.iterate_succ_apply', hsr, preorbitStep, dite_eq_left hmem]
          have hJeq : J = r + 1 := hrJ
          rw [← hJeq, hJ_spec] at hstep
          cases hstep
        by_cases hr0 : r = 0
        · subst hr0
          exact ⟨⟨.fin m hm, fp, hzp, hsp⟩,
            Or.inr ⟨m, hm, Nat.le_refl m, rfl, hy_not_range⟩,
            Preorbit.isRestriction_refl _⟩
        · let q := extendFinitePreorbit m hm fp hzp hsp (.fin (m + r) (by omega))
            fun k hk _ ↦ hr_some (k - m) (by change k ≤ m + r at hk; omega)
          refine ⟨q, Or.inr ⟨m + r, by omega, Nat.le_refl (m + r), rfl, ?_⟩,
            fun k hk ↦ ?_, fun k hp _ ↦ ?_⟩
          · have hnot : ¬ m + r ≤ m := by omega
            have hmr : m + r - m = r := by omega
            change (if h : m + r ≤ m then fp ⟨m + r, h⟩ else
              ((preorbitStep f)^[m + r - m] (some a)).get _) ∉ Set.range f
            rw [dite_eq_right hnot]
            have hget_eq : ((preorbitStep f)^[m + r - m] (some a)).get
                (hr_some (m + r - m) (by omega)) = y := by
              have hsome_eq : (preorbitStep f)^[m + r - m] (some a) = some y := by
                rw [hmr]; exact (Option.some_get (hr_some r le_rfl)).symm
              exact Option.some.inj ((Option.some_get _).trans hsome_eq)
            rwa [hget_eq]
          · change k ≤ m at hk; change k ≤ m + r; omega
          · change k ≤ m at hp; dsimp [q, extendFinitePreorbit]; rw [dite_eq_left hp]

end Preorbits

section SyndeticAndAlmostPeriodic

/-- A subset $A \subseteq \mathbb{N}$ is additively syndetic (`Set.IsAddSyndeticSet`) if and
only if there exists $m \in \mathbb{N}$ such that $[k, k + m] \cap A \neq \emptyset$ for all
$k \in \mathbb{N}$. -/
theorem isAddSyndeticSet_nat_iff_Icc {A : Set ℕ} :
    Set.IsAddSyndeticSet A ↔ ∃ m : ℕ, ∀ k : ℕ, (Set.Icc k (k + m) ∩ A).Nonempty := by
  rw [Set.isAddSyndeticSet_iff]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F.sup id, fun k ↦ ?_⟩
    rcases hF k with ⟨t, htF, htk⟩
    have htle : t ≤ F.sup id := Finset.le_sup (f := id) htF
    exact ⟨t + k, ⟨Nat.le_add_left k t, by omega⟩, htk⟩
  · rintro ⟨m, hm⟩
    refine ⟨Finset.Icc 0 m, fun k ↦ ?_⟩
    rcases hm k with ⟨a, ⟨hka, hakm⟩, haA⟩
    refine ⟨a - k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
    rwa [Nat.sub_add_cancel hka]

/-- A subset $A \subseteq \mathbb{Z}$ is additively syndetic (`Set.IsAddSyndeticSet`) if and
only if there exists $m \in \mathbb{N}$ such that $[k, k + m] \cap A \neq \emptyset$ for all
$k \in \mathbb{Z}$. -/
theorem isAddSyndeticSet_int_iff_Icc {A : Set ℤ} :
    Set.IsAddSyndeticSet A ↔ ∃ m : ℕ, ∀ k : ℤ, (Set.Icc k (k + (m : ℤ)) ∩ A).Nonempty := by
  rw [Set.isAddSyndeticSet_iff]
  constructor
  · rintro ⟨F, hF⟩
    have hFne : F.Nonempty := by rcases hF 0 with ⟨t, htF, _⟩; exact ⟨t, htF⟩
    let a : ℤ := F.min' hFne
    let b : ℤ := F.max' hFne
    have hab : a ≤ b := Finset.min'_le F b (Finset.max'_mem F hFne)
    refine ⟨(b - a).toNat, fun k ↦ ?_⟩
    rcases hF (k - a) with ⟨t, htF, htk⟩
    have hat : a ≤ t := Finset.min'_le F t htF
    have htb : t ≤ b := Finset.le_max' F t htF
    have hcoe : (((b - a).toNat : ℕ) : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
    exact ⟨t + (k - a), ⟨by omega, by omega⟩, htk⟩
  · rintro ⟨m, hm⟩
    refine ⟨Finset.Icc (0 : ℤ) (m : ℤ), fun k ↦ ?_⟩
    rcases hm k with ⟨a, ⟨hka, hakm⟩, haA⟩
    exact ⟨a - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa [sub_add_cancel] using haA⟩

variable {X : Type*} [TopologicalSpace X]

/-- Interval-window characterization of `Dynamics.IsUniformlyRecurrentPt`. -/
theorem isUniformlyRecurrentPt_iff_Icc {f : X → X} {x : X} :
    Dynamics.IsUniformlyRecurrentPt f x ↔
      ∀ U ∈ 𝓝 x, ∃ m : ℕ, ∀ k : ℕ,
        (Set.Icc k (k + m) ∩ Dynamics.returnTimes f x U).Nonempty := by
  simp_rw [Dynamics.isUniformlyRecurrentPt_iff, isAddSyndeticSet_nat_iff_Icc]

/-- Preimage-union characterization of uniform recurrence (almost periodicity):
$\mathcal{O}_f(x) \subseteq \bigcup_{0 \le i \le m} f^{-[i]}(U)$. -/
theorem isUniformlyRecurrentPt_iff_iUnion_preimage {f : X → X} {x : X} :
    Dynamics.IsUniformlyRecurrentPt f x ↔
      ∀ U ∈ 𝓝 x, ∃ m : ℕ, orbit f x ⊆ ⋃ i ≤ m, f^[i] ⁻¹' U := by
  rw [isUniformlyRecurrentPt_iff_Icc]
  refine forall₂_congr fun U _ ↦ exists_congr fun m ↦ ⟨fun h y hy ↦ ?_, fun h k ↦ ?_⟩
  · rcases hy with ⟨k, rfl⟩
    rcases h k with ⟨a, ⟨hka, hakm⟩, haU⟩
    refine Set.mem_iUnion₂.mpr ⟨a - k, by omega, ?_⟩
    rw [Set.mem_preimage, ← Function.iterate_add_apply, Nat.sub_add_cancel hka]
    exact haU
  · rcases Set.mem_iUnion₂.mp (h (iterate_mem_orbit f x k)) with ⟨i, him, hiU⟩
    rw [Set.mem_preimage, ← Function.iterate_add_apply] at hiU
    exact ⟨i + k, ⟨Nat.le_add_left k i, by omega⟩, hiU⟩

/-- Counterexample showing that replacing $\bigcup_{0 \le i \le m} f^{-[i]}(U)$ by
$\bigcap_{0 \le i \le m} f^{-[i]}(U)$ in the characterization of uniform recurrence fails even
for a periodic continuous map on a finite discrete space. -/
theorem erratum_almostPeriodic_iInter_counterexample :
    let f : ZMod 2 → ZMod 2 := fun z ↦ z + 1
    let x : ZMod 2 := 0
    let U : Set (ZMod 2) := {0}
    Continuous f ∧ U ∈ 𝓝 x ∧ Dynamics.IsUniformlyRecurrentPt f x ∧
      ∀ m : ℕ, ¬ orbit f x ⊆ ⋂ i ≤ m, f^[i] ⁻¹' U := by
  intro f x U
  refine ⟨continuous_of_discreteTopology, (isOpen_discrete U).mem_nhds rfl, ?_, fun m hsub ↦ ?_⟩
  · refine Dynamics.isUniformlyRecurrentPt_of_isPeriodicPt (p := 2) (by omega) ?_
    change f^[2] x = x; decide
  · have h0 : f x ∈ f^[0] ⁻¹' U :=
      Set.mem_iInter₂.mp (hsub ⟨1, rfl⟩) 0 (Nat.zero_le m)
    change (0 : ZMod 2) + 1 = 0 at h0
    revert h0; decide

end SyndeticAndAlmostPeriodic

section TransitivityAndMixing

variable {X : Type*} [TopologicalSpace X]

/-- A point $x \in X$ is quasi-periodic for $f : X \to X$ if for every neighborhood $U$ of $x$
there exists $m \in \mathbb{Z}^+$ such that $m \mathbb{N} \subseteq D(x, U)$. -/
def IsQuasiPeriodicPt (f : X → X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, m * k ∈ Dynamics.returnTimes f x U

lemma isQuasiPeriodicPt_def (f : X → X) (x : X) :
    IsQuasiPeriodicPt f x =
      ∀ U ∈ 𝓝 x, ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, m * k ∈ Dynamics.returnTimes f x U := rfl

@[simp, grind =]
lemma isQuasiPeriodicPt_iff {f : X → X} {x : X} :
    IsQuasiPeriodicPt f x ↔
      ∀ U ∈ 𝓝 x, ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, m * k ∈ Dynamics.returnTimes f x U := Iff.rfl

/-- Every quasi-periodic point is uniformly recurrent. -/
theorem IsQuasiPeriodicPt.isUniformlyRecurrentPt {f : X → X} {x : X}
    (hx : IsQuasiPeriodicPt f x) : Dynamics.IsUniformlyRecurrentPt f x := by
  rw [isUniformlyRecurrentPt_iff_Icc]
  intro U hU
  rcases hx U hU with ⟨m, hm, hmul⟩
  refine ⟨m, fun k ↦ ?_⟩
  have hdiv_eq : m * (k / m) + k % m = k := Nat.div_add_mod k m
  have hmul_succ : m * (k / m + 1) = m * (k / m) + m := Nat.mul_succ m (k / m)
  by_cases hdiv : k % m = 0
  · exact ⟨m * (k / m), ⟨by omega, by omega⟩, hmul (k / m)⟩
  · have hmod_lt : k % m < m := Nat.mod_lt k hm
    have hmod_pos : 0 < k % m := Nat.pos_of_ne_zero hdiv
    exact ⟨m * (k / m + 1), ⟨by omega, by omega⟩, hmul (k / m + 1)⟩

/-- Every quasi-periodic point is recurrent. -/
theorem IsQuasiPeriodicPt.isRecurrentPt {f : X → X} {x : X} (hx : IsQuasiPeriodicPt f x) :
    Dynamics.IsRecurrentPt f x :=
  hx.isUniformlyRecurrentPt.isRecurrentPt

/-- A point $x \in X$ is a transitive point of $f : X \to X$ if for every nonempty open set
$U \subseteq X$ and $n \in \mathbb{N}$ there exists $k \ge n$ with $f^{[k]}(x) \in U$. -/
def IsMartinsTransitivePt (f : X → X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∀ n : ℕ, ∃ k ≥ n, f^[k] x ∈ U

lemma isMartinsTransitivePt_def (f : X → X) (x : X) :
    IsMartinsTransitivePt f x =
      ∀ U : Set X, IsOpen U → U.Nonempty → ∀ n : ℕ, ∃ k ≥ n, f^[k] x ∈ U := rfl

@[simp, grind =]
lemma isMartinsTransitivePt_iff {f : X → X} {x : X} :
    IsMartinsTransitivePt f x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∀ n : ℕ, ∃ k ≥ n, f^[k] x ∈ U := Iff.rfl

/-- `IsMartinsTransitivePt` $f$ $x$ holds iff $D(x, U)$ is infinite for every nonempty open
$U \subseteq X$. -/
theorem isMartinsTransitivePt_iff_infinite_returnTimes {f : X → X} {x : X} :
    IsMartinsTransitivePt f x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → (Dynamics.returnTimes f x U).Infinite := by
  simp_rw [isMartinsTransitivePt_iff, Set.infinite_iff_exists_gt, Dynamics.mem_returnTimes_iff]
  refine forall₃_congr fun U _ _ ↦ ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · rcases h (n + 1) with ⟨k, hk, hfk⟩; exact ⟨k, hfk, by omega⟩
  · rcases h n with ⟨k, hfk, hk⟩; exact ⟨k, hk.le, hfk⟩

/-- Every `IsMartinsTransitivePt` has a dense forward orbit in $X$. -/
theorem IsMartinsTransitivePt.dense_orbit {f : X → X} {x : X}
    (hx : IsMartinsTransitivePt f x) : Dense (orbit f x) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hx U hU hUne 0 with ⟨k, _, hfk⟩
  exact ⟨f^[k] x, hfk, k, rfl⟩

/-- A self-map $f : X \to X$ is transitive if it admits an `IsMartinsTransitivePt`. -/
def IsMartinsTransitive (f : X → X) : Prop := ∃ x : X, IsMartinsTransitivePt f x

lemma isMartinsTransitive_def (f : X → X) :
    IsMartinsTransitive f = ∃ x : X, IsMartinsTransitivePt f x := rfl

@[simp, grind =]
lemma isMartinsTransitive_iff {f : X → X} :
    IsMartinsTransitive f ↔ ∃ x : X, IsMartinsTransitivePt f x := Iff.rfl

/-- A self-map $f : X \to X$ is topologically ergodic if $D(U, V)$ is infinite for every pair
of nonempty open subsets $U, V \subseteq X$. -/
def IsTopologicallyErgodic (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    (Dynamics.hittingTimes f U V).Infinite

lemma isTopologicallyErgodic_def (f : X → X) :
    IsTopologicallyErgodic f = ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      (Dynamics.hittingTimes f U V).Infinite := rfl

@[simp, grind =]
lemma isTopologicallyErgodic_iff {f : X → X} :
    IsTopologicallyErgodic f ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      (Dynamics.hittingTimes f U V).Infinite := Iff.rfl

/-- Every transitive self-map (`IsMartinsTransitive`) is topologically ergodic. -/
theorem IsMartinsTransitive.isTopologicallyErgodic {f : X → X} (hf : IsMartinsTransitive f) :
    IsTopologicallyErgodic f := by
  rcases hf with ⟨x, hx⟩
  intro U V hU hUne hV hVne
  rw [Set.infinite_iff_exists_gt]
  intro N
  rcases hx U hU hUne 0 with ⟨m, _, hmU⟩
  rcases hx V hV hVne (m + N + 1) with ⟨j, hj, hjV⟩
  refine ⟨j - m, ?_, by omega⟩
  rw [Dynamics.mem_hittingTimes_iff]
  refine ⟨f^[j] x, ⟨f^[m] x, hmU, ?_⟩, hjV⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]

/-- A self-map $f : X \to X$ is weakly mixing if $\mathrm{Prod.map}\,f\,f$ is topologically
ergodic. -/
def IsWeaklyMixing (f : X → X) : Prop := IsTopologicallyErgodic (Prod.map f f)

lemma isWeaklyMixing_def (f : X → X) :
    IsWeaklyMixing f = IsTopologicallyErgodic (Prod.map f f) := rfl

omit [TopologicalSpace X] in
private lemma iterate_prodMap_apply (f : X → X) (k : ℕ) (p : X × X) :
    (Prod.map f f)^[k] p = (f^[k] p.1, f^[k] p.2) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [Function.iterate_succ_apply']

omit [TopologicalSpace X] in
/-- Hitting times of $f_2 = \mathrm{Prod.map}\,f\,f$ between product sets factor as
$D_{f_2}(U_1 \times U_2, V_1 \times V_2) = D_f(U_1, V_1) \cap D_f(U_2, V_2)$. -/
theorem hittingTimes_prodMap (f : X → X) (U₁ U₂ V₁ V₂ : Set X) :
    Dynamics.hittingTimes (Prod.map f f) (U₁ ×ˢ U₂) (V₁ ×ˢ V₂) =
      Dynamics.hittingTimes f U₁ V₁ ∩ Dynamics.hittingTimes f U₂ V₂ := by
  ext k
  simp only [Dynamics.mem_hittingTimes_iff_preimage, Set.mem_inter_iff, Set.Nonempty,
    Set.mem_prod, Set.mem_preimage, iterate_prodMap_apply]
  exact ⟨fun ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ ↦ ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩,
    fun ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩ ↦ ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩⟩

/-- Quartet characterization of `IsWeaklyMixing`. -/
theorem isWeaklyMixing_iff {f : X → X} :
    IsWeaklyMixing f ↔
      ∀ U₁ U₂ V₁ V₂ : Set X,
        IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
        IsOpen V₁ → V₁.Nonempty → IsOpen V₂ → V₂.Nonempty →
        (Dynamics.hittingTimes f U₁ V₁ ∩ Dynamics.hittingTimes f U₂ V₂).Infinite := by
  constructor
  · intro hf U₁ U₂ V₁ V₂ hU₁ hU₁ne hU₂ hU₂ne hV₁ hV₁ne hV₂ hV₂ne
    rw [← hittingTimes_prodMap]
    exact hf (U₁ ×ˢ U₂) (V₁ ×ˢ V₂) (hU₁.prod hU₂) (hU₁ne.prod hU₂ne)
      (hV₁.prod hV₂) (hV₁ne.prod hV₂ne)
  · intro h W₁ W₂ hW₁ ⟨⟨x₁, x₂⟩, hxW₁⟩ hW₂ ⟨⟨y₁, y₂⟩, hyW₂⟩
    rcases isOpen_prod_iff.mp hW₁ x₁ x₂ hxW₁ with ⟨U₁, U₂, hU₁o, hU₂o, hx₁U₁, hx₂U₂, hUsub⟩
    rcases isOpen_prod_iff.mp hW₂ y₁ y₂ hyW₂ with ⟨V₁, V₂, hV₁o, hV₂o, hy₁V₁, hy₂V₂, hVsub⟩
    have hinf := h U₁ U₂ V₁ V₂ hU₁o ⟨x₁, hx₁U₁⟩ hU₂o ⟨x₂, hx₂U₂⟩
      hV₁o ⟨y₁, hy₁V₁⟩ hV₂o ⟨y₂, hy₂V₂⟩
    rw [← hittingTimes_prodMap] at hinf
    exact hinf.mono (Dynamics.hittingTimes_mono hUsub hVsub)

/-- A self-map $f : X \to X$ is strongly mixing if $\mathbb{N} \setminus D(U, V)$ is finite
for every pair of nonempty open subsets $U, V \subseteq X$. -/
def IsStronglyMixing (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    (Dynamics.hittingTimes f U V)ᶜ.Finite

lemma isStronglyMixing_def (f : X → X) :
    IsStronglyMixing f = ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      (Dynamics.hittingTimes f U V)ᶜ.Finite := rfl

@[simp, grind =]
lemma isStronglyMixing_iff {f : X → X} :
    IsStronglyMixing f ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      (Dynamics.hittingTimes f U V)ᶜ.Finite := Iff.rfl

/-- Every strongly mixing self-map is weakly mixing. -/
theorem IsStronglyMixing.isWeaklyMixing {f : X → X} (hf : IsStronglyMixing f) :
    IsWeaklyMixing f := by
  rw [isWeaklyMixing_iff]
  intro U₁ U₂ V₁ V₂ hU₁ hU₁ne hU₂ hU₂ne hV₁ hV₁ne hV₂ hV₂ne
  have hc : (Dynamics.hittingTimes f U₁ V₁ ∩ Dynamics.hittingTimes f U₂ V₂)ᶜ.Finite := by
    rw [Set.compl_inter]
    exact (hf U₁ V₁ hU₁ hU₁ne hV₁ hV₁ne).union (hf U₂ V₂ hU₂ hU₂ne hV₂ hV₂ne)
  exact (Set.infinite_univ.sdiff hc).mono (by intro n hn; simpa using hn.2)

/-- Every weakly mixing self-map is topologically ergodic. -/
theorem IsWeaklyMixing.isTopologicallyErgodic {f : X → X} (hf : IsWeaklyMixing f) :
    IsTopologicallyErgodic f := by
  intro U V hU hUne hV hVne
  have hinf := isWeaklyMixing_iff.mp hf U U V V hU hUne hU hUne hV hVne hV hVne
  rwa [Set.inter_self] at hinf

end TransitivityAndMixing

section WanderingLimitSetsAndRecurrence

variable {X : Type*} [TopologicalSpace X]

/-- A point $x \in X$ is wandering for $f : X \to X$ if there exist a neighborhood $U$ of $x$
and $n \in \mathbb{Z}^+$ with $U \cap f^{[k]}(U) = \emptyset$ for all $k \ge n$. -/
def IsWanderingPt (f : X → X) (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ n : ℕ, 0 < n ∧ ∀ k ≥ n, Disjoint U (f^[k] '' U)

lemma isWanderingPt_def (f : X → X) (x : X) :
    IsWanderingPt f x =
      ∃ U ∈ 𝓝 x, ∃ n : ℕ, 0 < n ∧ ∀ k ≥ n, Disjoint U (f^[k] '' U) := rfl

@[simp, grind =]
lemma isWanderingPt_iff {f : X → X} {x : X} :
    IsWanderingPt f x ↔
      ∃ U ∈ 𝓝 x, ∃ n : ℕ, 0 < n ∧ ∀ k ≥ n, Disjoint U (f^[k] '' U) := Iff.rfl

/-- A point $x \in X$ is non-wandering for $f : X \to X$ (cofinally) if it is not wandering. -/
def IsNonwanderingPt (f : X → X) (x : X) : Prop := ¬ IsWanderingPt f x

lemma isNonwanderingPt_def (f : X → X) (x : X) : IsNonwanderingPt f x = ¬ IsWanderingPt f x := rfl

@[simp, grind =]
lemma isNonwanderingPt_iff {f : X → X} {x : X} :
    IsNonwanderingPt f x ↔ ¬ IsWanderingPt f x := Iff.rfl

/-- `IsNonwanderingPt` $f$ $x$ holds iff $D(U, U)$ is infinite for every neighborhood $U$ of
$x$. -/
theorem isNonwanderingPt_iff_infinite_hittingTimes {f : X → X} {x : X} :
    IsNonwanderingPt f x ↔ ∀ U ∈ 𝓝 x, (Dynamics.hittingTimes f U U).Infinite := by
  rw [isNonwanderingPt_iff, isWanderingPt_iff]
  push Not
  simp_rw [Set.not_disjoint_iff_nonempty_inter, Set.infinite_iff_exists_gt,
    Dynamics.mem_hittingTimes_iff, Set.inter_comm]
  refine forall₂_congr fun U _ ↦ ⟨fun h a ↦ ?_, fun h n _ ↦ ?_⟩
  · rcases h (a + 1) (Nat.succ_pos a) with ⟨k, hk, hne⟩; exact ⟨k, hne, by omega⟩
  · rcases h n with ⟨k, hne, hk⟩; exact ⟨k, hk.le, hne⟩

/-- Open-neighborhood characterization of `IsNonwanderingPt`. -/
theorem isNonwanderingPt_iff_isOpen {f : X → X} {x : X} :
    IsNonwanderingPt f x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → (Dynamics.hittingTimes f U U).Infinite := by
  rw [isNonwanderingPt_iff_infinite_hittingTimes]
  refine ⟨fun h U hU hx ↦ h U (hU.mem_nhds hx), fun h U hU ↦ ?_⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  exact (h V hVo hxV).mono (Dynamics.hittingTimes_mono hVU hVU)

/-- The non-wandering set $\Omega(f) = \{x \in X \mid \mathrm{IsNonwanderingPt}\,f\,x\}$. -/
def nonwanderingSet (f : X → X) : Set X := {x : X | IsNonwanderingPt f x}

lemma nonwanderingSet_def (f : X → X) :
    nonwanderingSet f = {x : X | IsNonwanderingPt f x} := rfl

@[simp, grind =]
lemma mem_nonwanderingSet_iff {f : X → X} {x : X} :
    x ∈ nonwanderingSet f ↔ IsNonwanderingPt f x := Iff.rfl

/-- Every cofinally non-wandering point (`IsNonwanderingPt`) satisfies
`Dynamics.IsNonwanderingPt`. -/
theorem IsNonwanderingPt.to_dynamics {f : X → X} {x : X} (hx : IsNonwanderingPt f x) :
    Dynamics.IsNonwanderingPt f x := by
  rw [Dynamics.isNonwanderingPt_iff_image]
  intro U hU
  rcases (Set.infinite_iff_exists_gt.mp
    (isNonwanderingPt_iff_infinite_hittingTimes.mp hx U hU)) 0 with ⟨k, hk, hkpos⟩
  exact ⟨k, hkpos, hk⟩

/-- The cofinal non-wandering set `nonwanderingSet` $f$ is contained in
`Dynamics.nonwanderingSet` $f$. -/
theorem nonwanderingSet_subset_dynamics (f : X → X) :
    nonwanderingSet f ⊆ Dynamics.nonwanderingSet f :=
  fun _ hx ↦ hx.to_dynamics

/-- The $\omega$-limit set $\omega(x) = \bigcap_{k \in \mathbb{N}}
\overline{\mathcal{O}_f(f^{[k]}(x))}$. -/
def omegaSet (f : X → X) (x : X) : Set X := ⋂ k : ℕ, closure (orbit f (f^[k] x))

lemma omegaSet_def (f : X → X) (x : X) :
    omegaSet f x = ⋂ k : ℕ, closure (orbit f (f^[k] x)) := rfl

@[simp, grind =]
lemma mem_omegaSet_iff {f : X → X} {x y : X} :
    y ∈ omegaSet f x ↔ ∀ k : ℕ, y ∈ closure (orbit f (f^[k] x)) := Set.mem_iInter

omit [TopologicalSpace X] in
private lemma image2_iterate_Ici_singleton (f : X → X) (x : X) (k : ℕ) :
    Set.image2 (fun n y ↦ f^[n] y) (Set.Ici k) {x} = orbit f (f^[k] x) := by
  ext z
  simp only [Set.mem_image2, Set.mem_Ici, Set.mem_singleton_iff, mem_orbit_iff]
  constructor
  · rintro ⟨n, hkn, _, rfl, rfl⟩
    refine ⟨n - k, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkn]
  · rintro ⟨j, rfl⟩
    exact ⟨j + k, Nat.le_add_left k j, x, rfl, Function.iterate_add_apply f j k x⟩

/-- `omegaSet` $f$ $x$ coincides with Mathlib's `omegaLimit` at `Filter.atTop`. -/
theorem omegaSet_eq_omegaLimit (f : X → X) (x : X) :
    omegaSet f x = omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x} := by
  rw [omegaLimit_def]
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    rw [Set.mem_iInter₂]
    intro u hu
    rcases Filter.mem_atTop_sets.mp hu with ⟨k, hk⟩
    have hsub : orbit f (f^[k] x) ⊆ Set.image2 (fun n z ↦ f^[n] z) u {x} := by
      rw [← image2_iterate_Ici_singleton]
      exact Set.image2_subset hk Subset.rfl
    exact closure_mono hsub (mem_omegaSet_iff.mp hy k)
  · intro y hy
    rw [mem_omegaSet_iff]
    intro k
    rw [← image2_iterate_Ici_singleton]
    exact Set.mem_iInter₂.mp hy (Set.Ici k) (Filter.Ici_mem_atTop k)

/-- A point $x \in X$ is recurrent (`Dynamics.IsRecurrentPt`) iff $x \in \omega(x)$. -/
theorem isRecurrentPt_iff_mem_omegaSet {f : X → X} {x : X} :
    Dynamics.IsRecurrentPt f x ↔ x ∈ omegaSet f x := by
  rw [Dynamics.isRecurrentPt_iff, omegaSet_eq_omegaLimit]

/-- A point $x \in X$ is recurrent (`Dynamics.IsRecurrentPt`) iff $D(x, U)$ is infinite for
every neighborhood $U \in \mathcal{N}(x)$. -/
theorem isRecurrentPt_iff_infinite_returnTimes {f : X → X} {x : X} :
    Dynamics.IsRecurrentPt f x ↔ ∀ U ∈ 𝓝 x, (Dynamics.returnTimes f x U).Infinite := by
  rw [Dynamics.isRecurrentPt_iff_forall_nhds]
  simp_rw [Set.infinite_iff_exists_gt, Dynamics.mem_returnTimes_iff]
  refine forall₂_congr fun U _ ↦ ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · rcases h (M + 1) with ⟨n, hn, hfn⟩; exact ⟨n, hfn, by omega⟩
  · rcases h M with ⟨n, hfn, hn⟩; exact ⟨n, hn.le, hfn⟩

/-- In an arbitrary topological space, if $n_k \to \infty$ and $f^{[n_k]}(x) \to y$, then
$y \in \omega(x)$. -/
theorem mem_omegaSet_of_tendsto_subseq {f : X → X} {x y : X} {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (ht : Filter.Tendsto (fun k ↦ f^[n k] x) Filter.atTop (𝓝 y)) :
    y ∈ omegaSet f x := by
  rw [mem_omegaSet_iff]
  intro k
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [hn (Filter.Ici_mem_atTop k)] with m hm
  refine ⟨n m - k, ?_⟩
  dsimp only
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]

/-- In a first-countable space, $y \in \omega(x)$ iff there is a strictly increasing sequence
$n : \mathbb{N} \to \mathbb{N}$ with $f^{[n(k)]}(x) \to y$. -/
theorem mem_omegaSet_iff_exists_strictMono_tendsto [FirstCountableTopology X]
    {f : X → X} {x y : X} :
    y ∈ omegaSet f x ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Filter.Tendsto (fun k ↦ f^[n k] x) Filter.atTop (𝓝 y) := by
  constructor
  · intro hy
    rw [omegaSet_eq_omegaLimit, mem_omegaLimit_iff_frequently] at hy
    have hfreq : ∀ V ∈ 𝓝 y, ∀ M : ℕ, ∃ m ≥ M, f^[m] x ∈ V := fun V hV M ↦ by
      rcases Filter.frequently_atTop.mp (hy V hV) M with ⟨m, hm, _, rfl, hzm⟩
      exact ⟨m, hm, hzm⟩
    obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 y)
    choose g hg_ge hg_mem using fun (k M : ℕ) ↦ hfreq (U k) (hU.mem k) M
    let n : ℕ → ℕ := Nat.rec (g 0 0) (fun k prev ↦ g (k + 1) (prev + 1))
    refine ⟨n, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hg_ge (k + 1) (n k + 1)), ?_⟩
    rw [hU.toHasBasis.tendsto_right_iff]
    intro K _
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ hU.antitone hk ?_⟩
    cases k with
    | zero => exact hg_mem 0 0
    | succ j => exact hg_mem (j + 1) (n j + 1)
  · rintro ⟨n, hmono, ht⟩
    exact mem_omegaSet_of_tendsto_subseq hmono.tendsto_atTop ht

/-- In a first-countable space, $y \in \omega(x)$ iff there is a sequence $n_k \to \infty$
with $f^{[n_k]}(x) \to y$. -/
theorem mem_omegaSet_iff_exists_tendsto_subseq [FirstCountableTopology X]
    {f : X → X} {x y : X} :
    y ∈ omegaSet f x ↔
      ∃ n : ℕ → ℕ, Filter.Tendsto n Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun k ↦ f^[n k] x) Filter.atTop (𝓝 y) :=
  ⟨fun hy ↦ let ⟨n, hmono, ht⟩ := mem_omegaSet_iff_exists_strictMono_tendsto.mp hy
      ⟨n, hmono.tendsto_atTop, ht⟩,
    fun ⟨_, hn, ht⟩ ↦ mem_omegaSet_of_tendsto_subseq hn ht⟩

private lemma shiftBool_iterate_apply (k : ℕ) (S : Set ℕ) :
    (fun (φ : Set ℕ → Bool) (T : Set ℕ) ↦ φ (Nat.succ ⁻¹' T))^[k]
      (fun T : Set ℕ ↦ @decide (0 ∈ T) (Classical.propDecidable _)) S =
        @decide (k ∈ S) (Classical.propDecidable _) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih (Nat.succ ⁻¹' S)

/-- Counterexample showing that the sequential characterization of $\omega(x)$ fails without
first-countability on the compact Hausdorff space $\mathrm{Set}\,\mathbb{N} \to
\mathrm{Bool}$. -/
theorem erratum_omegaSet_sequential_counterexample :
    let X := Set ℕ → Bool
    let f : X → X := fun φ S ↦ φ (Nat.succ ⁻¹' S)
    let x₀ : X := fun S ↦ @decide (0 ∈ S) (Classical.propDecidable _)
    CompactSpace X ∧ T2Space X ∧ Continuous f ∧ (omegaSet f x₀).Nonempty ∧
      ∀ (y : X) (n : ℕ → ℕ), Filter.Tendsto n Filter.atTop Filter.atTop →
        ¬ Filter.Tendsto (fun k ↦ f^[n k] x₀) Filter.atTop (𝓝 y) := by
  classical
  intro X f x₀
  have hcont : Continuous f := continuous_pi fun S ↦ continuous_apply (Nat.succ ⁻¹' S)
  refine ⟨inferInstance, inferInstance, hcont, ?_, ?_⟩
  · rw [omegaSet_eq_omegaLimit]
    exact nonempty_omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x₀} (Set.singleton_nonempty x₀)
  · intro y n hn ht
    have hstep : ∀ (a b : ℕ), ∃ k : ℕ, a < k ∧ b < n k := fun a b ↦
      ((Filter.eventually_gt_atTop a).and (hn (Filter.eventually_gt_atTop b))).exists
    choose g hg1 hg2 using hstep
    let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ g prev (n prev))
    have hφ_mono : StrictMono φ :=
      strictMono_nat_of_lt_succ fun j ↦ hg1 (φ j) (n (φ j))
    have hnφ_mono : StrictMono (fun j ↦ n (φ j)) :=
      strictMono_nat_of_lt_succ fun j ↦ hg2 (φ j) (n (φ j))
    let S : Set ℕ := {m : ℕ | ∃ j : ℕ, m = n (φ (2 * j))}
    have hS_even : ∀ j : ℕ, f^[n (φ (2 * j))] x₀ S = true := fun j ↦ by
      rw [shiftBool_iterate_apply]
      exact @decide_eq_true _ (Classical.propDecidable _) ⟨j, rfl⟩
    have hS_odd : ∀ j : ℕ, f^[n (φ (2 * j + 1))] x₀ S = false := fun j ↦ by
      rw [shiftBool_iterate_apply]
      apply @decide_eq_false _ (Classical.propDecidable _)
      rintro ⟨j', hj'⟩
      have hinj : 2 * j + 1 = 2 * j' := hnφ_mono.injective hj'
      omega
    have htS : Filter.Tendsto (fun k ↦ f^[n k] x₀ S) Filter.atTop (𝓝 (y S)) :=
      (continuous_apply S).continuousAt.tendsto.comp ht
    have heven_tend : Filter.Tendsto (fun j ↦ φ (2 * j)) Filter.atTop Filter.atTop :=
      hφ_mono.tendsto_atTop.comp
        (strictMono_nat_of_lt_succ fun j ↦ by omega : StrictMono (fun j : ℕ ↦ 2 * j)).tendsto_atTop
    have hodd_tend : Filter.Tendsto (fun j ↦ φ (2 * j + 1)) Filter.atTop Filter.atTop :=
      hφ_mono.tendsto_atTop.comp
        (strictMono_nat_of_lt_succ fun j ↦ by
          omega : StrictMono (fun j : ℕ ↦ 2 * j + 1)).tendsto_atTop
    have ht_even : Filter.Tendsto (fun _ : ℕ ↦ true) Filter.atTop (𝓝 (y S)) :=
      (htS.comp heven_tend).congr fun j ↦ hS_even j
    have ht_odd : Filter.Tendsto (fun _ : ℕ ↦ false) Filter.atTop (𝓝 (y S)) :=
      (htS.comp hodd_tend).congr fun j ↦ hS_odd j
    have hyt : y S = true := tendsto_nhds_unique ht_even tendsto_const_nhds
    have hyf : y S = false := tendsto_nhds_unique ht_odd tendsto_const_nhds
    have htf : (true : Bool) = false := hyt.symm.trans hyf
    cases htf

end WanderingLimitSetsAndRecurrence

section QuasiUniformAndProximal

variable {X : Type*}

/-- The stay set $N(x, U) = \{y \in X \mid \forall k \in \mathbb{N},\,
(f^{[k]}(x), f^{[k]}(y)) \in U\}$. -/
def orbitStaySet (f : X → X) (x : X) (U : Set (X × X)) : Set X :=
  {y : X | ∀ k : ℕ, (f^[k] x, f^[k] y) ∈ U}

lemma orbitStaySet_def (f : X → X) (x : X) (U : Set (X × X)) :
    orbitStaySet f x U = {y : X | ∀ k : ℕ, (f^[k] x, f^[k] y) ∈ U} := rfl

@[simp, grind =]
lemma mem_orbitStaySet_iff {f : X → X} {x y : X} {U : Set (X × X)} :
    y ∈ orbitStaySet f x U ↔ ∀ k : ℕ, (f^[k] x, f^[k] y) ∈ U := Iff.rfl

section TopologicalQuasiUniform

variable [TopologicalSpace X]

/-- $f : X \to X$ is Lyapunov stable at $x \in X$ with respect to $\mathcal{U}$ if
`orbitStaySet` $f$ $x$ $U \in \mathcal{N}(x)$ for every $U \in \mathcal{U}$. -/
def IsLyapunovStablePt (𝒰 : Set (Set (X × X))) (f : X → X) (x : X) : Prop :=
  ∀ U ∈ 𝒰, orbitStaySet f x U ∈ 𝓝 x

lemma isLyapunovStablePt_def (𝒰 : Set (Set (X × X))) (f : X → X) (x : X) :
    IsLyapunovStablePt 𝒰 f x = ∀ U ∈ 𝒰, orbitStaySet f x U ∈ 𝓝 x := rfl

@[simp, grind =]
lemma isLyapunovStablePt_iff_mem_nhds {𝒰 : Set (Set (X × X))} {f : X → X} {x : X} :
    IsLyapunovStablePt 𝒰 f x ↔ ∀ U ∈ 𝒰, orbitStaySet f x U ∈ 𝓝 x := Iff.rfl

/-- Neighborhood-witness characterization of `IsLyapunovStablePt`. -/
theorem isLyapunovStablePt_iff {𝒰 : Set (Set (X × X))} {f : X → X} {x : X} :
    IsLyapunovStablePt 𝒰 f x ↔
      ∀ U ∈ 𝒰, ∃ V ∈ 𝓝 x, ∀ (k : ℕ) (y : X), y ∈ V → (f^[k] x, f^[k] y) ∈ U := by
  refine forall₂_congr fun U _ ↦ ⟨fun h ↦ ⟨orbitStaySet f x U, h, fun k y hy ↦ hy k⟩, ?_⟩
  rintro ⟨V, hV, hstay⟩
  exact Filter.mem_of_superset hV fun y hy k ↦ hstay k y hy

/-- $f : X \to X$ is Lyapunov stable with respect to $\mathcal{U}$ if it is Lyapunov stable at
every point of $X$. -/
def IsLyapunovStable (𝒰 : Set (Set (X × X))) (f : X → X) : Prop :=
  ∀ x : X, IsLyapunovStablePt 𝒰 f x

lemma isLyapunovStable_def (𝒰 : Set (Set (X × X))) (f : X → X) :
    IsLyapunovStable 𝒰 f = ∀ x : X, IsLyapunovStablePt 𝒰 f x := rfl

@[simp, grind =]
lemma isLyapunovStable_iff {𝒰 : Set (Set (X × X))} {f : X → X} :
    IsLyapunovStable 𝒰 f ↔ ∀ x : X, IsLyapunovStablePt 𝒰 f x := Iff.rfl

/-- $f : X \to X$ is sensitive to initial conditions with respect to $\mathcal{U}$ if some
$U \in \mathcal{U}$ satisfies `orbitStaySet` $f$ $x$ $U \notin \mathcal{N}(x)$ for all
$x \in X$. -/
def IsSensitiveToInitialConditions (𝒰 : Set (Set (X × X))) (f : X → X) : Prop :=
  ∃ U ∈ 𝒰, ∀ x : X, orbitStaySet f x U ∉ 𝓝 x

lemma isSensitiveToInitialConditions_def (𝒰 : Set (Set (X × X))) (f : X → X) :
    IsSensitiveToInitialConditions 𝒰 f = ∃ U ∈ 𝒰, ∀ x : X, orbitStaySet f x U ∉ 𝓝 x := rfl

@[simp, grind =]
lemma isSensitiveToInitialConditions_iff {𝒰 : Set (Set (X × X))} {f : X → X} :
    IsSensitiveToInitialConditions 𝒰 f ↔ ∃ U ∈ 𝒰, ∀ x : X, orbitStaySet f x U ∉ 𝓝 x := Iff.rfl

/-- $f : X \to X$ is Auslander--Yorke chaotic (`IsAYChaotic`) with respect to $\mathcal{U}$ if
it is transitive (`IsMartinsTransitive`) and sensitive to initial conditions. -/
def IsAYChaotic (𝒰 : Set (Set (X × X))) (f : X → X) : Prop :=
  IsMartinsTransitive f ∧ IsSensitiveToInitialConditions 𝒰 f

lemma isAYChaotic_def (𝒰 : Set (Set (X × X))) (f : X → X) :
    IsAYChaotic 𝒰 f = (IsMartinsTransitive f ∧ IsSensitiveToInitialConditions 𝒰 f) := rfl

@[simp, grind =]
lemma isAYChaotic_iff {𝒰 : Set (Set (X × X))} {f : X → X} :
    IsAYChaotic 𝒰 f ↔ IsMartinsTransitive f ∧ IsSensitiveToInitialConditions 𝒰 f := Iff.rfl

/-- $f : X \to X$ is Devaney chaotic (`IsDChaotic`) with respect to $\mathcal{U}$ if it is
transitive, sensitive to initial conditions, and has dense periodic points. -/
def IsDChaotic (𝒰 : Set (Set (X × X))) (f : X → X) : Prop :=
  IsMartinsTransitive f ∧ IsSensitiveToInitialConditions 𝒰 f ∧ Dense (Function.periodicPts f)

lemma isDChaotic_def (𝒰 : Set (Set (X × X))) (f : X → X) :
    IsDChaotic 𝒰 f =
      (IsMartinsTransitive f ∧ IsSensitiveToInitialConditions 𝒰 f ∧
        Dense (Function.periodicPts f)) := rfl

@[simp, grind =]
lemma isDChaotic_iff {𝒰 : Set (Set (X × X))} {f : X → X} :
    IsDChaotic 𝒰 f ↔
      IsMartinsTransitive f ∧ IsSensitiveToInitialConditions 𝒰 f ∧
        Dense (Function.periodicPts f) := Iff.rfl

/-- Lyapunov stability at a single point precludes sensitivity to initial conditions. -/
theorem IsLyapunovStablePt.not_isSensitiveToInitialConditions {𝒰 : Set (Set (X × X))}
    {f : X → X} {x : X} (hx : IsLyapunovStablePt 𝒰 f x) :
    ¬ IsSensitiveToInitialConditions 𝒰 f := by
  rintro ⟨U, hU, hnot⟩; exact hnot x (hx U hU)

/-- On a nonempty space, Lyapunov stability precludes sensitivity to initial conditions. -/
theorem IsLyapunovStable.not_isSensitiveToInitialConditions [Nonempty X]
    {𝒰 : Set (Set (X × X))} {f : X → X} (hf : IsLyapunovStable 𝒰 f) :
    ¬ IsSensitiveToInitialConditions 𝒰 f :=
  (hf (Classical.arbitrary X)).not_isSensitiveToInitialConditions

/-- Lyapunov stability at a single point precludes Auslander--Yorke chaos. -/
theorem IsLyapunovStablePt.not_isAYChaotic {𝒰 : Set (Set (X × X))} {f : X → X} {x : X}
    (hx : IsLyapunovStablePt 𝒰 f x) : ¬ IsAYChaotic 𝒰 f :=
  fun h ↦ hx.not_isSensitiveToInitialConditions h.2

/-- Global Lyapunov stability precludes Auslander--Yorke chaos without assuming `Nonempty X`. -/
theorem IsLyapunovStable.not_isAYChaotic {𝒰 : Set (Set (X × X))} {f : X → X}
    (hf : IsLyapunovStable 𝒰 f) : ¬ IsAYChaotic 𝒰 f := by
  rintro ⟨⟨x, _⟩, hsens⟩; exact (hf x).not_isSensitiveToInitialConditions hsens

/-- Every Devaney-chaotic self-map is Auslander--Yorke chaotic. -/
theorem IsDChaotic.isAYChaotic {𝒰 : Set (Set (X × X))} {f : X → X} (hf : IsDChaotic 𝒰 f) :
    IsAYChaotic 𝒰 f := ⟨hf.1, hf.2.1⟩

end TopologicalQuasiUniform

/-- The set $\mathrm{Asym}(\mathcal{U}, f)$ of asymptotic pairs $(x, y) \in X \times X$. -/
def asymptoticSet (𝒰 : Set (Set (X × X))) (f : X → X) : Set (X × X) :=
  {p : X × X | ∀ U ∈ 𝒰, ∃ n : ℕ, ∀ k ≥ n, (f^[k] p.1, f^[k] p.2) ∈ U}

lemma asymptoticSet_def (𝒰 : Set (Set (X × X))) (f : X → X) :
    asymptoticSet 𝒰 f =
      {p : X × X | ∀ U ∈ 𝒰, ∃ n : ℕ, ∀ k ≥ n, (f^[k] p.1, f^[k] p.2) ∈ U} := rfl

@[simp, grind =]
lemma mem_asymptoticSet_iff {𝒰 : Set (Set (X × X))} {f : X → X} {p : X × X} :
    p ∈ asymptoticSet 𝒰 f ↔ ∀ U ∈ 𝒰, ∃ n : ℕ, ∀ k ≥ n, (f^[k] p.1, f^[k] p.2) ∈ U := Iff.rfl

/-- Cofinite hitting-time characterization of `asymptoticSet`. -/
theorem mem_asymptoticSet_iff_finite_compl_hittingTimes {𝒰 : Set (Set (X × X))} {f : X → X}
    {p : X × X} :
    p ∈ asymptoticSet 𝒰 f ↔
      ∀ U ∈ 𝒰, (Dynamics.hittingTimes (Prod.map f f) {p} U)ᶜ.Finite := by
  rw [mem_asymptoticSet_iff]
  refine forall₂_congr fun U _ ↦ ⟨fun ⟨n, hn⟩ ↦ ?_, fun hfin ↦ ?_⟩
  · refine (Finset.finite_toSet (Finset.range n)).subset fun k hk ↦ ?_
    simp only [Set.mem_compl_iff, Dynamics.hittingTimes_singleton_left,
      Dynamics.mem_returnTimes_iff, iterate_prodMap_apply] at hk
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge; exact hk (hn k (by omega))
  · obtain ⟨n, hn⟩ := hfin.bddAbove
    refine ⟨n + 1, fun k hk ↦ ?_⟩
    by_contra hnot
    have hmem : k ∈ (Dynamics.hittingTimes (Prod.map f f) {p} U)ᶜ := by
      simpa [Dynamics.hittingTimes_singleton_left, iterate_prodMap_apply] using hnot
    have hle : k ≤ n := hn hmem
    omega

/-- The set $\mathrm{Prox}(\mathcal{U}, f)$ of proximal pairs $(x, y) \in X \times X$. -/
def proximalSet (𝒰 : Set (Set (X × X))) (f : X → X) : Set (X × X) :=
  {p : X × X | ∀ U ∈ 𝒰, (Dynamics.hittingTimes (Prod.map f f) {p} U).Infinite}

lemma proximalSet_def (𝒰 : Set (Set (X × X))) (f : X → X) :
    proximalSet 𝒰 f =
      {p : X × X | ∀ U ∈ 𝒰, (Dynamics.hittingTimes (Prod.map f f) {p} U).Infinite} := rfl

@[simp, grind =]
lemma mem_proximalSet_iff {𝒰 : Set (Set (X × X))} {f : X → X} {p : X × X} :
    p ∈ proximalSet 𝒰 f ↔
      ∀ U ∈ 𝒰, (Dynamics.hittingTimes (Prod.map f f) {p} U).Infinite := Iff.rfl

/-- Cofinal characterization of `proximalSet`. -/
theorem mem_proximalSet_iff_forall_ge {𝒰 : Set (Set (X × X))} {f : X → X} {p : X × X} :
    p ∈ proximalSet 𝒰 f ↔
      ∀ U ∈ 𝒰, ∀ n : ℕ, ∃ k ≥ n, (f^[k] p.1, f^[k] p.2) ∈ U := by
  rw [mem_proximalSet_iff]
  refine forall₂_congr fun U _ ↦ ?_
  simp only [Dynamics.hittingTimes_singleton_left, Set.infinite_iff_exists_gt,
    Dynamics.mem_returnTimes_iff, iterate_prodMap_apply]
  refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · rcases h n with ⟨k, hk, hgt⟩; exact ⟨k, hgt.le, hk⟩
  · rcases h (n + 1) with ⟨k, hk, hmem⟩; exact ⟨k, hmem, by omega⟩

/-- The set $\mathrm{SyProx}(\mathcal{U}, f)$ of syndetically proximal pairs
$(x, y) \in X \times X$. -/
def syProximalSet (𝒰 : Set (Set (X × X))) (f : X → X) : Set (X × X) :=
  {p : X × X | ∀ U ∈ 𝒰, Set.IsAddSyndeticSet (Dynamics.hittingTimes (Prod.map f f) {p} U)}

lemma syProximalSet_def (𝒰 : Set (Set (X × X))) (f : X → X) :
    syProximalSet 𝒰 f =
      {p : X × X | ∀ U ∈ 𝒰,
        Set.IsAddSyndeticSet (Dynamics.hittingTimes (Prod.map f f) {p} U)} := rfl

@[simp, grind =]
lemma mem_syProximalSet_iff {𝒰 : Set (Set (X × X))} {f : X → X} {p : X × X} :
    p ∈ syProximalSet 𝒰 f ↔
      ∀ U ∈ 𝒰, Set.IsAddSyndeticSet (Dynamics.hittingTimes (Prod.map f f) {p} U) := Iff.rfl

/-- Interval-window characterization of `syProximalSet`. -/
theorem mem_syProximalSet_iff_Icc {𝒰 : Set (Set (X × X))} {f : X → X} {p : X × X} :
    p ∈ syProximalSet 𝒰 f ↔
      ∀ U ∈ 𝒰, ∃ m : ℕ, ∀ k : ℕ,
        (Set.Icc k (k + m) ∩ Dynamics.hittingTimes (Prod.map f f) {p} U).Nonempty := by
  simp_rw [mem_syProximalSet_iff, isAddSyndeticSet_nat_iff_Icc]

/-- Every asymptotic pair is syndetically proximal. -/
theorem asymptoticSet_subset_syProximalSet (𝒰 : Set (Set (X × X))) (f : X → X) :
    asymptoticSet 𝒰 f ⊆ syProximalSet 𝒰 f := by
  intro p hp U hU
  rw [isAddSyndeticSet_nat_iff_Icc]
  rcases hp U hU with ⟨n, hn⟩
  refine ⟨n, fun k ↦ ⟨k + n, ⟨Nat.le_add_right k n, by omega⟩, ?_⟩⟩
  rw [Dynamics.hittingTimes_singleton_left, Dynamics.mem_returnTimes_iff, iterate_prodMap_apply]
  exact hn (k + n) (Nat.le_add_left n k)

/-- Every syndetically proximal pair is proximal. -/
theorem syProximalSet_subset_proximalSet (𝒰 : Set (Set (X × X))) (f : X → X) :
    syProximalSet 𝒰 f ⊆ proximalSet 𝒰 f := by
  intro p hp U hU
  rcases isAddSyndeticSet_nat_iff_Icc.mp (hp U hU) with ⟨m, hm⟩
  rw [Set.infinite_iff_exists_gt]
  intro n
  rcases hm (n + 1) with ⟨a, ⟨hna, _⟩, ha⟩
  exact ⟨a, ha, by omega⟩

end QuasiUniformAndProximal

end Papers.arxiv_2601_15264
