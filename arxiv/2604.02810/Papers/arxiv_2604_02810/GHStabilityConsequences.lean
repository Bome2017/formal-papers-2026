module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Crisóstomo Parejas and Richard Javier
   Cubas Becerra, "Invariant measures with full support and approximation by zero-entropy systems
   in the $C^0$-Gromov--Hausdorff topology", arXiv:2604.02810 (v1),
   https://arxiv.org/abs/2604.02810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02810.ZeroEntropyApproximation
public import Papers.arxiv_2604_02810.BernoulliShiftStability

import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

/-!
# Density of Periodic Points, Obstructions to $GH$ Stability, and Entropy Non-Stability

This module formalizes Sections 4.2--4.4 and Section 5 (together with Introduction Theorem 1.2)
of Jorge Crisóstomo and Richard Cubas (`arXiv:2604.02810v1`) under standard Lean axioms, along
with concrete intended-domain instantiations on the two-sided binary Bernoulli shift and irrational
circle rotation:

- **Section 4.2 (Periodicity transfer and density of periodic points)**: semiconjugacy invariance
  of periodic points (`mem_periodicPts_of_semiconj`), a general density criterion from periodic
  $C^0$-Gromov--Hausdorff approximations
  (`closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_periodic_approx`), and the proof
  that every topologically $GH$-stable homeomorphism admitting an invariant Borel probability
  measure with full support has dense periodic points
  (`closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_full_support`).
- **Section 4.3 (Obstruction for minimal homeomorphisms)**: equivalence of
  `Dynamics.IsMinimalSubset` on `Set.univ` with two-sided invariance on compact Hausdorff spaces
  (`isMinimalSubset_univ_iff_forall_isClosed_image_eq`), absence of periodic points for minimal
  maps on infinite $T_1$ spaces (`periodicPts_eq_empty_of_isMinimal`), and the proof via
  Krylov--Bogolyubov (`MeasureTheory.exists_measurePreserving_probabilityMeasure`) that no minimal
  homeomorphism of an infinite compact metric space can be topologically $GH$-stable
  (`not_isTopologicallyGHStable_of_isMinimal`).
- **Section 4.4 (Invariant measures with full support and transitive $GH$-stable systems)**:
  construction of a weighted sum of periodic-orbit averages giving an invariant Borel probability
  measure of full support from dense periodic points
  (`exists_invariant_probMeasure_full_support_of_closure_periodicPts_eq_univ`), density of periodic
  points (`closure_periodicPts_eq_univ_of_isTopologicallyTransitive_of_isTopologicallyGHStable`),
  automatic existence of full-support invariant probability measures, and zero-entropy
  $C^0$-Gromov--Hausdorff approximation
  (`exists_c0GH_lt_and_coverEntropy_zero_of_isTopologicallyTransitive_of_isTopologicallyGHStable`).
- **Section 5 (Entropy non-stability in $d_{GH^0}$ and intended-domain witnesses)**: witness to
  topological entropy non-stability under $d_{GH^0}$ perturbations within the class of transitive,
  topologically $GH$-stable homeomorphisms with full-support invariant measures
  (`exists_positive_coverEntropy_full_support_c0GH_approx_zero`), together with concrete
  instantiations for `Dynamics.twoSidedShift Bool` (`closure_periodicPts_twoSidedShift_bool`,
  `exists_c0GH_lt_and_coverEntropy_zero_twoSidedShift_bool`) and `irrationalCircleRotation`
  (`not_isTopologicallyGHStable_irrationalCircleRotation`).

## Main declarations

- `mem_periodicPts_of_semiconj`,
  `closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_periodic_approx`,
  `closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_full_support`,
  `dense_periodicPts_of_isTopologicallyGHStable_of_full_support`,
  `closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_measure_full_support`,
  `dense_periodicPts_of_isTopologicallyGHStable_of_measure_full_support`
- `isMinimalSubset_univ_iff_forall_isClosed_image_eq`,
  `periodicPts_eq_empty_of_isMinimal`,
  `not_isTopologicallyGHStable_of_isMinimal`,
  `not_isTopologicallyGHStable_of_forall_isClosed_image_eq`
-  `exists_invariant_probMeasure_full_support_of_closure_periodicPts_eq_univ`,
  `exists_invariant_probMeasure_full_support_of_dense_periodicPts`,
  `closure_periodicPts_eq_univ_of_transitive_of_isTopologicallyGHStable`,
  `dense_periodicPts_of_transitive_of_isTopologicallyGHStable`,
  `exists_invariant_probMeasure_full_support_of_transitive_of_isTopologicallyGHStable`,
  `exists_c0GH_lt_and_coverEntropy_zero_of_transitive_of_isTopologicallyGHStable`,
  `isC0GHApproximatedBy_zeroEntropy_of_transitive_of_isTopologicallyGHStable`
- `exists_positive_coverEntropy_full_support_c0GH_approx_zero`,
  `closure_periodicPts_twoSidedShift_bool`,
  `exists_c0GH_lt_and_coverEntropy_zero_twoSidedShift_bool`,
  `not_isTopologicallyGHStable_irrationalCircleRotation`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.02810v1`, Introduction
Theorem 1.2, Sections 4.2--4.4, and Section 5):

- Section 4.2, Theorem 4.2 & Intro Theorem 1.2 (lines 96--101,
  663--740): `mem_periodicPts_of_semiconj`,
  `closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_periodic_approx`,
  `closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_full_support`,
  `dense_periodicPts_of_isTopologicallyGHStable_of_full_support`,
  `closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_measure_full_support`.
- Section 4.3, Corollary 4.3 (`\label{cor:minimal_not_GHstable}`, lines 744--763):
  `isMinimalSubset_univ_iff_forall_isClosed_image_eq`, `periodicPts_eq_empty_of_isMinimal`,
  `not_isTopologicallyGHStable_of_isMinimal`,
  `not_isTopologicallyGHStable_of_forall_isClosed_image_eq`.
- Section 4.4, Lemma 4.4 (`\label{lem:denseperiodic_fullsupport}`, lines 765--830):
  `exists_invariant_probMeasure_full_support_of_closure_periodicPts_eq_univ`.
- Section 4.4, Cubas transitive periodic-density theorem (line 839):
  `closure_periodicPts_eq_univ_of_transitive_of_isTopologicallyGHStable`.
- Section 4.4, Proposition 4.5 (`\label{prop:transitive_full_support_GH}`, lines 834--844):
  `exists_invariant_probMeasure_full_support_of_transitive_of_isTopologicallyGHStable`.
- Section 4.4, Corollary 4.6 (`\label{cor:transitive_GH_zero_entropy}`, lines 848--859):
  `exists_c0GH_lt_and_coverEntropy_zero_of_transitive_of_isTopologicallyGHStable`,
  `isC0GHApproximatedBy_zeroEntropy_of_transitive_of_isTopologicallyGHStable`.
- Section 5 (entropy non-stability in $d_{GH^0}$, line 865 & Intro line 92) and intended-domain
  instantiations: `exists_positive_coverEntropy_full_support_c0GH_approx_zero`,
  `closure_periodicPts_twoSidedShift_bool`,
  `exists_c0GH_lt_and_coverEntropy_zero_twoSidedShift_bool`,
  `not_isTopologicallyGHStable_irrationalCircleRotation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02810

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

universe u

/-! ### Section 4.2: Periodicity transfer and density of periodic points -/

section DensityOfPeriodicPoints

/-- Semiconjugacy preserves periodic points: if `h ∘ g = f ∘ h` and `y` is periodic for `g`,
then `h y` is periodic for `f`. -/
theorem mem_periodicPts_of_semiconj {X : Type*} {Y : Type*} {f : X → X} {g : Y → Y}
    {h : Y → X} (hsem : Function.Semiconj h g f) {y : Y} (hy : y ∈ Function.periodicPts g) :
    h y ∈ Function.periodicPts f :=
  hsem.mapsTo_periodicPts hy

/-- General periodicity-density principle under $GH$ topological stability: if a topologically
$GH$-stable homeomorphism $f : X \simeq_t X$ of a compact metric space can be approximated
arbitrarily closely in $d_{GH^0}$ by homeomorphisms all of whose points are periodic, then
$\overline{\mathrm{Per}(f)} = X$. -/
theorem closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_periodic_approx {X : Type u}
    [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hf : IsTopologicallyGHStable f)
    (happrox : ∀ η > 0, ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y)
      (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < η ∧ ∀ y : Y, y ∈ Function.periodicPts (⇑g)) :
    closure (Function.periodicPts (⇑f)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨η, hη, hstab⟩ := isTopologicallyGHStable_iff.mp hf ε hε
  obtain ⟨Y, instM, instC, instN, g, hgh, hper⟩ := happrox η hη
  let _ : MetricSpace Y := instM
  let _ : CompactSpace Y := instC
  let _ : Nonempty Y := instN
  obtain ⟨h, hh_iso, hh_semi⟩ := hstab Y g hgh
  obtain ⟨y, hy_dist⟩ := hh_iso.exists_dist_lt x
  exact ⟨h y, mem_periodicPts_of_semiconj hh_semi (hper y), hy_dist⟩

/-- Every topologically $GH$-stable homeomorphism $f : X \simeq_t X$ of a compact metric space
admitting an invariant Borel probability measure with full support has dense periodic points:
$\overline{\mathrm{Per}(f)} = X$. -/
theorem closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_full_support {X : Type u}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X}
    (hf : IsTopologicallyGHStable f)
    (hμ : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ) :
    closure (Function.periodicPts (⇑f)) = Set.univ := by
  refine closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_periodic_approx hf
    fun η hη ↦ ?_
  obtain ⟨Y, instM, instC, instN, _, g, hgh, hper, _⟩ :=
    exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support f hμ hη
  exact ⟨Y, instM, instC, instN, g, hgh, hper⟩

/-- Density formulation of periodic-point density under $GH$ topological stability and an
invariant Borel probability measure of full support. -/
theorem dense_periodicPts_of_isTopologicallyGHStable_of_full_support {X : Type u}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X}
    (hf : IsTopologicallyGHStable f)
    (hμ : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ) :
    Dense (Function.periodicPts (⇑f)) :=
  dense_iff_closure_eq.mpr
    (closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_full_support hf hμ)

/-- Measure-argument wrapper for periodic-point density under $GH$ topological stability and an
explicit invariant Borel probability measure $\mu$ with $\mathrm{supp}(\mu) = X$. -/
theorem closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_measure_full_support {X : Type u}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X}
    (hf : IsTopologicallyGHStable f) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ_inv : MeasurePreserving (⇑f) μ μ) (hμ_supp : μ.support = Set.univ) :
    closure (Function.periodicPts (⇑f)) = Set.univ :=
  closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_full_support hf
    ⟨μ, inferInstance, hμ_inv, hμ_supp⟩

/-- Measure-argument density wrapper for periodic points under $GH$ topological stability and an
explicit invariant Borel probability measure $\mu$ with $\mathrm{supp}(\mu) = X$. -/
theorem dense_periodicPts_of_isTopologicallyGHStable_of_measure_full_support {X : Type u}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X}
    (hf : IsTopologicallyGHStable f) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ_inv : MeasurePreserving (⇑f) μ μ) (hμ_supp : μ.support = Set.univ) :
    Dense (Function.periodicPts (⇑f)) :=
  dense_iff_closure_eq.mpr
    (closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_measure_full_support
      hf μ hμ_inv hμ_supp)

end DensityOfPeriodicPoints

/-! ### Section 4.3: Obstruction to $GH$ topological stability for minimal homeomorphisms -/

section MinimalObstruction

/-- On a nonempty compact Hausdorff space $X$, global forward minimality
`Dynamics.IsMinimalSubset (⇑f) Set.univ` of a homeomorphism $f : X \simeq_t X$ is equivalent to
having no proper nonempty closed strictly $f$-invariant ($f(K) = K$) subset. -/
theorem isMinimalSubset_univ_iff_forall_isClosed_image_eq {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] (f : X ≃ₜ X) :
    Dynamics.IsMinimalSubset (⇑f) Set.univ ↔
      ∀ K : Set X, K.Nonempty → IsClosed K → ⇑f '' K = K → K = Set.univ := by
  constructor
  · intro hmin K hKne hKcl hKeq
    exact hmin.eq_of_subset (Set.subset_univ K) hKne hKcl
      (Set.mapsTo_iff_image_subset.mpr hKeq.subset)
  · intro h
    refine Dynamics.isMinimalSubset_iff.mpr
      ⟨Set.univ_nonempty, isClosed_univ, Set.mapsTo_univ _ _, ?_⟩
    intro K _ hKne hKcl hKinv
    let K_seq : ℕ → Set X := fun n ↦ (⇑f)^[n] '' K
    let K_inf : Set X := ⋂ n : ℕ, K_seq n
    have hK_anti : ∀ n : ℕ, K_seq (n + 1) ⊆ K_seq n := fun n _ ⟨x, hxK, hxeq⟩ ↦ by
      rw [← hxeq, Function.iterate_succ_apply]
      exact ⟨f x, hKinv hxK, rfl⟩
    have hK_ne : ∀ n : ℕ, (K_seq n).Nonempty := fun n ↦ hKne.image ((⇑f)^[n])
    have hK_cpt : ∀ n : ℕ, IsCompact (K_seq n) :=
      fun n ↦ hKcl.isCompact.image (f.continuous.iterate n)
    have hK_cl : ∀ n : ℕ, IsClosed (K_seq n) := fun n ↦ (hK_cpt n).isClosed
    have hKinf_ne : K_inf.Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        K_seq hK_anti hK_ne (hK_cpt 0) hK_cl
    have hKinf_cl : IsClosed K_inf := isClosed_iInter hK_cl
    have hKinf_eq : ⇑f '' K_inf = K_inf := by
      have himg : ⇑f '' K_inf = ⋂ n : ℕ, K_seq (n + 1) := by
        rw [Set.image_iInter f.bijective]
        refine iInter_congr fun n ↦ ?_
        dsimp only [K_seq]
        rw [← Set.image_comp, ← Function.iterate_succ']
      rw [himg]
      refine Subset.antisymm (fun x hx ↦ Set.mem_iInter.mpr fun n ↦ ?_)
        (fun x hx ↦ Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mp hx (n + 1))
      cases n with
      | zero => exact hK_anti 0 (Set.mem_iInter.mp hx 0)
      | succ k => exact Set.mem_iInter.mp hx k
    have hKinf_univ : K_inf = Set.univ := h K_inf hKinf_ne hKinf_cl hKinf_eq
    have hKinf_sub : K_inf ⊆ K := by
      simpa only [K_seq, Function.iterate_zero, Set.image_id] using Set.iInter_subset K_seq 0
    exact Set.eq_univ_iff_forall.mpr fun x ↦ hKinf_sub (hKinf_univ ▸ Set.mem_univ x)

/-- A continuous map $f : X \to X$ on an infinite $T_1$ topological space with
`Dynamics.IsMinimalSubset f Set.univ` has no periodic points. -/
theorem periodicPts_eq_empty_of_isMinimal {X : Type u} [TopologicalSpace X] [T1Space X]
    [Infinite X] {f : X → X} (hf : Continuous f) (hmin : Dynamics.IsMinimalSubset f Set.univ) :
    Function.periodicPts f = ∅ := by
  classical
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨m, hm_pos, hm_per⟩ := Function.mem_periodicPts.mp hp
  let orbFin : Finset X := (Finset.range m).image fun k ↦ f^[k] p
  have hsub : Set.range (fun n : ℕ ↦ f^[n] p) ⊆ (orbFin : Set X) := by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [← hm_per.iterate_mod_apply n]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨n % m, Finset.mem_range.mpr (Nat.mod_lt n hm_pos), rfl⟩)
  have hfin_orb : (Set.range fun n : ℕ ↦ f^[n] p).Finite := orbFin.finite_toSet.subset hsub
  have hcl_orb : closure (Set.range fun n : ℕ ↦ f^[n] p) = Set.range fun n : ℕ ↦ f^[n] p :=
    hfin_orb.isClosed.closure_eq
  have horb_univ : Set.range (fun n : ℕ ↦ f^[n] p) = Set.univ := by
    rw [← hcl_orb]
    exact hmin.closure_orbit_eq hf (Set.mem_univ p)
  exact Set.infinite_univ (horb_univ ▸ hfin_orb)

/-- No minimal homeomorphism of an infinite compact metric space can be topologically
$GH$-stable. -/
theorem not_isTopologicallyGHStable_of_isMinimal {X : Type u} [MetricSpace X] [CompactSpace X]
    [Infinite X] {f : X ≃ₜ X} (hmin : Dynamics.IsMinimalSubset (⇑f) Set.univ) :
    ¬ IsTopologicallyGHStable f := by
  intro hf
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, hμ_mp, -, hμ_prob⟩ := MeasureTheory.exists_measurePreserving_probabilityMeasure
    f.continuous
  let _ : IsProbabilityMeasure μ := hμ_prob
  have hsupp_ne : μ.support.Nonempty := μ.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hsupp_cl : IsClosed μ.support := μ.isClosed_support
  have hsupp_inv : Set.MapsTo (⇑f) μ.support μ.support :=
    mapsTo_support_of_measurePreserving f.continuous hμ_mp
  have hsupp_univ : μ.support = Set.univ :=
    hmin.eq_of_subset (Set.subset_univ _) hsupp_ne hsupp_cl hsupp_inv
  have hcl : closure (Function.periodicPts (⇑f)) = Set.univ :=
    closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_full_support hf
      ⟨μ, hμ_prob, hμ_mp, hsupp_univ⟩
  have hempty : Function.periodicPts (⇑f) = ∅ :=
    periodicPts_eq_empty_of_isMinimal f.continuous hmin
  rw [hempty, closure_empty] at hcl
  exact Set.empty_ne_univ hcl

/-- Two-sided minimality formulation of the obstruction to $GH$ topological stability: if $f$ is
a homeomorphism of an infinite compact metric space admitting no proper nonempty closed
$f$-invariant ($f(K) = K$) subset, then $f$ is not topologically $GH$-stable. -/
theorem not_isTopologicallyGHStable_of_forall_isClosed_image_eq {X : Type u} [MetricSpace X]
    [CompactSpace X] [Infinite X] {f : X ≃ₜ X}
    (hmin : ∀ K : Set X, K.Nonempty → IsClosed K → ⇑f '' K = K → K = Set.univ) :
    ¬ IsTopologicallyGHStable f :=
  not_isTopologicallyGHStable_of_isMinimal
    ((isMinimalSubset_univ_iff_forall_isClosed_image_eq f).mpr hmin)

end MinimalObstruction

/-! ### Section 4.4: Invariant measures with full support and transitive $GH$-stable systems -/

section TransitiveFullSupport

private noncomputable def periodicOrbitMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (f : X ≃ₜ X) (p : X) (m : ℕ) : Measure X :=
  ((m : ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.range m, Measure.dirac ((⇑f)^[k] p)

private lemma isProbabilityMeasure_periodicOrbitMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (f : X ≃ₜ X) (p : X) {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (periodicOrbitMeasure f p m) := by
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.range n, Measure.dirac ((⇑f)^[k] p)) Set.univ = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_apply, ih,
        Measure.dirac_apply_of_mem (Set.mem_univ _), Nat.cast_succ]
  refine ⟨?_⟩
  rw [periodicOrbitMeasure, smul_apply, hsum m, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)

private lemma measurePreserving_periodicOrbitMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X) {p : X} {m : ℕ} (hm : 0 < m)
    (hp : Function.IsPeriodicPt (⇑f) m p) :
    MeasurePreserving (⇑f) (periodicOrbitMeasure f p m) (periodicOrbitMeasure f p m) := by
  refine ⟨f.continuous.measurable, ?_⟩
  rw [periodicOrbitMeasure, Measure.map_smul _ f.continuous.measurable.aemeasurable,
    Measure.map_finset_sum f.continuous.measurable.aemeasurable]
  congr 1
  have hdirac : ∀ k : ℕ,
      (Measure.dirac ((⇑f)^[k] p)).map (⇑f) = Measure.dirac ((⇑f)^[k + 1] p) := fun k ↦ by
    ext s hs
    classical
    rw [Measure.map_apply f.continuous.measurable hs,
      Measure.dirac_apply' _ (f.continuous.measurable hs), Measure.dirac_apply' _ hs,
      Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, Function.iterate_succ_apply',
      Pi.one_apply, Pi.one_apply]
  simp_rw [hdirac]
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hm', Finset.sum_range_succ, Finset.sum_range_succ']
  have hper : (⇑f)^[m' + 1] p = p := by
    rw [← Nat.succ_eq_add_one, ← hm', hp.eq]
  rw [Function.iterate_zero, id_eq, hper, add_comm]

private lemma inv_le_periodicOrbitMeasure_open {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (f : X ≃ₜ X) {p : X} {m : ℕ} (hm : 0 < m) {U : Set X} (hpU : p ∈ U) :
    (m : ℝ≥0∞)⁻¹ ≤ periodicOrbitMeasure f p m U := by
  have hle : Measure.dirac p ≤ ∑ k ∈ Finset.range m, Measure.dirac ((⇑f)^[k] p) := by
    have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr hm
    simpa only [Function.iterate_zero, id_eq] using
      Finset.single_le_sum (f := fun k ↦ Measure.dirac ((⇑f)^[k] p)) (fun _ _ ↦ bot_le) h0
  calc
    (m : ℝ≥0∞)⁻¹ = (m : ℝ≥0∞)⁻¹ * Measure.dirac p U := by
      rw [Measure.dirac_apply_of_mem hpU, mul_one]
    _ ≤ (m : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range m, Measure.dirac ((⇑f)^[k] p)) U :=
      mul_le_mul_right (hle U) (m : ℝ≥0∞)⁻¹
    _ = periodicOrbitMeasure f p m U := rfl

/-- If a homeomorphism $f : X \simeq_t X$ of a nonempty compact metric space has dense periodic
points, $\overline{\mathrm{Per}(f)} = X$, then $f$ admits an invariant Borel probability measure
with full support. -/
theorem exists_invariant_probMeasure_full_support_of_closure_periodicPts_eq_univ {X : Type u}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (f : X ≃ₜ X) (hper : closure (Function.periodicPts (⇑f)) = Set.univ) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ := by
  have hd : Dense (Function.periodicPts (⇑f)) := dense_iff_closure_eq.mpr hper
  obtain ⟨S, hS_sub, hS_count, hS_dense⟩ := hd.exists_countable_dense_subset
  obtain ⟨x₀, -, hx₀S⟩ := hS_dense.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨p, hp_range⟩ := hS_count.exists_eq_range ⟨x₀, hx₀S⟩
  have hp_per : ∀ n : ℕ, p n ∈ Function.periodicPts (⇑f) :=
    fun n ↦ hS_sub (hp_range ▸ Set.mem_range_self n)
  have hp_dense : DenseRange p := by
    simpa only [DenseRange, ← hp_range] using hS_dense
  let m : ℕ → ℕ := fun n ↦ Function.minimalPeriod (⇑f) (p n)
  have hm_pos : ∀ n : ℕ, 0 < m n :=
    fun n ↦ Function.minimalPeriod_pos_of_mem_periodicPts (hp_per n)
  have hm_per : ∀ n : ℕ, Function.IsPeriodicPt (⇑f) (m n) (p n) :=
    fun n ↦ Function.isPeriodicPt_minimalPeriod (⇑f) (p n)
  let μ_seq : ℕ → Measure X := fun n ↦ periodicOrbitMeasure f (p n) (m n)
  have hprob_seq : ∀ n : ℕ, IsProbabilityMeasure (μ_seq n) :=
    fun n ↦ isProbabilityMeasure_periodicOrbitMeasure f (p n) (hm_pos n)
  have hmp_seq : ∀ n : ℕ, MeasurePreserving (⇑f) (μ_seq n) (μ_seq n) :=
    fun n ↦ measurePreserving_periodicOrbitMeasure f (hm_pos n) (hm_per n)
  let μ : Measure X := Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • μ_seq n
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ n : ℕ, (((1 / 2 : ℝ≥0∞) ^ (n + 1)) • μ_seq n) Set.univ =
        (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
      have _ := hprob_seq n
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    simp_rw [hterm, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (Ne.symm (NeZero.ne' 2)) (ENNReal.ofNat_ne_top)
  have hμ_mp : MeasurePreserving (⇑f) μ μ := by
    refine ⟨f.continuous.measurable, ?_⟩
    rw [Measure.map_sum f.continuous.measurable.aemeasurable]
    refine Measure.sum_congr fun n ↦ ?_
    rw [Measure.map_smul _ f.continuous.measurable.aemeasurable, (hmp_seq n).map_eq]
  have hμ_supp : μ.support = Set.univ := by
    refine (support_eq_univ_iff_isOpenPosMeasure μ).mpr ⟨fun U hU hUne ↦ ?_⟩
    obtain ⟨n₀, hn₀⟩ := hp_dense.exists_mem_open hU hUne
    have hle : ((1 / 2 : ℝ≥0∞) ^ (n₀ + 1)) • μ_seq n₀ ≤ μ :=
      Measure.le_sum (fun n ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • μ_seq n) n₀
    have hpos_term : 0 < (((1 / 2 : ℝ≥0∞) ^ (n₀ + 1)) • μ_seq n₀) U := by
      rw [smul_apply, smul_eq_mul]
      refine ENNReal.mul_pos (pow_ne_zero _ (by simp)) ?_
      have hpos_seq : 0 < μ_seq n₀ U :=
        (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (m n₀))).trans_le
          (inv_le_periodicOrbitMeasure_open f (hm_pos n₀) hn₀)
      exact hpos_seq.ne'
    exact (hpos_term.trans_le (hle U)).ne'
  exact ⟨μ, hμ_prob, hμ_mp, hμ_supp⟩

/-- Dense-periodic-points wrapper for producing an invariant Borel probability measure with full
support. -/
theorem exists_invariant_probMeasure_full_support_of_dense_periodicPts {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X)
    (hdense : Dense (Function.periodicPts (⇑f))) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ :=
  exists_invariant_probMeasure_full_support_of_closure_periodicPts_eq_univ f hdense.closure_eq

/-- Every topologically transitive and topologically $GH$-stable homeomorphism $f : X \simeq_t X$
of a nonempty compact metric space has dense periodic points: $\overline{\mathrm{Per}(f)} = X$. -/
theorem closure_periodicPts_eq_univ_of_transitive_of_isTopologicallyGHStable
    {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] {f : X ≃ₜ X}
    (htrans : Dynamics.IsTopologicallyTransitive (⇑f)) (hstab : IsTopologicallyGHStable f) :
    closure (Function.periodicPts (⇑f)) = Set.univ := by
  refine closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_periodic_approx hstab
    fun η hη ↦ ?_
  obtain ⟨Y, instM, instC, instN, _, g, hgh, hper, _⟩ :=
    exists_c0GH_lt_and_periodic_of_isTopologicallyTransitive f htrans hη
  exact ⟨Y, instM, instC, instN, g, hgh, hper⟩

/-- Density formulation for periodic points of a topologically transitive and topologically
$GH$-stable homeomorphism of a nonempty compact metric space. -/
theorem dense_periodicPts_of_transitive_of_isTopologicallyGHStable {X : Type u}
    [MetricSpace X] [CompactSpace X] [Nonempty X] {f : X ≃ₜ X}
    (htrans : Dynamics.IsTopologicallyTransitive (⇑f)) (hstab : IsTopologicallyGHStable f) :
    Dense (Function.periodicPts (⇑f)) :=
  dense_iff_closure_eq.mpr
    (closure_periodicPts_eq_univ_of_transitive_of_isTopologicallyGHStable htrans hstab)

/-- Every topologically transitive and topologically $GH$-stable homeomorphism of a nonempty
compact metric space admits an invariant Borel probability measure with full support. -/
theorem exists_invariant_probMeasure_full_support_of_transitive_of_isTopologicallyGHStable
    {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (f : X ≃ₜ X) (htrans : Dynamics.IsTopologicallyTransitive (⇑f))
    (hstab : IsTopologicallyGHStable f) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ :=
  exists_invariant_probMeasure_full_support_of_closure_periodicPts_eq_univ f
    (closure_periodicPts_eq_univ_of_transitive_of_isTopologicallyGHStable htrans hstab)

/-- Every topologically transitive and topologically $GH$-stable homeomorphism of a nonempty
compact metric space can be approximated arbitrarily closely in $d_{GH^0}$ by a homeomorphism
with zero topological entropy. -/
theorem exists_c0GH_lt_and_coverEntropy_zero_of_transitive_of_isTopologicallyGHStable
    {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] (f : X ≃ₜ X)
    (htrans : Dynamics.IsTopologicallyTransitive (⇑f)) (hstab : IsTopologicallyGHStable f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < δ ∧ Dynamics.coverEntropy (⇑g) Set.univ = 0 := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact exists_c0GH_lt_and_coverEntropy_zero_of_full_support f
    (exists_invariant_probMeasure_full_support_of_transitive_of_isTopologicallyGHStable
      f htrans hstab)
    hδ

/-- Sequential $C^0$-Gromov--Hausdorff approximation by zero-entropy homeomorphisms for any
topologically transitive and topologically $GH$-stable homeomorphism of a nonempty compact metric
space. -/
theorem isC0GHApproximatedBy_zeroEntropy_of_transitive_of_isTopologicallyGHStable
    {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] (f : X ≃ₜ X)
    (htrans : Dynamics.IsTopologicallyTransitive (⇑f)) (hstab : IsTopologicallyGHStable f) :
    IsC0GHApproximatedBy
      {M : CompactMetricMap.{u} |
        (∃ e : M.Carrier ≃ₜ M.Carrier, M.toContinuousMap = (e : C(M.Carrier, M.Carrier))) ∧
          Dynamics.coverEntropy M.toContinuousMap Set.univ = 0}
      (⇑f) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact isC0GHApproximatedBy_zeroEntropyHomeomorphs_of_full_support f
    (exists_invariant_probMeasure_full_support_of_transitive_of_isTopologicallyGHStable
      f htrans hstab)

end TransitiveFullSupport

/-! ### Section 5: Entropy non-stability in $d_{GH^0}$ and intended-domain instantiations -/

section Section5AndInstantiations

section BernoulliShiftInstantiations

attribute [local instance] Dynamics.twoSidedShiftMetricSpace

/-- Witness to topological entropy non-stability under $d_{GH^0}$ perturbations: there exist an
infinite compact metric Borel space $X$, a topologically transitive and topologically $GH$-stable
homeomorphism $f : X \simeq_t X$, and an $f$-invariant Borel probability measure $\mu$ of full
support such that $h_{\mathrm{top}}(f) > 0$, while for every $\delta > 0$ there exist a nonempty
finite compact metric space $Y$ and a periodic homeomorphism $g : Y \simeq_t Y$ with
$d_{GH^0}(f, g) < \delta$ and $h_{\mathrm{top}}(g) = 0$. -/
theorem exists_positive_coverEntropy_full_support_c0GH_approx_zero :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Infinite X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (f : X ≃ₜ X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ),
      Dynamics.IsTopologicallyTransitive (⇑f) ∧
      IsTopologicallyGHStable f ∧
      MeasurePreserving (⇑f) μ μ ∧
      μ.support = Set.univ ∧
      Dynamics.coverEntropy (⇑f) Set.univ > 0 ∧
      ∀ δ > 0, ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y)
        (_ : Finite Y) (g : Y ≃ₜ Y),
        c0GromovHausdorffDist (⇑f) (⇑g) < δ ∧
          (∀ y : Y, y ∈ Function.periodicPts (⇑g)) ∧
          Dynamics.coverEntropy (⇑g) Set.univ = 0 := by
  refine ⟨ℤ → Bool, Dynamics.twoSidedShiftMetricSpace Bool, inferInstance,
    infinite_twoSidedShift_bool, inferInstance, inferInstance, Dynamics.twoSidedShift Bool,
    fairBernoulliMeasure, inferInstance, isTopologicallyTransitive_twoSidedShift_bool,
    isTopologicallyGHStable_twoSidedShift_bool,
    measurePreserving_twoSidedShift_fairBernoulliMeasure, support_fairBernoulliMeasure,
    coverEntropy_twoSidedShift_bool_pos, fun δ hδ ↦ ?_⟩
  exact exists_c0GH_lt_and_periodic_and_coverEntropy_zero_of_full_support
    (Dynamics.twoSidedShift Bool)
    ⟨fairBernoulliMeasure, inferInstance, measurePreserving_twoSidedShift_fairBernoulliMeasure,
      support_fairBernoulliMeasure⟩
    hδ

/-- The two-sided binary Bernoulli shift `Dynamics.twoSidedShift Bool` has dense periodic points
in `ℤ → Bool`. -/
theorem closure_periodicPts_twoSidedShift_bool :
    closure (Function.periodicPts (⇑(Dynamics.twoSidedShift Bool))) = Set.univ :=
  closure_periodicPts_eq_univ_of_isTopologicallyGHStable_of_measure_full_support
    isTopologicallyGHStable_twoSidedShift_bool fairBernoulliMeasure
    measurePreserving_twoSidedShift_fairBernoulliMeasure support_fairBernoulliMeasure

/-- The two-sided binary Bernoulli shift `Dynamics.twoSidedShift Bool` admits arbitrarily close
$C^0$-Gromov--Hausdorff approximations by zero-entropy homeomorphisms. -/
theorem exists_c0GH_lt_and_coverEntropy_zero_twoSidedShift_bool {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑(Dynamics.twoSidedShift Bool)) (⇑g) < δ ∧
        Dynamics.coverEntropy (⇑g) Set.univ = 0 :=
  exists_c0GH_lt_and_coverEntropy_zero_of_transitive_of_isTopologicallyGHStable
    (Dynamics.twoSidedShift Bool) isTopologicallyTransitive_twoSidedShift_bool
    isTopologicallyGHStable_twoSidedShift_bool hδ

end BernoulliShiftInstantiations

/-- The irrational circle rotation `irrationalCircleRotation` on `AddCircle (1 : ℝ)` is not
topologically $GH$-stable. -/
theorem not_isTopologicallyGHStable_irrationalCircleRotation :
    ¬ IsTopologicallyGHStable irrationalCircleRotation := by
  have _ : Infinite (AddCircle (1 : ℝ)) := infinite_addCircle_one
  exact not_isTopologicallyGHStable_of_isMinimal isMinimalSubset_univ_irrationalCircleRotation

end Section5AndInstantiations

end Papers.arxiv_2604_02810
