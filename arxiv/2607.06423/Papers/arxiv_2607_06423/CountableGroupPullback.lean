module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alonso Castillo-Ramirez, Luguis De Los
   Santos Baños, "Topological Dynamics of Pullback Maps on Full Shifts", arXiv:2607.06423,
   https://arxiv.org/abs/2607.06423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2607_06423.Pullback

/-!
# Pullback Dynamics over Countable Groups

This module formalizes the topological dynamics of pullback maps `pullback φ : (G → A) → (G → A)`
induced by group endomorphisms `φ : G →* G`, covering the exhaustion-contraction characterization
of pointwise eventual periodicity, the countable-group equicontinuity vs. cofinite-sensitivity
dichotomy, the explicit `GL₂(ℚ)` example, the finite-escape characterization of topological mixing
on invariant identity components, and the concrete witness separating cofinite sensitivity from
componentwise topological mixing.

## Main declarations

* `forall_isEventuallyPeriodicUnder_iff_exists_exhaustion_contraction`: every `g : G` is
  eventually periodic under `φ` if and only if some exhaustion makes `pullback φ` non-expansive.
* `tfae_not_isEventuallyPeriodicUnder_equicontinuousPts_isCofinitelySensitive`: equivalence among
  having a non-eventually-periodic element, having no equicontinuous points, and being cofinitely
  sensitive for any exhaustion `E`.
* `equicontinuous_pullback_iff_forall_isEventuallyPeriodicUnder`,
  `equicontinuous_pullback_iff_not_isCofinitelySensitive`: global equicontinuity characterizations
  over countable groups.
* `exampleMatrix`, `exampleMatrix_det`, `isUnit_exampleMatrix_det`, `exampleMatrixAddEquiv`,
  `exampleMatrixMulHom`, `not_isEventuallyPeriodicUnder_exampleMatrixMulHom`,
  `isCofinitelySensitive_pullback_exampleMatrixMulHom`,
  `exists_exhaustion_isCofinitelySensitive_pullback_exampleMatrixMulHom`: concrete cofinitely
  sensitive pullback induced by a `2 × 2` rational matrix.
* `forall_ne_one_not_isEventuallyPeriodicUnder_iff_finiteEscape`: finite-escape characterization of
  having no nontrivial eventually periodic elements.
* `isTopologicallyMixing_restrictPullback_iff`,
  `forall_isTopologicallyMixing_restrictPullback_iff`,
  `forall_isPosTopologicallyTransitive_restrictPullback_of_no_periodic`: characterization of
  topological mixing (and sufficient condition for positive topological transitivity) on invariant
  identity fibers `idFiber A G c`.
* `sepGroup`, `sepEnd`, `not_isEventuallyPeriodicUnder_sepEnd`, `isPeriodicUnder_sepEnd_snd`,
  `isCofinitelySensitive_pullback_sepEnd`, `not_isTopologicallyMixing_restrictPullback_sepEnd`,
  `exists_exhaustion_isCofinitelySensitive_and_not_isTopologicallyMixing_sepEnd`:
  concrete witness on `Multiplicative ℤ × Multiplicative (ZMod 2)` separating cofinite sensitivity
  of `pullback` from topological mixing on every identity component.

## Source correspondence

Corresponds to Section 4 of
`paper_ver7.tex`:

* `\label{lem:eventual-periodic-contraction}`:
  `forall_isEventuallyPeriodicUnder_iff_exists_exhaustion_contraction`.
* `\label{thm:general-dichotomy}`:
  `tfae_not_isEventuallyPeriodicUnder_equicontinuousPts_isCofinitelySensitive`,
  `equicontinuous_pullback_iff_forall_isEventuallyPeriodicUnder`,
  `equicontinuous_pullback_iff_not_isCofinitelySensitive`.
* `\label{ex:matrix}`: `exampleMatrix`, `exampleMatrix_det`, `isUnit_exampleMatrix_det`,
  `exampleMatrixAddEquiv`, `exampleMatrixMulHom`,
  `not_isEventuallyPeriodicUnder_exampleMatrixMulHom`,
  `isCofinitelySensitive_pullback_exampleMatrixMulHom`,
  `exists_exhaustion_isCofinitelySensitive_pullback_exampleMatrixMulHom`.
* `\label{lem:finite-escape}`:
  `forall_ne_one_not_isEventuallyPeriodicUnder_iff_finiteEscape`.
* `\label{thm:general-mixing}`: `isTopologicallyMixing_restrictPullback_iff`,
  `forall_isTopologicallyMixing_restrictPullback_iff`,
  `forall_isPosTopologicallyTransitive_restrictPullback_of_no_periodic`.
* `\label{rem:mixing-vs-cofinite}`: `sepGroup`, `sepEnd`,
  `not_isEventuallyPeriodicUnder_sepEnd`, `isPeriodicUnder_sepEnd_snd`,
  `isCofinitelySensitive_pullback_sepEnd`, `not_isTopologicallyMixing_restrictPullback_sepEnd`,
  `exists_exhaustion_isCofinitelySensitive_and_not_isTopologicallyMixing_sepEnd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06423

open SymbolicDynamics.FullShift

/-! ### 1. Exhaustion-Contraction Characterization -/

section ExhaustionContraction

private noncomputable def orbitFinset {G : Type*} (φ : G → G) {g : G}
    (h : IsEventuallyPeriodicUnder φ g) : Finset G :=
  ((isEventuallyPeriodicUnder_iff_finite_orbit φ g).mp h).toFinset

private lemma mem_orbitFinset_iff {G : Type*} (φ : G → G) {g : G}
    (h : IsEventuallyPeriodicUnder φ g) (x : G) :
    x ∈ orbitFinset φ h ↔ ∃ n : ℕ, φ^[n] g = x := by
  simp [orbitFinset]

private lemma self_mem_orbitFinset {G : Type*} (φ : G → G) {g : G}
    (h : IsEventuallyPeriodicUnder φ g) : g ∈ orbitFinset φ h :=
  (mem_orbitFinset_iff φ h g).mpr ⟨0, rfl⟩

private lemma map_mem_orbitFinset {G : Type*} (φ : G → G) {g : G}
    (h : IsEventuallyPeriodicUnder φ g) {x : G} (hx : x ∈ orbitFinset φ h) :
    φ x ∈ orbitFinset φ h := by
  obtain ⟨n, rfl⟩ := (mem_orbitFinset_iff φ h x).mp hx
  exact (mem_orbitFinset_iff φ h _).mpr ⟨n + 1, Function.iterate_succ_apply' φ n g⟩

private noncomputable def orbitExhaustion {G : Type*} [Group G] [Countable G] (φ : G →* G)
    (h : ∀ g : G, IsEventuallyPeriodicUnder φ g) : Exhaustion G := by
  classical
  let f : ℕ → G := Classical.choose (exists_surjective_nat G)
  have hf : Function.Surjective f := Classical.choose_spec (exists_surjective_nat G)
  refine
    { sets := fun
        | 0 => ∅
        | n + 1 => (Finset.range (n + 1)).biUnion fun k ↦ orbitFinset φ (h (f k))
      empty_zero := rfl
      mono := monotone_nat_of_le_succ fun
        | 0 => Finset.empty_subset _
        | n + 1 =>
          Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ (n + 1)))
      mem_exists := fun g ↦ ?_ }
  obtain ⟨k, rfl⟩ := hf g
  exact ⟨k + 1, Finset.mem_biUnion.mpr
    ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), self_mem_orbitFinset φ (h (f k))⟩⟩

private lemma mem_orbitExhaustion_succ_iff {G : Type*} [Group G] [Countable G] (φ : G →* G)
    (h : ∀ g : G, IsEventuallyPeriodicUnder φ g) (n : ℕ) (g : G) :
    g ∈ orbitExhaustion φ h (n + 1) ↔
      ∃ k < n + 1, g ∈ orbitFinset φ (h (Classical.choose (exists_surjective_nat G) k)) := by
  classical
  change g ∈ (Finset.range (n + 1)).biUnion _ ↔ _
  simp

private lemma map_mem_orbitExhaustion {G : Type*} [Group G] [Countable G] (φ : G →* G)
    (h : ∀ g : G, IsEventuallyPeriodicUnder φ g) (n : ℕ) (g : G)
    (hg : g ∈ orbitExhaustion φ h n) : φ g ∈ orbitExhaustion φ h n := by
  cases n with
  | zero =>
    rw [(orbitExhaustion φ h).empty_zero'] at hg
    exact (Finset.notMem_empty g hg).elim
  | succ n =>
    rw [mem_orbitExhaustion_succ_iff] at hg ⊢
    obtain ⟨k, hk, hgk⟩ := hg
    exact ⟨k, hk, map_mem_orbitFinset φ (h _) hgk⟩

private lemma cantorDist_pullback_iterate_le {G A : Type*} (φ : G → G) (E : Exhaustion G)
    (hcontr : ∀ x y : G → A, E.cantorDist (pullback φ x) (pullback φ y) ≤ E.cantorDist x y)
    (n : ℕ) (x y : G → A) :
    E.cantorDist ((pullback φ)^[n] x) ((pullback φ)^[n] y) ≤ E.cantorDist x y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hcontr _ _).trans ih

/-- Every element of a countable group `G` is eventually periodic under an endomorphism `φ : G →* G`
if and only if there exists an exhaustion `E : Exhaustion G` for which `pullback φ` is
non-expansive on `G → A` (for any finite alphabet `A` with `2 ≤ Fintype.card A`). -/
theorem forall_isEventuallyPeriodicUnder_iff_exists_exhaustion_contraction
    {G A : Type*} [Group G] [Countable G] [Fintype A] (hA : 2 ≤ Fintype.card A) (φ : G →* G) :
    (∀ g : G, IsEventuallyPeriodicUnder φ g) ↔
      ∃ E : Exhaustion G, ∀ x y : G → A,
        E.cantorDist (pullback φ x) (pullback φ y) ≤ E.cantorDist x y := by
  constructor
  · intro h
    refine ⟨orbitExhaustion φ h, fun x y ↦ ?_⟩
    have hpb : ∀ z : G → A, pullback φ z = z ∘ φ := fun z ↦ by
      ext g
      exact pullback_apply φ z g
    rw [hpb x, hpb y]
    exact (orbitExhaustion φ h).cantorDist_comp_le_of_mapsTo (map_mem_orbitExhaustion φ h) x y
  · rintro ⟨E, hcontr⟩ g
    classical
    have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := @exists_pair_ne A hnt
    obtain ⟨m, hgm⟩ := E.mem_exists g
    let x : G → A := fun _ ↦ a
    let y : G → A := fun h ↦ if h ∈ E m then a else b
    have hxy_dist : E.cantorDist x y ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
      (E.cantorDist_le_pow_iff x y m).mpr fun h hh ↦ by simp [x, y, hh]
    have horbit_mem : ∀ n : ℕ, φ^[n] g ∈ E m := fun n ↦ by
      have hn_dist : E.cantorDist ((pullback φ)^[n] x) ((pullback φ)^[n] y) ≤
          (2 : ℝ) ^ (-(m : ℤ)) :=
        (cantorDist_pullback_iterate_le φ E hcontr n x y).trans hxy_dist
      have heq := (E.cantorDist_le_pow_iff _ _ m).mp hn_dist g hgm
      rw [pullback_iterate, pullback_apply, pullback_apply] at heq
      by_contra hnot
      have hy_val : y (φ^[n] g) = b := ite_eq_right hnot
      exact hab (heq.trans hy_val)
    refine (isEventuallyPeriodicUnder_iff_finite_orbit φ g).mpr ?_
    refine (E m).finite_toSet.subset ?_
    rintro _ ⟨n, rfl⟩
    exact Finset.mem_coe.mpr (horbit_mem n)

end ExhaustionContraction

/-! ### 2. General Dichotomy -/

section GeneralDichotomy

private lemma equicontinuous_pullback_of_forall_isEventuallyPeriodicUnder
    {G A : Type*} [Group G] [Countable G] [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hA : 2 ≤ Fintype.card A) (φ : G →* G) (E : Exhaustion G)
    (h : ∀ g : G, IsEventuallyPeriodicUnder φ g) :
    @Equicontinuous ℕ (G → A) (G → A) Pi.topologicalSpace
      (E.cantorMetricSpace A).toUniformSpace (fun n : ℕ ↦ (pullback φ)^[n]) := by
  obtain ⟨E', hcontr⟩ :=
    (forall_isEventuallyPeriodicUnder_iff_exists_exhaustion_contraction (A := A) hA φ).mp h
  have hcomp : CompactSpace (G → A) := Pi.compactSpace
  have heq' : @Equicontinuous ℕ (G → A) (G → A)
      (E'.cantorMetricSpace A).toUniformSpace.toTopologicalSpace
      (E'.cantorMetricSpace A).toUniformSpace (fun n : ℕ ↦ (pullback φ)^[n]) := by
    let _ : MetricSpace (G → A) := E'.cantorMetricSpace A
    rw [Dynamics.equicontinuous_iff_equicontinuousPts_eq_univ]
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [Dynamics.mem_equicontinuousPts_metric_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy n ↦ ?_⟩
    have hle := cantorDist_pullback_iterate_le (A := A) φ E' hcontr n x y
    rw [E'.cantorMetricSpace_dist_eq]
    calc
      E'.cantorDist ((pullback φ)^[n] x) ((pullback φ)^[n] y) ≤ E'.cantorDist x y := hle
      _ = E'.cantorDist y x := E'.cantorDist_comm x y
      _ < ε := by simpa only [E'.cantorMetricSpace_dist_eq] using hy
  exact (@Dynamics.equicontinuous_iff_of_compactSpace_topology_eq (G → A) Pi.topologicalSpace
    hcomp (E'.cantorMetricSpace A).toPseudoMetricSpace (E.cantorMetricSpace A).toPseudoMetricSpace
    (E'.cantorMetricSpace_toTopologicalSpace A) (E.cantorMetricSpace_toTopologicalSpace A)
    (pullback φ)).mp heq'

/-- For an endomorphism `φ : G →* G` of a countable group, a finite discrete alphabet `A` with
`2 ≤ Fintype.card A`, and any exhaustion `E : Exhaustion G`, the following are equivalent:
1. some element `g : G` is not eventually periodic under `φ`;
2. `pullback φ` has no equicontinuous points;
3. `pullback φ` is cofinitely sensitive. -/
theorem tfae_not_isEventuallyPeriodicUnder_equicontinuousPts_isCofinitelySensitive
    {G A : Type*} [Group G] [Countable G] [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hA : 2 ≤ Fintype.card A) (φ : G →* G) (E : Exhaustion G) :
    List.TFAE
      [∃ g : G, ¬ IsEventuallyPeriodicUnder φ g,
       @Dynamics.equicontinuousPts (G → A) (E.cantorMetricSpace A).toUniformSpace (pullback φ) = ∅,
       @Dynamics.IsCofinitelySensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace
         (pullback φ)] := by
  have hcomp : CompactSpace (G → A) := Pi.compactSpace
  have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := @exists_pair_ne A hnt
  tfae_have 1 → 3 := by
    rintro ⟨g, hg⟩
    classical
    let _ : MetricSpace (G → A) := E.cantorMetricSpace A
    obtain ⟨M, hgM⟩ := E.mem_exists g
    let ε : ℝ := (2 : ℝ) ^ (-(M : ℤ))
    have hε : 0 < ε := zpow_pos zero_lt_two _
    rw [Dynamics.isCofinitelySensitive_iff]
    refine ⟨ε, (Dynamics.isCofinitelySensitiveWith_iff_eventually).mpr ⟨hε, fun U hU ⟨x, hxU⟩ ↦ ?_⟩⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow : (2 : ℝ) ^ (-(m : ℤ)) < r := by
      simpa only [zpow_neg, zpow_natCast, ← one_div, one_div_pow] using hm
    let other : A → A := fun c ↦ if c = a then b else a
    have hother : ∀ c : A, other c ≠ c := fun c ↦ by
      by_cases hc : c = a
      · simp [other, hc, hab.symm]
      · simp [other, hc, Ne.symm hc]
    let y : G → A := fun h ↦ if h ∈ E m then x h else other (x h)
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, E.cantorMetricSpace_dist_eq, E.cantorDist_comm]
      exact ((E.cantorDist_le_pow_iff x y m).mpr fun h hh ↦ by simp [y, hh]).trans_lt hpow
    have hyU : y ∈ U := hball hy_ball
    have hev := eventually_notMem_iterate_of_not_isEventuallyPeriodicUnder hg (E m).finite_toSet
    filter_upwards [hev] with n hn
    have hneq_g : ((pullback φ)^[n] x) g ≠ ((pullback φ)^[n] y) g := by
      rw [pullback_iterate, pullback_apply, pullback_apply]
      have hnot : φ^[n] g ∉ E m := hn
      have hy_val : y (φ^[n] g) = other (x (φ^[n] g)) := ite_eq_right hnot
      rw [hy_val]
      exact (hother _).symm
    have hnot_eq : ¬ ∀ i ∈ E M, ((pullback φ)^[n] x) i = ((pullback φ)^[n] y) i := fun hall ↦
      hneq_g (hall g hgM)
    have hgt : ε < E.cantorDist ((pullback φ)^[n] x) ((pullback φ)^[n] y) := by
      have hnot_le := (E.cantorDist_le_pow_iff ((pullback φ)^[n] x) ((pullback φ)^[n] y) M).not.mpr
        hnot_eq
      exact lt_of_not_ge hnot_le
    have hbd : Bornology.IsBounded ((pullback φ)^[n] '' U) :=
      (@isCompact_univ (G → A) _ hcomp).isBounded.subset (Set.subset_univ _)
    have hdiam : dist ((pullback φ)^[n] x) ((pullback φ)^[n] y) ≤
        Metric.diam ((pullback φ)^[n] '' U) :=
      Metric.dist_le_diam_of_mem hbd ⟨x, hxU, rfl⟩ ⟨y, hyU, rfl⟩
    rw [E.cantorMetricSpace_dist_eq] at hdiam
    exact hgt.le.trans hdiam
  tfae_have 3 → 2 := fun hcof ↦
    @Dynamics.IsCofinitelySensitive.equicontinuousPts_eq_empty (G → A)
      (E.cantorMetricSpace A).toPseudoMetricSpace (pullback φ) hcof
  tfae_have 2 → 1 := by
    intro hempty
    by_contra! hall
    have heq := equicontinuous_pullback_of_forall_isEventuallyPeriodicUnder hA φ E hall
    have huniv :
        @Dynamics.equicontinuousPts (G → A) (E.cantorMetricSpace A).toUniformSpace
          (pullback φ) = Set.univ :=
      (@Dynamics.equicontinuous_iff_equicontinuousPts_eq_univ (G → A)
        (E.cantorMetricSpace A).toUniformSpace (pullback φ)).mp heq
    have hne_sp : Nonempty (G → A) := ⟨fun _ ↦ a⟩
    exact Set.univ_nonempty.ne_empty (huniv.symm.trans hempty)
  tfae_finish

/-- Over a countable group `G` and a finite discrete alphabet `A` with `2 ≤ Fintype.card A`,
`pullback φ` generates an equicontinuous iterate family (with respect to any exhaustion `E`) if
and only if every element of `G` is eventually periodic under `φ`. -/
theorem equicontinuous_pullback_iff_forall_isEventuallyPeriodicUnder
    {G A : Type*} [Group G] [Countable G] [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hA : 2 ≤ Fintype.card A) (φ : G →* G) (E : Exhaustion G) :
    @Equicontinuous ℕ (G → A) (G → A) Pi.topologicalSpace
        (E.cantorMetricSpace A).toUniformSpace (fun n : ℕ ↦ (pullback φ)^[n]) ↔
      ∀ g : G, IsEventuallyPeriodicUnder φ g := by
  constructor
  · intro heq
    have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a⟩ := hnt.to_nonempty
    have hne_sp : Nonempty (G → A) := ⟨fun _ ↦ a⟩
    have huniv :
        @Dynamics.equicontinuousPts (G → A) (E.cantorMetricSpace A).toUniformSpace
          (pullback φ) = Set.univ :=
      (@Dynamics.equicontinuous_iff_equicontinuousPts_eq_univ (G → A)
        (E.cantorMetricSpace A).toUniformSpace (pullback φ)).mp heq
    have hne_empty :
        @Dynamics.equicontinuousPts (G → A) (E.cantorMetricSpace A).toUniformSpace
          (pullback φ) ≠ ∅ := by
      rw [huniv]
      exact Set.univ_nonempty.ne_empty
    have htfae :=
      (tfae_not_isEventuallyPeriodicUnder_equicontinuousPts_isCofinitelySensitive hA φ E).out 1 2
    by_contra! hex
    exact hne_empty (htfae.mp hex)
  · exact equicontinuous_pullback_of_forall_isEventuallyPeriodicUnder hA φ E

/-- Over a countable group `G` and a finite discrete alphabet `A` with `2 ≤ Fintype.card A`,
`pullback φ` generates an equicontinuous iterate family if and only if it is not cofinitely
sensitive. -/
theorem equicontinuous_pullback_iff_not_isCofinitelySensitive
    {G A : Type*} [Group G] [Countable G] [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hA : 2 ≤ Fintype.card A) (φ : G →* G) (E : Exhaustion G) :
    @Equicontinuous ℕ (G → A) (G → A) Pi.topologicalSpace
        (E.cantorMetricSpace A).toUniformSpace (fun n : ℕ ↦ (pullback φ)^[n]) ↔
      ¬ @Dynamics.IsCofinitelySensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace
        (pullback φ) := by
  have htfae :=
    (tfae_not_isEventuallyPeriodicUnder_equicontinuousPts_isCofinitelySensitive hA φ E).out 1 3
  rw [equicontinuous_pullback_iff_forall_isEventuallyPeriodicUnder hA φ E, ← htfae]
  push Not
  rfl

end GeneralDichotomy

/-! ### 3. Rational Matrix Example -/

section MatrixExample

/-- The `2 × 2` rational matrix `[[1, 3], [2, 4]]` acting on `ℚ²`. -/
def exampleMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 3
    | 1, 0 => 2
    | 1, 1 => 4

lemma exampleMatrix_def :
    exampleMatrix = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 3
      | 1, 0 => 2
      | 1, 1 => 4 := rfl

@[simp, grind =]
lemma exampleMatrix_apply (i j : Fin 2) :
    exampleMatrix i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 3
      | 1, 0 => 2
      | 1, 1 => 4 := rfl

/-- The determinant of `exampleMatrix` equals `-2`. -/
theorem exampleMatrix_det : exampleMatrix.det = -2 := by
  rw [Matrix.det_fin_two]
  norm_num [exampleMatrix_apply]

/-- `exampleMatrix` has invertible determinant in `ℚ`. -/
theorem isUnit_exampleMatrix_det : IsUnit exampleMatrix.det := by
  rw [exampleMatrix_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The additive group automorphism of `Fin 2 → ℚ` given by left multiplication by
`exampleMatrix`. -/
def exampleMatrixAddEquiv : (Fin 2 → ℚ) ≃+ (Fin 2 → ℚ) where
  toFun := exampleMatrix.mulVec
  invFun w i := match i with
    | 0 => -2 * w 0 + (3 / 2 : ℚ) * w 1
    | 1 => w 0 - (1 / 2 : ℚ) * w 1
  left_inv v := by
    ext i
    fin_cases i <;>
      simp [exampleMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  right_inv v := by
    ext i
    fin_cases i <;>
      simp [exampleMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  map_add' := exampleMatrix.mulVec_add

lemma exampleMatrixAddEquiv_def (v : Fin 2 → ℚ) :
    exampleMatrixAddEquiv v = exampleMatrix.mulVec v := rfl

@[simp, grind =]
lemma exampleMatrixAddEquiv_apply (v : Fin 2 → ℚ) :
    exampleMatrixAddEquiv v = exampleMatrix.mulVec v := rfl

/-- The multiplicative group endomorphism (in fact automorphism) on `Multiplicative (Fin 2 → ℚ)`
induced by `exampleMatrixAddEquiv`. -/
def exampleMatrixMulHom : Multiplicative (Fin 2 → ℚ) →* Multiplicative (Fin 2 → ℚ) :=
  AddMonoidHom.toMultiplicative exampleMatrixAddEquiv.toAddMonoidHom

lemma exampleMatrixMulHom_def :
    exampleMatrixMulHom = AddMonoidHom.toMultiplicative exampleMatrixAddEquiv.toAddMonoidHom := rfl

@[simp, grind =]
lemma exampleMatrixMulHom_apply (v : Multiplicative (Fin 2 → ℚ)) :
    exampleMatrixMulHom v = Multiplicative.ofAdd (exampleMatrix.mulVec v.toAdd) := rfl

private lemma exampleMatrixAddEquiv_iterate_bounds (v₀ : Fin 2 → ℚ)
    (hv₀ : v₀ = fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 0) (n : ℕ) :
    1 ≤ (exampleMatrixAddEquiv^[n] v₀) 0 ∧ 0 ≤ (exampleMatrixAddEquiv^[n] v₀) 1 ∧
      (3 : ℚ) ^ n ≤ (exampleMatrixAddEquiv^[n] v₀) 0 + (exampleMatrixAddEquiv^[n] v₀) 1 := by
  induction n with
  | zero =>
    subst hv₀
    norm_num
  | succ n ih =>
    rcases ih with ⟨h0, h1, hsum⟩
    rw [Function.iterate_succ_apply', exampleMatrixAddEquiv_apply]
    have hm0 : exampleMatrix.mulVec (exampleMatrixAddEquiv^[n] v₀) 0 =
        (exampleMatrixAddEquiv^[n] v₀) 0 + 3 * (exampleMatrixAddEquiv^[n] v₀) 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exampleMatrix_apply]
    have hm1 : exampleMatrix.mulVec (exampleMatrixAddEquiv^[n] v₀) 1 =
        2 * (exampleMatrixAddEquiv^[n] v₀) 0 + 4 * (exampleMatrixAddEquiv^[n] v₀) 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exampleMatrix_apply]
    rw [hm0, hm1]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [pow_succ']
    linarith

private lemma exampleMatrixMulHom_iterate_toAdd (n : ℕ) (v : Multiplicative (Fin 2 → ℚ)) :
    (exampleMatrixMulHom^[n] v).toAdd = exampleMatrixAddEquiv^[n] v.toAdd := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', exampleMatrixMulHom_apply,
      exampleMatrixAddEquiv_apply, toAdd_ofAdd, ih]

/-- The basis vector `(1, 0)ᵀ` is not eventually periodic under `exampleMatrixMulHom`. -/
theorem not_isEventuallyPeriodicUnder_exampleMatrixMulHom :
    ¬ IsEventuallyPeriodicUnder exampleMatrixMulHom
      (Multiplicative.ofAdd fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 0) := by
  let v₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let sumCoord : ℕ → ℚ := fun n ↦
    (exampleMatrixAddEquiv^[n] v₀) 0 + (exampleMatrixAddEquiv^[n] v₀) 1
  have hstrict : StrictMono sumCoord := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨h0, h1, _⟩ := exampleMatrixAddEquiv_iterate_bounds v₀ rfl n
    change (exampleMatrixAddEquiv^[n] v₀) 0 + (exampleMatrixAddEquiv^[n] v₀) 1 <
      (exampleMatrixAddEquiv^[n + 1] v₀) 0 + (exampleMatrixAddEquiv^[n + 1] v₀) 1
    rw [Function.iterate_succ_apply', exampleMatrixAddEquiv_apply]
    have hm0 : exampleMatrix.mulVec (exampleMatrixAddEquiv^[n] v₀) 0 =
        (exampleMatrixAddEquiv^[n] v₀) 0 + 3 * (exampleMatrixAddEquiv^[n] v₀) 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exampleMatrix_apply]
    have hm1 : exampleMatrix.mulVec (exampleMatrixAddEquiv^[n] v₀) 1 =
        2 * (exampleMatrixAddEquiv^[n] v₀) 0 + 4 * (exampleMatrixAddEquiv^[n] v₀) 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exampleMatrix_apply]
    rw [hm0, hm1]
    linarith
  rw [isEventuallyPeriodicUnder_iff_not_injective_iterate, not_not]
  intro m n hmn
  dsimp only at hmn
  apply hstrict.injective
  have htoAdd := congrArg Multiplicative.toAdd hmn
  rw [exampleMatrixMulHom_iterate_toAdd, exampleMatrixMulHom_iterate_toAdd, toAdd_ofAdd] at htoAdd
  exact congrArg (fun u : Fin 2 → ℚ ↦ u 0 + u 1) htoAdd

/-- For every exhaustion `E` of `Multiplicative (Fin 2 → ℚ)`, the pullback of
`exampleMatrixMulHom` is cofinitely sensitive on `Multiplicative (Fin 2 → ℚ) → A` whenever
`2 ≤ Fintype.card A`. -/
theorem isCofinitelySensitive_pullback_exampleMatrixMulHom
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (E : Exhaustion (Multiplicative (Fin 2 → ℚ))) :
    @Dynamics.IsCofinitelySensitive (Multiplicative (Fin 2 → ℚ) → A)
      (E.cantorMetricSpace A).toPseudoMetricSpace (pullback (A := A) exampleMatrixMulHom) := by
  have hc : Countable (Multiplicative (Fin 2 → ℚ)) :=
    Countable.of_equiv (Fin 2 → ℚ) Multiplicative.ofAdd
  refine ((tfae_not_isEventuallyPeriodicUnder_equicontinuousPts_isCofinitelySensitive
    (G := Multiplicative (Fin 2 → ℚ)) (A := A) hA exampleMatrixMulHom E).out 1 3).mp ?_
  exact ⟨_, not_isEventuallyPeriodicUnder_exampleMatrixMulHom⟩

/-- Whenever `2 ≤ Fintype.card A` for a finite discrete alphabet `A`, there exists an exhaustion
of `Multiplicative (Fin 2 → ℚ)` for which `pullback (A := A) exampleMatrixMulHom` is cofinitely
sensitive. -/
theorem exists_exhaustion_isCofinitelySensitive_pullback_exampleMatrixMulHom
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) :
    ∃ E : Exhaustion (Multiplicative (Fin 2 → ℚ)),
      @Dynamics.IsCofinitelySensitive (Multiplicative (Fin 2 → ℚ) → A)
        (E.cantorMetricSpace A).toPseudoMetricSpace (pullback (A := A) exampleMatrixMulHom) := by
  have hc : Countable (Multiplicative (Fin 2 → ℚ)) :=
    Countable.of_equiv (Fin 2 → ℚ) Multiplicative.ofAdd
  obtain ⟨E⟩ := @Exhaustion.nonempty_of_countable (Multiplicative (Fin 2 → ℚ)) hc
  exact ⟨E, isCofinitelySensitive_pullback_exampleMatrixMulHom hA E⟩

end MatrixExample

/-! ### 4. Finite Escape and Mixing on Invariant Components -/

section MixingOnComponents

/-- An endomorphism `φ : G →* G` has no nontrivial eventually periodic elements if and only if
the forward iterates of every finite subset `F ⊆ G \ {1}` eventually avoid every finite subset
`E : Finset G`. -/
theorem forall_ne_one_not_isEventuallyPeriodicUnder_iff_finiteEscape
    {G : Type*} [Group G] (φ : G →* G) :
    (∀ g : G, g ≠ 1 → ¬ IsEventuallyPeriodicUnder φ g) ↔
      ∀ F E : Finset G, (∀ g ∈ F, g ≠ 1) → ∃ N : ℕ, ∀ n ≥ N,
        by classical exact Disjoint (F.image (φ^[n])) E := by
  classical
  constructor
  · intro hno F E hF
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨0, fun n _ ↦ ?_⟩
      simp
    | @insert g F hgF ih =>
      have hg1 : g ≠ 1 := hF g (Finset.mem_insert_self g F)
      have hF' : ∀ x ∈ F, x ≠ 1 := fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        (eventually_notMem_iterate_of_not_isEventuallyPeriodicUnder (hno g hg1) E.finite_toSet)
      obtain ⟨N₂, hN₂⟩ := ih hF'
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rw [Finset.image_insert, Finset.disjoint_insert_left]
      exact ⟨hN₁ n ((le_max_left N₁ N₂).trans hn), hN₂ n ((le_max_right N₁ N₂).trans hn)⟩
  · intro hesc g hg1 hper
    let E : Finset G := ((isEventuallyPeriodicUnder_iff_finite_orbit φ g).mp hper).toFinset
    obtain ⟨N, hN⟩ := hesc {g} E fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ hg1
    have hdisj := hN N le_rfl
    rw [Finset.disjoint_left] at hdisj
    have himg : φ^[N] g ∈ Finset.image (φ^[N]) {g} :=
      Finset.mem_image.mpr ⟨g, Finset.mem_singleton_self g, rfl⟩
    have hmemE : φ^[N] g ∈ E := by
      simp [E]
    exact hdisj himg hmemE

private lemma iterate_map_one {G : Type*} [Monoid G] (φ : G →* G) (n : ℕ) : φ^[n] 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_one]

private lemma iterate_mul_eq_of_iterate_eq {G : Type*} {φ : G → G} {h : G} {p : ℕ}
    (hp : φ^[p] h = h) (m : ℕ) : φ^[m * p] h = h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]

private lemma isTopologicallyMixing_restrictPullback_of_no_periodic
    {G A : Type*} [Group G] [TopologicalSpace A] (φ : G →* G)
    (hno : ∀ g : G, g ≠ 1 → ¬ IsEventuallyPeriodicUnder φ g) (c : A) :
    Dynamics.IsTopologicallyMixing (restrictPullback (A := A) φ c) := by
  classical
  rw [Dynamics.isTopologicallyMixing_iff]
  intro U V hU ⟨p₁, hp₁⟩ hV ⟨p₂, hp₂⟩
  obtain ⟨F₁, h1F₁, hsub₁⟩ := exists_cylinder_subset_of_isOpen_idFiber hU hp₁
  obtain ⟨F₂, h1F₂, hsub₂⟩ := exists_cylinder_subset_of_isOpen_idFiber hV hp₂
  have hF₂_ne : ∀ g ∈ F₂, g ≠ 1 := fun g hg heq ↦ h1F₂ (heq ▸ hg)
  have hesc := (forall_ne_one_not_isEventuallyPeriodicUnder_iff_finiteEscape φ).mp hno
  obtain ⟨N, hN⟩ := hesc F₂ F₁ hF₂_ne
  have hφ_inj : Function.Injective φ := injective_of_forall_not_isEventuallyPeriodicUnder φ hno
  refine ⟨N, fun n hn ↦ ?_⟩
  have hφn_inj : Function.Injective (φ^[n]) := hφ_inj.iterate n
  have hdisj := hN n hn
  rw [Finset.disjoint_left] at hdisj
  let x : G → A := fun h ↦
    if h ∈ F₁ then p₁.1 h
    else if hx : ∃ g ∈ F₂, φ^[n] g = h then p₂.1 (Classical.choose hx)
    else c
  have hx1 : x 1 = c := by
    have hnotex : ¬ ∃ g ∈ F₂, φ^[n] g = 1 := by
      rintro ⟨g, hg, hgn⟩
      have hg1 : g = 1 := hφn_inj (hgn.trans (iterate_map_one φ n).symm)
      exact hF₂_ne g hg hg1
    simp [x, h1F₁, hnotex]
  let x_fib : idFiber A G c := ⟨x, hx1⟩
  have hxU : x_fib ∈ U := by
    refine hsub₁ (mem_cylinder.mpr fun h hh ↦ ?_)
    simp [x_fib, x, hh]
  have hxV : (restrictPullback (A := A) φ c)^[n] x_fib ∈ V := by
    refine hsub₂ (mem_cylinder.mpr fun g hg ↦ ?_)
    rw [coe_restrictPullback_iterate, pullback_iterate, pullback_apply]
    have hnotF₁ : φ^[n] g ∉ F₁ :=
      hdisj (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
    have hex : ∃ g' ∈ F₂, φ^[n] g' = φ^[n] g := ⟨g, hg, rfl⟩
    have hchoose : Classical.choose hex = g := hφn_inj (Classical.choose_spec hex).2
    simp [x_fib, x, hnotF₁, hex, hchoose]
  exact ⟨(restrictPullback (A := A) φ c)^[n] x_fib, ⟨x_fib, hxU, rfl⟩, hxV⟩

private lemma not_isEventuallyPeriodicUnder_of_isTopologicallyMixing_restrictPullback
    {G A : Type*} [Group G] [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (φ : G →* G) (c : A)
    (hmix : Dynamics.IsTopologicallyMixing (restrictPullback (A := A) φ c)) :
    ∀ g : G, g ≠ 1 → ¬ IsEventuallyPeriodicUnder φ g := by
  classical
  have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := @exists_pair_ne A hnt
  intro g hg1 hper
  rcases isEventuallyPeriodicUnder_dichotomy φ hper with
    ⟨k, p, hp, hk1, hcyc⟩ | ⟨N, hN⟩
  · let h := φ^[k] g
    let u0 : G → A := fun t ↦ if t = 1 then c else a
    let v0 : G → A := fun t ↦ if t = 1 then c else b
    let U : Set (idFiber A G c) := Subtype.val ⁻¹' cylinder {h} (fun _ ↦ a)
    let V : Set (idFiber A G c) := Subtype.val ⁻¹' cylinder {h} (fun _ ↦ b)
    have hU_open : IsOpen U := (isOpen_cylinder _ _).preimage continuous_subtype_val
    have hV_open : IsOpen V := (isOpen_cylinder _ _).preimage continuous_subtype_val
    have hU_ne : U.Nonempty := ⟨⟨u0, ite_eq_left rfl⟩, mem_cylinder.mpr fun t ht ↦ by
      obtain rfl := Finset.mem_singleton.mp ht
      exact ite_eq_right hk1⟩
    have hV_ne : V.Nonempty := ⟨⟨v0, ite_eq_left rfl⟩, mem_cylinder.mpr fun t ht ↦ by
      obtain rfl := Finset.mem_singleton.mp ht
      exact ite_eq_right hk1⟩
    obtain ⟨M, hM⟩ := (Dynamics.isTopologicallyMixing_iff).mp hmix U V hU_open hU_ne hV_open hV_ne
    have hmp_ge : M ≤ (M + 1) * p := by
      have h1 : M + 1 ≤ (M + 1) * p := Nat.le_mul_of_pos_right (M + 1) hp
      omega
    obtain ⟨_, ⟨x, hxU, rfl⟩, hxV⟩ := hM ((M + 1) * p) hmp_ge
    have hxa : ((restrictPullback (A := A) φ c)^[(M + 1) * p] x : G → A) h = a := by
      rw [coe_restrictPullback_iterate, pullback_iterate, pullback_apply,
        iterate_mul_eq_of_iterate_eq hcyc]
      exact mem_cylinder.mp hxU h (Finset.mem_singleton_self h)
    have hxb : ((restrictPullback (A := A) φ c)^[(M + 1) * p] x : G → A) h = b :=
      mem_cylinder.mp hxV h (Finset.mem_singleton_self h)
    exact hab (hxa.symm.trans hxb)
  · obtain ⟨d, hdc⟩ := @exists_ne A hnt c
    let v0 : G → A := fun t ↦ if t = 1 then c else d
    let V : Set (idFiber A G c) := Subtype.val ⁻¹' cylinder {g} (fun _ ↦ d)
    have hV_open : IsOpen V := (isOpen_cylinder _ _).preimage continuous_subtype_val
    have hV_ne : V.Nonempty := ⟨⟨v0, ite_eq_left rfl⟩, mem_cylinder.mpr fun t ht ↦ by
      obtain rfl := Finset.mem_singleton.mp ht
      exact ite_eq_right hg1⟩
    obtain ⟨M, hM⟩ := (Dynamics.isTopologicallyMixing_iff).mp hmix V V hV_open hV_ne hV_open hV_ne
    let n := max N M
    obtain ⟨_, ⟨x, _, rfl⟩, hxV⟩ := hM n (le_max_right N M)
    have hxc : ((restrictPullback (A := A) φ c)^[n] x : G → A) g = c := by
      rw [coe_restrictPullback_iterate, pullback_iterate, pullback_apply, hN n (le_max_left N M),
        idFiber_apply_one x]
    have hxd : ((restrictPullback (A := A) φ c)^[n] x : G → A) g = d :=
      mem_cylinder.mp hxV g (Finset.mem_singleton_self g)
    exact hdc (hxd.symm.trans hxc)

/-- For a fixed symbol `c : A` in a finite discrete alphabet `A` with `2 ≤ Fintype.card A`, the
restricted pullback `restrictPullback φ c` on `idFiber A G c` is topologically mixing if and only
if no nontrivial element of `G` is eventually periodic under `φ`. -/
theorem isTopologicallyMixing_restrictPullback_iff
    {G A : Type*} [Group G] [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (φ : G →* G) (c : A) :
    Dynamics.IsTopologicallyMixing (restrictPullback (A := A) φ c) ↔
      ∀ g : G, g ≠ 1 → ¬ IsEventuallyPeriodicUnder φ g :=
  ⟨not_isEventuallyPeriodicUnder_of_isTopologicallyMixing_restrictPullback hA φ c,
    fun hno ↦ isTopologicallyMixing_restrictPullback_of_no_periodic φ hno c⟩

/-- Over a finite discrete alphabet `A` with `2 ≤ Fintype.card A`, the restricted pullback
`restrictPullback φ c` is topologically mixing on `idFiber A G c` for all `c : A` if and only if
no nontrivial element of `G` is eventually periodic under `φ`. -/
theorem forall_isTopologicallyMixing_restrictPullback_iff
    {G A : Type*} [Group G] [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (φ : G →* G) :
    (∀ c : A, Dynamics.IsTopologicallyMixing (restrictPullback (A := A) φ c)) ↔
      ∀ g : G, g ≠ 1 → ¬ IsEventuallyPeriodicUnder φ g := by
  have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₀⟩ := hnt.to_nonempty
  refine ⟨fun h ↦ (isTopologicallyMixing_restrictPullback_iff hA φ c₀).mp (h c₀), fun hno c ↦ ?_⟩
  exact (isTopologicallyMixing_restrictPullback_iff hA φ c).mpr hno

/-- If no nontrivial element of `G` is eventually periodic under `φ : G →* G`, then
`restrictPullback φ c` is positively topologically transitive on `idFiber A G c` for every
`c : A`. -/
theorem forall_isPosTopologicallyTransitive_restrictPullback_of_no_periodic
    {G A : Type*} [Group G] [TopologicalSpace A] (φ : G →* G)
    (h : ∀ g : G, g ≠ 1 → ¬ IsEventuallyPeriodicUnder φ g) :
    ∀ c : A, Dynamics.IsPosTopologicallyTransitive (restrictPullback (A := A) φ c) :=
  fun c ↦ (isTopologicallyMixing_restrictPullback_of_no_periodic φ h c).isPosTopologicallyTransitive

end MixingOnComponents

/-! ### 5. Separating Cofinite Sensitivity and Mixing -/

section SeparatingWitness

/-- The countable product group `Multiplicative ℤ × Multiplicative (ZMod 2)` separating cofinite
sensitivity from topological mixing on invariant identity components. -/
abbrev sepGroup : Type := Multiplicative ℤ × Multiplicative (ZMod 2)

/-- The group endomorphism `(x, y) ↦ (x ^ 2, y)` on `sepGroup`. -/
def sepEnd : sepGroup →* sepGroup where
  toFun p := (p.1 ^ (2 : ℤ), p.2)
  map_one' := by simp
  map_mul' p q := by
    ext
    · simp [mul_add]
    · rfl

lemma sepEnd_def (p : sepGroup) : sepEnd p = (p.1 ^ (2 : ℤ), p.2) := rfl

@[simp, grind =]
lemma sepEnd_apply (p : sepGroup) : sepEnd p = (p.1 ^ (2 : ℤ), p.2) := rfl

private lemma sepEnd_iterate_apply (n : ℕ) (p : sepGroup) :
    sepEnd^[n] p = (Multiplicative.ofAdd ((2 : ℤ) ^ n * p.1.toAdd), p.2) := by
  induction n generalizing p with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', sepEnd_apply, ih]
    ext
    · simp [pow_succ]
      ring
    · rfl

/-- The element `(Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative (ZMod 2)))` of `sepGroup`
is not eventually periodic under `sepEnd`. -/
theorem not_isEventuallyPeriodicUnder_sepEnd :
    ¬ IsEventuallyPeriodicUnder sepEnd
      (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative (ZMod 2))) := by
  rw [isEventuallyPeriodicUnder_iff_not_injective_iterate, not_not]
  intro m n hmn
  dsimp only at hmn
  have h1 := congrArg (fun p : sepGroup ↦ p.1.toAdd) hmn
  rw [sepEnd_iterate_apply, sepEnd_iterate_apply] at h1
  simp only [toAdd_ofAdd, mul_one] at h1
  have hpow : (2 : ℤ) ^ m = (2 : ℤ) ^ n := h1
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℤ) < 2)).injective hpow

/-- The nontrivial element `((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ZMod 2))` of
`sepGroup` is fixed (hence periodic) under `sepEnd`. -/
theorem isPeriodicUnder_sepEnd_snd :
    IsPeriodicUnder sepEnd ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ZMod 2)) :=
  ⟨1, le_rfl, by simp [sepEnd_apply]⟩

/-- For every exhaustion `E : Exhaustion sepGroup`, `pullback (A := Bool) sepEnd` is cofinitely
sensitive. -/
theorem isCofinitelySensitive_pullback_sepEnd (E : Exhaustion sepGroup) :
    @Dynamics.IsCofinitelySensitive (sepGroup → Bool)
      (E.cantorMetricSpace Bool).toPseudoMetricSpace (pullback (A := Bool) sepEnd) := by
  have hcz : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  have hcz2 : Countable (Multiplicative (ZMod 2)) :=
    Countable.of_equiv (ZMod 2) Multiplicative.ofAdd
  have hc : Countable sepGroup := inferInstance
  refine ((tfae_not_isEventuallyPeriodicUnder_equicontinuousPts_isCofinitelySensitive
    (G := sepGroup) (A := Bool) (by simp) sepEnd E).out 1 3).mp ?_
  exact ⟨_, not_isEventuallyPeriodicUnder_sepEnd⟩

/-- For every `c : Bool`, the restricted pullback `restrictPullback (A := Bool) sepEnd c` on
`idFiber Bool sepGroup c` is not topologically mixing. -/
theorem not_isTopologicallyMixing_restrictPullback_sepEnd (c : Bool) :
    ¬ Dynamics.IsTopologicallyMixing (restrictPullback (A := Bool) sepEnd c) := by
  intro hmix
  have hno :=
    (isTopologicallyMixing_restrictPullback_iff (A := Bool) (by simp) sepEnd c).mp hmix
  have hne : ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
    intro heq
    have h2 : (1 : ZMod 2) = 0 := congrArg (fun p : sepGroup ↦ p.2.toAdd) heq
    exact one_ne_zero h2
  exact hno _ hne isPeriodicUnder_sepEnd_snd.isEventuallyPeriodicUnder

/-- Concrete countable-group witness separating cofinite sensitivity from componentwise
topological mixing: there exists an exhaustion `E` of `sepGroup` for which
`pullback (A := Bool) sepEnd` is cofinitely sensitive, while `restrictPullback (A := Bool) sepEnd c`
is not topologically mixing for any `c : Bool`. -/
theorem exists_exhaustion_isCofinitelySensitive_and_not_isTopologicallyMixing_sepEnd :
    ∃ E : Exhaustion sepGroup,
      @Dynamics.IsCofinitelySensitive (sepGroup → Bool)
        (E.cantorMetricSpace Bool).toPseudoMetricSpace (pullback (A := Bool) sepEnd) ∧
        ∀ c : Bool, ¬ Dynamics.IsTopologicallyMixing (restrictPullback (A := Bool) sepEnd c) := by
  have hcz : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  have hcz2 : Countable (Multiplicative (ZMod 2)) :=
    Countable.of_equiv (ZMod 2) Multiplicative.ofAdd
  have hc : Countable sepGroup := inferInstance
  obtain ⟨E⟩ := @Exhaustion.nonempty_of_countable sepGroup hc
  exact ⟨E, isCofinitelySensitive_pullback_sepEnd E,
    not_isTopologicallyMixing_restrictPullback_sepEnd⟩

end SeparatingWitness

end Papers.arxiv_2607_06423
