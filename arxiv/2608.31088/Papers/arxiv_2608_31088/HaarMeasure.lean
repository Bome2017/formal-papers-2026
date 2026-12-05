module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, "Extensions of Hindman's
   theorem via finite colorings of topological groups", arXiv:2608.31088,
   https://arxiv.org/abs/2608.31088. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.MeasureInvariants
public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2608_31088.RemoteUltrafilters

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Finite Haar Measure Ideal and Precompact Group Obstruction

This module formalizes the finite outer Haar measure ideal `\mathcal{H}_{\mathrm{fin}}(G)`, its
partition theorem on non-compact locally compact Polish topological groups, the Euclidean positive
orthant specialization with non-null cardinal lower bound `\mathrm{non}(\mathcal{N})`, and the
precompact topological group obstruction from Section 4 of Serhii Bardyla, *Extensions of
Hindman's theorem via finite colorings of topological groups* (`arXiv:2608.31088`), under standard
Lean axioms:

1. **Open outer measure and `\mathcal{H}_{\mathrm{fin}}(G)`**:
   - `openOuterMeasure` (`\mu^*(A) = \inf\{\mu(U) : A \subseteq U \text{ open}\}`), coinciding with
     `μ A` for every outer regular measure (`openOuterMeasure_eq_measure`).
   - `haarFiniteIdeal` / `addHaarFiniteIdeal` and independence of the choice of Haar measure
     (`mem_haarFiniteIdeal_iff_openOuterMeasure_lt_top`, `mem_haarFiniteIdeal_iff_measure_lt_top`,
     and `mem_addHaarFiniteIdeal_euclideanSpace_iff`).
2. **Non-near-maximality and structural properties of `\mathcal{H}_{\mathrm{fin}}(G)`**:
   - `measure_univ_eq_top_of_isHaarMeasure`, `haar_univ_eq_top`, `haarFiniteIdeal_isProper`, and
     `not_isNearMaximal_haarFiniteIdeal`.
   - `isLeftInvariant_haarFiniteIdeal`, `isIdealBase_open_haarFiniteIdeal`,
     `isExhaustive_haarFiniteIdeal`, `idealChi_haarFiniteIdeal`,
     `not_isJCompact_haarFiniteIdeal_of_notMem`, and the main Haar-measure partition theorem
     `exists_open_haarFinite_monochromatic_finiteProducts`.
3. **Euclidean subsemigroups and positive orthant corollary**:
   - `haarEuclideanOpenCube`, `volume_eq_top_of_pos_addSubsemigroup_euclidean`,
     `euclideanPosOrthantSubsemigroup`, `isAddNicelyExhaustive_addHaarFiniteIdeal_euclideanPos`,
     and `exists_open_haarFinite_monochromatic_finiteSums_euclideanPos`.
4. **Precompact topological group obstruction**:
   - `exists_idempotent_ultrafilter_finiteProducts_mem`,
     `tendsto_one_of_isIdempotentElem_compactSpace`,
     `tendsto_one_of_isIdempotentElem_isPrecompact`, and
     `one_mem_closure_finiteProducts_of_isPrecompact`, together with the joint intended-domain
     witness `exists_nontrivial_haarMeasure_witness`.

## Main declarations

- `Papers.arxiv_2608_31088.openOuterMeasure`,
  `Papers.arxiv_2608_31088.openOuterMeasure_eq_measure`,
  `Papers.arxiv_2608_31088.haarFiniteIdeal`,
  `Papers.arxiv_2608_31088.addHaarFiniteIdeal`,
  `Papers.arxiv_2608_31088.mem_haarFiniteIdeal_iff_openOuterMeasure_lt_top`,
  `Papers.arxiv_2608_31088.mem_haarFiniteIdeal_iff_measure_lt_top`,
  `Papers.arxiv_2608_31088.mem_addHaarFiniteIdeal_euclideanSpace_iff`.
- `Papers.arxiv_2608_31088.measure_univ_eq_top_of_isHaarMeasure`,
  `Papers.arxiv_2608_31088.haar_univ_eq_top`,
  `Papers.arxiv_2608_31088.haarFiniteIdeal_isProper`,
  `Papers.arxiv_2608_31088.not_isNearMaximal_haarFiniteIdeal`,
  `Papers.arxiv_2608_31088.isLeftInvariant_haarFiniteIdeal`,
  `Papers.arxiv_2608_31088.isIdealBase_open_haarFiniteIdeal`,
  `Papers.arxiv_2608_31088.isExhaustive_haarFiniteIdeal`,
  `Papers.arxiv_2608_31088.idealChi_haarFiniteIdeal`,
  `Papers.arxiv_2608_31088.not_isJCompact_haarFiniteIdeal_of_notMem`,
  `Papers.arxiv_2608_31088.exists_open_haarFinite_monochromatic_finiteProducts`,
  `Papers.arxiv_2608_31088.exists_open_haarFinite_monochromatic_finiteSums`.
- `Papers.arxiv_2608_31088.haarEuclideanOpenCube`,
  `Papers.arxiv_2608_31088.volume_eq_top_of_pos_addSubsemigroup_euclidean`,
  `Papers.arxiv_2608_31088.euclideanPosOrthantSubsemigroup`,
  `Papers.arxiv_2608_31088.isAddNicelyExhaustive_addHaarFiniteIdeal_euclideanPos`,
  `Papers.arxiv_2608_31088.exists_open_haarFinite_monochromatic_finiteSums_euclideanPos`.
- `Papers.arxiv_2608_31088.exists_idempotent_ultrafilter_finiteProducts_mem`,
  `Papers.arxiv_2608_31088.tendsto_one_of_isIdempotentElem_compactSpace`,
  `Papers.arxiv_2608_31088.tendsto_one_of_isIdempotentElem_isPrecompact`,
  `Papers.arxiv_2608_31088.one_mem_closure_finiteProducts_of_isPrecompact`,
  `Papers.arxiv_2608_31088.zero_mem_closure_finiteSums_of_isPrecompact`,
  `Papers.arxiv_2608_31088.exists_nontrivial_haarMeasure_witness`.

## Source correspondence

- `main__4_.tex`, Section 4, lines 644--711 (`\label{primeopen}`, and the positive-orthant
  Euclidean corollary) and
  lines 838--848 (the precompact topological group proposition).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_31088

universe u

open Filter MeasureTheory Set Topology
open scoped Cardinal ENNReal NNReal Pointwise Topology

/-! ### 1. Open Outer Measure and the Finite Haar Measure Ideal `\mathcal{H}_{\mathrm{fin}}(G)` -/

section HaarFiniteIdeal

/-- The open outer measure `\mu^*(A) = \inf\{\mu(U) : A \subseteq U \text{ and } U \text{ open}\}`
associated with a measure `μ` on a topological space `X`. -/
noncomputable def openOuterMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (A : Set X) : ℝ≥0∞ :=
  ⨅ (U : Set X) (_ : A ⊆ U) (_ : IsOpen U), μ U

/-- Definitional formula for `openOuterMeasure`. -/
theorem openOuterMeasure_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (A : Set X) :
    openOuterMeasure μ A = ⨅ (U : Set X) (_ : A ⊆ U) (_ : IsOpen U), μ U := by
  rfl

/-- For every outer regular measure `μ`, `openOuterMeasure μ A` coincides with `μ A`. -/
@[simp, grind =]
theorem openOuterMeasure_eq_measure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.OuterRegular] (A : Set X) :
    openOuterMeasure μ A = μ A := by
  rw [openOuterMeasure_def, ← Set.measure_eq_iInf_isOpen A μ]

/-- For any measure `μ`, `μ A` is bounded above by `openOuterMeasure μ A`. -/
theorem measure_le_openOuterMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (A : Set X) :
    μ A ≤ openOuterMeasure μ A := by
  rw [openOuterMeasure_def]
  exact le_iInf₂ fun U hAU ↦ le_iInf fun _ ↦ measure_mono hAU

/-- Monotonicity of `openOuterMeasure` in the set argument. -/
theorem openOuterMeasure_mono {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) {A B : Set X} (hAB : A ⊆ B) :
    openOuterMeasure μ A ≤ openOuterMeasure μ B := by
  rw [openOuterMeasure_def, openOuterMeasure_def]
  exact le_iInf₂ fun U hBU ↦ le_iInf fun hU ↦ iInf₂_le_of_le U (hAB.trans hBU) (iInf_le _ hU)

/-- On an open set `U`, `openOuterMeasure μ U` equals `μ U`. -/
theorem IsOpen.openOuterMeasure_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {U : Set X} (hU : IsOpen U) (μ : Measure X) :
    openOuterMeasure μ U = μ U := by
  refine le_antisymm ?_ (measure_le_openOuterMeasure μ U)
  rw [openOuterMeasure_def]
  exact iInf₂_le_of_le U Subset.rfl (iInf_le _ hU)

/-- The order ideal `\mathcal{H}_{\mathrm{fin}}(G)` of subsets of a locally compact topological
group `G` having finite outer Haar measure. -/
@[to_additive
  /-- The order ideal `\mathcal{H}_{\mathrm{fin}}(G)` of subsets of a locally compact additive
  topological group `G` having finite outer additive Haar measure. -/]
noncomputable def haarFiniteIdeal (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    Order.Ideal (Set G) where
  carrier := {A : Set G | Measure.haar A < ⊤}
  nonempty' := ⟨∅, by simp⟩
  directed' A hA B hB :=
    ⟨A ∪ B, (measure_union_le A B).trans_lt (ENNReal.add_lt_top.mpr ⟨hA, hB⟩),
      Set.subset_union_left, Set.subset_union_right⟩
  lower' A B hAB hB := (measure_mono hAB).trans_lt hB

/-- Definitional carrier formula for `haarFiniteIdeal`. -/
@[to_additive /-- Definitional carrier formula for `addHaarFiniteIdeal`. -/]
theorem haarFiniteIdeal_def (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    (haarFiniteIdeal G : Set (Set G)) = {A : Set G | Measure.haar A < ⊤} := by
  rfl

/-- Membership characterization for `haarFiniteIdeal`. -/
@[to_additive (attr := simp, grind =)
  /-- Membership characterization for `addHaarFiniteIdeal`. -/]
theorem mem_haarFiniteIdeal_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {A : Set G} :
    A ∈ haarFiniteIdeal G ↔ Measure.haar A < ⊤ := by
  rfl

/-- Independence of `haarFiniteIdeal G` from the choice of Haar measure: for every Haar measure `μ`
on `G`, `A ∈ haarFiniteIdeal G` holds if and only if `openOuterMeasure μ A < ⊤`. -/
@[to_additive
  /-- Independence of `addHaarFiniteIdeal G` from the choice of additive Haar measure: for every
  additive Haar measure `μ` on `G`, `A ∈ addHaarFiniteIdeal G` holds if and only if
  `openOuterMeasure μ A < ⊤`. -/]
theorem mem_haarFiniteIdeal_iff_openOuterMeasure_lt_top {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {A : Set G} :
    A ∈ haarFiniteIdeal G ↔ openOuterMeasure μ A < ⊤ := by
  rw [mem_haarFiniteIdeal_iff, ← openOuterMeasure_eq_measure (Measure.haar (G := G)) A,
    openOuterMeasure_def, openOuterMeasure_def]
  simp only [iInf_lt_iff, exists_prop]
  have hpos : 0 < Measure.haarScalarFactor μ (Measure.haar (G := G)) :=
    Measure.haarScalarFactor_pos_of_isHaarMeasure μ (Measure.haar (G := G))
  have hc0 : ((Measure.haarScalarFactor μ (Measure.haar (G := G)) : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr hpos.ne'
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun hU ↦ ?_
  rw [Measure.measure_isHaarMeasure_eq_smul_of_isOpen μ (Measure.haar (G := G)) hU,
    ENNReal.smul_def, smul_eq_mul, ENNReal.mul_lt_top_iff]
  refine ⟨fun h ↦ Or.inl ⟨ENNReal.coe_lt_top, h⟩, ?_⟩
  rintro (⟨_, h⟩ | h0 | h0)
  · exact h
  · exact (hc0 h0).elim
  · simp [h0]

/-- Independence of `haarFiniteIdeal G` from the choice of outer regular (in particular regular)
Haar measure `μ`: `A ∈ haarFiniteIdeal G` if and only if `μ A < ⊤`. -/
@[to_additive
  /-- Independence of `addHaarFiniteIdeal G` from the choice of outer regular (in particular
  regular) additive Haar measure `μ`: `A ∈ addHaarFiniteIdeal G` if and only if `μ A < ⊤`. -/]
theorem mem_haarFiniteIdeal_iff_measure_lt_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.OuterRegular] {A : Set G} :
    A ∈ haarFiniteIdeal G ↔ μ A < ⊤ := by
  rw [mem_haarFiniteIdeal_iff_openOuterMeasure_lt_top μ, openOuterMeasure_eq_measure]

/-- On `EuclideanSpace ℝ (Fin n)`, membership in `addHaarFiniteIdeal` coincides with finiteness of
Lebesgue outer measure `MeasureTheory.volume`. -/
theorem mem_addHaarFiniteIdeal_euclideanSpace_iff {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} :
    A ∈ addHaarFiniteIdeal (EuclideanSpace ℝ (Fin n)) ↔ MeasureTheory.volume A < ⊤ :=
  mem_addHaarFiniteIdeal_iff_measure_lt_top MeasureTheory.volume

end HaarFiniteIdeal

/-! ### 2. Lemma 4.4 and Theorem 4.5 -/

section NonNearMaximalAndMainHaarTheorem

@[to_additive]
private lemma exists_disjoint_smul_open_seq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] [LocallyCompactSpace G] (hnc : ¬ CompactSpace G) :
    ∃ (V : Set G) (x : ℕ → G),
      IsOpen V ∧ (1 : G) ∈ V ∧ IsCompact (closure V) ∧
        Pairwise (fun i j ↦ Disjoint (x i • V) (x j • V)) := by
  classical
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let V : Set G := interior K
  have hV_open : IsOpen V := isOpen_interior
  have h1V : (1 : G) ∈ V := mem_interior_iff_mem_nhds.mpr hK_nhds
  have hV_cl : IsCompact (closure V) :=
    hK_comp.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK_comp.isClosed)
  let L : Set G := closure V * (closure V)⁻¹
  have hL_comp : IsCompact L := hV_cl.mul hV_cl.inv
  have hex : ∀ F : Finset G, ((⋃ g ∈ F, g • L)ᶜ : Set G).Nonempty := fun F ↦ by
    rw [Set.nonempty_compl]
    intro huniv
    have hcomp_univ : IsCompact (Set.univ : Set G) := by
      rw [← huniv]
      exact F.finite_toSet.isCompact_biUnion fun g _ ↦ hL_comp.smul g
    exact hnc ⟨hcomp_univ⟩
  let step : G × Finset G → G × Finset G := fun st ↦
    let next := (hex st.2).some
    (next, insert next st.2)
  let seq : ℕ → G × Finset G := Nat.rec (1, {1}) (fun _ st ↦ step st)
  let x : ℕ → G := fun n ↦ (seq n).1
  have hseen_mono : Monotone (fun n ↦ (seq n).2) := monotone_nat_of_le_succ fun n ↦ by
    change (seq n).2 ⊆ insert (hex (seq n).2).some (seq n).2
    exact Finset.subset_insert _ _
  have hx_mem_seen : ∀ j, x j ∈ (seq j).2 := fun j ↦ by
    cases j with
    | zero => exact Finset.mem_singleton_self 1
    | succ k => exact Finset.mem_insert_self _ _
  have hx_avoid : ∀ {j i : ℕ}, j < i → x i ∉ x j • L := by
    intro j i hji hmem
    cases i with
    | zero => exact (Nat.not_lt_zero j hji).elim
    | succ k =>
      have hjk : j ≤ k := Nat.le_of_lt_succ hji
      have hx_in_F : x j ∈ (seq k).2 := hseen_mono hjk (hx_mem_seen j)
      have hx_not : x (k + 1) ∉ ⋃ g ∈ (seq k).2, g • L := (hex (seq k).2).some_mem
      exact hx_not (Set.mem_biUnion hx_in_F hmem)
  have hdisj_lt : ∀ {j i : ℕ}, j < i → Disjoint (x i • V) (x j • V) := by
    intro j i hji
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
    rcases Set.mem_smul_set.mp hzi with ⟨v₁, hv₁, rfl⟩
    rcases Set.mem_smul_set.mp hzj with ⟨v₂, hv₂, heq⟩
    have heq_mul : x i * v₁ = x j * v₂ := heq.symm
    have hxi : x i = x j * (v₂ * v₁⁻¹) := by
      calc
        x i = (x i * v₁) * v₁⁻¹ := by group
        _ = (x j * v₂) * v₁⁻¹ := by rw [heq_mul]
        _ = x j * (v₂ * v₁⁻¹) := by group
    have hmemL : v₂ * v₁⁻¹ ∈ L :=
      Set.mul_mem_mul (subset_closure hv₂) (Set.mem_inv.mpr (by simpa using subset_closure hv₁))
    exact hx_avoid hji ⟨v₂ * v₁⁻¹, hmemL, hxi.symm⟩
  refine ⟨V, x, hV_open, h1V, hV_cl, fun i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hdisj_lt hlt).symm
  · exact (hij rfl).elim
  · exact hdisj_lt hgt

@[to_additive]
private lemma measure_iUnion_subseq_smul_eq_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {V : Set G} (hV_open : IsOpen V) (hV_ne : V.Nonempty) {x : ℕ → G}
    (hdisj : Pairwise (fun i j ↦ Disjoint (x i • V) (x j • V)))
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    μ (⋃ k : ℕ, x (f k) • V) = ⊤ := by
  have hdisj_f : Pairwise (fun k l ↦ Disjoint (x (f k) • V) (x (f l) • V)) :=
    fun _ _ hkl ↦ hdisj (hf.ne hkl)
  have hmeas : ∀ k : ℕ, MeasurableSet (x (f k) • V) :=
    fun k ↦ (hV_open.smul (x (f k))).measurableSet
  rw [measure_iUnion hdisj_f hmeas]
  have hsmul : ∀ k : ℕ, μ (x (f k) • V) = μ V := fun k ↦ by
    have hpre : x (f k) • V = (fun g ↦ (x (f k))⁻¹ * g) ⁻¹' V := by
      ext g
      simp [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
    rw [hpre, measure_preimage_mul]
  simp_rw [hsmul]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (hV_open.measure_pos μ hV_ne).ne'

/-- Every Haar measure on a non-compact locally compact `T₁` topological group assigns infinite
measure to the whole group. -/
@[to_additive
  /-- Every additive Haar measure on a non-compact locally compact `T₁` topological additive group
  assigns infinite measure to the whole group. -/]
theorem measure_univ_eq_top_of_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hnc : ¬ CompactSpace G) :
    μ (Set.univ : Set G) = ⊤ := by
  obtain ⟨V, x, hV_open, h1V, _, hdisj⟩ := exists_disjoint_smul_open_seq hnc
  have htop := measure_iUnion_subseq_smul_eq_top μ hV_open ⟨1, h1V⟩ hdisj Function.injective_id
  exact top_unique (htop ▸ measure_mono (Set.subset_univ _))

/-- On a non-compact locally compact `T₁` topological group `G`, `Measure.haar Set.univ = ⊤`. -/
@[to_additive
  /-- On a non-compact locally compact `T₁` topological additive group `G`,
  `Measure.addHaar Set.univ = ⊤`. -/]
theorem haar_univ_eq_top {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T1Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) :
    Measure.haar (Set.univ : Set G) = ⊤ :=
  measure_univ_eq_top_of_isHaarMeasure (Measure.haar (G := G)) hnc

/-- On a non-compact locally compact `T₁` topological group `G`, `haarFiniteIdeal G` is a proper
ideal on `Set G`. -/
@[to_additive
  /-- On a non-compact locally compact `T₁` topological additive group `G`, `addHaarFiniteIdeal G`
  is a proper ideal on `Set G`. -/]
theorem haarFiniteIdeal_isProper {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) :
    (haarFiniteIdeal G).IsProper := by
  rw [Order.Ideal.isProper_iff_top_notMem]
  change ¬ Measure.haar (Set.univ : Set G) < ⊤
  rw [haar_univ_eq_top hnc]
  exact lt_irrefl ⊤

/-- On a non-compact locally compact `T₁` topological group `G`, `haarFiniteIdeal G` is not a
near-maximal ideal. -/
@[to_additive
  /-- On a non-compact locally compact `T₁` topological additive group `G`, `addHaarFiniteIdeal G`
  is not a near-maximal ideal. -/]
theorem not_isNearMaximal_haarFiniteIdeal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) :
    ¬ IsNearMaximal (haarFiniteIdeal G) := by
  obtain ⟨V, x, hV_open, h1V, _, hdisj⟩ := exists_disjoint_smul_open_seq hnc
  rw [isNearMaximal_iff]
  rintro ⟨u, hu⟩
  let E₀ : Set G := ⋃ k : ℕ, x (2 * k) • V
  let E₁ : Set G := ⋃ k : ℕ, x (2 * k + 1) • V
  have hE₀_open : IsOpen E₀ := isOpen_iUnion fun k ↦ hV_open.smul (x (2 * k))
  have hE₁_open : IsOpen E₁ := isOpen_iUnion fun k ↦ hV_open.smul (x (2 * k + 1))
  have hdisj_01 : Disjoint E₀ E₁ := by
    refine Set.disjoint_iUnion_left.mpr fun k ↦ Set.disjoint_iUnion_right.mpr fun l ↦ ?_
    exact hdisj (by omega)
  have hcov : E₀ᶜ ∪ E₁ᶜ = Set.univ := by
    rw [← Set.compl_inter, hdisj_01.eq_bot, Set.bot_eq_empty, Set.compl_empty]
  have hunion_u : E₀ᶜ ∪ E₁ᶜ ∈ u := hcov ▸ Filter.univ_mem
  rcases Ultrafilter.union_mem_iff.mp hunion_u with h0 | h1
  · have hmem := mem_haarFiniteIdeal_iff.mp (hu E₀ᶜ h0)
    rw [hE₀_open.isClosed_compl.closure_eq, compl_compl] at hmem
    have htop := measure_iUnion_subseq_smul_eq_top (Measure.haar (G := G)) hV_open ⟨1, h1V⟩ hdisj
      (fun a b (hab : 2 * a = 2 * b) ↦ by omega)
    exact lt_irrefl ⊤ (htop ▸ hmem)
  · have hmem := mem_haarFiniteIdeal_iff.mp (hu E₁ᶜ h1)
    rw [hE₁_open.isClosed_compl.closure_eq, compl_compl] at hmem
    have htop := measure_iUnion_subseq_smul_eq_top (Measure.haar (G := G)) hV_open ⟨1, h1V⟩ hdisj
      (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega)
    exact lt_irrefl ⊤ (htop ▸ hmem)

/-- The ideal `haarFiniteIdeal G` is left-invariant under left shifts of `G`. -/
@[to_additive
  /-- The ideal `addHaarFiniteIdeal G` is additively left-invariant under left translations of
  `G`. -/]
theorem isLeftInvariant_haarFiniteIdeal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsLeftInvariant (haarFiniteIdeal G) := by
  rw [isLeftInvariant_iff]
  intro A hA x
  rw [mem_haarFiniteIdeal_iff] at hA ⊢
  have himg : (x * ·) '' A = x • A := rfl
  rw [himg, measure_smul]
  exact hA

/-- Open sets of finite Haar measure form a base of `haarFiniteIdeal G`. -/
@[to_additive
  /-- Open sets of finite additive Haar measure form a base of `addHaarFiniteIdeal G`. -/]
theorem isIdealBase_open_haarFiniteIdeal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsIdealBase (haarFiniteIdeal G) {U : Set G | IsOpen U ∧ Measure.haar U < ⊤} := by
  rw [isIdealBase_iff]
  refine ⟨fun U hU ↦ hU.2, fun A hA ↦ ?_⟩
  obtain ⟨U, hAU, hU_open, hU_lt⟩ := Set.exists_isOpen_lt_of_lt A ⊤ hA
  exact ⟨U, ⟨hU_open, hU_lt⟩, hAU⟩

/-- On a `σ`-compact locally compact topological group `G`, `haarFiniteIdeal G` is exhaustive. -/
@[to_additive
  /-- On a `σ`-compact locally compact topological additive group `G`, `addHaarFiniteIdeal G` is
  exhaustive. -/]
theorem isExhaustive_haarFiniteIdeal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] :
    IsExhaustive (haarFiniteIdeal G) := by
  let K : CompactExhaustion G := CompactExhaustion.choice G
  rw [isExhaustive_iff]
  refine ⟨fun i ↦ interior (K (i + 1)), fun i ↦ ⟨?_, isOpen_interior⟩, ?_, ?_⟩
  · rw [mem_haarFiniteIdeal_iff]
    exact (measure_mono interior_subset).trans_lt (K.isCompact (i + 1)).measure_lt_top
  · intro i j hij
    exact interior_mono (K.subset (Nat.add_le_add_right hij 1))
  · refine Set.iUnion_eq_univ_iff.mpr fun x ↦ ?_
    obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp K.iUnion_eq x
    exact ⟨i, K.subset_interior_succ i hi⟩

/-- The ideal characteristic `\chi(\mathcal{H}_{\mathrm{fin}}(G))` equals `Order.succ (#G)`. -/
@[to_additive
  /-- The ideal characteristic `\chi(\mathcal{H}_{\mathrm{fin}}(G))` of `addHaarFiniteIdeal G`
  equals `Order.succ (#G)`. -/]
theorem idealChi_haarFiniteIdeal {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    idealChi (haarFiniteIdeal G) = Order.succ (#G) :=
  idealChi_eq_succ_of_isIdealBase_open isIdealBase_open_haarFiniteIdeal fun _ hB ↦ hB.1

/-- No subset `A ∉ haarFiniteIdeal G` is `haarFiniteIdeal G`-compact in `G`. -/
@[to_additive
  /-- No subset `A ∉ addHaarFiniteIdeal G` is `addHaarFiniteIdeal G`-compact in `G`. -/]
theorem not_isJCompact_haarFiniteIdeal_of_notMem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {A : Set G} (hA : A ∉ haarFiniteIdeal G) :
    ¬ IsJCompact (haarFiniteIdeal G) A :=
  not_isJCompact_of_isIdealBase_open_of_notMem isIdealBase_open_haarFiniteIdeal
    (fun _ hB ↦ hB.1) hA

/-- **Haar-Measure Partition Theorem**: on a locally compact non-compact Polish topological group
`G`, for any `C ∈ haarFiniteIdeal G` and any subsemigroup `S` of `G` of infinite outer Haar
measure, there exists an open set `P ⊇ C` of infinite outer Haar measure such that every finite
coloring of `S \ P` admits a family `𝒜` of closed discrete injective sequences in `S \ P` with
monochromatic pairwise disjoint finite-product sets whose union has infinite outer Haar measure
(and with each `finiteProducts a` closed and discrete whenever `haarFiniteIdeal G` is nicely
exhaustive with respect to `S`). -/
@[to_additive exists_open_haarFinite_monochromatic_finiteSums
  /-- **Haar-Measure Partition Theorem (additive form)**: on a locally compact non-compact Polish
  topological additive group `G`, for any `C ∈ addHaarFiniteIdeal G` and any additive subsemigroup
  `S` of `G` of infinite outer additive Haar measure, there exists an open set `P ⊇ C` of infinite
  outer additive Haar measure such that every finite coloring of `S \ P` admits a family `𝒜` of
  closed discrete injective sequences in `S \ P` with monochromatic pairwise disjoint finite-sum
  sets whose union has infinite outer additive Haar measure (and with each `finiteSums a` closed
  and discrete whenever `addHaarFiniteIdeal G` is additively nicely exhaustive with respect to
  `S`). -/]
theorem exists_open_haarFinite_monochromatic_finiteProducts {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] (hnc : ¬ CompactSpace G)
    {C : Set G} (hC : C ∈ haarFiniteIdeal G)
    {S : Subsemigroup G} (hS : Measure.haar (S : Set G) = ⊤) :
    ∃ P : Set G, IsOpen P ∧ C ⊆ P ∧ Measure.haar P = ⊤ ∧
      ∀ {α : Type*} [Finite α] (c : ↑((S : Set G) \ P) → α),
        ∃ 𝒜 : Set (ℕ → G),
          (∀ a ∈ 𝒜, Function.Injective a ∧ Set.range a ⊆ (S : Set G) \ P ∧
            IsClosed (Set.range a) ∧ IsDiscrete (Set.range a)) ∧
          (∃ (hsub : ∀ a ∈ 𝒜, finiteProducts a ⊆ (S : Set G) \ P) (col : α),
            ∀ a (ha : a ∈ 𝒜) x (hx : x ∈ finiteProducts a),
              c ⟨x, hsub a ha hx⟩ = col) ∧
          𝒜.PairwiseDisjoint finiteProducts ∧
          Measure.haar (⋃ a ∈ 𝒜, finiteProducts a) = ⊤ ∧
          (IsNicelyExhaustive (haarFiniteIdeal G) S →
            ∀ a ∈ 𝒜, IsClosed (finiteProducts a) ∧ IsDiscrete (finiteProducts a)) := by
  have hS_notMem : (S : Set G) ∉ haarFiniteIdeal G := by
    rw [mem_haarFiniteIdeal_iff, hS]
    exact lt_irrefl ⊤
  have hS_notComp : ¬ IsJCompact (haarFiniteIdeal G) (S : Set G) :=
    not_isJCompact_haarFiniteIdeal_of_notMem hS_notMem
  have hS_card : #S < idealChi (haarFiniteIdeal G) := by
    rw [idealChi_haarFiniteIdeal]
    exact (Cardinal.mk_set_le (S : Set G)).trans_lt (Order.lt_succ (#G))
  obtain ⟨P, hP_open, hCP, hP_notMem_imp, hPart⟩ :=
    exists_open_avoiding_monochromatic_finiteProducts
      isLeftInvariant_haarFiniteIdeal isExhaustive_haarFiniteIdeal hC hS_notComp hS_card
  have hP_notMem : P ∉ haarFiniteIdeal G := hP_notMem_imp (not_isNearMaximal_haarFiniteIdeal hnc)
  have hP_top : Measure.haar P = ⊤ := by
    rw [mem_haarFiniteIdeal_iff, not_lt_top_iff] at hP_notMem
    exact hP_notMem
  refine ⟨P, hP_open, hCP, hP_top, fun {α} _ c ↦ ?_⟩
  obtain ⟨𝒜, h𝒜_seq, h𝒜_mono, h𝒜_disj, hunion_notMem, h𝒜_nice⟩ := hPart c
  have hunion_top : Measure.haar (⋃ a ∈ 𝒜, finiteProducts a) = ⊤ := by
    rw [mem_haarFiniteIdeal_iff, not_lt_top_iff] at hunion_notMem
    exact hunion_notMem
  exact ⟨𝒜, h𝒜_seq, h𝒜_mono, h𝒜_disj, hunion_top, h𝒜_nice⟩

end NonNearMaximalAndMainHaarTheorem

/-! ### 3. Euclidean Subsemigroups and Positive Orthant Corollary -/

section EuclideanHaar

/-- The open coordinate cube `B_m = \{x \in \mathbb{R}^n : \forall i, |x_i| < m\}` in
`EuclideanSpace ℝ (Fin n)`. -/
def haarEuclideanOpenCube (n m : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| < (m : ℝ)}

/-- Definitional formula for `haarEuclideanOpenCube`. -/
theorem haarEuclideanOpenCube_def (n m : ℕ) :
    haarEuclideanOpenCube n m = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| < (m : ℝ)} := by
  rfl

/-- Membership characterization for `haarEuclideanOpenCube`. -/
@[simp, grind =]
theorem mem_haarEuclideanOpenCube_iff {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ haarEuclideanOpenCube n m ↔ ∀ i : Fin n, |x i| < (m : ℝ) := by
  rfl

private lemma isOpen_haarEuclideanOpenCube (n m : ℕ) :
    IsOpen (haarEuclideanOpenCube n m) := by
  have heq : haarEuclideanOpenCube n m =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioo (-(m : ℝ)) (m : ℝ) := by
    ext x
    simp [abs_lt]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private lemma volume_haarEuclideanOpenCube_lt_top (n m : ℕ) :
    MeasureTheory.volume (haarEuclideanOpenCube n m) < ⊤ := by
  let R : ℝ := Real.sqrt ((n : ℝ) * (m : ℝ) ^ 2)
  have hsub : haarEuclideanOpenCube n m ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (m : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : ‖x i‖ ≤ (m : ℝ) := by
        rw [Real.norm_eq_abs]
        exact (hx i).le
      exact pow_le_pow_left₀ (norm_nonneg (x i)) hi 2
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  exact (measure_mono hsub).trans_lt
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).measure_lt_top

private lemma monotone_haarEuclideanOpenCube (n : ℕ) :
    Monotone (haarEuclideanOpenCube n) := by
  intro m₁ m₂ hm x hx i
  exact (hx i).trans_le (Nat.cast_le.mpr hm)

private lemma iUnion_haarEuclideanOpenCube (n : ℕ) :
    (⋃ m : ℕ, haarEuclideanOpenCube n m) = Set.univ := by
  refine Set.iUnion_eq_univ_iff.mpr fun x ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  refine ⟨m, fun i ↦ ?_⟩
  calc
    |x i| = ‖x i‖ := (Real.norm_eq_abs (x i)).symm
    _ ≤ ‖x‖ := PiLp.norm_apply_le x i
    _ < (m : ℝ) := hm

private lemma nsmul_mem_addSubsemigroup {A : Type*} [AddMonoid A] (S : AddSubsemigroup A)
    {x : A} (hx : x ∈ S) : ∀ {k : ℕ}, 1 ≤ k → k • x ∈ S
  | 0, hk => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _ => by simpa using hx
  | k + 2, _ => by
    rw [succ_nsmul]
    exact S.add_mem (nsmul_mem_addSubsemigroup S hx (Nat.succ_pos k)) hx

/-- Every additive subsemigroup `S` of `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) with positive Lebesgue
outer measure has infinite Lebesgue outer measure. -/
theorem volume_eq_top_of_pos_addSubsemigroup_euclidean (n : ℕ) [NeZero n]
    (S : AddSubsemigroup (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin n)))) :
    MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
  have hm_ex : ∃ m : ℕ, 0 < MeasureTheory.volume ((S : Set (EuclideanSpace ℝ (Fin n))) ∩
      haarEuclideanOpenCube n m) := by
    by_contra! hzero
    have hcov : (S : Set (EuclideanSpace ℝ (Fin n))) =
        ⋃ m : ℕ, (S : Set (EuclideanSpace ℝ (Fin n))) ∩ haarEuclideanOpenCube n m := by
      rw [← Set.inter_iUnion, iUnion_haarEuclideanOpenCube, Set.inter_univ]
    have hnull : MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      rw [hcov]
      exact measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hzero m)
    exact hpos.ne' hnull
  obtain ⟨m, hm_pos⟩ := hm_ex
  have hx_ex : ∃ x ∈ S, x ≠ 0 := by
    by_contra! hall
    have hsub0 : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ {0} := fun x hx ↦ hall x hx
    have _ : NullSingletonClass
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      Cardinal.nullSingletonClass_volume_euclideanSpace n
    have hnull : MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
      measure_mono_null hsub0 (measure_singleton 0)
    exact hpos.ne' hnull
  obtain ⟨x, hxS, hx0⟩ := hx_ex
  have hi_ex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra! hcoord
    apply hx0
    ext i
    exact hcoord i
  obtain ⟨i₀, hi₀⟩ := hi_ex
  have hxi_pos : 0 < |x i₀| := abs_pos.mpr hi₀
  obtain ⟨d, hd⟩ := exists_nat_gt ((2 * (m : ℝ)) / |x i₀|)
  have hd_pos : 1 ≤ d + 1 := Nat.succ_pos d
  have hd_mul : 2 * (m : ℝ) < ((d + 1 : ℕ) : ℝ) * |x i₀| := by
    have h1 : 2 * (m : ℝ) < (d : ℝ) * |x i₀| := (div_lt_iff₀ hxi_pos).mp hd
    have h2 : (d : ℝ) * |x i₀| < ((d + 1 : ℕ) : ℝ) * |x i₀| := by
      push_cast
      linarith
    exact h1.trans h2
  let k : ℕ → ℕ := fun r ↦ (r + 1) * (d + 1)
  let O : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun r ↦ (k r • x) +ᵥ haarEuclideanOpenCube n m
  have hO_meas : ∀ r : ℕ, MeasurableSet (O r) :=
    fun r ↦ ((isOpen_haarEuclideanOpenCube n m).vadd (k r • x)).measurableSet
  have hO_disj_lt : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → Disjoint (O r₁) (O r₂) := by
    intro r₁ r₂ hlt
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases Set.mem_vadd_set.mp hz₁ with ⟨b₁, hb₁, rfl⟩
    rcases Set.mem_vadd_set.mp hz₂ with ⟨b₂, hb₂, heq⟩
    have heq_add : (k r₁ • x) + b₁ = (k r₂ • x) + b₂ := heq.symm
    have hcoord_eq : (k r₁ : ℝ) * x i₀ + b₁ i₀ = (k r₂ : ℝ) * x i₀ + b₂ i₀ := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) heq_add
      simpa only [← Nat.cast_smul_eq_nsmul ℝ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hc
    have hdiff_eq : ((k r₂ : ℝ) - (k r₁ : ℝ)) * x i₀ = b₁ i₀ - b₂ i₀ := by linarith
    have hle_k : k r₁ ≤ k r₂ := Nat.mul_le_mul_right (d + 1) (Nat.add_le_add_right hlt.le 1)
    have hk_ge : ((d + 1 : ℕ) : ℝ) ≤ (k r₂ : ℝ) - (k r₁ : ℝ) := by
      have hnat : d + 1 ≤ k r₂ - k r₁ := by
        dsimp only [k]
        have hr : 1 ≤ r₂ - r₁ := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt)
        calc
          d + 1 = 1 * (d + 1) := (one_mul _).symm
          _ ≤ (r₂ - r₁) * (d + 1) := Nat.mul_le_mul_right (d + 1) hr
          _ = (r₂ + 1) * (d + 1) - (r₁ + 1) * (d + 1) := by
            rw [← Nat.sub_mul, Nat.add_sub_add_right]
      exact (Nat.cast_le.mpr hnat).trans_eq (Nat.cast_sub hle_k)
    have hlhs : 2 * (m : ℝ) < |((k r₂ : ℝ) - (k r₁ : ℝ)) * x i₀| := by
      have hsub_nonneg : 0 ≤ (k r₂ : ℝ) - (k r₁ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hle_k)
      rw [abs_mul, abs_of_nonneg hsub_nonneg]
      exact hd_mul.trans_le (mul_le_mul_of_nonneg_right hk_ge hxi_pos.le)
    have hrhs : |b₁ i₀ - b₂ i₀| < 2 * (m : ℝ) := by
      calc
        |b₁ i₀ - b₂ i₀| ≤ |b₁ i₀| + |b₂ i₀| := abs_sub _ _
        _ < (m : ℝ) + (m : ℝ) := add_lt_add (hb₁ i₀) (hb₂ i₀)
        _ = 2 * (m : ℝ) := (two_mul (m : ℝ)).symm
    rw [hdiff_eq] at hlhs
    exact not_lt_of_ge hlhs.le hrhs
  have hO_disj : Pairwise (fun r₁ r₂ ↦ Disjoint (O r₁) (O r₂)) := by
    intro r₁ r₂ hne
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact hO_disj_lt hlt
    · exact (hne rfl).elim
    · exact (hO_disj_lt hgt).symm
  let M : Set (EuclideanSpace ℝ (Fin n)) :=
    toMeasurable MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin n)))
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hSM : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ M := subset_toMeasurable _ _
  have hMO_disj : Pairwise (fun r₁ r₂ ↦ Disjoint (M ∩ O r₁) (M ∩ O r₂)) :=
    fun _ _ hne ↦ (hO_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hMO_meas : ∀ r : ℕ, MeasurableSet (M ∩ O r) := fun r ↦ hM_meas.inter (hO_meas r)
  have htrans_sub : ∀ r : ℕ,
      (k r • x) +ᵥ ((S : Set (EuclideanSpace ℝ (Fin n))) ∩ haarEuclideanOpenCube n m) ⊆
        M ∩ O r := by
    rintro r _ ⟨y, ⟨hyS, hyB⟩, rfl⟩
    have hkx_mem : k r • x ∈ S :=
      nsmul_mem_addSubsemigroup S hxS (Nat.mul_pos (Nat.succ_pos r) hd_pos)
    exact ⟨hSM (S.add_mem hkx_mem hyS), ⟨y, hyB, rfl⟩⟩
  have hlower : ∀ r : ℕ,
      MeasureTheory.volume ((S : Set (EuclideanSpace ℝ (Fin n))) ∩ haarEuclideanOpenCube n m) ≤
        MeasureTheory.volume (M ∩ O r) := fun r ↦ by
    have hvadd_eq :
        ((k r • x) +ᵥ ((S : Set (EuclideanSpace ℝ (Fin n))) ∩ haarEuclideanOpenCube n m)) =
          (fun v ↦ -(k r • x) + v) ⁻¹'
            ((S : Set (EuclideanSpace ℝ (Fin n))) ∩ haarEuclideanOpenCube n m) := by
      ext v
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    calc
      MeasureTheory.volume ((S : Set (EuclideanSpace ℝ (Fin n))) ∩ haarEuclideanOpenCube n m) =
          MeasureTheory.volume
            ((k r • x) +ᵥ ((S : Set (EuclideanSpace ℝ (Fin n))) ∩ haarEuclideanOpenCube n m)) := by
        rw [hvadd_eq, measure_preimage_add]
      _ ≤ MeasureTheory.volume (M ∩ O r) := measure_mono (htrans_sub r)
  have htop : (⊤ : ℝ≥0∞) ≤ MeasureTheory.volume M := by
    calc
      (⊤ : ℝ≥0∞) = ∑' _r : ℕ,
          MeasureTheory.volume
            ((S : Set (EuclideanSpace ℝ (Fin n))) ∩ haarEuclideanOpenCube n m) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero hm_pos.ne').symm
      _ ≤ ∑' r : ℕ, MeasureTheory.volume (M ∩ O r) := tsum_le_tsum hlower
      _ = MeasureTheory.volume (⋃ r : ℕ, M ∩ O r) := (measure_iUnion hMO_disj hMO_meas).symm
      _ ≤ MeasureTheory.volume M := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
  rw [measure_toMeasurable] at htop
  exact top_unique htop

/-- The positive orthant additive subsemigroup
`\mathbb{R}^n_+ = \{x \in \mathbb{R}^n : \forall i, 0 < x_i\}` of `EuclideanSpace ℝ (Fin n)`. -/
def euclideanPosOrthantSubsemigroup (n : ℕ) : AddSubsemigroup (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i}
  add_mem' {a b} ha hb i := by
    rw [PiLp.add_apply]
    exact add_pos (ha i) (hb i)

/-- Definitional carrier formula for `euclideanPosOrthantSubsemigroup`. -/
theorem euclideanPosOrthantSubsemigroup_def (n : ℕ) :
    (euclideanPosOrthantSubsemigroup n : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i} := by
  rfl

/-- Membership characterization for `euclideanPosOrthantSubsemigroup`. -/
@[simp, grind =]
theorem mem_euclideanPosOrthantSubsemigroup_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanPosOrthantSubsemigroup n ↔ ∀ i : Fin n, 0 < x i := by
  rfl

/-- The open cubes `B_{i+1}` witness that `addHaarFiniteIdeal (EuclideanSpace ℝ (Fin n))` is
additively nicely exhaustive with respect to every additive subsemigroup `S` of the positive
orthant having infinite Lebesgue outer measure. -/
theorem isAddNicelyExhaustive_addHaarFiniteIdeal_euclideanPos {n : ℕ}
    {S : AddSubsemigroup (EuclideanSpace ℝ (Fin n))}
    (hS_pos : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ euclideanPosOrthantSubsemigroup n)
    (hS_top : MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin n))) = ⊤) :
    IsAddNicelyExhaustive (addHaarFiniteIdeal (EuclideanSpace ℝ (Fin n))) S := by
  rw [isAddNicelyExhaustive_iff]
  refine ⟨fun i ↦ haarEuclideanOpenCube n (i + 1), fun i ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_addHaarFiniteIdeal_euclideanSpace_iff]
    exact volume_haarEuclideanOpenCube_lt_top n (i + 1)
  · exact isOpen_haarEuclideanOpenCube n (i + 1)
  · intro i j hij
    exact monotone_haarEuclideanOpenCube n (Nat.add_le_add_right hij 1)
  · refine Set.iUnion_eq_univ_iff.mpr fun x ↦ ?_
    obtain ⟨m, hm⟩ := Set.iUnion_eq_univ_iff.mp (iUnion_haarEuclideanOpenCube n) x
    exact ⟨m, monotone_haarEuclideanOpenCube n (Nat.le_succ m) hm⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [Set.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ haarEuclideanOpenCube n (i + 1) :=
        Set.sdiff_eq_empty.mp hemp
      have hlt : MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
        (measure_mono hsub).trans_lt (volume_haarEuclideanOpenCube_lt_top n (i + 1))
      exact lt_irrefl ⊤ (hS_top ▸ hlt)
    · rintro s hs x ⟨hxS, hxNotB⟩
      refine ⟨S.add_mem hs hxS, fun hsumB ↦ hxNotB ?_⟩
      intro j
      have hs_pos : 0 < s j := hS_pos hs j
      have hx_pos : 0 < x j := hS_pos hxS j
      have hsum_lt : |s j + x j| < ((i + 1 : ℕ) : ℝ) := by
        simpa [PiLp.add_apply] using hsumB j
      rw [abs_of_pos (add_pos hs_pos hx_pos)] at hsum_lt
      rw [abs_of_pos hx_pos]
      linarith

private lemma not_compactSpace_euclideanSpace (n : ℕ) [NeZero n] :
    ¬ CompactSpace (EuclideanSpace ℝ (Fin n)) := by
  intro hcomp
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hsurj : Function.Surjective (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) := fun r ↦
    ⟨WithLp.toLp 2 (fun _ : Fin n ↦ r), rfl⟩
  have hcomp_R : IsCompact (Set.univ : Set ℝ) := by
    rw [← hsurj.range_eq, ← Set.image_univ]
    exact isCompact_univ.image (PiLp.continuous_apply 2 _ i₀)
  have hbdd : Bornology.IsBounded (Set.univ : Set ℝ) := hcomp_R.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
  have hmem := hR (Set.mem_univ (|R| + 1))
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hmem
  linarith [le_abs_self R]

/-- **Positive-Orthant Euclidean Partition Corollary**: for `n ≠ 0`, any
`C ∈ addHaarFiniteIdeal (EuclideanSpace ℝ (Fin n))`, and any additive subsemigroup `S` of
`euclideanPosOrthantSubsemigroup n` with positive Lebesgue outer measure, there exists an open set
`P ⊇ C` of infinite Lebesgue measure such that every finite coloring of `S \ P` admits a family
`𝒜` of cardinality at least `Cardinal.euclideanNonNullNumber n` consisting of closed discrete
injective sequences in `S \ P` whose finite-sum sets `finiteSums a` are closed, discrete, pairwise
disjoint, monochromatic, and have union of infinite Lebesgue outer measure. -/
theorem exists_open_haarFinite_monochromatic_finiteSums_euclideanPos (n : ℕ) [NeZero n]
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C ∈ addHaarFiniteIdeal (EuclideanSpace ℝ (Fin n)))
    {S : AddSubsemigroup (EuclideanSpace ℝ (Fin n))}
    (hS_orth : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ euclideanPosOrthantSubsemigroup n)
    (hS_pos : 0 < MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen P ∧ C ⊆ P ∧ MeasureTheory.volume P = ⊤ ∧
        ∀ {α : Type*} [Finite α] (c : ↑((S : Set (EuclideanSpace ℝ (Fin n))) \ P) → α),
          ∃ 𝒜 : Set (ℕ → EuclideanSpace ℝ (Fin n)),
            Cardinal.euclideanNonNullNumber n ≤ #𝒜 ∧
            (∀ a ∈ 𝒜, Function.Injective a ∧
              Set.range a ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) \ P ∧
              IsClosed (finiteSums a) ∧ IsDiscrete (finiteSums a)) ∧
            (∃ (hsub : ∀ a ∈ 𝒜, finiteSums a ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) \ P)
              (col : α),
              ∀ a (ha : a ∈ 𝒜) x (hx : x ∈ finiteSums a),
                c ⟨x, hsub a ha hx⟩ = col) ∧
            𝒜.PairwiseDisjoint finiteSums ∧
            MeasureTheory.volume (⋃ a ∈ 𝒜, finiteSums a) = ⊤ := by
  have hS_vol_top : MeasureTheory.volume (S : Set (EuclideanSpace ℝ (Fin n))) = ⊤ :=
    volume_eq_top_of_pos_addSubsemigroup_euclidean n S hS_pos
  have hS_haar_top : Measure.addHaar (S : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
    have hnot : (S : Set (EuclideanSpace ℝ (Fin n))) ∉
        addHaarFiniteIdeal (EuclideanSpace ℝ (Fin n)) := by
      rw [mem_addHaarFiniteIdeal_euclideanSpace_iff, hS_vol_top]
      exact lt_irrefl ⊤
    rwa [mem_addHaarFiniteIdeal_iff, not_lt_top_iff] at hnot
  have hNice : IsAddNicelyExhaustive (addHaarFiniteIdeal (EuclideanSpace ℝ (Fin n))) S :=
    isAddNicelyExhaustive_addHaarFiniteIdeal_euclideanPos hS_orth hS_vol_top
  obtain ⟨P, hP_open, hCP, hP_haar_top, hPart⟩ :=
    exists_open_haarFinite_monochromatic_finiteSums (not_compactSpace_euclideanSpace n) hC
      hS_haar_top
  have hP_vol_top : MeasureTheory.volume P = ⊤ := by
    have hnot : P ∉ addHaarFiniteIdeal (EuclideanSpace ℝ (Fin n)) := by
      rw [mem_addHaarFiniteIdeal_iff, hP_haar_top]
      exact lt_irrefl ⊤
    rwa [mem_addHaarFiniteIdeal_euclideanSpace_iff, not_lt_top_iff] at hnot
  refine ⟨P, hP_open, hCP, hP_vol_top, fun {α} _ c ↦ ?_⟩
  obtain ⟨𝒜, h𝒜_seq, h𝒜_mono, h𝒜_disj, hunion_haar_top, h𝒜_nice⟩ := hPart c
  have hunion_vol_top : MeasureTheory.volume (⋃ a ∈ 𝒜, finiteSums a) = ⊤ := by
    have hnot : (⋃ a ∈ 𝒜, finiteSums a) ∉ addHaarFiniteIdeal (EuclideanSpace ℝ (Fin n)) := by
      rw [mem_addHaarFiniteIdeal_iff, hunion_haar_top]
      exact lt_irrefl ⊤
    rwa [mem_addHaarFiniteIdeal_euclideanSpace_iff, not_lt_top_iff] at hnot
  have hcard : Cardinal.euclideanNonNullNumber n ≤ #𝒜 := by
    by_contra! hlt
    have hale : ℵ₁ ≤ Cardinal.euclideanNonNullNumber n :=
      Cardinal.aleph_one_le_euclideanNonNullNumber n
    have hunion_eq : (⋃ a ∈ 𝒜, finiteSums a) = ⋃ a : 𝒜, finiteSums a.1 := Set.biUnion_eq_iUnion _ _
    have hmk_le : #(⋃ a ∈ 𝒜, finiteSums a) ≤ #𝒜 * ℵ₀ := by
      rw [hunion_eq]
      calc
        #(⋃ a : 𝒜, finiteSums a.1) ≤ Cardinal.sum (fun a : 𝒜 ↦ #(finiteSums a.1)) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _a : 𝒜 ↦ (ℵ₀ : Cardinal.{0})) :=
          Cardinal.sum_le_sum _ _ fun a ↦
            Cardinal.le_aleph0_iff_set_countable.mpr (countable_finiteSums a.1)
        _ = #𝒜 * ℵ₀ := Cardinal.sum_const' _ _
    have hprod_lt : #𝒜 * ℵ₀ < Cardinal.euclideanNonNullNumber n := by
      rcases le_or_gt (#𝒜) ℵ₀ with hle₀ | hgt₀
      · calc
          #𝒜 * ℵ₀ ≤ ℵ₀ * ℵ₀ := mul_le_mul' hle₀ le_rfl
          _ = ℵ₀ := Cardinal.aleph0_mul_aleph0
          _ < ℵ₁ := Cardinal.aleph0_lt_aleph_one
          _ ≤ Cardinal.euclideanNonNullNumber n := hale
      · have hmax : #𝒜 * ℵ₀ = #𝒜 :=
          Cardinal.mul_eq_left hgt₀.le hgt₀.le Cardinal.aleph0_ne_zero
        rwa [hmax]
    have hnull : MeasureTheory.volume (⋃ a ∈ 𝒜, finiteSums a) = 0 := by
      refine Measure.measure_eq_zero_of_card_lt_nonNullNumber ?_
      rw [← Cardinal.euclideanNonNullNumber_def]
      exact hmk_le.trans_lt hprod_lt
    exact ENNReal.top_ne_zero (hunion_vol_top.symm.trans hnull)
  refine ⟨𝒜, hcard, ?_, h𝒜_mono, h𝒜_disj, hunion_vol_top⟩
  intro a ha
  exact ⟨(h𝒜_seq a ha).1, (h𝒜_seq a ha).2.1, (h𝒜_nice hNice a ha).1, (h𝒜_nice hNice a ha).2⟩

end EuclideanHaar

/-! ### 4. Precompact Topological Group Obstruction -/

section PrecompactObstruction

open scoped PaperLib.UltrafilterSemigroup

private lemma finiteProducts_drop_subset {H : Type*} [Semigroup H] (a : ℕ → H) {m n : ℕ}
    (hmn : m ≤ n) :
    finiteProducts (fun k ↦ a (n + k)) ⊆ finiteProducts (fun k ↦ a (m + k)) := by
  intro x hx
  obtain ⟨r, idx, hidx, rfl⟩ := mem_finiteProducts_iff_exists_strictMono.mp hx
  refine mem_finiteProducts_iff_exists_strictMono.mpr
    ⟨r, fun i ↦ (n - m) + idx i, fun i j hij ↦ Nat.add_lt_add_left (hidx hij) _, ?_⟩
  congr 1
  ext i
  rw [← Nat.add_assoc, Nat.add_sub_of_le hmn]

private lemma head_mul_mem_finiteProducts {H : Type*} [Semigroup H] (b : ℕ → H) (m : ℕ)
    {y : H} (hy : y ∈ finiteProducts (fun k ↦ b ((m + 1) + k))) :
    b m * y ∈ finiteProducts b := by
  obtain ⟨s, idx₂, hidx₂, rfl⟩ := mem_finiteProducts_iff_exists_strictMono.mp hy
  let idx' : Fin (s + 2) → ℕ := Fin.cons m (fun j ↦ (m + 1) + idx₂ j)
  have hidx' : StrictMono idx' := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j' =>
        simp only [idx', Fin.cons_zero, Fin.cons_succ]
        omega
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ (Fin.lt_def.mp hij)).elim
      | succ j' =>
        simp only [idx', Fin.cons_succ]
        exact Nat.add_lt_add_left (hidx₂ (Fin.succ_lt_succ_iff.mp hij)) _
  refine mem_finiteProducts_iff_exists_strictMono.mpr ⟨s + 1, idx', hidx', ?_⟩
  rw [finSuccProd_succ]
  rfl

private lemma finSuccProd_mul_mem_finiteProducts {H : Type*} [Semigroup H] (b : ℕ → H) :
    ∀ {r : ℕ} (idx₁ : Fin (r + 1) → ℕ), StrictMono idx₁ →
      ∀ {M : ℕ} {y : H}, idx₁ (Fin.last r) < M →
        y ∈ finiteProducts (fun k ↦ b (M + k)) →
        finSuccProd (fun i ↦ b (idx₁ i)) * y ∈ finiteProducts b
  | 0, idx₁, _, M, y, hlt, hy => by
    rw [finSuccProd_zero]
    exact head_mul_mem_finiteProducts b (idx₁ 0)
      (finiteProducts_drop_subset b (Nat.succ_le_of_lt hlt) hy)
  | r + 1, idx₁, hidx₁, M, y, hlt, hy => by
    rw [finSuccProd_succ, mul_assoc]
    let k₀ : ℕ := idx₁ 0
    let idx_tail : Fin (r + 1) → ℕ := fun i ↦ idx₁ i.succ - (k₀ + 1)
    have hlt_all : ∀ i : Fin (r + 1), k₀ + 1 ≤ idx₁ i.succ :=
      fun i ↦ Nat.succ_le_of_lt (hidx₁ (Fin.succ_pos i))
    have htail_mono : StrictMono idx_tail := fun i j hij ↦ by
      have h1 := hlt_all i
      have h2 := hidx₁ (Fin.succ_lt_succ_iff.mpr hij)
      dsimp only [idx_tail]
      omega
    have hlast_lt : idx_tail (Fin.last r) < M - (k₀ + 1) := by
      dsimp only [idx_tail]
      have hlast_eq : (Fin.last r).succ = Fin.last (r + 1) := Fin.succ_last r
      have hlast_ge := hlt_all (Fin.last r)
      rw [hlast_eq] at hlast_ge ⊢
      omega
    have hy_shift : y ∈ finiteProducts (fun k ↦ b ((k₀ + 1) + ((M - (k₀ + 1)) + k))) := by
      have hM_ge : k₀ + 1 ≤ M := (hlt_all (Fin.last r)).trans ((Fin.succ_last r).symm ▸ hlt.le)
      have heq : (fun k ↦ b ((k₀ + 1) + ((M - (k₀ + 1)) + k))) = (fun k ↦ b (M + k)) := by
        ext k
        rw [← Nat.add_assoc, Nat.add_sub_of_le hM_ge]
      rwa [heq]
    have htail_prod :=
      finSuccProd_mul_mem_finiteProducts (fun k ↦ b ((k₀ + 1) + k)) idx_tail htail_mono
        hlast_lt hy_shift
    have hprod_eq :
        finSuccProd (fun i ↦ b ((k₀ + 1) + idx_tail i)) =
          finSuccProd (fun i ↦ b (idx₁ i.succ)) := by
      congr 1
      ext i
      dsimp only [idx_tail]
      rw [Nat.add_sub_of_le (hlt_all i)]
    rw [hprod_eq] at htail_prod
    exact head_mul_mem_finiteProducts b k₀ htail_prod

/-- For every sequence `a : ℕ → H` in a semigroup `H`, there exists an idempotent ultrafilter
`u : Ultrafilter H` containing `finiteProducts a`. -/
theorem exists_idempotent_ultrafilter_finiteProducts_mem {H : Type*} [Semigroup H]
    (a : ℕ → H) :
    ∃ u : Ultrafilter H, u * u = u ∧ finiteProducts a ∈ u := by
  let T : ℕ → Set H := fun n ↦ finiteProducts (fun k ↦ a (n + k))
  let Mset : Set (Ultrafilter H) := ⋂ n : ℕ, {v : Ultrafilter H | T n ∈ v}
  have hT_anti : Antitone T := fun m n hmn ↦ finiteProducts_drop_subset a hmn
  have hgen_neBot : (Filter.generate (Set.range T)).NeBot := by
    refine Filter.generate_neBot_iff.mpr fun t hts htfin ↦ ?_
    classical
    let _ := htfin.fintype
    let idxOf : t → ℕ := fun U ↦ (hts U.2).choose
    let N : ℕ := Finset.univ.sup idxOf
    refine ⟨a N, Set.mem_sInter.mpr fun U hUt ↦ ?_⟩
    have hspec : T (idxOf ⟨U, hUt⟩) = U := (hts hUt).choose_spec
    rw [← hspec]
    have hle : idxOf ⟨U, hUt⟩ ≤ N := Finset.le_sup (f := idxOf) (Finset.mem_univ (⟨U, hUt⟩ : t))
    exact hT_anti hle (by simpa [T] using apply_mem_finiteProducts (fun k ↦ a (N + k)) 0)
  let v₀ : Ultrafilter H := Ultrafilter.of (Filter.generate (Set.range T))
  have hM_ne : Mset.Nonempty :=
    ⟨v₀, Set.mem_iInter.mpr fun n ↦ Ultrafilter.of_le _ (Filter.mem_generate_of_mem ⟨n, rfl⟩)⟩
  have hM_closed : IsClosed Mset :=
    isClosed_iInter fun n ↦ ultrafilter_isClosed_basic (T n)
  have hM_mul : ∀ p ∈ Mset, ∀ q ∈ Mset, p * q ∈ Mset := by
    intro p hp q hq
    refine Set.mem_iInter.mpr fun n ↦ ?_
    change T n ∈ p * q
    rw [Ultrafilter.mem_mul_iff_leftPreimageSet]
    refine Filter.mem_of_superset (Set.mem_iInter.mp hp n) fun x hx ↦ ?_
    obtain ⟨r, idx₁, hidx₁, rfl⟩ := mem_finiteProducts_iff_exists_strictMono.mp hx
    let M_idx : ℕ := idx₁ (Fin.last r) + 1
    refine Filter.mem_of_superset (Set.mem_iInter.mp hq (n + M_idx)) fun y hy ↦ ?_
    have hy' : y ∈ finiteProducts (fun k ↦ a (n + (M_idx + k))) := by
      simpa [T, Nat.add_assoc] using hy
    exact finSuccProd_mul_mem_finiteProducts (fun k ↦ a (n + k)) idx₁ hidx₁
      (Nat.lt_succ_self _) hy'
  obtain ⟨v, hvM, hvidem⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left Mset hM_ne hM_closed.isCompact hM_mul
  have h0 : T 0 ∈ v := Set.mem_iInter.mp hvM 0
  have hT0 : T 0 = finiteProducts a := by simp [T]
  exact ⟨v, hvidem, hT0 ▸ h0⟩

/-- Additive counterpart of `exists_idempotent_ultrafilter_finiteProducts_mem`: for every sequence
`a : ℕ → H` in an additive semigroup `H`, there exists an additive idempotent ultrafilter
`u : Ultrafilter H` containing `finiteSums a`. -/
theorem exists_addIdempotent_ultrafilter_finiteSums_mem {H : Type*} [AddSemigroup H]
    (a : ℕ → H) :
    ∃ u : Ultrafilter H, u + u = u ∧ finiteSums a ∈ u := by
  let aM : ℕ → Multiplicative H := fun n ↦ Multiplicative.ofAdd (a n)
  obtain ⟨v, hvidem, hvfp⟩ := exists_idempotent_ultrafilter_finiteProducts_mem aM
  let u : Ultrafilter H := (Ultrafilter.multiplicativeHomeomorph H).symm v
  have huidem : u + u = u := by
    dsimp only [u]
    rw [← Ultrafilter.multiplicativeHomeomorph_symm_mul, hvidem]
  have hprod_eq : ∀ {r : ℕ} (f : Fin (r + 1) → H),
      Multiplicative.toAdd (finSuccProd (fun i ↦ Multiplicative.ofAdd (f i))) = finSuccSum f := by
    intro r
    induction r with
    | zero => intro f; rfl
    | succ r ih =>
      intro f
      rw [finSuccProd_succ, finSuccSum_succ, toAdd_mul, toAdd_ofAdd, ih]
  have hfs_u : finiteSums a ∈ u := by
    dsimp only [u]
    rw [Ultrafilter.multiplicativeHomeomorph_symm_apply, Ultrafilter.mem_map]
    refine Filter.mem_of_superset hvfp fun x hx ↦ ?_
    rw [Set.mem_preimage]
    obtain ⟨r, idx, hidx, rfl⟩ := mem_finiteProducts_iff_exists_strictMono.mp hx
    exact mem_finiteSums_iff_exists_strictMono.mpr
      ⟨r, idx, hidx, (hprod_eq (fun i ↦ a (idx i))).symm⟩
  exact ⟨u, huidem, hfs_u⟩

attribute [to_additive existing exists_addIdempotent_ultrafilter_finiteSums_mem]
  exists_idempotent_ultrafilter_finiteProducts_mem

/-- Every idempotent ultrafilter on a precompact topological group converges to the identity `1`. -/
theorem tendsto_one_of_isIdempotentElem_isPrecompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalGroup.IsPrecompact G] {u : Ultrafilter G}
    (hu : u * u = u) :
    (u : Filter G) ≤ 𝓝 (1 : G) := by
  intro W hW
  have hcont : ContinuousAt (fun p : G × G ↦ p.1⁻¹ * p.2) (1, 1) := by fun_prop
  have hpre : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' W ∈ 𝓝 ((1, 1) : G × G) :=
    hcont.preimage_mem_nhds (by simpa using hW)
  rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hpre
  obtain ⟨V, hV, hVV⟩ := hpre
  obtain ⟨F, hF⟩ := TopologicalGroup.IsPrecompact.exists_finset_cover V hV
  let fam : Set (Set G) := (fun g : G ↦ g • V) '' (F : Set G)
  have hcov : ⋃₀ fam = Set.univ := by
    simpa [fam, Set.sUnion_image] using hF
  obtain ⟨_, ⟨g, _, rfl⟩, hgV⟩ :=
    (Ultrafilter.finite_sUnion_mem_iff (F.finite_toSet.image _)).mp (hcov ▸ Filter.univ_mem)
  obtain ⟨x, hx⟩ := Ultrafilter.nonempty_of_mem
    (Ultrafilter.betaStar_mem_of_isIdempotentElem hu hgV)
  obtain ⟨hx_gV, hxy_u⟩ := Ultrafilter.mem_betaStar_iff.mp hx
  rcases Set.mem_smul_set.mp hx_gV with ⟨v₁, hv₁, rfl⟩
  refine Filter.mem_of_superset hxy_u fun y hy ↦ ?_
  rcases Set.mem_smul_set.mp hy with ⟨v₂, hv₂, hxy_eq⟩
  have heq_mul : g * v₂ = (g * v₁) * y := hxy_eq
  have hy_eq : y = v₁⁻¹ * v₂ := by
    have h1 : g * (v₁ * y) = g * v₂ := by
      rw [← mul_assoc, heq_mul]
    have h2 : v₁ * y = v₂ := mul_left_cancel h1
    calc
      y = v₁⁻¹ * (v₁ * y) := (inv_mul_cancel_left v₁ y).symm
      _ = v₁⁻¹ * v₂ := by rw [h2]
  rw [hy_eq]
  exact hVV (Set.mk_mem_prod hv₁ hv₂)

/-- Every additive idempotent ultrafilter on a precompact topological additive group converges to
`0`. -/
theorem tendsto_zero_of_isAddIdempotentElem_isPrecompact {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [TopologicalAddGroup.IsPrecompact G]
    {u : Ultrafilter G} (hu : u + u = u) :
    (u : Filter G) ≤ 𝓝 (0 : G) := by
  intro W hW
  have hcont : ContinuousAt (fun p : G × G ↦ -p.1 + p.2) (0, 0) := by fun_prop
  have hpre : (fun p : G × G ↦ -p.1 + p.2) ⁻¹' W ∈ 𝓝 ((0, 0) : G × G) :=
    hcont.preimage_mem_nhds (by simpa using hW)
  rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hpre
  obtain ⟨V, hV, hVV⟩ := hpre
  obtain ⟨F, hF⟩ := TopologicalAddGroup.IsPrecompact.exists_finset_cover V hV
  let fam : Set (Set G) := (fun g : G ↦ g +ᵥ V) '' (F : Set G)
  have hcov : ⋃₀ fam = Set.univ := by
    simpa [fam, Set.sUnion_image] using hF
  obtain ⟨_, ⟨g, _, rfl⟩, hgV⟩ :=
    (Ultrafilter.finite_sUnion_mem_iff (F.finite_toSet.image _)).mp (hcov ▸ Filter.univ_mem)
  let q := Ultrafilter.multiplicativeHomeomorph G u
  have hq : q * q = q := by
    dsimp only [q]
    rw [← Ultrafilter.multiplicativeHomeomorph_map_add, hu]
  have hgVq : Multiplicative.toAdd ⁻¹' (g +ᵥ V) ∈ q := by
    dsimp only [q]
    rw [Ultrafilter.multiplicativeHomeomorph_apply, Ultrafilter.mem_map]
    exact hgV
  have hbeta := Ultrafilter.betaStar_mem_of_isIdempotentElem hq hgVq
  obtain ⟨xM, hxM⟩ := Ultrafilter.nonempty_of_mem hbeta
  obtain ⟨hx_gV, hxy_q⟩ := Ultrafilter.mem_betaStar_iff.mp hxM
  dsimp only [q] at hxy_q
  rw [Ultrafilter.multiplicativeHomeomorph_apply, Ultrafilter.mem_map] at hxy_q
  let x₀ : G := Multiplicative.toAdd xM
  have hx₀_gV : x₀ ∈ g +ᵥ V := hx_gV
  rcases Set.mem_vadd_set.mp hx₀_gV with ⟨v₁, hv₁, hx_eq⟩
  refine Filter.mem_of_superset hxy_q fun y hy ↦ ?_
  have hxy_gV : x₀ + y ∈ g +ᵥ V := hy
  rcases Set.mem_vadd_set.mp hxy_gV with ⟨v₂, hv₂, hxy_eq⟩
  have hx_add : g + v₁ = x₀ := hx_eq
  have hxy_add : g + v₂ = x₀ + y := hxy_eq
  have hy_eq : y = -v₁ + v₂ := by
    have h1 : g + (v₁ + y) = g + v₂ := by
      rw [← add_assoc, hx_add, hxy_add]
    have h2 : v₁ + y = v₂ := add_left_cancel h1
    calc
      y = -v₁ + (v₁ + y) := (neg_add_cancel_left v₁ y).symm
      _ = -v₁ + v₂ := by rw [h2]
  rw [hy_eq]
  exact hVV (Set.mk_mem_prod hv₁ hv₂)

attribute [to_additive existing tendsto_zero_of_isAddIdempotentElem_isPrecompact]
  tendsto_one_of_isIdempotentElem_isPrecompact

/-- Specialization to compact topological groups: every idempotent ultrafilter on a compact
topological group `H` converges to `1`. -/
@[to_additive tendsto_zero_of_isAddIdempotentElem_compactSpace
  /-- Specialization to compact topological additive groups: every additive idempotent ultrafilter
  on a compact topological additive group `H` converges to `0`. -/]
theorem tendsto_one_of_isIdempotentElem_compactSpace {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] {u : Ultrafilter H} (hu : u * u = u) :
    (u : Filter H) ≤ 𝓝 (1 : H) :=
  tendsto_one_of_isIdempotentElem_isPrecompact hu

/-- **Precompact Group Obstruction**: in every precompact topological group `G`, the identity `1`
lies in `closure (finiteProducts a)` for every sequence `a : ℕ → G`. -/
@[to_additive zero_mem_closure_finiteSums_of_isPrecompact
  /-- **Precompact Additive Group Obstruction**: in every precompact topological additive group `G`,
  `0` lies in `closure (finiteSums a)` for every sequence `a : ℕ → G`. -/]
theorem one_mem_closure_finiteProducts_of_isPrecompact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalGroup.IsPrecompact G] (a : ℕ → G) :
    (1 : G) ∈ closure (finiteProducts a) := by
  obtain ⟨u, hu_idem, hfp⟩ := exists_idempotent_ultrafilter_finiteProducts_mem a
  have hle : (u : Filter G) ≤ 𝓝 (1 : G) := tendsto_one_of_isIdempotentElem_isPrecompact hu_idem
  rw [mem_closure_iff_nhds]
  intro U hU
  exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (hle hU) hfp)

end PrecompactObstruction

/-! ### 5. Intended-Domain Witnesses -/

section Witnesses

private lemma finSuccSum_pos_nat :
    ∀ {r : ℕ} (f : Fin (r + 1) → ℕ), (∀ i, 1 ≤ f i) → 1 ≤ finSuccSum f
  | 0, f, hf => by simpa using hf 0
  | r + 1, f, hf => by
    rw [finSuccSum_succ]
    have htail := finSuccSum_pos_nat (fun i ↦ f i.succ) fun i ↦ hf i.succ
    omega

/-- Joint intended-domain witness verifying:
1. `exists_open_haarFinite_monochromatic_finiteSums` on `(ℝ, +)`,
2. `exists_open_haarFinite_monochromatic_finiteSums_euclideanPos` on `EuclideanSpace ℝ (Fin 1)`
   with the positive-orthant subsemigroup and non-null cardinal lower bound
   `Cardinal.euclideanNonNullNumber 1 ≤ #𝒜`, and
3. `zero_mem_closure_finiteSums_of_isPrecompact` on the precompact group `UnitAddCircle` along an
   injective irrational-rotation sequence whose finite-sum set avoids `0` and hence fails to be
   closed. -/
theorem exists_nontrivial_haarMeasure_witness :
    (∃ P : Set ℝ, IsOpen P ∧ Set.Icc (-1 : ℝ) 1 ⊆ P ∧ Measure.addHaar P = ⊤ ∧
      ∃ 𝒜 : Set (ℕ → ℝ),
        (∀ a ∈ 𝒜, Function.Injective a ∧ IsClosed (Set.range a) ∧ IsDiscrete (Set.range a)) ∧
        𝒜.PairwiseDisjoint finiteSums ∧
        Measure.addHaar (⋃ a ∈ 𝒜, finiteSums a) = ⊤) ∧
    (∃ P : Set (EuclideanSpace ℝ (Fin 1)),
      IsOpen P ∧ MeasureTheory.volume P = ⊤ ∧
      ∃ 𝒜 : Set (ℕ → EuclideanSpace ℝ (Fin 1)),
        Cardinal.euclideanNonNullNumber 1 ≤ #𝒜 ∧
        (∀ a ∈ 𝒜, Function.Injective a ∧ IsClosed (finiteSums a) ∧ IsDiscrete (finiteSums a)) ∧
        𝒜.PairwiseDisjoint finiteSums ∧
        MeasureTheory.volume (⋃ a ∈ 𝒜, finiteSums a) = ⊤) ∧
    (∃ a : ℕ → UnitAddCircle,
      Function.Injective a ∧
      (0 : UnitAddCircle) ∈ closure (finiteSums a) ∧
      (0 : UnitAddCircle) ∉ finiteSums a ∧
      ¬ IsClosed (finiteSums a)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hnc_R : ¬ CompactSpace ℝ := fun h ↦ by
      obtain ⟨R, hR⟩ := (isCompact_univ (X := ℝ)).isBounded.subset_closedBall (0 : ℝ)
      have hmem := hR (Set.mem_univ (|R| + 1))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hmem
      linarith [le_abs_self R]
    have hC_R : Set.Icc (-1 : ℝ) 1 ∈ addHaarFiniteIdeal ℝ := by
      rw [mem_addHaarFiniteIdeal_iff]
      exact isCompact_Icc.measure_lt_top
    let S_R : AddSubsemigroup ℝ :=
      { carrier := Set.Ioi (0 : ℝ)
        add_mem' := fun ha hb ↦ add_pos ha hb }
    have hS_R_top : Measure.addHaar (S_R : Set ℝ) = ⊤ := by
      have hvol : MeasureTheory.volume (S_R : Set ℝ) = ⊤ := by
        change MeasureTheory.volume (Set.Ioi (0 : ℝ)) = ⊤
        simp
      have hnot : (S_R : Set ℝ) ∉ addHaarFiniteIdeal ℝ := by
        rw [mem_addHaarFiniteIdeal_iff_measure_lt_top MeasureTheory.volume, hvol]
        exact lt_irrefl ⊤
      rwa [mem_addHaarFiniteIdeal_iff, not_lt_top_iff] at hnot
    obtain ⟨P, hP_open, hCP, hP_top, hPart⟩ :=
      exists_open_haarFinite_monochromatic_finiteSums hnc_R hC_R hS_R_top
    obtain ⟨𝒜, h𝒜_seq, _, h𝒜_disj, hunion_top, _⟩ :=
      hPart (fun x : ↑((S_R : Set ℝ) \ P) ↦ decide ((x : ℝ) < 1))
    exact ⟨P, hP_open, hCP, hP_top, 𝒜,
      fun a ha ↦ ⟨(h𝒜_seq a ha).1, (h𝒜_seq a ha).2.2.1, (h𝒜_seq a ha).2.2.2⟩,
      h𝒜_disj, hunion_top⟩
  · have hC_E : (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∈
        addHaarFiniteIdeal (EuclideanSpace ℝ (Fin 1)) := (addHaarFiniteIdeal _).bot_mem
    let S_E : AddSubsemigroup (EuclideanSpace ℝ (Fin 1)) := euclideanPosOrthantSubsemigroup 1
    have hsub_open :
        {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, 0 < x i} =
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ioi (0 : ℝ) := by
      ext x
      simp [Fin.forall_fin_one]
    have hS_E_open : IsOpen (S_E : Set (EuclideanSpace ℝ (Fin 1))) := by
      change IsOpen {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, 0 < x i}
      rw [hsub_open]
      exact isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 0)
    have hS_E_ne : (S_E : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), fun _ ↦ zero_lt_one⟩
    have hS_E_pos : 0 < MeasureTheory.volume (S_E : Set (EuclideanSpace ℝ (Fin 1))) :=
      hS_E_open.measure_pos MeasureTheory.volume hS_E_ne
    obtain ⟨P, hP_open, _, hP_top, hPart⟩ :=
      exists_open_haarFinite_monochromatic_finiteSums_euclideanPos 1 hC_E Subset.rfl hS_E_pos
    obtain ⟨𝒜, hcard, h𝒜_seq, _, h𝒜_disj, hunion_top⟩ :=
      hPart (fun x : ↑((S_E : Set (EuclideanSpace ℝ (Fin 1))) \ P) ↦ decide ((x.1 0) < 1))
    exact ⟨P, hP_open, hP_top, 𝒜, hcard,
      fun a ha ↦ ⟨(h𝒜_seq a ha).1, (h𝒜_seq a ha).2.2.1, (h𝒜_seq a ha).2.2.2⟩,
      h𝒜_disj, hunion_top⟩
  · let a : ℕ → UnitAddCircle :=
      fun n ↦ QuotientAddGroup.mk (((n + 1 : ℕ) : ℝ) * Real.sqrt 2)
    have ha_inj : Function.Injective a := by
      intro m n hmn
      have hdiff := (QuotientAddGroup.eq_iff_sub_mem).mp hmn
      rw [AddSubgroup.mem_zmultiples_iff] at hdiff
      obtain ⟨z, hz⟩ := hdiff
      by_contra hne
      let d : ℤ := (m : ℤ) - (n : ℤ)
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Int.ofNat_injective.ne hne)
      have hd_real_ne : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
      have hz' : (z : ℝ) = ((m : ℝ) + 1) * Real.sqrt 2 - ((n : ℝ) + 1) * Real.sqrt 2 := by
        simpa [zsmul_one] using hz
      have hrat : Real.sqrt 2 = (z : ℝ) / (d : ℝ) := by
        refine (eq_div_iff hd_real_ne).mpr ?_
        have hd_cast : (d : ℝ) = (m : ℝ) - (n : ℝ) := by
          dsimp only [d]
          push_cast
          rfl
        rw [hd_cast]
        linarith
      have hq : Real.sqrt 2 = ((z : ℚ) / (d : ℚ) : ℚ) := by
        push_cast
        exact hrat
      exact irrational_sqrt_two ⟨_, hq.symm⟩
    have h0_cl : (0 : UnitAddCircle) ∈ closure (finiteSums a) :=
      zero_mem_closure_finiteSums_of_isPrecompact a
    have hquot_sum : ∀ {r : ℕ} (f : Fin (r + 1) → ℕ),
        finSuccSum (fun i ↦ a (f i)) =
          QuotientAddGroup.mk
            (((finSuccSum (fun i ↦ f i + 1) : ℕ) : ℝ) * Real.sqrt 2) := by
      intro r
      induction r with
      | zero => intro f; rfl
      | succ r ih =>
        intro f
        rw [finSuccSum_succ, finSuccSum_succ, ih]
        change QuotientAddGroup.mk _ + QuotientAddGroup.mk _ = QuotientAddGroup.mk _
        rw [← QuotientAddGroup.mk_add]
        congr 1
        push_cast
        ring
    have h0_not : (0 : UnitAddCircle) ∉ finiteSums a := by
      intro hmem
      obtain ⟨r, idx, _, hsum⟩ := mem_finiteSums_iff_exists_strictMono.mp hmem
      rw [hquot_sum idx] at hsum
      let k : ℕ := finSuccSum (fun i ↦ idx i + 1)
      have hk_pos : 1 ≤ k := finSuccSum_pos_nat (fun i ↦ idx i + 1) fun i ↦ Nat.succ_pos _
      have hk_mem := (QuotientAddGroup.eq_zero_iff _).mp hsum.symm
      rw [AddSubgroup.mem_zmultiples_iff] at hk_mem
      obtain ⟨z, hz⟩ := hk_mem
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrat : Real.sqrt 2 = (z : ℝ) / (k : ℝ) := by
        refine (eq_div_iff hk_ne).mpr ?_
        have hz' : (z : ℝ) = (k : ℝ) * Real.sqrt 2 := by simpa [zsmul_one] using hz
        linarith
      have hq : Real.sqrt 2 = ((z : ℚ) / (k : ℚ) : ℚ) := by
        push_cast
        exact hrat
      exact irrational_sqrt_two ⟨_, hq.symm⟩
    have hnot_cl : ¬ IsClosed (finiteSums a) := fun hcl ↦
      h0_not (hcl.closure_eq ▸ h0_cl)
    exact ⟨a, ha_inj, h0_cl, h0_not, hnot_cl⟩

end Witnesses

end Papers.arxiv_2608_31088
