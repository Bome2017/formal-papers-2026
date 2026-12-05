module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Reiter Sørensen, Heidi Søgaard
   Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted, "Bounds on the Posterior-to-Prior
   Ratios for Inclusion Belief under Bounded Differential Privacy", arXiv:2608.30473,
   https://arxiv.org/abs/2608.30473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30473.ProbabilisticDP
import Mathlib.Data.Set.Card

/-!
# Bounds on Posterior-to-Prior Inclusion-Belief Ratios (`inclusionBelief.tex`)

Formalization of Section 4 (`inclusionBelief.tex`, L1–211) of
Sørensen, Christensen, Jørgensen, and Bøgsted (`arXiv:2608.30473v1`), proved under standard Lean
axioms: all-but-one inclusion combinatorics (`\label{eq:inclusionInference}`,
`\label{eq:auxiliaryEvent}`), pointwise Radon–Nikodym characterization of pDP
(`\label{thm:pointwisepDP}`, `\label{eq:pointwisepDP}`), union bad regions and subadditivity,
conditional non-inclusion density bounds (`\label{lem:probBounds}`, `\label{eq:lemineq}`),
mixture slack compensation (`\label{eq:stillHolds}`), posterior-to-prior ratio bounds under pDP
(`\label{thm:pDPRatioBounds}`, `\label{eq:pDPBounds}`) and ADP (`\label{cor:adpPostPriorBounds}`,
`\label{eq:ADPBounds}`), prior-independent bounds (`\label{eq:priorIndep}`), and a Gaussian
mechanism non-vacuity witness.

## Conditioning Domain and Source Discrepancy Notes (`arXiv:2608.30473v1`)

1. **Conditioning domain $P_{M, X}(t, \mathcal{A}) > 0$ (`inclusionBelief.tex`, L22)**:
   For `\label{lem:probBounds}`, multiplicative density bounds hold unconditionally $\nu$-a.e.,
   divided bounds hold $\nu$-a.e. wherever $0 < p_x(t)$ and unconditionally $P_x$-a.e. For
   `\label{thm:pDPRatioBounds}` and `\label{cor:adpPostPriorBounds}`, positivity
   $P_{M, X}(t, \mathcal{A}) > 0$ implies $0 < p_x(t)$ $\nu$-a.e. outside $S_x^\delta$, so the
   ratio bounds hold $\nu$-a.e. directly on the paper's conditioning domain without requiring
   $\nu \ll P_x$, as well as unconditionally $P_x$-a.e.
2. **Strict slack inequality $\delta' < \delta$ in `\label{cor:adpPostPriorBounds}`** (L189–193):
   Repaired from $\delta \in [\delta', 1)$ (where $\delta - \delta' = 0$) to $\delta' < \delta$,
   matching `\label{cor:adptopdp}` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2608_30473

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## 1. Combinatorics of All-But-One Inclusion and Auxiliary Events -/

section Combinatorics

variable {Ω : Type*} {n m : ℕ}

/-- Every realization in `inclusionEvent X i ∩ auxEvent X xminus` has underlying dataset
`insert i xminus`. -/
theorem dataset_eq_insert_of_mem_inclusion_inter_aux {X : Ω → PopulationDataset n m} (hm : 1 ≤ m)
    {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1) {ω : Ω}
    (hω : ω ∈ inclusionEvent X i ∩ auxEvent X xminus) : (X ω).1 = insert i xminus := by
  rcases hω with ⟨hinc, haux⟩
  rw [mem_inclusionEvent] at hinc; rw [mem_auxEvent] at haux
  symm; apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hinc haux)
  rw [(X ω).2, Finset.card_insert_of_notMem hi, hcard]; omega

/-- All realizations in `inclusionEvent X i ∩ auxEvent X xminus` map to the same dataset `x`. -/
theorem eq_of_mem_image_inclusion_inter_aux {X : Ω → PopulationDataset n m} (hm : 1 ≤ m)
    {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    {x : PopulationDataset n m} (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) {ω : Ω}
    (hω : ω ∈ inclusionEvent X i ∩ auxEvent X xminus) : X ω = x := by
  rcases hx with ⟨ω₀, hω₀, rfl⟩
  exact Subtype.ext ((dataset_eq_insert_of_mem_inclusion_inter_aux hm hi hcard hω).trans
    (dataset_eq_insert_of_mem_inclusion_inter_aux hm hi hcard hω₀).symm)

/-- When $x \in X(I_i \cap \mathcal{A})$, `intensityMeasure` on $I_i \cap \mathcal{A}$ factors as
$p_x(t)\, \mathbb{P}(I_i \cap \mathcal{A})$. -/
theorem intensityMeasure_inclusion_inter_aux [MeasurableSpace Ω] {T : Type*} [MeasurableSpace T]
    (P : Measure Ω) {X : Ω → PopulationDataset n m} (hX : Measurable X)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) (hm : 1 ≤ m)
    {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    {x : PopulationDataset n m} (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    intensityMeasure P X M ν t (inclusionEvent X i ∩ auxEvent X xminus) =
      mechDensity M ν x t * P.real (inclusionEvent X i ∩ auxEvent X xminus) := by
  have hmeas := (measurableSet_inclusionEvent hX i).inter (measurableSet_auxEvent hX xminus)
  rw [intensityMeasure_def, setIntegral_congr_fun hmeas fun ω hω ↦ by
      rw [eq_of_mem_image_inclusion_inter_aux hm hi hcard hx hω],
    setIntegral_const, smul_eq_mul, mul_comm]

/-- Any dataset in $X(I_i \cap \mathcal{A})$ and any dataset in $X(I_i^c \cap \mathcal{A})$ are
adjacent in `populationGraph n m`. -/
theorem adj_of_mem_inclusion_of_mem_compl_aux {X : Ω → PopulationDataset n m} (hm : 1 ≤ m)
    {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    {x x' : PopulationDataset n m} (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus))
    (hx' : x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)) :
    (populationGraph n m).Adj x x' := by
  rcases hx with ⟨ω, hω, rfl⟩; rcases hx' with ⟨ω', ⟨hni', haux'⟩, rfl⟩
  rw [mem_auxEvent] at haux'
  have hx_eq := dataset_eq_insert_of_mem_inclusion_inter_aux hm hi hcard hω
  rw [replaceOneGraph_adj_iff]
  refine ⟨fun heq ↦ hni' ?_, xminus, by omega, hx_eq ▸ Finset.subset_insert i xminus, haux'⟩
  rw [mem_inclusionEvent, ← heq, hx_eq]; exact Finset.mem_insert_self i xminus

/-- Any dataset in $X(I_i \cap \mathcal{A})$ and any dataset in $X(I_i^c \cap \mathcal{A})$ have
unit graph distance $d(x, x') = 1$ in `populationGraph n m`. -/
theorem dataUniverseDist_eq_one_of_mem_inclusion_of_mem_compl_aux {X : Ω → PopulationDataset n m}
    (hm : 1 ≤ m) {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus)
    (hcard : xminus.card = m - 1) {x x' : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus))
    (hx' : x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)) :
    dataUniverseDist (populationGraph n m) x x' = 1 := by
  exact (dataUniverseDist_eq_one_iff_adj _ _ _).mpr
    (adj_of_mem_inclusion_of_mem_compl_aux hm hi hcard hx hx')

private theorem le_pop_of_card_xminus (hm : 1 ≤ m) {i : Fin n} {xminus : Finset (Fin n)}
    (hi : i ∉ xminus) (hcard : xminus.card = m - 1) : m ≤ n := by
  have hle : (insert i xminus).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_insert_of_notMem hi, hcard, Finset.card_univ, Fintype.card_fin] at hle; omega

/-- Finite set of all size-$m$ population datasets excluding $i$ and containing $x^-$. -/
def nonInclusionCompletions (n m : ℕ) (i : Fin n) (xminus : Finset (Fin n)) :
    Finset (PopulationDataset n m) := Finset.univ.filter fun x' ↦ i ∉ x'.1 ∧ xminus ⊆ x'.1
/-- Unfolding formula for `nonInclusionCompletions`. -/
theorem nonInclusionCompletions_def (n m : ℕ) (i : Fin n) (xminus : Finset (Fin n)) :
    nonInclusionCompletions n m i xminus =
      Finset.univ.filter fun x' ↦ i ∉ x'.1 ∧ xminus ⊆ x'.1 := by rfl
/-- Membership characterization for `nonInclusionCompletions`. -/
@[simp] theorem mem_nonInclusionCompletions {i : Fin n} {xminus : Finset (Fin n)}
    (x' : PopulationDataset n m) :
    x' ∈ nonInclusionCompletions n m i xminus ↔ i ∉ x'.1 ∧ xminus ⊆ x'.1 := by
  simp [nonInclusionCompletions]

/-- Exact cardinality $n - m$ of size-$m$ population datasets excluding $i$ and containing
$x^-$. -/
theorem card_nonInclusionCompletions (hm : 1 ≤ m) {i : Fin n} {xminus : Finset (Fin n)}
    (hi : i ∉ xminus) (hcard : xminus.card = m - 1) :
    (nonInclusionCompletions n m i xminus).card = n - m := by
  have hins_card : (insert i xminus).card = m := by
    rw [Finset.card_insert_of_notMem hi, hcard]; omega
  symm
  calc n - m
      = ((Finset.univ : Finset (Fin n)) \ insert i xminus).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hins_card]
    _ = (nonInclusionCompletions n m i xminus).card := by
          refine Finset.card_bij
            (fun j hj ↦ ⟨insert j xminus, by
              have hj' : j ∉ xminus := fun h ↦
                (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem h)
              rw [Finset.card_insert_of_notMem hj', hcard]; omega⟩)
            (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ _ heq ↦ ?_) (fun x' hx' ↦ ?_)
          · have hne : i ≠ j := fun h ↦
              (Finset.mem_sdiff.mp hj).2 (h ▸ Finset.mem_insert_self i xminus)
            exact (mem_nonInclusionCompletions _).mpr
              ⟨by simp [Finset.mem_insert, hne, hi], Finset.subset_insert j xminus⟩
          · have heq' : insert j₁ xminus = insert j₂ xminus := Subtype.ext_iff.mp heq
            have hj₁_not : j₁ ∉ xminus := fun h ↦
              (Finset.mem_sdiff.mp hj₁).2 (Finset.mem_insert_of_mem h)
            exact (Finset.mem_insert.mp (heq' ▸ Finset.mem_insert_self j₁ xminus)).resolve_right
              hj₁_not
          · rw [mem_nonInclusionCompletions] at hx'
            have hsdiff_card : (x'.1 \ xminus).card = 1 := by
              have hadd := Finset.card_sdiff_add_card_eq_card hx'.2
              rw [x'.2, hcard] at hadd; omega
            rcases Finset.card_eq_one.mp hsdiff_card with ⟨j, hj⟩
            have hj_mem : j ∈ x'.1 ∧ j ∉ xminus := by
              have hjs : j ∈ x'.1 \ xminus := hj ▸ Finset.mem_singleton_self j
              simpa [Finset.mem_sdiff] using hjs
            refine ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun h ↦
              (Finset.mem_insert.mp h).elim (fun hji ↦ hx'.1 (hji ▸ hj_mem.1)) hj_mem.2⟩,
              Subtype.ext ?_⟩
            have hunion := Finset.sdiff_union_of_subset hx'.2
            rwa [hj, Finset.singleton_union] at hunion

private theorem image_compl_aux_subset (X : Ω → PopulationDataset n m) (i : Fin n)
    (xminus : Finset (Fin n)) :
    X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ⊆
      (nonInclusionCompletions n m i xminus : Set (PopulationDataset n m)) := by
  rintro _ ⟨ω, ⟨hni, haux⟩, rfl⟩
  rw [Set.mem_compl_iff, mem_inclusionEvent] at hni; rw [mem_auxEvent] at haux
  exact Finset.mem_coe.mpr ((mem_nonInclusionCompletions _).mpr ⟨hni, haux⟩)

/-- The number of realized non-inclusion datasets in $X(I_i^c \cap \mathcal{A})$ is at most
$n - m$. -/
theorem ncard_image_compl_aux_le (X : Ω → PopulationDataset n m) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1) :
    (X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)).ncard ≤ n - m := by
  calc (X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)).ncard
      ≤ (nonInclusionCompletions n m i xminus : Set (PopulationDataset n m)).ncard :=
          Set.ncard_le_ncard (image_compl_aux_subset X i xminus) (Finset.finite_toSet _)
    _ = n - m := by rw [Set.ncard_coe_finset, card_nonInclusionCompletions hm hi hcard]

/-- When every non-inclusion completion has positive prior mass under `P`, the realized
non-inclusion image $X(I_i^c \cap \mathcal{A})$ has exact cardinality $n - m$. -/
theorem ncard_image_compl_aux_eq [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → PopulationDataset n m} (hm : 1 ≤ m) {i : Fin n} {xminus : Finset (Fin n)}
    (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hsupp : ∀ x' ∈ nonInclusionCompletions n m i xminus, 0 < P.real (X ⁻¹' {x'})) :
    (X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)).ncard = n - m := by
  have heq : X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) =
      (nonInclusionCompletions n m i xminus : Set (PopulationDataset n m)) := by
    refine Set.Subset.antisymm (image_compl_aux_subset X i xminus) fun x' hx' ↦ ?_
    rw [Finset.mem_coe] at hx'
    have hne : (X ⁻¹' {x'}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hpos := hsupp x' hx'; simp [hemp] at hpos
    rcases hne with ⟨ω, hω⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [mem_nonInclusionCompletions, ← hω] at hx'
    exact ⟨ω, ⟨by simpa [mem_inclusionEvent] using hx'.1,
      (mem_auxEvent X xminus ω).mpr hx'.2⟩, hω⟩
  rw [heq, Set.ncard_coe_finset, card_nonInclusionCompletions hm hi hcard]

end Combinatorics

/-! ## 2. Pointwise Radon–Nikodym Characterization of pDP (`\label{thm:pointwisepDP}`) -/

/-- Pointwise Radon–Nikodym characterization of $(\varepsilon, \delta)$-probabilistic differential
privacy under domination by a $\sigma$-finite reference measure $\nu$. -/
theorem isProbDPMechanism_iff_ae_mechDensity {X₀ T : Type*} [MeasurableSpace T]
    (G : SimpleGraph X₀) (M : DataReleaseMechanism X₀ T) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x, M.law x ≪ ν) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsProbDPMechanism G M ε δ ↔
      ∀ x x' : X₀, dataUniverseDist G x x' = 1 →
        ∃ B : Set T, MeasurableSet B ∧ (M.law x).real B ≤ δ ∧
          ∀ᵐ t ∂ν, t ∉ B →
            Real.exp (-ε) * mechDensity M ν x' t ≤ mechDensity M ν x t ∧
              mechDensity M ν x t ≤ Real.exp ε * mechDensity M ν x' t := by
  rw [isProbDPMechanism_iff]
  refine ⟨fun ⟨_, _, h⟩ x x' hd ↦ ?_, fun h ↦ ⟨hε, hδ, fun x x' hd ↦ ?_⟩⟩
  · rcases h x x' hd with ⟨B, hBad, hle⟩
    have hae := (InformationTheory.isProbabilisticBadRegion_iff_ae_rnDeriv ν
      (hdom x) (hdom x') hBad.measurableSet).mp hBad
    exact ⟨B, hBad.measurableSet, hle, by simpa only [← mechDensity_def] using hae⟩
  · rcases h x x' hd with ⟨B, hB, hle, hae⟩
    refine ⟨B, ?_, hle⟩
    rw [InformationTheory.isProbabilisticBadRegion_iff_ae_rnDeriv ν (hdom x) (hdom x') hB]
    simpa only [← mechDensity_def] using hae

/-! ## 3. Canonical Union Bad Region $S_x^\delta$ and Union Failure Probability Bounds -/

/-- Canonical union bad region
$S_x^\delta = \bigcup_{x' \in X(I_i^c \cap \mathcal{A})} S_{x, x'}^\delta$ built from pairwise
minimal $\varepsilon$-bad regions. -/
noncomputable def unionBadRegion {Ω : Type*} {n m : ℕ} {T : Type*} [MeasurableSpace T] (ε : ℝ)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (X : Ω → PopulationDataset n m)
    (i : Fin n) (xminus : Finset (Fin n)) (x : PopulationDataset n m) : Set T :=
  ⋃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus),
    InformationTheory.minimalBadRegion ε (M.law x) (M.law x')
/-- Unfolding formula for `unionBadRegion`. -/
theorem unionBadRegion_def {Ω : Type*} {n m : ℕ} {T : Type*} [MeasurableSpace T] (ε : ℝ)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (X : Ω → PopulationDataset n m)
    (i : Fin n) (xminus : Finset (Fin n)) (x : PopulationDataset n m) :
    unionBadRegion ε M X i xminus x =
      ⋃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus),
        InformationTheory.minimalBadRegion ε (M.law x) (M.law x') := by rfl
/-- Membership characterization for `unionBadRegion`. -/
@[simp] theorem mem_unionBadRegion {Ω : Type*} {n m : ℕ} {T : Type*} [MeasurableSpace T] (ε : ℝ)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (X : Ω → PopulationDataset n m)
    (i : Fin n) (xminus : Finset (Fin n)) (x : PopulationDataset n m) (t : T) :
    t ∈ unionBadRegion ε M X i xminus x ↔
      ∃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus),
        t ∈ InformationTheory.minimalBadRegion ε (M.law x) (M.law x') := by
  simp [unionBadRegion]

section UnionBadRegionAPI

variable {Ω : Type*} {n m : ℕ} {T : Type*} [MeasurableSpace T]

/-- Measurability of the union over $X(I_i^c \cap \mathcal{A})$ of any measurable family. -/
theorem measurableSet_biUnion_compl_aux (X : Ω → PopulationDataset n m) (i : Fin n)
    (xminus : Finset (Fin n)) {B : PopulationDataset n m → Set T}
    (hB : ∀ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), MeasurableSet (B x')) :
    MeasurableSet (⋃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), B x') := by
  exact (Set.toFinite _).measurableSet_biUnion hB

/-- Measurability of `unionBadRegion`. -/
theorem measurableSet_unionBadRegion (ε : ℝ) (M : DataReleaseMechanism (PopulationDataset n m) T)
    (X : Ω → PopulationDataset n m) (i : Fin n) (xminus : Finset (Fin n))
    (x : PopulationDataset n m) : MeasurableSet (unionBadRegion ε M X i xminus x) := by
  exact measurableSet_biUnion_compl_aux X i xminus fun x' _ ↦
    InformationTheory.measurableSet_minimalBadRegion ε (M.law x) (M.law x')

/-- General union bound for any family `B : PopulationDataset n m → Set T` whose per-neighbour
probabilities under `M.law x` are at most $\delta$. -/
theorem law_biUnion_compl_aux_le_ncard_mul (M : DataReleaseMechanism (PopulationDataset n m) T)
    (X : Ω → PopulationDataset n m) (i : Fin n) (xminus : Finset (Fin n))
    (x : PopulationDataset n m) {δ : ℝ} {B : PopulationDataset n m → Set T}
    (hB : ∀ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), (M.law x).real (B x') ≤ δ) :
    (M.law x).real (⋃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), B x') ≤
      ((X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)).ncard : ℝ) * δ := by
  classical
  let S := X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)
  let F := S.toFinset
  have hU : (⋃ x' ∈ S, B x') = ⋃ x' ∈ F, B x' := by simp [F]
  rw [hU, Set.ncard_eq_toFinset_card' S]
  exact (measureReal_biUnion_finset_le F B).trans
    ((Finset.sum_le_sum fun x' hx' ↦ hB x' (Set.mem_toFinset.mp hx')).trans (by simp))

/-- General union bound $\le (n - m)\delta$ for any family `B : PopulationDataset n m → Set T`
with $(M.\mathrm{law}\, x)(B\, x') \le \delta$ on $X(I_i^c \cap \mathcal{A})$. -/
theorem law_biUnion_compl_aux_le (M : DataReleaseMechanism (PopulationDataset n m) T)
    (X : Ω → PopulationDataset n m) (hm : 1 ≤ m) {i : Fin n} {xminus : Finset (Fin n)}
    (hi : i ∉ xminus) (hcard : xminus.card = m - 1) (x : PopulationDataset n m) {δ : ℝ}
    (hδ : 0 ≤ δ) {B : PopulationDataset n m → Set T}
    (hB : ∀ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), (M.law x).real (B x') ≤ δ) :
    (M.law x).real (⋃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), B x') ≤
      (n - m : ℝ) * δ := by
  rw [← Nat.cast_sub (le_pop_of_card_xminus hm hi hcard)]
  exact (law_biUnion_compl_aux_le_ncard_mul M X i xminus x hB).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ncard_image_compl_aux_le X hm hi hcard)) hδ)

/-- Under $(\varepsilon, \delta)$-pDP, $P_x(S_x^\delta)$ is at most
$|X(I_i^c \cap \mathcal{A})|\, \delta$. -/
theorem law_unionBadRegion_le_ncard_mul {ε δ : ℝ}
    {M : DataReleaseMechanism (PopulationDataset n m) T}
    (hM : IsProbDPMechanism (populationGraph n m) M ε δ) (X : Ω → PopulationDataset n m)
    (hm : 1 ≤ m) {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus)
    (hcard : xminus.card = m - 1) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    (M.law x).real (unionBadRegion ε M X i xminus x) ≤
      ((X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)).ncard : ℝ) * δ := by
  rcases (isProbDPMechanism_iff _ _ _ _).mp hM with ⟨_, _, hdp⟩
  rw [unionBadRegion_def]
  refine law_biUnion_compl_aux_le_ncard_mul M X i xminus x fun x' hx' ↦ ?_
  rcases hdp x x' (dataUniverseDist_eq_one_of_mem_inclusion_of_mem_compl_aux hm hi hcard hx hx')
    with ⟨_, hBad', hle'⟩
  exact (InformationTheory.measureReal_minimalBadRegion_le hBad').trans hle'

/-- Under $(\varepsilon, \delta)$-pDP, $P_x(S_x^\delta) \le (n - m)\delta$. -/
theorem law_unionBadRegion_le {ε δ : ℝ} {M : DataReleaseMechanism (PopulationDataset n m) T}
    (hM : IsProbDPMechanism (populationGraph n m) M ε δ) (X : Ω → PopulationDataset n m)
    (hm : 1 ≤ m) {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus)
    (hcard : xminus.card = m - 1) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    (M.law x).real (unionBadRegion ε M X i xminus x) ≤ (n - m : ℝ) * δ := by
  rcases (isProbDPMechanism_iff _ _ _ _).mp hM with ⟨_, hδ, _⟩
  rw [← Nat.cast_sub (le_pop_of_card_xminus hm hi hcard)]
  exact (law_unionBadRegion_le_ncard_mul hM X hm hi hcard hx).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ncard_image_compl_aux_le X hm hi hcard)) hδ)

end UnionBadRegionAPI

/-! ## 4. Conditional Non-Inclusion Density Bounds (`\label{lem:probBounds}`) -/

/-- Under $P_x \ll \nu$, `mechDensity M ν x` is strictly positive $P_x$-almost everywhere. -/
theorem ae_law_mechDensity_pos {X₀ T : Type*} [MeasurableSpace T]
    (M : DataReleaseMechanism X₀ T) (ν : Measure T) [SigmaFinite ν] (x : X₀)
    (hdom : M.law x ≪ ν) : ∀ᵐ t ∂(M.law x), 0 < mechDensity M ν x t := by
  let Z : Set T := {t | mechDensity M ν x t ≤ 0}
  have hreal : (M.law x).real Z = 0 := by
    rw [← setIntegral_mechDensity M ν x hdom Z]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      le_antisymm ht (mechDensity_nonneg M ν x t)
  have hnull : M.law x Z = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top (M.law x) Z)
  rw [ae_iff]; convert hnull using 2; ext t; simp [Z]

section Lemma2

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {T : Type*} [MeasurableSpace T]

private theorem measureReal_eq_sum_preimage (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {C : Set Ω} (hC : MeasurableSet C) :
    P.real C = ∑ x' : PopulationDataset n m, P.real (C ∩ X ⁻¹' {x'}) := by
  have hU : C = ⋃ x' ∈ (Finset.univ : Finset (PopulationDataset n m)), C ∩ X ⁻¹' {x'} := by
    ext ω; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (PopulationDataset n m)))
      (fun x' ↦ C ∩ X ⁻¹' {x'}) := fun x₁ _ x₂ _ hne ↦
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
  conv_lhs => rw [hU]
  exact measureReal_biUnion_finset hdisj (fun x' _ ↦ hC.inter (hX (measurableSet_singleton x')))
    (fun _ _ ↦ measure_ne_top P _)

/-- General bad-region family version of the multiplicative conditional non-inclusion density
bounds. -/
theorem condMechDensity_mul_bounds_ae_nu_biUnion (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {i : Fin n} {xminus : Finset (Fin n)}
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) (x : PopulationDataset n m) {B : PopulationDataset n m → Set T}
    (hB : ∀ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus),
      InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') (B x')) :
    ∀ᵐ t ∂ν, t ∉ (⋃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), B x') →
      Real.exp (-ε) * mechDensity M ν x t ≤
          condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ∧
        condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ≤
          Real.exp ε * mechDensity M ν x t := by
  let C := (inclusionEvent X i)ᶜ ∩ auxEvent X xminus
  have hC_meas : MeasurableSet C :=
    (measurableSet_inclusionEvent hX i).compl.inter (measurableSet_auxEvent hX xminus)
  have hae_each : ∀ x' : PopulationDataset n m, ∀ᵐ t ∂ν, x' ∈ X '' C → t ∉ B x' →
      Real.exp (-ε) * mechDensity M ν x t ≤ mechDensity M ν x' t ∧
        mechDensity M ν x' t ≤ Real.exp ε * mechDensity M ν x t := fun x' ↦ by
    by_cases hx' : x' ∈ X '' C
    · have hBadSymm := (hB x' hx').symm
      have hae := (InformationTheory.isProbabilisticBadRegion_iff_ae_rnDeriv ν
        (hdom x') (hdom x) hBadSymm.measurableSet).mp hBadSymm
      filter_upwards [hae] with t ht _ htB; simpa only [← mechDensity_def] using ht htB
    · exact Filter.Eventually.of_forall fun _ hmem ↦ absurd hmem hx'
  filter_upwards [ae_all_iff.mpr hae_each] with t ht htU
  have hsumP := measureReal_eq_sum_preimage P hX hC_meas
  have hterm : ∀ x' : PopulationDataset n m,
      Real.exp (-ε) * mechDensity M ν x t * P.real (C ∩ X ⁻¹' {x'}) ≤
          mechDensity M ν x' t * P.real (C ∩ X ⁻¹' {x'}) ∧
        mechDensity M ν x' t * P.real (C ∩ X ⁻¹' {x'}) ≤
          Real.exp ε * mechDensity M ν x t * P.real (C ∩ X ⁻¹' {x'}) := fun x' ↦ by
    by_cases hx' : x' ∈ X '' C
    · have hbounds := ht x' hx' fun hmem ↦ htU (Set.mem_biUnion hx' hmem)
      exact ⟨mul_le_mul_of_nonneg_right hbounds.1 measureReal_nonneg,
        mul_le_mul_of_nonneg_right hbounds.2 measureReal_nonneg⟩
    · have hemp : C ∩ X ⁻¹' {x'} = ∅ := Set.eq_empty_of_forall_notMem fun ω ⟨hωC, hωx⟩ ↦
        hx' ⟨ω, hωC, hωx⟩
      simp [hemp]
  rw [condMechDensity_def]
  refine ⟨(le_div_iff₀ hcompl).mpr ?_, (div_le_iff₀ hcompl).mpr ?_⟩ <;>
    rw [intensityMeasure_eq_sum P hX M ν t C, hsumP, Finset.mul_sum]
  · exact Finset.sum_le_sum fun x' _ ↦ (hterm x').1
  · exact Finset.sum_le_sum fun x' _ ↦ (hterm x').2

/-- Multiplicative conditional non-inclusion density bounds outside `unionBadRegion`, holding
$\nu$-almost everywhere under $P_{x'} \ll \nu$. -/
theorem condMechDensity_mul_bounds_ae_nu (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {i : Fin n} {xminus : Finset (Fin n)}
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) (x : PopulationDataset n m) :
    ∀ᵐ t ∂ν, t ∉ unionBadRegion ε M X i xminus x →
      Real.exp (-ε) * mechDensity M ν x t ≤
          condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ∧
        condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ≤
          Real.exp ε * mechDensity M ν x t := by
  rw [unionBadRegion_def]
  exact condMechDensity_mul_bounds_ae_nu_biUnion P hX hcompl M ε ν hdom x fun x' _ ↦
    InformationTheory.isProbabilisticBadRegion_minimalBadRegion ε (M.law x) (M.law x')

/-- Divided conditional non-inclusion density bounds holding $\nu$-a.e. outside `unionBadRegion`
wherever $0 < p_x(t)$. -/
theorem condMechDensity_div_bounds_ae_nu_of_pos (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {i : Fin n} {xminus : Finset (Fin n)}
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) (x : PopulationDataset n m) :
    ∀ᵐ t ∂ν, t ∉ unionBadRegion ε M X i xminus x → 0 < mechDensity M ν x t →
      Real.exp (-ε) ≤
          condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
            mechDensity M ν x t ∧
        condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
            mechDensity M ν x t ≤ Real.exp ε := by
  filter_upwards [condMechDensity_mul_bounds_ae_nu P hX hcompl M ε ν hdom x] with t ht htU hpos
  exact ⟨(le_div_iff₀ hpos).mpr (ht htU).1, (div_le_iff₀ hpos).mpr (ht htU).2⟩

/-- Divided conditional non-inclusion density bounds holding $\nu$-a.e. outside `unionBadRegion`
when $\nu \ll P_x$. -/
theorem condMechDensity_div_bounds_ae_nu (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {i : Fin n} {xminus : Finset (Fin n)}
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) (x : PopulationDataset n m) (hν : ν ≪ M.law x) :
    ∀ᵐ t ∂ν, t ∉ unionBadRegion ε M X i xminus x →
      Real.exp (-ε) ≤
          condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
            mechDensity M ν x t ∧
        condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
            mechDensity M ν x t ≤ Real.exp ε := by
  filter_upwards [condMechDensity_div_bounds_ae_nu_of_pos P hX hcompl M ε ν hdom x,
    hν.ae_le (ae_law_mechDensity_pos M ν x (hdom x))] with t ht hpos htU
  exact ht htU hpos

/-- Divided conditional non-inclusion density bounds holding unconditionally $P_x$-a.e. outside
`unionBadRegion`. -/
theorem condMechDensity_div_bounds_ae_law (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {i : Fin n} {xminus : Finset (Fin n)}
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) (x : PopulationDataset n m) :
    ∀ᵐ t ∂(M.law x), t ∉ unionBadRegion ε M X i xminus x →
      Real.exp (-ε) ≤
          condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
            mechDensity M ν x t ∧
        condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
            mechDensity M ν x t ≤ Real.exp ε := by
  have hae := (hdom x).ae_le (condMechDensity_div_bounds_ae_nu_of_pos P hX hcompl M ε ν hdom x)
  filter_upwards [hae, ae_law_mechDensity_pos M ν x (hdom x)] with t ht hpos htU
  exact ht htU hpos

end Lemma2

/-! ## 5. Mixture Slack Compensation and Conservativeness (`\label{eq:stillHolds}`) -/

section MixtureCompensation

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {T : Type*} [MeasurableSpace T]

/-- Under a uniform conditional prior on $S_{\mathrm{compl}} = X(I_i^c \cap \mathcal{A})$,
`condMechDensity` equals the arithmetic mean of `mechDensity M ν x' t`. -/
theorem condMechDensity_eq_avg_of_uniform (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T)
    {i : Fin n} {xminus : Finset (Fin n)} (S_compl : Finset (PopulationDataset n m))
    (hS : (S_compl : Set (PopulationDataset n m)) =
      X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (hunif : ∀ x' ∈ S_compl, ∀ x'' ∈ S_compl,
      P.real (((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ∩ X ⁻¹' {x'}) =
        P.real (((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ∩ X ⁻¹' {x''})) :
    condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) =
      (∑ x' ∈ S_compl, mechDensity M ν x' t) / (S_compl.card : ℝ) := by
  let C := (inclusionEvent X i)ᶜ ∩ auxEvent X xminus
  have hC_meas : MeasurableSet C :=
    (measurableSet_inclusionEvent hX i).compl.inter (measurableSet_auxEvent hX xminus)
  have hzero : ∀ x' : PopulationDataset n m, x' ∉ S_compl → P.real (C ∩ X ⁻¹' {x'}) = 0 :=
    fun x' hx' ↦ by
      have hemp : C ∩ X ⁻¹' {x'} = ∅ := Set.eq_empty_of_forall_notMem fun ω ⟨hωC, hωx⟩ ↦
        hx' (Finset.mem_coe.mp (hS.symm ▸ ⟨ω, hωC, hωx⟩))
      simp [hemp]
  have hP_eq : P.real C = ∑ x' ∈ S_compl, P.real (C ∩ X ⁻¹' {x'}) := by
    rw [measureReal_eq_sum_preimage P hX hC_meas]
    exact (Finset.sum_subset (Finset.subset_univ S_compl) fun x' _ hx' ↦ hzero x' hx').symm
  have hne : S_compl.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hP_eq; linarith
  rcases hne with ⟨x₀, hx₀⟩
  let c := P.real (C ∩ X ⁻¹' {x₀})
  have hP_card : P.real C = (S_compl.card : ℝ) * c := by
    rw [hP_eq, Finset.sum_congr rfl fun x' hx' ↦ hunif x' hx' x₀ hx₀, Finset.sum_const,
      nsmul_eq_mul]
  have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, mul_zero] at hP_card; linarith
  have hint : intensityMeasure P X M ν t C = (∑ x' ∈ S_compl, mechDensity M ν x' t) * c := by
    rw [intensityMeasure_eq_sum P hX M ν t C,
      ← Finset.sum_subset (Finset.subset_univ S_compl) fun x' _ hx' ↦ by simp [hzero x' hx'],
      Finset.sum_congr rfl fun x' hx' ↦ by rw [hunif x' hx' x₀ hx₀], ← Finset.sum_mul]
  rw [condMechDensity_def, hint, hP_card, mul_div_mul_right _ _ hc_ne]

/-- Mixture slack compensation: if one neighbour $x_q \in S_{\mathrm{compl}}$ exceeds
$e^\varepsilon p_x(t)$ while all $x' \ne x_q$ lie in
$[e^{-\varepsilon} p_x(t), e^\varepsilon p_x(t)]$ and compensate the excess, the uniform-mixture
ratio remains in $[e^{-\varepsilon}, e^\varepsilon]$. -/
theorem mixture_slack_compensation_bounds (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T)
    {i : Fin n} {xminus : Finset (Fin n)} (S_compl : Finset (PopulationDataset n m))
    (hS : (S_compl : Set (PopulationDataset n m)) =
      X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (hunif : ∀ x' ∈ S_compl, ∀ x'' ∈ S_compl,
      P.real (((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ∩ X ⁻¹' {x'}) =
        P.real (((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ∩ X ⁻¹' {x''}))
    {ε : ℝ} (hε : 0 ≤ ε) {x xq : PopulationDataset n m} (hx_pos : 0 < mechDensity M ν x t)
    (hxq : xq ∈ S_compl) (hviol : Real.exp ε * mechDensity M ν x t < mechDensity M ν xq t)
    (hothers : ∀ x' ∈ S_compl.erase xq,
      Real.exp (-ε) * mechDensity M ν x t ≤ mechDensity M ν x' t ∧
        mechDensity M ν x' t ≤ Real.exp ε * mechDensity M ν x t)
    (hslack : mechDensity M ν xq t - Real.exp ε * mechDensity M ν x t ≤
      ((S_compl.card : ℝ) - 1) * (Real.exp ε * mechDensity M ν x t) -
        ∑ x' ∈ S_compl.erase xq, mechDensity M ν x' t) :
    Real.exp (-ε) ≤
        condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
          mechDensity M ν x t ∧
      condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
          mechDensity M ν x t ≤ Real.exp ε := by
  have havg := condMechDensity_eq_avg_of_uniform P hX M ν t S_compl hS hcompl hunif
  have hcard_pos : (0 : ℝ) < (S_compl.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨xq, hxq⟩)
  have hsplit := (Finset.add_sum_erase S_compl (fun x' ↦ mechDensity M ν x' t) hxq).symm
  have herase_card : ((S_compl.erase xq).card : ℝ) = (S_compl.card : ℝ) - 1 := by
    have hc : ((S_compl.erase xq).card : ℝ) + 1 = (S_compl.card : ℝ) :=
      by exact_mod_cast Finset.card_erase_add_one hxq
    linarith
  have hxq_low : Real.exp (-ε) * mechDensity M ν x t ≤ mechDensity M ν xq t :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hx_pos.le).trans hviol.le
  have hrest : ((S_compl.erase xq).card : ℝ) * (Real.exp (-ε) * mechDensity M ν x t) ≤
      ∑ x' ∈ S_compl.erase xq, mechDensity M ν x' t := by
    simpa using Finset.sum_le_sum fun x' hx' ↦ (hothers x' hx').1
  rw [herase_card] at hrest; rw [havg]
  refine ⟨(le_div_iff₀ hx_pos).mpr ?_, (div_le_iff₀ hx_pos).mpr ?_⟩
  · rw [le_div_iff₀ hcard_pos, hsplit]; linarith
  · rw [div_le_iff₀ hcard_pos, hsplit]; linarith

/-- Conservativeness of `unionBadRegion`: the $P_x$-probability that `condMechDensity` violates
the divided $[e^{-\varepsilon}, e^\varepsilon]$ bounds is at most $P_x(S_x^\delta)$. -/
theorem law_condMechDensity_failure_le_unionBadRegion (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {i : Fin n} {xminus : Finset (Fin n)}
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) (x : PopulationDataset n m) :
    (M.law x).real
        {t : T | ¬ (Real.exp (-ε) ≤
            condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
              mechDensity M ν x t ∧
          condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
              mechDensity M ν x t ≤ Real.exp ε)} ≤
      (M.law x).real (unionBadRegion ε M X i xminus x) := by
  have hae := condMechDensity_div_bounds_ae_law P hX hcompl M ε ν hdom x
  refine ENNReal.toReal_mono (measure_ne_top (M.law x) _) (measure_mono_ae ?_)
  filter_upwards [hae] with t ht hfail; by_contra hnU; exact hfail (ht hnU)

end MixtureCompensation

/-! ## 6. Posterior-to-Prior Inclusion-Belief Ratio Bounds (`\label{thm:pDPRatioBounds}`) -/

/-- Lower posterior-to-prior ratio envelope
$L(p, \varepsilon) = \frac{1}{p + (1 - p)e^\varepsilon}$. -/
noncomputable def pdpRatioLowerBound (p ε : ℝ) : ℝ := 1 / (p + (1 - p) * Real.exp ε)
/-- Unapplied unfolding formula for `pdpRatioLowerBound`. -/
theorem pdpRatioLowerBound_def :
    pdpRatioLowerBound = fun p ε ↦ 1 / (p + (1 - p) * Real.exp ε) := by rfl
/-- Pointwise evaluation of `pdpRatioLowerBound`. -/
@[simp] theorem pdpRatioLowerBound_apply (p ε : ℝ) :
    pdpRatioLowerBound p ε = 1 / (p + (1 - p) * Real.exp ε) := by rfl

/-- Upper posterior-to-prior ratio envelope
$U(p, \varepsilon) = \frac{1}{p + (1 - p)e^{-\varepsilon}}$. -/
noncomputable def pdpRatioUpperBound (p ε : ℝ) : ℝ := 1 / (p + (1 - p) * Real.exp (-ε))
/-- Unapplied unfolding formula for `pdpRatioUpperBound`. -/
theorem pdpRatioUpperBound_def :
    pdpRatioUpperBound = fun p ε ↦ 1 / (p + (1 - p) * Real.exp (-ε)) := by rfl
/-- Pointwise evaluation of `pdpRatioUpperBound`. -/
@[simp] theorem pdpRatioUpperBound_apply (p ε : ℝ) :
    pdpRatioUpperBound p ε = 1 / (p + (1 - p) * Real.exp (-ε)) := by rfl

section Theorem4

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {T : Type*} [MeasurableSpace T]

private theorem measureReal_auxEvent_eq_add (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (i : Fin n) (xminus : Finset (Fin n)) :
    P.real (auxEvent X xminus) =
      P.real (inclusionEvent X i ∩ auxEvent X xminus) +
        P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) := by
  have hI := measurableSet_inclusionEvent hX i; have hA := measurableSet_auxEvent hX xminus
  have hdisj : Disjoint (inclusionEvent X i ∩ auxEvent X xminus)
      ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  have hunion : (inclusionEvent X i ∩ auxEvent X xminus) ∪
      ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) = auxEvent X xminus := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  conv_lhs => rw [← hunion]
  exact measureReal_union hdisj (hI.compl.inter hA) (measure_ne_top P _) (measure_ne_top P _)

/-- Strict positivity $0 < \mathbb{P}(I_i \mid \mathcal{A})$ when both
$\mathbb{P}(I_i \cap \mathcal{A}) > 0$ and $\mathbb{P}(I_i^c \cap \mathcal{A}) > 0$. -/
theorem priorInclusionProb_pos (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {i : Fin n} {xminus : Finset (Fin n)}
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)) :
    0 < priorInclusionProb P X i xminus := by
  have hA := measureReal_auxEvent_eq_add P hX i xminus
  rw [priorInclusionProb_def]; exact div_pos hinc (by linarith)

/-- Strict upper bound $\mathbb{P}(I_i \mid \mathcal{A}) < 1$ when
$\mathbb{P}(I_i \cap \mathcal{A}) > 0$ and $\mathbb{P}(I_i^c \cap \mathcal{A}) > 0$. -/
theorem priorInclusionProb_lt_one (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {i : Fin n} {xminus : Finset (Fin n)}
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)) :
    priorInclusionProb P X i xminus < 1 := by
  have hA := measureReal_auxEvent_eq_add P hX i xminus
  rw [priorInclusionProb_def, div_lt_one (by linarith)]; linarith

/-- Complement identity $1 - \mathbb{P}(I_i \mid \mathcal{A}) =
\mathbb{P}(I_i^c \cap \mathcal{A}) / \mathbb{P}(\mathcal{A})$. -/
theorem one_sub_priorInclusionProb (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) {i : Fin n} {xminus : Finset (Fin n)}
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)) :
    1 - priorInclusionProb P X i xminus =
      P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) / P.real (auxEvent X xminus) := by
  have hA := measureReal_auxEvent_eq_add P hX i xminus
  rw [priorInclusionProb_def, one_sub_div (by linarith), hA]; ring

/-- Additive decomposition of `intensityMeasure` on `auxEvent X xminus` into inclusion and
non-inclusion parts. -/
theorem intensityMeasure_auxEvent_eq_add (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T)
    {x : PopulationDataset n m} (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) (t : T) :
    intensityMeasure P X M ν t (auxEvent X xminus) =
      mechDensity M ν x t * P.real (inclusionEvent X i ∩ auxEvent X xminus) +
        condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) *
          P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) := by
  have hI := measurableSet_inclusionEvent hX i; have hA := measurableSet_auxEvent hX xminus
  have hdisj : Disjoint (inclusionEvent X i ∩ auxEvent X xminus)
      ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  have hunion : (inclusionEvent X i ∩ auxEvent X xminus) ∪
      ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) = auxEvent X xminus := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have hintA : intensityMeasure P X M ν t (auxEvent X xminus) =
      intensityMeasure P X M ν t (inclusionEvent X i ∩ auxEvent X xminus) +
        intensityMeasure P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) := by
    conv_lhs => rw [intensityMeasure_def, ← hunion]
    rw [intensityMeasure_def, intensityMeasure_def]
    exact setIntegral_union hdisj (hI.compl.inter hA)
      (integrableOn_mechDensity_comp P hX M ν t _) (integrableOn_mechDensity_comp P hX M ν t _)
  rw [hintA, intensityMeasure_inclusion_inter_aux P hX M ν t hm hi hcard hx,
    condMechDensity_def, div_mul_cancel₀ _ hcompl.ne']

/-- Exact Bayesian representation of `posteriorToPriorRatio` whenever $0 < p_x(t)$. -/
theorem posteriorToPriorRatio_eq_one_div (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T)
    {x : PopulationDataset n m} (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus))
    {t : T} (hpos : 0 < mechDensity M ν x t) :
    posteriorToPriorRatio P X M ν i xminus t =
      1 / (priorInclusionProb P X i xminus +
        (1 - priorInclusionProb P X i xminus) *
          (condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) /
            mechDensity M ν x t)) := by
  have hintA := intensityMeasure_auxEvent_eq_add P hX hm hi hcard hcompl M ν hx t
  have hint_inc := intensityMeasure_inclusion_inter_aux P hX M ν t hm hi hcard hx
  have hPA := measureReal_auxEvent_eq_add P hX i xminus
  have hPA_ne : P.real (auxEvent X xminus) ≠ 0 := by linarith
  have hcond_nonneg :
      0 ≤ condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) := by
    rw [condMechDensity_def]; exact div_nonneg (intensityMeasure_nonneg P X M ν t _) hcompl.le
  have hden_pos : 0 < mechDensity M ν x t * P.real (inclusionEvent X i ∩ auxEvent X xminus) +
      condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) *
        P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) := by positivity
  rw [posteriorToPriorRatio_def, posteriorMeasure_def, hintA, hint_inc,
    one_sub_priorInclusionProb P hX hinc hcompl, priorInclusionProb_def]
  have hpx_ne := hpos.ne'; have hinc_ne := hinc.ne'; have hden_ne := hden_pos.ne'
  field_simp [hpx_ne, hPA_ne, hinc_ne, hden_ne]

private theorem pdpRatio_bounds_of_div_bounds {p ε r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr : Real.exp (-ε) ≤ r ∧ r ≤ Real.exp ε) :
    pdpRatioLowerBound p ε ≤ 1 / (p + (1 - p) * r) ∧
      1 / (p + (1 - p) * r) ≤ pdpRatioUpperBound p ε := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlow_pos : 0 < p + (1 - p) * Real.exp (-ε) := by positivity
  have hmid_pos : 0 < p + (1 - p) * r := by
    have : 0 ≤ Real.exp (-ε) := Real.exp_nonneg _; nlinarith [hr.1]
  rw [pdpRatioLowerBound_apply, pdpRatioUpperBound_apply]
  exact ⟨one_div_le_one_div_of_le hmid_pos (by nlinarith [hr.2]),
    one_div_le_one_div_of_le hlow_pos (by nlinarith [hr.1])⟩

/-- General bad-region family version of the posterior-to-prior inclusion-belief ratio bounds,
holding $\nu$-almost everywhere wherever $0 < p_x(t)$. -/
theorem posteriorToPriorRatio_bounds_ae_nu_of_pos_biUnion (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) {B : PopulationDataset n m → Set T}
    (hB : ∀ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus),
      InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') (B x')) :
    ∀ᵐ t ∂ν, t ∉ (⋃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), B x') →
      0 < mechDensity M ν x t →
        pdpRatioLowerBound (priorInclusionProb P X i xminus) ε ≤
            posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤
            pdpRatioUpperBound (priorInclusionProb P X i xminus) ε := by
  have hp0 := priorInclusionProb_pos P hX hinc hcompl
  have hp1 := priorInclusionProb_lt_one P hX hinc hcompl
  filter_upwards [condMechDensity_mul_bounds_ae_nu_biUnion P hX hcompl M ε ν hdom x hB] with
    t ht htU hpos
  rw [posteriorToPriorRatio_eq_one_div P hX hm hi hcard hinc hcompl M ν hx hpos]
  exact pdpRatio_bounds_of_div_bounds hp0 hp1
    ⟨(le_div_iff₀ hpos).mpr (ht htU).1, (div_le_iff₀ hpos).mpr (ht htU).2⟩

/-- General bad-region family version of Theorem 4 (`\label{thm:pDPRatioBounds}`) directly on the
paper's conditioning domain $P_{M, X}(t, \mathcal{A}) > 0$ (`inclusionBelief.tex`, L22), holding
$\nu$-almost everywhere outside the union bad region without assuming $\nu \ll P_x$. -/
theorem posteriorToPriorRatio_bounds_ae_nu_of_intensity_pos_biUnion (P : Measure Ω)
    [IsFiniteMeasure P] {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m)
    {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) {B : PopulationDataset n m → Set T}
    (hB : ∀ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus),
      InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') (B x')) :
    ∀ᵐ t ∂ν, t ∉ (⋃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), B x') →
      0 < intensityMeasure P X M ν t (auxEvent X xminus) →
        pdpRatioLowerBound (priorInclusionProb P X i xminus) ε ≤
            posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤
            pdpRatioUpperBound (priorInclusionProb P X i xminus) ε := by
  have hae_mul := condMechDensity_mul_bounds_ae_nu_biUnion P hX hcompl M ε ν hdom x hB
  have hae_pos := posteriorToPriorRatio_bounds_ae_nu_of_pos_biUnion P hX hm hi hcard hinc hcompl
    M ε ν hdom hx hB
  filter_upwards [hae_mul, hae_pos] with t hmul hbounds htU hint_pos
  have hpx_pos : 0 < mechDensity M ν x t := by
    by_contra hle
    have hpx_eq : mechDensity M ν x t = 0 :=
      le_antisymm (not_lt.mp hle) (mechDensity_nonneg M ν x t)
    have hcond_le : condMechDensity P X M ν t ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ≤ 0 := by
      have h := (hmul htU).2
      rw [hpx_eq, mul_zero] at h
      exact h
    have hint_eq := intensityMeasure_auxEvent_eq_add P hX hm hi hcard hcompl M ν hx t
    rw [hpx_eq, zero_mul, zero_add] at hint_eq
    have hle0 : intensityMeasure P X M ν t (auxEvent X xminus) ≤ 0 := by
      rw [hint_eq]; exact mul_nonpos_of_nonpos_of_nonneg hcond_le hcompl.le
    linarith
  exact hbounds htU hpx_pos

/-- Theorem 4 (`\label{thm:pDPRatioBounds}`) directly on the paper's conditioning domain
$P_{M, X}(t, \mathcal{A}) > 0$ (`inclusionBelief.tex`, L22), holding $\nu$-almost everywhere
outside `unionBadRegion` without assuming $\nu \ll P_x$. -/
theorem posteriorToPriorRatio_bounds_ae_nu_of_intensity_pos (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    ∀ᵐ t ∂ν, t ∉ unionBadRegion ε M X i xminus x →
      0 < intensityMeasure P X M ν t (auxEvent X xminus) →
        pdpRatioLowerBound (priorInclusionProb P X i xminus) ε ≤
            posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤
            pdpRatioUpperBound (priorInclusionProb P X i xminus) ε := by
  rw [unionBadRegion_def]
  exact posteriorToPriorRatio_bounds_ae_nu_of_intensity_pos_biUnion P hX hm hi hcard hinc hcompl
    M ε ν hdom hx fun x' _ ↦
      InformationTheory.isProbabilisticBadRegion_minimalBadRegion ε (M.law x) (M.law x')

/-- Posterior-to-prior inclusion-belief ratio bounds outside `unionBadRegion`, holding
$\nu$-a.e. wherever $0 < p_x(t)$. -/
theorem posteriorToPriorRatio_bounds_ae_nu_of_pos (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    ∀ᵐ t ∂ν, t ∉ unionBadRegion ε M X i xminus x → 0 < mechDensity M ν x t →
      pdpRatioLowerBound (priorInclusionProb P X i xminus) ε ≤
          posteriorToPriorRatio P X M ν i xminus t ∧
        posteriorToPriorRatio P X M ν i xminus t ≤
          pdpRatioUpperBound (priorInclusionProb P X i xminus) ε := by
  rw [unionBadRegion_def]
  exact posteriorToPriorRatio_bounds_ae_nu_of_pos_biUnion P hX hm hi hcard hinc hcompl M ε ν hdom
    hx fun x' _ ↦
      InformationTheory.isProbabilisticBadRegion_minimalBadRegion ε (M.law x) (M.law x')

/-- Posterior-to-prior inclusion-belief ratio bounds outside `unionBadRegion`, holding
$\nu$-a.e. when $\nu \ll P_x$. -/
theorem posteriorToPriorRatio_bounds_ae_nu (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) (hν : ν ≪ M.law x) :
    ∀ᵐ t ∂ν, t ∉ unionBadRegion ε M X i xminus x →
      pdpRatioLowerBound (priorInclusionProb P X i xminus) ε ≤
          posteriorToPriorRatio P X M ν i xminus t ∧
        posteriorToPriorRatio P X M ν i xminus t ≤
          pdpRatioUpperBound (priorInclusionProb P X i xminus) ε := by
  have hae := posteriorToPriorRatio_bounds_ae_nu_of_pos P hX hm hi hcard hinc hcompl M ε ν hdom hx
  filter_upwards [hae, hν.ae_le (ae_law_mechDensity_pos M ν x (hdom x))] with t ht hpos htU
  exact ht htU hpos

/-- Posterior-to-prior inclusion-belief ratio bounds outside `unionBadRegion`, holding
unconditionally $P_x$-almost everywhere. -/
theorem posteriorToPriorRatio_bounds_ae_law (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    ∀ᵐ t ∂(M.law x), t ∉ unionBadRegion ε M X i xminus x →
      pdpRatioLowerBound (priorInclusionProb P X i xminus) ε ≤
          posteriorToPriorRatio P X M ν i xminus t ∧
        posteriorToPriorRatio P X M ν i xminus t ≤
          pdpRatioUpperBound (priorInclusionProb P X i xminus) ε := by
  filter_upwards [(hdom x).ae_le (posteriorToPriorRatio_bounds_ae_nu_of_pos P hX hm hi hcard hinc
    hcompl M ε ν hdom hx), ae_law_mechDensity_pos M ν x (hdom x)] with t ht hpos htU
  exact ht htU hpos

/-- For any family `B : PopulationDataset n m → Set T` of $\varepsilon$-bad regions on
$X(I_i^c \cap \mathcal{A})$, the $P_x$-probability that `posteriorToPriorRatio` violates
$[L(p, \varepsilon), U(p, \varepsilon)]$ is at most $P_x(\bigcup_{x'} B(x'))$. -/
theorem law_posteriorToPriorRatio_failure_le_biUnion (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ε : ℝ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) {B : PopulationDataset n m → Set T}
    (hB : ∀ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus),
      InformationTheory.IsProbabilisticBadRegion ε (M.law x) (M.law x') (B x')) :
    (M.law x).real
        {t : T | ¬ (pdpRatioLowerBound (priorInclusionProb P X i xminus) ε ≤
            posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤
            pdpRatioUpperBound (priorInclusionProb P X i xminus) ε)} ≤
      (M.law x).real (⋃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), B x') := by
  have hae_nu := posteriorToPriorRatio_bounds_ae_nu_of_pos_biUnion P hX hm hi hcard hinc hcompl
    M ε ν hdom hx hB
  refine ENNReal.toReal_mono (measure_ne_top (M.law x) _) (measure_mono_ae ?_)
  filter_upwards [(hdom x).ae_le hae_nu, ae_law_mechDensity_pos M ν x (hdom x)] with
    t ht hpos hfail
  by_contra hnU; exact hfail (ht hnU hpos)

/-- The $P_x$-probability that `posteriorToPriorRatio` violates
$[L(p, \varepsilon), U(p, \varepsilon)]$ is at most $P_x(S_x^\delta) \le (n - m)\delta$ under
$(\varepsilon, \delta)$-pDP. -/
theorem law_posteriorToPriorRatio_failure_le_unionBadRegion (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m)
    {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    {M : DataReleaseMechanism (PopulationDataset n m) T} {ε δ : ℝ}
    (hM : IsProbDPMechanism (populationGraph n m) M ε δ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    (M.law x).real
        {t : T | ¬ (pdpRatioLowerBound (priorInclusionProb P X i xminus) ε ≤
            posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤
            pdpRatioUpperBound (priorInclusionProb P X i xminus) ε)} ≤
      (M.law x).real (unionBadRegion ε M X i xminus x) ∧
      (M.law x).real (unionBadRegion ε M X i xminus x) ≤ (n - m : ℝ) * δ := by
  refine ⟨?_, law_unionBadRegion_le hM X hm hi hcard hx⟩
  rw [unionBadRegion_def]
  exact law_posteriorToPriorRatio_failure_le_biUnion P hX hm hi hcard hinc hcompl M ε ν hdom hx
    fun x' _ ↦
      InformationTheory.isProbabilisticBadRegion_minimalBadRegion ε (M.law x) (M.law x')

end Theorem4

/-! ## 7. Approximate-DP Posterior-to-Prior Ratio Bounds (`\label{cor:adpPostPriorBounds}`) -/

private theorem adpToPdp_mechanism {X₀ T : Type*} [MeasurableSpace T]
    {G : SimpleGraph X₀} {M : DataReleaseMechanism X₀ T} {ε' δ' δ : ℝ}
    (hM : IsApproxDPMechanism G M ε' δ') (hδ'_lt : δ' < δ) :
    IsProbDPMechanism G M (InformationTheory.adpToPdpEpsilon ε' δ' δ) δ := by
  rw [InformationTheory.adpToPdpEpsilon_def]
  exact hM.isProbDPMechanism_of_delta_lt hδ'_lt

section Corollary2

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {T : Type*} [MeasurableSpace T]

/-- Corollary 2 (`\label{cor:adpPostPriorBounds}`) directly on the paper's conditioning domain
$P_{M, X}(t, \mathcal{A}) > 0$ (`inclusionBelief.tex`, L22) for $\delta' < \delta$, holding
$\nu$-a.e. outside `unionBadRegion` without assuming $\nu \ll P_x$. -/
theorem adp_posteriorToPriorRatio_bounds_ae_nu_of_intensity_pos (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m)
    {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    {M : DataReleaseMechanism (PopulationDataset n m) T} {ε' δ' δ : ℝ}
    (hM : IsApproxDPMechanism (populationGraph n m) M ε' δ') (hδ'_lt : δ' < δ)
    (ν : Measure T) [SigmaFinite ν] (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    (M.law x).real (unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x) ≤
        ((X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)).ncard : ℝ) * δ ∧
      ∀ᵐ t ∂ν, t ∉ unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x →
        0 < intensityMeasure P X M ν t (auxEvent X xminus) →
          pdpRatioLowerBound (priorInclusionProb P X i xminus)
              (InformationTheory.adpToPdpEpsilon ε' δ' δ) ≤
            posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤
            pdpRatioUpperBound (priorInclusionProb P X i xminus)
              (InformationTheory.adpToPdpEpsilon ε' δ' δ) := by
  exact ⟨law_unionBadRegion_le_ncard_mul (adpToPdp_mechanism hM hδ'_lt) X hm hi hcard hx,
    posteriorToPriorRatio_bounds_ae_nu_of_intensity_pos P hX hm hi hcard hinc hcompl M _ ν hdom hx⟩

/-- Posterior-to-prior ratio bounds and union bad-region bound under $(\varepsilon', \delta')$-ADP
for $\delta' < \delta$, holding $\nu$-a.e. outside `unionBadRegion` wherever $0 < p_x(t)$. -/
theorem adp_posteriorToPriorRatio_bounds_ae_nu_of_pos (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    {M : DataReleaseMechanism (PopulationDataset n m) T} {ε' δ' δ : ℝ}
    (hM : IsApproxDPMechanism (populationGraph n m) M ε' δ') (hδ'_lt : δ' < δ)
    (ν : Measure T) [SigmaFinite ν] (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    (M.law x).real (unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x) ≤
        ((X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)).ncard : ℝ) * δ ∧
      ∀ᵐ t ∂ν, t ∉ unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x →
        0 < mechDensity M ν x t →
          pdpRatioLowerBound (priorInclusionProb P X i xminus)
              (InformationTheory.adpToPdpEpsilon ε' δ' δ) ≤
            posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤
            pdpRatioUpperBound (priorInclusionProb P X i xminus)
              (InformationTheory.adpToPdpEpsilon ε' δ' δ) := by
  exact ⟨law_unionBadRegion_le_ncard_mul (adpToPdp_mechanism hM hδ'_lt) X hm hi hcard hx,
    posteriorToPriorRatio_bounds_ae_nu_of_pos P hX hm hi hcard hinc hcompl M _ ν hdom hx⟩

/-- Posterior-to-prior ratio bounds and union bad-region bound under $(\varepsilon', \delta')$-ADP
for $\delta' < \delta$, holding $\nu$-a.e. outside `unionBadRegion` when $\nu \ll P_x$. -/
theorem adp_posteriorToPriorRatio_bounds_ae_nu (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    {M : DataReleaseMechanism (PopulationDataset n m) T} {ε' δ' δ : ℝ}
    (hM : IsApproxDPMechanism (populationGraph n m) M ε' δ') (hδ'_lt : δ' < δ)
    (ν : Measure T) [SigmaFinite ν] (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) (hν : ν ≪ M.law x) :
    (M.law x).real (unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x) ≤
        ((X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)).ncard : ℝ) * δ ∧
      ∀ᵐ t ∂ν, t ∉ unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x →
        pdpRatioLowerBound (priorInclusionProb P X i xminus)
            (InformationTheory.adpToPdpEpsilon ε' δ' δ) ≤
          posteriorToPriorRatio P X M ν i xminus t ∧
        posteriorToPriorRatio P X M ν i xminus t ≤
          pdpRatioUpperBound (priorInclusionProb P X i xminus)
            (InformationTheory.adpToPdpEpsilon ε' δ' δ) := by
  exact ⟨law_unionBadRegion_le_ncard_mul (adpToPdp_mechanism hM hδ'_lt) X hm hi hcard hx,
    posteriorToPriorRatio_bounds_ae_nu P hX hm hi hcard hinc hcompl M _ ν hdom hx hν⟩

/-- Posterior-to-prior ratio bounds and union bad-region bound under $(\varepsilon', \delta')$-ADP
for $\delta' < \delta$, holding unconditionally $P_x$-a.e. outside `unionBadRegion`. -/
theorem adp_posteriorToPriorRatio_bounds_ae_law (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    {M : DataReleaseMechanism (PopulationDataset n m) T} {ε' δ' δ : ℝ}
    (hM : IsApproxDPMechanism (populationGraph n m) M ε' δ') (hδ'_lt : δ' < δ)
    (ν : Measure T) [SigmaFinite ν] (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    (M.law x).real (unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x) ≤
        ((X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)).ncard : ℝ) * δ ∧
      ∀ᵐ t ∂(M.law x),
        t ∉ unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x →
          pdpRatioLowerBound (priorInclusionProb P X i xminus)
              (InformationTheory.adpToPdpEpsilon ε' δ' δ) ≤
            posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤
            pdpRatioUpperBound (priorInclusionProb P X i xminus)
              (InformationTheory.adpToPdpEpsilon ε' δ' δ) := by
  exact ⟨law_unionBadRegion_le_ncard_mul (adpToPdp_mechanism hM hδ'_lt) X hm hi hcard hx,
    posteriorToPriorRatio_bounds_ae_law P hX hm hi hcard hinc hcompl M _ ν hdom hx⟩

/-- Failure-probability bound for `posteriorToPriorRatio` under $(\varepsilon', \delta')$-ADP with
$\delta' < \delta$, bounded both by $P_x(S_x^\delta)$ and by $(n - m)\delta$. -/
theorem adp_law_posteriorToPriorRatio_failure_le_unionBadRegion (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m)
    {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    {M : DataReleaseMechanism (PopulationDataset n m) T} {ε' δ' δ : ℝ}
    (hM : IsApproxDPMechanism (populationGraph n m) M ε' δ') (hδ'_lt : δ' < δ)
    (ν : Measure T) [SigmaFinite ν] (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    (M.law x).real
        {t : T | ¬ (pdpRatioLowerBound (priorInclusionProb P X i xminus)
              (InformationTheory.adpToPdpEpsilon ε' δ' δ) ≤
            posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤
            pdpRatioUpperBound (priorInclusionProb P X i xminus)
              (InformationTheory.adpToPdpEpsilon ε' δ' δ))} ≤
      (M.law x).real (unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x) ∧
      (M.law x).real (unionBadRegion (InformationTheory.adpToPdpEpsilon ε' δ' δ) M X i xminus x) ≤
        (n - m : ℝ) * δ := by
  exact law_posteriorToPriorRatio_failure_le_unionBadRegion P hX hm hi hcard hinc hcompl
    (adpToPdp_mechanism hM hδ'_lt) ν hdom hx

end Corollary2

/-! ## 8. Prior-Independent Bounds (`\label{eq:priorIndep}`) and Intended-Domain Non-Vacuity -/

/-- For any prior probability $p \in [0, 1]$ and $\varepsilon \ge 0$,
$e^{-\varepsilon} \le L(p, \varepsilon)$. -/
theorem exp_neg_le_pdpRatioLowerBound {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) :
    Real.exp (-ε) ≤ pdpRatioLowerBound p ε := by
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [pdpRatioLowerBound_apply, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)

/-- For any $p \ge 0$ and $\varepsilon \ge 0$, $U(p, \varepsilon) \le e^\varepsilon$. -/
theorem pdpRatioUpperBound_le_exp {p ε : ℝ} (hp0 : 0 ≤ p) (hε : 0 ≤ ε) :
    pdpRatioUpperBound p ε ≤ Real.exp ε := by
  have hexp_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heq : 1 / Real.exp (-ε) = Real.exp ε := by rw [one_div, ← Real.exp_neg, neg_neg]
  rw [pdpRatioUpperBound_apply, ← heq]
  exact one_div_le_one_div_of_le (Real.exp_pos (-ε)) (by nlinarith)

/-- The prior-independent failure event $\{t \mid \mathscr{R}(t) \notin [e^{-\varepsilon},
e^\varepsilon]\}$ is contained in $\{t \mid \mathscr{R}(t) \notin [L(p, \varepsilon),
U(p, \varepsilon)]\}$. -/
theorem priorIndep_failure_subset {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {T : Type*} [MeasurableSpace T] (P : Measure Ω) (X : Ω → PopulationDataset n m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T)
    (i : Fin n) (xminus : Finset (Fin n)) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) :
    {t : T | ¬ (Real.exp (-ε) ≤ posteriorToPriorRatio P X M ν i xminus t ∧
        posteriorToPriorRatio P X M ν i xminus t ≤ Real.exp ε)} ⊆
      {t : T | ¬ (pdpRatioLowerBound p ε ≤ posteriorToPriorRatio P X M ν i xminus t ∧
        posteriorToPriorRatio P X M ν i xminus t ≤ pdpRatioUpperBound p ε)} := by
  intro t hfail htight
  exact hfail ⟨(exp_neg_le_pdpRatioLowerBound hp0 hp1 hε).trans htight.1,
    htight.2.trans (pdpRatioUpperBound_le_exp hp0 hε)⟩

/-- Prior-independent posterior-to-prior ratio bounds $e^{-\varepsilon} \le \mathscr{R}(t) \le
e^\varepsilon$ holding $P_x$-a.e. outside `unionBadRegion`, with failure probability at most
$(n - m)\delta$. -/
theorem priorIndep_posteriorToPriorRatio_bounds_ae_law {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {T : Type*} [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X) (hm : 1 ≤ m) {i : Fin n}
    {xminus : Finset (Fin n)} (hi : i ∉ xminus) (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    {M : DataReleaseMechanism (PopulationDataset n m) T} {ε δ : ℝ}
    (hM : IsProbDPMechanism (populationGraph n m) M ε δ) (ν : Measure T) [SigmaFinite ν]
    (hdom : ∀ x', M.law x' ≪ ν) {x : PopulationDataset n m}
    (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus)) :
    (∀ᵐ t ∂(M.law x), t ∉ unionBadRegion ε M X i xminus x →
      Real.exp (-ε) ≤ posteriorToPriorRatio P X M ν i xminus t ∧
        posteriorToPriorRatio P X M ν i xminus t ≤ Real.exp ε) ∧
    (M.law x).real
        {t : T | ¬ (Real.exp (-ε) ≤ posteriorToPriorRatio P X M ν i xminus t ∧
          posteriorToPriorRatio P X M ν i xminus t ≤ Real.exp ε)} ≤
      (n - m : ℝ) * δ := by
  rcases (isProbDPMechanism_iff _ _ _ _).mp hM with ⟨hε, _, _⟩
  have hp0 := (priorInclusionProb_pos P hX hinc hcompl).le
  have hp1 := (priorInclusionProb_lt_one P hX hinc hcompl).le
  have hae := posteriorToPriorRatio_bounds_ae_law P hX hm hi hcard hinc hcompl M ε ν hdom hx
  have hfail := law_posteriorToPriorRatio_failure_le_unionBadRegion P hX hm hi hcard hinc hcompl
    hM ν hdom hx
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with t ht htU
    exact ⟨(exp_neg_le_pdpRatioLowerBound hp0 hp1 hε).trans (ht htU).1,
      (ht htU).2.trans (pdpRatioUpperBound_le_exp hp0 hε)⟩
  · have hle1 := ENNReal.toReal_mono (measure_ne_top (M.law x) _)
      (measure_mono (priorIndep_failure_subset P X M ν i xminus hp0 hp1 hε))
    exact hle1.trans (hfail.1.trans hfail.2)

/-- Concrete non-degenerate intended-domain Gaussian mechanism witness on `PopulationDataset 3 2`
confirming joint satisfiability of all hypotheses of the pDP and ADP posterior-to-prior inclusion
ratio theorems (including mutual absolute continuity with Lebesgue `volume` on
`EuclideanSpace ℝ (Fin 1)`). -/
theorem exists_gaussian_inclusionBelief_witness :
    ∃ (P : Measure (PopulationDataset 3 2))
      (X : PopulationDataset 3 2 → PopulationDataset 3 2)
      (i : Fin 3) (xminus : Finset (Fin 3))
      (f : PopulationDataset 3 2 → EuclideanSpace ℝ (Fin 1)) (σ : ℝ)
      (x : PopulationDataset 3 2),
      IsProbabilityMeasure P ∧ Measurable X ∧
      i ∉ xminus ∧ xminus.card = 2 - 1 ∧
      0 < P.real (inclusionEvent X i ∩ auxEvent X xminus) ∧
      0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus) ∧
      x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus) ∧
      (∃ x' ∈ X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus), f x ≠ f x') ∧
      IsProbDPMechanism (populationGraph 3 2) (gaussianMechanism f σ) (1 / 2) (1 / 8) ∧
      IsApproxDPMechanism (populationGraph 3 2) (gaussianMechanism f σ) (1 / 2) (1 / 8) ∧
      (∀ x', ((gaussianMechanism f σ).law x') ≪ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) ∧
      ((volume : Measure (EuclideanSpace ℝ (Fin 1))) ≪ (gaussianMechanism f σ).law x) := by
  let d01 : PopulationDataset 3 2 := ⟨{0, 1}, by decide⟩
  let d02 : PopulationDataset 3 2 := ⟨{0, 2}, by decide⟩
  let d12 : PopulationDataset 3 2 := ⟨{1, 2}, by decide⟩
  let X₀ : PopulationDataset 3 2 → PopulationDataset 3 2 := id
  let P : Measure (PopulationDataset 3 2) :=
    (3⁻¹ : ℝ≥0∞) • (Measure.dirac d01 + Measure.dirac d02 + Measure.dirac d12)
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  let f : PopulationDataset 3 2 → EuclideanSpace ℝ (Fin 1) :=
    fun d ↦ WithLp.toLp 2 (fun _ ↦ if (2 : Fin 3) ∈ d.1 then (1 : ℝ) else 0)
  let σ : ℝ := 1 * √(2 * Real.log (5 / (4 * (1 / 8 : ℝ)))) / (1 / 2 : ℝ)
  have hlog : 0 < Real.log (5 / (4 * (1 / 8 : ℝ))) := Real.log_pos (by norm_num)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hf_lip : ∀ x₁ x₂ : PopulationDataset 3 2, ‖f x₁ - f x₂‖ ≤ 1 := fun x₁ x₂ ↦ by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, f, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    split_ifs <;> norm_num
  have hlaw : ∀ d, (gaussianMechanism f σ).law d = InformationTheory.isotropicGaussian (f d) σ :=
    fun d ↦ by rw [law_gaussianMechanism, InformationTheory.isotropicGaussian_def]
  have hpdp :
      IsProbDPMechanism (populationGraph 3 2) (gaussianMechanism f σ) (1 / 2) (1 / 8) := by
    rw [isProbDPMechanism_iff_isProbIndistinguishable]
    refine ⟨by norm_num, by norm_num, fun x₁ x₂ _ ↦ ?_⟩
    rw [hlaw x₁, hlaw x₂]
    exact InformationTheory.isProbIndistinguishable_isotropicGaussian_of_dwork_roth
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ le_rfl (hf_lip x₁ x₂)
  have hadp :
      IsApproxDPMechanism (populationGraph 3 2) (gaussianMechanism f σ) (1 / 2) (1 / 8) := by
    rw [isApproxDPMechanism_iff_isApproxIndistinguishable]
    refine ⟨by norm_num, by norm_num, fun x₁ x₂ _ ↦ ?_⟩
    rw [hlaw x₁, hlaw x₂]
    exact InformationTheory.isApproxIndistinguishable_isotropicGaussian_of_dwork_roth
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ le_rfl (hf_lip x₁ x₂)
  have hd02_inc : d02 ∈ inclusionEvent X₀ (2 : Fin 3) ∩ auxEvent X₀ ({0} : Finset (Fin 3)) := by
    simp [mem_inclusionEvent, mem_auxEvent, X₀, d02]
  have hd01_compl :
      d01 ∈ (inclusionEvent X₀ (2 : Fin 3))ᶜ ∩ auxEvent X₀ ({0} : Finset (Fin 3)) := by
    simp [mem_inclusionEvent, mem_auxEvent, X₀, d01]
  have hpos_of_mem : ∀ {S : Set (PopulationDataset 3 2)},
      d01 ∈ S ∨ d02 ∈ S → 0 < P.real S := fun {S} hmem ↦ by
    have hm : MeasurableSet S := MeasurableSet.of_discrete
    have hne_top : P S ≠ ⊤ := measure_ne_top P S
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.mpr ?_, hne_top.lt_top⟩
    rcases hmem with hd1 | hd2
    · simp [P, smul_apply, add_apply, Measure.dirac_apply' _ hm, Set.indicator_of_mem hd1]
    · simp [P, smul_apply, add_apply, Measure.dirac_apply' _ hm, Set.indicator_of_mem hd2]
  refine ⟨P, X₀, 2, {0}, f, σ, d02, hP, measurable_id, by decide, by decide,
    hpos_of_mem (Or.inr hd02_inc), hpos_of_mem (Or.inl hd01_compl),
    ⟨d02, hd02_inc, rfl⟩, ⟨d01, ⟨d01, hd01_compl, rfl⟩, ?_⟩, hpdp, hadp,
    fun x' ↦ hlaw x' ▸ InformationTheory.absolutelyContinuous_isotropicGaussian_volume hσ (f x'),
    hlaw d02 ▸ InformationTheory.volume_absolutelyContinuous_isotropicGaussian hσ (f d02)⟩
  intro heq
  have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
  simp [f, d02, d01] at h0

end Papers.arxiv_2608_30473

end
