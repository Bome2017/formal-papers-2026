module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2604_14061.MethodOfTypes
public import Papers.arxiv_2604_14061.OptimalTransport

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measure-Level Rational Distributions, Type Classes, and Lifting Expectations

This module bridges the finite-alphabet method-of-types predicates (`IsIntMultiplePMF`,
`IsRationalPMF`, `seqTypeClass`) in `MethodOfTypes` to Borel probability measures `μ : Measure E` on
Euclidean / normed spaces, providing the shared canonical carriers for Lemma 2 (`\label{lem1}`,
eq. `\eqref{e_66}`), Theorem 1 (`\label{thm1}`), and the Dudley upper bound (`\eqref{e15}`):

* `IsIntMultipleMeasure N μ` and `IsRationalMeasure μ`: intrinsic measure-level predicates modeling
  distributions on finite subsets of `E` whose atom weights are integer multiples of `1 / N`.
* `commonMeasureIntMultiples γ μ` ($\mathcal{I}$, eq. (357)) and its infinitude / filter
  non-triviality (`neBot_atTop_inf_commonMeasureIntMultiples`).
* `measureTypeClassFinset N μ` ($\mathcal{C}_\mu \subseteq E^N$) and `uniformTypeClassMeasure N μ`
  (uniform distribution on $\mathcal{C}_\mu$).
* `normalizedSeqInner` ($\frac{1}{N}\langle y^N, z^N \rangle$) and
  `liftingSampleExpectation γ μ R N`
  ($\mathbb{E}[\max_{z^N \in \mathcal{A}} \frac{1}{N}\langle Y^N, z^N \rangle]$ for
  $L = \lfloor \exp(N R) \rfloor$ i.i.d. uniform draws from $\mathcal{C}_\mu$ and independent
  $Y^N \sim \mathrm{Unif}(\mathcal{C}_\gamma)$, eq. (370)).

## Main declarations

* `Papers.«arxiv-2604.14061».IsIntMultipleMeasure`,
  `Papers.«arxiv-2604.14061».IsRationalMeasure`,
  `Papers.«arxiv-2604.14061».commonMeasureIntMultiples`
* `Papers.«arxiv-2604.14061».measureTypeClassFinset`,
  `Papers.«arxiv-2604.14061».uniformTypeClassMeasure`
* `Papers.«arxiv-2604.14061».normalizedSeqInner`,
  `Papers.«arxiv-2604.14061».floor_exp_mul_pos`,
  `Papers.«arxiv-2604.14061».liftingSampleExpectation`

## Source correspondence

* `ISIT2026.tex`:
  - Definition 1 (`\label{def2}`, lines 217–220): `IsIntMultipleMeasure`, `IsRationalMeasure`,
    `measureTypeClassFinset`.
  - Lemma 2 (`\label{lem1}`, lines 353–373, eqs. (357), (362), (370)):
    `commonMeasureIntMultiples`, `uniformTypeClassMeasure`, `normalizedSeqInner`,
    `liftingSampleExpectation`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2604_14061

section RationalMeasures

variable {E : Type*} [MeasurableSpace E]

/-- A measure `μ : Measure E` is an **$N$-integer probability distribution** on `E` if `0 < N` and
`μ = MeasureTheory.finiteProbMeasure Subtype.val p` for some `S : Finset E` and `p : S → ℝ`
satisfying `IsIntMultiplePMF N p`. -/
def IsIntMultipleMeasure (N : ℕ) (μ : Measure E) : Prop :=
  0 < N ∧ ∃ (S : Finset E) (p : S → ℝ),
    IsIntMultiplePMF N p ∧ μ = MeasureTheory.finiteProbMeasure Subtype.val p

/-- Definitional unfolding of `IsIntMultipleMeasure`. -/
theorem isIntMultipleMeasure_def (N : ℕ) (μ : Measure E) :
    IsIntMultipleMeasure N μ =
      (0 < N ∧ ∃ (S : Finset E) (p : S → ℝ),
        IsIntMultiplePMF N p ∧ μ = MeasureTheory.finiteProbMeasure Subtype.val p) := by
  rfl

/-- Characterization of `IsIntMultipleMeasure`. -/
@[simp, grind =]
theorem isIntMultipleMeasure_iff {N : ℕ} {μ : Measure E} :
    IsIntMultipleMeasure N μ ↔
      0 < N ∧ ∃ (S : Finset E) (p : S → ℝ),
        IsIntMultiplePMF N p ∧ μ = MeasureTheory.finiteProbMeasure Subtype.val p := by
  rfl

/-- Positivity of `N` from `IsIntMultipleMeasure N μ`. -/
theorem IsIntMultipleMeasure.pos {N : ℕ} {μ : Measure E} (hμ : IsIntMultipleMeasure N μ) :
    0 < N :=
  hμ.1

/-- Every $N$-integer measure is a probability measure. -/
theorem IsIntMultipleMeasure.isProbabilityMeasure {N : ℕ} {μ : Measure E}
    (hμ : IsIntMultipleMeasure N μ) : IsProbabilityMeasure μ := by
  obtain ⟨_, S, p, hp, rfl⟩ := hμ
  exact MeasureTheory.isProbabilityMeasure_finiteProbMeasure Subtype.val hp.isWeightVec

/-- Scaling the denominator of an $N$-integer measure by `m > 0` yields an `(m * N)`-integer
measure. -/
theorem IsIntMultipleMeasure.mul_left {N m : ℕ} {μ : Measure E}
    (hμ : IsIntMultipleMeasure N μ) (hm : 0 < m) : IsIntMultipleMeasure (m * N) μ := by
  obtain ⟨hN, S, p, hp, rfl⟩ := hμ
  exact ⟨Nat.mul_pos hm hN, S, p, hp.mul_left hm, rfl⟩

/-- Every function into a seminormed group is integrable under an $N$-integer measure when
singletons are measurable. -/
theorem IsIntMultipleMeasure.integrable [MeasurableSingletonClass E] {F : Type*}
    [SeminormedAddCommGroup F] {N : ℕ} {μ : Measure E} (hμ : IsIntMultipleMeasure N μ)
    (f : E → F) : Integrable f μ := by
  obtain ⟨_, S, p, _, rfl⟩ := hμ
  exact MeasureTheory.integrable_finiteProbMeasure Subtype.val p f

private lemma finiteProbMeasure_subtype_singleton [MeasurableSingletonClass E] [DecidableEq E]
    (S : Finset E) {p : S → ℝ} (hp : ∀ a, 0 ≤ p a) (z : E) :
    MeasureTheory.finiteProbMeasure Subtype.val p {z} =
        (if hz : z ∈ S then ENNReal.ofReal (p ⟨z, hz⟩) else 0) ∧
      (MeasureTheory.finiteProbMeasure Subtype.val p).real {z} =
        if hz : z ∈ S then p ⟨z, hz⟩ else 0 := by
  have h1 : MeasureTheory.finiteProbMeasure Subtype.val p {z} =
      if hz : z ∈ S then ENNReal.ofReal (p ⟨z, hz⟩) else 0 := by
    rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    split_ifs with hz
    · rw [Finset.sum_eq_single ⟨z, hz⟩
        (fun b _ hb ↦ by
          have hne : b.1 ≠ z := fun heq ↦ hb (Subtype.ext heq)
          simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : b.1 ≠ z := fun heq ↦ hz (heq ▸ b.2)
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
  refine ⟨h1, ?_⟩
  rw [measureReal_def, h1]
  split_ifs with hz
  · exact ENNReal.toReal_ofReal (hp ⟨z, hz⟩)
  · exact ENNReal.toReal_zero

/-- Under `IsIntMultipleMeasure N μ`, `{z : E | μ {z} ≠ 0}` is finite. -/
theorem IsIntMultipleMeasure.finite_atoms [MeasurableSingletonClass E] {N : ℕ} {μ : Measure E}
    (hμ : IsIntMultipleMeasure N μ) : {z : E | μ {z} ≠ 0}.Finite := by
  classical
  obtain ⟨_, S, p, hp, rfl⟩ := hμ
  refine S.finite_toSet.subset fun z hz ↦ ?_
  by_contra hnot
  have hnot' : z ∉ S := Finset.mem_coe.not.mp hnot
  have h0 := (finiteProbMeasure_subtype_singleton S hp.isWeightVec.nonneg z).1
  simp only [hnot', ↓reduceDIte] at h0
  exact hz h0

/-- Canonical support representation: if `IsIntMultipleMeasure N μ` and `S : Finset E` satisfies
`μ (S : Set E)ᶜ = 0`, then `p : S → ℝ := fun a ↦ μ.real {a.1}` satisfies `IsIntMultiplePMF N p` and
`μ = MeasureTheory.finiteProbMeasure Subtype.val p`. -/
theorem IsIntMultipleMeasure.isIntMultiplePMF_of_compl_eq_zero [MeasurableSingletonClass E]
    {N : ℕ} {μ : Measure E} (hμ : IsIntMultipleMeasure N μ) {S : Finset E}
    (hS : μ (S : Set E)ᶜ = 0) :
    IsIntMultiplePMF N (fun a : S ↦ μ.real {a.1}) ∧
      μ = MeasureTheory.finiteProbMeasure Subtype.val (fun a : S ↦ μ.real {a.1}) := by
  classical
  obtain ⟨hN, S₀, p₀, hp₀, hμ_eq⟩ := hμ
  have hsing : ∀ z : E,
      μ {z} = (if hz : z ∈ S₀ then ENNReal.ofReal (p₀ ⟨z, hz⟩) else 0) ∧
        μ.real {z} = if hz : z ∈ S₀ then p₀ ⟨z, hz⟩ else 0 := fun z ↦ by
    rw [hμ_eq]
    exact finiteProbMeasure_subtype_singleton S₀ hp₀.isWeightVec.nonneg z
  have hzero_out : ∀ b : S₀, b.1 ∉ S → p₀ b = 0 := fun b hb ↦ by
    have hsub : ({b.1} : Set E) ⊆ (S : Set E)ᶜ :=
      Set.singleton_subset_iff.mpr hb
    have hm0 : μ {b.1} = 0 := measure_mono_null hsub hS
    have hr0 : μ.real {b.1} = 0 := by simp [measureReal_def, hm0]
    have hs := (hsing b.1).2
    simp only [b.2, ↓reduceDIte] at hs
    exact hs.symm.trans hr0
  have hrep : μ = MeasureTheory.finiteProbMeasure Subtype.val (fun a : S ↦ μ.real {a.1}) := by
    ext A _
    conv_lhs => rw [hμ_eq]
    rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    have hL : (∑ x : S₀, ENNReal.ofReal (p₀ x) * A.indicator 1 x.1) =
        ∑ z ∈ S₀ ∩ S, ENNReal.ofReal (μ.real {z}) * A.indicator 1 z := by
      have hc : (∑ x : S₀, ENNReal.ofReal (p₀ x) * A.indicator 1 x.1) =
          ∑ x : S₀, ENNReal.ofReal (μ.real {x.1}) * A.indicator 1 x.1 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hs := (hsing b.1).2
        simp only [b.2, ↓reduceDIte] at hs
        rw [hs]
      rw [hc, Finset.sum_coe_sort S₀ (fun z ↦ ENNReal.ofReal (μ.real {z}) * A.indicator 1 z)]
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun z hzS₀ hznot ↦ ?_
      have hznotS : z ∉ S := fun hzS ↦ hznot (Finset.mem_inter.mpr ⟨hzS₀, hzS⟩)
      have hs := (hsing z).2
      simp only [hzS₀, ↓reduceDIte] at hs
      rw [hs, hzero_out ⟨z, hzS₀⟩ hznotS, ENNReal.ofReal_zero, zero_mul]
    have hR : (∑ x : S, ENNReal.ofReal (μ.real {x.1}) * A.indicator 1 x.1) =
        ∑ z ∈ S₀ ∩ S, ENNReal.ofReal (μ.real {z}) * A.indicator 1 z := by
      rw [Finset.sum_coe_sort S (fun z ↦ ENNReal.ofReal (μ.real {z}) * A.indicator 1 z)]
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun z hzS hznot ↦ ?_
      have hznotS₀ : z ∉ S₀ := fun hzS₀ ↦ hznot (Finset.mem_inter.mpr ⟨hzS₀, hzS⟩)
      have hs := (hsing z).2
      simp only [hznotS₀, ↓reduceDIte] at hs
      rw [hs, ENNReal.ofReal_zero, zero_mul]
    exact hL.trans hR.symm
  have _ : IsProbabilityMeasure μ := by
    rw [hμ_eq]
    exact MeasureTheory.isProbabilityMeasure_finiteProbMeasure Subtype.val hp₀.isWeightVec
  have hwv : MeasureTheory.IsWeightVec (fun a : S ↦ μ.real {a.1}) := by
    refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
    have huniv : μ Set.univ = 1 := measure_univ
    rw [hrep, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass] at huniv
    simp only [Set.indicator_univ, Pi.one_apply, mul_one] at huniv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)] at huniv
    have htr := congrArg ENNReal.toReal huniv
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg),
      ENNReal.toReal_one] at htr
  refine ⟨isIntMultiplePMF_iff.mpr ⟨hN, hwv, fun a ↦ ?_⟩, hrep⟩
  rw [(hsing a.1).2]
  split_ifs with hz
  · exact hp₀.exists_nat_eq_div ⟨a.1, hz⟩
  · exact ⟨0, by simp⟩

/-- If `S` contains `{z : E | μ {z} ≠ 0}` for an $N$-integer measure `μ`, then
`μ (S : Set E)ᶜ = 0`. -/
theorem IsIntMultipleMeasure.compl_eq_zero_of_atoms_subset [MeasurableSingletonClass E]
    {N : ℕ} {μ : Measure E} (hμ : IsIntMultipleMeasure N μ) {S : Finset E}
    (hS : ∀ z : E, μ {z} ≠ 0 → z ∈ S) : μ (S : Set E)ᶜ = 0 := by
  classical
  obtain ⟨_, S₀, p₀, hp₀, rfl⟩ := hμ
  rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : b.1 ∈ S
  · simp [hb]
  · have hm0 : MeasureTheory.finiteProbMeasure Subtype.val p₀ {b.1} = 0 := by
      by_contra hne
      exact hb (hS b.1 hne)
    have hs := (finiteProbMeasure_subtype_singleton S₀ hp₀.isWeightVec.nonneg b.1).1
    simp only [b.2, ↓reduceDIte] at hs
    rw [hs] at hm0
    simp [hm0]

/-- For any `N > 0` and `z : Fin N → E`, the empirical uniform measure
`MeasureTheory.uniformProbMeasure z` satisfies `IsIntMultipleMeasure N`. -/
theorem isIntMultipleMeasure_uniformProbMeasure [MeasurableSingletonClass E] {N : ℕ}
    (hN : 0 < N) (z : Fin N → E) :
    IsIntMultipleMeasure N (MeasureTheory.uniformProbMeasure z) := by
  classical
  let S : Finset E := Finset.univ.image z
  let u : Fin N → S := fun i ↦ ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
  refine ⟨hN, S, empWeight u, isIntMultiplePMF_empWeight hN u, ?_⟩
  ext A _
  rw [MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Fintype.card_fin]
  have hpart : (Finset.univ : Finset (Fin N)) =
      Finset.univ.biUnion fun a : S ↦ Finset.univ.filter fun i : Fin N ↦ u i = a := by
    ext i; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ u i = a),
      ENNReal.ofReal ((N : ℝ)⁻¹) * A.indicator 1 (z i) =
        ENNReal.ofReal ((N : ℝ)⁻¹) * A.indicator 1 a.1 := fun i hi ↦ by
    have hui : z i = a.1 := congrArg Subtype.val (Finset.mem_filter.mp hi).2
    rw [hui]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [empWeight_def, empCount_def, div_eq_mul_inv,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- A probability measure `μ : Measure E` is **rational** if `IsIntMultipleMeasure N μ` holds for
some `N > 0` (Definition 1, `\label{def2}`, line 218). -/
def IsRationalMeasure (μ : Measure E) : Prop :=
  ∃ N : ℕ, IsIntMultipleMeasure N μ

/-- Definitional unfolding of `IsRationalMeasure`. -/
theorem isRationalMeasure_def (μ : Measure E) :
    IsRationalMeasure μ = ∃ N : ℕ, IsIntMultipleMeasure N μ := by
  rfl

/-- Characterization of `IsRationalMeasure`. -/
@[simp, grind =]
theorem isRationalMeasure_iff {μ : Measure E} :
    IsRationalMeasure μ ↔ ∃ N : ℕ, IsIntMultipleMeasure N μ := by
  rfl

/-- Every rational measure is a probability measure. -/
theorem IsRationalMeasure.isProbabilityMeasure {μ : Measure E} (hμ : IsRationalMeasure μ) :
    IsProbabilityMeasure μ :=
  let ⟨_, h⟩ := hμ; h.isProbabilityMeasure

/-- Every function into a seminormed group is integrable under a rational measure when singletons
are measurable. -/
theorem IsRationalMeasure.integrable [MeasurableSingletonClass E] {F : Type*}
    [SeminormedAddCommGroup F] {μ : Measure E} (hμ : IsRationalMeasure μ) (f : E → F) :
    Integrable f μ :=
  let ⟨_, h⟩ := hμ; h.integrable f

/-- The index set $\mathcal{I} = \{N > 0 : N\gamma \text{ and } N\mu \text{ are both integer}\}$
from eq. (357) of Lemma 2. -/
def commonMeasureIntMultiples (γ μ : Measure E) : Set ℕ :=
  {N : ℕ | IsIntMultipleMeasure N γ ∧ IsIntMultipleMeasure N μ}

/-- Definitional unfolding of `commonMeasureIntMultiples`. -/
theorem commonMeasureIntMultiples_def (γ μ : Measure E) :
    commonMeasureIntMultiples γ μ =
      {N : ℕ | IsIntMultipleMeasure N γ ∧ IsIntMultipleMeasure N μ} := by
  rfl

/-- Characterization of membership in `commonMeasureIntMultiples γ μ`. -/
@[simp, grind =]
theorem mem_commonMeasureIntMultiples_iff {γ μ : Measure E} {N : ℕ} :
    N ∈ commonMeasureIntMultiples γ μ ↔ IsIntMultipleMeasure N γ ∧ IsIntMultipleMeasure N μ := by
  rfl

/-- Whenever `γ` and `μ` are rational measures, `commonMeasureIntMultiples γ μ` is infinite. -/
theorem infinite_commonMeasureIntMultiples {γ μ : Measure E}
    (hγ : IsRationalMeasure γ) (hμ : IsRationalMeasure μ) :
    (commonMeasureIntMultiples γ μ).Infinite := by
  obtain ⟨N₁, h₁⟩ := hγ
  obtain ⟨N₂, h₂⟩ := hμ
  have hprod_pos : 0 < N₁ * N₂ := Nat.mul_pos h₁.pos h₂.pos
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ (k + 1) * (N₁ * N₂))
    (fun a b hab ↦ by
      have := Nat.eq_of_mul_eq_mul_right hprod_pos hab
      omega)
    fun k ↦ ⟨?_, ?_⟩
  · rw [show (k + 1) * (N₁ * N₂) = ((k + 1) * N₂) * N₁ by ring]
    exact h₁.mul_left (Nat.mul_pos (Nat.succ_pos k) h₂.pos)
  · rw [show (k + 1) * (N₁ * N₂) = ((k + 1) * N₁) * N₂ by ring]
    exact h₂.mul_left (Nat.mul_pos (Nat.succ_pos k) h₁.pos)

/-- The asymptotic filter `atTop ⊓ 𝓟 (commonMeasureIntMultiples γ μ)` for $\mathcal{I} \ni N \to
\infty$ is `NeBot` whenever `γ` and `μ` are rational measures. -/
theorem neBot_atTop_inf_commonMeasureIntMultiples {γ μ : Measure E}
    (hγ : IsRationalMeasure γ) (hμ : IsRationalMeasure μ) :
    (atTop ⊓ 𝓟 (commonMeasureIntMultiples γ μ)).NeBot :=
  Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp hs
    obtain ⟨n, hnI, hna⟩ := (infinite_commonMeasureIntMultiples hγ hμ).exists_gt a
    exact ⟨n, ha n hna.le, hnI⟩

end RationalMeasures

section MeasureTypeClasses

variable {E : Type*} [MeasurableSpace E]

/-- The **type class** $\mathcal{C}_\mu \subseteq E^N$ of a finitely supported measure `μ`,
represented as a `Finset (Fin N → E)`. -/
def measureTypeClassFinset (N : ℕ) (μ : Measure E) : Finset (Fin N → E) := by
  classical
  exact if h : 0 < N ∧ {z : E | μ {z} ≠ 0}.Finite then
    (seqTypeClass N (fun a : h.2.toFinset ↦ μ.real {a.1})).map
      ⟨fun u i ↦ (u i).1, fun _ _ h12 ↦ funext fun i ↦ Subtype.ext (congrFun h12 i)⟩
  else ∅

/-- Definitional unfolding of `measureTypeClassFinset`. -/
theorem measureTypeClassFinset_def (N : ℕ) (μ : Measure E) :
    measureTypeClassFinset N μ = (by
      classical
      exact if h : 0 < N ∧ {z : E | μ {z} ≠ 0}.Finite then
        (seqTypeClass N (fun a : h.2.toFinset ↦ μ.real {a.1})).map
          ⟨fun u i ↦ (u i).1, fun _ _ h12 ↦ funext fun i ↦ Subtype.ext (congrFun h12 i)⟩
      else ∅) := by
  rfl

private lemma empWeight_congr_decidable {α : Type*} (d₁ d₂ : DecidableEq α) {N : ℕ}
    (x : Fin N → α) (a : α) :
    @empWeight α d₁ N x a = @empWeight α d₂ N x a := by
  simp only [empWeight_def, empCount_def]
  congr 3
  ext i
  simp

private lemma seqTypeClass_congr_decidable {α : Type*} [Fintype α] (d₁ d₂ : DecidableEq α)
    (N : ℕ) (p : α → ℝ) :
    @seqTypeClass α _ d₁ N p = @seqTypeClass α _ d₂ N p := by
  ext x
  rw [@mem_seqTypeClass_iff α _ d₁, @mem_seqTypeClass_iff α _ d₂]
  exact forall_congr' fun a ↦ by rw [empWeight_congr_decidable d₁ d₂ x a]

/-- For any $N$-integer measure `μ` and any finite support `S : Finset E` with
`μ (S : Set E)ᶜ = 0`, `measureTypeClassFinset N μ` is the image of
`seqTypeClass N (fun a : S ↦ μ.real {a.1})` under coordinatewise `Subtype.val`. -/
theorem measureTypeClassFinset_eq_map_of_compl_eq_zero [MeasurableSingletonClass E]
    [DecidableEq E] {N : ℕ} {μ : Measure E} (hμ : IsIntMultipleMeasure N μ)
    {S : Finset E} (hS : μ (S : Set E)ᶜ = 0) :
    measureTypeClassFinset N μ =
      (seqTypeClass N (fun a : S ↦ μ.real {a.1})).map
        ⟨fun u i ↦ (u i).1, fun _ _ h12 ↦ funext fun i ↦ Subtype.ext (congrFun h12 i)⟩ := by
  have hcond : 0 < N ∧ {z : E | μ {z} ≠ 0}.Finite := ⟨hμ.pos, hμ.finite_atoms⟩
  let S₀ : Finset E := hcond.2.toFinset
  have hS₀_sub : S₀ ⊆ S := fun z hz ↦ by
    have hne : μ {z} ≠ 0 := hcond.2.mem_toFinset.mp hz
    by_contra hnotS
    exact hne (measure_mono_null (Set.singleton_subset_iff.mpr hnotS) hS)
  rw [measureTypeClassFinset_def, dite_eq_left_of_eq_true (eq_true hcond),
    seqTypeClass_congr_decidable _ inferInstance]
  ext z
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨u₀, hu₀, rfl⟩
    let u : Fin N → S := fun i ↦ ⟨(u₀ i).1, hS₀_sub (u₀ i).2⟩
    refine ⟨u, mem_seqTypeClass_iff.mpr fun a ↦ ?_, rfl⟩
    by_cases ha : a.1 ∈ S₀
    · have hcnt : empCount u a = empCount u₀ ⟨a.1, ha⟩ := by
        simp only [empCount_def]
        congr 1; ext i; simp [u, Subtype.ext_iff]
      rw [empWeight_def, hcnt, ← empWeight_def]
      exact (mem_seqTypeClass_iff.mp hu₀) ⟨a.1, ha⟩
    · have hm0 : μ {a.1} = 0 := by
        by_contra hne
        exact ha (hcond.2.mem_toFinset.mpr hne)
      have hcnt0 : empCount u a = 0 := by
        rw [empCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ heq
        have : (u₀ i).1 = a.1 := congrArg Subtype.val heq
        exact ha (this ▸ (u₀ i).2)
      simp [empWeight_def, hcnt0, measureReal_def, hm0]
  · rintro ⟨u, hu, rfl⟩
    have hinS₀ : ∀ i : Fin N, (u i).1 ∈ S₀ := fun i ↦ by
      have hcnt_pos : 0 < empCount u (u i) := by
        rw [empCount_def]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      have hreal_pos : 0 < μ.real {(u i).1} := by
        rw [← (mem_seqTypeClass_iff.mp hu) (u i), empWeight_def]
        exact div_pos (Nat.cast_pos.mpr hcnt_pos) (Nat.cast_pos.mpr hμ.pos)
      exact hcond.2.mem_toFinset.mpr fun hm0 ↦ by simp [measureReal_def, hm0] at hreal_pos
    let u₀ : Fin N → S₀ := fun i ↦ ⟨(u i).1, hinS₀ i⟩
    refine ⟨u₀, mem_seqTypeClass_iff.mpr fun a₀ ↦ ?_, rfl⟩
    let a : S := ⟨a₀.1, hS₀_sub a₀.2⟩
    have hcnt : empCount u₀ a₀ = empCount u a := by
      simp only [empCount_def]
      congr 1; ext i; simp [u₀, a, Subtype.ext_iff]
    rw [empWeight_def, hcnt, ← empWeight_def]
    exact (mem_seqTypeClass_iff.mp hu) a

/-- Membership characterization for `measureTypeClassFinset N μ`: when `IsIntMultipleMeasure N μ`,
`z ∈ measureTypeClassFinset N μ` iff `MeasureTheory.uniformProbMeasure z = μ`. -/
theorem mem_measureTypeClassFinset_iff [MeasurableSingletonClass E] {N : ℕ} {μ : Measure E}
    (hμ : IsIntMultipleMeasure N μ) {z : Fin N → E} :
    z ∈ measureTypeClassFinset N μ ↔ MeasureTheory.uniformProbMeasure z = μ := by
  classical
  let S₀ : Finset E := hμ.finite_atoms.toFinset
  have hS₀_compl : μ (S₀ : Set E)ᶜ = 0 :=
    hμ.compl_eq_zero_of_atoms_subset fun x hx ↦ hμ.finite_atoms.mem_toFinset.mpr hx
  let S : Finset E := S₀ ∪ Finset.univ.image z
  have hS_compl : μ (S : Set E)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (by exact_mod_cast Finset.subset_union_left))
      hS₀_compl
  obtain ⟨hpS, hμ_rep⟩ := hμ.isIntMultiplePMF_of_compl_eq_zero hS_compl
  rw [measureTypeClassFinset_eq_map_of_compl_eq_zero hμ hS_compl, Finset.mem_map]
  let u : Fin N → S := fun i ↦
    ⟨z i, Finset.mem_union_right S₀ (Finset.mem_image_of_mem z (Finset.mem_univ i))⟩
  have hunif_eq : MeasureTheory.uniformProbMeasure z =
      MeasureTheory.finiteProbMeasure Subtype.val (empWeight u) := by
    ext A _
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Fintype.card_fin]
    have hpart : (Finset.univ : Finset (Fin N)) =
        Finset.univ.biUnion fun a : S ↦ Finset.univ.filter fun i : Fin N ↦ u i = a := by
      ext i; simp
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ u i = a),
        ENNReal.ofReal ((N : ℝ)⁻¹) * A.indicator 1 (z i) =
          ENNReal.ofReal ((N : ℝ)⁻¹) * A.indicator 1 a.1 := fun i hi ↦ by
      have hui : z i = a.1 := congrArg Subtype.val (Finset.mem_filter.mp hi).2
      rw [hui]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [empWeight_def, empCount_def, div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  constructor
  · rintro ⟨u', hu', hu'_eq⟩
    have hu'_u : u' = u := funext fun i ↦ Subtype.ext (congrFun hu'_eq i)
    subst hu'_u
    rw [hunif_eq, hμ_rep]
    congr 1
    exact funext (mem_seqTypeClass_iff.mp hu')
  · intro heq
    refine ⟨u, mem_seqTypeClass_iff.mpr fun a ↦ ?_, rfl⟩
    have hsing := congrArg (fun ν : Measure E ↦ ν.real {a.1}) heq
    have hs := (finiteProbMeasure_subtype_singleton S
      (isIntMultiplePMF_empWeight hμ.pos u).isWeightVec.nonneg a.1).2
    simp only [a.2, ↓reduceDIte] at hs
    rw [hunif_eq, hs] at hsing
    exact hsing

/-- `measureTypeClassFinset N μ` is nonempty whenever `IsIntMultipleMeasure N μ`. -/
theorem measureTypeClassFinset_nonempty [MeasurableSingletonClass E] {N : ℕ} {μ : Measure E}
    (hμ : IsIntMultipleMeasure N μ) : (measureTypeClassFinset N μ).Nonempty := by
  classical
  let S₀ : Finset E := hμ.finite_atoms.toFinset
  have hS₀_compl : μ (S₀ : Set E)ᶜ = 0 :=
    hμ.compl_eq_zero_of_atoms_subset fun x hx ↦ hμ.finite_atoms.mem_toFinset.mpr hx
  obtain ⟨hp, _⟩ := hμ.isIntMultiplePMF_of_compl_eq_zero hS₀_compl
  rw [measureTypeClassFinset_eq_map_of_compl_eq_zero hμ hS₀_compl]
  exact ((seqTypeClass_nonempty_iff hμ.pos).mpr hp).map

/-- The uniform probability distribution on `measureTypeClassFinset N μ` (`Fin N → E`). -/
def uniformTypeClassMeasure (N : ℕ) (μ : Measure E) : Measure (Fin N → E) :=
  MeasureTheory.uniformProbMeasure (Subtype.val : measureTypeClassFinset N μ → (Fin N → E))

/-- Definitional unfolding of `uniformTypeClassMeasure`. -/
theorem uniformTypeClassMeasure_def (N : ℕ) (μ : Measure E) :
    uniformTypeClassMeasure N μ =
      MeasureTheory.uniformProbMeasure
        (Subtype.val : measureTypeClassFinset N μ → (Fin N → E)) := by
  rfl

/-- `uniformTypeClassMeasure N μ` is a probability measure whenever `IsIntMultipleMeasure N μ`. -/
theorem isProbabilityMeasure_uniformTypeClassMeasure [MeasurableSingletonClass E]
    {N : ℕ} {μ : Measure E} (hμ : IsIntMultipleMeasure N μ) :
    IsProbabilityMeasure (uniformTypeClassMeasure N μ) := by
  have _ : Nonempty (measureTypeClassFinset N μ) := (measureTypeClassFinset_nonempty hμ).to_subtype
  exact MeasureTheory.isProbabilityMeasure_uniformProbMeasure Subtype.val

end MeasureTypeClasses

section LiftingSampleExpectation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized sequence inner product $\frac{1}{N} \langle y^N, z^N \rangle =
\frac{1}{N} \sum_{i = 0}^{N - 1} \langle y_i, z_i \rangle$. -/
def normalizedSeqInner {N : ℕ} (y z : Fin N → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪y i, z i⟫

/-- Definitional unfolding of `normalizedSeqInner`. -/
theorem normalizedSeqInner_def {N : ℕ} (y z : Fin N → E) :
    normalizedSeqInner y z = (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪y i, z i⟫ := by
  rfl

variable [MeasurableSpace E]

/-- Expected maximum normalized inner product
$\mathbb{E}\left[\max_{z^N \in \mathcal{A}} \frac{1}{N} \langle Y^N, z^N \rangle\right]$ from
Lemma 2 (`\label{lem1}`, eq. `\eqref{e_66}`), where $L := \lfloor \exp(N R) \rfloor$ sequences are
sampled uniformly at random with replacement from $\mathcal{C}_\mu =
\mathrm{measureTypeClassFinset}\ N\ \mu$ to form $\mathcal{A}$ and $Y^N \sim
\mathrm{uniformTypeClassMeasure}\ N\ \gamma$ independently. -/
def liftingSampleExpectation (γ μ : Measure E) (R : ℝ) (N : ℕ) : ℝ := by
  classical
  let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
  exact if hL : 0 < L then
    have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    ∫ p : (Fin N → E) × (Fin L → (Fin N → E)),
      (Finset.univ.image p.2).sup' (Finset.univ_nonempty.image p.2)
        (fun z ↦ normalizedSeqInner p.1 z)
      ∂((uniformTypeClassMeasure N γ).prod
        (Measure.pi fun _ : Fin L ↦ uniformTypeClassMeasure N μ))
  else 0

/-- For `R ≥ 0`, `L = Nat.floor (Real.exp ((N : ℝ) * R))` is strictly positive. -/
theorem floor_exp_mul_pos {N : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    0 < Nat.floor (Real.exp ((N : ℝ) * R)) :=
  Nat.floor_pos.mpr (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg N) hR))

/-- Unfolding of `liftingSampleExpectation` for `R ≥ 0`. -/
theorem liftingSampleExpectation_eq_of_nonneg (γ μ : Measure E) {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
    have _ : Nonempty (Fin L) := ⟨⟨0, floor_exp_mul_pos hR⟩⟩
    liftingSampleExpectation γ μ R N =
      ∫ p : (Fin N → E) × (Fin L → (Fin N → E)),
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner p.1 (p.2 j))
        ∂((uniformTypeClassMeasure N γ).prod
          (Measure.pi fun _ : Fin L ↦ uniformTypeClassMeasure N μ)) := by
  classical
  dsimp only [liftingSampleExpectation]
  have hL : 0 < Nat.floor (Real.exp ((N : ℝ) * R)) := floor_exp_mul_pos hR
  simp only [hL, ↓reduceDIte]
  congr 1; funext p
  let _ : Nonempty (Fin (Nat.floor (Real.exp ((N : ℝ) * R)))) := ⟨⟨0, hL⟩⟩
  exact Finset.sup'_image (Finset.univ_nonempty.image p.2) (fun z ↦ normalizedSeqInner p.1 z)

end LiftingSampleExpectation

end Papers.arxiv_2604_14061

end
