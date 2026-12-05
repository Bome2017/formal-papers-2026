module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02255.ChannelZeroError
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Bandit-Channel Interaction and Adapted Subsequence Measure Preservation

Formalization of the stochastic $K$-armed bandit and discrete memoryless actuation channel
interaction model, Bernoulli bandit instances, clean and noisy-actuation best-arm identification
protocols, positive-support channel realization events, and adapted subsequence measure
preservation for infinite product measures from Merve Karakas, Osama Hanna, Lin F. Yang, and
Christina Fragouli, *"Best-Arm Identification with Noisy Actuation"*, `arXiv:2604.02255v1`
(`isit2026/isit_version.tex`, Sections 2.1–2.2).

## Main declarations

- **Adapted subsequence preservation for infinite product measures**:
  `prefixProj`, `DependsOnlyOnPrefix`, `measurePreserving_subseq_infinitePi`.
- **Stochastic $K$-armed bandits and Bernoulli instances**:
  `BanditInstance`, `IsProbBandit`, `HasFiniteMeanBandit`, `armMean`, `meanVector`,
  `IsUniqueBestArm`, `armGap`, `IsSubgaussianBandit`, `bernoulliMeasure`,
  `hasSubgaussianMGF_bernoulliMeasure`, `bernoulliBandit`, `isSubgaussianBandit_bernoulliBandit`.
- **Clean BAI algorithms and noisy-actuation protocols**:
  `CleanOmega`, `cleanMeasure`, `CleanBAIAlgorithm`, `cleanTrace`, `cleanStoppedAt`,
  `cleanStopTime`, `cleanEstimate`, `IsDeltaCorrectClean`, `ActuationStep`, `ActuationOmega`,
  `stepMeasure`, `actuationMeasure`, `InOutputSupportOmega`, `ae_inOutputSupportOmega`,
  `ActuationProtocol`, `actuationTrace`, `actuationStoppedAt`, `actuationStopTime`,
  `actuationEstimate`, `IsDeltaCorrectActuation`.

## Source correspondence

- `isit2026/isit_version.tex` (`arXiv:2604.02255v1`):
  - Section 2.1 (Bandit instance and objective): `BanditInstance`, `armMean`,
    `meanVector`, `IsUniqueBestArm`, `armGap`, `CleanBAIAlgorithm`, `cleanTrace`, `cleanStopTime`,
    `cleanEstimate`, `IsDeltaCorrectClean`.
  - Section 2.2 (Actuation channel and arm mismatch): `ActuationOmega`,
    `stepMeasure`, `actuationMeasure`, `InOutputSupportOmega`, `ae_inOutputSupportOmega`,
    `ActuationProtocol`, `actuationTrace`, `actuationStopTime`, `actuationEstimate`,
    `IsDeltaCorrectActuation`.
-/

@[expose] public section

open scoped Finset BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2604_02255

/-! ### 1. Adapted Subsequence Preservation for Infinite Product Measures -/

section SubsequenceMeasurePreserving

/-- Prefix projection sending `ω : ℕ → α` to its first `n` coordinates `Fin n → α`. -/
def prefixProj {α : Type*} (n : ℕ) (ω : ℕ → α) : Fin n → α :=
  fun i ↦ ω i.val

/-- Definitional unfolding of `prefixProj`. -/
lemma prefixProj_def {α : Type*} (n : ℕ) (ω : ℕ → α) :
    prefixProj n ω = fun i : Fin n ↦ ω i.val := rfl

variable {α : Type*} [MeasurableSpace α]

/-- Measurability of `prefixProj n`. -/
lemma measurable_prefixProj (n : ℕ) : Measurable (prefixProj (α := α) n) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.val

/-- Predicate `p : (ℕ → α) → Prop` depends only on the first `n` coordinates `ω 0, ..., ω (n - 1)`
in a measurable way. -/
def DependsOnlyOnPrefix (n : ℕ) (p : (ℕ → α) → Prop) : Prop :=
  ∃ S : Set (Fin n → α), MeasurableSet S ∧ {ω : ℕ → α | p ω} = prefixProj n ⁻¹' S

/-- Definitional unfolding of `DependsOnlyOnPrefix`. -/
lemma dependsOnlyOnPrefix_def (n : ℕ) (p : (ℕ → α) → Prop) :
    DependsOnlyOnPrefix n p ↔
      ∃ S : Set (Fin n → α), MeasurableSet S ∧ {ω : ℕ → α | p ω} = prefixProj n ⁻¹' S := Iff.rfl

/-- Any predicate satisfying `DependsOnlyOnPrefix n` defines a measurable set. -/
lemma DependsOnlyOnPrefix.measurableSet {n : ℕ} {p : (ℕ → α) → Prop}
    (hp : DependsOnlyOnPrefix n p) : MeasurableSet {ω : ℕ → α | p ω} := by
  obtain ⟨S, hS, heq⟩ := hp
  rw [heq]
  exact hS.preimage (measurable_prefixProj n)

/-- Monotonicity of `DependsOnlyOnPrefix` in the prefix length `n`. -/
lemma DependsOnlyOnPrefix.mono {m n : ℕ} (hmn : m ≤ n) {p : (ℕ → α) → Prop}
    (hp : DependsOnlyOnPrefix m p) : DependsOnlyOnPrefix n p := by
  obtain ⟨S, hS, heq⟩ := hp
  let proj : (Fin n → α) → (Fin m → α) := fun x i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply _
  refine ⟨proj ⁻¹' S, hS.preimage hproj, ?_⟩
  rw [heq]
  rfl

/-- Conjunction preserves `DependsOnlyOnPrefix n`. -/
lemma DependsOnlyOnPrefix.and {n : ℕ} {p q : (ℕ → α) → Prop}
    (hp : DependsOnlyOnPrefix n p) (hq : DependsOnlyOnPrefix n q) :
    DependsOnlyOnPrefix n (fun ω ↦ p ω ∧ q ω) := by
  obtain ⟨Sp, hSp, hp_eq⟩ := hp
  obtain ⟨Sq, hSq, hq_eq⟩ := hq
  refine ⟨Sp ∩ Sq, hSp.inter hSq, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
  have hpω : p ω ↔ prefixProj n ω ∈ Sp := by
    simpa [Set.ext_iff] using Set.ext_iff.mp hp_eq ω
  have hqω : q ω ↔ prefixProj n ω ∈ Sq := by
    simpa [Set.ext_iff] using Set.ext_iff.mp hq_eq ω
  exact and_congr hpω hqω

/-- Countable disjunction preserves `DependsOnlyOnPrefix n`. -/
lemma DependsOnlyOnPrefix.exists_nat {n : ℕ} {p : ℕ → (ℕ → α) → Prop}
    (hp : ∀ k : ℕ, DependsOnlyOnPrefix n (p k)) :
    DependsOnlyOnPrefix n (fun ω ↦ ∃ k : ℕ, p k ω) := by
  choose S hS heq using hp
  refine ⟨⋃ k : ℕ, S k, MeasurableSet.iUnion hS, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion]
  refine exists_congr fun k ↦ ?_
  simpa [Set.ext_iff] using Set.ext_iff.mp (heq k) ω

/-- Membership of `ω k` in a measurable set `A` for `k < n` depends only on prefix `n`. -/
lemma dependsOnlyOnPrefix_eval_mem {n k : ℕ} (hk : k < n) {A : Set α} (hA : MeasurableSet A) :
    DependsOnlyOnPrefix n (fun ω : ℕ → α ↦ ω k ∈ A) := by
  refine ⟨(fun x : Fin n → α ↦ x ⟨k, hk⟩) ⁻¹' A, hA.preimage (measurable_pi_apply _), ?_⟩
  rfl

private lemma infinitePi_prefix_inter_eval (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) {B : Set (Fin n → α)} (hB : MeasurableSet B) {A : Set α} (hA : MeasurableSet A) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) ((prefixProj n ⁻¹' B) ∩ {ω : ℕ → α | ω n ∈ A}) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) (prefixProj n ⁻¹' B) * μ A := by
  let I : Finset ℕ := Finset.range (n + 1)
  let eI : I ≃ Fin (n + 1) :=
    { toFun := fun j ↦ ⟨j.val, Finset.mem_range.mp j.2⟩
      invFun := fun i ↦ ⟨i.val, Finset.mem_range.mpr i.isLt⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun i ↦ by ext; rfl }
  let restrictFin : (ℕ → α) → (Fin (n + 1) → α) := prefixProj (n + 1)
  have hrestrict_map :
      (Measure.infinitePi (fun _ : ℕ ↦ μ)).map restrictFin =
        Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
    have hcomp : restrictFin =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ α) eI) ∘ I.restrict := by
      ext ω i
      simp [restrictFin, prefixProj, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eI]
    rw [hcomp, ← Measure.map_map
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ α) eI).measurable
      (Finset.measurable_restrict I), Measure.infinitePi_map_restrict]
    exact Measure.pi_map_piCongrLeft eI (fun _ : Fin (n + 1) ↦ μ)
  let succEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) (Fin.last n)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)
  let E : Set (Fin (n + 1) → α) := succEquiv ⁻¹' (A ×ˢ B)
  have hE_meas : MeasurableSet E := (hA.prod hB).preimage succEquiv.measurable
  have hpre_E : restrictFin ⁻¹' E = (prefixProj n ⁻¹' B) ∩ {ω : ℕ → α | ω n ∈ A} := by
    ext ω
    simp only [E, Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have h1 : (succEquiv (restrictFin ω)).1 = ω n := rfl
    have h2 : (succEquiv (restrictFin ω)).2 = prefixProj n ω := by
      funext j
      simp [succEquiv, restrictFin, prefixProj, Fin.init_def]
    rw [h1, h2, and_comm]
  have hE_meas_val :
      Measure.infinitePi (fun _ : ℕ ↦ μ) (restrictFin ⁻¹' E) =
        μ A * Measure.pi (fun _ : Fin n ↦ μ) B := by
    rw [← Measure.map_apply (measurable_prefixProj (n + 1)) hE_meas, hrestrict_map]
    have hmap_succ :
        (Measure.pi (fun _ : Fin (n + 1) ↦ μ)).map succEquiv =
          μ.prod (Measure.pi (fun _ : Fin n ↦ μ)) := hmp.map_eq
    rw [← Measure.map_apply succEquiv.measurable (hA.prod hB), hmap_succ, Measure.prod_prod]
  have hB_meas_val :
      Measure.infinitePi (fun _ : ℕ ↦ μ) (prefixProj n ⁻¹' B) =
        Measure.pi (fun _ : Fin n ↦ μ) B := by
    let B' : Set (Fin (n + 1) → α) := succEquiv ⁻¹' (Set.univ ×ˢ B)
    have hB'_meas : MeasurableSet B' := (MeasurableSet.univ.prod hB).preimage succEquiv.measurable
    have hpre_B' : restrictFin ⁻¹' B' = prefixProj n ⁻¹' B := by
      ext ω
      simp only [B', Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
      have h2 : (succEquiv (restrictFin ω)).2 = prefixProj n ω := by
        funext j
        simp [succEquiv, restrictFin, prefixProj, Fin.init_def]
      rw [h2]
    rw [← hpre_B', ← Measure.map_apply (measurable_prefixProj (n + 1)) hB'_meas, hrestrict_map,
      ← Measure.map_apply succEquiv.measurable (MeasurableSet.univ.prod hB), hmp.map_eq,
      Measure.prod_prod, measure_univ, one_mul]
  rw [← hpre_E, hE_meas_val, hB_meas_val, mul_comm]

/-- Finite intersection over `Finset` preserves `DependsOnlyOnPrefix n`. -/
lemma dependsOnlyOnPrefix_finset_all {n : ℕ} {ι : Type*} (s : Finset ι)
    {p : ι → (ℕ → α) → Prop} (hp : ∀ i ∈ s, DependsOnlyOnPrefix n (p i)) :
    DependsOnlyOnPrefix n (fun ω ↦ ∀ i ∈ s, p i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
    ext ω; simp
  | @insert a s ha ih =>
    have ha_dep := hp a (Finset.mem_insert_self a s)
    have hs_dep := ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    obtain ⟨Sa, hSa, ha_eq⟩ := ha_dep
    obtain ⟨Ss, hSs, hs_eq⟩ := hs_dep
    refine ⟨Sa ∩ Ss, hSa.inter hSs, ?_⟩
    ext ω
    simp only [Finset.forall_mem_insert, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
    have h1 : p a ω ↔ prefixProj n ω ∈ Sa := by
      simpa [Set.ext_iff] using Set.ext_iff.mp ha_eq ω
    have h2 : (∀ i ∈ s, p i ω) ↔ prefixProj n ω ∈ Ss := by
      simpa [Set.ext_iff] using Set.ext_iff.mp hs_eq ω
    exact and_congr h1 h2

/-- Finite disjunction over `Finset` preserves `DependsOnlyOnPrefix n`. -/
lemma dependsOnlyOnPrefix_finset_exists {n : ℕ} {ι : Type*} (s : Finset ι)
    {p : ι → (ℕ → α) → Prop} (hp : ∀ i ∈ s, DependsOnlyOnPrefix n (p i)) :
    DependsOnlyOnPrefix n (fun ω ↦ ∃ i ∈ s, p i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, MeasurableSet.empty, ?_⟩
    ext ω; simp
  | @insert a s ha ih =>
    have ha_dep := hp a (Finset.mem_insert_self a s)
    have hs_dep := ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    obtain ⟨Sa, hSa, ha_eq⟩ := ha_dep
    obtain ⟨Ss, hSs, hs_eq⟩ := hs_dep
    refine ⟨Sa ∪ Ss, hSa.union hSs, ?_⟩
    ext ω
    simp only [Finset.exists_mem_insert, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union]
    have h1 : p a ω ↔ prefixProj n ω ∈ Sa := by
      simpa [Set.ext_iff] using Set.ext_iff.mp ha_eq ω
    have h2 : (∃ i ∈ s, p i ω) ↔ prefixProj n ω ∈ Ss := by
      simpa [Set.ext_iff] using Set.ext_iff.mp hs_eq ω
    exact or_congr h1 h2

private lemma measurable_subseq_map (τ : ℕ → (ℕ → α) → ℕ)
    (hadapt : ∀ s n : ℕ, DependsOnlyOnPrefix n (fun ω ↦ τ s ω = n)) :
    Measurable (fun ω : ℕ → α ↦ fun s ↦ ω (τ s ω)) := by
  refine Measurable.of_eval fun s ↦ ?_
  intro B hB
  have hpre : (fun ω : ℕ → α ↦ ω (τ s ω)) ⁻¹' B =
      ⋃ n : ℕ, ({ω : ℕ → α | τ s ω = n} ∩ (fun ω : ℕ → α ↦ ω n) ⁻¹' B) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨τ s ω, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦
    (hadapt s n).measurableSet.inter (hB.preimage (measurable_pi_apply n))

/-- Any strictly increasing sequence of adapted random indices `τ : ℕ → (ℕ → α) → ℕ` on an
i.i.d. product space `Measure.infinitePi (fun _ : ℕ ↦ μ)` defines a measure-preserving
subsequence map `ω ↦ (fun s ↦ ω (τ s ω))`. -/
theorem measurePreserving_subseq_infinitePi (μ : Measure α) [IsProbabilityMeasure μ]
    (τ : ℕ → (ℕ → α) → ℕ)
    (hmono : ∀ ω : ℕ → α, StrictMono (fun s ↦ τ s ω))
    (hadapt : ∀ s n : ℕ, DependsOnlyOnPrefix n (fun ω ↦ τ s ω = n)) :
    MeasurePreserving (fun ω s ↦ ω (τ s ω))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) (Measure.infinitePi (fun _ : ℕ ↦ μ)) where
  measurable := measurable_subseq_map τ hadapt
  map_eq := by
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
    let Φ : (ℕ → α) → (ℕ → α) := fun ω s ↦ ω (τ s ω)
    have hΦ_meas : Measurable Φ := measurable_subseq_map τ hadapt
    have hprefix : ∀ (m : ℕ) (A : ℕ → Set α), (∀ s < m, MeasurableSet (A s)) →
        P (⋂ s ∈ Finset.range m, {ω : ℕ → α | ω (τ s ω) ∈ A s}) =
          ∏ s ∈ Finset.range m, μ (A s) := by
      intro m
      induction m with
      | zero =>
        intro A _
        simp [P, measure_univ]
      | succ m ih =>
        intro A hA
        let Em : Set (ℕ → α) := ⋂ s ∈ Finset.range m, {ω : ℕ → α | ω (τ s ω) ∈ A s}
        have hEm_eq : (⋂ s ∈ Finset.range (m + 1), {ω : ℕ → α | ω (τ s ω) ∈ A s}) =
            Em ∩ {ω : ℕ → α | ω (τ m ω) ∈ A m} := by
          rw [Finset.range_add_one, Finset.set_biInter_insert, Set.inter_comm]
        rw [hEm_eq, Finset.prod_range_succ]
        have hpart : Em ∩ {ω : ℕ → α | ω (τ m ω) ∈ A m} =
            ⋃ n : ℕ, (Em ∩ {ω : ℕ → α | τ m ω = n}) ∩ {ω : ℕ → α | ω n ∈ A m} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨τ m ω, ⟨h1, rfl⟩, h2⟩
          · rintro ⟨n, ⟨h1, hn⟩, h2⟩
            exact ⟨h1, hn ▸ h2⟩
        have hEm_part : Em = ⋃ n : ℕ, (Em ∩ {ω : ℕ → α | τ m ω = n}) := by
          ext ω
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ ⟨τ m ω, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
        have hdisj1 : Pairwise fun n₁ n₂ : ℕ ↦
            Disjoint (Em ∩ {ω : ℕ → α | τ m ω = n₁}) (Em ∩ {ω : ℕ → α | τ m ω = n₂}) := by
          intro n₁ n₂ hne
          rw [Set.disjoint_left]
          intro ω ⟨_, h1⟩ ⟨_, h2⟩
          exact hne (h1.symm.trans h2)
        have hdisj2 : Pairwise fun n₁ n₂ : ℕ ↦
            Disjoint ((Em ∩ {ω : ℕ → α | τ m ω = n₁}) ∩ {ω : ℕ → α | ω n₁ ∈ A m})
              ((Em ∩ {ω : ℕ → α | τ m ω = n₂}) ∩ {ω : ℕ → α | ω n₂ ∈ A m}) := by
          intro n₁ n₂ hne
          exact (hdisj1 hne).mono Set.inter_subset_left Set.inter_subset_left
        have hEm_dep : ∀ n : ℕ,
            ∃ Bn : Set (Fin n → α), MeasurableSet Bn ∧
              Em ∩ {ω : ℕ → α | τ m ω = n} = prefixProj n ⁻¹' Bn := by
          intro n
          have hdep_all : DependsOnlyOnPrefix n
              (fun ω : ℕ → α ↦ (∀ s ∈ Finset.range m, ∃ k ∈ Finset.range n,
                τ s ω = k ∧ ω k ∈ A s) ∧ τ m ω = n) := by
            refine DependsOnlyOnPrefix.and ?_ (hadapt m n)
            refine dependsOnlyOnPrefix_finset_all (Finset.range m) fun s hs ↦ ?_
            have hsm : s < m := Finset.mem_range.mp hs
            refine dependsOnlyOnPrefix_finset_exists (Finset.range n) fun k hk ↦ ?_
            have hkn : k < n := Finset.mem_range.mp hk
            exact DependsOnlyOnPrefix.and ((hadapt s k).mono hkn.le)
              (dependsOnlyOnPrefix_eval_mem hkn (hA s (hsm.trans (Nat.lt_succ_self m))))
          obtain ⟨Bn, hBn, heq⟩ := hdep_all
          refine ⟨Bn, hBn, ?_⟩
          rw [← heq]
          ext ω
          simp only [Em, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun s hs ↦ ⟨τ s ω, ?_, rfl, h1 s hs⟩, h2⟩
            rw [← h2]
            exact hmono ω hs
          · rintro ⟨h1, h2⟩
            refine ⟨fun s hs ↦ ?_, h2⟩
            obtain ⟨k, _, hk1, hk2⟩ := h1 s hs
            rwa [hk1]
        have hmeas_piece : ∀ n : ℕ, MeasurableSet (Em ∩ {ω : ℕ → α | τ m ω = n}) := by
          intro n
          obtain ⟨Bn, hBn, heq⟩ := hEm_dep n
          rw [heq]
          exact hBn.preimage (measurable_prefixProj n)
        have hAm : MeasurableSet (A m) := hA m (Nat.lt_succ_self m)
        rw [hpart, measure_iUnion hdisj2 (fun n ↦ (hmeas_piece n).inter
          (hAm.preimage (measurable_pi_apply n)))]
        have hterm : ∀ n : ℕ,
            P ((Em ∩ {ω : ℕ → α | τ m ω = n}) ∩ {ω : ℕ → α | ω n ∈ A m}) =
              P (Em ∩ {ω : ℕ → α | τ m ω = n}) * μ (A m) := by
          intro n
          obtain ⟨Bn, hBn, heq⟩ := hEm_dep n
          rw [heq]
          exact infinitePi_prefix_inter_eval μ n hBn hAm
        simp_rw [hterm, ENNReal.tsum_mul_right]
        rw [← measure_iUnion hdisj1 hmeas_piece, ← hEm_part,
          ih A (fun s hs ↦ hA s (hs.trans (Nat.lt_succ_self m)))]
    refine (Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_)
    let m : ℕ := s.sup id + 1
    let A : ℕ → Set α := fun i ↦ if i ∈ s then t i else Set.univ
    have hpre : Φ ⁻¹' (Set.pi (s : Set ℕ) t) =
        ⋂ i ∈ Finset.range m, {ω : ℕ → α | ω (τ i ω) ∈ A i} := by
      ext ω
      simp only [Φ, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_range, A]
      constructor
      · intro h i hi
        split_ifs with his
        · exact h i his
        · exact Set.mem_univ _
      · intro h i his
        have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) his)
        have hi_mem := h i him
        rwa [ite_eq_left his] at hi_mem
    have hA_meas : ∀ i < m, MeasurableSet (A i) := by
      intro i _
      dsimp [A]
      split_ifs
      · exact ht i
      · exact MeasurableSet.univ
    rw [Measure.map_apply hΦ_meas (.pi s.countable_toSet fun _ _ ↦ ht _), hpre, hprefix m A hA_meas]
    have hprod : ∏ i ∈ Finset.range m, μ (A i) = ∏ i ∈ s, μ (t i) := by
      rw [← Finset.prod_subset (s₁ := s) (s₂ := Finset.range m)
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [A, hi]
      · intro i _ his
        simp [A, his]
    exact hprod

end SubsequenceMeasurePreserving

/-! ### 2. Stochastic Bandits, Bernoulli Instances, Clean BAI, and Actuation Protocols -/

section BanditsAndProtocols

/-- A stochastic $K$-armed bandit instance assigning a reward measure $\nu_a$ on $\mathbb{R}$
to each arm $a \in \{0, \dots, K-1\}$. -/
@[ext]
structure BanditInstance (K : ℕ) where
  /-- Reward probability measure $\nu_a$ on $\mathbb{R}$ for arm `a`. -/
  rewardMeasure : Fin K → Measure ℝ

/-- Predicate stating that every arm's reward measure in `B` is a probability measure. -/
def IsProbBandit {K : ℕ} (B : BanditInstance K) : Prop :=
  ∀ a : Fin K, IsProbabilityMeasure (B.rewardMeasure a)

/-- Definitional unfolding of `IsProbBandit`. -/
lemma isProbBandit_def {K : ℕ} (B : BanditInstance K) :
    IsProbBandit B ↔ ∀ a : Fin K, IsProbabilityMeasure (B.rewardMeasure a) := Iff.rfl

/-- Predicate stating that every arm's reward measure in `B` has a finite first moment. -/
def HasFiniteMeanBandit {K : ℕ} (B : BanditInstance K) : Prop :=
  ∀ a : Fin K, Integrable id (B.rewardMeasure a)

/-- Definitional unfolding of `HasFiniteMeanBandit`. -/
lemma hasFiniteMeanBandit_def {K : ℕ} (B : BanditInstance K) :
    HasFiniteMeanBandit B ↔ ∀ a : Fin K, Integrable id (B.rewardMeasure a) := Iff.rfl

/-- Expected reward $\mu_a = \mathbb{E}_{r \sim \nu_a}[r]$ of arm `a` in bandit instance `B`. -/
noncomputable def armMean {K : ℕ} (B : BanditInstance K) (a : Fin K) : ℝ :=
  ∫ x : ℝ, x ∂(B.rewardMeasure a)

/-- Definitional unfolding of `armMean`. -/
lemma armMean_def {K : ℕ} (B : BanditInstance K) (a : Fin K) :
    armMean B a = ∫ x : ℝ, x ∂(B.rewardMeasure a) := rfl

/-- Arm mean vector $\mu = (\mu_0, \dots, \mu_{K-1})^\top$ of bandit instance `B`. -/
noncomputable def meanVector {K : ℕ} (B : BanditInstance K) : Fin K → ℝ :=
  fun a ↦ armMean B a

/-- Definitional unfolding of `meanVector`. -/
lemma meanVector_def {K : ℕ} (B : BanditInstance K) :
    meanVector B = fun a ↦ armMean B a := rfl

/-- Evaluation of `meanVector` at arm `a`. -/
@[simp, grind =]
lemma meanVector_apply {K : ℕ} (B : BanditInstance K) (a : Fin K) :
    meanVector B a = armMean B a := rfl

/-- Predicate stating that `aStar` is the unique best arm of `B` ($\mu_a < \mu_{a^\star}$ for all
$a \ne a^\star$). -/
def IsUniqueBestArm {K : ℕ} (B : BanditInstance K) (aStar : Fin K) : Prop :=
  ∀ a : Fin K, a ≠ aStar → armMean B a < armMean B aStar

/-- Definitional unfolding of `IsUniqueBestArm`. -/
lemma isUniqueBestArm_def {K : ℕ} (B : BanditInstance K) (aStar : Fin K) :
    IsUniqueBestArm B aStar ↔ ∀ a : Fin K, a ≠ aStar → armMean B a < armMean B aStar := Iff.rfl

/-- Suboptimality gap $\Delta_a = \mu_{a^\star} - \mu_a$ relative to arm `aStar`. -/
noncomputable def armGap {K : ℕ} (B : BanditInstance K) (aStar a : Fin K) : ℝ :=
  armMean B aStar - armMean B a

/-- Definitional unfolding of `armGap`. -/
lemma armGap_def {K : ℕ} (B : BanditInstance K) (aStar a : Fin K) :
    armGap B aStar a = armMean B aStar - armMean B a := rfl

/-- Positivity of `armGap` for suboptimal arms under `IsUniqueBestArm`. -/
lemma armGap_pos {K : ℕ} {B : BanditInstance K} {aStar : Fin K}
    (hbest : IsUniqueBestArm B aStar) {a : Fin K} (ha : a ≠ aStar) :
    0 < armGap B aStar a :=
  sub_pos.mpr (hbest a ha)

/-- Predicate stating that every arm's centered reward distribution in `B` is `σSq`-sub-Gaussian. -/
def IsSubgaussianBandit {K : ℕ} (B : BanditInstance K) (σSq : ℝ≥0) : Prop :=
  ∀ a : Fin K, ProbabilityTheory.HasSubgaussianMGF (fun x : ℝ ↦ x - armMean B a) σSq
    (B.rewardMeasure a)

/-- Definitional unfolding of `IsSubgaussianBandit`. -/
lemma isSubgaussianBandit_def {K : ℕ} (B : BanditInstance K) (σSq : ℝ≥0) :
    IsSubgaussianBandit B σSq ↔
      ∀ a : Fin K, ProbabilityTheory.HasSubgaussianMGF (fun x : ℝ ↦ x - armMean B a) σSq
        (B.rewardMeasure a) := Iff.rfl

/-- Bernoulli probability measure on `ℝ` with parameter `p` (`(1 - p) δ_0 + p δ_1`). -/
noncomputable def bernoulliMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

/-- Definitional unfolding of `bernoulliMeasure`. -/
lemma bernoulliMeasure_def (p : ℝ) :
    bernoulliMeasure p = ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac 1 := rfl

/-- Evaluation of `bernoulliMeasure p` on any measurable set `S`. -/
lemma bernoulliMeasure_apply {p : ℝ} {S : Set ℝ} (hS : MeasurableSet S) :
    bernoulliMeasure p S =
      ENNReal.ofReal (1 - p) * S.indicator 1 0 + ENNReal.ofReal p * S.indicator 1 1 := by
  simp [bernoulliMeasure, Measure.dirac_apply' _ hS]

/-- For `p ∈ [0, 1]`, `bernoulliMeasure p` is a probability measure. -/
lemma isProbabilityMeasure_bernoulliMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure p) where
  measure_univ := by
    rw [bernoulliMeasure_apply MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp₁) hp₀]
    norm_num

/-- `bernoulliMeasure p` integrates the identity function for every `p : ℝ`. -/
lemma integrable_id_bernoulliMeasure (p : ℝ) : Integrable id (bernoulliMeasure p) := by
  rw [bernoulliMeasure_def]
  exact (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top |>.add_measure
    ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)

/-- For `p ∈ [0, 1]`, the mean of `bernoulliMeasure p` is `p`. -/
lemma integral_id_bernoulliMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∫ x : ℝ, x ∂(bernoulliMeasure p) = p := by
  rw [bernoulliMeasure_def, integral_add_measure
    ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁), ENNReal.toReal_ofReal hp₀]

/-- `bernoulliMeasure p` is supported on `[0, 1]` almost everywhere. -/
lemma ae_mem_Icc_bernoulliMeasure (p : ℝ) :
    ∀ᵐ x : ℝ ∂(bernoulliMeasure p), x ∈ Set.Icc (0 : ℝ) 1 := by
  have hset : {a : ℝ | a ∉ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [ae_iff, hset, bernoulliMeasure_apply measurableSet_Icc.compl]
  have h0 : (Set.Icc (0 : ℝ) 1)ᶜ.indicator (1 : ℝ → ℝ≥0∞) 0 = 0 := by simp
  have h1 : (Set.Icc (0 : ℝ) 1)ᶜ.indicator (1 : ℝ → ℝ≥0∞) 1 = 0 := by simp
  rw [h0, h1]
  simp

/-- Monotonicity of `HasSubgaussianMGF` in the variance proxy parameter. -/
lemma hasSubgaussianMGF_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hc : c₁ ≤ c₂) (h : ProbabilityTheory.HasSubgaussianMGF X c₁ μ) :
    ProbabilityTheory.HasSubgaussianMGF X c₂ μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := by
    refine (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
    have hc' : (c₁ : ℝ) ≤ (c₂ : ℝ) := NNReal.coe_le_coe.mpr hc
    have ht : 0 ≤ t ^ 2 / 2 := by positivity
    nlinarith

/-- For `p ∈ [0, 1]`, `bernoulliMeasure p` has `1`-sub-Gaussian centered MGF. -/
lemma hasSubgaussianMGF_bernoulliMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun x : ℝ ↦ x - ∫ y : ℝ, y ∂(bernoulliMeasure p)) 1 (bernoulliMeasure p) := by
  have : IsProbabilityMeasure (bernoulliMeasure p) := isProbabilityMeasure_bernoulliMeasure hp₀ hp₁
  have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := bernoulliMeasure p)
    (X := id) aemeasurable_id (ae_mem_Icc_bernoulliMeasure p)
  have hpar : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 ≤ (1 : ℝ≥0) := by
    rw [sub_zero, nnNorm_one]
    exact NNReal.coe_le_coe.mp (by norm_num)
  exact hasSubgaussianMGF_mono hpar hhoeff

/-- Bernoulli $K$-armed bandit instance with arm mean vector `μ : Fin K → ℝ`. -/
noncomputable def bernoulliBandit {K : ℕ} (μ : Fin K → ℝ) : BanditInstance K where
  rewardMeasure a := bernoulliMeasure (μ a)

/-- Definitional unfolding of `bernoulliBandit`. -/
lemma bernoulliBandit_def {K : ℕ} (μ : Fin K → ℝ) :
    bernoulliBandit μ = { rewardMeasure := fun a ↦ bernoulliMeasure (μ a) } := rfl

/-- When `μ a ∈ [0, 1]` for all `a`, `bernoulliBandit μ` satisfies `IsProbBandit`. -/
lemma isProbBandit_bernoulliBandit {K : ℕ} {μ : Fin K → ℝ}
    (hμ₀ : ∀ a, 0 ≤ μ a) (hμ₁ : ∀ a, μ a ≤ 1) :
    IsProbBandit (bernoulliBandit μ) :=
  fun a ↦ isProbabilityMeasure_bernoulliMeasure (hμ₀ a) (hμ₁ a)

/-- `bernoulliBandit μ` satisfies `HasFiniteMeanBandit`. -/
lemma hasFiniteMeanBandit_bernoulliBandit {K : ℕ} (μ : Fin K → ℝ) :
    HasFiniteMeanBandit (bernoulliBandit μ) :=
  fun a ↦ integrable_id_bernoulliMeasure (μ a)

/-- When `μ a ∈ [0, 1]` for all `a`, `armMean (bernoulliBandit μ) a = μ a`. -/
@[simp, grind =]
lemma armMean_bernoulliBandit {K : ℕ} {μ : Fin K → ℝ}
    (hμ₀ : ∀ a, 0 ≤ μ a) (hμ₁ : ∀ a, μ a ≤ 1) (a : Fin K) :
    armMean (bernoulliBandit μ) a = μ a :=
  integral_id_bernoulliMeasure (hμ₀ a) (hμ₁ a)

/-- When `μ a ∈ [0, 1]` for all `a`, `bernoulliBandit μ` is `1`-sub-Gaussian. -/
lemma isSubgaussianBandit_bernoulliBandit {K : ℕ} {μ : Fin K → ℝ}
    (hμ₀ : ∀ a, 0 ≤ μ a) (hμ₁ : ∀ a, μ a ≤ 1) :
    IsSubgaussianBandit (bernoulliBandit μ) 1 :=
  fun a ↦ hasSubgaussianMGF_bernoulliMeasure (hμ₀ a) (hμ₁ a)

/-- Canonical sample space $\Omega_{\mathrm{clean}} = \mathbb{N} \to
(\mathrm{Fin}\ K \to \mathbb{R})$ of i.i.d. reward tables across rounds. -/
abbrev CleanOmega (K : ℕ) : Type := ℕ → (Fin K → ℝ)

/-- Canonical product measure on `CleanOmega K` induced by a $K$-armed bandit `B`. -/
noncomputable def cleanMeasure {K : ℕ} (B : BanditInstance K) : Measure (CleanOmega K) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.pi B.rewardMeasure

/-- Definitional unfolding of `cleanMeasure`. -/
lemma cleanMeasure_def {K : ℕ} (B : BanditInstance K) :
    cleanMeasure B = Measure.infinitePi fun _ : ℕ ↦ Measure.pi B.rewardMeasure := rfl

/-- When `IsProbBandit B`, `cleanMeasure B` is a probability measure. -/
lemma isProbabilityMeasure_cleanMeasure {K : ℕ} {B : BanditInstance K} (hB : IsProbBandit B) :
    IsProbabilityMeasure (cleanMeasure B) := by
  have : ∀ a : Fin K, IsProbabilityMeasure (B.rewardMeasure a) := hB
  rw [cleanMeasure_def]
  infer_instance

/-- A clean fixed-confidence best-arm identification algorithm with internal randomness space `U`:
at round `t`, given seed `u` and observed arm-reward history `Fin t → Fin K × ℝ`, returns either
`Sum.inl a` (pull arm `a`) or `Sum.inr aHat` (stop and output `aHat`). -/
@[ext]
structure CleanBAIAlgorithm (K : ℕ) (U : Type*) where
  /-- Decision rule at round `t`. -/
  decide : ∀ t : ℕ, U → (Fin t → Fin K × ℝ) → Sum (Fin K) (Fin K)

/-- Execution trace of a clean BAI algorithm `alg` on seed `u` and reward table sequence `ω`:
returns `some h` if still active at step `t` with history `h`, and `none` if already stopped. -/
def cleanTrace {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U) (ω : CleanOmega K) :
    ∀ t : ℕ, Option (Fin t → Fin K × ℝ)
  | 0 => some Fin.elim0
  | t + 1 =>
    match cleanTrace alg u ω t with
    | none => none
    | some h =>
      match alg.decide t u h with
      | Sum.inr _ => none
      | Sum.inl a => some (Fin.snoc h (a, ω t a))

/-- `cleanTrace` at round `0`. -/
lemma cleanTrace_zero {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) :
    cleanTrace alg u ω 0 = some Fin.elim0 := rfl

/-- `cleanTrace` at round `t + 1`. -/
lemma cleanTrace_succ {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) (t : ℕ) :
    cleanTrace alg u ω (t + 1) =
      match cleanTrace alg u ω t with
      | none => none
      | some h =>
        match alg.decide t u h with
        | Sum.inr _ => none
        | Sum.inl a => some (Fin.snoc h (a, ω t a)) := rfl

/-- Predicate holding iff `alg` stops at exact round `t` on `(u, ω)`. -/
def cleanStoppedAt {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) (t : ℕ) : Prop :=
  ∃ h : Fin t → Fin K × ℝ, cleanTrace alg u ω t = some h ∧
    ∃ aHat : Fin K, alg.decide t u h = Sum.inr aHat

/-- If `cleanTrace alg u ω t = none`, it stays `none` at `t + 1`. -/
lemma cleanTrace_none_succ {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) {t : ℕ} (ht : cleanTrace alg u ω t = none) :
    cleanTrace alg u ω (t + 1) = none := by
  simp [cleanTrace, ht]

/-- If `cleanTrace alg u ω t = none`, it stays `none` for all `t' ≥ t`. -/
lemma cleanTrace_none_of_le {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) {t t' : ℕ} (htt : t ≤ t') (ht : cleanTrace alg u ω t = none) :
    cleanTrace alg u ω t' = none := by
  induction htt with
  | refl => exact ht
  | step _ ih => exact cleanTrace_none_succ alg u ω ih

/-- `cleanStoppedAt` holds at most once along any trajectory `(u, ω)`. -/
lemma cleanStoppedAt_unique {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) {t₁ t₂ : ℕ} (h₁ : cleanStoppedAt alg u ω t₁)
    (h₂ : cleanStoppedAt alg u ω t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨h, htr, aHat, hdec⟩ := h₁
    have hnone : cleanTrace alg u ω (t₁ + 1) = none := by simp [cleanTrace, htr, hdec]
    have hnone₂ := cleanTrace_none_of_le alg u ω hlt hnone
    obtain ⟨h', htr', _⟩ := h₂
    rw [hnone₂] at htr'
    cases htr'
  · rfl
  · obtain ⟨h, htr, aHat, hdec⟩ := h₂
    have hnone : cleanTrace alg u ω (t₂ + 1) = none := by simp [cleanTrace, htr, hdec]
    have hnone₁ := cleanTrace_none_of_le alg u ω hgt hnone
    obtain ⟨h', htr', _⟩ := h₁
    rw [hnone₁] at htr'
    cases htr'

/-- Stopping time $\tau_{\mathrm{clean}} \in \mathbb{N}_\infty$ of `alg` on `(u, ω)` (`⊤` if the
algorithm never terminates). -/
noncomputable def cleanStopTime {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : cleanStoppedAt alg u ω t), (t : ℕ∞)

/-- Definitional unfolding of `cleanStopTime`. -/
lemma cleanStopTime_def {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) :
    cleanStopTime alg u ω = ⨅ (t : ℕ) (_ : cleanStoppedAt alg u ω t), (t : ℕ∞) := rfl

/-- When `cleanStoppedAt alg u ω t`, `cleanStopTime alg u ω = t`. -/
lemma cleanStopTime_eq_of_stoppedAt {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) {t : ℕ} (ht : cleanStoppedAt alg u ω t) :
    cleanStopTime alg u ω = t := by
  unfold cleanStopTime
  refine le_antisymm ?_ ?_
  · exact iInf₂_le t ht
  · refine le_iInf₂ fun t' ht' ↦ ?_
    rw [cleanStoppedAt_unique alg u ω ht ht']

/-- Final arm estimate $\hat{a} \in \mathrm{Option}(\mathrm{Fin}\ K)$ output by `alg` upon
stopping (`none` if `alg` never stops). -/
noncomputable def cleanEstimate {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) : Option (Fin K) :=
  by
    classical
    exact if hex : ∃ t : ℕ, cleanStoppedAt alg u ω t then
      let t := Nat.find hex
      match cleanTrace alg u ω t with
      | none => none
      | some h =>
        match alg.decide t u h with
        | Sum.inl _ => none
        | Sum.inr aHat => some aHat
    else none

/-- Definitional unfolding of `cleanEstimate`. -/
lemma cleanEstimate_def {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) :
    cleanEstimate alg u ω =
      by
        classical
        exact if hex : ∃ t : ℕ, cleanStoppedAt alg u ω t then
          let t := Nat.find hex
          match cleanTrace alg u ω t with
          | none => none
          | some h =>
            match alg.decide t u h with
            | Sum.inl _ => none
            | Sum.inr aHat => some aHat
        else none := rfl

/-- When `cleanStoppedAt alg u ω t` with decision `Sum.inr aHat`, `cleanEstimate` is `some aHat`. -/
lemma cleanEstimate_eq_of_stoppedAt {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) {t : ℕ} {h : Fin t → Fin K × ℝ} (htr : cleanTrace alg u ω t = some h)
    {aHat : Fin K} (hdec : alg.decide t u h = Sum.inr aHat) :
    cleanEstimate alg u ω = some aHat := by
  classical
  have hex : ∃ t' : ℕ, cleanStoppedAt alg u ω t' := ⟨t, h, htr, aHat, hdec⟩
  have hfind : Nat.find hex = t :=
    cleanStoppedAt_unique alg u ω (Nat.find_spec hex) ⟨h, htr, aHat, hdec⟩
  unfold cleanEstimate
  rw [dite_eq_left hex]
  cases hfind
  simp only [htr, hdec]

/-- A clean BAI algorithm `alg` with seed distribution `ρ` is `δ`-correct on `B` with unique best
arm `aStar` iff $\Pr(\hat{a} = a^\star) \ge 1 - \delta$. -/
def IsDeltaCorrectClean {K : ℕ} {U : Type*} [MeasurableSpace U] (B : BanditInstance K)
    (ρ : Measure U) (δ : ℝ) (alg : CleanBAIAlgorithm K U) (aStar : Fin K) : Prop :=
  ENNReal.ofReal (1 - δ) ≤ (ρ.prod (cleanMeasure B)) {p | cleanEstimate alg p.1 p.2 = some aStar}

/-- Definitional unfolding of `IsDeltaCorrectClean`. -/
lemma isDeltaCorrectClean_def {K : ℕ} {U : Type*} [MeasurableSpace U] (B : BanditInstance K)
    (ρ : Measure U) (δ : ℝ) (alg : CleanBAIAlgorithm K U) (aStar : Fin K) :
    IsDeltaCorrectClean B ρ δ alg aStar ↔
      ENNReal.ofReal (1 - δ) ≤
        (ρ.prod (cleanMeasure B)) {p | cleanEstimate alg p.1 p.2 = some aStar} := Iff.rfl

/-- One-step sample space `(Fin K → Fin K) × (Fin K → ℝ)` for noisy actuation: a channel
realization mapping each input `x` to an output `y`, paired with a reward vector across all arms. -/
abbrev ActuationStep (K : ℕ) : Type := (Fin K → Fin K) × (Fin K → ℝ)

/-- Canonical sample space $\Omega_{\mathrm{act}} = \mathbb{N} \to \mathrm{ActuationStep}\ K$
for bandit interaction over a discrete memoryless actuation channel. -/
abbrev ActuationOmega (K : ℕ) : Type := ℕ → ActuationStep K

/-- Single-round product measure of channel transitions `W` and arm rewards `B`. -/
noncomputable def stepMeasure {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    (B : BanditInstance K) : Measure (ActuationStep K) :=
  (Measure.pi fun x : Fin K ↦ (W x).toMeasure).prod (Measure.pi B.rewardMeasure)

/-- Definitional unfolding of `stepMeasure`. -/
lemma stepMeasure_def {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K)) (B : BanditInstance K) :
    stepMeasure W B =
      (Measure.pi fun x : Fin K ↦ (W x).toMeasure).prod (Measure.pi B.rewardMeasure) := rfl

/-- Canonical i.i.d. product measure on `ActuationOmega K` for channel `W` and bandit `B`. -/
noncomputable def actuationMeasure {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    (B : BanditInstance K) : Measure (ActuationOmega K) :=
  Measure.infinitePi fun _ : ℕ ↦ stepMeasure W B

/-- Definitional unfolding of `actuationMeasure`. -/
lemma actuationMeasure_def {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K)) (B : BanditInstance K) :
    actuationMeasure W B = Measure.infinitePi fun _ : ℕ ↦ stepMeasure W B := rfl

/-- When `IsProbBandit B`, `stepMeasure W B` is a probability measure. -/
lemma isProbabilityMeasure_stepMeasure {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {B : BanditInstance K} (hB : IsProbBandit B) :
    IsProbabilityMeasure (stepMeasure W B) := by
  have : ∀ a : Fin K, IsProbabilityMeasure (B.rewardMeasure a) := hB
  rw [stepMeasure]
  infer_instance

/-- When `IsProbBandit B`, `actuationMeasure W B` is a probability measure. -/
lemma isProbabilityMeasure_actuationMeasure {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {B : BanditInstance K} (hB : IsProbBandit B) :
    IsProbabilityMeasure (actuationMeasure W B) := by
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  rw [actuationMeasure_def]
  infer_instance

/-- Full-measure event on `ActuationOmega K` that every channel transition `x ↦ (ω t).1 x` lies
in the positive-probability output support `outputSupport W x`. -/
def InOutputSupportOmega {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    (ω : ActuationOmega K) : Prop :=
  ∀ (t : ℕ) (x : Fin K), (ω t).1 x ∈ outputSupport W x

/-- Definitional unfolding of `InOutputSupportOmega`. -/
lemma inOutputSupportOmega_def {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    (ω : ActuationOmega K) :
    InOutputSupportOmega W ω ↔ ∀ (t : ℕ) (x : Fin K), (ω t).1 x ∈ outputSupport W x := Iff.rfl

/-- Almost every realization under `actuationMeasure W B` satisfies `InOutputSupportOmega W`. -/
lemma ae_inOutputSupportOmega {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {B : BanditInstance K} (hB : IsProbBandit B) :
    ∀ᵐ ω : ActuationOmega K ∂(actuationMeasure W B), InOutputSupportOmega W ω := by
  have : ∀ a : Fin K, IsProbabilityMeasure (B.rewardMeasure a) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  rw [ae_iff]
  have hcompl : {ω : ActuationOmega K | ¬ InOutputSupportOmega W ω} =
      ⋃ p : ℕ × Fin K, {ω : ActuationOmega K | (ω p.1).1 p.2 ∉ outputSupport W p.2} := by
    ext ω
    simp [InOutputSupportOmega]
  rw [hcompl]
  refine measure_iUnion_null fun ⟨t, x⟩ ↦ ?_
  let f : ActuationStep K → Fin K := fun s ↦ s.1 x
  have hf_meas : Measurable f := (measurable_pi_apply x).comp measurable_fst
  have hset_eq : {ω : ActuationOmega K | (ω t).1 x ∉ outputSupport W x} =
      (fun ω : ActuationOmega K ↦ ω t) ⁻¹' (f ⁻¹' (outputSupport W x)ᶜ) := rfl
  have hS_meas : MeasurableSet (outputSupport W x)ᶜ := (Set.toFinite _).measurableSet.compl
  rw [hset_eq, ← Measure.map_apply (measurable_pi_apply t) (hS_meas.preimage hf_meas),
    actuationMeasure_def, Measure.infinitePi_map_eval,
    ← Measure.map_apply hf_meas hS_meas]
  have hf_map : (stepMeasure W B).map f = (W x).toMeasure := by
    have hcomp : f = (fun g : Fin K → Fin K ↦ g x) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply x) measurable_fst, stepMeasure,
      Measure.map_fst_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun i : Fin K ↦ (W i).toMeasure) x).map_eq]
  rw [hf_map, PMF.toMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y ∈ outputSupport W x
  · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
  · rw [mem_outputSupport_iff, not_lt, nonpos_iff_eq_zero] at hy
    simp [hy]

/-- An actuation protocol over a $K$-armed channel with internal learner randomness `U`:
at round `t`, the learner produces either a channel input `Sum.inl X_t` or stops with
`Sum.inr aHat` based on `(u, (X_s, r_s)_{s < t})`, while the agent selects an executed arm
`\tilde{a}_t : Fin K` based on received channel outputs `(Y_0, ..., Y_t)`. -/
@[ext]
structure ActuationProtocol (K : ℕ) (U : Type*) where
  /-- Learner policy mapping `(t, u, (X_s, r_s)_{s < t})` to `Sum.inl X_t` or `Sum.inr aHat`. -/
  learner : ∀ t : ℕ, U → (Fin t → Fin K × ℝ) → Sum (Fin K) (Fin K)
  /-- Agent actuation rule mapping received channel symbols `(Y_0, ..., Y_t)` to executed arm. -/
  agent : ∀ t : ℕ, (Fin (t + 1) → Fin K) → Fin K

/-- Execution trace of actuation protocol `P` on `(u, ω)`: returns `some (h, y)` when active at
round `t` with learner history `h : Fin t → Fin K × ℝ` and agent channel output history
`y : Fin t → Fin K`, and `none` after termination. -/
def actuationTrace {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) : ∀ t : ℕ, Option ((Fin t → Fin K × ℝ) × (Fin t → Fin K))
  | 0 => some (Fin.elim0, Fin.elim0)
  | t + 1 =>
    match actuationTrace P u ω t with
    | none => none
    | some (h, y) =>
      match P.learner t u h with
      | Sum.inr _ => none
      | Sum.inl x =>
        let yNew := (ω t).1 x
        let y' := Fin.snoc y yNew
        let aTilde := P.agent t y'
        let rNew := (ω t).2 aTilde
        some (Fin.snoc h (x, rNew), y')

/-- `actuationTrace` at round `0`. -/
lemma actuationTrace_zero {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) :
    actuationTrace P u ω 0 = some (Fin.elim0, Fin.elim0) := rfl

/-- `actuationTrace` at round `t + 1`. -/
lemma actuationTrace_succ {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) (t : ℕ) :
    actuationTrace P u ω (t + 1) =
      match actuationTrace P u ω t with
      | none => none
      | some (h, y) =>
        match P.learner t u h with
        | Sum.inr _ => none
        | Sum.inl x =>
          let yNew := (ω t).1 x
          let y' := Fin.snoc y yNew
          let aTilde := P.agent t y'
          let rNew := (ω t).2 aTilde
          some (Fin.snoc h (x, rNew), y') := rfl

/-- Predicate holding iff `P` stops at exact round `t` on `(u, ω)`. -/
def actuationStoppedAt {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) (t : ℕ) : Prop :=
  ∃ (h : Fin t → Fin K × ℝ) (y : Fin t → Fin K),
    actuationTrace P u ω t = some (h, y) ∧ ∃ aHat : Fin K, P.learner t u h = Sum.inr aHat

/-- If `actuationTrace P u ω t = none`, it stays `none` at `t + 1`. -/
lemma actuationTrace_none_succ {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) {t : ℕ} (ht : actuationTrace P u ω t = none) :
    actuationTrace P u ω (t + 1) = none := by
  simp [actuationTrace, ht]

/-- If `actuationTrace P u ω t = none`, it stays `none` for all `t' ≥ t`. -/
lemma actuationTrace_none_of_le {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) {t t' : ℕ} (htt : t ≤ t') (ht : actuationTrace P u ω t = none) :
    actuationTrace P u ω t' = none := by
  induction htt with
  | refl => exact ht
  | step _ ih => exact actuationTrace_none_succ P u ω ih

/-- `actuationStoppedAt` holds at most once along any trajectory `(u, ω)`. -/
lemma actuationStoppedAt_unique {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) {t₁ t₂ : ℕ} (h₁ : actuationStoppedAt P u ω t₁)
    (h₂ : actuationStoppedAt P u ω t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨h, y, htr, aHat, hdec⟩ := h₁
    have hnone : actuationTrace P u ω (t₁ + 1) = none := by simp [actuationTrace, htr, hdec]
    have hnone₂ := actuationTrace_none_of_le P u ω hlt hnone
    obtain ⟨h', y', htr', _⟩ := h₂
    rw [hnone₂] at htr'
    cases htr'
  · rfl
  · obtain ⟨h, y, htr, aHat, hdec⟩ := h₂
    have hnone : actuationTrace P u ω (t₂ + 1) = none := by simp [actuationTrace, htr, hdec]
    have hnone₁ := actuationTrace_none_of_le P u ω hgt hnone
    obtain ⟨h', y', htr', _⟩ := h₁
    rw [hnone₁] at htr'
    cases htr'

/-- Stopping time $\tau \in \mathbb{N}_\infty$ of `P` on `(u, ω)` (`⊤` if `P` never stops). -/
noncomputable def actuationStopTime {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : actuationStoppedAt P u ω t), (t : ℕ∞)

/-- Definitional unfolding of `actuationStopTime`. -/
lemma actuationStopTime_def {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) :
    actuationStopTime P u ω = ⨅ (t : ℕ) (_ : actuationStoppedAt P u ω t), (t : ℕ∞) := rfl

/-- When `actuationStoppedAt P u ω t`, `actuationStopTime P u ω = t`. -/
lemma actuationStopTime_eq_of_stoppedAt {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) {t : ℕ} (ht : actuationStoppedAt P u ω t) :
    actuationStopTime P u ω = t := by
  unfold actuationStopTime
  refine le_antisymm ?_ ?_
  · exact iInf₂_le t ht
  · refine le_iInf₂ fun t' ht' ↦ ?_
    rw [actuationStoppedAt_unique P u ω ht ht']

/-- Final arm estimate $\hat{a} \in \mathrm{Option}(\mathrm{Fin}\ K)$ output by `P` upon
stopping (`none` if `P` never stops). -/
noncomputable def actuationEstimate {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) : Option (Fin K) :=
  by
    classical
    exact if hex : ∃ t : ℕ, actuationStoppedAt P u ω t then
      let t := Nat.find hex
      match actuationTrace P u ω t with
      | none => none
      | some (h, _) =>
        match P.learner t u h with
        | Sum.inl _ => none
        | Sum.inr aHat => some aHat
    else none

/-- Definitional unfolding of `actuationEstimate`. -/
lemma actuationEstimate_def {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) :
    actuationEstimate P u ω =
      by
        classical
        exact if hex : ∃ t : ℕ, actuationStoppedAt P u ω t then
          let t := Nat.find hex
          match actuationTrace P u ω t with
          | none => none
          | some (h, _) =>
            match P.learner t u h with
            | Sum.inl _ => none
            | Sum.inr aHat => some aHat
        else none := rfl

/-- When `actuationStoppedAt P u ω t` with decision `Sum.inr aHat`, `actuationEstimate` is
`some aHat`. -/
lemma actuationEstimate_eq_of_stoppedAt {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) {t : ℕ} {h : Fin t → Fin K × ℝ} {y : Fin t → Fin K}
    (htr : actuationTrace P u ω t = some (h, y)) {aHat : Fin K}
    (hdec : P.learner t u h = Sum.inr aHat) :
    actuationEstimate P u ω = some aHat := by
  classical
  have hex : ∃ t' : ℕ, actuationStoppedAt P u ω t' := ⟨t, h, y, htr, aHat, hdec⟩
  have hfind : Nat.find hex = t :=
    actuationStoppedAt_unique P u ω (Nat.find_spec hex) ⟨h, y, htr, aHat, hdec⟩
  unfold actuationEstimate
  rw [dite_eq_left hex]
  cases hfind
  simp only [htr, hdec]

/-- An actuation protocol `P` with seed distribution `ρ` is `δ`-correct over channel `W` on
bandit `B` with unique best arm `aStar` iff $\Pr(\hat{a} = a^\star) \ge 1 - \delta$. -/
def IsDeltaCorrectActuation {K : ℕ} {U : Type*} [MeasurableSpace U]
    (W : DiscreteChannel (Fin K) (Fin K)) (B : BanditInstance K) (ρ : Measure U) (δ : ℝ)
    (P : ActuationProtocol K U) (aStar : Fin K) : Prop :=
  ENNReal.ofReal (1 - δ) ≤
    (ρ.prod (actuationMeasure W B)) {p | actuationEstimate P p.1 p.2 = some aStar}

/-- Definitional unfolding of `IsDeltaCorrectActuation`. -/
lemma isDeltaCorrectActuation_def {K : ℕ} {U : Type*} [MeasurableSpace U]
    (W : DiscreteChannel (Fin K) (Fin K)) (B : BanditInstance K) (ρ : Measure U) (δ : ℝ)
    (P : ActuationProtocol K U) (aStar : Fin K) :
    IsDeltaCorrectActuation W B ρ δ P aStar ↔
      ENNReal.ofReal (1 - δ) ≤
        (ρ.prod (actuationMeasure W B)) {p | actuationEstimate P p.1 p.2 = some aStar} := Iff.rfl

end BanditsAndProtocols

end Papers.arxiv_2604_02255
