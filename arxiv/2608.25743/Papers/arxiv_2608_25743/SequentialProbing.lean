module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sequential Product-Measure Tree Probing Calculus

This module develops a trace-local sequential probing calculus over finite product measures
`Measure.pi ν` for proving the random initialization and pruning matching bounds of Lemma 2 and
Lemma 16:

- `DependsOnlyOn`, `dependsOnlyOn_mono`, `dependsOnlyOn_measureReal_and_of_disjoint`.
- `IsPiTraceLocal`, `isPiTraceLocal_depends_eq`, `isPiTraceLocal_depends_outside`,
  `isPiTraceLocal_depends_outside_eq`, `isPiTraceLocal_bind`, `isPiTraceLocal_or`.
- `measureReal_pi_seq_bind_ge`, `measureReal_pi_seq_or_fail_le`,
  `measureReal_pi_seq_bind_fail_le`.
- `traceBranch`, `isPiTraceLocal_traceBranch`, `measurable_traceBranch`,
  `measureReal_pi_traceBranch_ge`.
- `traceSeq`, `traceOr`, `isPiTraceLocal_traceSeq`, `isPiTraceLocal_traceOr`,
  `measurable_traceSeq`, `measurable_traceOr`, `card_traceSeq_le`, `card_traceOr_le`,
  `measureReal_pi_traceSeq_ge`, `measureReal_pi_traceSeq_fail_le`,
  `measureReal_pi_traceOr_fail_le`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 5.1 (Proof of Lemma , Step 2, lines 1724–1800): sequential top-down
  matching of random pruned subtrees without replacement across previously visited neuron sets.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_25743

section ProductSequentialProbing

/-- Predicate asserting that `f : (∀ i, β i) → γ` depends only on coordinates in `S`. -/
def DependsOnlyOn {ι : Type*} {β : ι → Type*} {γ : Type*}
    (S : Finset ι) (f : (∀ i, β i) → γ) : Prop :=
  ∀ z z' : (∀ i, β i), (∀ i ∈ S, z i = z' i) → f z = f z'

lemma dependsOnlyOn_mono {ι : Type*} {β : ι → Type*} {γ : Type*}
    {S T : Finset ι} {f : (∀ i, β i) → γ} (hST : S ⊆ T) (hf : DependsOnlyOn S f) :
    DependsOnlyOn T f :=
  fun z z' h ↦ hf z z' fun i hi ↦ h i (hST hi)

/-- Disjointness of coordinate supports implies factorization of `Measure.pi` probabilities. -/
theorem dependsOnlyOn_measureReal_and_of_disjoint {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {S T : Finset ι} (hST : Disjoint S T)
    {P Q : (∀ i, β i) → Prop}
    (hP_dep : DependsOnlyOn S P) (hQ_dep : DependsOnlyOn T Q)
    (hP_meas : MeasurableSet {z | P z}) (hQ_meas : MeasurableSet {z | Q z}) :
    (Measure.pi ν).real {z | P z ∧ Q z} =
      (Measure.pi ν).real {z | P z} * (Measure.pi ν).real {z | Q z} := by
  classical
  let μ := Measure.pi ν
  have hQ_comp : DependsOnlyOn (Finset.univ \ S) Q :=
    dependsOnlyOn_mono (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hST.symm⟩) hQ_dep
  let d : ∀ i, β i := fun i ↦ Classical.arbitrary (β i)
  let extS : (∀ i : {i // i ∈ S}, β i) → (∀ i, β i) := fun u i ↦
    if h : i ∈ S then u (⟨i, h⟩ : {i // i ∈ S}) else d i
  let extC : (∀ i : {i // i ∉ S}, β i) → (∀ i, β i) := fun v i ↦
    if h : i ∉ S then v (⟨i, h⟩ : {i // i ∉ S}) else d i
  have hextS_meas : Measurable extS :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases h : i ∈ S
      · simp only [extS, h, ↓reduceDIte]
        exact measurable_pi_apply (a := (⟨i, h⟩ : {i // i ∈ S}))
      · simp only [extS, h, ↓reduceDIte]
        exact measurable_const
  have hextC_meas : Measurable extC :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases h : i ∉ S
      · simp only [extC, h]
        exact measurable_pi_apply (a := (⟨i, h⟩ : {i // i ∉ S}))
      · simp only [extC, h]
        exact measurable_const
  let A : Set (∀ i : {i // i ∈ S}, β i) := extS ⁻¹' {z | P z}
  let B : Set (∀ i : {i // i ∉ S}, β i) := extC ⁻¹' {z | Q z}
  have hA_meas : MeasurableSet A := hextS_meas hP_meas
  have hB_meas : MeasurableSet B := hextC_meas hQ_meas
  let e := MeasurableEquiv.piEquivPiSubtypeProd β (· ∈ S)
  let μS : Measure (∀ i : {i // i ∈ S}, β i) := Measure.pi fun i ↦ ν i
  let μC : Measure (∀ i : {i // i ∉ S}, β i) := Measure.pi fun i ↦ ν i
  have hmp : MeasurePreserving e μ (μS.prod μC) := by
    convert measurePreserving_piEquivPiSubtypeProd ν (· ∈ S)
  have hP_iff : ∀ z, P z ↔ P (extS (e z).1) := fun z ↦ by
    have hagree : ∀ i ∈ S, z i = extS (e z).1 i := fun i hi ↦ by
      simp [extS, hi, e]
    exact eq_iff_iff.mp (hP_dep z (extS (e z).1) hagree)
  have hQ_iff : ∀ z, Q z ↔ Q (extC (e z).2) := fun z ↦ by
    have hagree : ∀ i ∈ Finset.univ \ S, z i = extC (e z).2 i := fun i hi ↦ by
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [extC, hiS, e]
    exact eq_iff_iff.mp (hQ_comp z (extC (e z).2) hagree)
  have hpreP : {z | P z} = e ⁻¹' (A ×ˢ Set.univ) := by
    ext z; simp [A, hP_iff z]
  have hpreQ : {z | Q z} = e ⁻¹' (Set.univ ×ˢ B) := by
    ext z; simp [B, hQ_iff z]
  have hprePQ : {z | P z ∧ Q z} = e ⁻¹' (A ×ˢ B) := by
    ext z; simp [A, B, hP_iff z, hQ_iff z]
  have hA_eq : μ {z | P z} = μS A := by
    have h1 := hmp.measure_preimage (hA_meas.prod MeasurableSet.univ).nullMeasurableSet
    rw [← hpreP] at h1
    simpa [Measure.prod_prod] using h1
  have hB_eq : μ {z | Q z} = μC B := by
    have h1 := hmp.measure_preimage (MeasurableSet.univ.prod hB_meas).nullMeasurableSet
    rw [← hpreQ] at h1
    simpa [Measure.prod_prod] using h1
  have hPQ_eq : μ {z | P z ∧ Q z} = μS A * μC B := by
    have h1 := hmp.measure_preimage (hA_meas.prod hB_meas).nullMeasurableSet
    rw [← hprePQ] at h1
    simpa [Measure.prod_prod] using h1
  rw [Measure.real_def, Measure.real_def, Measure.real_def, hPQ_eq, hA_eq, hB_eq,
    ENNReal.toReal_mul]

/-- Trace-local sequential reader predicate over product space `∀ i : ι, β i`: given previously
visited coordinates `U`, `R U z` returns `(result, newVisited)` with `U ⊆ newVisited` and
determinism from the newly visited coordinates `newVisited \ U`. -/
def IsPiTraceLocal {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    (R : Finset ι → (∀ i, β i) → Bool × Finset ι) : Prop :=
  ∀ U z, U ⊆ (R U z).2 ∧
    ∀ z', (∀ i ∈ (R U z).2 \ U, z i = z' i) → R U z' = R U z

lemma isPiTraceLocal_depends_eq {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    {R : Finset ι → (∀ i, β i) → Bool × Finset ι} (hR : IsPiTraceLocal R)
    (U₀ U₁ : Finset ι) (b : Bool) :
    DependsOnlyOn (U₁ \ U₀) (fun z ↦ R U₀ z = (b, U₁)) := by
  intro z z' hagree
  apply propext
  constructor
  · intro hz
    have heq := (hR U₀ z).2 z' fun i hi ↦ hagree i (by rw [hz] at hi; exact hi)
    exact heq.trans hz
  · intro hz'
    have heq := (hR U₀ z').2 z fun i hi ↦ (hagree i (by rw [hz'] at hi; exact hi)).symm
    exact heq.trans hz'

lemma isPiTraceLocal_depends_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {R : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hR : IsPiTraceLocal R) (U : Finset ι) :
    DependsOnlyOn (Finset.univ \ U) (fun z ↦ (R U z).1) := by
  intro z z' hagree
  have heq := (hR U z).2 z' fun i hi ↦
    hagree i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩)
  exact (congrArg Prod.fst heq).symm

lemma isPiTraceLocal_depends_outside_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {R : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hR : IsPiTraceLocal R) (U : Finset ι) (b : Bool) :
    DependsOnlyOn (Finset.univ \ U) (fun z ↦ (R U z).1 = b) := by
  intro z z' hagree
  have heq := isPiTraceLocal_depends_outside hR U z z' hagree
  exact congrArg (· = b) heq

/-- Sequential short-circuit conjunction (`bind`) preserves trace-locality. -/
theorem isPiTraceLocal_bind {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    {R₁ R₂ : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (h1 : IsPiTraceLocal R₁) (h2 : IsPiTraceLocal R₂) :
    IsPiTraceLocal (fun U z ↦
      let res := R₁ U z
      if res.1 then R₂ res.2 z else (false, res.2)) := by
  intro U z
  dsimp only
  obtain ⟨hU1, hloc1⟩ := h1 U z
  cases hres1 : (R₁ U z).1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hU1, fun z' hagree ↦ ?_⟩
    have hz := hloc1 z' hagree
    rw [hz, hres1]
    rfl
  | true =>
    simp only [↓reduceIte]
    obtain ⟨h12, hloc2⟩ := h2 (R₁ U z).2 z
    refine ⟨hU1.trans h12, fun z' hagree ↦ ?_⟩
    have hz1 : R₁ U z' = R₁ U z := hloc1 z' fun i hi ↦ hagree i <| by
      rw [Finset.mem_sdiff] at hi ⊢
      exact ⟨h12 hi.1, hi.2⟩
    have hfst : (R₁ U z').1 = true := by rw [hz1, hres1]
    have hsnd : (R₁ U z').2 = (R₁ U z).2 := congrArg Prod.snd hz1
    simp only [hfst, ↓reduceIte, hsnd]
    exact hloc2 z' fun i hi ↦ hagree i <| by
      rw [Finset.mem_sdiff] at hi ⊢
      exact ⟨hi.1, fun hiU ↦ hi.2 (hU1 hiU)⟩

/-- Sequential short-circuit disjunction (`or`) preserves trace-locality. -/
theorem isPiTraceLocal_or {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    {R₁ R₂ : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (h1 : IsPiTraceLocal R₁) (h2 : IsPiTraceLocal R₂) :
    IsPiTraceLocal (fun U z ↦
      let res := R₁ U z
      if res.1 then (true, res.2) else R₂ res.2 z) := by
  intro U z
  dsimp only
  obtain ⟨hU1, hloc1⟩ := h1 U z
  cases hres1 : (R₁ U z).1 with
  | true =>
    simp only [↓reduceIte]
    refine ⟨hU1, fun z' hagree ↦ ?_⟩
    have hz := hloc1 z' hagree
    rw [hz, hres1]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h12, hloc2⟩ := h2 (R₁ U z).2 z
    refine ⟨hU1.trans h12, fun z' hagree ↦ ?_⟩
    have hz1 : R₁ U z' = R₁ U z := hloc1 z' fun i hi ↦ hagree i <| by
      rw [Finset.mem_sdiff] at hi ⊢
      exact ⟨h12 hi.1, hi.2⟩
    have hfst : (R₁ U z').1 = false := by rw [hz1, hres1]
    have hsnd : (R₁ U z').2 = (R₁ U z).2 := congrArg Prod.snd hz1
    simp only [hfst, Bool.false_eq_true, ↓reduceIte, hsnd]
    exact hloc2 z' fun i hi ↦ hagree i <| by
      rw [Finset.mem_sdiff] at hi ⊢
      exact ⟨hi.1, fun hiU ↦ hi.2 (hU1 hiU)⟩

/-- Chain-rule lower bound for sequential conjunction (`bind`) of trace-local readers. -/
theorem measureReal_pi_seq_bind_ge {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {R₁ R₂ : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (h1 : let _ := Classical.decEq ι; IsPiTraceLocal R₁)
    (h2 : let _ := Classical.decEq ι; IsPiTraceLocal R₂)
    (hm1 : ∀ U, Measurable (R₁ U)) (hm2 : ∀ U, Measurable (R₂ U))
    {U₀ : Finset ι} {K₁ : ℕ}
    (hcard1 : ∀ z, (R₁ U₀ z).2.card ≤ U₀.card + K₁)
    {p₁ p₂ : ℝ} (hp1 : p₁ ≤ (Measure.pi ν).real {z | (R₁ U₀ z).1 = true})
    (hp2 : ∀ U₁, U₀ ⊆ U₁ → U₁.card ≤ U₀.card + K₁ →
      p₂ ≤ (Measure.pi ν).real {z | (R₂ U₁ z).1 = true})
    (hp2_nn : 0 ≤ p₂) :
    p₁ * p₂ ≤ (Measure.pi ν).real
      {z | (let res := R₁ U₀ z; if res.1 then R₂ res.2 z else (false, res.2)).1 = true} := by
  classical
  let μ := Measure.pi ν
  let R := fun U z ↦ let res := R₁ U z; if res.1 then R₂ res.2 z else (false, res.2)
  have hiff : ∀ z, (R U₀ z).1 = true ↔ (R₁ U₀ z).1 = true ∧ (R₂ (R₁ U₀ z).2 z).1 = true := by
    intro z; dsimp [R]; cases (R₁ U₀ z).1 <;> simp
  let candidates : Finset (Finset ι) := Finset.univ.filter fun U₁ ↦ U₀ ⊆ U₁ ∧ U₁.card ≤ U₀.card + K₁
  have hpart : {z | (R U₀ z).1 = true} =
      ⋃ U₁ ∈ candidates, {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = true} := by
    ext z
    simp only [Set.mem_ofPred_eq, hiff, Set.mem_iUnion, exists_prop, candidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1t, h2t⟩
      exact ⟨(R₁ U₀ z).2, ⟨(h1 U₀ z).1, hcard1 z⟩, Prod.ext h1t rfl, h2t⟩
    · rintro ⟨U₁, _, hEq, h2t⟩
      rw [hEq]
      exact ⟨rfl, h2t⟩
  have hdisj : Set.PairwiseDisjoint (candidates : Set (Finset ι))
      fun U₁ ↦ {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = true} := by
    intro U₁ _ U₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨hz1, _⟩ ⟨hz2, _⟩
    exact hne (congrArg Prod.snd (hz1.symm.trans hz2))
  have hm_piece : ∀ U₁, MeasurableSet {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = true} := fun U₁ ↦
    ((hm1 U₀) (MeasurableSet.singleton (true, U₁))).inter
      ((measurable_fst.comp (hm2 U₁)) (MeasurableSet.singleton true))
  have hsum_eq : μ.real {z | (R U₀ z).1 = true} =
      ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = true} := by
    rw [hpart, measureReal_biUnion_finset hdisj (fun U₁ _ ↦ hm_piece U₁)]
  have hpart1 : {z | (R₁ U₀ z).1 = true} = ⋃ U₁ ∈ candidates, {z | R₁ U₀ z = (true, U₁)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, candidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h1t
      exact ⟨(R₁ U₀ z).2, ⟨(h1 U₀ z).1, hcard1 z⟩, Prod.ext h1t rfl⟩
    · rintro ⟨U₁, _, hEq⟩
      exact congrArg Prod.fst hEq
  have hdisj1 : Set.PairwiseDisjoint (candidates : Set (Finset ι))
      fun U₁ ↦ {z | R₁ U₀ z = (true, U₁)} := by
    intro U₁ _ U₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    exact hne (congrArg Prod.snd (hz1.symm.trans hz2))
  have hsum1 : μ.real {z | (R₁ U₀ z).1 = true} =
      ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁)} := by
    rw [hpart1, measureReal_biUnion_finset hdisj1
      fun U₁ _ ↦ (hm1 U₀) (MeasurableSet.singleton (true, U₁))]
  have hsplit : ∀ U₁ ∈ candidates,
      μ.real {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = true} =
        μ.real {z | R₁ U₀ z = (true, U₁)} * μ.real {z | (R₂ U₁ z).1 = true} := by
    intro U₁ _
    exact dependsOnlyOn_measureReal_and_of_disjoint ν
      (Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi2).2 (Finset.mem_sdiff.mp hi1).1)
      (isPiTraceLocal_depends_eq h1 U₀ U₁ true)
      (isPiTraceLocal_depends_outside_eq h2 U₁ true)
      ((hm1 U₀) (MeasurableSet.singleton (true, U₁)))
      ((measurable_fst.comp (hm2 U₁)) (MeasurableSet.singleton true))
  rw [hsum_eq]
  calc p₁ * p₂
      ≤ μ.real {z | (R₁ U₀ z).1 = true} * p₂ := mul_le_mul_of_nonneg_right hp1 hp2_nn
    _ = (∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁)}) * p₂ := by rw [hsum1]
    _ = ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁)} * p₂ := Finset.sum_mul _ _ _
    _ ≤ ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁)} * μ.real {z | (R₂ U₁ z).1 = true} := by
        refine Finset.sum_le_sum fun U₁ hU₁ ↦ ?_
        have hmem := (Finset.mem_filter.mp hU₁).2
        exact mul_le_mul_of_nonneg_left (hp2 U₁ hmem.1 hmem.2) MeasureTheory.measureReal_nonneg
    _ = ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = true} := by
        refine Finset.sum_congr rfl fun U₁ hU₁ ↦ (hsplit U₁ hU₁).symm

/-- Chain-rule upper bound for failure probability of sequential disjunction (`or`). -/
theorem measureReal_pi_seq_or_fail_le {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {R₁ R₂ : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (h1 : let _ := Classical.decEq ι; IsPiTraceLocal R₁)
    (h2 : let _ := Classical.decEq ι; IsPiTraceLocal R₂)
    (hm1 : ∀ U, Measurable (R₁ U)) (hm2 : ∀ U, Measurable (R₂ U))
    {U₀ : Finset ι} {K₁ : ℕ}
    (hcard1 : ∀ z, (R₁ U₀ z).2.card ≤ U₀.card + K₁)
    {q₁ q₂ : ℝ} (hq1 : (Measure.pi ν).real {z | (R₁ U₀ z).1 = false} ≤ q₁)
    (hq2 : ∀ U₁, U₀ ⊆ U₁ → U₁.card ≤ U₀.card + K₁ →
      (Measure.pi ν).real {z | (R₂ U₁ z).1 = false} ≤ q₂)
    (hq2_nn : 0 ≤ q₂) :
    (Measure.pi ν).real
        {z | (let res := R₁ U₀ z; if res.1 then (true, res.2) else R₂ res.2 z).1 = false} ≤
      q₁ * q₂ := by
  classical
  let μ := Measure.pi ν
  let R := fun U z ↦ let res := R₁ U z; if res.1 then (true, res.2) else R₂ res.2 z
  have hiff : ∀ z, (R U₀ z).1 = false ↔ (R₁ U₀ z).1 = false ∧ (R₂ (R₁ U₀ z).2 z).1 = false := by
    intro z; dsimp [R]; cases (R₁ U₀ z).1 <;> simp
  let candidates : Finset (Finset ι) := Finset.univ.filter fun U₁ ↦ U₀ ⊆ U₁ ∧ U₁.card ≤ U₀.card + K₁
  have hpart : {z | (R U₀ z).1 = false} =
      ⋃ U₁ ∈ candidates, {z | R₁ U₀ z = (false, U₁) ∧ (R₂ U₁ z).1 = false} := by
    ext z
    simp only [Set.mem_ofPred_eq, hiff, Set.mem_iUnion, exists_prop, candidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1f, h2f⟩
      exact ⟨(R₁ U₀ z).2, ⟨(h1 U₀ z).1, hcard1 z⟩, Prod.ext h1f rfl, h2f⟩
    · rintro ⟨U₁, _, hEq, h2f⟩
      rw [hEq]
      exact ⟨rfl, h2f⟩
  have hdisj : Set.PairwiseDisjoint (candidates : Set (Finset ι))
      fun U₁ ↦ {z | R₁ U₀ z = (false, U₁) ∧ (R₂ U₁ z).1 = false} := by
    intro U₁ _ U₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨hz1, _⟩ ⟨hz2, _⟩
    exact hne (congrArg Prod.snd (hz1.symm.trans hz2))
  have hm_piece : ∀ U₁, MeasurableSet {z | R₁ U₀ z = (false, U₁) ∧ (R₂ U₁ z).1 = false} := fun U₁ ↦
    ((hm1 U₀) (MeasurableSet.singleton (false, U₁))).inter
      ((measurable_fst.comp (hm2 U₁)) (MeasurableSet.singleton false))
  have hsum_eq : μ.real {z | (R U₀ z).1 = false} =
      ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (false, U₁) ∧ (R₂ U₁ z).1 = false} := by
    rw [hpart, measureReal_biUnion_finset hdisj (fun U₁ _ ↦ hm_piece U₁)]
  have hpart1 : {z | (R₁ U₀ z).1 = false} = ⋃ U₁ ∈ candidates, {z | R₁ U₀ z = (false, U₁)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, candidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h1f
      exact ⟨(R₁ U₀ z).2, ⟨(h1 U₀ z).1, hcard1 z⟩, Prod.ext h1f rfl⟩
    · rintro ⟨U₁, _, hEq⟩
      exact congrArg Prod.fst hEq
  have hdisj1 : Set.PairwiseDisjoint (candidates : Set (Finset ι))
      fun U₁ ↦ {z | R₁ U₀ z = (false, U₁)} := by
    intro U₁ _ U₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    exact hne (congrArg Prod.snd (hz1.symm.trans hz2))
  have hsum1 : μ.real {z | (R₁ U₀ z).1 = false} =
      ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (false, U₁)} := by
    rw [hpart1, measureReal_biUnion_finset hdisj1
      fun U₁ _ ↦ (hm1 U₀) (MeasurableSet.singleton (false, U₁))]
  have hsplit : ∀ U₁ ∈ candidates,
      μ.real {z | R₁ U₀ z = (false, U₁) ∧ (R₂ U₁ z).1 = false} =
        μ.real {z | R₁ U₀ z = (false, U₁)} * μ.real {z | (R₂ U₁ z).1 = false} := by
    intro U₁ _
    exact dependsOnlyOn_measureReal_and_of_disjoint ν
      (Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi2).2 (Finset.mem_sdiff.mp hi1).1)
      (isPiTraceLocal_depends_eq h1 U₀ U₁ false)
      (isPiTraceLocal_depends_outside_eq h2 U₁ false)
      ((hm1 U₀) (MeasurableSet.singleton (false, U₁)))
      ((measurable_fst.comp (hm2 U₁)) (MeasurableSet.singleton false))
  rw [hsum_eq]
  calc ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (false, U₁) ∧ (R₂ U₁ z).1 = false}
      = ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (false, U₁)} * μ.real {z | (R₂ U₁ z).1 = false} :=
        Finset.sum_congr rfl hsplit
    _ ≤ ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (false, U₁)} * q₂ := by
        refine Finset.sum_le_sum fun U₁ hU₁ ↦ ?_
        have hmem := (Finset.mem_filter.mp hU₁).2
        exact mul_le_mul_of_nonneg_left (hq2 U₁ hmem.1 hmem.2) MeasureTheory.measureReal_nonneg
    _ = (∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (false, U₁)}) * q₂ :=
        (Finset.sum_mul _ _ _).symm
    _ = μ.real {z | (R₁ U₀ z).1 = false} * q₂ := by rw [hsum1]
    _ ≤ q₁ * q₂ := mul_le_mul_of_nonneg_right hq1 hq2_nn

/-- Union-bound upper estimate for failure probability of sequential conjunction (`bind`). -/
theorem measureReal_pi_seq_bind_fail_le {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {R₁ R₂ : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (h1 : let _ := Classical.decEq ι; IsPiTraceLocal R₁)
    (h2 : let _ := Classical.decEq ι; IsPiTraceLocal R₂)
    (hm1 : ∀ U, Measurable (R₁ U)) (hm2 : ∀ U, Measurable (R₂ U))
    {U₀ : Finset ι} {K₁ : ℕ}
    (hcard1 : ∀ z, (R₁ U₀ z).2.card ≤ U₀.card + K₁)
    {q₁ q₂ : ℝ} (hq1 : (Measure.pi ν).real {z | (R₁ U₀ z).1 = false} ≤ q₁)
    (hq2 : ∀ U₁, U₀ ⊆ U₁ → U₁.card ≤ U₀.card + K₁ →
      (Measure.pi ν).real {z | (R₂ U₁ z).1 = false} ≤ q₂)
    (hq2_nn : 0 ≤ q₂) :
    (Measure.pi ν).real
        {z | (let res := R₁ U₀ z; if res.1 then R₂ res.2 z else (false, res.2)).1 = false} ≤
      q₁ + q₂ := by
  classical
  let μ := Measure.pi ν
  let R := fun U z ↦ let res := R₁ U z; if res.1 then R₂ res.2 z else (false, res.2)
  have hsub : {z | (R U₀ z).1 = false} ⊆
      {z | (R₁ U₀ z).1 = false} ∪
        {z | R₁ U₀ z = (true, (R₁ U₀ z).2) ∧ (R₂ (R₁ U₀ z).2 z).1 = false} := by
    intro z hz
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
    cases hres : (R₁ U₀ z).1 with
    | false => exact Or.inl rfl
    | true =>
      right
      refine ⟨Prod.ext hres rfl, ?_⟩
      dsimp [R] at hz
      rwa [hres] at hz
  let candidates : Finset (Finset ι) := Finset.univ.filter fun U₁ ↦ U₀ ⊆ U₁ ∧ U₁.card ≤ U₀.card + K₁
  have hpart : {z | R₁ U₀ z = (true, (R₁ U₀ z).2) ∧ (R₂ (R₁ U₀ z).2 z).1 = false} =
      ⋃ U₁ ∈ candidates, {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = false} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, candidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1t, h2f⟩
      exact ⟨(R₁ U₀ z).2, ⟨(h1 U₀ z).1, hcard1 z⟩, h1t, h2f⟩
    · rintro ⟨U₁, _, hEq, h2f⟩
      have hsnd : (R₁ U₀ z).2 = U₁ := congrArg Prod.snd hEq
      rw [hsnd]
      exact ⟨hEq, h2f⟩
  have hdisj : Set.PairwiseDisjoint (candidates : Set (Finset ι))
      fun U₁ ↦ {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = false} := by
    intro U₁ _ U₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨hz1, _⟩ ⟨hz2, _⟩
    exact hne (congrArg Prod.snd (hz1.symm.trans hz2))
  have hm_piece : ∀ U₁, MeasurableSet {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = false} := fun U₁ ↦
    ((hm1 U₀) (MeasurableSet.singleton (true, U₁))).inter
      ((measurable_fst.comp (hm2 U₁)) (MeasurableSet.singleton false))
  have hpart1 : {z | (R₁ U₀ z).1 = true} = ⋃ U₁ ∈ candidates, {z | R₁ U₀ z = (true, U₁)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, candidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h1t
      exact ⟨(R₁ U₀ z).2, ⟨(h1 U₀ z).1, hcard1 z⟩, Prod.ext h1t rfl⟩
    · rintro ⟨U₁, _, hEq⟩
      exact congrArg Prod.fst hEq
  have hdisj1 : Set.PairwiseDisjoint (candidates : Set (Finset ι))
      fun U₁ ↦ {z | R₁ U₀ z = (true, U₁)} := by
    intro U₁ _ U₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    exact hne (congrArg Prod.snd (hz1.symm.trans hz2))
  have hsum1 : μ.real {z | (R₁ U₀ z).1 = true} =
      ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁)} := by
    rw [hpart1, measureReal_biUnion_finset hdisj1
      fun U₁ _ ↦ (hm1 U₀) (MeasurableSet.singleton (true, U₁))]
  have hsplit : ∀ U₁ ∈ candidates,
      μ.real {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = false} =
        μ.real {z | R₁ U₀ z = (true, U₁)} * μ.real {z | (R₂ U₁ z).1 = false} := by
    intro U₁ _
    exact dependsOnlyOn_measureReal_and_of_disjoint ν
      (Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi2).2 (Finset.mem_sdiff.mp hi1).1)
      (isPiTraceLocal_depends_eq h1 U₀ U₁ true)
      (isPiTraceLocal_depends_outside_eq h2 U₁ false)
      ((hm1 U₀) (MeasurableSet.singleton (true, U₁)))
      ((measurable_fst.comp (hm2 U₁)) (MeasurableSet.singleton false))
  have hsec : μ.real {z | R₁ U₀ z = (true, (R₁ U₀ z).2) ∧ (R₂ (R₁ U₀ z).2 z).1 = false} ≤ q₂ := by
    rw [hpart, measureReal_biUnion_finset hdisj (fun U₁ _ ↦ hm_piece U₁)]
    calc ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁) ∧ (R₂ U₁ z).1 = false}
        = ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁)} * μ.real {z | (R₂ U₁ z).1 = false} :=
          Finset.sum_congr rfl hsplit
      _ ≤ ∑ U₁ ∈ candidates, μ.real {z | R₁ U₀ z = (true, U₁)} * q₂ := by
          refine Finset.sum_le_sum fun U₁ hU₁ ↦ ?_
          have hmem := (Finset.mem_filter.mp hU₁).2
          exact mul_le_mul_of_nonneg_left (hq2 U₁ hmem.1 hmem.2) MeasureTheory.measureReal_nonneg
      _ = μ.real {z | (R₁ U₀ z).1 = true} * q₂ := by rw [← Finset.sum_mul, hsum1]
      _ ≤ 1 * q₂ := mul_le_mul_of_nonneg_right MeasureTheory.measureReal_le_one hq2_nn
      _ = q₂ := one_mul q₂
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add hq1 hsec)

/-- Trace-local branching step: checks `p ∉ U`, inserts `p` into `U`, tests `good (z p)`, and
continues with `R_next (tag (z p))`. -/
def traceBranch {ι γ : Type*} [DecidableEq ι] {β : ι → Type*}
    (p : ι) (good : β p → Bool) (tag : β p → γ)
    (R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι)
    (U : Finset ι) (z : ∀ i, β i) : Bool × Finset ι :=
  if p ∈ U then (false, U)
  else
    let U₁ := insert p U
    if good (z p) then R_next (tag (z p)) U₁ z else (false, U₁)

/-- `traceBranch` preserves trace-locality when every branch continuation is trace-local. -/
theorem isPiTraceLocal_traceBranch {ι γ : Type*} [DecidableEq ι] {β : ι → Type*}
    (p : ι) (good : β p → Bool) (tag : β p → γ)
    {R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hnext : ∀ g, IsPiTraceLocal (R_next g)) :
    IsPiTraceLocal (traceBranch p good tag R_next) := by
  intro U z
  dsimp only [traceBranch]
  by_cases hpU : p ∈ U
  · simp only [hpU, ↓reduceIte]
    exact ⟨Finset.Subset.rfl, fun _ _ ↦ trivial⟩
  · simp only [hpU, ↓reduceIte]
    have hUsub : U ⊆ insert p U := Finset.subset_insert p U
    by_cases hgd : good (z p) = true
    · simp only [hgd, ↓reduceIte]
      obtain ⟨hsub, hloc⟩ := hnext (tag (z p)) (insert p U) z
      refine ⟨hUsub.trans hsub, fun z' hagree ↦ ?_⟩
      have hp_mem : p ∈ (R_next (tag (z p)) (insert p U) z).2 \ U :=
        Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_self p U), hpU⟩
      have hzp : z p = z' p := hagree p hp_mem
      have hagree' : ∀ i ∈ (R_next (tag (z p)) (insert p U) z).2 \ insert p U, z i = z' i :=
        fun i hi ↦ hagree i <| by
          rw [Finset.mem_sdiff] at hi ⊢
          exact ⟨hi.1, fun hiU ↦ hi.2 (hUsub hiU)⟩
      change (if good (z' p) = true then R_next (tag (z' p)) (insert p U) z'
          else (false, insert p U)) =
        R_next (tag (z p)) (insert p U) z
      rw [← hzp]
      simp only [hgd, ↓reduceIte]
      exact hloc z' hagree'
    · simp only [hgd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hUsub, fun z' hagree ↦ ?_⟩
      have hp_mem : p ∈ insert p U \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self p U, hpU⟩
      have hzp : z p = z' p := hagree p hp_mem
      change (if good (z' p) = true then R_next (tag (z' p)) (insert p U) z'
          else (false, insert p U)) = (false, insert p U)
      rw [← hzp, ite_eq_right_iff]
      intro htr; exact absurd htr hgd

/-- Measurability of `traceBranch` for finite tag type `γ`. -/
theorem measurable_traceBranch {ι γ : Type*} [DecidableEq ι] [Finite γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (p : ι) (good : β p → Bool) (tag : β p → γ)
    {R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hmg : Measurable good) (hmt : Measurable tag) (hmr : ∀ g U, Measurable (R_next g U))
    (U : Finset ι) : Measurable (traceBranch p good tag R_next U) := by
  by_cases hpU : p ∈ U
  · have hEq : traceBranch p good tag R_next U = fun _ ↦ (false, U) :=
      funext fun z ↦ by simp [traceBranch, hpU]
    rw [hEq]; exact measurable_const
  · have hm_zp : Measurable (fun z : ∀ i, β i ↦ z p) := measurable_pi_apply p
    have hm_good : Measurable (fun z : ∀ i, β i ↦ good (z p)) := hmg.comp hm_zp
    have hm_tag : Measurable (fun z : ∀ i, β i ↦ tag (z p)) := hmt.comp hm_zp
    have hm_branch : Measurable (fun z : ∀ i, β i ↦ R_next (tag (z p)) (insert p U) z) := by
      have := Fintype.ofFinite γ
      have hm_set : ∀ (a : γ), MeasurableSet {z : ∀ i, β i | tag (z p) = a} := fun a ↦
        hm_tag (MeasurableSet.singleton a)
      intro s hs
      have hpre : (fun z : ∀ i, β i ↦ R_next (tag (z p)) (insert p U) z) ⁻¹' s =
          ⋃ g : γ, {z | tag (z p) = g} ∩ (R_next g (insert p U)) ⁻¹' s := by
        ext z
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun hz ↦ ⟨tag (z p), rfl, hz⟩, fun ⟨g, hg, hz⟩ ↦ by rwa [hg]⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun g ↦ (hm_set g).inter ((hmr g (insert p U)) hs)
    have hEq : traceBranch p good tag R_next U = fun z ↦
        if good (z p) then R_next (tag (z p)) (insert p U) z else (false, insert p U) :=
      funext fun z ↦ by simp [traceBranch, hpU]
    rw [hEq]
    exact Measurable.ite (hm_good (MeasurableSet.singleton true)) hm_branch measurable_const

/-- Probability lower bound for `traceBranch` over a finite set of allowed tags `G`. -/
theorem measureReal_pi_traceBranch_ge {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    (p : ι) (good : β p → Bool) (tag : β p → γ)
    {R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hnext : ∀ g, IsPiTraceLocal (R_next g))
    (hmg : Measurable good) (hmt : Measurable tag) (hmr : ∀ g U, Measurable (R_next g U))
    {U : Finset ι} (hpU : p ∉ U) (G : Finset γ) {q₁ q₂ : ℝ}
    (hq1 : q₁ ≤ ∑ g ∈ G, (ν p).real {v | good v = true ∧ tag v = g})
    (hq2 : ∀ g ∈ G, q₂ ≤ (Measure.pi ν).real {z | (R_next g (insert p U) z).1 = true})
    (hq2_nn : 0 ≤ q₂) :
    q₁ * q₂ ≤ (Measure.pi ν).real {z | (traceBranch p good tag R_next U z).1 = true} := by
  let μ := Measure.pi ν
  let U₁ := insert p U
  have hpart_le :
      (⋃ g ∈ G, {z | good (z p) = true ∧ tag (z p) = g ∧ (R_next g U₁ z).1 = true}) ⊆
        {z | (traceBranch p good tag R_next U z).1 = true} := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with ⟨g, _, hgd, htg, hr⟩
    dsimp [traceBranch]
    simp only [hpU, ↓reduceIte, hgd, htg, U₁] at hr ⊢
    exact hr
  have hdisj : Set.PairwiseDisjoint (G : Set γ)
      fun g ↦ {z | good (z p) = true ∧ tag (z p) = g ∧ (R_next g U₁ z).1 = true} := by
    intro g₁ _ g₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨_, hg1, _⟩ ⟨_, hg2, _⟩
    exact hne (hg1.symm.trans hg2)
  have hm_piece : ∀ g : γ,
      MeasurableSet {z : ∀ i, β i | good (z p) = true ∧ tag (z p) = g ∧ (R_next g U₁ z).1 = true} :=
    fun g ↦ by
      let f1 : (∀ i, β i) → Bool := fun z ↦ good (z p)
      let f2 : (∀ i, β i) → γ := fun z ↦ tag (z p)
      let f3 : (∀ i, β i) → Bool := fun z ↦ (R_next g U₁ z).1
      have hm1 : Measurable f1 := hmg.comp (measurable_pi_apply p)
      have hm2 : Measurable f2 := hmt.comp (measurable_pi_apply p)
      have hm3 : Measurable f3 := measurable_fst.comp (hmr g U₁)
      have hset : {z : ∀ i, β i | good (z p) = true ∧ tag (z p) = g ∧ (R_next g U₁ z).1 = true} =
          (f1 ⁻¹' {true} ∩ f2 ⁻¹' {g}) ∩ f3 ⁻¹' {true} := by
        ext z; simp [f1, f2, f3, and_assoc]
      rw [hset]
      exact ((hm1 (MeasurableSet.singleton true)).inter (hm2 (MeasurableSet.singleton g))).inter
        (hm3 (MeasurableSet.singleton true))
  have hmono := measureReal_mono (μ := μ) hpart_le
  rw [measureReal_biUnion_finset hdisj (fun g _ ↦ hm_piece g)] at hmono
  have hsplit : ∀ g ∈ G,
      μ.real {z | good (z p) = true ∧ tag (z p) = g ∧ (R_next g U₁ z).1 = true} =
        (ν p).real {v | good v = true ∧ tag v = g} * μ.real {z | (R_next g U₁ z).1 = true} := by
    intro g _
    have hP_dep : DependsOnlyOn ({p} : Finset ι) (fun z ↦ good (z p) = true ∧ tag (z p) = g) := by
      intro z z' hagree
      have hzp := hagree p (Finset.mem_singleton_self p)
      change (good (z p) = true ∧ tag (z p) = g) = (good (z' p) = true ∧ tag (z' p) = g)
      rw [hzp]
    have hQ_dep : DependsOnlyOn (Finset.univ \ U₁) (fun z ↦ (R_next g U₁ z).1 = true) :=
      isPiTraceLocal_depends_outside_eq (hnext g) U₁ true
    have hST : Disjoint ({p} : Finset ι) (Finset.univ \ U₁) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi2).2 ((Finset.mem_singleton.mp hi1) ▸ Finset.mem_insert_self p U)
    have hP_meas : MeasurableSet {z : ∀ i, β i | good (z p) = true ∧ tag (z p) = g} :=
      ((hmg.comp (measurable_pi_apply p)) (MeasurableSet.singleton true)).inter
        ((hmt.comp (measurable_pi_apply p)) (MeasurableSet.singleton g))
    have hQ_meas : MeasurableSet {z : ∀ i, β i | (R_next g U₁ z).1 = true} :=
      (measurable_fst.comp (hmr g U₁)) (MeasurableSet.singleton true)
    have hfac := dependsOnlyOn_measureReal_and_of_disjoint ν hST hP_dep hQ_dep hP_meas hQ_meas
    have hpre_p : {z : ∀ i, β i | good (z p) = true ∧ tag (z p) = g} =
        (fun z : ∀ i, β i ↦ z p) ⁻¹' {v | good v = true ∧ tag v = g} := rfl
    have hνp : μ.real {z : ∀ i, β i | good (z p) = true ∧ tag (z p) = g} =
        (ν p).real {v | good v = true ∧ tag v = g} := by
      rw [hpre_p]
      have mp := measurePreserving_eval ν p
      have hm_v : MeasurableSet {v : β p | good v = true ∧ tag v = g} :=
        (hmg (MeasurableSet.singleton true)).inter (hmt (MeasurableSet.singleton g))
      exact mp.measureReal_preimage hm_v.nullMeasurableSet
    have hset_eq : {z : ∀ i, β i | (good (z p) = true ∧ tag (z p) = g) ∧ (R_next g U₁ z).1 = true} =
        {z | good (z p) = true ∧ tag (z p) = g ∧ (R_next g U₁ z).1 = true} := by
      ext z; simp [and_assoc]
    rw [← hset_eq, hfac, hνp]
  refine le_trans ?_ hmono
  calc q₁ * q₂
      ≤ (∑ g ∈ G, (ν p).real {v | good v = true ∧ tag v = g}) * q₂ :=
        mul_le_mul_of_nonneg_right hq1 hq2_nn
    _ = ∑ g ∈ G, (ν p).real {v | good v = true ∧ tag v = g} * q₂ := Finset.sum_mul _ _ _
    _ ≤ ∑ g ∈ G, (ν p).real {v | good v = true ∧ tag v = g} *
          μ.real {z | (R_next g U₁ z).1 = true} := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        exact mul_le_mul_of_nonneg_left (hq2 g hg) MeasureTheory.measureReal_nonneg
    _ = ∑ g ∈ G, μ.real {z | good (z p) = true ∧ tag (z p) = g ∧ (R_next g U₁ z).1 = true} := by
        refine Finset.sum_congr rfl fun g hg ↦ (hsplit g hg).symm

/-- Finite-type case dispatch measurability helper for `Finset ι`-indexed continuations. -/
private lemma measurable_compose_finset {ι : Type*} [Finite ι]
    {α : Type*} [MeasurableSpace α] {γ : Type*} [MeasurableSpace γ]
    (R₁ : α → Bool × Finset ι) (R₂ : Finset ι → α → γ)
    (hm1 : Measurable R₁) (hm2 : ∀ U, Measurable (R₂ U)) :
    Measurable (fun x ↦ R₂ (R₁ x).2 x) := by
  have := Fintype.ofFinite ι
  classical
  intro s hs
  have hpre : (fun x ↦ R₂ (R₁ x).2 x) ⁻¹' s =
      ⋃ U : Finset ι, {x | (R₁ x).2 = U} ∩ (R₂ U) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨(R₁ x).2, rfl, hx⟩, fun ⟨U, hU, hx⟩ ↦ by rwa [hU]⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun U ↦
    ((measurable_snd.comp hm1) (MeasurableSet.singleton U)).inter ((hm2 U) hs)

/-- Sequential conjunction (`Fin m`) of trace-local readers. -/
def traceSeq {ι : Type*} {β : ι → Type*} :
    ∀ m : ℕ, (Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) →
      Finset ι → (∀ i, β i) → Bool × Finset ι
  | 0, _ => fun U _ ↦ (true, U)
  | _ + 1, R => fun U z ↦
      let res := R 0 U z
      if res.1 then traceSeq _ (fun c ↦ R c.succ) res.2 z else (false, res.2)

/-- Sequential disjunction (`Fin m`) of trace-local readers. -/
def traceOr {ι : Type*} {β : ι → Type*} :
    ∀ m : ℕ, (Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) →
      Finset ι → (∀ i, β i) → Bool × Finset ι
  | 0, _ => fun U _ ↦ (false, U)
  | _ + 1, R => fun U z ↦
      let res := R 0 U z
      if res.1 then (true, res.2) else traceOr _ (fun c ↦ R c.succ) res.2 z

lemma isPiTraceLocal_traceSeq {ι : Type*} [DecidableEq ι] {β : ι → Type*} :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ c, IsPiTraceLocal (R c)) → IsPiTraceLocal (traceSeq m R)
  | 0, _, _ => fun _ _ ↦ ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  | m + 1, R, hR =>
    isPiTraceLocal_bind (hR 0) (isPiTraceLocal_traceSeq m (fun c ↦ R c.succ) fun c ↦ hR c.succ)

lemma isPiTraceLocal_traceOr {ι : Type*} [DecidableEq ι] {β : ι → Type*} :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ c, IsPiTraceLocal (R c)) → IsPiTraceLocal (traceOr m R)
  | 0, _, _ => fun _ _ ↦ ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  | m + 1, R, hR =>
    isPiTraceLocal_or (hR 0) (isPiTraceLocal_traceOr m (fun c ↦ R c.succ) fun c ↦ hR c.succ)

lemma measurable_traceSeq {ι : Type*} [Finite ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)] :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ c U, Measurable (R c U)) → ∀ U, Measurable (traceSeq m R U)
  | 0, _, _, _ => measurable_const
  | m + 1, R, hmR, U => by
    dsimp [traceSeq]
    exact Measurable.ite ((measurable_fst.comp (hmR 0 U)) (MeasurableSet.singleton true))
      (measurable_compose_finset (R 0 U) (fun U' ↦ traceSeq m (fun c ↦ R c.succ) U')
        (hmR 0 U) (measurable_traceSeq m (fun c ↦ R c.succ) fun c ↦ hmR c.succ))
      (measurable_const.prodMk (measurable_snd.comp (hmR 0 U)))

lemma measurable_traceOr {ι : Type*} [Finite ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)] :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ c U, Measurable (R c U)) → ∀ U, Measurable (traceOr m R U)
  | 0, _, _, _ => measurable_const
  | m + 1, R, hmR, U => by
    dsimp [traceOr]
    exact Measurable.ite ((measurable_fst.comp (hmR 0 U)) (MeasurableSet.singleton true))
      (measurable_const.prodMk (measurable_snd.comp (hmR 0 U)))
      (measurable_compose_finset (R 0 U) (fun U' ↦ traceOr m (fun c ↦ R c.succ) U')
        (hmR 0 U) (measurable_traceOr m (fun c ↦ R c.succ) fun c ↦ hmR c.succ))

/-- Cardinality growth bound for `traceSeq`. -/
lemma card_traceSeq_le {ι : Type*} {β : ι → Type*} :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) (K : Fin m → ℕ),
      (∀ c U z, (R c U z).2.card ≤ U.card + K c) →
      ∀ U z, (traceSeq m R U z).2.card ≤ U.card + ∑ c : Fin m, K c
  | 0, _, _, _, U, _ => by simp [traceSeq]
  | m + 1, R, K, hK, U, z => by
    dsimp [traceSeq]
    split_ifs with h1
    · have ih := card_traceSeq_le m (fun c ↦ R c.succ) (fun c ↦ K c.succ)
        (fun c ↦ hK c.succ) (R 0 U z).2 z
      have h0 := hK 0 U z
      rw [Fin.sum_univ_succ]
      omega
    · change (R 0 U z).2.card ≤ U.card + ∑ c : Fin (m + 1), K c
      have h0 := hK 0 U z
      rw [Fin.sum_univ_succ]
      omega

/-- Cardinality growth bound for `traceOr`. -/
lemma card_traceOr_le {ι : Type*} {β : ι → Type*} :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) (K : Fin m → ℕ),
      (∀ c U z, (R c U z).2.card ≤ U.card + K c) →
      ∀ U z, (traceOr m R U z).2.card ≤ U.card + ∑ c : Fin m, K c
  | 0, _, _, _, U, _ => by simp [traceOr]
  | m + 1, R, K, hK, U, z => by
    dsimp [traceOr]
    split_ifs with h1
    · change (R 0 U z).2.card ≤ U.card + ∑ c : Fin (m + 1), K c
      have h0 := hK 0 U z
      rw [Fin.sum_univ_succ]
      omega
    · have ih := card_traceOr_le m (fun c ↦ R c.succ) (fun c ↦ K c.succ)
        (fun c ↦ hK c.succ) (R 0 U z).2 z
      have h0 := hK 0 U z
      rw [Fin.sum_univ_succ]
      omega

private lemma sum_fin_shift {m : ℕ} (K : Fin (m + 1) → ℕ) (c : Fin m) :
    ∑ j : Fin c.succ.val, K ⟨j.val, by omega⟩ =
      K 0 + ∑ j : Fin c.val, K (⟨j.val, by omega⟩ : Fin m).succ := by
  have h1 := Fin.sum_univ_succ (fun j : Fin (c.val + 1) ↦ K ⟨j.val, by omega⟩)
  refine h1.trans ?_
  congr 1

/-- Product lower bound on the success probability of `traceSeq`. -/
theorem measureReal_pi_traceSeq_ge {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) (K : Fin m → ℕ)
      (p : Fin m → ℝ),
      (let _ := Classical.decEq ι; ∀ c, IsPiTraceLocal (R c)) →
      (∀ c U, Measurable (R c U)) →
      (∀ c U z, (R c U z).2.card ≤ U.card + K c) →
      (∀ c, 0 ≤ p c) →
      ∀ (U₀ : Finset ι) (B : ℕ),
      (∀ (c : Fin m) (U : Finset ι), U₀ ⊆ U → U.card ≤ B + ∑ j : Fin c.val, K ⟨j.val, by omega⟩ →
        p c ≤ (Measure.pi ν).real {z | (R c U z).1 = true}) →
      U₀.card ≤ B →
      ∏ c : Fin m, p c ≤ (Measure.pi ν).real {z | (traceSeq m R U₀ z).1 = true}
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [traceSeq, probReal_univ]
  | m + 1, R, K, p, hloc, hmeas, hcard, hp_nn, U₀, B, hp_bd, hU₀B => by
    let _ := Classical.decEq ι
    have ih := fun U₁ (hUsub : U₀ ⊆ U₁) (hUcard : U₁.card ≤ U₀.card + K 0) ↦
      measureReal_pi_traceSeq_ge ν m (fun c ↦ R c.succ) (fun c ↦ K c.succ) (fun c ↦ p c.succ)
        (fun c ↦ hloc c.succ) (fun c ↦ hmeas c.succ) (fun c ↦ hcard c.succ) (fun c ↦ hp_nn c.succ)
        U₁ (B + K 0) (fun c U hU1 hUc ↦ by
          refine hp_bd c.succ U (hUsub.trans hU1) ?_
          have hsum := sum_fin_shift K c
          omega) (by omega)
    have h0 : p 0 ≤ (Measure.pi ν).real {z | (R 0 U₀ z).1 = true} :=
      hp_bd 0 U₀ Finset.Subset.rfl (Nat.le_trans hU₀B (Nat.le_add_right _ _))
    have hprod_nn : 0 ≤ ∏ c : Fin m, p c.succ := Finset.prod_nonneg fun c _ ↦ hp_nn c.succ
    rw [Fin.prod_univ_succ]
    exact measureReal_pi_seq_bind_ge ν (hloc 0)
      (isPiTraceLocal_traceSeq m (fun c ↦ R c.succ) fun c ↦ hloc c.succ)
      (hmeas 0) (measurable_traceSeq m (fun c ↦ R c.succ) fun c ↦ hmeas c.succ)
      (hcard 0 U₀) h0 ih hprod_nn

/-- Failure probability bound `∑ p_fail` for `traceSeq`. -/
theorem measureReal_pi_traceSeq_fail_le {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) (K : Fin m → ℕ)
      (q : Fin m → ℝ),
      (let _ := Classical.decEq ι; ∀ c, IsPiTraceLocal (R c)) →
      (∀ c U, Measurable (R c U)) →
      (∀ c U z, (R c U z).2.card ≤ U.card + K c) →
      (∀ c, 0 ≤ q c) →
      ∀ (U₀ : Finset ι) (B : ℕ),
      (∀ (c : Fin m) (U : Finset ι), U₀ ⊆ U → U.card ≤ B + ∑ j : Fin c.val, K ⟨j.val, by omega⟩ →
        (Measure.pi ν).real {z | (R c U z).1 = false} ≤ q c) →
      U₀.card ≤ B →
      (Measure.pi ν).real {z | (traceSeq m R U₀ z).1 = false} ≤ ∑ c : Fin m, q c
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [traceSeq]
  | m + 1, R, K, q, hloc, hmeas, hcard, hq_nn, U₀, B, hq_bd, hU₀B => by
    let _ := Classical.decEq ι
    have ih := fun U₁ (hUsub : U₀ ⊆ U₁) (hUcard : U₁.card ≤ U₀.card + K 0) ↦
      measureReal_pi_traceSeq_fail_le ν m (fun c ↦ R c.succ) (fun c ↦ K c.succ) (fun c ↦ q c.succ)
        (fun c ↦ hloc c.succ) (fun c ↦ hmeas c.succ) (fun c ↦ hcard c.succ) (fun c ↦ hq_nn c.succ)
        U₁ (B + K 0) (fun c U hU1 hUc ↦ by
          refine hq_bd c.succ U (hUsub.trans hU1) ?_
          have hsum := sum_fin_shift K c
          omega) (by omega)
    have h0 : (Measure.pi ν).real {z | (R 0 U₀ z).1 = false} ≤ q 0 :=
      hq_bd 0 U₀ Finset.Subset.rfl (Nat.le_trans hU₀B (Nat.le_add_right _ _))
    have hsum_nn : 0 ≤ ∑ c : Fin m, q c.succ := Finset.sum_nonneg fun c _ ↦ hq_nn c.succ
    rw [Fin.sum_univ_succ]
    exact measureReal_pi_seq_bind_fail_le ν (hloc 0)
      (isPiTraceLocal_traceSeq m (fun c ↦ R c.succ) fun c ↦ hloc c.succ)
      (hmeas 0) (measurable_traceSeq m (fun c ↦ R c.succ) fun c ↦ hmeas c.succ)
      (hcard 0 U₀) h0 ih hsum_nn

/-- Failure probability bound `∏ q_fail` for `traceOr`. -/
theorem measureReal_pi_traceOr_fail_le {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) (K : Fin m → ℕ)
      (q : Fin m → ℝ),
      (let _ := Classical.decEq ι; ∀ c, IsPiTraceLocal (R c)) →
      (∀ c U, Measurable (R c U)) →
      (∀ c U z, (R c U z).2.card ≤ U.card + K c) →
      (∀ c, 0 ≤ q c) →
      ∀ (U₀ : Finset ι) (B : ℕ),
      (∀ (c : Fin m) (U : Finset ι), U₀ ⊆ U → U.card ≤ B + ∑ j : Fin c.val, K ⟨j.val, by omega⟩ →
        (Measure.pi ν).real {z | (R c U z).1 = false} ≤ q c) →
      U₀.card ≤ B →
      (Measure.pi ν).real {z | (traceOr m R U₀ z).1 = false} ≤ ∏ c : Fin m, q c
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [traceOr, probReal_univ]
  | m + 1, R, K, q, hloc, hmeas, hcard, hq_nn, U₀, B, hq_bd, hU₀B => by
    let _ := Classical.decEq ι
    have ih := fun U₁ (hUsub : U₀ ⊆ U₁) (hUcard : U₁.card ≤ U₀.card + K 0) ↦
      measureReal_pi_traceOr_fail_le ν m (fun c ↦ R c.succ) (fun c ↦ K c.succ) (fun c ↦ q c.succ)
        (fun c ↦ hloc c.succ) (fun c ↦ hmeas c.succ) (fun c ↦ hcard c.succ) (fun c ↦ hq_nn c.succ)
        U₁ (B + K 0) (fun c U hU1 hUc ↦ by
          refine hq_bd c.succ U (hUsub.trans hU1) ?_
          have hsum := sum_fin_shift K c
          omega) (by omega)
    have h0 : (Measure.pi ν).real {z | (R 0 U₀ z).1 = false} ≤ q 0 :=
      hq_bd 0 U₀ Finset.Subset.rfl (Nat.le_trans hU₀B (Nat.le_add_right _ _))
    have hprod_nn : 0 ≤ ∏ c : Fin m, q c.succ := Finset.prod_nonneg fun c _ ↦ hq_nn c.succ
    rw [Fin.prod_univ_succ]
    exact measureReal_pi_seq_or_fail_le ν (hloc 0)
      (isPiTraceLocal_traceOr m (fun c ↦ R c.succ) fun c ↦ hloc c.succ)
      (hmeas 0) (measurable_traceOr m (fun c ↦ R c.succ) fun c ↦ hmeas c.succ)
      (hcard 0 U₀) h0 ih hprod_nn

end ProductSequentialProbing

end Papers.arxiv_2608_25743
