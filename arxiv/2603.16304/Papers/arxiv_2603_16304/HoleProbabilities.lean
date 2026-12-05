module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16304.GamblersRuin

/-!
# Hole Probabilities: Recurrence Relations and Uniformity

Formalizes Section 4.1 of Beck-Tiefenbach & Kaiser (`arXiv:2603.16304`),
proved under standard Lean axioms:

1. **Hole probabilities (`holeProb`)**: the probability `h_n^j(i)` that stabilizing
   `𝟙_{C_n} + δ_i` produces a single vacant site at `j`, together with measurability, translation
   invariance from arbitrary intervals `[[a, b]]` to `C_n`, identification with `subsegmentOutcome`,
   the sum identity `∑ j ∈ Icc 1 n, holeProb n j i = sgrBoth n i`, and the base value
   `holeProb 1 1 1 = 1 / 3`.
2. **Hole recurrence relations (`lemma_hole_recurrence_bulk`, `lemma_hole_recurrence_boundary`)**:
   sub-segment stabilization on `{1, ..., n - 1}` together with the absorbing-hole property yields
   the bulk recurrence for `i < n`, and conditioning on the first toppling at `n` yields the
   boundary recurrence for `i = n`.
3. **Uniformity of the hole (`prop_hole_uniformity`)**: strong induction on `n` using a telescoping
   sum and scalar uniqueness at the boundary proves that `holeProb n j i` is independent of `j` and
   equals `sgrBoth n i / n = 2i(n - i + 1) / (n(n + 1)(n + 2))`.

## Main declarations

* `holeProb`, `holeProb_def`, `holeProb_eq_of_mem`, `holeProb_of_gt_j`, `holeProb_nonneg`:
  hole probability `h_n^j(i)` and basic API.
* `measurableSet_holeEvent`, `stackMeasure_real_hole_eq_holeProb`,
  `stackMeasure_real_subsegmentOutcome_eq_holeProb`, `sum_holeProb_eq_sgrBoth`, `holeProb_one`:
  measurability, translation invariance, sub-segment characterization, and base case.
* `lemma_hole_recurrence_bulk`, `lemma_hole_recurrence_boundary_lt`,
  `lemma_hole_recurrence_boundary_eq`, `lemma_hole_recurrence_boundary`:
  bulk and boundary recurrence relations for `holeProb`.
* `prop_hole_uniformity_formula`, `prop_hole_uniformity_div`, `prop_hole_uniformity`:
  uniformity and exact closed-form formula for `holeProb n j i`.

## Source correspondence

* `paper.tex`:
  * Section 4.1, Definition (Hole Probability): `holeProb`.
  * Section 4.1, Lemma 4.1: `lemma_hole_recurrence_bulk`,
    `lemma_hole_recurrence_boundary_lt`, `lemma_hole_recurrence_boundary_eq`,
    `lemma_hole_recurrence_boundary`.
  * Section 4.1, Proposition 4.1: `prop_hole_uniformity_formula`,
    `prop_hole_uniformity_div`, `prop_hole_uniformity`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_16304

/-! ### 1. Hole Probabilities, Measurability, and Translation Invariance -/

section HoleProbabilityBasics

/-- Probability `h_n^j(i)` that stabilizing `𝟙_{C_n} + δ_i` on `C_n = [[1, n]]` results in a
single vacant site located at `j`, extended by `0` outside `1 ≤ i ≤ n` and `1 ≤ j ≤ n`. -/
noncomputable def holeProb (n j i : ℕ) : ℝ :=
  if 1 ≤ n ∧ 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (i : ℤ)) ω =
        fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)}
  else
    0

/-- Definitional expansion of `holeProb`. -/
theorem holeProb_def (n j i : ℕ) :
    holeProb n j i =
      if 1 ≤ n ∧ 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then
        (stackMeasure 1 (n : ℤ)).real
          {ω | stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (i : ℤ)) ω =
            fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)}
      else
        0 := by rfl

/-- Measure-theoretic evaluation of `holeProb n j i` when `1 ≤ n`, `1 ≤ i ≤ n`, and `1 ≤ j ≤ n`. -/
theorem holeProb_eq_of_mem {n j i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    holeProb n j i =
      (stackMeasure 1 (n : ℤ)).real
        {ω | stabilizeConfig 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (i : ℤ)) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} := by
  rw [holeProb_def]
  have hcond : 1 ≤ n ∧ 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n := ⟨hn, hi1, hin, hj1, hjn⟩
  simp [hcond]

/-- Outside the upper boundary (`j > n`), `holeProb n j i = 0`. -/
theorem holeProb_of_gt_j {n j i : ℕ} (hj : n < j) : holeProb n j i = 0 := by
  rw [holeProb_def]
  split_ifs with h
  · omega
  · rfl

/-- Hole probabilities are nonnegative. -/
theorem holeProb_nonneg (n j i : ℕ) : 0 ≤ holeProb n j i := by
  rw [holeProb_def]
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

/-- Measurability of the single-vacancy stabilization event on `[[a, b]]`. -/
theorem measurableSet_holeEvent (a b i j : ℤ) :
    MeasurableSet
      {ω : StackSpace a b |
        stabilizeConfig a b (fullConfig a b + deltaConfig a b i) ω =
          fullConfig a b - deltaConfig a b j} :=
  (measurable_stabilizeConfig a b _) (MeasurableSet.singleton _)

private theorem full_add_delta_comp_shiftSite_symm' (a b i : ℤ) :
    (fullConfig 1 (b - a + 1) + deltaConfig 1 (b - a + 1) (i - a + 1)) ∘
        (shiftSite a b).symm =
      fullConfig a b + deltaConfig a b i := by
  funext v
  simp only [Function.comp_apply, Pi.add_apply, fullConfig_apply]
  have hdelta := deltaConfig_comp_shiftSite a b i ((shiftSite a b).symm v)
  rw [(shiftSite a b).apply_symm_apply v] at hdelta
  rw [hdelta]

private theorem comp_shiftSite_symm_eq_vacant_iff (a b j : ℤ) (η : Config 1 (b - a + 1)) :
    η ∘ (shiftSite a b).symm = fullConfig a b - deltaConfig a b j ↔
      η = fullConfig 1 (b - a + 1) - deltaConfig 1 (b - a + 1) (j - a + 1) := by
  constructor
  · intro h
    funext k
    have hk := congrFun h (shiftSite a b k)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.sub_apply, fullConfig_apply,
      deltaConfig_comp_shiftSite] at hk ⊢
    exact hk
  · rintro rfl
    funext v
    simp only [Function.comp_apply, Pi.sub_apply, fullConfig_apply]
    have hdelta := deltaConfig_comp_shiftSite a b j ((shiftSite a b).symm v)
    rw [(shiftSite a b).apply_symm_apply v] at hdelta
    rw [hdelta]

private theorem hole_event_cast {m₁ m₂ i₁ i₂ j₁ j₂ : ℤ}
    (hm : m₁ = m₂) (hi : i₁ = i₂) (hj : j₁ = j₂) :
    (stackMeasure 1 m₁).real
      {ω | stabilizeConfig 1 m₁ (fullConfig 1 m₁ + deltaConfig 1 m₁ i₁) ω =
        fullConfig 1 m₁ - deltaConfig 1 m₁ j₁} =
    (stackMeasure 1 m₂).real
      {ω | stabilizeConfig 1 m₂ (fullConfig 1 m₂ + deltaConfig 1 m₂ i₂) ω =
        fullConfig 1 m₂ - deltaConfig 1 m₂ j₂} := by
  subst hm; subst hi; subst hj; rfl

/-- Translation invariance for the hole probability on an arbitrary interval `[[a, b]]`. -/
theorem stackMeasure_real_hole_eq_holeProb {a b : ℤ} (hab : a ≤ b)
    (i j : IntervalSite a b) :
    (stackMeasure a b).real
      {ω | stabilizeConfig a b (fullConfig a b + deltaConfig a b i.1) ω =
        fullConfig a b - deltaConfig a b j.1} =
      holeProb (b - a + 1).toNat (j.1 - a + 1).toNat (i.1 - a + 1).toNat := by
  have hm1 : (1 : ℤ) ≤ b - a + 1 := by omega
  have hi_icc := Finset.mem_Icc.mp i.2
  have hj_icc := Finset.mem_Icc.mp j.2
  set η₀ : Config a b := fullConfig a b + deltaConfig a b i.1
  set η₀' : Config 1 (b - a + 1) :=
    fullConfig 1 (b - a + 1) + deltaConfig 1 (b - a + 1) (i.1 - a + 1)
  have hpre_eq :
      (shiftStackToInterval a b) ⁻¹'
        {ω : StackSpace a b |
          stabilizeConfig a b η₀ ω = fullConfig a b - deltaConfig a b j.1} =ᵐ[
            stackMeasure 1 (b - a + 1)]
      {ω | stabilizeConfig 1 (b - a + 1) η₀' ω =
        fullConfig 1 (b - a + 1) - deltaConfig 1 (b - a + 1) (j.1 - a + 1)} := by
    filter_upwards [ae_isStable_stabilizeConfig 1 (b - a + 1) hm1 η₀'] with ω hstab
    have hst := stabilizeState_comp_shiftSite a b ω η₀' hstab
    have hcfg : stabilizeConfig a b η₀ (shiftStackToInterval a b ω) =
        (stabilizeConfig 1 (b - a + 1) η₀' ω) ∘ (shiftSite a b).symm := by
      dsimp only [η₀]
      rw [← full_add_delta_comp_shiftSite_symm' a b i.1, stabilizeConfig_def, hst]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcfg,
      comp_shiftSite_symm_eq_vacant_iff]
  have hshift :
      (stackMeasure a b).real
        {ω | stabilizeConfig a b η₀ ω = fullConfig a b - deltaConfig a b j.1} =
      (stackMeasure 1 (b - a + 1)).real
        {ω | stabilizeConfig 1 (b - a + 1) η₀' ω =
          fullConfig 1 (b - a + 1) - deltaConfig 1 (b - a + 1) (j.1 - a + 1)} := by
    rw [measureReal_def, measureReal_def, ← map_shiftStackToInterval a b,
      Measure.map_apply (measurable_shiftStackToInterval a b)
        (measurableSet_holeEvent a b i.1 j.1),
      measure_congr hpre_eq]
  have hcast := hole_event_cast
    (m₁ := b - a + 1) (m₂ := ((b - a + 1).toNat : ℤ))
    (i₁ := i.1 - a + 1) (i₂ := ((i.1 - a + 1).toNat : ℤ))
    (j₁ := j.1 - a + 1) (j₂ := ((j.1 - a + 1).toNat : ℤ))
    (by omega) (by omega) (by omega)
  rw [hshift, hcast, holeProb_eq_of_mem (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- Translation invariance for `subsegmentOutcome = (fullConfig - δ_j, 1, 1)` on `[[a, b]]`. -/
theorem stackMeasure_real_subsegmentOutcome_eq_holeProb {a b : ℤ} (hab : a ≤ b)
    (i j : IntervalSite a b) :
    (stackMeasure a b).real
      {ω | subsegmentOutcome hab (fullConfig a b + deltaConfig a b i.1) ω =
        (fullConfig a b - deltaConfig a b j.1, 1, 1)} =
      holeProb (b - a + 1).toNat (j.1 - a + 1).toNat (i.1 - a + 1).toNat := by
  have hae :
      {ω : StackSpace a b |
        subsegmentOutcome hab (fullConfig a b + deltaConfig a b i.1) ω =
          (fullConfig a b - deltaConfig a b j.1, 1, 1)} =ᵐ[stackMeasure a b]
      {ω | stabilizeConfig a b (fullConfig a b + deltaConfig a b i.1) ω =
        fullConfig a b - deltaConfig a b j.1} := by
    filter_upwards [ae_isStable_stabilizeConfig a b hab
      (fullConfig a b + deltaConfig a b i.1)] with ω hstab
    refine ⟨fun h ↦ ?_, fun hvac ↦ ?_⟩
    · rw [subsegmentOutcome_def, Prod.mk.injEq, Prod.mk.injEq] at h
      exact h.1
    · obtain ⟨hL, hR⟩ := exits_eq_one_one_of_stabilizeConfig_eq_vacant hab i j ω hstab hvac
      rw [subsegmentOutcome_def]
      exact Prod.ext hvac (Prod.ext hL hR)
  rw [measureReal_def, measure_congr hae, ← measureReal_def,
    stackMeasure_real_hole_eq_holeProb hab i j]

/-- Summing `holeProb n j i` over all hole locations `j ∈ [[1, n]]` recovers `sgrBoth n i`. -/
theorem sum_holeProb_eq_sgrBoth {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, holeProb n j i = sgrBoth n i := by
  have hab : (1 : ℤ) ≤ n := by omega
  let iSite : IntervalSite 1 (n : ℤ) := ⟨(i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  set η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (i : ℤ)
  let H : ℕ → Set (StackSpace 1 (n : ℤ)) := fun j ↦
    {ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)}
  have hcongr : ∑ j ∈ Finset.Icc 1 n, holeProb n j i =
      ∑ j ∈ Finset.Icc 1 n, (stackMeasure 1 (n : ℤ)).real (H j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact holeProb_eq_of_mem hn hi1 hin (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) H := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have hj₁' := Finset.mem_Icc.mp hj₁
    have hj₂' := Finset.mem_Icc.mp hj₂
    let s₁ : IntervalSite 1 (n : ℤ) := ⟨(j₁ : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let s₂ : IntervalSite 1 (n : ℤ) := ⟨(j₂ : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have heq := fullConfig_sub_delta_inj (j₁ := s₁) (j₂ := s₂) (h1.symm.trans h2)
    have hval : (j₁ : ℤ) = (j₂ : ℤ) := congrArg (fun v : IntervalSite 1 (n : ℤ) ↦ v.1) heq
    exact hne (Int.ofNat.inj hval)
  have hmeas : ∀ j ∈ Finset.Icc 1 n, MeasurableSet (H j) :=
    fun j _ ↦ measurableSet_holeEvent 1 (n : ℤ) (i : ℤ) (j : ℤ)
  have hae :
      (⋃ j ∈ Finset.Icc 1 n, H j) =ᵐ[stackMeasure 1 (n : ℤ)]
        {ω | leftExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1 ∧
          rightExits hab ω (stabilizeOdom 1 (n : ℤ) η₀ ω) = 1} := by
    filter_upwards [ae_isStable_stabilizeConfig 1 (n : ℤ) hab η₀] with ω hstab
    have hiff := stabilizeConfig_full_add_delta_eq_vacant_iff hab iSite ω hstab
    dsimp only [iSite] at hiff
    refine ⟨fun h ↦ ?_, fun hex ↦ ?_⟩
    · simp only [Set.mem_iUnion, exists_prop] at h
      rcases h with ⟨j, hj, hω⟩
      have hj' := Finset.mem_Icc.mp hj
      let jSite : IntervalSite 1 (n : ℤ) := ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      exact hiff.mp ⟨jSite, hω⟩
    · obtain ⟨jSite, hvac⟩ := hiff.mpr hex
      have hjSite := Finset.mem_Icc.mp jSite.2
      have hcast : ((jSite.1.toNat : ℕ) : ℤ) = jSite.1 := by omega
      refine Set.mem_iUnion₂.mpr ⟨jSite.1.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      change stabilizeConfig 1 (n : ℤ) η₀ ω =
        fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) ((jSite.1.toNat : ℕ) : ℤ)
      rwa [hcast]
  rw [hcongr, ← measureReal_biUnion_finset hdisj hmeas, measureReal_def, measure_congr hae,
    ← measureReal_def, sgrBoth_eq_of_mem hi1 hin]

/-- Base-case hole probability on a single vertex: `holeProb 1 1 1 = 1 / 3`. -/
theorem holeProb_one : holeProb 1 1 1 = 1 / 3 := by
  have hsum := sum_holeProb_eq_sgrBoth (n := 1) (i := 1) le_rfl le_rfl le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton] at hsum
  rw [hsum, prop_sgr_both le_rfl le_rfl le_rfl]
  norm_num

end HoleProbabilityBasics

/-! ### 2. Hole Recurrence Relations -/

section HoleRecurrence

private theorem measurableSet_subsegment_outcome_inter {a' b' a b : ℤ} (ha : a ≤ a')
    (hb : b' ≤ b) (ha'b' : a' ≤ b') (η₀ : Config a b) (η' : Config a' b')
    (nL nR : ℕ) {F : Set (StackSpace a b)} (hF : MeasurableSet F) :
    MeasurableSet
      {ω | subsegmentOutcome ha'b' (restrictConfig ha hb η₀) (restrictStack ha hb ω) =
          (η', nL, nR) ∧
        shiftStack (embedOdom (a := a) (b := b)
          (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))) ω ∈ F} := by
  set η₀' := restrictConfig ha hb η₀
  have hmeas_out : Measurable (subsegmentOutcome ha'b' η₀') := by
    have h1 : subsegmentOutcome ha'b' η₀' =
        fun ω' ↦ (stabilizeConfig a' b' η₀' ω',
          leftExits ha'b' ω' (stabilizeOdom a' b' η₀' ω'),
          rightExits ha'b' ω' (stabilizeOdom a' b' η₀' ω')) := by
      funext ω'; exact subsegmentOutcome_def ha'b' η₀' ω'
    rw [h1]
    exact (measurable_stabilizeConfig a' b' η₀').prodMk
      ((measurable_leftExits_stabilizeOdom ha'b' η₀').prodMk
        (measurable_rightExits_stabilizeOdom ha'b' η₀'))
  have heq :
      {ω | subsegmentOutcome ha'b' η₀' (restrictStack ha hb ω) = (η', nL, nR) ∧
        shiftStack (embedOdom (a := a) (b := b)
          (stabilizeOdom a' b' η₀' (restrictStack ha hb ω))) ω ∈ F} =
        ⋃ u' : Odom a' b',
          ((restrictStack ha hb ⁻¹'
              ((subsegmentOutcome ha'b' η₀' ⁻¹' {(η', nL, nR)}) ∩
                (stabilizeOdom a' b' η₀' ⁻¹' {u'}))) ∩
            (shiftStack (embedOdom (a := a) (b := b) u') ⁻¹' F)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hout, hFω⟩
      exact ⟨stabilizeOdom a' b' η₀' (restrictStack ha hb ω), ⟨hout, rfl⟩, hFω⟩
    · rintro ⟨u', ⟨hout, hu'⟩, hFω⟩
      rw [hu']; exact ⟨hout, hFω⟩
  rw [heq]
  exact MeasurableSet.iUnion fun u' ↦
    ((measurable_restrictStack ha hb)
      ((hmeas_out (MeasurableSet.singleton _)).inter
        ((measurable_stabilizeOdom a' b' η₀') (MeasurableSet.singleton u')))).inter
      ((measurable_shiftStack (embedOdom (a := a) (b := b) u')) hF)

private theorem ae_subsegment_second_stage_isStable {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b)
    (ha'b' : a' ≤ b') (η₀ : Config a b) (η' : Config a' b') (hstab' : IsStable η')
    (nL nR : ℕ) (η₁ : Config a b) :
    ∀ᵐ ω ∂(stackMeasure a b),
      subsegmentOutcome ha'b' (restrictConfig ha hb η₀) (restrictStack ha hb ω) = (η', nL, nR) →
      IsStable (stabilizeConfig a b η₁
        (shiftStack (embedOdom (a := a) (b := b)
          (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))) ω)) := by
  have hab : a ≤ b := le_trans ha (le_trans ha'b' hb)
  set Bad : Set (StackSpace a b) := {ω₂ | ¬ IsStable (stabilizeConfig a b η₁ ω₂)}
  have hbad_meas : MeasurableSet Bad :=
    (measurable_stabilizeConfig a b η₁)
      (MeasurableSet.of_discrete : MeasurableSet {η : Config a b | ¬ IsStable η})
  rw [ae_iff]
  have hset :
      {ω : StackSpace a b |
        ¬ (subsegmentOutcome ha'b' (restrictConfig ha hb η₀) (restrictStack ha hb ω) =
            (η', nL, nR) →
          IsStable (stabilizeConfig a b η₁
            (shiftStack (embedOdom (a := a) (b := b)
              (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))) ω)))} =
      {ω | subsegmentOutcome ha'b' (restrictConfig ha hb η₀) (restrictStack ha hb ω) =
          (η', nL, nR) ∧
        shiftStack (embedOdom (a := a) (b := b)
          (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))) ω ∈ Bad} := by
    ext ω; simp [Bad]
  rw [hset, stackMeasure_subsegment_outcome_inter ha hb ha'b' η₀ η' hstab' nL nR hbad_meas]
  have hae := ae_isStable_stabilizeConfig a b hab η₁
  rw [ae_iff] at hae
  change _ * stackMeasure a b Bad = 0
  rw [show stackMeasure a b Bad = 0 from hae, mul_zero]

/-- Probability of ending with a hole at `j` when starting from `𝟙 - δ_x + δ_n` (`1 ≤ x < n`). -/
private theorem stackMeasure_real_vacant_add_delta_top_hole {n x j : ℕ}
    (hx1 : 1 ≤ x) (hxn : x < n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (stackMeasure 1 (n : ℤ)).real
      {ω | stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (x : ℤ) +
            deltaConfig 1 (n : ℤ) (n : ℤ)) ω =
        fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} =
      if j < x then 0
      else if x = j then sgrRight (n - j) (n - j)
      else holeProb (n - x) (j - x) (n - x) := by
  let xSite : IntervalSite 1 (n : ℤ) := ⟨(x : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let nSite : IntervalSite 1 (n : ℤ) := ⟨(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let jSite : IntervalSite 1 (n : ℤ) := ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hxn' : xSite.1 < nSite.1 := by dsimp [xSite, nSite]; omega
  have hmp : MeasurePreserving (restrictStack (le_succ_of_site xSite) (le_rfl : (n : ℤ) ≤ n))
      (stackMeasure 1 (n : ℤ)) (stackMeasure (xSite.1 + 1) (n : ℤ)) :=
    ⟨measurable_restrictStack _ _, map_restrictStack _ _⟩
  have hae_sub := hmp.quasiMeasurePreserving.ae
    (ae_isStable_stabilizeConfig (xSite.1 + 1) (n : ℤ) (succ_le_of_lt_site hxn')
      (fullConfig (xSite.1 + 1) (n : ℤ) + deltaConfig (xSite.1 + 1) (n : ℤ) nSite.1))
  by_cases hjx : j < x
  · simp only [hjx, ↓reduceIte]
    have hjx' : jSite.1 < xSite.1 := by dsimp [jSite, xSite]; omega
    have hae :
        {ω : StackSpace 1 (n : ℤ) |
          stabilizeConfig 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (x : ℤ) +
              deltaConfig 1 (n : ℤ) (n : ℤ)) ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} =ᵐ[stackMeasure 1 (n : ℤ)] ∅ := by
      filter_upwards [hae_sub] with ω hstab'
      refine ⟨fun h ↦ ?_, False.elim⟩
      exact stabilizeConfig_vacant_add_delta_gt_ne_vacant_of_lt hxn' hjx' ω hstab' h
    rw [measureReal_def, measure_congr hae, measure_empty, ENNReal.toReal_zero]
  · simp only [hjx, ↓reduceIte]
    by_cases hxj : x = j
    · subst hxj
      simp only [↓reduceIte]
      have hae :
          {ω : StackSpace 1 (n : ℤ) |
            stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (x : ℤ) +
                deltaConfig 1 (n : ℤ) (n : ℤ)) ω =
            fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (x : ℤ)} =ᵐ[stackMeasure 1 (n : ℤ)]
          (restrictStack (le_succ_of_site xSite) (le_rfl : (n : ℤ) ≤ n)) ⁻¹'
            {ω' | stabilizeConfig (xSite.1 + 1) (n : ℤ)
                (fullConfig (xSite.1 + 1) (n : ℤ) + deltaConfig (xSite.1 + 1) (n : ℤ) nSite.1)
                ω' = fullConfig (xSite.1 + 1) (n : ℤ) ∧
              leftExits (succ_le_of_lt_site hxn') ω'
                (stabilizeOdom (xSite.1 + 1) (n : ℤ)
                  (fullConfig (xSite.1 + 1) (n : ℤ) + deltaConfig (xSite.1 + 1) (n : ℤ) nSite.1)
                  ω') = 0 ∧
              rightExits (succ_le_of_lt_site hxn') ω'
                (stabilizeOdom (xSite.1 + 1) (n : ℤ)
                  (fullConfig (xSite.1 + 1) (n : ℤ) + deltaConfig (xSite.1 + 1) (n : ℤ) nSite.1)
                  ω') = 1} := by
        let nSub : IntervalSite (xSite.1 + 1) (n : ℤ) :=
          ⟨nSite.1, Finset.mem_Icc.mpr ⟨by dsimp [xSite, nSite]; omega, le_rfl⟩⟩
        filter_upwards [hae_sub] with ω hstab'
        have hiff := stabilizeConfig_vacant_add_delta_gt_eq_self_iff hxn' ω hstab'
        refine ⟨fun h ↦ ?_, fun h ↦ hiff.mpr h.2⟩
        obtain ⟨hL, hR⟩ := hiff.mp h
        have hfull : stabilizeConfig (xSite.1 + 1) (n : ℤ)
            (fullConfig (xSite.1 + 1) (n : ℤ) + deltaConfig (xSite.1 + 1) (n : ℤ) nSite.1)
            (restrictStack (le_succ_of_site xSite) (le_rfl : (n : ℤ) ≤ n) ω) =
            fullConfig (xSite.1 + 1) (n : ℤ) := by
          rcases stabilize_full_add_delta_trichotomy (succ_le_of_lt_site hxn') nSub
              (restrictStack (le_succ_of_site xSite) (le_rfl : (n : ℤ) ≤ n) ω) hstab' with
            ⟨hL', _, _⟩ | ⟨_, _, hη'⟩ | ⟨hL', _, _⟩
          · dsimp only [nSub] at hL'; omega
          · exact hη'
          · dsimp only [nSub] at hL'; omega
        exact ⟨hfull, hL, hR⟩
      rw [measureReal_def, measure_congr hae,
        ← Measure.map_apply (measurable_restrictStack _ _)
          (measurableSet_sgrRightEvent (succ_le_of_lt_site hxn') nSite.1),
        map_restrictStack, ← measureReal_def,
        stackMeasure_real_exits_eq_sgrRight (succ_le_of_lt_site hxn')
          (succ_le_of_lt_site hxn') le_rfl]
      have hlen : ((n : ℤ) - (xSite.1 + 1) + 1).toNat = n - x := by dsimp [xSite]; omega
      rw [hlen]
    · simp only [hxj, ↓reduceIte]
      have hxj' : xSite.1 < jSite.1 := by dsimp [xSite, jSite]; omega
      have hae :
          {ω : StackSpace 1 (n : ℤ) |
            stabilizeConfig 1 (n : ℤ)
              (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (x : ℤ) +
                deltaConfig 1 (n : ℤ) (n : ℤ)) ω =
            fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} =ᵐ[stackMeasure 1 (n : ℤ)]
          (restrictStack (le_succ_of_site xSite) (le_rfl : (n : ℤ) ≤ n)) ⁻¹'
            {ω' | stabilizeConfig (xSite.1 + 1) (n : ℤ)
                (fullConfig (xSite.1 + 1) (n : ℤ) + deltaConfig (xSite.1 + 1) (n : ℤ) nSite.1)
                ω' =
              fullConfig (xSite.1 + 1) (n : ℤ) - deltaConfig (xSite.1 + 1) (n : ℤ) jSite.1} := by
        filter_upwards [hae_sub] with ω hstab'
        exact stabilizeConfig_vacant_add_delta_gt_eq_vacant_iff hxn' hxj' ω hstab'
      let nSub : IntervalSite (xSite.1 + 1) (n : ℤ) :=
        ⟨nSite.1, Finset.mem_Icc.mpr ⟨by dsimp [xSite, nSite]; omega, le_rfl⟩⟩
      let jSub : IntervalSite (xSite.1 + 1) (n : ℤ) :=
        ⟨jSite.1, Finset.mem_Icc.mpr ⟨by dsimp [xSite, jSite]; omega, by dsimp [jSite]; omega⟩⟩
      rw [measureReal_def, measure_congr hae,
        ← Measure.map_apply (measurable_restrictStack _ _)
          (measurableSet_holeEvent (xSite.1 + 1) (n : ℤ) nSite.1 jSite.1),
        map_restrictStack, ← measureReal_def,
        stackMeasure_real_hole_eq_holeProb (succ_le_of_lt_site hxn') nSub jSub]
      have hlen : ((n : ℤ) - (xSite.1 + 1) + 1).toNat = n - x := by dsimp [xSite]; omega
      have hjpos : (jSub.1 - (xSite.1 + 1) + 1).toNat = j - x := by
        dsimp [xSite, jSub, jSite]; omega
      rw [hlen, hjpos]

/-- Bulk recurrence for hole probabilities: for `n ≥ 2`, `1 ≤ i < n`, and `1 ≤ j ≤ n`,
stabilizing the sub-segment `{1, ..., n - 1}` decomposes `holeProb n j i` via the absorbing-hole
property. -/
theorem lemma_hole_recurrence_bulk {n i j : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    holeProb n j i =
      sgrRight (n - 1) i * holeProb n j n +
      (∑ x ∈ Finset.Icc 1 (j - 1),
        holeProb (n - 1) x i * holeProb (n - x) (j - x) (n - x)) +
      holeProb (n - 1) j i * sgrRight (n - j) (n - j) := by
  have hab : (1 : ℤ) ≤ n := by omega
  have ha' : (1 : ℤ) ≤ 1 := le_rfl
  have hb' : (n : ℤ) - 1 ≤ n := by omega
  have hsub_le : (1 : ℤ) ≤ (n : ℤ) - 1 := by omega
  let iSub : IntervalSite 1 ((n : ℤ) - 1) := ⟨(i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let jSite : IntervalSite 1 (n : ℤ) := ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  set η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (i : ℤ)
  set η₀' : Config 1 ((n : ℤ) - 1) :=
    fullConfig 1 ((n : ℤ) - 1) + deltaConfig 1 ((n : ℤ) - 1) (i : ℤ)
  have hres : restrictConfig ha' hb' η₀ = η₀' := by
    funext v
    simp only [η₀, η₀', restrictConfig_apply, Pi.add_apply, fullConfig_apply, deltaConfig_apply,
      embedSite_coe]
    rfl
  set η_R : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (n : ℤ)
  let η_x : ℕ → Config 1 (n : ℤ) := fun x ↦
    fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (x : ℤ) + deltaConfig 1 (n : ℤ) (n : ℤ)
  set E : Set (StackSpace 1 (n : ℤ)) :=
    {ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)}
  set F_R : Set (StackSpace 1 (n : ℤ)) :=
    {ω₂ | stabilizeConfig 1 (n : ℤ) η_R ω₂ = fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)}
  let F_x : ℕ → Set (StackSpace 1 (n : ℤ)) := fun x ↦
    {ω₂ | stabilizeConfig 1 (n : ℤ) (η_x x) ω₂ =
      fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)}
  have hF_R_meas : MeasurableSet F_R := measurableSet_holeEvent 1 (n : ℤ) (n : ℤ) (j : ℤ)
  have hF_x_meas : ∀ x, MeasurableSet (F_x x) := fun x ↦
    (measurable_stabilizeConfig 1 (n : ℤ) (η_x x)) (MeasurableSet.singleton _)
  set B_R : Set (StackSpace 1 (n : ℤ)) :=
    {ω | subsegmentOutcome hsub_le (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω) =
        (fullConfig 1 ((n : ℤ) - 1), 0, 1) ∧
      shiftStack (embedOdom (a := 1) (b := (n : ℤ))
        (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀)
          (restrictStack ha' hb' ω))) ω ∈ F_R}
  let B_x : ℕ → Set (StackSpace 1 (n : ℤ)) := fun x ↦
    {ω | subsegmentOutcome hsub_le (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω) =
        (fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) (x : ℤ), 1, 1) ∧
      shiftStack (embedOdom (a := 1) (b := (n : ℤ))
        (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀)
          (restrictStack ha' hb' ω))) ω ∈ F_x x}
  have hB_R_meas : MeasurableSet B_R :=
    measurableSet_subsegment_outcome_inter ha' hb' hsub_le η₀ _ 0 1 hF_R_meas
  have hB_x_meas : ∀ x, MeasurableSet (B_x x) := fun x ↦
    measurableSet_subsegment_outcome_inter ha' hb' hsub_le η₀ _ 1 1 (hF_x_meas x)
  have hdisj_x : Set.PairwiseDisjoint (Finset.Icc 1 (n - 1) : Set ℕ) B_x := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have hcfg : fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) (x₁ : ℤ) =
        fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) (x₂ : ℤ) :=
      (Prod.mk.inj (h1.1.symm.trans h2.1)).1
    have hx₁' := Finset.mem_Icc.mp hx₁
    have hx₂' := Finset.mem_Icc.mp hx₂
    let s₁ : IntervalSite 1 ((n : ℤ) - 1) := ⟨(x₁ : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let s₂ : IntervalSite 1 ((n : ℤ) - 1) := ⟨(x₂ : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have heq := fullConfig_sub_delta_inj (j₁ := s₁) (j₂ := s₂) hcfg
    have hval : (x₁ : ℤ) = (x₂ : ℤ) :=
      congrArg (fun v : IntervalSite 1 ((n : ℤ) - 1) ↦ v.1) heq
    exact hne (Int.ofNat.inj hval)
  have hdisj_Rx : Disjoint B_R (⋃ x ∈ Finset.Icc 1 (n - 1), B_x x) := by
    rw [Set.disjoint_left]
    intro ω hR hU
    simp only [Set.mem_iUnion, exists_prop] at hU
    rcases hU with ⟨x, _, hx⟩
    have hL : (0 : ℕ) = 1 := (Prod.mk.inj (Prod.mk.inj (hR.1.symm.trans hx.1)).2).1
    omega
  have hsubcfg_L : ∀ (ω : StackSpace 1 (n : ℤ)),
      subsegmentOutcome hsub_le (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω) =
        (fullConfig 1 ((n : ℤ) - 1), 1, 0) →
      subsegmentConfig ha' hb' hsub_le ω η₀
        (stabilizeConfig 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω))
        (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω)) =
      fullConfig 1 (n : ℤ) := by
    intro ω hout
    rw [subsegmentOutcome_def, Prod.mk.injEq, Prod.mk.injEq] at hout
    rcases hout with ⟨hcfg, _, hR⟩
    funext v
    have hv := Finset.mem_Icc.mp v.2
    rw [subsegmentConfig_apply]
    by_cases hle : 1 ≤ v.1 ∧ v.1 ≤ (n : ℤ) - 1
    · simp [hle, hcfg]
    · have htop : v.1 = ((n : ℤ) - 1) + 1 := by omega
      have hn0 : n ≠ 0 := by omega
      have hni : n ≠ i := by omega
      simp [htop, hR, η₀, hn0, hni]
  have hsubcfg_R : ∀ (ω : StackSpace 1 (n : ℤ)),
      subsegmentOutcome hsub_le (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω) =
        (fullConfig 1 ((n : ℤ) - 1), 0, 1) →
      subsegmentConfig ha' hb' hsub_le ω η₀
        (stabilizeConfig 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω))
        (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω)) =
      η_R := by
    intro ω hout
    rw [subsegmentOutcome_def, Prod.mk.injEq, Prod.mk.injEq] at hout
    rcases hout with ⟨hcfg, _, hR⟩
    funext v
    have hv := Finset.mem_Icc.mp v.2
    rw [subsegmentConfig_apply]
    by_cases hle : 1 ≤ v.1 ∧ v.1 ≤ (n : ℤ) - 1
    · have hne_n : v.1 ≠ (n : ℤ) := by omega
      simp [hle, hcfg, η_R, hne_n]
    · have htop : v.1 = ((n : ℤ) - 1) + 1 := by omega
      have hn0 : n ≠ 0 := by omega
      have hni : n ≠ i := by omega
      simp [htop, hR, η₀, η_R, hn0, hni]
  have hsubcfg_x : ∀ (x : ℕ) (ω : StackSpace 1 (n : ℤ)),
      x ∈ Finset.Icc 1 (n - 1) →
      subsegmentOutcome hsub_le (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω) =
        (fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) (x : ℤ), 1, 1) →
      subsegmentConfig ha' hb' hsub_le ω η₀
        (stabilizeConfig 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω))
        (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω)) =
      η_x x := by
    intro x ω hx hout
    have hx' := Finset.mem_Icc.mp hx
    rw [subsegmentOutcome_def, Prod.mk.injEq, Prod.mk.injEq] at hout
    rcases hout with ⟨hcfg, _, hR⟩
    funext v
    have hv := Finset.mem_Icc.mp v.2
    rw [subsegmentConfig_apply]
    by_cases hle : 1 ≤ v.1 ∧ v.1 ≤ (n : ℤ) - 1
    · have hne_n : v.1 ≠ (n : ℤ) := by omega
      simp [hle, hcfg, η_x, hne_n]
    · have htop : v.1 = ((n : ℤ) - 1) + 1 := by omega
      have hn0 : n ≠ 0 := by omega
      have hni : n ≠ i := by omega
      have hnx : n ≠ x := by omega
      simp [htop, hR, η₀, η_x, hn0, hni, hnx]
  have hae_R := ae_subsegment_second_stage_isStable ha' hb' hsub_le η₀
    (fullConfig 1 ((n : ℤ) - 1)) (isStable_fullConfig _ _) 0 1 η_R
  have hae_x : ∀ᵐ ω ∂(stackMeasure 1 (n : ℤ)), ∀ x ∈ Finset.Icc 1 (n - 1),
      subsegmentOutcome hsub_le (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω) =
        (fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) (x : ℤ), 1, 1) →
      IsStable (stabilizeConfig 1 (n : ℤ) (η_x x)
        (shiftStack (embedOdom (a := 1) (b := (n : ℤ))
          (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀)
            (restrictStack ha' hb' ω))) ω)) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun x _ ↦
      ae_subsegment_second_stage_isStable ha' hb' hsub_le η₀
        (fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) (x : ℤ))
        (isStable_fullConfig_sub_deltaConfig _ _ _) 1 1 (η_x x)
  have hae_part : E =ᵐ[stackMeasure 1 (n : ℤ)]
      B_R ∪ ⋃ x ∈ Finset.Icc 1 (n - 1), B_x x := by
    filter_upwards [ae_isStable_stabilizeConfig 1 (n : ℤ) hab η₀, hae_R, hae_x] with
      ω hstab hrem_R hrem_x
    have hsub := isStable_subsegment_of_isStable ha' hb' hsub_le ω η₀ hstab
    have hsub' : IsStable (stabilizeState 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀)
        (restrictStack ha' hb' ω)).1 := by rwa [← stabilizeConfig_def]
    have hsub_tr : IsStable (stabilizeConfig 1 ((n : ℤ) - 1) η₀'
        (restrictStack ha' hb' ω)) := by rwa [← hres]
    set u₁ : Odom 1 (n : ℤ) := embedOdom (a := 1) (b := (n : ℤ))
      (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω))
    rcases stabilize_full_add_delta_trichotomy hsub_le iSub
        (restrictStack ha' hb' ω) hsub_tr with
      ⟨hL', hR', hη'⟩ | ⟨hL', hR', hη'⟩ | ⟨hL', hR', xSite, hη', _⟩
    · have hout : subsegmentOutcome hsub_le (restrictConfig ha' hb' η₀)
          (restrictStack ha' hb' ω) = (fullConfig 1 ((n : ℤ) - 1), 1, 0) := by
        rw [subsegmentOutcome_def, hres]
        exact Prod.ext hη' (Prod.ext hL' hR')
      have hη₁ := hsubcfg_L ω hout
      have hst_full := stabilizeState_of_isStable (isStable_fullConfig 1 (n : ℤ)) (shiftStack u₁ ω)
      have hrem_L : IsStable (stabilizeState 1 (n : ℤ)
          (subsegmentConfig ha' hb' hsub_le ω η₀
            (stabilizeConfig 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω))
            (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω)))
          (shiftStack u₁ ω)).1 := by
        rw [hη₁, hst_full]; exact isStable_fullConfig 1 (n : ℤ)
      have hfac := stabilizeState_eq_of_subsegment ha' hb' hsub_le ω η₀ hsub' hrem_L
      dsimp only at hfac
      rw [← stabilizeConfig_def, ← stabilizeOdom_def, hη₁] at hfac
      change (stabilizeState 1 (n : ℤ) η₀ ω).1 =
          stabilizeConfig 1 (n : ℤ) (fullConfig 1 (n : ℤ)) (shiftStack u₁ ω) ∧ _ at hfac
      rw [stabilizeConfig_def, hst_full] at hfac
      refine ⟨fun hE ↦ ?_, fun hU ↦ ?_⟩
      · exact absurd (hfac.1.symm.trans hE) (fullConfig_ne_fullConfig_sub_delta jSite)
      · rcases hU with hBR | hBx
        · have : (1 : ℕ) = 0 := (Prod.mk.inj (Prod.mk.inj (hout.symm.trans hBR.1)).2).1; omega
        · simp only [Set.mem_iUnion, exists_prop] at hBx
          rcases hBx with ⟨x, _, hx⟩
          have : (0 : ℕ) = 1 := (Prod.mk.inj (Prod.mk.inj (hout.symm.trans hx.1)).2).2; omega
    · have hout : subsegmentOutcome hsub_le (restrictConfig ha' hb' η₀)
          (restrictStack ha' hb' ω) = (fullConfig 1 ((n : ℤ) - 1), 0, 1) := by
        rw [subsegmentOutcome_def, hres]
        exact Prod.ext hη' (Prod.ext hL' hR')
      have hη₁ := hsubcfg_R ω hout
      have hrem' : IsStable (stabilizeState 1 (n : ℤ)
          (subsegmentConfig ha' hb' hsub_le ω η₀
            (stabilizeConfig 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω))
            (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω)))
          (shiftStack u₁ ω)).1 := by
        rw [hη₁, ← stabilizeConfig_def]; exact hrem_R hout
      have hfac := stabilizeState_eq_of_subsegment ha' hb' hsub_le ω η₀ hsub' hrem'
      dsimp only at hfac
      rw [← stabilizeConfig_def, ← stabilizeOdom_def, hη₁] at hfac
      refine ⟨fun hE ↦ Or.inl ⟨hout, by
        dsimp only [E] at hE
        simpa [F_R, hfac.1] using hE⟩, fun hU ↦ ?_⟩
      rcases hU with hBR | hBx
      · simpa [E, F_R, hfac.1] using hBR.2
      · simp only [Set.mem_iUnion, exists_prop] at hBx
        rcases hBx with ⟨x, _, hx⟩
        have : (0 : ℕ) = 1 := (Prod.mk.inj (Prod.mk.inj (hout.symm.trans hx.1)).2).1; omega
    · have hxSite := Finset.mem_Icc.mp xSite.2
      let x : ℕ := xSite.1.toNat
      have hx_mem : x ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hx_cast : (x : ℤ) = xSite.1 := by dsimp [x]; omega
      have hout : subsegmentOutcome hsub_le (restrictConfig ha' hb' η₀)
          (restrictStack ha' hb' ω) =
          (fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) (x : ℤ), 1, 1) := by
        rw [subsegmentOutcome_def, hres, hx_cast]
        exact Prod.ext hη' (Prod.ext hL' hR')
      have hη₁ := hsubcfg_x x ω hx_mem hout
      have hrem' : IsStable (stabilizeState 1 (n : ℤ)
          (subsegmentConfig ha' hb' hsub_le ω η₀
            (stabilizeConfig 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω))
            (stabilizeOdom 1 ((n : ℤ) - 1) (restrictConfig ha' hb' η₀) (restrictStack ha' hb' ω)))
          (shiftStack u₁ ω)).1 := by
        rw [hη₁, ← stabilizeConfig_def]; exact hrem_x x hx_mem hout
      have hfac := stabilizeState_eq_of_subsegment ha' hb' hsub_le ω η₀ hsub' hrem'
      dsimp only at hfac
      rw [← stabilizeConfig_def, ← stabilizeOdom_def, hη₁] at hfac
      refine ⟨fun hE ↦ Or.inr (Set.mem_iUnion₂.mpr
        ⟨x, hx_mem, hout, by
          dsimp only [E] at hE
          simpa [F_x, hfac.1] using hE⟩), fun hU ↦ ?_⟩
      rcases hU with hBR | hBx
      · have : (1 : ℕ) = 0 := (Prod.mk.inj (Prod.mk.inj (hout.symm.trans hBR.1)).2).1; omega
      · simp only [Set.mem_iUnion, exists_prop] at hBx
        rcases hBx with ⟨y, hy_mem, hy⟩
        have hy' := Finset.mem_Icc.mp hy_mem
        let ySite : IntervalSite 1 ((n : ℤ) - 1) :=
          ⟨(y : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hcfg_xy : fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) xSite.1 =
            fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) ySite.1 := by
          rw [← hx_cast]; exact (Prod.mk.inj (hout.symm.trans hy.1)).1
        have hxy_site := fullConfig_sub_delta_inj hcfg_xy
        have hxy : x = y := by
          have hval : xSite.1 = (y : ℤ) :=
            congrArg (fun v : IntervalSite 1 ((n : ℤ) - 1) ↦ v.1) hxy_site
          omega
        subst hxy
        simpa [E, F_x, hfac.1] using hy.2
  have hB_R_prob : (stackMeasure 1 (n : ℤ)).real B_R = sgrRight (n - 1) i * holeProb n j n := by
    rw [measureReal_def,
      stackMeasure_subsegment_outcome_inter ha' hb' hsub_le η₀
        (fullConfig 1 ((n : ℤ) - 1)) (isStable_fullConfig _ _) 0 1 hF_R_meas,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hres,
      stackMeasure_real_subsegmentOutcome_eq_sgrRight hsub_le (by omega) (by omega),
      holeProb_eq_of_mem (by omega) (by omega) le_rfl hj1 hjn]
    have hlen : (((n : ℤ) - 1) - 1 + 1).toNat = n - 1 := by omega
    have hpos : ((i : ℤ) - 1 + 1).toNat = i := by omega
    rw [hlen, hpos]
  have hB_x_prob : ∀ x ∈ Finset.Icc 1 (n - 1),
      (stackMeasure 1 (n : ℤ)).real (B_x x) =
        holeProb (n - 1) x i *
          (if j < x then 0
           else if x = j then sgrRight (n - j) (n - j)
           else holeProb (n - x) (j - x) (n - x)) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp hx
    let xSub : IntervalSite 1 ((n : ℤ) - 1) :=
      ⟨(x : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [measureReal_def,
      stackMeasure_subsegment_outcome_inter ha' hb' hsub_le η₀
        (fullConfig 1 ((n : ℤ) - 1) - deltaConfig 1 ((n : ℤ) - 1) (x : ℤ))
        (isStable_fullConfig_sub_deltaConfig _ _ _) 1 1 (hF_x_meas x),
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hres,
      stackMeasure_real_subsegmentOutcome_eq_holeProb hsub_le iSub xSub,
      stackMeasure_real_vacant_add_delta_top_hole hx'.1 (by omega) hj1 hjn]
    have hlen : (((n : ℤ) - 1) - 1 + 1).toNat = n - 1 := by omega
    have hxpos : (xSub.1 - 1 + 1).toNat = x := by dsimp [xSub]; omega
    have hipos : (iSub.1 - 1 + 1).toNat = i := by dsimp [iSub]; omega
    rw [hlen, hxpos, hipos]
  have htotal : holeProb n j i =
      sgrRight (n - 1) i * holeProb n j n +
      ∑ x ∈ Finset.Icc 1 (n - 1),
        holeProb (n - 1) x i *
          (if j < x then 0
           else if x = j then sgrRight (n - j) (n - j)
           else holeProb (n - x) (j - x) (n - x)) := by
    rw [holeProb_eq_of_mem (by omega) hi1 (by omega) hj1 hjn]
    change (stackMeasure 1 (n : ℤ)).real E = _
    rw [measureReal_def, measure_congr hae_part,
      measure_union hdisj_Rx
        (MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 (n - 1)))
          fun x _ ↦ hB_x_meas x),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def,
      measureReal_biUnion_finset hdisj_x (fun x _ ↦ hB_x_meas x), hB_R_prob]
    congr 1
    exact Finset.sum_congr rfl hB_x_prob
  rw [htotal]
  by_cases hjn_eq : j = n
  · rw [hjn_eq, holeProb_of_gt_j (by omega : n - 1 < n), zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_Icc.mp hx
    have h1 : ¬ n < x := by omega
    have h2 : x ≠ n := by omega
    simp [h1, h2]
  · have hj_le : j ≤ n - 1 := by omega
    have hsub_sum :
        ∑ x ∈ Finset.Icc 1 (n - 1),
            holeProb (n - 1) x i *
              (if j < x then 0
               else if x = j then sgrRight (n - j) (n - j)
               else holeProb (n - x) (j - x) (n - x)) =
          ∑ x ∈ Finset.Icc 1 j,
            holeProb (n - 1) x i *
              (if j < x then 0
               else if x = j then sgrRight (n - j) (n - j)
               else holeProb (n - x) (j - x) (n - x)) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hj_le) fun x hx hnot ↦ ?_
      have hx' := Finset.mem_Icc.mp hx
      have hjx : j < x := by
        by_contra hle
        exact hnot (Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩)
      simp [hjx]
    have hsplit : j = (j - 1) + 1 := by omega
    rw [hsub_sum, hsplit, Finset.sum_Icc_succ_top (by omega : 1 ≤ (j - 1) + 1), ← hsplit]
    have hlt_j : ¬ j < j := lt_irrefl j
    simp only [hlt_j, ↓reduceIte]
    rw [← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_Icc.mp hx
    have h1 : ¬ j < x := by omega
    have h2 : x ≠ j := by omega
    simp [h1, h2]

/-- First-toppling factorization of the hole event at the right endpoint `n` on direction `d`. -/
private theorem stackMeasure_real_first_topple_hole {n j : ℕ} (hn : 1 ≤ n) (d : TopplingDir) :
    let hab : (1 : ℤ) ≤ n := by omega
    let nSite : IntervalSite 1 (n : ℤ) := rightSite hab
    let η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (n : ℤ)
    let η₁ : Config 1 (n : ℤ) := η₀ + d.vec 1 (n : ℤ) nSite
    (stackMeasure 1 (n : ℤ)).real
      ({ω | stabilizeConfig 1 (n : ℤ) η₀ ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} ∩ {ω | ω (nSite, 0) = d}) =
      (1 / 3 : ℝ) * (stackMeasure 1 (n : ℤ)).real
        {ω₁ | stabilizeConfig 1 (n : ℤ) η₁ ω₁ =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} := by
  dsimp only
  have hab : (1 : ℤ) ≤ n := by omega
  let nSite : IntervalSite 1 (n : ℤ) := rightSite hab
  set η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (n : ℤ)
  set η₁ : Config 1 (n : ℤ) := η₀ + d.vec 1 (n : ℤ) nSite
  have hn_unst : IsUnstableAt η₀ nSite := by
    rw [isUnstableAt_def]; simp [η₀, nSite]
  set G : Set (StackSpace 1 (n : ℤ)) :=
    {ω₁ | stabilizeConfig 1 (n : ℤ) η₁ ω₁ = fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)}
  have hG_meas : MeasurableSet G :=
    (measurable_stabilizeConfig 1 (n : ℤ) η₁) (MeasurableSet.singleton _)
  have hmp : MeasurePreserving (shiftStack (Pi.single nSite 1))
      (stackMeasure 1 (n : ℤ)) (stackMeasure 1 (n : ℤ)) :=
    ⟨measurable_shiftStack _, map_shiftStack 1 (n : ℤ) _⟩
  have hae_eq :
      ({ω | stabilizeConfig 1 (n : ℤ) η₀ ω =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} ∩ {ω | ω (nSite, 0) = d}) =ᵐ[
            stackMeasure 1 (n : ℤ)]
      {ω | ω (nSite, 0) = d ∧ shiftStack (Pi.single nSite 1) ω ∈ G} := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_isStable_stabilizeConfig 1 (n : ℤ) hab η₁)] with ω hstab1
    by_cases hdir : ω (nSite, 0) = d
    · have hstab' : IsStable (stabilizeConfig 1 (n : ℤ)
          (η₀ + (ω (nSite, 0)).vec 1 (n : ℤ) nSite) (shiftStack (Pi.single nSite 1) ω)) := by
        rwa [hdir]
      have hfac := stabilizeState_eq_of_first_topple hab ω η₀ nSite hn_unst hstab'
      dsimp only at hfac
      rw [hdir] at hfac
      simp only [G, η₁, Set.mem_inter_iff, Set.mem_ofPred_eq, hdir, and_true, true_and, hfac.1]
    · simp [hdir]
  rw [measureReal_def, measure_congr hae_eq, ← measureReal_def,
    stackMeasure_real_first_topple_inter 1 (n : ℤ) nSite d hG_meas]

/-- Common first-toppling decomposition at `i = n` into the `.left` and `.both` branches. -/
private theorem holeProb_boundary_split {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    holeProb n j n =
      (1 / 3 : ℝ) * holeProb n j (n - 1) +
      (1 / 3 : ℝ) * (stackMeasure 1 (n : ℤ)).real
        {ω₁ | stabilizeConfig 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (n : ℤ) +
              deltaConfig 1 (n : ℤ) ((n - 1 : ℕ) : ℤ)) ω₁ =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} := by
  have hab : (1 : ℤ) ≤ n := by omega
  let nSite : IntervalSite 1 (n : ℤ) := rightSite hab
  let jSite : IntervalSite 1 (n : ℤ) := ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  set η₀ : Config 1 (n : ℤ) := fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) (n : ℤ)
  set E : Set (StackSpace 1 (n : ℤ)) :=
    {ω | stabilizeConfig 1 (n : ℤ) η₀ ω = fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)}
  have hE_meas : MeasurableSet E := measurableSet_holeEvent 1 (n : ℤ) (n : ℤ) (j : ℤ)
  have hdir_meas : ∀ d : TopplingDir, MeasurableSet {ω : StackSpace 1 (n : ℤ) | ω (nSite, 0) = d} :=
    fun d ↦ (measurable_pi_apply (nSite, 0) (MeasurableSet.singleton d) :
      MeasurableSet ((fun ω : StackSpace 1 (n : ℤ) ↦ ω (nSite, 0)) ⁻¹' {d}))
  have hpart :
      E = (E ∩ {ω | ω (nSite, 0) = .left}) ∪ (E ∩ {ω | ω (nSite, 0) = .right}) ∪
        (E ∩ {ω | ω (nSite, 0) = .both}) := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases ω (nSite, 0) <;> tauto
  have hdisj_LR : Disjoint (E ∩ {ω | ω (nSite, 0) = .left}) (E ∩ {ω | ω (nSite, 0) = .right}) := by
    rw [Set.disjoint_left]; intro ω h1 h2; exact TopplingDir.noConfusion (h1.2.symm.trans h2.2)
  have hdisj_LRB :
      Disjoint ((E ∩ {ω | ω (nSite, 0) = .left}) ∪ (E ∩ {ω | ω (nSite, 0) = .right}))
        (E ∩ {ω | ω (nSite, 0) = .both}) := by
    rw [Set.disjoint_left]
    rintro ω (h1 | h2) h3
    · exact TopplingDir.noConfusion (h1.2.symm.trans h3.2)
    · exact TopplingDir.noConfusion (h2.2.symm.trans h3.2)
  have hsplit : (stackMeasure 1 (n : ℤ)).real E =
      (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (nSite, 0) = .left}) +
      (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (nSite, 0) = .right}) +
      (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (nSite, 0) = .both}) := by
    conv_lhs => rw [hpart]
    rw [measureReal_union hdisj_LRB (hE_meas.inter (hdir_meas .both)),
      measureReal_union hdisj_LR (hE_meas.inter (hdir_meas .right))]
  have hzero_top : deltaConfig 1 (n : ℤ) ((n : ℤ) + 1) = 0 :=
    deltaConfig_eq_zero_of_notMem (by simp)
  have hcast_pred : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hL_eq : (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (nSite, 0) = .left}) =
      (1 / 3 : ℝ) * holeProb n j (n - 1) := by
    rw [stackMeasure_real_first_topple_hole (j := j) (by omega) .left]
    have hη : η₀ + TopplingDir.left.vec 1 (n : ℤ) nSite =
        fullConfig 1 (n : ℤ) + deltaConfig 1 (n : ℤ) ((n - 1 : ℕ) : ℤ) := by
      funext w
      simp only [η₀, TopplingDir.vec_left, Pi.add_apply, Pi.sub_apply, nSite, rightSite_val,
        hcast_pred]
      ring
    rw [hη, holeProb_eq_of_mem (by omega) (by omega) (by omega) hj1 hjn]
  have hR_eq : (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (nSite, 0) = .right}) = 0 := by
    rw [stackMeasure_real_first_topple_hole (j := j) (by omega) .right]
    have hη : η₀ + TopplingDir.right.vec 1 (n : ℤ) nSite = fullConfig 1 (n : ℤ) := by
      funext w
      simp only [η₀, TopplingDir.vec_right, Pi.add_apply, Pi.sub_apply, nSite, rightSite_val,
        hzero_top, Pi.zero_apply]
      ring
    have hemp : {ω₁ : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ) (fullConfig 1 (n : ℤ)) ω₁ =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} = ∅ := by
      ext ω₁
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hst := stabilizeState_of_isStable (isStable_fullConfig 1 (n : ℤ)) ω₁
      rw [stabilizeConfig_def, hst]
      exact fullConfig_ne_fullConfig_sub_delta jSite
    rw [hη, hemp, measureReal_empty, mul_zero]
  have hB_eq : (stackMeasure 1 (n : ℤ)).real (E ∩ {ω | ω (nSite, 0) = .both}) =
      (1 / 3 : ℝ) * (stackMeasure 1 (n : ℤ)).real
        {ω₁ | stabilizeConfig 1 (n : ℤ)
            (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (n : ℤ) +
              deltaConfig 1 (n : ℤ) ((n - 1 : ℕ) : ℤ)) ω₁ =
          fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} := by
    rw [stackMeasure_real_first_topple_hole (j := j) (by omega) .both]
    have hη : η₀ + TopplingDir.both.vec 1 (n : ℤ) nSite =
        fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (n : ℤ) +
          deltaConfig 1 (n : ℤ) ((n - 1 : ℕ) : ℤ) := by
      funext w
      simp only [η₀, TopplingDir.vec_both, Pi.add_apply, Pi.sub_apply, two_nsmul, nSite,
        rightSite_val, hzero_top, Pi.zero_apply, hcast_pred]
      ring
    rw [hη]
  rw [holeProb_eq_of_mem (by omega) (by omega) le_rfl hj1 hjn]
  change (stackMeasure 1 (n : ℤ)).real E = _
  rw [hsplit, hL_eq, hR_eq, add_zero, hB_eq]

/-- Boundary recurrence for `j < n`: conditioning on the first toppling at `n`. -/
theorem lemma_hole_recurrence_boundary_lt {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n) :
    holeProb n j n =
      (1 / 3 : ℝ) * holeProb n j (n - 1) + (1 / 3 : ℝ) * holeProb (n - 1) j (n - 1) := by
  rw [holeProb_boundary_split hn hj1 (le_of_lt hjn)]
  congr 2
  have hab : (1 : ℤ) ≤ n := by omega
  let nSite : IntervalSite 1 (n : ℤ) := rightSite hab
  let prevSite : IntervalSite 1 (n : ℤ) :=
    ⟨((n - 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let jSite : IntervalSite 1 (n : ℤ) := ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hij : prevSite.1 < nSite.1 := by dsimp [prevSite, nSite]; omega
  have hxj : jSite.1 < nSite.1 := by dsimp [jSite, nSite]; omega
  have hmp : MeasurePreserving
      (restrictStack (le_rfl : (1 : ℤ) ≤ 1) (pred_le_of_site nSite))
      (stackMeasure 1 (n : ℤ)) (stackMeasure 1 (nSite.1 - 1)) :=
    ⟨measurable_restrictStack _ _, map_restrictStack _ _⟩
  have hae_sub := hmp.quasiMeasurePreserving.ae
    (ae_isStable_stabilizeConfig 1 (nSite.1 - 1) (le_pred_of_lt_site hij)
      (fullConfig 1 (nSite.1 - 1) + deltaConfig 1 (nSite.1 - 1) prevSite.1))
  have hae :
      {ω₁ : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (n : ℤ) +
            deltaConfig 1 (n : ℤ) ((n - 1 : ℕ) : ℤ)) ω₁ =
        fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (j : ℤ)} =ᵐ[stackMeasure 1 (n : ℤ)]
      (restrictStack (le_rfl : (1 : ℤ) ≤ 1) (pred_le_of_site nSite)) ⁻¹'
        {ω' | stabilizeConfig 1 (nSite.1 - 1)
            (fullConfig 1 (nSite.1 - 1) + deltaConfig 1 (nSite.1 - 1) prevSite.1) ω' =
          fullConfig 1 (nSite.1 - 1) - deltaConfig 1 (nSite.1 - 1) jSite.1} := by
    filter_upwards [hae_sub] with ω₁ hstab'
    exact stabilizeConfig_vacant_add_delta_lt_eq_vacant_iff hij hxj ω₁ hstab'
  let prevSub : IntervalSite 1 (nSite.1 - 1) :=
    ⟨prevSite.1, Finset.mem_Icc.mpr ⟨by dsimp [prevSite]; omega, by dsimp [prevSite, nSite]; omega⟩⟩
  let jSub : IntervalSite 1 (nSite.1 - 1) :=
    ⟨jSite.1, Finset.mem_Icc.mpr ⟨by dsimp [jSite]; omega, by dsimp [jSite, nSite]; omega⟩⟩
  rw [measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_restrictStack _ _)
      (measurableSet_holeEvent 1 (nSite.1 - 1) prevSite.1 jSite.1),
    map_restrictStack, ← measureReal_def,
    stackMeasure_real_hole_eq_holeProb (le_pred_of_lt_site hij) prevSub jSub]
  have hlen : (nSite.1 - 1 - 1 + 1).toNat = n - 1 := by dsimp [nSite]; omega
  have hjpos : (jSub.1 - 1 + 1).toNat = j := by dsimp [jSub, jSite]; omega
  have hipos : (prevSub.1 - 1 + 1).toNat = n - 1 := by dsimp [prevSub, prevSite]; omega
  rw [hlen, hjpos, hipos]

/-- Boundary recurrence for `j = n`: conditioning on the first toppling at `n`. -/
theorem lemma_hole_recurrence_boundary_eq {n : ℕ} (hn : 2 ≤ n) :
    holeProb n n n =
      (1 / 3 : ℝ) * holeProb n n (n - 1) + (1 / 3 : ℝ) * sgrLeft (n - 1) (n - 1) := by
  rw [holeProb_boundary_split hn (by omega) le_rfl]
  congr 2
  have hab : (1 : ℤ) ≤ n := by omega
  let nSite : IntervalSite 1 (n : ℤ) := rightSite hab
  let prevSite : IntervalSite 1 (n : ℤ) :=
    ⟨((n - 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hij : prevSite.1 < nSite.1 := by dsimp [prevSite, nSite]; omega
  have hmp : MeasurePreserving
      (restrictStack (le_rfl : (1 : ℤ) ≤ 1) (pred_le_of_site nSite))
      (stackMeasure 1 (n : ℤ)) (stackMeasure 1 (nSite.1 - 1)) :=
    ⟨measurable_restrictStack _ _, map_restrictStack _ _⟩
  have hae_sub := hmp.quasiMeasurePreserving.ae
    (ae_isStable_stabilizeConfig 1 (nSite.1 - 1) (le_pred_of_lt_site hij)
      (fullConfig 1 (nSite.1 - 1) + deltaConfig 1 (nSite.1 - 1) prevSite.1))
  have hae :
      {ω₁ : StackSpace 1 (n : ℤ) |
        stabilizeConfig 1 (n : ℤ)
          (fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (n : ℤ) +
            deltaConfig 1 (n : ℤ) ((n - 1 : ℕ) : ℤ)) ω₁ =
        fullConfig 1 (n : ℤ) - deltaConfig 1 (n : ℤ) (n : ℤ)} =ᵐ[stackMeasure 1 (n : ℤ)]
      (restrictStack (le_rfl : (1 : ℤ) ≤ 1) (pred_le_of_site nSite)) ⁻¹'
        {ω' | stabilizeConfig 1 (nSite.1 - 1)
            (fullConfig 1 (nSite.1 - 1) + deltaConfig 1 (nSite.1 - 1) prevSite.1) ω' =
            fullConfig 1 (nSite.1 - 1) ∧
          leftExits (le_pred_of_lt_site hij) ω'
            (stabilizeOdom 1 (nSite.1 - 1)
              (fullConfig 1 (nSite.1 - 1) + deltaConfig 1 (nSite.1 - 1) prevSite.1) ω') = 1 ∧
          rightExits (le_pred_of_lt_site hij) ω'
            (stabilizeOdom 1 (nSite.1 - 1)
              (fullConfig 1 (nSite.1 - 1) + deltaConfig 1 (nSite.1 - 1) prevSite.1) ω') = 0} := by
    filter_upwards [hae_sub] with ω₁ hstab'
    exact stabilizeConfig_vacant_add_delta_lt_eq_self_iff hij ω₁ hstab'
  rw [measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_restrictStack _ _)
      (measurableSet_sgrLeftEvent (le_pred_of_lt_site hij) prevSite.1),
    map_restrictStack, ← measureReal_def,
    stackMeasure_real_exits_eq_sgrLeft (le_pred_of_lt_site hij)
      (by dsimp [prevSite]; omega) (by dsimp [prevSite, nSite]; omega)]
  have hlen : (nSite.1 - 1 - 1 + 1).toNat = n - 1 := by dsimp [nSite]; omega
  have hpos : (prevSite.1 - 1 + 1).toNat = n - 1 := by dsimp [prevSite]; omega
  rw [hlen, hpos]

/-- Combined boundary recurrence for hole probabilities at `i = n`. -/
theorem lemma_hole_recurrence_boundary {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    holeProb n j n =
      if j < n then
        (1 / 3 : ℝ) * holeProb n j (n - 1) + (1 / 3 : ℝ) * holeProb (n - 1) j (n - 1)
      else
        (1 / 3 : ℝ) * holeProb n n (n - 1) + (1 / 3 : ℝ) * sgrLeft (n - 1) (n - 1) := by
  split_ifs with hlt
  · exact lemma_hole_recurrence_boundary_lt hn hj1 hlt
  · have hjeq : j = n := by omega
    subst hjeq
    exact lemma_hole_recurrence_boundary_eq hn

end HoleRecurrence

/-! ### 3. Uniformity of the Hole -/

section HoleUniformity

/-- Candidate closed-form formula `g_n(i) = 2i(n - i + 1) / (n(n + 1)(n + 2))`. -/
private noncomputable def holeFormula (n i : ℕ) : ℝ :=
  (2 * (i : ℝ) * ((n - i + 1 : ℕ) : ℝ)) /
    ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))

private theorem holeFormula_self {n : ℕ} (hn : 1 ≤ n) :
    holeFormula n n = 2 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
  dsimp only [holeFormula]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsub : n - n + 1 = 1 := by omega
  rw [hsub]
  push_cast
  field_simp

/-- Telescoping sum identity used in verifying the bulk recurrence for `holeFormula`. -/
private theorem sum_holeFormula_telescope {n k : ℕ} (hk : k < n) :
    ∑ x ∈ Finset.Icc 1 k,
        (2 : ℝ) / (((n - x + 1 : ℕ) : ℝ) * ((n - x + 2 : ℕ) : ℝ)) =
      2 / ((n - k + 1 : ℕ) : ℝ) - 2 / ((n + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih (by omega)]
    set m : ℕ := n - (k + 1)
    have h1 : n - k + 1 = m + 2 := by omega
    have h2 : n - (k + 1) + 1 = m + 1 := by omega
    have h3 : n - (k + 1) + 2 = m + 2 := by omega
    rw [h1, h2, h3]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hm1 hm2 hn1 ⊢
    field_simp; ring

private theorem holeFormula_boundary_lt {n : ℕ} (hn : 2 ≤ n) :
    holeFormula n n =
      (1 / 3 : ℝ) * holeFormula n (n - 1) + (1 / 3 : ℝ) * holeFormula (n - 1) (n - 1) := by
  rw [holeFormula_self (by omega), holeFormula_self (by omega)]
  dsimp only [holeFormula]
  set m : ℕ := n - 1
  have hm_pos : 0 < m := by omega
  have hn_eq : n = m + 1 := by omega
  have hsub : n - m + 1 = 2 := by omega
  rw [hsub, hn_eq]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hm1 hm2 hm3 ⊢
  field_simp; ring

private theorem holeFormula_boundary_eq {n : ℕ} (hn : 2 ≤ n) :
    holeFormula n n =
      (1 / 3 : ℝ) * holeFormula n (n - 1) + (1 / 3 : ℝ) * sgrLeft (n - 1) (n - 1) := by
  rw [prop_sgr_left (by omega : 1 ≤ n - 1) (by omega) le_rfl]
  have hsgr :
      ((((n - 1) - (n - 1) + 1 : ℕ) : ℝ) * (((n - 1) - (n - 1) + 2 : ℕ) : ℝ)) /
          ((((n - 1) + 1 : ℕ) : ℝ) * (((n - 1) + 2 : ℕ) : ℝ)) =
        holeFormula (n - 1) (n - 1) := by
    rw [holeFormula_self (by omega)]
    have h1 : (n - 1) - (n - 1) + 1 = 1 := by omega
    have h2 : (n - 1) - (n - 1) + 2 = 2 := by omega
    rw [h1, h2]
    push_cast; ring
  rw [hsgr]
  exact holeFormula_boundary_lt hn

private theorem holeFormula_bulk {n i j : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    holeFormula n i =
      sgrRight (n - 1) i * holeFormula n n +
      (∑ x ∈ Finset.Icc 1 (j - 1),
        holeFormula (n - 1) i * holeFormula (n - x) (n - x)) +
      holeFormula (n - 1) i * sgrRight (n - j) (n - j) := by
  have hsum :
      ∑ x ∈ Finset.Icc 1 (j - 1),
          holeFormula (n - 1) i * holeFormula (n - x) (n - x) =
        holeFormula (n - 1) i *
          (2 / ((n - j + 2 : ℕ) : ℝ) - 2 / ((n + 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]
    congr 1
    have hcongr :
        ∑ x ∈ Finset.Icc 1 (j - 1), holeFormula (n - x) (n - x) =
          ∑ x ∈ Finset.Icc 1 (j - 1),
            (2 : ℝ) / (((n - x + 1 : ℕ) : ℝ) * ((n - x + 2 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_Icc.mp hx
      exact holeFormula_self (by omega)
    rw [hcongr, sum_holeFormula_telescope (by omega : j - 1 < n)]
    have hidx : n - (j - 1) + 1 = n - j + 2 := by omega
    rw [hidx]
  have hsgr_nj : sgrRight (n - j) (n - j) =
      ((n - j : ℕ) : ℝ) / ((n - j + 2 : ℕ) : ℝ) := by
    by_cases hjeq : j = n
    · subst hjeq; simp
    · rw [prop_sgr_right (by omega : 1 ≤ n - j) (by omega) le_rfl]
      have h1 : ((n - j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((n - j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
  rw [hsum, hsgr_nj, prop_sgr_right (by omega : 1 ≤ n - 1) hi1 (by omega : i ≤ n - 1),
    holeFormula_self (by omega)]
  have hcomb :
      holeFormula (n - 1) i * (2 / ((n - j + 2 : ℕ) : ℝ) - 2 / ((n + 1 : ℕ) : ℝ)) +
        holeFormula (n - 1) i * (((n - j : ℕ) : ℝ) / ((n - j + 2 : ℕ) : ℝ)) =
      holeFormula (n - 1) i * (((n - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [← mul_add]
    congr 1
    have hden1 : ((n - j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    push_cast at hden1 hden2 ⊢
    rw [hsub]
    field_simp; ring
  rw [add_assoc, hcomb]
  dsimp only [holeFormula]
  have h1 : (n - 1) + 1 = n := by omega
  have h2 : (n - 1) + 2 = n + 1 := by omega
  have h3 : (n - 1) - i + 1 = n - i := by omega
  rw [h1, h2, h3]
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hsub_i : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hin)
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1p_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2p_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hn1p_ne hn2p_ne ⊢
  rw [hsub1] at hn1_ne ⊢
  rw [hsub_i]
  field_simp; ring

private theorem holeProb_eq_holeFormula :
    ∀ n : ℕ, 1 ≤ n → ∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
      holeProb n j i = holeFormula n i := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      intro i j hi1 hin hj1 hjn
      have hi : i = 1 := by omega
      have hj : j = 1 := by omega
      subst hi; subst hj
      rw [holeProb_one]
      dsimp only [holeFormula]
      norm_num
    · have hn2 : 2 ≤ n := by omega
      have hbulk_eq : ∀ i j, 1 ≤ i → i < n → 1 ≤ j → j ≤ n →
          holeProb n j i - holeFormula n i =
            sgrRight (n - 1) i * (holeProb n j n - holeFormula n n) := by
        intro i j hi1 hin hj1 hjn
        have hsum_ih :
            ∑ x ∈ Finset.Icc 1 (j - 1),
                holeProb (n - 1) x i * holeProb (n - x) (j - x) (n - x) =
              ∑ x ∈ Finset.Icc 1 (j - 1),
                holeFormula (n - 1) i * holeFormula (n - x) (n - x) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' := Finset.mem_Icc.mp hx
          rw [ih (n - 1) (by omega) (by omega) i x hi1 (by omega) hx'.1 (by omega),
            ih (n - x) (by omega) (by omega) (n - x) (j - x) (by omega) le_rfl (by omega)
              (by omega)]
        have hlast_ih :
            holeProb (n - 1) j i * sgrRight (n - j) (n - j) =
              holeFormula (n - 1) i * sgrRight (n - j) (n - j) := by
          by_cases hjeq : j = n
          · subst hjeq; simp
          · rw [ih (n - 1) (by omega) (by omega) i j hi1 (by omega) hj1 (by omega)]
        have hrec_h := lemma_hole_recurrence_bulk hn2 hi1 hin hj1 hjn
        have hrec_g := holeFormula_bulk hn2 hi1 hin hj1 hjn
        rw [hsum_ih, hlast_ih] at hrec_h
        linarith
      have htop_eq : ∀ j, 1 ≤ j → j ≤ n → holeProb n j n = holeFormula n n := by
        intro j hj1 hjn
        have hbd_diff :
            holeProb n j n - holeFormula n n =
              (1 / 3 : ℝ) * (holeProb n j (n - 1) - holeFormula n (n - 1)) := by
          by_cases hlt : j < n
          · have hbh := lemma_hole_recurrence_boundary_lt hn2 hj1 hlt
            have hbg := holeFormula_boundary_lt hn2
            rw [ih (n - 1) (by omega) (by omega) (n - 1) j (by omega) le_rfl hj1 (by omega)] at hbh
            linarith
          · have hjeq : j = n := by omega
            subst hjeq
            have hbh := lemma_hole_recurrence_boundary_eq hn2
            have hbg := holeFormula_boundary_eq hn2
            linarith
        have hprev_diff := hbulk_eq (n - 1) j (by omega) (by omega) hj1 hjn
        have hsgr_lt : sgrRight (n - 1) (n - 1) / 3 < 1 := by
          rw [prop_sgr_right (by omega : 1 ≤ n - 1) (by omega) le_rfl]
          have hden : (0 : ℝ) < (((n - 1) + 1 : ℕ) : ℝ) * (((n - 1) + 2 : ℕ) : ℝ) := by positivity
          have hlt1 : (((n - 1 : ℕ) : ℝ) * (((n - 1) + 1 : ℕ) : ℝ)) /
              ((((n - 1) + 1 : ℕ) : ℝ) * (((n - 1) + 2 : ℕ) : ℝ)) < 1 := by
            rw [div_lt_one hden]
            push_cast
            nlinarith
          linarith
        nlinarith
      intro i j hi1 hin hj1 hjn
      by_cases hieq : i = n
      · subst hieq; exact htop_eq j hj1 hjn
      · have hdiff := hbulk_eq i j hi1 (by omega) hj1 hjn
        rw [htop_eq j hj1 hjn, sub_self, mul_zero, sub_eq_zero] at hdiff
        exact hdiff

/-- Closed-form uniformity formula for `holeProb n j i`: independent of `j`,
`holeProb n j i = 2i(n - i + 1) / (n(n + 1)(n + 2))`. -/
theorem prop_hole_uniformity_formula {n i j : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    holeProb n j i =
      (2 * (i : ℝ) * ((n - i + 1 : ℕ) : ℝ)) /
        ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) :=
  holeProb_eq_holeFormula n hn i j hi1 hin hj1 hjn

/-- Uniformity ratio identity: `holeProb n j i = sgrBoth n i / n` for all `1 ≤ i, j ≤ n`. -/
theorem prop_hole_uniformity_div {n i j : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    holeProb n j i = sgrBoth n i / (n : ℝ) := by
  rw [prop_hole_uniformity_formula hn hi1 hin hj1 hjn, prop_sgr_both hn hi1 hin]
  ring

/-- **Uniformity of the Hole**: for all `n ≥ 1` and `1 ≤ i, j ≤ n`, `holeProb n j i` is
independent of `j` and equals both `sgrBoth n i / n` and `2i(n - i + 1) / (n(n + 1)(n + 2))`. -/
theorem prop_hole_uniformity {n i j : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    holeProb n j i = sgrBoth n i / (n : ℝ) ∧
    holeProb n j i =
      (2 * (i : ℝ) * ((n - i + 1 : ℕ) : ℝ)) /
        ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) :=
  ⟨prop_hole_uniformity_div hn hi1 hin hj1 hjn, prop_hole_uniformity_formula hn hi1 hin hj1 hjn⟩

end HoleUniformity

end Papers.arxiv_2603_16304
