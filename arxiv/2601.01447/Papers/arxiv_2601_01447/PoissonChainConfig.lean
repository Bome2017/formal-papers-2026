module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ParabolicDrift
public import Papers.arxiv_2601_01447.OrderedJumpChain
public import TauCeti.Probability.PointProcess.Poisson.Finite

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Poisson Jump-Configuration Measurability and Full Support on Good Chains

Joint measurability of `ChainAvoidsHitting` and `GoodConfigSet`, finite-Poisson-law support on
`GoodConfigSet`, and identification of `G(X^u_{T ∧ τ^u})` with `evalConfig` on good configurations
(Section 3, Lemma 4, lines 366–375) for Platon Promyslov's *"On the integro-differential equation
arising in the ruin problem for annuity payment models"* (`arXiv:2601.01447`).

## Main declarations

* `Papers.«arxiv-2601.01447».GoodConfigSet`: measurable good configuration set avoiding diffusion
  ruin times at jump epochs, with `measurableSet_goodConfigSet`.
* `Papers.«arxiv-2601.01447».ae_goodConfigSet_finitePoissonLaw`: almost-everywhere support of
  `finitePoissonLaw` on `GoodConfigSet`.
* `Papers.«arxiv-2601.01447».stopped_reserveProcess_eq_evalConfig_of_mem_goodConfigSet`: pathwise
  identification of $G(X^u_{T \wedge \tau^u})$ with `evalConfig` on `GoodConfigSet`.

## Source correspondence

* Section 3 (Lemma 4, lines 366–375): `GoodConfigSet`, `measurableSet_goodConfigSet`,
  `ae_goodConfigSet_finitePoissonLaw`, `stopped_reserveProcess_eq_evalConfig_of_mem_goodConfigSet`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

section PoissonChainConfig

private lemma chainAvoidsHitting_nil_iff {Ω' : Type*} (p : AnnuityParams) (W : ℝ≥0 → Ω' → ℝ)
    (s₀ : ℝ≥0) (x₀ : ℝ) (ω : Ω') :
    ChainAvoidsHitting p W s₀ x₀ [] ω ↔ True := Iff.rfl

private lemma chainAvoidsHitting_cons_iff' {Ω' : Type*} (p : AnnuityParams) (W : ℝ≥0 → Ω' → ℝ)
    (s₀ r : ℝ≥0) (x₀ y : ℝ) (rest : List (ℝ≥0 × ℝ)) (ω : Ω') :
    ChainAvoidsHitting p W s₀ x₀ ((r, y) :: rest) ω ↔
      (r : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W s₀ x₀ ω ∧
        ChainAvoidsHitting p W r (shiftedReserveHat p W s₀ x₀ r ω + y) rest ω := Iff.rfl

private lemma isStrictJumpChain_nil_iff (s₀ T : ℝ≥0) :
    IsStrictJumpChain s₀ T [] ↔ s₀ ≤ T := Iff.rfl

private lemma isStrictJumpChain_cons_iff (s₀ T r : ℝ≥0) (y : ℝ) (rest : List (ℝ≥0 × ℝ)) :
    IsStrictJumpChain s₀ T ((r, y) :: rest) ↔
      s₀ < r ∧ 0 < y ∧ IsStrictJumpChain r T rest := Iff.rfl

/-! ### 1. Joint Measurability of `ChainAvoidsHitting` and `GoodConfigSet` -/

private lemma measurableSet_le_and_ne_stoppedDiffRuinTime_of_continuous
    {Ω' : Type*} [MeasurableSpace Ω'] (p : AnnuityParams) {W : ℝ≥0 → Ω' → ℝ}
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω', Continuous (W · ω')) :
    MeasurableSet {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W q.1.1 q.2.1 q.2.2} := by
  let S_lt := {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' |
    q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) < stoppedDiffRuinTime p W q.1.1 q.2.1 q.2.2}
  have hS_lt : MeasurableSet S_lt :=
    measurableSet_le_and_lt_stoppedDiffRuinTime_of_continuous p hW_meas hW_cont
  have hiff (s₀ r : ℝ≥0) (x : ℝ) (ω' : Ω') (hsr : s₀ ≤ r) :
      (r : WithTop ℝ≥0) = stoppedDiffRuinTime p W s₀ x ω' ↔
        ((s₀, r), x, ω') ∉ S_lt ∧
          ∀ q : ℚ≥0, s₀ ≤ (q : ℝ≥0) → (q : ℝ≥0) < r → ((s₀, (q : ℝ≥0)), x, ω') ∈ S_lt := by
    constructor
    · intro heq
      refine ⟨fun hmem ↦ (heq ▸ hmem.2).false, fun q hsq hqr ↦ ⟨hsq, ?_⟩⟩
      rw [← heq]; exact WithTop.coe_lt_coe.mpr hqr
    · rintro ⟨hnot, hrat⟩
      have hle : stoppedDiffRuinTime p W s₀ x ω' ≤ (r : WithTop ℝ≥0) :=
        le_of_not_gt fun hgt ↦ hnot ⟨hsr, hgt⟩
      have hge : (r : WithTop ℝ≥0) ≤ stoppedDiffRuinTime p W s₀ x ω' := by
        by_contra hlt; push Not at hlt
        cases hτ : stoppedDiffRuinTime p W s₀ x ω' with
        | top => exact absurd (hτ ▸ hlt) (not_lt_of_gt (WithTop.coe_lt_top r))
        | coe u =>
          rw [hτ, WithTop.coe_lt_coe] at hlt
          have hsu : s₀ ≤ u := WithTop.coe_le_coe.mp (hτ ▸ stoppedDiffRuinTime_ge p W s₀ x ω')
          obtain ⟨q, hq_btwn⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
          have hq_nn : 0 ≤ q := by exact_mod_cast (NNReal.coe_nonneg u).trans hq_btwn.1.le
          let q₀ : ℚ≥0 := ⟨q, hq_nn⟩
          have hu_lt_q₀ : u < (q₀ : ℝ≥0) := NNReal.coe_lt_coe.mp hq_btwn.1
          have hq₀_lt_r : (q₀ : ℝ≥0) < r := NNReal.coe_lt_coe.mp hq_btwn.2
          have hmem := hrat q₀ (hsu.trans hu_lt_q₀.le) hq₀_lt_r
          dsimp only [S_lt] at hmem
          rw [mem_ofPred_eq, hτ, WithTop.coe_lt_coe] at hmem
          exact hu_lt_q₀.not_ge hmem.2.le
      exact le_antisymm hge hle
  have heq : {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W q.1.1 q.2.1 q.2.2} =
      {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' | q.1.1 ≤ q.1.2} ∩
        (S_lt ∪ ⋃ r : ℚ≥0,
          {q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' | q.1.1 ≤ (r : ℝ≥0) ∧ (r : ℝ≥0) < q.1.2} ∩
            {q | ((q.1.1, (r : ℝ≥0)), q.2.1, q.2.2) ∉ S_lt}) := by
    ext ⟨⟨s₀, r⟩, x, ω'⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_iUnion]
    refine and_congr_right fun hsr ↦ ?_
    rw [ne_iff_lt_or_gt]
    constructor
    · rintro (hlt | hgt)
      · exact Or.inl ⟨hsr, hlt⟩
      · exact Or.inr (by
          by_contra hall; push Not at hall
          have heq' : (r : WithTop ℝ≥0) = stoppedDiffRuinTime p W s₀ x ω' :=
            (hiff s₀ r x ω' hsr).mpr ⟨fun hmem ↦ (hgt.trans hmem.2).false,
              fun q hsq hqr ↦ hall q ⟨hsq, hqr⟩⟩
          exact (heq' ▸ hgt).false)
    · rintro (hmem | ⟨q, ⟨hsq, hqr⟩, hnot⟩)
      · exact Or.inl hmem.2
      · by_cases hmem : ((s₀, r), x, ω') ∈ S_lt
        · exact Or.inl hmem.2
        · refine Or.inr ?_
          by_contra hge; push Not at hge
          have heq' : (r : WithTop ℝ≥0) = stoppedDiffRuinTime p W s₀ x ω' :=
            le_antisymm hge (le_of_not_gt fun hlt ↦ hmem ⟨hsr, hlt⟩)
          exact hnot (((hiff s₀ r x ω' hsr).mp heq').2 q hsq hqr)
  rw [heq]
  have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  refine (measurableSet_le (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst)).inter (hS_lt.union (MeasurableSet.iUnion fun r ↦ ?_))
  refine ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst))).inter ?_
  have hproj :
      Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ × Ω' ↦ ((q.1.1, (r : ℝ≥0)), q.2.1, q.2.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
  exact hproj hS_lt.compl

private lemma measurableSet_chainAvoidsHitting_of_continuous {Ω' : Type*} [MeasurableSpace Ω']
    (p : AnnuityParams) {W : ℝ≥0 → Ω' → ℝ} (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω', Continuous (W · ω')) :
    ∀ n : ℕ, MeasurableSet
      {q : (ℝ≥0 × ℝ) × (Fin n → ℝ≥0) × (Fin n → ℝ) × Ω' |
        (∀ i : Fin n, q.1.1 ≤ q.2.1 i) ∧ Monotone q.2.1 ∧
          ChainAvoidsHitting p W q.1.1 q.1.2
            (List.ofFn fun i : Fin n ↦ (q.2.1 i, q.2.2.1 i)) q.2.2.2}
  | 0 => by
    have heq : {q : (ℝ≥0 × ℝ) × (Fin 0 → ℝ≥0) × (Fin 0 → ℝ) × Ω' |
        (∀ i : Fin 0, q.1.1 ≤ q.2.1 i) ∧ Monotone q.2.1 ∧
          ChainAvoidsHitting p W q.1.1 q.1.2
            (List.ofFn fun i : Fin 0 ↦ (q.2.1 i, q.2.2.1 i)) q.2.2.2} = univ := by
      ext q
      rw [mem_ofPred_eq, List.ofFn_zero, chainAvoidsHitting_nil_iff]
      simp [Monotone]
    rw [heq]; exact MeasurableSet.univ
  | n + 1 => by
    have hY_meas := measurable_shiftedReserveHat_of_continuous p hW_meas hW_cont
    have hne_set := measurableSet_le_and_ne_stoppedDiffRuinTime_of_continuous p hW_meas hW_cont
    let step : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ) × Ω' →
        (ℝ≥0 × ℝ) × (Fin n → ℝ≥0) × (Fin n → ℝ) × Ω' :=
      fun q ↦ ((q.2.1 0, shiftedReserveHat p W q.1.1 q.1.2 (q.2.1 0) q.2.2.2 + q.2.2.1 0),
        ((fun i : Fin n ↦ q.2.1 i.succ), ((fun i : Fin n ↦ q.2.2.1 i.succ), q.2.2.2)))
    have hstep_meas : Measurable step := by
      refine Measurable.prodMk ?_ ?_
      · refine Measurable.prodMk
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)) ?_
        have hY0 : Measurable (fun q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ) × Ω' ↦
            shiftedReserveHat p W q.1.1 q.1.2 (q.2.1 0) q.2.2.2) :=
          hY_meas.comp
            (f := fun q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ) × Ω' ↦
              ((q.1.1, q.2.1 0), (q.1.2, q.2.2.2)))
            (((measurable_fst.comp measurable_fst).prodMk
              ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).prodMk
              ((measurable_snd.comp measurable_fst).prodMk
                (measurable_snd.comp (measurable_snd.comp measurable_snd))))
        exact hY0.add ((measurable_pi_apply 0).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      · exact (measurable_pi_iff.mpr fun i ↦
            (measurable_pi_apply i.succ).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_iff.mpr fun i ↦
            (measurable_pi_apply i.succ).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have heq : {q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ) × Ω' |
        (∀ i : Fin (n + 1), q.1.1 ≤ q.2.1 i) ∧ Monotone q.2.1 ∧
          ChainAvoidsHitting p W q.1.1 q.1.2
            (List.ofFn fun i : Fin (n + 1) ↦ (q.2.1 i, q.2.2.1 i)) q.2.2.2} =
        {q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ) × Ω' |
          q.1.1 ≤ q.2.1 0 ∧
            (q.2.1 0 : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W q.1.1 q.1.2 q.2.2.2} ∩
          (step ⁻¹' {q' : (ℝ≥0 × ℝ) × (Fin n → ℝ≥0) × (Fin n → ℝ) × Ω' |
            (∀ i : Fin n, q'.1.1 ≤ q'.2.1 i) ∧ Monotone q'.2.1 ∧
              ChainAvoidsHitting p W q'.1.1 q'.1.2
                (List.ofFn fun i : Fin n ↦ (q'.2.1 i, q'.2.2.1 i)) q'.2.2.2}) := by
      ext q
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, List.ofFn_succ,
        chainAvoidsHitting_cons_iff', step]
      constructor
      · rintro ⟨hall, hmono, hne, hch⟩
        refine ⟨⟨hall 0, hne⟩, fun i ↦ hmono (Fin.zero_le i.succ),
          fun i j hij ↦ hmono (Fin.succ_le_succ_iff.mpr hij), hch⟩
      · rintro ⟨⟨h0, hne⟩, hall', hmono', hch⟩
        refine ⟨fun i ↦ Fin.cases h0 (fun j ↦ h0.trans (hall' j)) i, ?_, hne, hch⟩
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · intro _
          exact Fin.cases le_rfl (fun j' ↦ hall' j') j
        · refine Fin.cases ?_ (fun j' hij ↦ hmono' (Fin.succ_le_succ_iff.mp hij)) j
          intro hij
          exact absurd hij (Nat.not_succ_le_zero _)
    rw [heq]
    refine MeasurableSet.inter ?_ (hstep_meas (measurableSet_chainAvoidsHitting_of_continuous p
      hW_meas hW_cont n))
    have hproj : Measurable (fun q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) × (Fin (n + 1) → ℝ) × Ω' ↦
        ((q.1.1, q.2.1 0), (q.1.2, q.2.2.2))) :=
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact hproj hne_set

/-- Good jump configurations `(ξ, γ)` on `(0, T] × (0, ∞)` with distinct jump times and jump
epochs avoiding diffusion ruin times. -/
@[expose] def GoodConfigSet (p : AnnuityParams) (T : ℝ≥0) (u : ℝ) :
    Set (Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ)) :=
  {q | q.1 ∈ GoodJumpMeasure ∧
    let n := jumpCard q.1
    let t : Fin n → ℝ≥0 := fun i ↦ (goodJumpPt q.1 i.val).1
    let y : Fin n → ℝ := fun i ↦ (goodJumpPt q.1 i.val).2
    (∀ i : Fin n, 0 < t i ∧ t i ≤ T) ∧
    (∀ i : Fin n, 0 < y i) ∧
    Function.Injective t ∧
    ChainAvoidsHitting p (pathToReal T) 0 u
      (List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), y (Tuple.sort t i))) q.2}

theorem mem_goodConfigSet_iff (p : AnnuityParams) (T : ℝ≥0) (u : ℝ)
    (q : Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ)) :
    q ∈ GoodConfigSet p T u ↔
      q.1 ∈ GoodJumpMeasure ∧
        let n := jumpCard q.1
        let t : Fin n → ℝ≥0 := fun i ↦ (goodJumpPt q.1 i.val).1
        let y : Fin n → ℝ := fun i ↦ (goodJumpPt q.1 i.val).2
        (∀ i : Fin n, 0 < t i ∧ t i ≤ T) ∧
        (∀ i : Fin n, 0 < y i) ∧
        Function.Injective t ∧
        ChainAvoidsHitting p (pathToReal T) 0 u
          (List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), y (Tuple.sort t i))) q.2 := Iff.rfl

private lemma measurableSet_goodTupleSet (p : AnnuityParams) (T : ℝ≥0) (u : ℝ) (n : ℕ) :
    MeasurableSet {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
      (∀ i : Fin n, 0 < q.1 i ∧ q.1 i ≤ T) ∧
      (∀ i : Fin n, 0 < q.2.1 i) ∧
      Function.Injective q.1 ∧
      ChainAvoidsHitting p (pathToReal T) 0 u
        (List.ofFn fun i : Fin n ↦ (q.1 (Tuple.sort q.1 i), q.2.1 (Tuple.sort q.1 i))) q.2.2} := by
  classical
  have h1 : MeasurableSet {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
      ∀ i : Fin n, 0 < q.1 i ∧ q.1 i ≤ T} := by
    have heq : {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
        ∀ i : Fin n, 0 < q.1 i ∧ q.1 i ≤ T} =
        ⋂ i : Fin n, {q | 0 < q.1 i} ∩ {q | q.1 i ≤ T} := by
      ext q; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)).inter
        (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_const)
  have h2 : MeasurableSet {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
      ∀ i : Fin n, 0 < q.2.1 i} := by
    have heq : {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
        ∀ i : Fin n, 0 < q.2.1 i} = ⋂ i : Fin n, {q | 0 < q.2.1 i} := by
      ext q; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have h3 : MeasurableSet {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
      Function.Injective q.1} := by
    have heq : {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) | Function.Injective q.1} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {q | q.1 i ≠ q.1 j} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, Function.Injective]
      exact ⟨fun h i j hij heq' ↦ hij (h heq'), fun h i j heq' ↦
        by_contra fun hij ↦ h i j hij heq'⟩
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_fst)).compl
  have h4 : MeasurableSet {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
      ChainAvoidsHitting p (pathToReal T) 0 u
        (List.ofFn fun i : Fin n ↦ (q.1 (Tuple.sort q.1 i), q.2.1 (Tuple.sort q.1 i))) q.2.2} := by
    have hch := measurableSet_chainAvoidsHitting_of_continuous p
      (measurable_pathToReal T) (continuous_pathToReal T) n
    have heq : {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
        ChainAvoidsHitting p (pathToReal T) 0 u
          (List.ofFn fun i : Fin n ↦ (q.1 (Tuple.sort q.1 i), q.2.1 (Tuple.sort q.1 i))) q.2.2} =
        ⋃ τ : Equiv.Perm (Fin n),
          {q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) | Tuple.sort q.1 = τ} ∩
          {q | (∀ i : Fin n, (0 : ℝ≥0) ≤ q.1 (τ i)) ∧ Monotone (fun i ↦ q.1 (τ i)) ∧
            ChainAvoidsHitting p (pathToReal T) 0 u
              (List.ofFn fun i : Fin n ↦ (q.1 (τ i), q.2.1 (τ i))) q.2.2} := by
      ext q
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        refine ⟨Tuple.sort q.1, rfl, fun _ ↦ zero_le, Tuple.monotone_sort q.1, h⟩
      · rintro ⟨τ, hτ, _, _, h⟩
        simpa only [hτ] using h
    rw [heq]
    refine MeasurableSet.iUnion fun τ ↦ ?_
    refine (measurable_fst (measurableSet_tupleSort_eq n τ)).inter ?_
    have hproj : Measurable (fun q : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) ↦
        (((0 : ℝ≥0), u), ((fun i : Fin n ↦ q.1 (τ i)), ((fun i : Fin n ↦ q.2.1 (τ i)), q.2.2)))) :=
      measurable_const.prodMk
        ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (τ i)).comp measurable_fst).prodMk
          ((measurable_pi_iff.mpr fun i ↦
            (measurable_pi_apply (τ i)).comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd)))
    exact hproj hch
  exact h1.inter (h2.inter (h3.inter h4))

theorem measurableSet_goodConfigSet (p : AnnuityParams) (T : ℝ≥0) (u : ℝ) :
    MeasurableSet (GoodConfigSet p T u) := by
  have heq : GoodConfigSet p T u = ⋃ n : ℕ,
      {q : Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ) | q.1 ∈ GoodJumpMeasure ∧ jumpCard q.1 = n} ∩
        ((fun q : Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ) ↦
          ((fun i : Fin n ↦ (goodJumpPt q.1 i.val).1),
            ((fun i : Fin n ↦ (goodJumpPt q.1 i.val).2), q.2))) ⁻¹'
          {z : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
            (∀ i : Fin n, 0 < z.1 i ∧ z.1 i ≤ T) ∧
            (∀ i : Fin n, 0 < z.2.1 i) ∧
            Function.Injective z.1 ∧
            ChainAvoidsHitting p (pathToReal T) 0 u
              (List.ofFn fun i : Fin n ↦ (z.1 (Tuple.sort z.1 i), z.2.1 (Tuple.sort z.1 i)))
              z.2.2}) := by
    ext ⟨ξ, γ⟩
    simp only [mem_goodConfigSet_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hmem, h1, h2, h3, h4⟩
      exact ⟨jumpCard ξ, ⟨hmem, rfl⟩, h1, h2, h3, h4⟩
    · rintro ⟨n, ⟨hmem, rfl⟩, h1, h2, h3, h4⟩
      exact ⟨hmem, h1, h2, h3, h4⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  refine ((measurable_fst measurableSet_goodJumpMeasure).inter
    (measurableSet_eq_fun (measurable_jumpCard.comp measurable_fst) measurable_const)).inter ?_
  have hproj : Measurable (fun q : Measure (ℝ≥0 × ℝ) × C(unitInterval, ℝ) ↦
      ((fun i : Fin n ↦ (goodJumpPt q.1 i.val).1),
        ((fun i : Fin n ↦ (goodJumpPt q.1 i.val).2), q.2))) :=
    Measurable.prodMk
      (measurable_pi_iff.mpr fun i : Fin n ↦
        measurable_fst.comp ((measurable_goodJumpPt i.val).comp measurable_fst))
      (Measurable.prodMk
        (measurable_pi_iff.mpr fun i : Fin n ↦
          measurable_snd.comp ((measurable_goodJumpPt i.val).comp measurable_fst))
        measurable_snd)
  exact hproj (measurableSet_goodTupleSet p T u n)

/-! ### 2. Finite-Poisson-Law Support on `GoodConfigSet` -/

theorem isProbabilityMeasure_scaled_nnvolume_Ioc {T : ℝ≥0} (hT : 0 < T) :
    IsProbabilityMeasure ((T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T))) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hT.ne') ENNReal.coe_ne_top

private lemma sigmaFinite_nnvolume : SigmaFinite nnvolume :=
  ⟨⟨⟨fun n : ℕ ↦ Iic (n : ℝ≥0), fun _ ↦ mem_univ _, fun n ↦ by
      rw [nnvolume_Iic]; exact ENNReal.coe_lt_top,
    iUnion_eq_univ_iff.mpr fun x ↦ ⟨⌈(x : ℝ)⌉₊, by exact_mod_cast Nat.le_ceil (x : ℝ)⟩⟩⟩⟩

theorem map_infinitePi_fin {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Q).map (fun (x : ℕ → α) (i : Fin n) ↦ x i.val) =
      Measure.pi fun _ : Fin n ↦ Q := by
  refine Measure.ext_pi fun s hs ↦ ?_
  have hm : Measurable (fun (x : ℕ → α) (i : Fin n) ↦ x i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hpre : (fun (x : ℕ → α) (i : Fin n) ↦ x i.val) ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range n : Set ℕ) (fun k ↦ if h : k < n then s ⟨k, h⟩ else univ) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, Finset.mem_coe, Finset.mem_range, true_implies]
    exact ⟨fun hx k hk ↦ by simp only [hk, ↓reduceDIte]; exact hx ⟨k, hk⟩,
      fun hx i ↦ by simpa [i.isLt] using hx i.val i.isLt⟩
  rw [Measure.map_apply hm (MeasurableSet.pi countable_univ fun i _ ↦ hs i), hpre,
    Measure.infinitePi_pi _ (fun k hk ↦ by
      simp only [Finset.mem_range] at hk
      simp only [hk, ↓reduceDIte, hs ⟨k, hk⟩]),
    Measure.pi_pi]
  have hprod_eq : (∏ k ∈ Finset.range n, Q (if h : k < n then s ⟨k, h⟩ else univ)) =
      ∏ k ∈ Finset.range n, (if h : k < n then Q (s ⟨k, h⟩) else 1) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    simp only [hk', ↓reduceDIte]
  rw [hprod_eq, ← Fin.prod_univ_eq_prod_range (fun k ↦ if h : k < n then Q (s ⟨k, h⟩) else 1)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [i.isLt, ↓reduceDIte]

theorem map_pi_prod_split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ₁.prod μ₂).map
        (fun z : Fin n → α × β ↦ ((fun i ↦ (z i).1), (fun i ↦ (z i).2))) =
      (Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂) := by
  let φ : (Fin n → α × β) → (Fin n → α) × (Fin n → β) :=
    fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
  let φ_inv : (Fin n → α) × (Fin n → β) → (Fin n → α × β) :=
    fun q i ↦ (q.1 i, q.2 i)
  have hφ_m : Measurable φ :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hφ_inv_m : Measurable φ_inv :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hinv_eq : ((Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂)).map
      φ_inv = Measure.pi fun _ : Fin n ↦ μ₁.prod μ₂ := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hφ_inv_m (MeasurableSet.pi countable_univ fun i _ ↦ hs i),
      Measure.prod_apply (hφ_inv_m (MeasurableSet.pi countable_univ fun i _ ↦ hs i))]
    have hslice (t : Fin n → α) :
        (Measure.pi fun _ : Fin n ↦ μ₂)
          (Prod.mk t ⁻¹' (φ_inv ⁻¹' Set.univ.pi s)) =
        ∏ i : Fin n, μ₂ (Prod.mk (t i) ⁻¹' s i) := by
      rw [show Prod.mk t ⁻¹' (φ_inv ⁻¹' Set.univ.pi s) =
          Set.univ.pi (fun i : Fin n ↦ Prod.mk (t i) ⁻¹' s i) by
        ext y; simp [φ_inv],
        Measure.pi_pi]
    simp_rw [hslice]
    rw [TauCeti.lintegral_fintype_prod_eq_prod _ fun i ↦
      measurable_measure_prodMk_left (hs i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (Measure.prod_apply (hs i)).symm
  rw [← hinv_eq, Measure.map_map hφ_m hφ_inv_m,
    show φ ∘ φ_inv = id by ext ⟨t, y⟩ i <;> rfl, Measure.map_id]

private lemma nnvolume_singleton_zero (a : ℝ≥0) : nnvolume {a} = 0 := by
  have hsub : ((↑) : ℝ≥0 → ℝ) '' ({a} : Set ℝ≥0) = {(a : ℝ)} := image_singleton
  rw [nnvolume_def, Measure.comap_apply ((↑) : ℝ≥0 → ℝ) NNReal.coe_injective
    (fun s hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs)
    _ (measurableSet_singleton a), hsub, Real.volume_singleton]

theorem ae_good_prod_finite_tuple {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    ∀ᵐ q : (Fin n → ℝ≥0) × (Fin n → ℝ)
      ∂((Measure.pi fun _ : Fin n ↦ ((T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T)))).prod
        (Measure.pi fun _ : Fin n ↦ ν)),
      (∀ i : Fin n, 0 < q.1 i ∧ q.1 i ≤ T) ∧
        (∀ i : Fin n, 0 < q.2 i) ∧ Function.Injective q.1 := by
  have := hν.isProbabilityMeasure
  let ν₀ : Measure ℝ≥0 := (T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T))
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_scaled_nnvolume_Ioc hT
  have hae_t1 : ∀ᵐ t : Fin n → ℝ≥0 ∂(Measure.pi fun _ : Fin n ↦ ν₀),
      ∀ i : Fin n, 0 < t i ∧ t i ≤ T := by
    rw [ae_all_iff]
    intro i
    have hzero : ν₀ (Ioc 0 T)ᶜ = 0 := by
      simp [ν₀, Measure.restrict_apply measurableSet_Ioc.compl]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν₀) i
    rw [← hmp.map_eq] at hzero
    exact ae_iff.mpr (by rwa [Measure.map_apply (measurable_pi_apply i) measurableSet_Ioc.compl]
      at hzero)
  have hae_t2 : ∀ᵐ t : Fin n → ℝ≥0 ∂(Measure.pi fun _ : Fin n ↦ ν₀),
      Function.Injective t := by
    have hpair : ∀ i j : Fin n, i ≠ j →
        ∀ᵐ t : Fin n → ℝ≥0 ∂(Measure.pi fun _ : Fin n ↦ ν₀), t i ≠ t j := by
      intro i j hij
      have hdiag : (ν₀.prod ν₀) {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} = 0 := by
        have hm_diag : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        rw [Measure.prod_apply hm_diag]
        have hν₀ (a : ℝ≥0) : ν₀ {a} = 0 := by
          have hle : (nnvolume.restrict (Ioc 0 T)) {a} ≤ nnvolume {a} :=
            Measure.restrict_apply_le _ _
          rw [nnvolume_singleton_zero a, nonpos_iff_eq_zero] at hle
          simp [ν₀, smul_apply, hle]
        have hpre (a : ℝ≥0) : Prod.mk a ⁻¹' {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} = {a} := by
          ext b; simp [eq_comm]
        simp [hpre, hν₀]
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν₀) hij
      rw [← hmp.map_eq, Measure.map_apply
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
        (measurableSet_eq_fun measurable_fst measurable_snd)] at hdiag
      exact ae_iff.mpr (by simpa [ne_eq, not_not] using hdiag)
    have hpair_all : ∀ᵐ t ∂(Measure.pi fun _ : Fin n ↦ ν₀),
        ∀ i j : Fin n, i ≠ j → t i ≠ t j :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun hij ↦ hpair i j hij
    exact hpair_all.mono fun t ht i j heq ↦ by_contra fun hij ↦ ht i j hij heq
  have hae_y : ∀ᵐ y : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ ν),
      ∀ i : Fin n, 0 < y i := by
    rw [ae_all_iff]
    intro i
    have hzero : ν (Iic 0) = 0 := hν.measure_Iic_zero
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
    rw [← hmp.map_eq] at hzero
    have heq_set : {y : Fin n → ℝ | ¬ 0 < y i} = (fun y ↦ y i) ⁻¹' Iic 0 := by
      ext y; simp
    exact ae_iff.mpr (by rwa [heq_set, ← Measure.map_apply (measurable_pi_apply i)
      measurableSet_Iic])
  have hae_t1_prod : ∀ᵐ q : (Fin n → ℝ≥0) × (Fin n → ℝ)
      ∂((Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)),
      ∀ i : Fin n, 0 < q.1 i ∧ q.1 i ≤ T :=
    (measurePreserving_fst (μ := Measure.pi fun _ : Fin n ↦ ν₀)
      (ν := Measure.pi fun _ : Fin n ↦ ν)).quasiMeasurePreserving.ae hae_t1
  have hae_t2_prod : ∀ᵐ q : (Fin n → ℝ≥0) × (Fin n → ℝ)
      ∂((Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)),
      Function.Injective q.1 :=
    (measurePreserving_fst (μ := Measure.pi fun _ : Fin n ↦ ν₀)
      (ν := Measure.pi fun _ : Fin n ↦ ν)).quasiMeasurePreserving.ae hae_t2
  have hae_y_prod : ∀ᵐ q : (Fin n → ℝ≥0) × (Fin n → ℝ)
      ∂((Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)),
      ∀ i : Fin n, 0 < q.2 i :=
    (measurePreserving_snd (μ := Measure.pi fun _ : Fin n ↦ ν₀)
      (ν := Measure.pi fun _ : Fin n ↦ ν)).quasiMeasurePreserving.ae hae_y
  filter_upwards [hae_t1_prod, hae_y_prod, hae_t2_prod] with ⟨t, y⟩ ht1 hy ht2
  exact ⟨ht1, hy, ht2⟩

private lemma list_ofFn_sort_cast {m n : ℕ} (hmn : m = n)
    (t₁ : Fin m → ℝ≥0) (y₁ : Fin m → ℝ) (t₂ : Fin n → ℝ≥0) (y₂ : Fin n → ℝ)
    (ht : ∀ i : Fin m, t₁ i = t₂ (Fin.cast hmn i))
    (hy : ∀ i : Fin m, y₁ i = y₂ (Fin.cast hmn i)) :
    (List.ofFn fun i : Fin m ↦ (t₁ (Tuple.sort t₁ i), y₁ (Tuple.sort t₁ i))) =
      List.ofFn fun i : Fin n ↦ (t₂ (Tuple.sort t₂ i), y₂ (Tuple.sort t₂ i)) := by
  subst hmn
  have ht' : t₁ = t₂ := funext ht
  have hy' : y₁ = y₂ := funext hy
  subst ht' hy'
  rfl

theorem ae_goodConfigSet_finitePoissonLaw (p : AnnuityParams) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) {T : ℝ≥0} (hT : 0 < T) (u : ℝ) (r : ℝ≥0)
    (γ : C(unitInterval, ℝ)) :
    ∀ᵐ ξ ∂finitePoissonLaw r (((T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T))).prod ν),
      (ξ, γ) ∈ GoodConfigSet p T u := by
  have := hν.isProbabilityMeasure
  let ν₀ : Measure ℝ≥0 := (T : ℝ≥0∞)⁻¹ • (nnvolume.restrict (Ioc 0 T))
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_scaled_nnvolume_Ioc hT
  let Q_T : Measure (ℝ≥0 × ℝ) := ν₀.prod ν
  let D : ℕ × (ℕ → ℝ≥0 × ℝ) → Measure (ℝ≥0 × ℝ) :=
    fun q ↦ ∑ i ∈ Finset.range q.1, Measure.dirac (q.2 i)
  have hD_meas : Measurable D :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hslice_meas : MeasurableSet {ξ : Measure (ℝ≥0 × ℝ) | (ξ, γ) ∈ GoodConfigSet p T u} :=
    (measurable_id.prodMk measurable_const) (measurableSet_goodConfigSet p T u)
  have hmem_meas : MeasurableSet {q : ℕ × (ℕ → ℝ≥0 × ℝ) | (D q, γ) ∈ GoodConfigSet p T u} :=
    hD_meas hslice_meas
  rw [finitePoissonLaw_eq_map_prod_infinitePi, ae_map_iff hD_meas.aemeasurable hslice_meas,
    Measure.ae_prod_iff_ae_ae hmem_meas]
  refine .of_forall fun n ↦ ?_
  let proj_n : (ℕ → ℝ≥0 × ℝ) → (Fin n → ℝ≥0 × ℝ) := fun x i ↦ x i.val
  let split_n : (Fin n → ℝ≥0 × ℝ) → (Fin n → ℝ≥0) × (Fin n → ℝ) :=
    fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
  have hproj_m : Measurable proj_n :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hsplit_m : Measurable split_n :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  let S_tup : Set ((Fin n → ℝ≥0) × (Fin n → ℝ)) :=
    {q : (Fin n → ℝ≥0) × (Fin n → ℝ) |
      (∀ i : Fin n, 0 < q.1 i ∧ q.1 i ≤ T) ∧
      (∀ i : Fin n, 0 < q.2 i) ∧
      Function.Injective q.1 ∧
      ChainAvoidsHitting p (pathToReal T) 0 u
        (List.ofFn fun i : Fin n ↦ (q.1 (Tuple.sort q.1 i), q.2 (Tuple.sort q.1 i))) γ}
  have hS_tup_meas : MeasurableSet S_tup := by
    have hsub : S_tup = (fun q : (Fin n → ℝ≥0) × (Fin n → ℝ) ↦ (q.1, (q.2, γ))) ⁻¹'
        {z : (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) |
          (∀ i : Fin n, 0 < z.1 i ∧ z.1 i ≤ T) ∧
          (∀ i : Fin n, 0 < z.2.1 i) ∧
          Function.Injective z.1 ∧
          ChainAvoidsHitting p (pathToReal T) 0 u
            (List.ofFn fun i : Fin n ↦ (z.1 (Tuple.sort z.1 i), z.2.1 (Tuple.sort z.1 i)))
            z.2.2} := rfl
    rw [hsub]
    exact (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      (measurableSet_goodTupleSet p T u n)
  have h_ac : (Measure.pi fun _ : Fin n ↦ ν₀) ≪ Measure.pi fun _ : Fin n ↦ nnvolume := by
    have := sigmaFinite_nnvolume
    refine Measure.AbsolutelyContinuous.pi fun _ A hA ↦ ?_
    simp only [ν₀, smul_apply, smul_eq_mul]
    have hle : (nnvolume.restrict (Ioc 0 T)) A ≤ nnvolume A := Measure.restrict_apply_le _ _
    rw [hA, nonpos_iff_eq_zero] at hle
    rw [hle, mul_zero]
  have hae_ch (y : Fin n → ℝ) :
      ∀ᵐ t : Fin n → ℝ≥0 ∂(Measure.pi fun _ : Fin n ↦ ν₀),
        ChainAvoidsHitting p (pathToReal T) 0 u
          (List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), y (Tuple.sort t i))) γ := by
    have h_tau : ∀ τ : Equiv.Perm (Fin n),
        ∀ᵐ t : Fin n → ℝ≥0 ∂(Measure.pi fun _ : Fin n ↦ ν₀),
          (∀ i : Fin n, 0 ≤ t (τ i)) → Monotone (fun i ↦ t (τ i)) →
            ChainAvoidsHitting p (pathToReal T) 0 u
              (List.ofFn fun i : Fin n ↦ (t (τ i), y (τ i))) γ := by
      intro τ
      have h_nn := ae_chainAvoidsHitting p (continuous_pathToReal T γ) n (y ∘ τ) 0 u
      have h_nu0 : ∀ᵐ t : Fin n → ℝ≥0 ∂(Measure.pi fun _ : Fin n ↦ ν₀),
          (∀ i : Fin n, 0 ≤ t i) → Monotone t →
            ChainAvoidsHitting p (pathToReal T) 0 u
              (List.ofFn fun i : Fin n ↦ (t i, y (τ i))) γ :=
        ae_iff.mpr (h_ac (ae_iff.mp h_nn))
      let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ≥0) τ⁻¹
      have hmp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν₀) τ⁻¹
      have he_apply (t : Fin n → ℝ≥0) (i : Fin n) : e t i = t (τ i) := by
        conv_lhs => rw [show i = τ⁻¹ (τ i) by simp]
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ≥0) τ⁻¹ t (τ i)
      have hset_meas : MeasurableSet {s : Fin n → ℝ≥0 |
          (∀ i : Fin n, 0 ≤ s i) → Monotone s →
            ChainAvoidsHitting p (pathToReal T) 0 u
              (List.ofFn fun i : Fin n ↦ (s i, y (τ i))) γ} := by
        have hch := measurableSet_chainAvoidsHitting_of_continuous p
          (measurable_pathToReal T) (continuous_pathToReal T) n
        let φ : (Fin n → ℝ≥0) → (ℝ≥0 × ℝ) × (Fin n → ℝ≥0) × (Fin n → ℝ) × C(unitInterval, ℝ) :=
          fun s ↦ (((0 : ℝ≥0), u), (s, (y ∘ τ, γ)))
        have hφ_m : Measurable φ :=
          measurable_const.prodMk (measurable_id.prodMk measurable_const)
        have heq_set : {s : Fin n → ℝ≥0 |
            (∀ i : Fin n, 0 ≤ s i) → Monotone s →
              ChainAvoidsHitting p (pathToReal T) 0 u
                (List.ofFn fun i : Fin n ↦ (s i, y (τ i))) γ} =
            φ ⁻¹' {q | (∀ i : Fin n, q.1.1 ≤ q.2.1 i) ∧ Monotone q.2.1 ∧
              ChainAvoidsHitting p (pathToReal T) q.1.1 q.1.2
                (List.ofFn fun i : Fin n ↦ (q.2.1 i, q.2.2.1 i)) q.2.2.2} ∪
            {s : Fin n → ℝ≥0 | ¬ ((∀ i : Fin n, 0 ≤ s i) ∧ Monotone s)} := by
          ext s; simp only [mem_ofPred_eq, mem_union, mem_preimage, φ]; tauto
        rw [heq_set]
        refine (hφ_m hch).union ?_
        have hmono_set : {s : Fin n → ℝ≥0 | Monotone s} =
            ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {s | s i ≤ s j} := by
          ext s; simp [Monotone]
        have hnonneg_set : {s : Fin n → ℝ≥0 | ∀ i : Fin n, (0 : ℝ≥0) ≤ s i} = univ := by
          ext s; simp
        rw [show {s : Fin n → ℝ≥0 | ¬ ((∀ i : Fin n, 0 ≤ s i) ∧ Monotone s)} =
            ({s : Fin n → ℝ≥0 | ∀ i : Fin n, (0 : ℝ≥0) ≤ s i} ∩
              {s : Fin n → ℝ≥0 | Monotone s})ᶜ by rfl,
          hnonneg_set, univ_inter, hmono_set]
        exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          MeasurableSet.iInter fun _ ↦
            measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)).compl
      have h_pull := (ae_map_iff (μ := Measure.pi fun _ : Fin n ↦ ν₀)
        e.measurable.aemeasurable hset_meas).mp (by rw [hmp.map_eq]; exact h_nu0)
      exact h_pull.mono fun t ht _ hmono ↦ by
        have hmono' : Monotone (e t) := by
          intro i j hij
          rw [he_apply t i, he_apply t j]
          exact hmono hij
        have hres := ht (fun _ ↦ zero_le) hmono'
        simpa only [he_apply] using hres
    exact (ae_all_iff.mpr h_tau).mono fun t ht ↦
      ht (Tuple.sort t) (fun _ ↦ zero_le) (Tuple.monotone_sort t)
  have hae_ch_prod : ∀ᵐ q : (Fin n → ℝ≥0) × (Fin n → ℝ)
      ∂((Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)),
      ChainAvoidsHitting p (pathToReal T) 0 u
        (List.ofFn fun i : Fin n ↦ (q.1 (Tuple.sort q.1 i), q.2 (Tuple.sort q.1 i))) γ := by
    let S_ch : Set ((Fin n → ℝ≥0) × (Fin n → ℝ)) :=
      {q | ChainAvoidsHitting p (pathToReal T) 0 u
        (List.ofFn fun i : Fin n ↦ (q.1 (Tuple.sort q.1 i), q.2 (Tuple.sort q.1 i))) γ}
    have hS_ch_meas : MeasurableSet S_ch := by
      have heq_ch : S_ch = ⋃ τ : Equiv.Perm (Fin n),
          {q : (Fin n → ℝ≥0) × (Fin n → ℝ) | Tuple.sort q.1 = τ} ∩
          {q | (∀ i : Fin n, (0 : ℝ≥0) ≤ q.1 (τ i)) ∧ Monotone (fun i ↦ q.1 (τ i)) ∧
            ChainAvoidsHitting p (pathToReal T) 0 u
              (List.ofFn fun i : Fin n ↦ (q.1 (τ i), q.2 (τ i))) γ} := by
        ext q
        simp only [S_ch, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        exact ⟨fun h ↦ ⟨Tuple.sort q.1, rfl, fun _ ↦ zero_le, Tuple.monotone_sort q.1, h⟩,
          fun ⟨τ, hτ, _, _, h⟩ ↦ by simpa only [hτ] using h⟩
      rw [heq_ch]
      refine MeasurableSet.iUnion fun τ ↦
        (measurable_fst (measurableSet_tupleSort_eq n τ)).inter ?_
      have hch := measurableSet_chainAvoidsHitting_of_continuous p
        (measurable_pathToReal T) (continuous_pathToReal T) n
      have hproj : Measurable (fun q : (Fin n → ℝ≥0) × (Fin n → ℝ) ↦
          (((0 : ℝ≥0), u), ((fun i : Fin n ↦ q.1 (τ i)), ((fun i : Fin n ↦ q.2 (τ i)), γ)))) :=
        measurable_const.prodMk
          ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (τ i)).comp measurable_fst).prodMk
            ((measurable_pi_iff.mpr fun i ↦
              (measurable_pi_apply (τ i)).comp measurable_snd).prodMk measurable_const))
      exact hproj hch
    have hS_ch_swap : MeasurableSet {q : (Fin n → ℝ) × (Fin n → ℝ≥0) | q.swap ∈ S_ch} :=
      measurable_swap hS_ch_meas
    change ∀ᵐ q ∂((Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)),
      q ∈ S_ch
    rw [← Measure.prod_swap (μ := Measure.pi fun _ : Fin n ↦ ν)
        (ν := Measure.pi fun _ : Fin n ↦ ν₀)]
    refine (ae_map_iff measurable_swap.aemeasurable hS_ch_meas).mpr ?_
    change ∀ᵐ q ∂((Measure.pi fun _ : Fin n ↦ ν).prod (Measure.pi fun _ : Fin n ↦ ν₀)),
      q.swap ∈ S_ch
    rw [Measure.ae_prod_iff_ae_ae hS_ch_swap]
    exact .of_forall hae_ch
  have hae_tup : ∀ᵐ q ∂((Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν)),
      q ∈ S_tup := by
    filter_upwards [ae_good_prod_finite_tuple hν hT n, hae_ch_prod] with ⟨t, y⟩ ⟨ht1, hy, ht2⟩ hch
    exact ⟨ht1, hy, ht2, hch⟩
  have hcomp_m : Measurable (split_n ∘ proj_n) := hsplit_m.comp hproj_m
  have hcomp_map : (Measure.infinitePi fun _ : ℕ ↦ Q_T).map (split_n ∘ proj_n) =
      (Measure.pi fun _ : Fin n ↦ ν₀).prod (Measure.pi fun _ : Fin n ↦ ν) := by
    rw [← Measure.map_map hsplit_m hproj_m, map_infinitePi_fin Q_T n, map_pi_prod_split ν₀ ν n]
  have hae_inf : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q_T), (split_n (proj_n x)) ∈ S_tup :=
    (ae_map_iff hcomp_m.aemeasurable hS_tup_meas).mp (by rwa [hcomp_map])
  refine hae_inf.mono fun x ⟨ht1, hy, ht_inj, hch⟩ ↦ ?_
  let t : Fin n → ℝ≥0 := fun i ↦ (x i.val).1
  let y : Fin n → ℝ := fun i ↦ (x i.val).2
  have hsum_eq : (∑ i ∈ Finset.range n, Measure.dirac (x i)) =
      ∑ i : Fin n, Measure.dirac (t i, y i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ Measure.dirac (x i)) n]
  have hx_inj : Function.Injective (fun i : Fin n ↦ (t i, y i)) :=
    fun _ _ h ↦ ht_inj (congrArg Prod.fst h)
  obtain ⟨hmem, hcard, π, hπ⟩ := goodJumpPt_perm_of_sum_dirac_eq hx_inj hsum_eq
  refine ⟨hmem, ?_⟩
  dsimp only
  let t' : Fin (jumpCard (∑ i ∈ Finset.range n, Measure.dirac (x i))) → ℝ≥0 :=
    fun i ↦ (goodJumpPt (∑ k ∈ Finset.range n, Measure.dirac (x k)) i.val).1
  let y' : Fin (jumpCard (∑ i ∈ Finset.range n, Measure.dirac (x i))) → ℝ :=
    fun i ↦ (goodJumpPt (∑ k ∈ Finset.range n, Measure.dirac (x k)) i.val).2
  have hstep1 : ∀ i, 0 < t' i ∧ t' i ≤ T := fun i ↦ by
    have h1 := hπ (Fin.cast hcard i)
    dsimp only [t']
    rw [← Fin.val_cast hcard i, h1]
    exact ht1 (π (Fin.cast hcard i))
  have hstep2 : ∀ i, 0 < y' i := fun i ↦ by
    have h1 := hπ (Fin.cast hcard i)
    dsimp only [y']
    rw [← Fin.val_cast hcard i, h1]
    exact hy (π (Fin.cast hcard i))
  have hstep3 : Function.Injective t' := by
    intro i j hij
    have hi := hπ (Fin.cast hcard i)
    have hj := hπ (Fin.cast hcard j)
    dsimp only [t'] at hij
    rw [← Fin.val_cast hcard i, hi] at hij
    rw [← Fin.val_cast hcard j, hj] at hij
    exact Fin.cast_injective hcard (π.injective (ht_inj hij))
  refine ⟨hstep1, hstep2, hstep3, ?_⟩
  dsimp only [D] at *
  have hlist_cast :
      (List.ofFn fun i : Fin (jumpCard (∑ k ∈ Finset.range n, Measure.dirac (x k))) ↦
        (t' (Tuple.sort t' i), y' (Tuple.sort t' i))) =
        List.ofFn fun i : Fin n ↦
          ((t ∘ π) (Tuple.sort (t ∘ π) i), (y ∘ π) (Tuple.sort (t ∘ π) i)) :=
    list_ofFn_sort_cast hcard t' y' (t ∘ π) (y ∘ π)
      (fun i ↦ by
        dsimp only [t']
        rw [← Fin.val_cast hcard i]
        exact congrArg Prod.fst (hπ (Fin.cast hcard i)))
      (fun i ↦ by
        dsimp only [y']
        rw [← Fin.val_cast hcard i]
        exact congrArg Prod.snd (hπ (Fin.cast hcard i)))
  have hcomp_t : (t ∘ π) ∘ Tuple.sort (t ∘ π) = t ∘ Tuple.sort t :=
    Tuple.comp_perm_comp_sort_eq_comp_sort
  have hidx : ∀ i : Fin n, π (Tuple.sort (t ∘ π) i) = Tuple.sort t i :=
    fun i ↦ ht_inj (congrFun hcomp_t i)
  have hlist_perm :
      (List.ofFn fun i : Fin n ↦
        ((t ∘ π) (Tuple.sort (t ∘ π) i), (y ∘ π) (Tuple.sort (t ∘ π) i))) =
        List.ofFn fun i : Fin n ↦ (t (Tuple.sort t i), y (Tuple.sort t i)) := by
    refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
    simp only [Function.comp_apply, hidx i]
  change ChainAvoidsHitting p (pathToReal T) 0 u
    (List.ofFn fun i : Fin (jumpCard (∑ k ∈ Finset.range n, Measure.dirac (x k))) ↦
      (t' (Tuple.sort t' i), y' (Tuple.sort t' i))) γ
  rw [hlist_cast, hlist_perm]
  exact hch

theorem stopped_reserveProcess_eq_evalConfig_of_mem_goodConfigSet {Ω : Type*}
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T) (u : ℝ)
    {ω : Ω} (hW : Continuous (W · ω)) (h0 : ∀ ω', W 0 ω' = 0)
    {ξ : Measure (ℝ≥0 × ℝ)} (hgood : (ξ, pathOnIcc T W ω) ∈ GoodConfigSet p T u) :
    survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (reserveProcess p W (fun _ ↦ ξ) u)
          (ruinTime p W (fun _ ↦ ξ) u) T ω) =
      evalConfig hp hν hγ hu₀ T u ξ (pathOnIcc T W ω) := by
  obtain ⟨hmem, ht_ioc, hy_pos, ht_inj, hch_γ⟩ := hgood
  let n := jumpCard ξ
  let t : Fin n → ℝ≥0 := fun i ↦ (goodJumpPt ξ i.val).1
  let y : Fin n → ℝ := fun i ↦ (goodJumpPt ξ i.val).2
  let σ : Equiv.Perm (Fin n) := Tuple.sort t
  let jumps : List (ℝ≥0 × ℝ) := List.ofFn fun i : Fin n ↦ (t (σ i), y (σ i))
  have ht_strict : StrictMono (t ∘ σ) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht_inj.comp σ.injective)
  have hchain : IsStrictJumpChain 0 T jumps := by
    suffices ∀ (m k : ℕ) (hk : k ≤ n) (s₀ : ℝ≥0), n - k = m →
        (∀ i : Fin n, k ≤ i.val → s₀ < t (σ i)) →
        s₀ ≤ T →
        IsStrictJumpChain s₀ T
          (List.ofFn fun j : Fin (n - k) ↦
            (t (σ ⟨k + j.val, by omega⟩), y (σ ⟨k + j.val, by omega⟩))) by
      simpa [jumps] using this n 0 (Nat.zero_le n) 0 rfl (fun i _ ↦ (ht_ioc (σ i)).1) hT.le
    intro m
    induction m with
    | zero =>
      intro k hk s₀ hsub _ hsT
      have hnil : List.ofFn (fun j : Fin (n - k) ↦
          (t (σ ⟨k + j.val, by omega⟩), y (σ ⟨k + j.val, by omega⟩))) = [] :=
        List.length_eq_zero_iff.mp (by simp [hsub])
      rw [hnil]
      exact (isStrictJumpChain_nil_iff s₀ T).mpr hsT
    | succ m ih =>
      intro k hk s₀ hsub hs_lt hsT
      have hkn : k < n := by omega
      have hsub_eq : List.ofFn (fun j : Fin (n - k) ↦
            (t (σ ⟨k + j.val, by omega⟩), y (σ ⟨k + j.val, by omega⟩))) =
          (t (σ ⟨k, hkn⟩), y (σ ⟨k, hkn⟩)) ::
            List.ofFn (fun j : Fin (n - (k + 1)) ↦
              (t (σ ⟨(k + 1) + j.val, by omega⟩), y (σ ⟨(k + 1) + j.val, by omega⟩))) := by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
        cases i with
        | zero => simp
        | succ i' =>
          simp only [List.length_cons, List.length_ofFn] at hi1 hi2
          have hidx : (⟨k + (i' + 1), by omega⟩ : Fin n) = ⟨(k + 1) + i', by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [List.getElem_cons_succ, List.getElem_ofFn, hidx]
      rw [hsub_eq, isStrictJumpChain_cons_iff]
      refine ⟨hs_lt ⟨k, hkn⟩ le_rfl, hy_pos (σ ⟨k, hkn⟩), ?_⟩
      refine ih (k + 1) (by omega) (t (σ ⟨k, hkn⟩)) (by omega) (fun i hi ↦ ?_)
        (ht_ioc (σ ⟨k, hkn⟩)).2
      exact ht_strict (Fin.mk_lt_mk.mpr hi)
  have hξ_eq : ξ = jumpChainMeasure jumps := by
    calc ξ = ∑ i : Fin n, Measure.dirac (goodJumpPt ξ i.val) := eq_sum_dirac_goodJumpPt hmem
      _ = ∑ i : Fin n, Measure.dirac (t (σ i), y (σ i)) :=
          (Fintype.sum_equiv σ _ (fun i ↦ Measure.dirac (t i, y i)) fun _ ↦ rfl).symm
      _ = jumpChainMeasure jumps :=
          (jumpChainMeasure_ofFn (fun i ↦ t (σ i)) (fun i ↦ y (σ i))).symm
  have hch_W : ChainAvoidsHitting p W 0 u jumps ω :=
    (chainAvoidsHitting_congr_on_Icc p (continuous_pathToReal T (pathOnIcc T W ω)) hW
      (fun v hv ↦ pathToReal_pathOnIcc_eq hW hT hv) jumps 0 u hchain).mp hch_γ
  rw [hξ_eq, survivalCandidate_stopped_reserveProcess_jumpChain_eq hp hν hγ hu₀ hW h0 hchain hch_W,
    evalJumpChain_congr_on_Icc hp hν hγ hu₀ hW (continuous_pathToReal T (pathOnIcc T W ω))
      (fun v hv ↦ (pathToReal_pathOnIcc_eq hW hT hv).symm) jumps 0 u hchain,
    ← hξ_eq, evalConfig_of_mem hp hν hγ hu₀ T u hmem (pathOnIcc T W ω)]
  rfl

end PoissonChainConfig

end Papers.arxiv_2601_01447

end
