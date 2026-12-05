module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Klass, Victor H. de la Pena,
   "Beyond Wald's Equation and the Optional Sampling Theorem", arXiv:2601.17175 (v2),
   https://arxiv.org/abs/2601.17175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2601_17175.StoppedExpectation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Example 1: Randomized Excursion Stopping Time (`arXiv:2601.17175v2`, Section 3.2)

This module formalizes **Example 1** of Michael J. Klass and Victor H. de la Peña,
*"Beyond Wald's Equation and the Optional Sampling Theorem"* (`arXiv:2601.17175v2`,
`arXiv.tex`, line 127), under standard Lean axioms.

Given a mean-zero martingale `M` satisfying `limsup_{n → ∞} |M_n| = ∞` a.s. and
`liminf_{n → ∞} |M_n| < B` a.s. (`B > 0`), alternating excursion stopping times `T_{2k-1}`
(`|M_n| > k^3`) and `T_{2k}` (`|M_n| < B`), and pairwise disjoint independent randomization events
`A k` (`k ≥ 2`) with `P(A k) = k^{-2}`, the randomized stopping time `T^*` equal to `T_{2k}` on
`A k` and `⊤` otherwise satisfies:

1. `integrableOn_stoppedValue_randomizedExcursionTime` and
   `setIntegral_abs_stoppedValue_randomizedExcursionTime_le`: `E[|M_{T^*}| I(T^* < ∞)] < ∞`.
2. `abs_stoppedExpectation_randomizedExcursionTime_lt`,
   `measureReal_randomizedExcursionTime_lt_top_pos`, and
   `abs_stoppedExpectation_randomizedExcursionTime_lt_of_prob`:
   `0 < P(T^* < ∞)` and the strict inequality `|E[M_{T^*} I(T^* < ∞)]| < B * P(T^* < ∞)`
   (`arXiv.tex:127`).
3. `tendsto_setIntegral_abs_stoppedValue_min_randomizedExcursionTime_atTop` and
   `tendsto_integral_abs_stoppedValue_min_randomizedExcursionTime_atTop`:
   `lim_{n → ∞} E[|M_{T^* ∧ n}| I(T^* < ∞)] = ∞` (so Theorem 3.2 applies while classical
   `lim E|M_{T ∧ n}| < ∞` hypotheses fail).
4. `exists_nonvacuous_example1_witness`:
   A concrete non-vacuity witness on `(ℕ → Bool) × ℕ` satisfying every hypothesis jointly.
-/

public section

open Filter MeasureTheory Finset Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2601_17175

/-! ### 1. Alternating Excursion Stopping Times and Randomized Stopping Time `T^*` -/

/-- Given a discrete-time process `u : ℕ → Ω → β`, a target set `s : Set β`, and a random time
`τ : Ω → WithTop ℕ`, `hittingAfterStoppingTime u s τ` is the first time `n > τ ω` such that
`u n ω ∈ s` (returning `⊤` if `τ ω = ⊤` or if no such `n > τ ω` exists). -/
noncomputable def hittingAfterStoppingTime {Ω β : Type*} (u : ℕ → Ω → β) (s : Set β)
    (τ : Ω → WithTop ℕ) (ω : Ω) : WithTop ℕ :=
  match τ ω with
  | (m : ℕ) => hittingAfter u s (m + 1) ω
  | ⊤ => ⊤

/-- `hittingAfterStoppingTime u s τ` is pointwise at least `τ`. -/
theorem le_hittingAfterStoppingTime {Ω β : Type*} (u : ℕ → Ω → β) (s : Set β)
    (τ : Ω → WithTop ℕ) (ω : Ω) :
    τ ω ≤ hittingAfterStoppingTime u s τ ω := by
  cases hτ : τ ω with
  | top => simp [hittingAfterStoppingTime, hτ]
  | coe m =>
    simp only [hittingAfterStoppingTime, hτ]
    exact (WithTop.coe_le_coe.mpr (Nat.le_succ m)).trans (le_hittingAfter ω)

/-- If `τ ω < ⊤` and `u n ω ∈ s` frequently as `n → ∞`, then `hittingAfterStoppingTime u s τ ω < ⊤`
and `stoppedValue u (hittingAfterStoppingTime u s τ) ω ∈ s`. -/
theorem hittingAfterStoppingTime_lt_top_and_stoppedValue_mem {Ω β : Type*}
    {u : ℕ → Ω → β} {s : Set β} {τ : Ω → WithTop ℕ} {ω : Ω}
    (hτ : τ ω < ⊤) (hfreq : ∃ᶠ n in atTop, u n ω ∈ s) :
    hittingAfterStoppingTime u s τ ω < ⊤ ∧
      stoppedValue u (hittingAfterStoppingTime u s τ) ω ∈ s := by
  lift τ ω to ℕ using hτ.ne with m hm
  obtain ⟨j, hj, hju⟩ := frequently_atTop.mp hfreq (m + 1)
  have h_eq : hittingAfterStoppingTime u s τ ω = hittingAfter u s (m + 1) ω := by
    simp [hittingAfterStoppingTime, ← hm]
  refine ⟨?_, ?_⟩
  · rw [h_eq]; exact (hittingAfter_le_of_mem hj hju).trans_lt (WithTop.coe_lt_top j)
  · simp only [stoppedValue, h_eq]; exact hittingAfter_mem_set ⟨j, hj, hju⟩

/-- If `u` is adapted, `s` is measurable, and `τ` is a stopping time, then
`hittingAfterStoppingTime u s τ` is a stopping time. -/
theorem isStoppingTime_hittingAfterStoppingTime {Ω β : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace β] {ℱ : Filtration ℕ m0} {u : ℕ → Ω → β} {s : Set β}
    {τ : Ω → WithTop ℕ} (hu : Adapted ℱ u) (hs : MeasurableSet s) (hτ : IsStoppingTime ℱ τ) :
    IsStoppingTime ℱ (hittingAfterStoppingTime u s τ) := by
  intro n
  have heq : {ω | hittingAfterStoppingTime u s τ ω ≤ (n : WithTop ℕ)} =
      ⋃ m ∈ Set.Iic n, ({ω | τ ω = (m : WithTop ℕ)} ∩
        {ω | hittingAfter u s (m + 1) ω ≤ (n : WithTop ℕ)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      cases hτw : τ ω with
      | top => simp [hittingAfterStoppingTime, hτw] at h
      | coe m =>
        simp only [hittingAfterStoppingTime, hτw] at h
        have h1 : ((m + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter u s (m + 1) ω := le_hittingAfter ω
        exact ⟨m, Nat.le_of_succ_le (WithTop.coe_le_coe.mp (h1.trans h)), rfl, h⟩
    · rintro ⟨m, _, hτw, hhit⟩
      simp [hittingAfterStoppingTime, hτw, hhit]
  change MeasurableSet[ℱ n] {ω | hittingAfterStoppingTime u s τ ω ≤ (n : WithTop ℕ)}
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun hm ↦
    (ℱ.mono hm _ (hτ.measurableSet_eq_of_countable m)).inter
      ((hu.isStoppingTime_hittingAfter hs (n := m + 1)) n)

/-- The even excursion times `T_{2k}` of Example 1 (`arXiv.tex:127`):
`T_0 = 0`, and for `k ≥ 1`, `T_{2k}` is the first `n > T_{2k-1}` such that `|M_n| < B`, where
`T_{2k-1}` is the first `n > T_{2k-2}` such that `|M_n| > k^3`. -/
noncomputable def excursionEven {Ω : Type*} (M : ℕ → Ω → ℝ) (B : ℝ) : ℕ → Ω → WithTop ℕ
  | 0 => fun _ ↦ 0
  | k + 1 =>
      hittingAfterStoppingTime M {x : ℝ | |x| < B}
        (hittingAfterStoppingTime M {x : ℝ | ((k + 1 : ℕ) : ℝ) ^ 3 < |x|}
          (excursionEven M B k))

/-- The odd excursion times `T_{2k-1}` (`k ≥ 1`) of Example 1 (`arXiv.tex:127`):
`T_{2k-1}` is the first `n > T_{2k-2}` such that `|M_n| > k^3`. -/
noncomputable def excursionOdd {Ω : Type*} (M : ℕ → Ω → ℝ) (B : ℝ) (k : ℕ) : Ω → WithTop ℕ :=
  hittingAfterStoppingTime M {x : ℝ | (k : ℝ) ^ 3 < |x|} (excursionEven M B (k - 1))

/-- For `k ≥ 1`, `excursionEven M B k` is `hittingAfterStoppingTime M {x | |x| < B}` applied to
`excursionOdd M B k`. -/
theorem excursionEven_eq_hittingAfter_excursionOdd {Ω : Type*} (M : ℕ → Ω → ℝ) (B : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    excursionEven M B k =
      hittingAfterStoppingTime M {x : ℝ | |x| < B} (excursionOdd M B k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Pointwise ordering `T_{2k-1} ≤ T_{2k}` for `k ≥ 1` (`arXiv.tex:127`). -/
theorem excursionOdd_le_excursionEven {Ω : Type*} (M : ℕ → Ω → ℝ) (B : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    excursionOdd M B k ω ≤ excursionEven M B k ω := by
  rw [excursionEven_eq_hittingAfter_excursionOdd M B hk]
  exact le_hittingAfterStoppingTime M {x : ℝ | |x| < B} (excursionOdd M B k) ω

/-- If `M` is strongly adapted, then every even excursion time `excursionEven M B k` is a stopping
time. -/
theorem isStoppingTime_excursionEven {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (B : ℝ) (k : ℕ) :
    IsStoppingTime ℱ (excursionEven M B k) := by
  induction k with
  | zero => exact isStoppingTime_const ℱ (0 : ℕ)
  | succ m ih =>
    have hs1 : MeasurableSet {x : ℝ | ((m + 1 : ℕ) : ℝ) ^ 3 < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have hs2 : MeasurableSet {x : ℝ | |x| < B} :=
      (isOpen_lt continuous_abs continuous_const).measurableSet
    exact isStoppingTime_hittingAfterStoppingTime hM.adapted hs2
      (isStoppingTime_hittingAfterStoppingTime hM.adapted hs1 ih)

/-- If `M` is strongly adapted, then every odd excursion time `excursionOdd M B k` is a stopping
time. -/
theorem isStoppingTime_excursionOdd {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (B : ℝ) (k : ℕ) :
    IsStoppingTime ℱ (excursionOdd M B k) := by
  have hs : MeasurableSet {x : ℝ | (k : ℝ) ^ 3 < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  exact isStoppingTime_hittingAfterStoppingTime hM.adapted hs
    (isStoppingTime_excursionEven hM B (k - 1))

/-- Pathwise finiteness and stopped-value bounds for `excursionEven` and `excursionOdd` along any
trajectory with `limsup_{n → ∞} |M_n(ω)| = ∞` and `liminf_{n → ∞} |M_n(ω)| < B`. -/
theorem excursionEven_and_excursionOdd_spec_of_frequently {Ω : Type*}
    {M : ℕ → Ω → ℝ} {B : ℝ} {ω : Ω}
    (hlimsup : ∀ C : ℝ, ∃ᶠ n in atTop, C < |M n ω|)
    (hliminf : ∃ᶠ n in atTop, |M n ω| < B) :
    (∀ k : ℕ, excursionEven M B k ω < ⊤) ∧
      (∀ k : ℕ, 1 ≤ k →
        excursionOdd M B k ω < ⊤ ∧
          (k : ℝ) ^ 3 < |stoppedValue M (excursionOdd M B k) ω| ∧
          |stoppedValue M (excursionEven M B k) ω| < B) := by
  have heven : ∀ k : ℕ, excursionEven M B k ω < ⊤ := fun k ↦ by
    induction k with
    | zero => exact WithTop.coe_lt_top 0
    | succ m ih =>
      have hodd := hittingAfterStoppingTime_lt_top_and_stoppedValue_mem
        (u := M) (s := {x : ℝ | ((m + 1 : ℕ) : ℝ) ^ 3 < |x|}) ih
        (hlimsup (((m + 1 : ℕ) : ℝ) ^ 3))
      exact (hittingAfterStoppingTime_lt_top_and_stoppedValue_mem
        (u := M) (s := {x : ℝ | |x| < B}) hodd.1 hliminf).1
  refine ⟨heven, fun k hk ↦ ?_⟩
  have hodd := hittingAfterStoppingTime_lt_top_and_stoppedValue_mem
    (u := M) (s := {x : ℝ | (k : ℝ) ^ 3 < |x|}) (heven (k - 1)) (hlimsup ((k : ℝ) ^ 3))
  have hev := hittingAfterStoppingTime_lt_top_and_stoppedValue_mem
    (u := M) (s := {x : ℝ | |x| < B}) (τ := excursionOdd M B k) hodd.1 hliminf
  rw [← excursionEven_eq_hittingAfter_excursionOdd M B hk] at hev
  exact ⟨hodd.1, hodd.2, hev.2⟩

/-- For a real martingale `M`, the absolute-value process `|M|` is a submartingale. -/
theorem submartingale_abs {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) :
    Submartingale (fun n ω ↦ |M n ω|) ℱ μ := by
  have heq : (fun n ω ↦ |M n ω|) = M ⊔ (-M) := by ext n ω; exact abs_eq_max_neg
  rw [heq]; exact hM.submartingale.sup hM.neg.submartingale

/-- **Submartingale optional-stopping lower bound at truncated even excursion times**
(Example 1, `arXiv.tex:127`): for `k ≥ 1` and `n : ℕ`,
`k^3 * P(T_{2k-1} ≤ n) ≤ E[|M_{T_{2k-1} ∧ n}|] ≤ E[|M_{T_{2k} ∧ n}|]`. -/
theorem cube_mul_measureReal_excursionOdd_le_integral_abs_excursionEven
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {B : ℝ}
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (k : ℝ) ^ 3 * μ.real {ω | excursionOdd M B k ω ≤ (n : WithTop ℕ)} ≤
      ∫ ω, |stoppedValue M (fun ω' ↦ min (excursionEven M B k ω') (n : WithTop ℕ)) ω| ∂μ := by
  have hsub := submartingale_abs hM
  let τ₁ : Ω → WithTop ℕ := fun ω ↦ min (excursionOdd M B k ω) (n : WithTop ℕ)
  let τ₂ : Ω → WithTop ℕ := fun ω ↦ min (excursionEven M B k ω) (n : WithTop ℕ)
  have hτ₁ : IsStoppingTime ℱ τ₁ :=
    (isStoppingTime_excursionOdd hM.stronglyAdapted B k).min_const n
  have hτ₂ : IsStoppingTime ℱ τ₂ :=
    (isStoppingTime_excursionEven hM.stronglyAdapted B k).min_const n
  have hle : τ₁ ≤ τ₂ := fun ω ↦
    min_le_min_right (n : WithTop ℕ) (excursionOdd_le_excursionEven M B hk ω)
  have hmono := hsub.expected_stoppedValue_mono hτ₁ hτ₂ hle (fun _ ↦ min_le_right _ _)
  have hint₁ : Integrable (fun ω ↦ |stoppedValue M τ₁ ω|) μ :=
    integrable_stoppedValue ℕ hτ₁ hsub.integrable (fun _ ↦ min_le_right _ _)
  let E : Set Ω := {ω | excursionOdd M B k ω ≤ (n : WithTop ℕ)}
  have hE := measurableSet_le_coe (isStoppingTime_excursionOdd hM.stronglyAdapted B k) n
  have hset_le : ∫ ω in E, |stoppedValue M τ₁ ω| ∂μ ≤ ∫ ω, |stoppedValue M τ₁ ω| ∂μ :=
    setIntegral_le_integral hint₁ (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hae : ∀ᵐ ω ∂μ, ω ∈ E → (k : ℝ) ^ 3 ≤ |stoppedValue M τ₁ ω| := by
    filter_upwards [hlimsup, hliminf] with ω hls hli hω
    have hω' : excursionOdd M B k ω ≤ (n : WithTop ℕ) := hω
    have hval : stoppedValue M τ₁ ω = stoppedValue M (excursionOdd M B k) ω := by
      simp only [stoppedValue, τ₁, min_eq_left hω']
    rw [hval]
    exact ((excursionEven_and_excursionOdd_spec_of_frequently hls hli).2 k hk).2.1.le
  have hconst_le : (k : ℝ) ^ 3 * μ.real E ≤ ∫ ω in E, |stoppedValue M τ₁ ω| ∂μ := by
    rw [show (k : ℝ) ^ 3 * μ.real E = ∫ _ in E, (k : ℝ) ^ 3 ∂μ by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top μ E))
      hint₁.integrableOn ((ae_restrict_iff' hE).mpr hae)
  exact (hconst_le.trans hset_le).trans hmono

/-- The randomized stopping time `T^*` of Example 1 (`arXiv.tex:127`): given pairwise disjoint
randomization events `A k` (`k ≥ 2`) with `P(A k) = k^{-2}`, `T^*` equals `T_{2k}`
(`excursionEven M B k`) on `A k` (`k ≥ 2`) and `⊤` otherwise. -/
noncomputable def randomizedExcursionTime {Ω : Type*} (M : ℕ → Ω → ℝ) (B : ℝ)
    (A : ℕ → Set Ω) (ω : Ω) : WithTop ℕ := by
  classical
  exact if h : ∃ k ≥ 2, ω ∈ A k then excursionEven M B (Nat.find h) ω else ⊤

/-- On `A k` (`k ≥ 2`), when the family `A` is pairwise disjoint,
`randomizedExcursionTime M B A ω = excursionEven M B k ω`. -/
theorem randomizedExcursionTime_eq_of_mem {Ω : Type*} (M : ℕ → Ω → ℝ) (B : ℝ)
    {A : ℕ → Set Ω} (hdisj : Pairwise (Function.onFun Disjoint A)) {k : ℕ} (hk : 2 ≤ k)
    {ω : Ω} (hω : ω ∈ A k) :
    randomizedExcursionTime M B A ω = excursionEven M B k ω := by
  classical
  have hex : ∃ j ≥ 2, ω ∈ A j := ⟨k, hk, hω⟩
  unfold randomizedExcursionTime; split_ifs
  have hfind_eq : Nat.find hex = k := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (Nat.find_spec hex).2 hω
  rw [hfind_eq]

/-- The enlarged filtration `ℱ_n ⊔ mR` obtained by adjoining an auxiliary σ-algebra `mR ≤ m0` to
`ℱ` at every time step `n : ℕ`. -/
def enlargedFiltration {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {mR : MeasurableSpace Ω} (hmR : mR ≤ m0) : Filtration ℕ m0 where
  seq n := ℱ n ⊔ mR
  mono' _ _ hij := sup_le_sup_right (ℱ.mono hij) mR
  le' n := sup_le (ℱ.le n) hmR

@[simp]
theorem enlargedFiltration_apply {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {mR : MeasurableSpace Ω} (hmR : mR ≤ m0) (n : ℕ) :
    enlargedFiltration ℱ hmR n = ℱ n ⊔ mR := by
  unfold enlargedFiltration; rfl

/-- When `M` is strongly adapted to `ℱ` and the pairwise disjoint randomization events `A k` are
`mR`-measurable, `randomizedExcursionTime M B A` is a stopping time with respect to
`enlargedFiltration ℱ hmR`. -/
theorem isStoppingTime_randomizedExcursionTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (B : ℝ)
    {mR : MeasurableSpace Ω} (hmR : mR ≤ m0)
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet[mR] (A k))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    IsStoppingTime (enlargedFiltration ℱ hmR) (randomizedExcursionTime M B A) := by
  classical
  intro n
  have heq : {ω | randomizedExcursionTime M B A ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ {k : ℕ | 2 ≤ k}, (A k ∩ {ω | excursionEven M B k ω ≤ (n : WithTop ℕ)}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      unfold randomizedExcursionTime at h
      split_ifs at h with hex
      · exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, h⟩
      · exact (not_le_of_gt (WithTop.coe_lt_top n) h).elim
    · rintro ⟨k, hk, hω, hle⟩
      rwa [randomizedExcursionTime_eq_of_mem M B hdisj hk hω]
  change MeasurableSet[enlargedFiltration ℱ hmR n]
    {ω | randomizedExcursionTime M B A ω ≤ (n : WithTop ℕ)}
  rw [heq, enlargedFiltration_apply]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦
    (le_sup_right (a := ℱ n) _ (hA_meas k)).inter
      (le_sup_left (b := mR) _ ((isStoppingTime_excursionEven hM B k) n))

private lemma setIntegral_eq_measureReal_smul_integral_of_indep
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {m₁ m₂ : MeasurableSpace Ω} (hle₁ : m₁ ≤ m0) (hle₂ : m₂ ≤ m0)
    (hindep : ProbabilityTheory.Indep m₂ m₁ μ)
    {g : Ω → E} (hg : StronglyMeasurable[m₁] g) (hg_int : Integrable g μ)
    {S : Set Ω} (hS : MeasurableSet[m₂] S) :
    ∫ ω in S, g ω ∂μ = μ.real S • ∫ ω, g ω ∂μ := by
  have hce : μ[g | m₂] =ᵐ[μ] fun _ ↦ ∫ ω, g ω ∂μ := condExp_indep_eq hle₁ hle₂ hg hindep.symm
  rw [← setIntegral_condExp hle₂ hg_int hS,
    setIntegral_congr_ae (hle₂ _ hS) (hce.mono fun _ h _ ↦ h), setIntegral_const]

/-- Adjoining an auxiliary σ-algebra `mR` independent of `⨆ n, ℱ n` preserves the martingale
property, enabling Theorem 3.2 to be applied on `enlargedFiltration ℱ hmR`. -/
theorem martingale_enlargedFiltration {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {mR : MeasurableSpace Ω} (hmR : mR ≤ m0)
    (hindep : ProbabilityTheory.Indep mR (⨆ n, ℱ n) μ)
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) :
    Martingale M (enlargedFiltration ℱ hmR) μ := by
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (hM.stronglyAdapted n).mono le_sup_left) hM.integrable fun i s hs ↦ ?_
  let C : Set (Set Ω) :=
    {U | ∃ S R, MeasurableSet[ℱ i] S ∧ MeasurableSet[mR] R ∧ U = S ∩ R}
  have hpi : IsPiSystem C := by
    rintro _ ⟨S₁, R₁, hS₁, hR₁, rfl⟩ _ ⟨S₂, R₂, hS₂, hR₂, rfl⟩ _
    exact ⟨S₁ ∩ S₂, R₁ ∩ R₂, hS₁.inter hS₂, hR₁.inter hR₂,
      Set.inter_inter_inter_comm S₁ R₁ S₂ R₂⟩
  have hgen : enlargedFiltration ℱ hmR i = MeasurableSpace.generateFrom C := by
    rw [enlargedFiltration_apply]
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro S hS
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨S, Set.univ, hS, .univ, (Set.inter_univ S).symm⟩
    · intro R hR
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, R, .univ, hR, (Set.univ_inter R).symm⟩
    · rintro _ ⟨S, R, hS, hR, rfl⟩
      exact (le_sup_left (b := mR) _ hS).inter (le_sup_right (a := ℱ i) _ hR)
  have hsup_le : (⨆ n, ℱ n) ≤ m0 := iSup_le ℱ.le
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic U hU =>
    rcases hU with ⟨S, R, hS, hR, rfl⟩
    have hstep : ∀ k : ℕ, ∫ ω in S ∩ R, M k ω ∂μ = μ.real R • ∫ ω in S, M k ω ∂μ := fun k ↦ by
      have hg : StronglyMeasurable[⨆ n, ℱ n] (S.indicator (M k)) :=
        ((hM.stronglyAdapted k).mono (le_iSup ℱ k)).indicator (le_iSup ℱ i _ hS)
      have h1 := setIntegral_eq_measureReal_smul_integral_of_indep hsup_le hmR hindep hg
        ((hM.integrable k).indicator (ℱ.le i _ hS)) hR
      rwa [setIntegral_indicator (ℱ.le i _ hS), Set.inter_comm,
        integral_indicator (ℱ.le i _ hS)] at h1
    rw [hstep i, hstep (i + 1), hM.setIntegral_eq i.le_succ hS]
  | compl t ht ih =>
    have ht0 : MeasurableSet[m0] t := (enlargedFiltration ℱ hmR).le i _ ht
    have htot : ∫ ω, M i ω ∂μ = ∫ ω, M (i + 1) ω ∂μ := by
      simpa only [setIntegral_univ] using hM.setIntegral_eq i.le_succ .univ
    rw [← integral_add_compl ht0 (hM.integrable i),
      ← integral_add_compl ht0 (hM.integrable (i + 1)), ih] at htot
    exact add_left_cancel htot
  | iUnion f hfd hfm ih =>
    have hfm0 : ∀ k, MeasurableSet[m0] (f k) := fun k ↦ (enlargedFiltration ℱ hmR).le i _ (hfm k)
    rw [integral_iUnion hfm0 hfd (hM.integrable i).integrableOn,
      integral_iUnion hfm0 hfd (hM.integrable (i + 1)).integrableOn]
    exact tsum_congr ih

/-- For each `n : ℕ`, the level set `{ω | randomizedExcursionTime M B A ω = (n : WithTop ℕ)}`
decomposes into the countable union over `k ≥ 2` of
`A k ∩ {ω | excursionEven M B k ω = (n : WithTop ℕ)}`. -/
theorem setOf_randomizedExcursionTime_eq_coe {Ω : Type*} (M : ℕ → Ω → ℝ) (B : ℝ)
    {A : ℕ → Set Ω} (hdisj : Pairwise (Function.onFun Disjoint A)) (n : ℕ) :
    {ω | randomizedExcursionTime M B A ω = (n : WithTop ℕ)} =
      ⋃ k ∈ {k : ℕ | 2 ≤ k}, (A k ∩ {ω | excursionEven M B k ω = (n : WithTop ℕ)}) := by
  classical
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · intro h
    unfold randomizedExcursionTime at h
    split_ifs at h with hex
    · exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, h⟩
    · exact (WithTop.top_ne_coe h).elim
  · rintro ⟨k, hk, hω, hev⟩; rw [randomizedExcursionTime_eq_of_mem M B hdisj hk hω, hev]

/-- Measurability of `{ω | randomizedExcursionTime M B A ω = (n : WithTop ℕ)}`. -/
theorem measurableSet_randomizedExcursionTime_eq_coe
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (B : ℝ)
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (n : ℕ) :
    MeasurableSet {ω | randomizedExcursionTime M B A ω = (n : WithTop ℕ)} :=
  measurableSet_eq_coe (isStoppingTime_randomizedExcursionTime hM B le_rfl hA_meas hdisj) n

/-- Measurability of the finite-stopping event `{ω | randomizedExcursionTime M B A ω < ⊤}`. -/
theorem measurableSet_randomizedExcursionTime_lt_top
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (B : ℝ)
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    MeasurableSet {ω | randomizedExcursionTime M B A ω < ⊤} :=
  measurableSet_lt_top (isStoppingTime_randomizedExcursionTime hM B le_rfl hA_meas hdisj)

/-! ### 2. Integrability, Strict Expectation Bound `|L| < B P(T^* < ∞)`, and Divergence -/

/-- **First conclusion of Example 1 (pointwise a.s. bound, `arXiv.tex:127`)**:
Almost surely on `{ω | randomizedExcursionTime M B A ω < ⊤}`,
`|stoppedValue M (randomizedExcursionTime M B A) ω| < B`. -/
theorem ae_abs_stoppedValue_randomizedExcursionTime_lt
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {M : ℕ → Ω → ℝ} {B : ℝ} (A : ℕ → Set Ω)
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B) :
    ∀ᵐ ω ∂μ, randomizedExcursionTime M B A ω < ⊤ →
      |stoppedValue M (randomizedExcursionTime M B A) ω| < B := by
  classical
  filter_upwards [hlimsup, hliminf] with ω hls hli hlt
  by_cases hex : ∃ k ≥ 2, ω ∈ A k
  · have h_eq : randomizedExcursionTime M B A ω = excursionEven M B (Nat.find hex) ω := by
      unfold randomizedExcursionTime; split_ifs; rfl
    have hval : stoppedValue M (randomizedExcursionTime M B A) ω =
        stoppedValue M (excursionEven M B (Nat.find hex)) ω := by
      simp only [stoppedValue, h_eq]
    rw [hval]
    exact ((excursionEven_and_excursionOdd_spec_of_frequently hls hli).2
      (Nat.find hex) ((by norm_num : 1 ≤ 2).trans (Nat.find_spec hex).1)).2.2
  · unfold randomizedExcursionTime at hlt; split_ifs at hlt
    exact (lt_irrefl ⊤ hlt).elim

/-- **First conclusion of Example 1 (`IntegrableOn` on `{T^* < ⊤}`, `arXiv.tex:127`)**:
`stoppedValue M (randomizedExcursionTime M B A)` is integrable on
`{ω | randomizedExcursionTime M B A ω < ⊤}`. -/
theorem integrableOn_stoppedValue_randomizedExcursionTime
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) {B : ℝ}
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B) :
    IntegrableOn (stoppedValue M (randomizedExcursionTime M B A))
      {ω | randomizedExcursionTime M B A ω < ⊤} μ := by
  let Tstar := randomizedExcursionTime M B A
  let S : Set Ω := {ω | Tstar ω < ⊤}
  rw [← integrable_indicator_iff (measurableSet_randomizedExcursionTime_lt_top hM B hA_meas hdisj)]
  have hlim : ∀ ω, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        {ω' | Tstar ω' = (n : WithTop ℕ)}.indicator (M n) ω)
      atTop (𝓝 (S.indicator (stoppedValue M Tstar) ω)) := fun ω ↦ by
    by_cases hlt : Tstar ω < ⊤
    · have hmem_S : ω ∈ S := hlt
      lift Tstar ω to ℕ using hlt.ne with k hk
      refine tendsto_atTop_of_eventually_const (i₀ := k) fun N hN ↦ ?_
      rw [Set.indicator_of_mem hmem_S, Finset.sum_eq_single k]
      · rw [Set.indicator_of_mem (show ω ∈ {ω' | Tstar ω' = (k : WithTop ℕ)} from hk.symm)]
        simp only [stoppedValue, ← hk]; rfl
      · intro j _ hjk
        exact Set.indicator_of_notMem
          (fun (hEq : Tstar ω = (j : WithTop ℕ)) ↦
            hjk (WithTop.coe_inj.mp (hk.trans hEq).symm)) _
      · exact fun hk_not ↦ (hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))).elim
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      rw [Set.indicator_of_notMem (show ω ∉ S from hlt), Finset.sum_eq_zero]
      exact fun j _ ↦ Set.indicator_of_notMem
        (fun (hj : Tstar ω = (j : WithTop ℕ)) ↦ hlt (hj.trans_lt (WithTop.coe_lt_top j))) _
  have haesm : AEStronglyMeasurable (S.indicator (stoppedValue M Tstar)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun n _ ↦
        ((hM n).mono (ℱ.le n)).aestronglyMeasurable.indicator
          (measurableSet_randomizedExcursionTime_eq_coe hM B hA_meas hdisj n))
      (Eventually.of_forall hlim)
  refine Integrable.of_bound haesm (max B 0) ?_
  filter_upwards [ae_abs_stoppedValue_randomizedExcursionTime_lt A hlimsup hliminf] with ω hω
  by_cases hmem : ω ∈ S
  · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs]; exact (hω hmem).le.trans (le_max_left B 0)
  · rw [Set.indicator_of_notMem hmem, norm_zero]; exact le_max_right B 0

/-- **First conclusion of Example 1 (expectation bound, `arXiv.tex:127`)**:
`E[|M_{T^*}| I(T^* < ∞)] ≤ B * P(T^* < ∞)`. -/
theorem setIntegral_abs_stoppedValue_randomizedExcursionTime_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) {B : ℝ}
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B) :
    ∫ ω in {ω | randomizedExcursionTime M B A ω < ⊤},
      |stoppedValue M (randomizedExcursionTime M B A) ω| ∂μ ≤
        B * μ.real {ω | randomizedExcursionTime M B A ω < ⊤} := by
  let S : Set Ω := {ω | randomizedExcursionTime M B A ω < ⊤}
  have hS := measurableSet_randomizedExcursionTime_lt_top hM B hA_meas hdisj
  rw [show B * μ.real S = ∫ _ in S, B ∂μ by rw [setIntegral_const, smul_eq_mul, mul_comm]]
  refine setIntegral_mono_ae_restrict
    (integrableOn_stoppedValue_randomizedExcursionTime hM hA_meas hdisj hlimsup hliminf).norm
    (integrableOn_const (measure_ne_top μ S)) ?_
  exact (ae_restrict_iff' hS).mpr
    ((ae_abs_stoppedValue_randomizedExcursionTime_lt A hlimsup hliminf).mono
      fun _ hω hmem ↦ (hω hmem).le)

/-- **Strict expectation inequality of Example 1 (`arXiv.tex:127`)**:
*"Letting `L = E M_T I(T < ∞)`, clearly `|L| < B P(T < ∞)`"* whenever `P(T^* < ∞) > 0`. -/
theorem abs_stoppedExpectation_randomizedExcursionTime_lt
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) {B : ℝ}
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B)
    (hpos : 0 < μ.real {ω | randomizedExcursionTime M B A ω < ⊤}) :
    |stoppedExpectation μ M (randomizedExcursionTime M B A)| <
      B * μ.real {ω | randomizedExcursionTime M B A ω < ⊤} := by
  let Tstar := randomizedExcursionTime M B A
  let S : Set Ω := {ω | Tstar ω < ⊤}
  have hS := measurableSet_randomizedExcursionTime_lt_top hM B hA_meas hdisj
  have hint_S := integrableOn_stoppedValue_randomizedExcursionTime hM hA_meas hdisj hlimsup hliminf
  have hint_abs : Integrable (fun ω ↦ |stoppedValue M Tstar ω|) (μ.restrict S) := by
    simpa only [Real.norm_eq_abs] using hint_S.norm
  have hint_B : IntegrableOn (fun _ : Ω ↦ B) S μ := integrableOn_const (measure_ne_top μ S)
  have hlt_ae : ∀ᵐ ω ∂(μ.restrict S), 0 < B - |stoppedValue M Tstar ω| :=
    (ae_restrict_iff' hS).mpr
      ((ae_abs_stoppedValue_randomizedExcursionTime_lt A hlimsup hliminf).mono
        fun _ hω hmem ↦ sub_pos.mpr (hω hmem))
  have hnn_ae : 0 ≤ᵐ[μ.restrict S] fun ω ↦ B - |stoppedValue M Tstar ω| :=
    hlt_ae.mono fun _ h ↦ h.le
  have hdiff_pos : 0 < ∫ ω in S, (B - |stoppedValue M Tstar ω|) ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn_ae) fun hzero ↦ ?_
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnn_ae (hint_B.sub hint_abs)).mp hzero.symm
    have hfalse : ∀ᵐ ω ∂(μ.restrict S), False := by
      filter_upwards [hlt_ae, hae_zero] with ω hlt heq
      change B - |stoppedValue M Tstar ω| = 0 at heq; linarith
    have hμS_zero : μ S = 0 := by
      simpa only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using
        hfalse
    have hreal_zero : μ.real S = 0 := by simp [Measure.real, hμS_zero]
    linarith
  have hsub_int : ∫ ω in S, (B - |stoppedValue M Tstar ω|) ∂μ =
      B * μ.real S - ∫ ω in S, |stoppedValue M Tstar ω| ∂μ := by
    rw [integral_sub hint_B hint_abs, setIntegral_const, smul_eq_mul, mul_comm]
  have hle_abs : |stoppedExpectation μ M Tstar| ≤ ∫ ω in S, |stoppedValue M Tstar ω| ∂μ := by
    rw [stoppedExpectation_def, ← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (stoppedValue M Tstar)
  linarith

/-- Since `A 2 ⊆ {T^* < ⊤}` almost surely and `P(A 2) = 1 / 4`, we have `1 / 4 ≤ P(T^* < ⊤)`. -/
theorem one_fourth_le_measureReal_randomizedExcursionTime_lt_top
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} {B : ℝ} {A : ℕ → Set Ω}
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B)
    (hA_prob : ∀ k : ℕ, 2 ≤ k → μ.real (A k) = ((k : ℝ) ^ 2)⁻¹) :
    (1 / 4 : ℝ) ≤ μ.real {ω | randomizedExcursionTime M B A ω < ⊤} := by
  have hsub_ae : A 2 ≤ᵐ[μ] {ω | randomizedExcursionTime M B A ω < ⊤} := by
    filter_upwards [hlimsup, hliminf] with ω hls hli hω
    rw [randomizedExcursionTime_eq_of_mem M B hdisj (le_refl 2) hω]
    exact (excursionEven_and_excursionOdd_spec_of_frequently hls hli).1 2
  have hle : μ.real (A 2) ≤ μ.real {ω | randomizedExcursionTime M B A ω < ⊤} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)
  have hA2 : μ.real (A 2) = 1 / 4 := by rw [hA_prob 2 (le_refl 2)]; norm_num
  linarith

/-- Under `hA_prob` (`P(A k) = k^{-2}` for `k ≥ 2`) and `hlimsup`/`hliminf`,
`0 < P(T^* < ∞)`. -/
theorem measureReal_randomizedExcursionTime_lt_top_pos
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} {B : ℝ} {A : ℕ → Set Ω}
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B)
    (hA_prob : ∀ k : ℕ, 2 ≤ k → μ.real (A k) = ((k : ℝ) ^ 2)⁻¹) :
    0 < μ.real {ω | randomizedExcursionTime M B A ω < ⊤} :=
  lt_of_lt_of_le (by norm_num)
    (one_fourth_le_measureReal_randomizedExcursionTime_lt_top hdisj hlimsup hliminf hA_prob)

/-- **Strict expectation inequality of Example 1 (`arXiv.tex:127`)** deduced directly from
`P(A k) = k^{-2}` (`k ≥ 2`): `|stoppedExpectation μ M T^*| < B * P(T^* < ∞)`. -/
theorem abs_stoppedExpectation_randomizedExcursionTime_lt_of_prob
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) {B : ℝ}
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B)
    (hA_prob : ∀ k : ℕ, 2 ≤ k → μ.real (A k) = ((k : ℝ) ^ 2)⁻¹) :
    |stoppedExpectation μ M (randomizedExcursionTime M B A)| <
      B * μ.real {ω | randomizedExcursionTime M B A ω < ⊤} :=
  abs_stoppedExpectation_randomizedExcursionTime_lt hM hA_meas hdisj hlimsup hliminf
    (measureReal_randomizedExcursionTime_lt_top_pos hdisj hlimsup hliminf hA_prob)

/-- For a martingale `M` and measurable pairwise disjoint randomization events `A k`,
`|M_{T^* ∧ n}|` is integrable on the whole space for every `n : ℕ`. -/
theorem integrable_abs_stoppedValue_min_randomizedExcursionTime
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (B : ℝ)
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Function.onFun Disjoint A)) (n : ℕ) :
    Integrable
      (fun ω ↦ |stoppedValue M
        (fun ω' ↦ min (randomizedExcursionTime M B A ω') (n : WithTop ℕ)) ω|) μ := by
  let τ : Ω → WithTop ℕ := fun ω' ↦ min (randomizedExcursionTime M B A ω') (n : WithTop ℕ)
  have hτ : IsStoppingTime (enlargedFiltration ℱ le_rfl) τ :=
    (isStoppingTime_randomizedExcursionTime hM.stronglyAdapted B le_rfl hA_meas hA_disj).min_const n
  simpa only [Real.norm_eq_abs] using
    (integrable_stoppedValue ℕ hτ hM.integrable (fun _ ↦ min_le_right _ _)).norm

/-- For a martingale `M` and measurable pairwise disjoint randomization events `A k`,
`|M_{T^* ∧ n}|` is integrable on `{T^* < ⊤}` for every `n : ℕ`. -/
theorem integrableOn_abs_stoppedValue_min_randomizedExcursionTime
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (B : ℝ)
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Function.onFun Disjoint A)) (n : ℕ) :
    IntegrableOn
      (fun ω ↦ |stoppedValue M
        (fun ω' ↦ min (randomizedExcursionTime M B A ω') (n : WithTop ℕ)) ω|)
      {ω | randomizedExcursionTime M B A ω < ⊤} μ :=
  (integrable_abs_stoppedValue_min_randomizedExcursionTime hM B hA_meas hA_disj n).integrableOn

/-- Independence factorization for truncated even excursion times (Example 1, `arXiv.tex:127`):
if `mR` is independent of `⨆ n, ℱ n`, `A k` is `mR`-measurable, and `μ.real (A k) = (k^2)⁻¹`,
then `∫ ω in A k, |M_{T_{2k} ∧ n}(ω)| ∂μ = (k^2)⁻¹ * ∫ ω, |M_{T_{2k} ∧ n}(ω)| ∂μ`. -/
theorem setIntegral_abs_excursionEven_eq_mul
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (B : ℝ)
    {mR : MeasurableSpace Ω} (hmR : mR ≤ m0)
    (hindep : ProbabilityTheory.Indep mR (⨆ n, ℱ n) μ)
    {A : ℕ → Set Ω} {k : ℕ} (hAk_meas : MeasurableSet[mR] (A k))
    (hAk_prob : μ.real (A k) = ((k : ℝ) ^ 2)⁻¹) (n : ℕ) :
    ∫ ω in A k,
      |stoppedValue M (fun ω' ↦ min (excursionEven M B k ω') (n : WithTop ℕ)) ω| ∂μ =
        ((k : ℝ) ^ 2)⁻¹ *
          ∫ ω, |stoppedValue M (fun ω' ↦ min (excursionEven M B k ω') (n : WithTop ℕ)) ω| ∂μ := by
  let τ : Ω → WithTop ℕ := fun ω' ↦ min (excursionEven M B k ω') (n : WithTop ℕ)
  have hτ : IsStoppingTime ℱ τ := (isStoppingTime_excursionEven hM.stronglyAdapted B k).min_const n
  have hg : StronglyMeasurable[⨆ j, ℱ j] (fun ω ↦ |stoppedValue M τ ω|) :=
    (continuous_abs.comp_stronglyMeasurable
      (stronglyMeasurable_stoppedValue_of_le
        hM.stronglyAdapted.isStronglyProgressive_of_discrete hτ (fun _ ↦ min_le_right _ _))).mono
      (le_iSup ℱ n)
  have hint : Integrable (fun ω ↦ |stoppedValue M τ ω|) μ := by
    simpa only [Real.norm_eq_abs] using
      (integrable_stoppedValue ℕ hτ hM.integrable (fun _ ↦ min_le_right _ _)).norm
  rw [setIntegral_eq_measureReal_smul_integral_of_indep (iSup_le ℱ.le) hmR hindep hg hint hAk_meas,
    smul_eq_mul, hAk_prob]

/-- **Second conclusion of Example 1 (divergence of truncated stopped expectations,
`arXiv.tex:127`)**: For a martingale `M` with `limsup_{n → ∞} |M_n| = ∞` a.s. and
`liminf_{n → ∞} |M_n| < B` a.s., and pairwise disjoint `mR`-measurable randomization events `A k`
(`k ≥ 2`) of probability `k^{-2}` with `mR` independent of `⨆ n, ℱ n`,
`lim_{n → ∞} ∫ ω in {T^* < ⊤}, |M_{T^* ∧ n}(ω)| ∂μ = ∞`. -/
theorem tendsto_setIntegral_abs_stoppedValue_min_randomizedExcursionTime_atTop
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {B : ℝ}
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B)
    {mR : MeasurableSpace Ω} (hmR : mR ≤ m0)
    (hindep : ProbabilityTheory.Indep mR (⨆ n, ℱ n) μ)
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet[mR] (A k))
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (hA_prob : ∀ k : ℕ, 2 ≤ k → μ.real (A k) = ((k : ℝ) ^ 2)⁻¹) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω in {ω | randomizedExcursionTime M B A ω < ⊤},
        |stoppedValue M
          (fun ω' ↦ min (randomizedExcursionTime M B A ω') (n : WithTop ℕ)) ω| ∂μ)
      atTop atTop := by
  let S : Set Ω := {ω | randomizedExcursionTime M B A ω < ⊤}
  let fn : ℕ → Ω → ℝ := fun n ω ↦
    |stoppedValue M (fun ω' ↦ min (randomizedExcursionTime M B A ω') (n : WithTop ℕ)) ω|
  have hA_meas0 : ∀ k, MeasurableSet[m0] (A k) := fun k ↦ hmR _ (hA_meas k)
  have h_term_le : ∀ (k : ℕ), 2 ≤ k → ∀ n : ℕ,
      (k : ℝ) * μ.real {ω | excursionOdd M B k ω ≤ (n : WithTop ℕ)} ≤
        ∫ ω in A k ∩ S, fn n ω ∂μ := fun k hk n ↦ by
    have hk1 : 1 ≤ k := (by norm_num : 1 ≤ 2).trans hk
    have h_ae_eq : ∀ᵐ ω ∂μ, ω ∈ A k → (ω ∈ S ∧
        fn n ω =
          |stoppedValue M (fun ω' ↦ min (excursionEven M B k ω') (n : WithTop ℕ)) ω|) := by
      filter_upwards [hlimsup, hliminf] with ω hls hli hω
      have hrand := randomizedExcursionTime_eq_of_mem M B hA_disj hk hω
      refine ⟨by
        change randomizedExcursionTime M B A ω < ⊤; rw [hrand]
        exact (excursionEven_and_excursionOdd_spec_of_frequently hls hli).1 k,
        by dsimp only [fn, stoppedValue]; rw [hrand]⟩
    have h_int_eq : ∫ ω in A k ∩ S, fn n ω ∂μ =
        ∫ ω in A k,
          |stoppedValue M (fun ω' ↦ min (excursionEven M B k ω') (n : WithTop ℕ)) ω| ∂μ := by
      have h_ae_S : (A k ∩ S : Set Ω) =ᵐ[μ] A k :=
        h_ae_eq.mono fun _ hω ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hω h).1⟩⟩
      rw [setIntegral_congr_set h_ae_S]
      exact setIntegral_congr_ae (hA_meas0 k) (h_ae_eq.mono fun _ hω hmem ↦ (hω hmem).2)
    rw [h_int_eq, setIntegral_abs_excursionEven_eq_mul hM B hmR hindep (hA_meas k) (hA_prob k hk) n]
    have hcube := cube_mul_measureReal_excursionOdd_le_integral_abs_excursionEven
      hM hlimsup hliminf hk1 n
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (k : ℝ) * μ.real {ω | excursionOdd M B k ω ≤ (n : WithTop ℕ)}
        = ((k : ℝ) ^ 2)⁻¹ *
            ((k : ℝ) ^ 3 * μ.real {ω | excursionOdd M B k ω ≤ (n : WithTop ℕ)}) := by field_simp
      _ ≤ ((k : ℝ) ^ 2)⁻¹ *
            ∫ ω, |stoppedValue M (fun ω' ↦ min (excursionEven M B k ω') (n : WithTop ℕ)) ω| ∂μ :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
  have h_prob_tendsto : ∀ (k : ℕ), 2 ≤ k →
      Tendsto (fun n : ℕ ↦ μ.real {ω | excursionOdd M B k ω ≤ (n : WithTop ℕ)})
        atTop (𝓝 1) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (by norm_num : 1 ≤ 2).trans hk
    have hmono : Monotone (fun n : ℕ ↦ {ω | excursionOdd M B k ω ≤ (n : WithTop ℕ)}) :=
      fun _ _ hmn _ hω ↦ hω.trans (WithTop.coe_le_coe.mpr hmn)
    have htend_enn := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
    have h_univ : (⋃ n : ℕ, {ω | excursionOdd M B k ω ≤ (n : WithTop ℕ)}) =ᵐ[μ] Set.univ := by
      rw [← setOf_lt_top_eq_iUnion_le]
      filter_upwards [hlimsup, hliminf] with ω hls hli
      exact ⟨fun _ ↦ Set.mem_univ _,
        fun _ ↦ ((excursionEven_and_excursionOdd_spec_of_frequently hls hli).2 k hk1).1⟩
    rw [measure_congr h_univ, measure_univ] at htend_enn
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend_enn
  rw [Filter.tendsto_atTop_atTop]
  intro C
  obtain ⟨K, hK2, _⟩ : ∃ K : ℕ, 2 ≤ K ∧ C + 1 ≤ (K : ℝ) :=
    ⟨max 2 (Nat.ceil (C + 1)), le_max_left _ _,
      (Nat.le_ceil (C + 1)).trans (Nat.cast_le.mpr (le_max_right _ _))⟩
  have h_lim_K : Tendsto
      (fun n : ℕ ↦ (K : ℝ) * μ.real {ω | excursionOdd M B K ω ≤ (n : WithTop ℕ)})
      atTop (𝓝 (K : ℝ)) := by
    simpa only [mul_one] using (h_prob_tendsto K hK2).const_mul (K : ℝ)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (h_lim_K.eventually (eventually_gt_nhds (by linarith : C < (K : ℝ))))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h3 : ∫ ω in A K ∩ S, fn n ω ∂μ ≤ ∫ ω in S, fn n ω ∂μ :=
    setIntegral_mono_set
      (integrableOn_abs_stoppedValue_min_randomizedExcursionTime hM B hA_meas0 hA_disj n)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ hω ↦ hω.2)
  exact ((hN n hn).le.trans (h_term_le K hK2 n)).trans h3

/-- **Unconditional divergence corollary of Example 1 (`arXiv.tex:127`)**:
under the hypotheses of `tendsto_setIntegral_abs_stoppedValue_min_randomizedExcursionTime_atTop`,
the full truncated expectations also diverge:
`lim_{n → ∞} ∫ ω, |M_{T^* ∧ n}(ω)| ∂μ = ∞`. -/
theorem tendsto_integral_abs_stoppedValue_min_randomizedExcursionTime_atTop
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {B : ℝ}
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B)
    {mR : MeasurableSpace Ω} (hmR : mR ≤ m0)
    (hindep : ProbabilityTheory.Indep mR (⨆ n, ℱ n) μ)
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet[mR] (A k))
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (hA_prob : ∀ k : ℕ, 2 ≤ k → μ.real (A k) = ((k : ℝ) ^ 2)⁻¹) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω,
        |stoppedValue M
          (fun ω' ↦ min (randomizedExcursionTime M B A ω') (n : WithTop ℕ)) ω| ∂μ)
      atTop atTop :=
  tendsto_atTop_mono
    (fun n ↦ setIntegral_le_integral
      (integrable_abs_stoppedValue_min_randomizedExcursionTime hM B (fun k ↦ hmR _ (hA_meas k))
        hA_disj n)
      (Eventually.of_forall fun _ ↦ abs_nonneg _))
    (tendsto_setIntegral_abs_stoppedValue_min_randomizedExcursionTime_atTop
      hM hlimsup hliminf hmR hindep hA_meas hA_disj hA_prob)

/-- **Combined Summary of Example 1 (`arXiv.tex:127`)**: for any mean-zero martingale `M` with
`limsup |M_n| = ∞` a.s. and `liminf |M_n| < B` a.s., and independent randomization events `A k`
(`k ≥ 2`) with `P(A k) = k^{-2}`, `T^*` is an extended-valued stopping time for
`enlargedFiltration ℱ hmR` satisfying `IntegrableOn (stoppedValue M T^*) {T^* < ⊤} μ`,
`0 < P(T^* < ⊤)`, `|stoppedExpectation μ M T^*| < B * P(T^* < ⊤)`, the Theorem 3.2 tail-limit
identity `∫_{T^* > n} M_n ∂μ → -stoppedExpectation μ M T^*`, and divergence of truncated absolute
expectations `lim E[|M_{T^* ∧ n}| I(T^* < ⊤)] = ∞`. -/
theorem example1_randomizedExcursionTime_summary
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0) {B : ℝ}
    (hlimsup : ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|)
    (hliminf : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < B)
    {mR : MeasurableSpace Ω} (hmR : mR ≤ m0)
    (hindep : ProbabilityTheory.Indep mR (⨆ n, ℱ n) μ)
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet[mR] (A k))
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (hA_prob : ∀ k : ℕ, 2 ≤ k → μ.real (A k) = ((k : ℝ) ^ 2)⁻¹) :
    IsStoppingTime (enlargedFiltration ℱ hmR) (randomizedExcursionTime M B A) ∧
      IntegrableOn (stoppedValue M (randomizedExcursionTime M B A))
        {ω | randomizedExcursionTime M B A ω < ⊤} μ ∧
      0 < μ.real {ω | randomizedExcursionTime M B A ω < ⊤} ∧
      |stoppedExpectation μ M (randomizedExcursionTime M B A)| <
        B * μ.real {ω | randomizedExcursionTime M B A ω < ⊤} ∧
      Tendsto
        (fun n : ℕ ↦ ∫ ω in {ω | (n : WithTop ℕ) < randomizedExcursionTime M B A ω}, M n ω ∂μ)
        atTop (𝓝 (-stoppedExpectation μ M (randomizedExcursionTime M B A))) ∧
      Tendsto
        (fun n : ℕ ↦ ∫ ω in {ω | randomizedExcursionTime M B A ω < ⊤},
          |stoppedValue M
            (fun ω' ↦ min (randomizedExcursionTime M B A ω') (n : WithTop ℕ)) ω| ∂μ)
        atTop atTop := by
  have hA_meas0 : ∀ k, MeasurableSet[m0] (A k) := fun k ↦ hmR _ (hA_meas k)
  have hTstar := isStoppingTime_randomizedExcursionTime hM.stronglyAdapted B hmR hA_meas hA_disj
  have hint := integrableOn_stoppedValue_randomizedExcursionTime hM.stronglyAdapted
    hA_meas0 hA_disj hlimsup hliminf
  have hM_enl : Martingale M (enlargedFiltration ℱ hmR) μ :=
    martingale_enlargedFiltration hmR hindep hM
  refine ⟨hTstar, hint,
    measureReal_randomizedExcursionTime_lt_top_pos hA_disj hlimsup hliminf hA_prob,
    abs_stoppedExpectation_randomizedExcursionTime_lt_of_prob hM.stronglyAdapted
      hA_meas0 hA_disj hlimsup hliminf hA_prob,
    tendsto_setIntegral_gt_eq_neg_stoppedExpectation hM_enl hM0 hTstar hint,
    tendsto_setIntegral_abs_stoppedValue_min_randomizedExcursionTime_atTop
      hM hlimsup hliminf hmR hindep hA_meas hA_disj hA_prob⟩

/-! ### 3. Concrete Non-Vacuity Witness for Example 1 -/

private noncomputable def exCoinMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)

private lemma isProbabilityMeasure_exCoinMeasure : IsProbabilityMeasure exCoinMeasure :=
  ⟨by simp [exCoinMeasure, ENNReal.inv_two_add_inv_two]⟩

private noncomputable def exWalkMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ exCoinMeasure)

private lemma isProbabilityMeasure_exWalkMeasure : IsProbabilityMeasure exWalkMeasure := by
  have : IsProbabilityMeasure exCoinMeasure := isProbabilityMeasure_exCoinMeasure
  rw [exWalkMeasure]
  infer_instance

private def exCoordFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq n := ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance
  mono' _ _ hij := biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hij
  le' _ := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

private def exBoolSign (b : Bool) : ℝ := if b then 1 else -1

private def exSign (n : ℕ) (ω : ℕ → Bool) : ℝ := exBoolSign (ω n)

private noncomputable def exWalkMartingale : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun ω ↦
      if exWalkMartingale n ω = 0 then ((n + 1 : ℕ) : ℝ) * exSign n ω
      else exWalkMartingale n ω * (1 - exSign n ω)

private lemma exWalkMartingale_succ (n : ℕ) (ω : ℕ → Bool) :
    exWalkMartingale (n + 1) ω =
      if exWalkMartingale n ω = 0 then ((n + 1 : ℕ) : ℝ) * exSign n ω
      else exWalkMartingale n ω * (1 - exSign n ω) := rfl

private lemma exWalkMartingale_stronglyAdapted :
    StronglyAdapted exCoordFiltration exWalkMartingale := fun n ↦ by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    have hprev := ih.mono (exCoordFiltration.mono (Nat.le_succ n))
    have hsign : StronglyMeasurable[exCoordFiltration (n + 1)] (exSign n) :=
      ((Measurable.of_discrete (f := exBoolSign)).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable.mono
        (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl : _ ≤ exCoordFiltration (n + 1))
    exact StronglyMeasurable.ite (measurableSet_eq_fun hprev.measurable measurable_const)
      (stronglyMeasurable_const.mul hsign) (hprev.mul (stronglyMeasurable_const.sub hsign))

private lemma exWalkMartingale_bdd (n : ℕ) : ∃ C : ℝ, ∀ ω, |exWalkMartingale n ω| ≤ C := by
  induction n with
  | zero => exact ⟨0, fun _ ↦ by simp [exWalkMartingale]⟩
  | succ n ih =>
    rcases ih with ⟨C, hC⟩
    refine ⟨max (n + 1 : ℝ) (2 * C), fun ω ↦ ?_⟩
    have h1 : |exSign n ω| = 1 := by by_cases h : ω n <;> simp [exSign, exBoolSign, h]
    have h2 : |1 - exSign n ω| ≤ 2 := by by_cases h : ω n <;> norm_num [exSign, exBoolSign, h]
    rw [exWalkMartingale_succ]; split_ifs
    · rw [abs_mul, h1, mul_one, abs_of_nonneg (by positivity)]
      push_cast; exact le_max_left _ _
    · rw [abs_mul]
      exact (mul_le_mul (hC ω) h2 (abs_nonneg _)
        (le_trans (abs_nonneg _) (hC ω))).trans (by linarith [le_max_right (n + 1 : ℝ) (2 * C)])

private lemma martingale_exWalkMartingale :
    Martingale exWalkMartingale exCoordFiltration exWalkMeasure := by
  have : IsProbabilityMeasure exCoinMeasure := isProbabilityMeasure_exCoinMeasure
  have : IsProbabilityMeasure exWalkMeasure := isProbabilityMeasure_exWalkMeasure
  have hind_all : ProbabilityTheory.iIndep
      (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance) exWalkMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ exCoinMeasure)
      (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  have hint : ∀ n, Integrable (exWalkMartingale n) exWalkMeasure := fun n ↦ by
    rcases exWalkMartingale_bdd n with ⟨C, hC⟩
    exact Integrable.of_bound
      ((exWalkMartingale_stronglyAdapted n).mono (exCoordFiltration.le n)).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  refine martingale_of_condExp_sub_eq_zero_nat exWalkMartingale_stronglyAdapted hint fun n ↦ ?_
  let H : (ℕ → Bool) → ℝ := fun ω ↦
    if exWalkMartingale n ω = 0 then ((n + 1 : ℕ) : ℝ) else -exWalkMartingale n ω
  have hsub : exWalkMartingale (n + 1) - exWalkMartingale n = H * exSign n := by
    ext ω; simp only [Pi.sub_apply, Pi.mul_apply, H]; dsimp only [exWalkMartingale]
    split_ifs with h0 <;> simp [h0]; ring
  have hH_meas : StronglyMeasurable[exCoordFiltration n] H :=
    StronglyMeasurable.ite
      (measurableSet_eq_fun (exWalkMartingale_stronglyAdapted n).measurable measurable_const)
      stronglyMeasurable_const (exWalkMartingale_stronglyAdapted n).neg
  have hsign_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance]
      (exSign n) :=
    ((Measurable.of_discrete (f := exBoolSign)).comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hsign_int : Integrable (exSign n) exWalkMeasure :=
    Integrable.of_bound ((Measurable.of_discrete (f := exBoolSign)).comp
      (measurable_pi_apply n)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; by_cases h : ω n <;> simp [exSign, exBoolSign, h])
  have hind_n : ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance)
      (exCoordFiltration n) exWalkMeasure := by
    have hdisj : Disjoint ({n} : Set ℕ) {k : ℕ | k < n} :=
      Set.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Set.mem_singleton_iff] at hk1; simp only [Set.mem_ofPred_eq] at hk2; omega
    simpa [exCoordFiltration] using ProbabilityTheory.indep_iSup_of_disjoint
      (fun k ↦ (measurable_pi_apply k).comap_le) hind_all hdisj
  have hsign_mean : ∫ ω, exSign n ω ∂exWalkMeasure = 0 := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ exCoinMeasure) n
    have h_eq : ∫ ω, exSign n ω ∂exWalkMeasure = ∫ b : Bool, exBoolSign b ∂exCoinMeasure := by
      rw [exWalkMeasure]
      conv_rhs =>
        rw [← hmp.map_eq, integral_map (measurable_pi_apply n).aemeasurable
          (Measurable.of_discrete (f := exBoolSign)).aestronglyMeasurable]
      rfl
    rw [h_eq, exCoinMeasure, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · norm_num [exBoolSign, ENNReal.toReal_inv]
    all_goals exact Integrable.smul_measure Integrable.of_finite (by norm_num)
  have hce_sign : exWalkMeasure[exSign n | exCoordFiltration n] =ᵐ[exWalkMeasure] 0 := by
    have h1 := condExp_indep_eq (measurable_pi_apply n).comap_le (exCoordFiltration.le n)
      hsign_meas hind_n
    rwa [hsign_mean] at h1
  rw [hsub]
  refine (condExp_mul_of_stronglyMeasurable_left hH_meas (hsub ▸ (hint (n + 1)).sub (hint n))
    hsign_int).trans ?_
  filter_upwards [hce_sign] with ω hω; simp [Pi.mul_apply, hω]

private lemma ae_frequently_true_exWalkMeasure :
    ∀ᵐ ω ∂exWalkMeasure, ∀ m : ℕ, ∃ n ≥ m, ω n = true := by
  have : IsProbabilityMeasure exCoinMeasure := isProbabilityMeasure_exCoinMeasure
  have hnull : ∀ m : ℕ, exWalkMeasure {ω : ℕ → Bool | ∀ n ≥ m, ω n = false} = 0 := fun m ↦ by
    have hle_pow : ∀ k : ℕ,
        exWalkMeasure {ω : ℕ → Bool | ∀ n ≥ m, ω n = false} ≤ ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
      have hsub : {ω : ℕ → Bool | ∀ n ≥ m, ω n = false} ⊆
          Set.pi (Finset.Ico m (m + k)) (fun _ ↦ ({false} : Set Bool)) :=
        fun _ hω j hj ↦ hω j (Finset.mem_Ico.mp hj).1
      have hmeas : exWalkMeasure (Set.pi (Finset.Ico m (m + k)) (fun _ ↦ ({false} : Set Bool))) =
          ((2 : ℝ≥0∞)⁻¹) ^ k := by
        rw [exWalkMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
        have hcoin : exCoinMeasure {false} = (2 : ℝ≥0∞)⁻¹ := by simp [exCoinMeasure]
        simp_rw [hcoin, Finset.prod_const, Nat.card_Ico, show m + k - m = k by omega]
      exact (measure_mono hsub).trans_eq hmeas
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      (Eventually.of_forall hle_pow)) zero_le
  rw [ae_iff, show {ω : ℕ → Bool | ¬ ∀ m : ℕ, ∃ n ≥ m, ω n = true} =
      ⋃ m : ℕ, {ω : ℕ → Bool | ∀ n ≥ m, ω n = false} by
    ext ω; simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_and, Bool.not_eq_true,
      Set.mem_iUnion]]
  exact measure_iUnion_null hnull

private lemma ae_limsup_and_liminf_exWalkMartingale :
    (∀ᵐ ω ∂exWalkMeasure, ∀ C : ℝ, ∃ᶠ j in atTop, C < |exWalkMartingale j ω|) ∧
      (∀ᵐ ω ∂exWalkMeasure, ∃ᶠ j in atTop, |exWalkMartingale j ω| < 1) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_frequently_true_exWalkMeasure] with ω hω C
    rw [frequently_atTop]; intro N
    obtain ⟨n, hn, htrue⟩ := hω (max N (Nat.ceil (max C 0)))
    have hC_le : C ≤ (n : ℝ) := (le_max_left C 0).trans ((Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_max_right N _) hn))
    have hN_le : N ≤ n := (le_max_left _ _).trans hn
    by_cases h0 : exWalkMartingale n ω = 0
    · refine ⟨n + 1, hN_le.trans (Nat.le_succ n), ?_⟩
      have hval : exWalkMartingale (n + 1) ω = ((n + 1 : ℕ) : ℝ) := by
        simp [exWalkMartingale_succ, h0, exSign, exBoolSign, htrue]
      rw [hval, abs_of_nonneg (by positivity)]; push_cast; linarith
    · refine ⟨n + 2, hN_le.trans (by omega), ?_⟩
      have hzero : exWalkMartingale (n + 1) ω = 0 := by
        simp [exWalkMartingale_succ, h0, exSign, exBoolSign, htrue]
      have hval : exWalkMartingale (n + 2) ω = ((n + 2 : ℕ) : ℝ) * exSign (n + 1) ω := by
        rw [exWalkMartingale_succ, hzero]
        split_ifs with hcond
        · push_cast; ring
        · exact (hcond rfl).elim
      have hs : |exSign (n + 1) ω| = 1 := by by_cases h : ω (n + 1) <;> simp [exSign, exBoolSign, h]
      rw [hval, abs_mul, hs, mul_one, abs_of_nonneg (by positivity)]; push_cast; linarith
  · filter_upwards [ae_frequently_true_exWalkMeasure] with ω hω
    rw [frequently_atTop]; intro N
    obtain ⟨n, hn, htrue⟩ := hω N
    by_cases h0 : exWalkMartingale n ω = 0
    · exact ⟨n, hn, by simp [h0]⟩
    · refine ⟨n + 1, hn.trans (Nat.le_succ n), ?_⟩
      have hzero : exWalkMartingale (n + 1) ω = 0 := by
        simp [exWalkMartingale_succ, h0, exSign, exBoolSign, htrue]
      simp [hzero]

private noncomputable def exRandTailSum : ℝ≥0∞ :=
  ∑' k : ℕ, (((k + 2 : ℕ) : ℝ≥0∞) ^ 2)⁻¹

private lemma exRandTailSum_le_one : exRandTailSum ≤ 1 := by
  rw [exRandTailSum, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let N := s.sup id + 1
  have hle_range : ∑ k ∈ s, (((k + 2 : ℕ) : ℝ≥0∞) ^ 2)⁻¹ ≤
      ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ≥0∞) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hreal_bound : ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
    have hterm : ∀ k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹ := fun k ↦ by
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      rw [inv_sub_inv hk1.ne' hk2.ne',
        show ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_div, sq]
      exact inv_anti₀ (mul_pos hk1 hk2) (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ (k + 1)) hk2.le)
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) N
    have hsum_le : ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        ((0 + 1 : ℕ) : ℝ)⁻¹ - ((N + 1 : ℕ) : ℝ)⁻¹ :=
      (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq htel
    have h1 : ((0 + 1 : ℕ) : ℝ)⁻¹ = 1 := by norm_num
    have hpos : 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  have heq_enn : ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ≥0∞) ^ 2)⁻¹ =
      ENNReal.ofReal (∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
  exact hle_range.trans (heq_enn ▸ ENNReal.ofReal_le_one.mpr hreal_bound)

private noncomputable def exRandWeight : ℕ → ℝ≥0∞
  | 0 => 1 - exRandTailSum
  | 1 => 0
  | k + 2 => (((k + 2 : ℕ) : ℝ≥0∞) ^ 2)⁻¹

private noncomputable def exRandMeasure : Measure ℕ :=
  Measure.count.withDensity exRandWeight

private lemma isProbabilityMeasure_exRandMeasure : IsProbabilityMeasure exRandMeasure := by
  constructor
  rw [exRandMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  rw [tsum_eq_zero_add' (f := exRandWeight) CompleteLattice.summable,
    tsum_eq_zero_add' (f := fun k ↦ exRandWeight (k + 1)) CompleteLattice.summable]
  change (1 - exRandTailSum) + (0 + exRandTailSum) = 1
  rw [zero_add]
  exact tsub_add_cancel_of_le exRandTailSum_le_one

private lemma exRandMeasure_real_singleton_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    exRandMeasure.real {k} = ((k : ℝ) ^ 2)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hw : exRandMeasure {m + 2} = (((m + 2 : ℕ) : ℝ≥0∞) ^ 2)⁻¹ := by
    rw [exRandMeasure, withDensity_apply _ (MeasurableSet.singleton _), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, Measure.count_singleton (m + 2), one_smul]; rfl
  rw [measureReal_def, hw, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- **Concrete non-vacuity witness for Example 1 (`arXiv.tex:127`)**: on the product probability
space `(ℕ → Bool) × ℕ` equipped with `exWalkMeasure.prod exRandMeasure`, the doubling-reset
martingale `M n (ω, r) = exWalkMartingale n ω` (`B = 1`) and independent randomization events
`A k = {p | p.2 = k}` (`k ≥ 2`, `P(A k) = k^{-2}`) jointly satisfy every hypothesis of Example 1
and therefore exhibit `E[|M_{T^*}| I(T^* < ∞)] < ∞`, `0 < P(T^* < ∞)`,
`|stoppedExpectation μ M T^*| < P(T^* < ∞)`, and `lim_{n → ∞} E[|M_{T^* ∧ n}| I(T^* < ∞)] = ∞`. -/
theorem exists_nonvacuous_example1_witness :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (mR : MeasurableSpace Ω) (_ : mR ≤ m0)
      (M : ℕ → Ω → ℝ) (A : ℕ → Set Ω),
      Martingale M ℱ μ ∧
      (∫ ω, M 0 ω ∂μ = 0) ∧
      (∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ j in atTop, C < |M j ω|) ∧
      (∀ᵐ ω ∂μ, ∃ᶠ j in atTop, |M j ω| < 1) ∧
      ProbabilityTheory.Indep mR (⨆ n, ℱ n) μ ∧
      (∀ k, MeasurableSet[mR] (A k)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ k : ℕ, 2 ≤ k → μ.real (A k) = ((k : ℝ) ^ 2)⁻¹) ∧
      IntegrableOn (stoppedValue M (randomizedExcursionTime M 1 A))
        {ω | randomizedExcursionTime M 1 A ω < ⊤} μ ∧
      0 < μ.real {ω | randomizedExcursionTime M 1 A ω < ⊤} ∧
      |stoppedExpectation μ M (randomizedExcursionTime M 1 A)| <
        1 * μ.real {ω | randomizedExcursionTime M 1 A ω < ⊤} ∧
      Tendsto
        (fun n : ℕ ↦ ∫ ω in {ω | randomizedExcursionTime M 1 A ω < ⊤},
          |stoppedValue M
            (fun ω' ↦ min (randomizedExcursionTime M 1 A ω') (n : WithTop ℕ)) ω| ∂μ)
        atTop atTop := by
  have : IsProbabilityMeasure exWalkMeasure := isProbabilityMeasure_exWalkMeasure
  have : IsProbabilityMeasure exRandMeasure := isProbabilityMeasure_exRandMeasure
  let Ω := (ℕ → Bool) × ℕ
  let μ : Measure Ω := exWalkMeasure.prod exRandMeasure
  have hprob : IsProbabilityMeasure μ := inferInstance
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun n ↦ (exCoordFiltration n).comap Prod.fst
      mono' := fun _ _ hij ↦ MeasurableSpace.comap_mono (exCoordFiltration.mono hij)
      le' := fun n ↦ le_trans (MeasurableSpace.comap_mono (exCoordFiltration.le n))
        measurable_fst.comap_le }
  let mRPack : { m : MeasurableSpace Ω // m ≤ Prod.instMeasurableSpace } :=
    ⟨MeasurableSpace.comap (Prod.snd : Ω → ℕ) Nat.instMeasurableSpace,
      (measurable_snd : Measurable (Prod.snd : Ω → ℕ)).comap_le⟩
  let M : ℕ → Ω → ℝ := fun n p ↦ exWalkMartingale n p.1
  let A : ℕ → Set Ω := fun k ↦ if 2 ≤ k then {p : Ω | p.2 = k} else ∅
  have hmp : MeasurePreserving Prod.fst μ exWalkMeasure := measurePreserving_fst
  have hM : Martingale M ℱ μ := by
    have hadp : StronglyAdapted ℱ M := fun n ↦
      ((exWalkMartingale_stronglyAdapted n).measurable.comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hint : ∀ n, Integrable (M n) μ := fun n ↦ by
      rcases exWalkMartingale_bdd n with ⟨C, hC⟩
      exact Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable C
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC p.1)
    refine martingale_of_setIntegral_eq_succ hadp hint fun i _ hs ↦ ?_
    rcases hs with ⟨t, ht, rfl⟩
    have ht0 : MeasurableSet t := exCoordFiltration.le i _ ht
    have hstep : ∀ k : ℕ,
        ∫ p in Prod.fst ⁻¹' t, M k p ∂μ = ∫ ω in t, exWalkMartingale k ω ∂exWalkMeasure := by
      intro k
      have hind_eq : (Prod.fst ⁻¹' t).indicator (M k) =
          fun p : Ω ↦ (t.indicator (exWalkMartingale k)) p.1 := by
        ext p; by_cases hp : p.1 ∈ t <;> simp [M, hp]
      have haesm : AEStronglyMeasurable (t.indicator (exWalkMartingale k)) exWalkMeasure :=
        ((exWalkMartingale_stronglyAdapted k).mono (exCoordFiltration.le k)).aestronglyMeasurable
          |>.indicator ht0
      have haesm_map : AEStronglyMeasurable (t.indicator (exWalkMartingale k))
          (Measure.map Prod.fst μ) := hmp.map_eq.symm ▸ haesm
      rw [← integral_indicator (ht0.preimage measurable_fst), hind_eq, ← integral_indicator ht0]
      conv_rhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable haesm_map]
    rw [hstep i, hstep (i + 1), martingale_exWalkMartingale.setIntegral_eq i.le_succ ht]
  have hM0 : ∫ p, M 0 p ∂μ = 0 := by
    rw [show (fun p ↦ M 0 p) = fun _ ↦ 0 by ext p; rfl, integral_zero]
  have hlim_pair := ae_limsup_and_liminf_exWalkMartingale
  have hlimsup := hmp.quasiMeasurePreserving.ae hlim_pair.1
  have hliminf := hmp.quasiMeasurePreserving.ae hlim_pair.2
  have hindep_fst :
      ProbabilityTheory.Indep mRPack.1
        (MeasurableSpace.comap (Prod.fst : Ω → ℕ → Bool) inferInstance) μ := by
    rw [ProbabilityTheory.Indep_iff]
    rintro _ _ ⟨s₂, _, rfl⟩ ⟨s₁, _, rfl⟩
    have h1 : (Prod.snd : Ω → ℕ) ⁻¹' s₂ = (Set.univ : Set (ℕ → Bool)) ×ˢ s₂ := by
      ext p; simp [Set.mem_prod]
    have h2 : (Prod.fst : Ω → ℕ → Bool) ⁻¹' s₁ = s₁ ×ˢ (Set.univ : Set ℕ) := by
      ext p; simp [Set.mem_prod]
    have h12 : ((Prod.snd : Ω → ℕ) ⁻¹' s₂) ∩ ((Prod.fst : Ω → ℕ → Bool) ⁻¹' s₁) =
        s₁ ×ˢ s₂ := by
      ext p; simp [Set.mem_prod, and_comm]
    rw [h12, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
      measure_univ, one_mul, mul_one, mul_comm]
  have hindep : ProbabilityTheory.Indep mRPack.1 (⨆ n, ℱ n) μ :=
    ProbabilityTheory.indep_of_indep_of_le_right hindep_fst
      (iSup_le fun n ↦ MeasurableSpace.comap_mono (exCoordFiltration.le n))
  have hA_meas : ∀ k, MeasurableSet[mRPack.1] (A k) := fun k ↦ by
    dsimp only [A]; split_ifs
    · exact ⟨{k}, MeasurableSet.singleton k, rfl⟩
    · exact @MeasurableSet.empty Ω mRPack.1
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦ by
    dsimp only [Function.onFun, A]; split_ifs
    · exact Set.disjoint_left.mpr fun p hi hj ↦ hij (hi.symm.trans hj)
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hA_prob : ∀ k : ℕ, 2 ≤ k → μ.real (A k) = ((k : ℝ) ^ 2)⁻¹ := fun k hk ↦ by
    have hAk : A k = (Set.univ : Set (ℕ → Bool)) ×ˢ ({k} : Set ℕ) := by
      ext (p : (ℕ → Bool) × ℕ); rw [Set.mem_prod]; simp [A, hk]
    rw [measureReal_def, hAk, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def,
      exRandMeasure_real_singleton_of_two_le hk]
  have hsum := example1_randomizedExcursionTime_summary
    hM hM0 hlimsup hliminf mRPack.2 hindep hA_meas hA_disj hA_prob
  exact ⟨Ω, inferInstance, μ, hprob, ℱ, mRPack.1, mRPack.2, M, A, hM, hM0, hlimsup,
    hliminf, hindep, hA_meas, hA_disj, hA_prob, hsum.2.1, hsum.2.2.1, hsum.2.2.2.1,
    hsum.2.2.2.2.2⟩

end Papers.arxiv_2601_17175
