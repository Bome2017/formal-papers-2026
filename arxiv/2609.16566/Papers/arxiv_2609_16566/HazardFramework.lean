module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.AffineStructure
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# General Age-Based Catastrophe Framework and Geometric-Tail PGF Formula

This module formalizes age-based catastrophe mechanisms, survival and
cumulative survival functions, Bernoulli coin
realization of single-attempt and completion-time laws without assuming `S(t) → 0`, expected
attempt length, expected completion time,
and geometric-tail catastrophe PGF structure
under standard Lean axioms (`arXiv:2609.16566`, §§3.1–3.2).

## Main declarations

* `Papers.arxiv_2609_16566.IsDiscreteHazardMech`, `discSurvival`, `discCumSurvival`,
  `discGenSuccessProb` — age-based hazard mechanism, survival, cumulative survival, and success
  probability.
* `Papers.arxiv_2609_16566.discSingleAttemptCoinMeasure`, `discSingleAttemptOutcome`,
  `discGenAttemptLaw`, `discGenAttemptLengthLaw`, `discGenSuccLaw`, `discGenFailLaw`,
  `discGenCompletionLaw` — canonical probability laws realized from independent Bernoulli coins.
* `Papers.arxiv_2609_16566.lintegral_discGenAttemptLengthLaw`,
  `integral_discGenAttemptLengthLaw`, `lintegral_discGenCompletionLaw`,
  `integral_discGenCompletionLaw` — Lemma 3.2 and Proposition 3.3.
* `Papers.arxiv_2609_16566.IsGeomTailHazard`, `pgf_discGenCompletionLaw_of_geomTail`,
  `hasUniformAffinePGF_discGenCompletionLaw_of_geomTail`,
  `discGenCompletionLaw_eq_memorylessCompletionLaw` — Definition 3.4 and Proposition 3.5.

## Source correspondence

* `arXiv:2609.16566`, §3.1, §3.2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma coe_projIcc_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x := by
  rw [Set.coe_projIcc, min_eq_right hx.2.le, max_eq_right hx.1.le]

private lemma projIcc_ne_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Set.projIcc (0 : ℝ) 1 zero_le_one x ≠ 0 := fun h0 ↦ by
  have hval : (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = 0 := by rw [h0]; rfl
  linarith [coe_projIcc_of_mem_Ioo hx, hx.1]

private lemma exists_pos_singleton_of_prob (π : Measure ℕ) [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) : ∃ k ≥ 1, 0 < π.real {k} := by
  by_contra! hall
  have hzero : ∀ k : ℕ, π {k} = 0 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact hπ0
    · exact (measureReal_eq_zero_iff (h := measure_ne_top π {k})).mp
        (le_antisymm (hall k (Nat.one_le_iff_ne_zero.mpr hk0)) measureReal_nonneg)
  have huniv : π Set.univ = 0 := by
    rw [show (Set.univ : Set ℕ) = ⋃ k : ℕ, ({k} : Set ℕ) by ext k; simp,
      measure_iUnion (fun i j hij ↦ by simp [hij]) (fun _ ↦ measurableSet_singleton _)]
    simp [hzero]
  exact one_ne_zero ((measure_univ (μ := π)).symm.trans huniv)

/-! ### Age-Based Catastrophe Mechanisms and Survival Functions -/

/-- Age-based discrete catastrophe mechanism: `h t ∈ (0, 1)` for `t ≥ 1`. -/
structure IsDiscreteHazardMech (h : ℕ → ℝ) : Prop where
  /-- Every step `t ≥ 1` has strictly positive survival and catastrophe probabilities. -/
  rate_mem : ∀ t ≥ 1, h t ∈ Set.Ioo (0 : ℝ) 1

@[simp]
theorem isDiscreteHazardMech_iff (h : ℕ → ℝ) :
    IsDiscreteHazardMech h ↔ ∀ t ≥ 1, h t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨fun hh ↦ hh.rate_mem, fun hh ↦ ⟨hh⟩⟩

/-- Survival function `S(t) = ∏_{i=1}^t (1 - h_i)`, with `S(0) = 1`. -/
def discSurvival (h : ℕ → ℝ) (t : ℕ) : ℝ := ∏ i ∈ Finset.Icc 1 t, (1 - h i)

/-- Unapplied defining equation for `discSurvival`. -/
theorem discSurvival_def :
    discSurvival = fun (h : ℕ → ℝ) (t : ℕ) ↦ ∏ i ∈ Finset.Icc 1 t, (1 - h i) := by rfl

@[simp]
theorem discSurvival_apply (h : ℕ → ℝ) (t : ℕ) :
    discSurvival h t = ∏ i ∈ Finset.Icc 1 t, (1 - h i) := by rfl

/-- Initial survival probability `S(0) = 1`. -/
theorem discSurvival_zero (h : ℕ → ℝ) : discSurvival h 0 = 1 := by simp

/-- One-step multiplicative recursion `S(t + 1) = S(t) * (1 - h(t + 1))`. -/
theorem discSurvival_succ (h : ℕ → ℝ) (t : ℕ) :
    discSurvival h (t + 1) = discSurvival h t * (1 - h (t + 1)) := by
  rw [discSurvival_apply, discSurvival_apply,
    show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), mul_comm]

/-- Step-`t + 1` catastrophe mass `S(t) - S(t + 1) = S(t) * h(t + 1)`. -/
theorem discSurvival_sub_succ (h : ℕ → ℝ) (t : ℕ) :
    discSurvival h t - discSurvival h (t + 1) = discSurvival h t * h (t + 1) := by
  rw [discSurvival_succ]; ring

/-- Universal telescoping identity `(∑_{t=1}^j S(t - 1) h_t) + S(j) = 1`. -/
theorem sum_discSurvival_mul_hazard_add_eq_one (h : ℕ → ℝ) (j : ℕ) :
    (∑ t ∈ Finset.Icc 1 j, discSurvival h (t - 1) * h t) + discSurvival h j = 1 := by
  induction j with
  | zero => rw [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, zero_add, discSurvival_zero]
  | succ j ih =>
    rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.add_sub_cancel, discSurvival_succ]; linarith

/-- Under `IsDiscreteHazardMech h`, `S(t) > 0` for all `t : ℕ`. -/
theorem discSurvival_pos {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) (t : ℕ) :
    0 < discSurvival h t :=
  Finset.prod_pos fun i hi ↦ sub_pos.mpr (hh.rate_mem i (Finset.mem_Icc.mp hi).1).2

/-- Under `IsDiscreteHazardMech h`, `S(t) ≤ 1` for all `t : ℕ`. -/
theorem discSurvival_le_one {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) (t : ℕ) :
    discSurvival h t ≤ 1 := by
  induction t with
  | zero => rw [discSurvival_zero]
  | succ t ih =>
    have ht := hh.rate_mem (t + 1) (by omega)
    rw [discSurvival_succ]; nlinarith [discSurvival_pos hh t, ht.1, ht.2]

/-- Under `IsDiscreteHazardMech h`, `discSurvival h` is strictly decreasing on `ℕ`. -/
theorem discSurvival_strictAnti {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) :
    StrictAnti (discSurvival h) :=
  strictAnti_nat_of_succ_lt fun t ↦ by
    rw [discSurvival_succ]; nlinarith [discSurvival_pos hh t, (hh.rate_mem (t + 1) (by omega)).1]

/-- For every `t ≥ 1`, `S(t) ≤ 1 - h_1 < 1`. -/
theorem discSurvival_le_one_sub_first {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {t : ℕ} (ht : 1 ≤ t) : discSurvival h t ≤ 1 - h 1 := by
  have h1 : discSurvival h 1 = 1 - h 1 := by
    rw [discSurvival_apply, show Finset.Icc 1 1 = {1} by decide, Finset.prod_singleton]
  exact h1 ▸ (discSurvival_strictAnti hh).antitone ht

/-- Cumulative survival sum `F(j) = ∑_{t=0}^{j-1} S(t)`. -/
def discCumSurvival (h : ℕ → ℝ) (j : ℕ) : ℝ := ∑ t ∈ Finset.range j, discSurvival h t

/-- Unapplied defining equation for `discCumSurvival`. -/
theorem discCumSurvival_def :
    discCumSurvival = fun (h : ℕ → ℝ) (j : ℕ) ↦ ∑ t ∈ Finset.range j, discSurvival h t := by rfl

@[simp]
theorem discCumSurvival_apply (h : ℕ → ℝ) (j : ℕ) :
    discCumSurvival h j = ∑ t ∈ Finset.range j, discSurvival h t := by rfl

/-- Initial value `F(0) = 0`. -/
theorem discCumSurvival_zero (h : ℕ → ℝ) : discCumSurvival h 0 = 0 := by simp

/-- Forward difference `F(j + 1) = F(j) + S(j)`. -/
theorem discCumSurvival_succ (h : ℕ → ℝ) (j : ℕ) :
    discCumSurvival h (j + 1) = discCumSurvival h j + discSurvival h j := by
  simp [Finset.sum_range_succ]

/-- Nonnegativity of `F(j)` under `IsDiscreteHazardMech h`. -/
theorem discCumSurvival_nonneg {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) (j : ℕ) :
    0 ≤ discCumSurvival h j :=
  Finset.sum_nonneg fun t _ ↦ (discSurvival_pos hh t).le

/-- Strict positivity of `F(j)` for `j ≥ 1` under `IsDiscreteHazardMech h`. -/
theorem discCumSurvival_pos {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) {j : ℕ} (hj : 1 ≤ j) :
    0 < discCumSurvival h j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [discCumSurvival_succ]
  exact add_pos_of_nonneg_of_pos (discCumSurvival_nonneg hh m) (discSurvival_pos hh m)

/-! ### Step-by-Step Bernoulli Coin Realization and Attempt/Completion Laws -/

/-- General single-attempt success probability `p = ∑_{j ≥ 1} S(j) π_j`. -/
def discGenSuccessProb (h : ℕ → ℝ) (π : Measure ℕ) : ℝ := ∑' j : ℕ, discSurvival h j * π.real {j}

/-- Unapplied defining equation for `discGenSuccessProb`. -/
theorem discGenSuccessProb_def :
    discGenSuccessProb = fun (h : ℕ → ℝ) (π : Measure ℕ) ↦
      ∑' j : ℕ, discSurvival h j * π.real {j} := by rfl

@[simp]
theorem discGenSuccessProb_apply (h : ℕ → ℝ) (π : Measure ℕ) :
    discGenSuccessProb h π = ∑' j : ℕ, discSurvival h j * π.real {j} := by rfl

private lemma summable_discSurvival_mul_real {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    (π : Measure ℕ) [IsFiniteMeasure π] :
    Summable (fun j : ℕ ↦ discSurvival h j * π.real {j}) :=
  (hasSum_pgf π (t := 1) (by norm_num)).summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (discSurvival_pos hh j).le measureReal_nonneg) fun j ↦ by
      simpa using mul_le_mul_of_nonneg_right (discSurvival_le_one hh j) measureReal_nonneg

/-- For every age-based hazard mechanism `h` and positive-integer probability law `π`,
`discGenSuccessProb h π ∈ (0, 1)`. -/
theorem discGenSuccessProb_mem_Ioo {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    discGenSuccessProb h π ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsum := summable_discSurvival_mul_real hh π
  obtain ⟨k, _, hk_pos⟩ := exists_pos_singleton_of_prob π hπ0
  refine ⟨hsum.tsum_pos (fun j ↦ mul_nonneg (discSurvival_pos hh j).le measureReal_nonneg) k
    (mul_pos (discSurvival_pos hh k) hk_pos), ?_⟩
  have hsum1 : HasSum (fun j : ℕ ↦ (1 - h 1) * π.real {j}) (1 - h 1) := by
    simpa [pgf_one] using (hasSum_pgf π (t := 1) (by norm_num)).mul_left (1 - h 1)
  have hle : discGenSuccessProb h π ≤ 1 - h 1 := hasSum_le (fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [measureReal_def, hπ0]
    · exact mul_le_mul_of_nonneg_right
        (discSurvival_le_one_sub_first hh (Nat.one_le_iff_ne_zero.mpr hj0)) measureReal_nonneg)
    hsum.hasSum hsum1
  linarith [(hh.rate_mem 1 le_rfl).1]

/-- Product measure on `ℕ × (ℕ → Bool)` pairing `T_0 ~ π` with independent Bernoulli catastrophe
coins of rates `h (i + 1)`. -/
def discSingleAttemptCoinMeasure (h : ℕ → ℝ) (π : Measure ℕ) : Measure (ℕ × (ℕ → Bool)) :=
  π.prod (Measure.infinitePi fun i : ℕ ↦
    bernoulliMeasure true false (Set.projIcc (0 : ℝ) 1 zero_le_one (h (i + 1))))

/-- Single-attempt `(duration, succeeded)` realized from `(j, coins)`. -/
def discSingleAttemptOutcome (ω : ℕ × (ℕ → Bool)) : ℕ × Bool :=
  if hex : ∃ i < ω.1, ω.2 i = true then (Nat.find hex + 1, false) else (ω.1, true)

private lemma preimage_discSingleAttemptOutcome_zero_false :
    discSingleAttemptOutcome ⁻¹' {(0, false)} = ∅ := by
  ext ⟨j, c⟩; simp only [discSingleAttemptOutcome, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false]; split_ifs <;> simp

private lemma preimage_discSingleAttemptOutcome_succ_false (m : ℕ) :
    discSingleAttemptOutcome ⁻¹' {(m + 1, false)} =
      Set.Ici (m + 1) ×ˢ {c : ℕ → Bool | (∀ i < m, c i = false) ∧ c m = true} := by
  ext ⟨j, c⟩
  simp only [discSingleAttemptOutcome, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
    Set.mem_Ici, Set.mem_ofPred_eq]
  constructor
  · intro h1; split_ifs at h1 with hex
    · rcases Prod.mk.inj h1 with ⟨hfind, _⟩
      have hm_eq : Nat.find hex = m := by omega
      have hspec := hm_eq ▸ Nat.find_spec hex
      refine ⟨by omega, fun i hi ↦ ?_, hspec.2⟩
      have hmin := Nat.find_min hex (hm_eq ▸ hi)
      cases hci : c i <;> [rfl; exact False.elim (hmin ⟨by omega, hci⟩)]
    · simp at h1
  · rintro ⟨hmj, hprev, hcm⟩
    split_ifs with hex
    · have hfind : Nat.find hex = m :=
        (Nat.find_eq_iff hex).mpr ⟨⟨by omega, hcm⟩, fun i hi ⟨_, hci⟩ ↦ by simp [hprev i hi] at hci⟩
      simp [hfind]
    · exact False.elim (hex ⟨m, by omega, hcm⟩)

private lemma preimage_discSingleAttemptOutcome_true (n : ℕ) :
    discSingleAttemptOutcome ⁻¹' {(n, true)} =
      ({n} : Set ℕ) ×ˢ {c : ℕ → Bool | ∀ i < n, c i = false} := by
  ext ⟨j, c⟩
  simp only [discSingleAttemptOutcome, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
    Set.mem_ofPred_eq]
  constructor
  · intro h1; split_ifs at h1 with hex
    · simp at h1
    · rcases Prod.mk.inj h1 with ⟨rfl, _⟩
      exact ⟨rfl, fun i hi ↦ by cases hci : c i <;> [rfl; exact False.elim (hex ⟨i, hi, hci⟩)]⟩
  · rintro ⟨rfl, hprev⟩
    split_ifs with hex
    · rcases hex with ⟨i, hi, hci⟩; simp [hprev i hi] at hci
    · rfl

private lemma measurableSet_coins_all_false (m : ℕ) :
    MeasurableSet {c : ℕ → Bool | ∀ i < m, c i = false} := by
  rw [show {c : ℕ → Bool | ∀ i < m, c i = false} =
      ⋂ i ∈ Finset.range m, (fun c : ℕ → Bool ↦ c i) ⁻¹' {false} by ext c; simp]
  exact Finset.measurableSet_biInter _ fun i _ ↦
    (measurableSet_singleton false).preimage (measurable_pi_apply i)

/-- Measurability of `discSingleAttemptOutcome` on `ℕ × (ℕ → Bool)`. -/
theorem measurable_discSingleAttemptOutcome : Measurable discSingleAttemptOutcome := by
  refine measurable_to_countable' fun ⟨n, b⟩ ↦ ?_
  cases b
  · rcases n with _ | m
    · rw [preimage_discSingleAttemptOutcome_zero_false]; exact MeasurableSet.empty
    · rw [preimage_discSingleAttemptOutcome_succ_false]
      exact measurableSet_Ici.prod ((measurableSet_coins_all_false m).inter
        ((measurableSet_singleton true).preimage (measurable_pi_apply m)))
  · rw [preimage_discSingleAttemptOutcome_true]
    exact (measurableSet_singleton n).prod (measurableSet_coins_all_false n)

/-- Joint law of single-attempt `(length, succeeded)` on `ℕ × Bool`. -/
def discGenAttemptLaw (h : ℕ → ℝ) (π : Measure ℕ) : Measure (ℕ × Bool) :=
  (discSingleAttemptCoinMeasure h π).map discSingleAttemptOutcome

/-- Marginal law of single-attempt duration `ℓ` on `ℕ`. -/
def discGenAttemptLengthLaw (h : ℕ → ℝ) (π : Measure ℕ) : Measure ℕ :=
  (discGenAttemptLaw h π).map Prod.fst

/-- Conditional duration law of a successful attempt under age-based hazard `h`. -/
def discGenSuccLaw (h : ℕ → ℝ) (π : Measure ℕ) : Measure ℕ :=
  Measure.sum fun j : ℕ ↦
    ENNReal.ofReal (if j = 0 then 0 else discSurvival h j * π.real {j} / discGenSuccessProb h π) •
      Measure.dirac j

/-- Unapplied defining equation for `discGenSuccLaw`. -/
theorem discGenSuccLaw_def :
    discGenSuccLaw = fun (h : ℕ → ℝ) (π : Measure ℕ) ↦
      Measure.sum fun j : ℕ ↦ ENNReal.ofReal
        (if j = 0 then 0 else discSurvival h j * π.real {j} / discGenSuccessProb h π) •
        Measure.dirac j := by rfl

/-- Conditional duration law of a failed attempt under age-based hazard `h`. -/
def discGenFailLaw (h : ℕ → ℝ) (π : Measure ℕ) : Measure ℕ :=
  Measure.sum fun t : ℕ ↦
    ENNReal.ofReal (if t = 0 then 0
      else discSurvival h (t - 1) * h t * π.real (Set.Ici t) / (1 - discGenSuccessProb h π)) •
      Measure.dirac t

/-- Unapplied defining equation for `discGenFailLaw`. -/
theorem discGenFailLaw_def :
    discGenFailLaw = fun (h : ℕ → ℝ) (π : Measure ℕ) ↦
      Measure.sum fun t : ℕ ↦ ENNReal.ofReal (if t = 0 then 0
        else discSurvival h (t - 1) * h t * π.real (Set.Ici t) / (1 - discGenSuccessProb h π)) •
        Measure.dirac t := by rfl

/-- Canonical geometric-compounding measure on `CatastropheDecompSpace` under hazard `h`. -/
def discGenDecompMeasure (h : ℕ → ℝ) (π : Measure ℕ) : Measure CatastropheDecompSpace :=
  (geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one (discGenSuccessProb h π))).prod
    ((Measure.infinitePi fun _ : ℕ ↦ discGenFailLaw h π).prod (discGenSuccLaw h π))

/-- Canonical total completion-time law on `ℕ` under age-based hazard `h`. -/
def discGenCompletionLaw (h : ℕ → ℝ) (π : Measure ℕ) : Measure ℕ :=
  (discGenDecompMeasure h π).map decompCompletionTime

/-- Unapplied defining equation for `discGenCompletionLaw`. -/
theorem discGenCompletionLaw_def :
    discGenCompletionLaw = fun (h : ℕ → ℝ) (π : Measure ℕ) ↦
      (discGenDecompMeasure h π).map decompCompletionTime := by rfl

/-- Singleton evaluation of `discGenSuccLaw`. -/
theorem discGenSuccLaw_singleton {π : Measure ℕ} (hπ0 : π {0} = 0) (h : ℕ → ℝ) (k : ℕ) :
    discGenSuccLaw h π {k} =
      ENNReal.ofReal (discSurvival h k * π.real {k} / discGenSuccessProb h π) := by
  rw [discGenSuccLaw, Measure.sum_apply _ (.of_discrete),
    tsum_eq_single k (fun j hj ↦ by simp [hj])]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [measureReal_def, hπ0]
  · simp [hk0]

/-- Zero mass at `0` under `discGenFailLaw`. -/
@[simp]
theorem discGenFailLaw_singleton_zero (h : ℕ → ℝ) (π : Measure ℕ) :
    discGenFailLaw h π {0} = 0 := by
  rw [discGenFailLaw, Measure.sum_apply _ (.of_discrete),
    tsum_eq_single 0 (fun j hj ↦ by simp [hj])]
  simp

/-- Singleton evaluation of `discGenFailLaw` at `m + 1`. -/
theorem discGenFailLaw_singleton_succ (h : ℕ → ℝ) (π : Measure ℕ) (m : ℕ) :
    discGenFailLaw h π {m + 1} = ENNReal.ofReal
      (discSurvival h m * h (m + 1) * π.real (Set.Ici (m + 1)) / (1 - discGenSuccessProb h π)) := by
  rw [discGenFailLaw, Measure.sum_apply _ (.of_discrete),
    tsum_eq_single (m + 1) (fun j hj ↦ by simp [hj])]
  simp

private lemma coin_infinitePi_all_false {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) (m : ℕ) :
    (Measure.infinitePi fun i : ℕ ↦
      bernoulliMeasure true false (Set.projIcc (0 : ℝ) 1 zero_le_one (h (i + 1))))
      {c : ℕ → Bool | ∀ i < m, c i = false} = ENNReal.ofReal (discSurvival h m) := by
  let P : ℕ → Measure Bool := fun i ↦
    bernoulliMeasure true false (Set.projIcc (0 : ℝ) 1 zero_le_one (h (i + 1)))
  have hi := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (TauCeti.Probability.iIndepFun_eval_infinitePi P))
    (Finset.range m) (sets := fun _ ↦ ({false} : Set Bool)) (fun _ _ ↦ .of_discrete)
  have hterm : ∀ i ∈ Finset.range m,
      Measure.infinitePi P ((fun c : ℕ → Bool ↦ c i) ⁻¹' {false}) =
        ENNReal.ofReal (1 - h (i + 1)) := fun i _ ↦ by
    have hm := hh.rate_mem (i + 1) (by omega)
    rw [← Measure.map_apply (measurable_pi_apply i) (.of_discrete), Measure.infinitePi_map_eval]
    dsimp only [P]
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (.of_discrete) (by decide) (by decide),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      coe_projIcc_of_mem_Ioo hm]
  change Measure.infinitePi P {c : ℕ → Bool | ∀ i < m, c i = false} = _
  rw [show {c : ℕ → Bool | ∀ i < m, c i = false} =
      ⋂ i ∈ Finset.range m, (fun c : ℕ → Bool ↦ c i) ⁻¹' {false} by ext c; simp,
    hi, Finset.prod_congr rfl hterm]
  clear hi hterm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ← ENNReal.ofReal_mul (discSurvival_pos hh m).le,
      discSurvival_succ]

private lemma coin_infinitePi_first_true {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) (m : ℕ) :
    (Measure.infinitePi fun i : ℕ ↦
      bernoulliMeasure true false (Set.projIcc (0 : ℝ) 1 zero_le_one (h (i + 1))))
      {c : ℕ → Bool | (∀ i < m, c i = false) ∧ c m = true} =
      ENNReal.ofReal (discSurvival h m * h (m + 1)) := by
  let P : ℕ → Measure Bool := fun i ↦
    bernoulliMeasure true false (Set.projIcc (0 : ℝ) 1 zero_le_one (h (i + 1)))
  have hdiff : {c : ℕ → Bool | (∀ i < m, c i = false) ∧ c m = true} =
      {c : ℕ → Bool | ∀ i < m, c i = false} \ {c : ℕ → Bool | ∀ i < m + 1, c i = false} := by
    ext c; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_forall]
    refine ⟨fun ⟨hprev, hcm⟩ ↦ ⟨hprev, m, by omega, by simp [hcm]⟩, fun ⟨hprev, i, hi, hci⟩ ↦
      ⟨hprev, ?_⟩⟩
    obtain rfl : i = m := by by_contra hne; exact hci (hprev i (by omega))
    cases hc : c i <;> [exact False.elim (hci hc); rfl]
  have hsub : {c : ℕ → Bool | ∀ i < m + 1, c i = false} ⊆
      {c : ℕ → Bool | ∀ i < m, c i = false} := fun c hc i hi ↦ hc i (by omega)
  change Measure.infinitePi P _ = _
  rw [hdiff, measure_sdiff hsub (measurableSet_coins_all_false (m + 1)).nullMeasurableSet
      (measure_ne_top _ _), coin_infinitePi_all_false hh m, coin_infinitePi_all_false hh (m + 1),
    ← ENNReal.ofReal_sub _ (discSurvival_pos hh (m + 1)).le, discSurvival_sub_succ]

/-- Singleton evaluation of `discGenAttemptLaw h π` on `(n, true)`. -/
theorem discGenAttemptLaw_singleton_true {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) (n : ℕ) :
    discGenAttemptLaw h π {(n, true)} = ENNReal.ofReal (discSurvival h n * π.real {n}) := by
  rw [discGenAttemptLaw, Measure.map_apply measurable_discSingleAttemptOutcome (.of_discrete),
    preimage_discSingleAttemptOutcome_true, discSingleAttemptCoinMeasure, Measure.prod_prod,
    coin_infinitePi_all_false hh n]
  rcases eq_or_ne n 0 with rfl | _
  · simp [measureReal_def, hπ0]
  · rw [show π {n} = ENNReal.ofReal (π.real {n}) by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top π _)],
      ← ENNReal.ofReal_mul measureReal_nonneg, mul_comm]

/-- Singleton evaluation of `discGenAttemptLaw h π` on `(m + 1, false)`. -/
theorem discGenAttemptLaw_singleton_false_succ {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (m : ℕ) :
    discGenAttemptLaw h π {(m + 1, false)} =
      ENNReal.ofReal (discSurvival h m * h (m + 1) * π.real (Set.Ici (m + 1))) := by
  rw [discGenAttemptLaw, Measure.map_apply measurable_discSingleAttemptOutcome (.of_discrete),
    preimage_discSingleAttemptOutcome_succ_false, discSingleAttemptCoinMeasure, Measure.prod_prod,
    coin_infinitePi_first_true hh m,
    show π (Set.Ici (m + 1)) = ENNReal.ofReal (π.real (Set.Ici (m + 1))) by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top π _)],
    ← ENNReal.ofReal_mul measureReal_nonneg, mul_comm]

/-- Zero mass at `(0, false)` under `discGenAttemptLaw`. -/
theorem discGenAttemptLaw_singleton_zero_false (h : ℕ → ℝ) (π : Measure ℕ) :
    discGenAttemptLaw h π {(0, false)} = 0 := by
  rw [discGenAttemptLaw, Measure.map_apply measurable_discSingleAttemptOutcome (.of_discrete),
    preimage_discSingleAttemptOutcome_zero_false, measure_empty]

/-- `discGenAttemptLaw h π` is a probability measure on `ℕ × Bool`. -/
theorem isProbabilityMeasure_discGenAttemptLaw (h : ℕ → ℝ) {π : Measure ℕ}
    [IsProbabilityMeasure π] : IsProbabilityMeasure (discGenAttemptLaw h π) := by
  let _ : IsProbabilityMeasure (discSingleAttemptCoinMeasure h π) := by
    rw [discSingleAttemptCoinMeasure]; infer_instance
  exact ⟨by rw [discGenAttemptLaw,
    Measure.map_apply measurable_discSingleAttemptOutcome MeasurableSet.univ]; simp⟩

/-- `discGenAttemptLengthLaw h π` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_discGenAttemptLengthLaw (h : ℕ → ℝ) {π : Measure ℕ}
    [IsProbabilityMeasure π] : IsProbabilityMeasure (discGenAttemptLengthLaw h π) := by
  let _ := isProbabilityMeasure_discGenAttemptLaw h (π := π)
  exact ⟨by rw [discGenAttemptLengthLaw, Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩

/-- Event probability `P(succeeded = true) = p`. -/
theorem discGenAttemptLaw_true {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    discGenAttemptLaw h π (Set.univ ×ˢ {true}) = ENNReal.ofReal (discGenSuccessProb h π) := by
  rw [show (Set.univ ×ˢ ({true} : Set Bool) : Set (ℕ × Bool)) = ⋃ n : ℕ, {(n, true)} by
      ext ⟨n, b⟩; simp,
    measure_iUnion (fun i j hij ↦ by simp [hij]) (fun _ ↦ .of_discrete)]
  simp_rw [discGenAttemptLaw_singleton_true hh hπ0]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (discSurvival_pos hh n).le measureReal_nonneg)
    (summable_discSurvival_mul_real hh π), ← discGenSuccessProb_apply]

/-- Event probability `P(succeeded = false) = 1 - p`. -/
theorem discGenAttemptLaw_false {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    discGenAttemptLaw h π (Set.univ ×ˢ {false}) =
      ENNReal.ofReal (1 - discGenSuccessProb h π) := by
  let _ := isProbabilityMeasure_discGenAttemptLaw h (π := π)
  have hp := discGenSuccessProb_mem_Ioo hh hπ0
  rw [show (Set.univ ×ˢ ({false} : Set Bool) : Set (ℕ × Bool)) =
      (Set.univ ×ˢ ({true} : Set Bool))ᶜ by ext ⟨n, b⟩; cases b <;> simp,
    prob_compl_eq_one_sub .of_discrete, discGenAttemptLaw_true hh hπ0,
    ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp.1.le]

/-- Bayes' rule: `discGenSuccLaw h π` equals the conditional law of `ℓ` given `succeeded = true`. -/
theorem discGenSuccLaw_eq_cond_map {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    (ProbabilityTheory.cond (discGenAttemptLaw h π) (Set.univ ×ˢ {true})).map Prod.fst =
      discGenSuccLaw h π := by
  have hp := (discGenSuccessProb_mem_Ioo hh hπ0).1
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply measurable_fst (.of_discrete), ProbabilityTheory.cond_apply .of_discrete,
    discGenAttemptLaw_true hh hπ0, discGenSuccLaw_singleton hπ0,
    show (Set.univ ×ˢ ({true} : Set Bool) ∩ Prod.fst ⁻¹' {k}) = {(k, true)} by
      ext ⟨a, b⟩; cases b <;> simp [eq_comm],
    discGenAttemptLaw_singleton_true hh hπ0 k, ← ENNReal.ofReal_inv_of_pos hp,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_eq_div]

/-- Bayes' rule: `discGenFailLaw h π` equals the conditional law of `ℓ` given
`succeeded = false`. -/
theorem discGenFailLaw_eq_cond_map {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    (ProbabilityTheory.cond (discGenAttemptLaw h π) (Set.univ ×ˢ {false})).map Prod.fst =
      discGenFailLaw h π := by
  have hp1 : 0 < 1 - discGenSuccessProb h π := sub_pos.mpr (discGenSuccessProb_mem_Ioo hh hπ0).2
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply measurable_fst (.of_discrete), ProbabilityTheory.cond_apply .of_discrete,
    discGenAttemptLaw_false hh hπ0,
    show (Set.univ ×ˢ ({false} : Set Bool) ∩ Prod.fst ⁻¹' {k}) = {(k, false)} by
      ext ⟨a, b⟩; cases b <;> simp [eq_comm]]
  rcases k with _ | m
  · simp [discGenAttemptLaw_singleton_zero_false]
  · rw [discGenFailLaw_singleton_succ, discGenAttemptLaw_singleton_false_succ hh m,
      ← ENNReal.ofReal_inv_of_pos hp1, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp1.le), inv_mul_eq_div]

/-- `discGenSuccLaw h π` is a probability measure without assuming `S(t) → 0`. -/
theorem isProbabilityMeasure_discGenSuccLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    IsProbabilityMeasure (discGenSuccLaw h π) := by
  rw [← discGenSuccLaw_eq_cond_map hh hπ0]
  have hne : discGenAttemptLaw h π (Set.univ ×ˢ {true}) ≠ 0 := by
    rw [discGenAttemptLaw_true hh hπ0]
    exact (ENNReal.ofReal_pos.mpr (discGenSuccessProb_mem_Ioo hh hπ0).1).ne'
  let _ := isProbabilityMeasure_discGenAttemptLaw h (π := π)
  let _ := cond_isProbabilityMeasure (μ := discGenAttemptLaw h π) hne
  exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩

/-- `discGenFailLaw h π` is a probability measure without assuming `S(t) → 0`. -/
theorem isProbabilityMeasure_discGenFailLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    IsProbabilityMeasure (discGenFailLaw h π) := by
  rw [← discGenFailLaw_eq_cond_map hh hπ0]
  have hne : discGenAttemptLaw h π (Set.univ ×ˢ {false}) ≠ 0 := by
    rw [discGenAttemptLaw_false hh hπ0]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (discGenSuccessProb_mem_Ioo hh hπ0).2)).ne'
  let _ := isProbabilityMeasure_discGenAttemptLaw h (π := π)
  let _ := cond_isProbabilityMeasure (μ := discGenAttemptLaw h π) hne
  exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩

/-- `discGenCompletionLaw h π` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_discGenCompletionLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    IsProbabilityMeasure (discGenCompletionLaw h π) := by
  let _ := isProbabilityMeasure_discGenFailLaw hh hπ0
  let _ := isProbabilityMeasure_discGenSuccLaw hh hπ0
  let _ : IsProbabilityMeasure (discGenDecompMeasure h π) := by
    rw [discGenDecompMeasure]; infer_instance
  exact ⟨by rw [discGenCompletionLaw,
    Measure.map_apply measurable_decompCompletionTime MeasurableSet.univ]; simp⟩

/-- Mixture decomposition `P(ℓ = m) = p * P(B = m) + (1 - p) * P(A = m)`. -/
theorem discGenAttemptLengthLaw_eq_smul_add {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    discGenAttemptLengthLaw h π =
      ENNReal.ofReal (discGenSuccessProb h π) • discGenSuccLaw h π +
        ENNReal.ofReal (1 - discGenSuccessProb h π) • discGenFailLaw h π := by
  have hp := discGenSuccessProb_mem_Ioo hh hπ0
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [discGenAttemptLengthLaw, Measure.map_apply measurable_fst (.of_discrete),
    show (Prod.fst ⁻¹' {k} : Set (ℕ × Bool)) = {(k, true)} ∪ {(k, false)} by
      ext ⟨a, b⟩; cases b <;> simp [eq_comm],
    measure_union (by simp) (.of_discrete), add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, discGenAttemptLaw_singleton_true hh hπ0 k, discGenSuccLaw_singleton hπ0,
    ← ENNReal.ofReal_mul hp.1.le, mul_div_cancel₀ _ hp.1.ne']
  rcases k with _ | m
  · simp [discGenAttemptLaw_singleton_zero_false]
  · rw [discGenAttemptLaw_singleton_false_succ hh m, discGenFailLaw_singleton_succ,
      ← ENNReal.ofReal_mul (sub_pos.mpr hp.2).le, mul_div_cancel₀ _ (sub_pos.mpr hp.2).ne']

/-! ### Lemma 3.2 and Proposition 3.3: Expected Attempt Length and Completion Time -/

private lemma discSingleAttemptOutcome_fst_eq_sum_indicators (j : ℕ) (c : ℕ → Bool) :
    ((discSingleAttemptOutcome (j, c)).1 : ℝ≥0∞) =
      ∑ t ∈ Finset.range j, ({c' : ℕ → Bool | ∀ i < t, c' i = false}.indicator 1 c) := by
  simp only [discSingleAttemptOutcome]
  split_ifs with hex
  · set m := Nat.find hex
    have hspec := Nat.find_spec hex
    have hmj : m < j := hspec.1
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ j))]
    · have hall : ∀ t ∈ Finset.range (m + 1),
          ({c' : ℕ → Bool | ∀ i < t, c' i = false}.indicator (1 : (ℕ → Bool) → ℝ≥0∞) c) = 1 :=
        fun t ht ↦ Set.indicator_of_mem (fun i hi ↦ by
          have htm : t < m + 1 := Finset.mem_range.mp ht
          have hmin := Nat.find_min hex (by omega : i < m)
          cases hci : c i <;> [rfl; exact False.elim (hmin ⟨by omega, hci⟩)]) _
      rw [Finset.sum_congr rfl hall]; simp
    · intro t ht hnot
      refine Set.indicator_of_notMem (fun hall ↦ ?_) _
      have hmt : m < t := by simp only [Finset.mem_range] at ht hnot; omega
      have := hall m hmt; rw [hspec.2] at this; simp at this
  · have hall : ∀ t ∈ Finset.range j,
        ({c' : ℕ → Bool | ∀ i < t, c' i = false}.indicator (1 : (ℕ → Bool) → ℝ≥0∞) c) = 1 :=
      fun t ht ↦ Set.indicator_of_mem (fun i hi ↦ by
        cases hci : c i
        · rfl
        · exact False.elim (hex ⟨i, lt_trans hi (Finset.mem_range.mp ht), hci⟩)) _
    rw [Finset.sum_congr rfl hall]; simp

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Unconditional `ℝ≥0∞` Lemma 3.2: expected
single-attempt length equals `∑_{j ≥ 1} F(j) π_j` in `[0, ∞]`. -/
theorem lintegral_discGenAttemptLengthLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} :
    (∫⁻ ℓ : ℕ, (ℓ : ℝ≥0∞) ∂(discGenAttemptLengthLaw h π)) =
      ∑' j : ℕ, ENNReal.ofReal (discCumSurvival h j) * π {j} := by
  let μC := Measure.infinitePi fun i : ℕ ↦
    bernoulliMeasure true false (Set.projIcc (0 : ℝ) 1 zero_le_one (h (i + 1)))
  have hm_cast : Measurable (fun ℓ : ℕ ↦ (ℓ : ℝ≥0∞)) := .of_discrete
  have hm_len : Measurable (Prod.fst ∘ discSingleAttemptOutcome) :=
    measurable_fst.comp measurable_discSingleAttemptOutcome
  rw [show discGenAttemptLengthLaw h π = (π.prod μC).map (Prod.fst ∘ discSingleAttemptOutcome) by
      rw [discGenAttemptLengthLaw, discGenAttemptLaw,
        Measure.map_map measurable_fst measurable_discSingleAttemptOutcome,
        discSingleAttemptCoinMeasure],
    lintegral_map hm_cast hm_len,
    lintegral_prod (fun a : ℕ × (ℕ → Bool) ↦ ((Prod.fst ∘ discSingleAttemptOutcome) a : ℝ≥0∞))
      (hm_cast.comp hm_len).aemeasurable, lintegral_countable']
  refine tsum_congr fun j ↦ ?_
  congr 1
  simp_rw [Function.comp_apply, discSingleAttemptOutcome_fst_eq_sum_indicators j]
  rw [lintegral_sum_finset μC (Finset.range j)
      (f := fun t y ↦ {c' : ℕ → Bool | ∀ i < t, c' i = false}.indicator 1 y)
      (fun t _ ↦ measurable_const.indicator (measurableSet_coins_all_false t)),
    Finset.sum_congr rfl fun t _ ↦
      (lintegral_indicator_one (measurableSet_coins_all_false t)).trans
        (coin_infinitePi_all_false hh t),
    discCumSurvival_apply, ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ (discSurvival_pos hh t).le)]

private lemma integrable_and_integral_natCast_of_lintegral {μ : Measure ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hl : (∫⁻ m : ℕ, (m : ℝ≥0∞) ∂μ) = ENNReal.ofReal c) :
    Integrable (fun m : ℕ ↦ (m : ℝ)) μ ∧ (∫ m : ℕ, (m : ℝ) ∂μ) = c := by
  have hint : Integrable (fun m : ℕ ↦ (m : ℝ)) μ := by
    refine ⟨.of_discrete, ?_⟩
    rw [hasFiniteIntegral_def]
    have hcast : ∀ m : ℕ, ‖(m : ℝ)‖ₑ = (m : ℝ≥0∞) := fun m ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m),
        ENNReal.ofReal_natCast]
    simp_rw [hcast]; rw [hl]; exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall Nat.cast_nonneg)
  simp_rw [ENNReal.ofReal_natCast] at hof
  have htr := congrArg ENNReal.toReal (hof.trans hl)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun m ↦ Nat.cast_nonneg m),
    ENNReal.toReal_ofReal hc] at htr

/-- Integrability criterion for single-attempt duration `ℓ`. -/
theorem integrable_discGenAttemptLengthLaw_iff {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] :
    Integrable (fun ℓ : ℕ ↦ (ℓ : ℝ)) (discGenAttemptLengthLaw h π) ↔
      Summable (fun j : ℕ ↦ discCumSurvival h j * π.real {j}) := by
  have hnn : ∀ j : ℕ, 0 ≤ discCumSurvival h j * π.real {j} :=
    fun j ↦ mul_nonneg (discCumSurvival_nonneg hh j) measureReal_nonneg
  have hen : (∫⁻ ℓ : ℕ, ‖(ℓ : ℝ)‖ₑ ∂(discGenAttemptLengthLaw h π)) =
      ∑' j : ℕ, ENNReal.ofReal (discCumSurvival h j * π.real {j}) := by
    have hcast : ∀ ℓ : ℕ, ‖(ℓ : ℝ)‖ₑ = (ℓ : ℝ≥0∞) := fun ℓ ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg ℓ),
        ENNReal.ofReal_natCast]
    simp_rw [hcast]; rw [lintegral_discGenAttemptLengthLaw hh]
    exact tsum_congr fun j ↦ by
      rw [ENNReal.ofReal_mul (discCumSurvival_nonneg hh j), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top π {j})]
  rw [Integrable, and_iff_right (.of_discrete), hasFiniteIntegral_def, hen]
  exact ⟨fun hlt ↦ (ENNReal.summable_toReal hlt.ne).congr fun j ↦ ENNReal.toReal_ofReal (hnn j),
    fun hs ↦ by rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs]; exact ENNReal.ofReal_lt_top⟩

/-- Lemma 3.2: `E[ℓ] = ∑_{j ≥ 1} F(j) π_j`. -/
theorem integral_discGenAttemptLengthLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π]
    (hsum : Summable (fun j : ℕ ↦ discCumSurvival h j * π.real {j})) :
    ∫ ℓ : ℕ, (ℓ : ℝ) ∂(discGenAttemptLengthLaw h π) =
      ∑' j : ℕ, discCumSurvival h j * π.real {j} := by
  have hnn : ∀ j : ℕ, 0 ≤ discCumSurvival h j * π.real {j} :=
    fun j ↦ mul_nonneg (discCumSurvival_nonneg hh j) measureReal_nonneg
  refine (integrable_and_integral_natCast_of_lintegral (tsum_nonneg hnn) ?_).2
  rw [lintegral_discGenAttemptLengthLaw hh, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact tsum_congr fun j ↦ by
    rw [ENNReal.ofReal_mul (discCumSurvival_nonneg hh j), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top π {j})]

/-- Unconditional `ℝ≥0∞` Wald identity `E[T] = E[ℓ] / p`. -/
theorem lintegral_discGenCompletionLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(discGenCompletionLaw h π)) =
      (∫⁻ ℓ : ℕ, (ℓ : ℝ≥0∞) ∂(discGenAttemptLengthLaw h π)) /
        ENNReal.ofReal (discGenSuccessProb h π) := by
  let p := discGenSuccessProb h π
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := discGenSuccessProb_mem_Ioo hh hπ0
  let _ := isProbabilityMeasure_discGenFailLaw hh hπ0
  let _ := isProbabilityMeasure_discGenSuccLaw hh hπ0
  let pI := Set.projIcc (0 : ℝ) 1 zero_le_one p
  let μN := geometricMeasure pI
  let μA := Measure.infinitePi fun _ : ℕ ↦ discGenFailLaw h π
  let μB := discGenSuccLaw h π
  have hm_nat : Measurable (Nat.cast : ℕ → ℝ≥0∞) := .of_discrete
  rw [discGenCompletionLaw, lintegral_map hm_nat measurable_decompCompletionTime,
    discGenDecompMeasure]
  change (∫⁻ ω : ℕ × ((ℕ → ℕ) × ℕ), (decompCompletionTime ω : ℝ≥0∞) ∂(μN.prod (μA.prod μB))) = _
  rw [lintegral_prod (fun ω : ℕ × ((ℕ → ℕ) × ℕ) ↦ (decompCompletionTime ω : ℝ≥0∞))
    (hm_nat.comp measurable_decompCompletionTime).aemeasurable]
  have hinner : ∀ n : ℕ, (∫⁻ z : (ℕ → ℕ) × ℕ, (decompCompletionTime (n, z) : ℝ≥0∞)
      ∂(μA.prod μB)) = (n : ℝ≥0∞) * (∫⁻ m : ℕ, (m : ℝ≥0∞) ∂(discGenFailLaw h π)) +
        ∫⁻ m : ℕ, (m : ℝ≥0∞) ∂μB := fun n ↦ by
    have hcast : ∀ z : (ℕ → ℕ) × ℕ, (decompCompletionTime (n, z) : ℝ≥0∞) =
        (∑ i ∈ Finset.range n, (z.1 i : ℝ≥0∞)) + (z.2 : ℝ≥0∞) := fun z ↦ by
      simp [decompCompletionTime_apply]
    simp_rw [hcast]
    have hm1 : Measurable (fun z : (ℕ → ℕ) × ℕ ↦ ∑ i ∈ Finset.range n, (z.1 i : ℝ≥0∞)) :=
      Finset.measurable_sum _ fun i _ ↦ hm_nat.comp ((measurable_pi_apply i).comp measurable_fst)
    rw [lintegral_add_left hm1, lintegral_sum_finset (μA.prod μB) (Finset.range n)
      (f := fun i z ↦ (z.1 i : ℝ≥0∞))
      (fun i _ ↦ hm_nat.comp ((measurable_pi_apply i).comp measurable_fst))]
    have hfst : (μA.prod μB).map Prod.fst = μA := Measure.fst_prod
    have hsnd : (μA.prod μB).map Prod.snd = μB := Measure.snd_prod
    have hi_val : ∀ i ∈ Finset.range n,
        (∫⁻ z : (ℕ → ℕ) × ℕ, (z.1 i : ℝ≥0∞) ∂(μA.prod μB)) =
          ∫⁻ m : ℕ, (m : ℝ≥0∞) ∂(discGenFailLaw h π) := fun i _ ↦ by
      have hmap : (μA.prod μB).map (fun z : (ℕ → ℕ) × ℕ ↦ z.1 i) = discGenFailLaw h π := by
        rw [show (fun z : (ℕ → ℕ) × ℕ ↦ z.1 i) = (fun a : ℕ → ℕ ↦ a i) ∘ Prod.fst from rfl,
          ← Measure.map_map (measurable_pi_apply i) measurable_fst, hfst,
          Measure.infinitePi_map_eval]
      rw [← hmap, lintegral_map hm_nat ((measurable_pi_apply i).comp measurable_fst)]
    have hb_val : (∫⁻ z : (ℕ → ℕ) × ℕ, (z.2 : ℝ≥0∞) ∂(μA.prod μB)) = ∫⁻ m : ℕ, (m : ℝ≥0∞) ∂μB :=
      (lintegral_map hm_nat measurable_snd).symm.trans (by rw [hsnd])
    rw [Finset.sum_congr rfl hi_val, hb_val]; simp
  simp_rw [hinner]
  rw [lintegral_add_right _ measurable_const, lintegral_mul_const'' _ hm_nat.aemeasurable,
    lintegral_const, measure_univ, mul_one]
  have hN_lint : (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μN) = ENNReal.ofReal ((1 - p) / p) := by
    have hm_r : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
    have hmean := integral_id_map_cast_geometricMeasure (p := pI)
    rw [integral_map hm_r.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
      coe_projIcc_of_mem_Ioo hp] at hmean
    rw [← hmean, ofReal_integral_eq_lintegral_ofReal integrable_cast_geometricMeasure
      (Filter.Eventually.of_forall Nat.cast_nonneg)]
    simp_rw [ENNReal.ofReal_natCast]; rfl
  have hmix : (∫⁻ ℓ : ℕ, (ℓ : ℝ≥0∞) ∂(discGenAttemptLengthLaw h π)) =
      ENNReal.ofReal p * (∫⁻ m : ℕ, (m : ℝ≥0∞) ∂μB) +
        ENNReal.ofReal (1 - p) * (∫⁻ m : ℕ, (m : ℝ≥0∞) ∂(discGenFailLaw h π)) := by
    rw [discGenAttemptLengthLaw_eq_smul_add hh hπ0, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  have hcp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp.1).ne'
  set EA := ∫⁻ m : ℕ, (m : ℝ≥0∞) ∂(discGenFailLaw h π)
  set EB := ∫⁻ m : ℕ, (m : ℝ≥0∞) ∂μB
  rw [hN_lint, hmix, div_eq_mul_inv]
  calc
    ENNReal.ofReal ((1 - p) / p) * EA + EB
        = (ENNReal.ofReal (1 - p) * EA) * (ENNReal.ofReal p)⁻¹ +
            (ENNReal.ofReal p * EB) * (ENNReal.ofReal p)⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (sub_nonneg.mpr hp.2.le),
            ENNReal.ofReal_inv_of_pos hp.1, mul_right_comm (ENNReal.ofReal (1 - p)),
            mul_right_comm (ENNReal.ofReal p) EB,
            ENNReal.mul_inv_cancel hcp0 ENNReal.ofReal_ne_top, one_mul]
    _ = (ENNReal.ofReal p * EB + ENNReal.ofReal (1 - p) * EA) * (ENNReal.ofReal p)⁻¹ := by
          rw [add_mul, add_comm]

/-- Proposition 3.3: `T` is integrable and
`E[T] = (∑ F(j) π_j) / (∑ S(j) π_j)` whenever `∑ F(j) π_j < ∞`. -/
theorem integrable_and_integral_discGenCompletionLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0)
    (hsum : Summable (fun j : ℕ ↦ discCumSurvival h j * π.real {j})) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (discGenCompletionLaw h π) ∧
    (∫ n : ℕ, (n : ℝ) ∂(discGenCompletionLaw h π)) =
      (∑' j : ℕ, discCumSurvival h j * π.real {j}) / discGenSuccessProb h π := by
  have hp := discGenSuccessProb_mem_Ioo hh hπ0
  have hnn : ∀ j : ℕ, 0 ≤ discCumSurvival h j * π.real {j} :=
    fun j ↦ mul_nonneg (discCumSurvival_nonneg hh j) measureReal_nonneg
  refine integrable_and_integral_natCast_of_lintegral (div_nonneg (tsum_nonneg hnn) hp.1.le) ?_
  rw [lintegral_discGenCompletionLaw hh hπ0, lintegral_discGenAttemptLengthLaw hh,
    show (∑' j : ℕ, ENNReal.ofReal (discCumSurvival h j) * π {j}) =
      ENNReal.ofReal (∑' j : ℕ, discCumSurvival h j * π.real {j}) by
        rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
        exact tsum_congr fun j ↦ by
          rw [ENNReal.ofReal_mul (discCumSurvival_nonneg hh j), measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top π {j})],
    div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hp.1,
    ← ENNReal.ofReal_mul' (inv_nonneg.mpr hp.1.le), ← div_eq_mul_inv]

/-- Standalone expected completion time formula. -/
theorem integral_discGenCompletionLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0)
    (hsum : Summable (fun j : ℕ ↦ discCumSurvival h j * π.real {j})) :
    ∫ n : ℕ, (n : ℝ) ∂(discGenCompletionLaw h π) =
      (∑' j : ℕ, discCumSurvival h j * π.real {j}) / discGenSuccessProb h π :=
  (integrable_and_integral_discGenCompletionLaw hh hπ0 hsum).2

/-! ### General Compounding PGF and Geometric-Tail Catastrophe -/

private lemma integral_pow_sum_infinitePi {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : Integrable (fun m : ℕ ↦ t ^ m) μ) (n : ℕ) :
    Integrable (fun a : ℕ → ℕ ↦ t ^ (∑ i ∈ Finset.range n, a i))
      (Measure.infinitePi fun _ : ℕ ↦ μ) ∧
    (∫ a : ℕ → ℕ, t ^ (∑ i ∈ Finset.range n, a i)
      ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) = (pgf id μ t) ^ n := by
  let S := Finset.range n
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map (S.restrict : (ℕ → ℕ) → S → ℕ) =
      Measure.pi fun _ : S ↦ μ := Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ μ)
  have hprod : ∀ a : ℕ → ℕ,
      t ^ (∑ i ∈ S, a i) = (fun x : S → ℕ ↦ ∏ i : S, t ^ x i) (S.restrict a) := fun a ↦ by
    dsimp only [Finset.restrict_def]
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_coe_sort S (fun i ↦ t ^ a i)]
  have hpi_int : Integrable (fun x : S → ℕ ↦ ∏ i : S, t ^ x i) (Measure.pi fun _ : S ↦ μ) :=
    Integrable.fintype_prod (f := fun _ : S ↦ fun m : ℕ ↦ t ^ m) fun _ ↦ ht
  have hmeas_res : Measurable (S.restrict : (ℕ → ℕ) → S → ℕ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hint_seq : Integrable (fun a : ℕ → ℕ ↦ t ^ (∑ i ∈ S, a i))
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    rw [← hmap] at hpi_int
    exact ((integrable_map_measure hpi_int.aestronglyMeasurable hmeas_res.aemeasurable).mp
      hpi_int).congr (Filter.Eventually.of_forall fun a ↦ (hprod a).symm)
  refine ⟨hint_seq, ?_⟩
  have hpi_asm : AEStronglyMeasurable (fun x : S → ℕ ↦ ∏ i : S, t ^ x i)
      ((Measure.infinitePi fun _ : ℕ ↦ μ).map (S.restrict : (ℕ → ℕ) → S → ℕ)) := by
    rw [hmap]; exact hpi_int.aestronglyMeasurable
  rw [integral_congr_ae (Filter.Eventually.of_forall hprod),
    ← integral_map hmeas_res.aemeasurable hpi_asm, hmap,
    integral_fintype_prod_eq_prod (fun _ : S ↦ fun m : ℕ ↦ t ^ m)]
  simp [pgf_def, S]

/-- General geometric-compounding PGF and power-integrability identity for
`discGenCompletionLaw`. -/
theorem integrable_and_pgf_discGenCompletionLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) {w : ℝ}
    (hA_abs : Integrable (fun m : ℕ ↦ |w| ^ m) (discGenFailLaw h π))
    (hB_abs : Integrable (fun m : ℕ ↦ |w| ^ m) (discGenSuccLaw h π))
    (hgeom : (1 - discGenSuccessProb h π) * pgf id (discGenFailLaw h π) |w| < 1) :
    Integrable (fun n : ℕ ↦ w ^ n) (discGenCompletionLaw h π) ∧
    1 - (1 - discGenSuccessProb h π) * pgf id (discGenFailLaw h π) w ≠ 0 ∧
    pgf id (discGenCompletionLaw h π) w =
      discGenSuccessProb h π * pgf id (discGenSuccLaw h π) w /
        (1 - (1 - discGenSuccessProb h π) * pgf id (discGenFailLaw h π) w) := by
  let p := discGenSuccessProb h π
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := discGenSuccessProb_mem_Ioo hh hπ0
  let _ := isProbabilityMeasure_discGenFailLaw hh hπ0
  let _ := isProbabilityMeasure_discGenSuccLaw hh hπ0
  have hA_w : Integrable (fun m : ℕ ↦ w ^ m) (discGenFailLaw h π) :=
    hA_abs.mono' .of_discrete (Filter.Eventually.of_forall fun m ↦ by simp)
  let pI := Set.projIcc (0 : ℝ) 1 zero_le_one p
  let μN := geometricMeasure pI
  let μA := Measure.infinitePi fun _ : ℕ ↦ discGenFailLaw h π
  let μB := discGenSuccLaw h π
  have hGA_nn : 0 ≤ pgf id (discGenFailLaw h π) |w| := by
    rw [pgf_def]; exact integral_nonneg fun m ↦ pow_nonneg (abs_nonneg w) m
  have hGA_le : |pgf id (discGenFailLaw h π) w| ≤ pgf id (discGenFailLaw h π) |w| := by
    rw [pgf_def, pgf_def]
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans_eq (by simp))
  have hN_int : Integrable (fun n : ℕ ↦ (pgf id (discGenFailLaw h π) |w|) ^ n) μN := by
    rwa [integrable_pow_geometricMeasure_iff (projIcc_ne_zero_of_mem_Ioo hp),
      coe_projIcc_of_mem_Ioo hp, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.le) hGA_nn)]
  have hf_meas : Measurable (fun ω : CatastropheDecompSpace ↦ w ^ decompCompletionTime ω) :=
    measurable_decompCompletionTime.const_pow w
  have htot_int : Integrable (fun ω : CatastropheDecompSpace ↦ w ^ decompCompletionTime ω)
      (discGenDecompMeasure h π) := by
    rw [discGenDecompMeasure]
    change Integrable _ (μN.prod (μA.prod μB))
    rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun n ↦ ((integral_pow_sum_infinitePi hA_abs n).1.mul_prod
      hB_abs).mono' (hf_meas.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by simp [decompCompletionTime_apply, pow_add]), ?_⟩
    have hsecN : (fun n : ℕ ↦ ∫ z : (ℕ → ℕ) × ℕ, ‖w ^ decompCompletionTime (n, z)‖
        ∂(μA.prod μB)) = fun n ↦ (pgf id (discGenFailLaw h π) |w|) ^ n * pgf id μB |w| := by
      ext n
      have hpt : ∀ z : (ℕ → ℕ) × ℕ, ‖w ^ decompCompletionTime (n, z)‖ =
          |w| ^ (∑ i ∈ Finset.range n, z.1 i) * |w| ^ z.2 := fun z ↦ by
        simp [decompCompletionTime_apply, pow_add]
      simp_rw [hpt]
      rw [integral_prod_mul (fun a : ℕ → ℕ ↦ |w| ^ ∑ i ∈ Finset.range n, a i)
        (fun b : ℕ ↦ |w| ^ b), (integral_pow_sum_infinitePi hA_abs n).2]
      simp [pgf_def]
    rw [hsecN]; exact hN_int.mul_const _
  have hden_ne : 1 - (1 - p) * pgf id (discGenFailLaw h π) w ≠ 0 := fun h0 ↦ by
    have h1 := congrArg abs (sub_eq_zero.mp h0)
    rw [abs_one, abs_mul, abs_of_pos (sub_pos.mpr hp.2)] at h1
    linarith [mul_le_mul_of_nonneg_left hGA_le (sub_nonneg.mpr hp.2.le)]
  refine ⟨by rw [discGenCompletionLaw]; exact
    (integrable_map_measure .of_discrete measurable_decompCompletionTime.aemeasurable).mpr htot_int,
    hden_ne, ?_⟩
  rw [discGenCompletionLaw, pgf_map measurable_decompCompletionTime.aemeasurable, pgf_def,
    discGenDecompMeasure]
  change (∫ ω : ℕ × ((ℕ → ℕ) × ℕ), w ^ decompCompletionTime ω ∂(μN.prod (μA.prod μB))) = _
  rw [integral_prod _ htot_int]
  have hvalN : ∀ n : ℕ, (∫ z : (ℕ → ℕ) × ℕ, w ^ decompCompletionTime (n, z) ∂(μA.prod μB)) =
      (pgf id (discGenFailLaw h π) w) ^ n * pgf id μB w := fun n ↦ by
    simp_rw [decompCompletionTime_apply, pow_add]
    rw [integral_prod_mul (fun a : ℕ → ℕ ↦ w ^ ∑ i ∈ Finset.range n, a i) (fun b : ℕ ↦ w ^ b),
      (integral_pow_sum_infinitePi hA_w n).2]
    simp [pgf_def]
  rw [integral_congr_ae (Filter.Eventually.of_forall hvalN), integral_mul_const]
  have hg_geom := pgf_geometricMeasure (projIcc_ne_zero_of_mem_Ioo hp)
    (t := pgf id (discGenFailLaw h π) w) (by
      rw [coe_projIcc_of_mem_Ioo hp, abs_mul, abs_of_pos (sub_pos.mpr hp.2)]
      exact (mul_le_mul_of_nonneg_left hGA_le (sub_nonneg.mpr hp.2.le)).trans_lt hgeom)
  rw [pgf_def, coe_projIcc_of_mem_Ioo hp] at hg_geom
  dsimp only [id_eq] at hg_geom
  rw [hg_geom, div_mul_eq_mul_div]

/-- Definition 3.4: a hazard sequence `h` has *geometric tail* if
`h 1 = 1 - a` and `h t = q` for all `t ≥ 2`, with `a, q ∈ (0, 1)`. -/
def IsGeomTailHazard (h : ℕ → ℝ) : Prop :=
  ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ q ∈ Set.Ioo (0 : ℝ) 1, h 1 = 1 - a ∧ ∀ t ≥ 2, h t = q

/-- Unapplied defining equation for `IsGeomTailHazard`. -/
theorem isGeomTailHazard_def :
    IsGeomTailHazard = fun h : ℕ → ℝ ↦
      ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ q ∈ Set.Ioo (0 : ℝ) 1, h 1 = 1 - a ∧ ∀ t ≥ 2, h t = q := by rfl

@[simp]
theorem isGeomTailHazard_iff (h : ℕ → ℝ) :
    IsGeomTailHazard h ↔
      ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ q ∈ Set.Ioo (0 : ℝ) 1, h 1 = 1 - a ∧ ∀ t ≥ 2, h t = q := by rfl

/-- Every geometric-tail hazard mechanism is a valid age-based hazard mechanism. -/
theorem IsGeomTailHazard.isDiscreteHazardMech {h : ℕ → ℝ} (hg : IsGeomTailHazard h) :
    IsDiscreteHazardMech h := by
  rcases hg with ⟨a, ha, q, hq, h1, htail⟩
  refine ⟨fun t ht ↦ ?_⟩
  rcases eq_or_ne t 1 with rfl | _
  · rw [h1]; exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  · rw [htail t (by omega)]; exact hq

private lemma geomTail_survival_succ {h : ℕ → ℝ} {a q : ℝ} (h1 : h 1 = 1 - a)
    (htail : ∀ t ≥ 2, h t = q) (m : ℕ) :
    discSurvival h (m + 1) = a * (1 - q) ^ m := by
  induction m with
  | zero =>
    rw [zero_add, discSurvival_apply, show Finset.Icc 1 1 = {1} by decide,
      Finset.prod_singleton, h1]; simp
  | succ m ih => rw [discSurvival_succ, ih, htail (m + 2) (by omega), pow_succ]; ring

/-- Survival characterization of geometric-tail catastrophe:
`IsGeomTailHazard h ↔ ∃ a ∈ (0, 1), ∃ q ∈ (0, 1), ∀ t ≥ 1, S(t) = a * (1 - q) ^ (t - 1)`. -/
theorem isGeomTailHazard_iff_discSurvival (h : ℕ → ℝ) :
    IsGeomTailHazard h ↔
      ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ q ∈ Set.Ioo (0 : ℝ) 1,
        ∀ t ≥ 1, discSurvival h t = a * (1 - q) ^ (t - 1) := by
  refine ⟨fun ⟨a, ha, q, hq, h1, htail⟩ ↦ ⟨a, ha, q, hq, fun t ht ↦ ?_⟩,
    fun ⟨a, ha, q, hq, hS⟩ ↦ ⟨a, ha, q, hq, ?_, fun t ht ↦ ?_⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simpa using geomTail_survival_succ h1 htail m
  · have h1 := hS 1 le_rfl
    rw [discSurvival_apply, show Finset.Icc 1 1 = {1} by decide, Finset.prod_singleton] at h1
    simp at h1; linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hm1 := hS (m + 1) (by omega)
    have hm2 := hS (m + 2) (by omega)
    rw [show m + 2 = (m + 1) + 1 from rfl, discSurvival_succ, hm1, Nat.add_sub_cancel,
      Nat.add_sub_cancel, pow_succ] at hm2
    nlinarith [mul_pos ha.1 (pow_pos (sub_pos.mpr hq.2) m)]

/-- Success probability under geometric-tail hazard `(a, q)`:
`p = (a / (1 - q)) * g(1 - q)`. -/
theorem discGenSuccessProb_of_geomTail {h : ℕ → ℝ} {a q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : h 1 = 1 - a) (htail : ∀ t ≥ 2, h t = q)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    discGenSuccessProb h π = (a / (1 - q)) * pgf id π (1 - q) := by
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  rw [discGenSuccessProb_apply,
    pgf_eq_tsum π (abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩), ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [measureReal_def, hπ0]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [geomTail_survival_succ h1 htail m, pow_succ]; field_simp [hs.ne']

/-- Under geometric-tail hazard `(a, q)`, the conditional successful-attempt law equals
`succAttemptLaw π q` (`a / (1 - q)` cancels in Bayes conditioning). -/
theorem discGenSuccLaw_eq_succAttemptLaw_of_geomTail {h : ℕ → ℝ} {a q : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : h 1 = 1 - a) (htail : ∀ t ≥ 2, h t = q)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    discGenSuccLaw h π = succAttemptLaw π q := by
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have hp_mem : 0 < memSuccessProb π q := memSuccessProb_pos hπ0 hq
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [discGenSuccLaw_singleton hπ0, succAttemptLaw_singleton hπ0,
    discGenSuccessProb_of_geomTail hq h1 htail hπ0, ← memSuccessProb_apply]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [measureReal_def, hπ0]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    congr 1; rw [geomTail_survival_succ h1 htail m, pow_succ]
    field_simp [ha.1.ne', hs.ne', hp_mem.ne']

private lemma geomTail_failLaw_smul_eq {h : ℕ → ℝ} {a q : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : h 1 = 1 - a) (htail : ∀ t ≥ 2, h t = q)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    ENNReal.ofReal ((1 - q) * (1 - discGenSuccessProb h π)) • discGenFailLaw h π +
        ENNReal.ofReal (a * q) • Measure.dirac 1 =
      ENNReal.ofReal (a * (1 - memSuccessProb π q)) • failedAttemptLaw π q +
        ENNReal.ofReal ((1 - q) * (1 - a)) • Measure.dirac 1 := by
  have hh := IsGeomTailHazard.isDiscreteHazardMech ⟨a, ha, q, hq, h1, htail⟩
  have hgp : 0 < 1 - discGenSuccessProb h π := sub_pos.mpr (discGenSuccessProb_mem_Ioo hh hπ0).2
  have hmp : 0 < 1 - memSuccessProb π q := sub_pos.mpr (memSuccessProb_mem_Ioo hπ0 hq).2
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have hIci1 : π.real (Set.Ici 1) = 1 := by
    rw [show (Set.Ici 1 : Set ℕ) = ({0} : Set ℕ)ᶜ by ext k; simp [Nat.one_le_iff_ne_zero],
      measureReal_def, prob_compl_eq_one_sub (.of_discrete), hπ0]; simp
  refine Measure.ext_of_singleton fun k ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  rcases k with _ | _ | m
  · simp [failedAttemptLaw_singleton_zero]
  · simp only [discGenFailLaw_singleton_succ, failedAttemptLaw_singleton_succ, zero_add,
      discSurvival_zero, h1, pow_zero, mul_one, hIci1,
      Measure.dirac_apply' _ (.of_discrete), Set.indicator_of_mem (Set.mem_singleton 1),
      Pi.one_apply, mul_one]
    have := ha.1; have := hq.1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp [hgp.ne', hmp.ne']; ring
  · have h1not : (1 : ℕ) ∉ ({m + 1 + 1} : Set ℕ) := by simp
    simp only [discGenFailLaw_singleton_succ, failedAttemptLaw_singleton_succ,
      geomTail_survival_succ h1 htail m, htail (m + 2) (by omega),
      Measure.dirac_apply' _ (.of_discrete), Set.indicator_of_notMem h1not, mul_zero, add_zero]
    have := ha.1; have := hq.1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [pow_succ (1 - q) m]; field_simp [hgp.ne', hmp.ne']

private lemma geomTail_fail_integrable_and_pgf {h : ℕ → ℝ} {a q : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : h 1 = 1 - a) (htail : ∀ t ≥ 2, h t = q)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0)
    {w : ℝ} (hw : |w * (1 - q)| < 1) :
    Integrable (fun m : ℕ ↦ |w| ^ m) (discGenFailLaw h π) ∧
    (1 - discGenSuccessProb h π) * pgf id (discGenFailLaw h π) w =
      w * (1 - a) + a * q * w * (w * (1 - q) - pgf id π (w * (1 - q))) /
        ((1 - q) * (1 - w * (1 - q))) := by
  have hh := IsGeomTailHazard.isDiscreteHazardMech ⟨a, ha, q, hq, h1, htail⟩
  have hp_g := discGenSuccessProb_mem_Ioo hh hπ0
  have hp_m := memSuccessProb_mem_Ioo hπ0 hq
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have hw_abs : |(|w| * (1 - q))| < 1 := by rwa [abs_mul, abs_abs, ← abs_mul]
  have hmeas_eq := geomTail_failLaw_smul_eq ha hq h1 htail hπ0
  have hcL : 0 < (1 - q) * (1 - discGenSuccessProb h π) := mul_pos hs (sub_pos.mpr hp_g.2)
  have hcR : 0 ≤ a * (1 - memSuccessProb π q) := mul_nonneg ha.1.le (sub_nonneg.mpr hp_m.2.le)
  have hR_abs : Integrable (fun m : ℕ ↦ |w| ^ m)
      (ENNReal.ofReal (a * (1 - memSuccessProb π q)) • failedAttemptLaw π q +
        ENNReal.ofReal ((1 - q) * (1 - a)) • Measure.dirac 1) :=
    integrable_add_measure.mpr ⟨(integrable_pow_failedAttemptLaw hπ0 hq hw_abs).smul_measure
      ENNReal.ofReal_ne_top, (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top⟩
  have hL_abs : Integrable (fun m : ℕ ↦ |w| ^ m) (discGenFailLaw h π) :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr hcL).ne' ENNReal.ofReal_ne_top).mp
      (integrable_add_measure.mp (hmeas_eq ▸ hR_abs)).1
  refine ⟨hL_abs, ?_⟩
  have hLw : Integrable (fun m : ℕ ↦ w ^ m) (discGenFailLaw h π) :=
    hL_abs.mono' .of_discrete (Filter.Eventually.of_forall fun m ↦ by simp)
  have hFw := integrable_pow_failedAttemptLaw hπ0 hq hw
  have hint_eq := congrArg (fun μ : Measure ℕ ↦ ∫ m : ℕ, w ^ m ∂μ) hmeas_eq
  rw [integral_add_measure (hLw.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hFw.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, pow_one, ENNReal.toReal_ofReal hcL.le,
    ENNReal.toReal_ofReal (mul_nonneg ha.1.le hq.1.le), ENNReal.toReal_ofReal hcR,
    ENNReal.toReal_ofReal (mul_nonneg hs.le (sub_nonneg.mpr ha.2.le))] at hint_eq
  have hp1 : (∫ x : ℕ, w ^ x ∂discGenFailLaw h π) = pgf id (discGenFailLaw h π) w := by
    simp [pgf_def]
  have hp2 : (∫ x : ℕ, w ^ x ∂failedAttemptLaw π q) = pgf id (failedAttemptLaw π q) w := by
    simp [pgf_def]
  simp only [smul_eq_mul, hp1, hp2] at hint_eq
  rw [pgf_failedAttemptLaw hπ0 hq hw] at hint_eq
  have h1u : 1 - w * (1 - q) ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [abs_lt.mp hw]
  have hp1m : 1 - memSuccessProb π q ≠ 0 := (sub_pos.mpr hp_m.2).ne'
  set G := pgf id π (w * (1 - q))
  set X := (1 - discGenSuccessProb h π) * pgf id (discGenFailLaw h π) w
  refine mul_right_cancel₀ (mul_ne_zero hs.ne' h1u) ?_
  have hmul := congrArg (· * (1 - w * (1 - q))) hint_eq
  have hL : ((1 - q) * X + a * q * w) * (1 - w * (1 - q)) =
      (a * (1 - memSuccessProb π q) * (q * w * (1 - G) /
        ((1 - memSuccessProb π q) * (1 - w * (1 - q)))) + (1 - q) * (1 - a) * w) *
        (1 - w * (1 - q)) := by convert hmul using 2; ring
  have hR1 : (a * (1 - memSuccessProb π q) * (q * w * (1 - G) /
      ((1 - memSuccessProb π q) * (1 - w * (1 - q)))) + (1 - q) * (1 - a) * w) *
      (1 - w * (1 - q)) = a * q * w * (1 - G) + (1 - q) * (1 - a) * w * (1 - w * (1 - q)) := by
    field_simp [hp1m, h1u]
  have hR2 : (w * (1 - a) + a * q * w * (w * (1 - q) - G) / ((1 - q) * (1 - w * (1 - q)))) *
      ((1 - q) * (1 - w * (1 - q))) =
      w * (1 - a) * (1 - q) * (1 - w * (1 - q)) + a * q * w * (w * (1 - q) - G) := by
    field_simp [hs.ne', h1u]
  rw [hR1] at hL; rw [hR2]; linarith

/-- Open-disk convergence radius `r₀ > 1` and closed-form PGF under
geometric-tail catastrophe `(a, q)`. -/
theorem exists_radius_pgf_discGenCompletionLaw_of_geomTail {h : ℕ → ℝ} {a q : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : h 1 = 1 - a) (htail : ∀ t ≥ 2, h t = q)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    ∃ r₀ > 1, r₀ < 1 / (1 - q) ∧ ∀ w : ℝ, |w| < r₀ →
      Integrable (fun n : ℕ ↦ w ^ n) (discGenCompletionLaw h π) ∧
      (1 - q) * (1 - w) * (1 - w * (1 - q - a)) + a * q * w * pgf id π (w * (1 - q)) ≠ 0 ∧
      pgf id (discGenCompletionLaw h π) w =
        a * (1 - w * (1 - q)) * pgf id π (w * (1 - q)) /
          ((1 - q) * (1 - w) * (1 - w * (1 - q - a)) + a * q * w * pgf id π (w * (1 - q))) := by
  have hh := IsGeomTailHazard.isDiscreteHazardMech ⟨a, ha, q, hq, h1, htail⟩
  let _ := isProbabilityMeasure_discGenFailLaw hh hπ0
  have hp := discGenSuccessProb_mem_Ioo hh hπ0
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  let F : ℝ → ℝ := fun x ↦ x * (1 - a) +
    a * q * x * (x * (1 - q) - pgf id π (x * (1 - q))) / ((1 - q) * (1 - x * (1 - q)))
  have hF1 : F 1 = 1 - discGenSuccessProb h π := by
    dsimp [F]; rw [one_mul, one_mul, discGenSuccessProb_of_geomTail hq h1 htail hπ0,
      show 1 - (1 - q) = q by ring]; field_simp [hs.ne', hq.1.ne']; ring
  have hg_cont : ContinuousAt (fun x : ℝ ↦ pgf id π (x * (1 - q))) 1 :=
    ContinuousAt.comp (g := pgf id π) (f := fun x : ℝ ↦ x * (1 - q))
      (by simpa [one_mul] using
        (analyticOnNhd_pgf π (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩).continuousAt)
      (continuous_id.mul continuous_const).continuousAt
  have hF_cont : ContinuousAt F 1 :=
    (continuousAt_id.mul continuousAt_const).add (((continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_id.mul continuousAt_const).sub hg_cont)).div
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)))
      (by rw [show 1 - 1 * (1 - q) = q by ring]; exact mul_ne_zero hs.ne' hq.1.ne'))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hF_cont.eventually (gt_mem_nhds (show F 1 < 1 by rw [hF1]; linarith [hp.1])))
  let r₀ := min (1 + δ / 2) ((1 + 1 / (1 - q)) / 2)
  have h1_lt : 1 < 1 / (1 - q) := by rw [lt_div_iff₀ hs]; linarith [hq.1]
  have hr₀_gt : 1 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀_lt : r₀ < 1 / (1 - q) := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r₀, hr₀_gt, hr₀_lt, fun w hw ↦ ?_⟩
  have hw_s : |w * (1 - q)| < 1 := by
    rw [abs_mul, abs_of_pos hs]; exact (lt_div_iff₀ hs).mp (hw.trans hr₀_lt)
  have hw_abs_s : |(|w| * (1 - q))| < 1 := by rwa [abs_mul, abs_abs, ← abs_mul]
  have hfail := geomTail_fail_integrable_and_pgf ha hq h1 htail hπ0 hw_s
  have hB_abs : Integrable (fun m : ℕ ↦ |w| ^ m) (discGenSuccLaw h π) := by
    rw [discGenSuccLaw_eq_succAttemptLaw_of_geomTail ha hq h1 htail hπ0]
    exact integrable_pow_succAttemptLaw hπ0 hq hw_abs_s.le
  have hgeom : (1 - discGenSuccessProb h π) * pgf id (discGenFailLaw h π) |w| < 1 := by
    by_cases hw1 : |w| ≤ 1
    · have hle1 : pgf id (discGenFailLaw h π) |w| ≤ 1 := by
        rw [pgf_def]
        exact (integral_mono (integrable_pow_of_abs_le_one aemeasurable_id (by simpa))
          (integrable_const 1) fun m ↦ pow_le_one₀ (abs_nonneg w) hw1).trans_eq (by simp)
      nlinarith [hp.1, hp.2]
    · rw [(geomTail_fail_integrable_and_pgf ha hq h1 htail hπ0 hw_abs_s).2]
      exact hδ_ball (by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left (1 + δ / 2) ((1 + 1 / (1 - q)) / 2)])
  have hgen := integrable_and_pgf_discGenCompletionLaw hh hπ0 hfail.1 hB_abs hgeom
  have h1u : 1 - w * (1 - q) ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [abs_lt.mp hw_s]
  have hden_id : (1 - (1 - discGenSuccessProb h π) * pgf id (discGenFailLaw h π) w) *
      ((1 - q) * (1 - w * (1 - q))) =
      (1 - q) * (1 - w) * (1 - w * (1 - q - a)) + a * q * w * pgf id π (w * (1 - q)) := by
    rw [hfail.2]; set G := pgf id π (w * (1 - q)); field_simp [hs.ne', h1u]; ring
  have hden_ne : (1 - q) * (1 - w) * (1 - w * (1 - q - a)) +
      a * q * w * pgf id π (w * (1 - q)) ≠ 0 := by
    rw [← hden_id]; exact mul_ne_zero hgen.2.1 (mul_ne_zero hs.ne' h1u)
  refine ⟨hgen.1, hden_ne, ?_⟩
  have hp_mem0 : memSuccessProb π q ≠ 0 := (memSuccessProb_pos hπ0 hq).ne'
  have hnum : discGenSuccessProb h π * pgf id (discGenSuccLaw h π) w =
      (a / (1 - q)) * pgf id π (w * (1 - q)) := by
    rw [discGenSuccessProb_of_geomTail hq h1 htail hπ0,
      discGenSuccLaw_eq_succAttemptLaw_of_geomTail ha hq h1 htail hπ0,
      pgf_succAttemptLaw hπ0 hq hw_s.le, ← memSuccessProb_apply]
    set G := pgf id π (w * (1 - q))
    field_simp [hs.ne', hp_mem0]
  rw [hgen.2.2, hnum, eq_div_iff hden_ne, ← hden_id]
  have hD1 : 1 - (1 - discGenSuccessProb h π) * pgf id (discGenFailLaw h π) w ≠ 0 := hgen.2.1
  set D1 := 1 - (1 - discGenSuccessProb h π) * pgf id (discGenFailLaw h π) w
  set G := pgf id π (w * (1 - q))
  field_simp [hs.ne', hD1]

/-- Proposition 3.5: closed-form PGF on
`[-1, 1]` under geometric-tail catastrophe `(a, q)`. -/
theorem pgf_discGenCompletionLaw_of_geomTail {h : ℕ → ℝ} {a q : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : h 1 = 1 - a) (htail : ∀ t ≥ 2, h t = q)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0)
    {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    pgf id (discGenCompletionLaw h π) w =
      a * (1 - w * (1 - q)) * pgf id π (w * (1 - q)) /
        ((1 - q) * (1 - w) * (1 - w * (1 - q - a)) + a * q * w * pgf id π (w * (1 - q))) := by
  obtain ⟨r₀, hr₀, _, hpgf⟩ :=
    exists_radius_pgf_discGenCompletionLaw_of_geomTail ha hq h1 htail hπ0
  exact (hpgf w ((abs_le.mpr hw).trans_lt hr₀)).2.2

/-- Proposition 3.5: every geometric-tail hazard mechanism `h`
exhibits uniform affine PGF structure. -/
theorem hasUniformAffinePGF_discGenCompletionLaw_of_geomTail {h : ℕ → ℝ}
    (hg : IsGeomTailHazard h) :
    HasUniformAffinePGF (discGenCompletionLaw h) := by
  rcases hg with ⟨a, ha, q, hq, h1, htail⟩
  rw [hasUniformAffinePGF_iff]
  refine ⟨fun w ↦ a * (1 - w * (1 - q)), 0, fun w ↦ a * q * w,
    fun w ↦ (1 - q) * (1 - w) * (1 - w * (1 - q - a)), 1 - q, 1 - q,
    ⟨by linarith [hq.2], by linarith [hq.1]⟩,
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)),
    analyticAt_const, analyticAt_const.mul analyticAt_id,
    ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).mul
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const))),
    fun h0 ↦ by have := h0.eq_of_nhds; dsimp at this; nlinarith [ha.1, hq.1],
    fun h0 ↦ by have := h0.eq_of_nhds; dsimp at this; nlinarith [ha.1, hq.1], ?_⟩
  intro π _ hπ0
  have hp : 0 < pgf id π (1 - q) := by rw [← memSuccessProb_apply]; exact memSuccessProb_pos hπ0 hq
  obtain ⟨r₀, hr₀, _, hpgf⟩ :=
    exists_radius_pgf_discGenCompletionLaw_of_geomTail ha hq h1 htail hπ0
  refine ⟨by dsimp only; linarith [mul_pos (mul_pos ha.1 hq.1) hp], ?_⟩
  filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds
    (show |(1 : ℝ)| < r₀ by simpa using hr₀)] with w hw
  rw [(hpgf w hw).2.2, affineRatio_apply, Pi.zero_apply,
    show (1 - q) + (1 - q) * (w - 1) = w * (1 - q) by ring]; ring

/-- Specialization of `discGenCompletionLaw` at constant hazard `h t = q` (`a = 1 - q`) recovers
`memorylessCompletionLaw π q`. -/
theorem discGenCompletionLaw_eq_memorylessCompletionLaw {h : ℕ → ℝ} {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hconst : ∀ t ≥ 1, h t = q)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    discGenCompletionLaw h π = memorylessCompletionLaw π q := by
  have ha : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have h1 : h 1 = 1 - (1 - q) := by rw [hconst 1 le_rfl]; ring
  have hS : ∀ k : ℕ, discSurvival h k = (1 - q) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [discSurvival_succ, ih, hconst (k + 1) (by omega), pow_succ]
  have hp_eq : discGenSuccessProb h π = memSuccessProb π q := by
    rw [discGenSuccessProb_of_geomTail hq h1 (fun t ht ↦ hconst t (by omega)) hπ0,
      div_self (sub_pos.mpr hq.2).ne', one_mul, memSuccessProb_apply]
  have hsucc_eq :=
    discGenSuccLaw_eq_succAttemptLaw_of_geomTail ha hq h1 (fun t ht ↦ hconst t (by omega)) hπ0
  have hfail_eq : discGenFailLaw h π = failedAttemptLaw π q := by
    refine Measure.ext_of_singleton fun m ↦ ?_
    rcases m with _ | m
    · simp [failedAttemptLaw_singleton_zero]
    · rw [discGenFailLaw_singleton_succ, failedAttemptLaw_singleton_succ, hS m,
        hconst (m + 1) (by omega), hp_eq]
      congr 1; ring
  rw [discGenCompletionLaw, memorylessCompletionLaw_def, discGenDecompMeasure,
    catastropheDecompMeasure_def, hp_eq, hsucc_eq, hfail_eq]

end Papers.arxiv_2609_16566
