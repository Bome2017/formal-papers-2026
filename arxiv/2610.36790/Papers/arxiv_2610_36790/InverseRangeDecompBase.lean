module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36790.Defs
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib

import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Excursion Space and Boundary Recurrence for the Inverse Range

This module constructs the simple symmetric random walk (`ssrwWalk`, `ssrwExitTime`), the
product excursion space (`orrwExcursionMeasure`, `excursionY`, `excursionTau`, `excursionRep`)
hosting independent geometric boundary trials and SSRW excursions, proves mutual independence
and marginal laws of `(Y_i, τ_i^{(j)})`, and establishes the finite-horizon boundary stay-exit
recurrence `qStay` matching the excursion law, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36790.ssrwStepMeasure`, `Papers.arxiv_2610_36790.ssrwMeasure`,
  `Papers.arxiv_2610_36790.ssrwWalk`, `Papers.arxiv_2610_36790.ssrwExitTime`:
  simple symmetric random walk on `ℤ` and its hitting time of `{-1, i - 1}`.
* `Papers.arxiv_2610_36790.orrwExcursionMeasure`, `Papers.arxiv_2610_36790.excursionY`,
  `Papers.arxiv_2610_36790.excursionTau`, `Papers.arxiv_2610_36790.excursionRep`:
  product space realizing independent geometric boundary trials and SSRW excursion times.
* `Papers.arxiv_2610_36790.iIndepFun_excursionRep`,
  `Papers.arxiv_2610_36790.hasLaw_excursionY`,
  `Papers.arxiv_2610_36790.iIndepFun_excursionTau`,
  `Papers.arxiv_2610_36790.indepFun_excursionY_excursionTau`,
  `Papers.arxiv_2610_36790.hasLaw_excursionTau`:
  independence and distributional properties on `orrwExcursionMeasure c`.

## Source correspondence

* Section 2, Lemma 2.1 of `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Simple symmetric random walk and boundary hitting times -/

section SSRW

/-- Fair coin step measure on `Bool` for the simple symmetric random walk. -/
noncomputable def ssrwStepMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

theorem ssrwStepMeasure_def :
    ssrwStepMeasure = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

/-- The fair coin step measure `ssrwStepMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSSRWStepMeasure : IsProbabilityMeasure ssrwStepMeasure := by
  dsimp only [ssrwStepMeasure]
  infer_instance

@[simp]
theorem ssrwStepMeasure_real_singleton (b : Bool) : ssrwStepMeasure.real {b} = 1 / 2 := by
  rw [ssrwStepMeasure_def]
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]
    norm_num
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp)]

/-- Infinite product probability measure driving a simple symmetric random walk on `ℤ`. -/
noncomputable def ssrwMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ ssrwStepMeasure

theorem ssrwMeasure_def : ssrwMeasure = Measure.infinitePi fun _ : ℕ ↦ ssrwStepMeasure := by rfl

/-- The infinite product measure `ssrwMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSSRWMeasure : IsProbabilityMeasure ssrwMeasure := by
  dsimp only [ssrwMeasure]
  infer_instance

/-- Trajectory at time `t` of the simple symmetric random walk driven by `b : ℕ → Bool`. -/
def ssrwWalk (b : ℕ → Bool) (t : ℕ) : ℤ :=
  ∑ s ∈ Finset.range t, if b s then 1 else -1

theorem ssrwWalk_def (b : ℕ → Bool) (t : ℕ) :
    ssrwWalk b t = ∑ s ∈ Finset.range t, if b s then 1 else -1 := by rfl

@[simp]
theorem ssrwWalk_zero (b : ℕ → Bool) : ssrwWalk b 0 = 0 := by
  simp [ssrwWalk]

theorem ssrwWalk_succ (b : ℕ → Bool) (t : ℕ) :
    ssrwWalk b (t + 1) = ssrwWalk b t + if b t then 1 else -1 := by
  simp [ssrwWalk, Finset.sum_range_succ]

theorem ssrwWalk_succ_shift (b : ℕ → Bool) (t : ℕ) :
    ssrwWalk b (t + 1) = (if b 0 then 1 else -1) + ssrwWalk (fun k ↦ b (k + 1)) t := by
  simp [ssrwWalk, Finset.sum_range_succ']
  ring

theorem measurable_ssrwWalk (t : ℕ) : Measurable (fun b : ℕ → Bool ↦ ssrwWalk b t) := by
  have heq : (fun b : ℕ → Bool ↦ ssrwWalk b t) =
      (fun u : Fin t → Bool ↦ ∑ s : Fin t, if u s then (1 : ℤ) else -1) ∘
        (fun b (s : Fin t) ↦ b s.1) := by
    ext b
    simp only [Function.comp_apply, ssrwWalk, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    simp [hs]
  rw [heq]
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.1)

/-- Hitting time of `{-1, i - 1}` for the simple symmetric random walk started at `0`. -/
noncomputable def ssrwExitTime (i : ℕ) (b : ℕ → Bool) : ℕ :=
  sInf {t : ℕ | ssrwWalk b t = -1 ∨ ssrwWalk b t = (i : ℤ) - 1}

theorem ssrwExitTime_def (i : ℕ) (b : ℕ → Bool) :
    ssrwExitTime i b = sInf {t : ℕ | ssrwWalk b t = -1 ∨ ssrwWalk b t = (i : ℤ) - 1} := by rfl

@[simp]
theorem ssrwExitTime_one (b : ℕ → Bool) : ssrwExitTime 1 b = 0 := by
  rw [ssrwExitTime_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inr (by simp)))

private lemma nat_sInf_eq_iff {S : Set ℕ} {m : ℕ} :
    sInf S = m ↔ (m = 0 ∧ (0 ∈ S ∨ S = ∅)) ∨ (0 < m ∧ m ∈ S ∧ ∀ j < m, j ∉ S) := by
  constructor
  · intro hs
    by_cases hm : m = 0
    · left
      refine ⟨hm, ?_⟩
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact Or.inr rfl
      · left
        have hmem := Nat.sInf_mem hne
        rwa [hs, hm] at hmem
    · right
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hne : S.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at hs
        omega
      refine ⟨hmpos, hs ▸ Nat.sInf_mem hne, fun j hjm hjS ↦ ?_⟩
      have hle : sInf S ≤ j := Nat.sInf_le hjS
      omega
  · rintro (⟨rfl, h0 | rfl⟩ | ⟨_, hmS, hmin⟩)
    · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
    · exact Nat.sInf_empty
    · refine le_antisymm (Nat.sInf_le hmS) (le_csInf ⟨m, hmS⟩ fun j hj ↦ ?_)
      by_contra hlt
      push Not at hlt
      exact hmin j hlt hj

/-- Shifted hitting time of `{-1, i - 1}` for a simple symmetric random walk started at
`w : ℤ`. -/
private noncomputable def ssrwShiftExitTime (i : ℕ) (w : ℤ) (b : ℕ → Bool) : ℕ :=
  sInf {t : ℕ | w + ssrwWalk b t = -1 ∨ w + ssrwWalk b t = (i : ℤ) - 1}

private lemma measurable_ssrwShiftExitTime (i : ℕ) (w : ℤ) :
    Measurable (ssrwShiftExitTime i w) := by
  apply measurable_to_countable'
  intro m
  let H : ℕ → Set (ℕ → Bool) := fun t ↦
    {b | w + ssrwWalk b t = -1 ∨ w + ssrwWalk b t = (i : ℤ) - 1}
  have hHm : ∀ t, MeasurableSet (H t) := fun t ↦
    ((measurable_const.add (measurable_ssrwWalk t)) (measurableSet_singleton (-1))).union
      ((measurable_const.add (measurable_ssrwWalk t)) (measurableSet_singleton ((i : ℤ) - 1)))
  have hpre : ssrwShiftExitTime i w ⁻¹' {m} =
      if m = 0 then H 0 ∪ ⋂ t : ℕ, (H t)ᶜ
      else H m ∩ ⋂ j ∈ Finset.range m, (H j)ᶜ := by
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ssrwShiftExitTime]
    rw [nat_sInf_eq_iff]
    split_ifs with hm0
    · subst hm0
      simp only [true_and, Nat.lt_irrefl, false_and, or_false, Set.mem_union,
        Set.mem_iInter, Set.mem_compl_iff, Set.eq_empty_iff_forall_notMem]
      rfl
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      simp only [hm0, false_and, false_or, hmpos, true_and, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range]
      rfl
  rw [hpre]
  split_ifs with hm0
  · exact (hHm 0).union (MeasurableSet.iInter fun t ↦ (hHm t).compl)
  · exact (hHm m).inter (Finset.measurableSet_biInter (Finset.range m) fun j _ ↦ (hHm j).compl)

theorem measurable_ssrwExitTime (i : ℕ) : Measurable (ssrwExitTime i) := by
  have heq : ssrwExitTime i = ssrwShiftExitTime i 0 := by
    ext b
    simp [ssrwExitTime, ssrwShiftExitTime]
  rw [heq]
  exact measurable_ssrwShiftExitTime i 0

private lemma ssrwShiftExitTime_finite_ae {i : ℕ} {w : ℤ} (hi2 : 1 < i)
    (hw0 : 0 ≤ w) (hwi : w ≤ (i : ℤ) - 2) :
    ∀ᵐ b ∂ssrwMeasure, ∃ t : ℕ, w + ssrwWalk b t = -1 ∨ w + ssrwWalk b t = (i : ℤ) - 1 := by
  have hbounds : ∀ b : ℕ → Bool,
      (∀ t : ℕ, w + ssrwWalk b t ≠ -1 ∧ w + ssrwWalk b t ≠ (i : ℤ) - 1) →
      ∀ t : ℕ, 0 ≤ w + ssrwWalk b t ∧ w + ssrwWalk b t ≤ (i : ℤ) - 2 := by
    intro b hb t
    induction t with
    | zero => simp; omega
    | succ t ih =>
      have h1 := hb (t + 1)
      rw [ssrwWalk_succ] at h1 ⊢
      cases hbt : b t <;> simp [hbt] at h1 ⊢ <;> omega
  let e : ℕ × Fin i → ℕ := fun p ↦ p.1 * i + p.2.1
  have he_inj : Function.Injective e := by
    rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
    have h1 : m₁ * i + r₁.1 = m₂ * i + r₂.1 := h
    have hm : m₁ = m₂ := by
      have hdiv : (r₁.1 + m₁ * i) / i = (r₂.1 + m₂ * i) / i := by
        rw [add_comm r₁.1 _, add_comm r₂.1 _, h1]
      rwa [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt r₁.2, Nat.div_eq_of_lt r₂.2, zero_add, zero_add] at hdiv
    rw [hm] at h1
    exact Prod.ext hm (Fin.ext (Nat.add_left_cancel h1))
  let block : ℕ → (ℕ → Bool) → (Fin i → Bool) := fun m b r ↦ b (e (m, r))
  have hmap : ssrwMeasure.map (fun b m ↦ block m b) =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin i ↦ ssrwStepMeasure := by
    have h1 : (fun b m ↦ block m b) =
        (MeasurableEquiv.curry ℕ (Fin i) Bool) ∘ (fun b p ↦ b (e p)) := by
      ext b m r; rfl
    have hmeas1 : Measurable (fun (b : ℕ → Bool) (p : ℕ × Fin i) ↦ b (e p)) :=
      measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (e p)
    rw [h1, ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin i) Bool).measurable hmeas1,
      ssrwMeasure_def, Measure.map_infinitePi_infinitePi_of_inj he_inj]
    exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin i) ↦ ssrwStepMeasure)
  have hproj_eq : ∀ m, ssrwMeasure.map (block m) =
      Measure.infinitePi fun _ : Fin i ↦ ssrwStepMeasure := fun m ↦ by
    have h1 : ssrwMeasure.map (block m) =
        (ssrwMeasure.map (fun b k ↦ block k b)).map (Function.eval m) := by
      rw [Measure.map_map (measurable_pi_apply m) (by fun_prop)]; rfl
    rw [h1, hmap, Measure.infinitePi_map_eval]
  have hind : iIndepFun block ssrwMeasure := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun m ↦ by fun_prop), hmap]
    congrm Measure.infinitePi fun m ↦ ?_
    rw [hproj_eq m]
  let A : ℕ → Set (ℕ → Bool) := fun m ↦ {b | ∃ r : Fin i, block m b r = false}
  have hsub : {b | ¬ ∃ t : ℕ, w + ssrwWalk b t = -1 ∨ w + ssrwWalk b t = (i : ℤ) - 1} ⊆
      ⋂ m : ℕ, A m := by
    intro b hb
    simp only [Set.mem_iInter]
    intro m
    by_contra hnot
    simp only [A, Set.mem_ofPred_eq, not_exists] at hnot
    have hno : ∀ t : ℕ, w + ssrwWalk b t ≠ -1 ∧ w + ssrwWalk b t ≠ (i : ℤ) - 1 :=
      fun t ↦ not_or.mp (fun h ↦ hb ⟨t, h⟩)
    have hlo := (hbounds b hno (m * i)).1
    have hhi := (hbounds b hno ((m + 1) * i)).2
    have hstep : ssrwWalk b ((m + 1) * i) = ssrwWalk b (m * i) + (i : ℤ) := by
      have hsucc : ∀ k ≤ i, ssrwWalk b (m * i + k) = ssrwWalk b (m * i) + (k : ℤ) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hbt : b (m * i + k) = true := by
            cases hval : block m b ⟨k, by omega⟩ with
            | false => exact absurd hval (hnot ⟨k, by omega⟩)
            | true => exact hval
          rw [← add_assoc, ssrwWalk_succ, ihk (by omega)]
          simp [hbt]; ring
      simpa [Nat.add_mul, one_mul] using hsucc i le_rfl
    omega
  have hAm_val : ∀ m, ssrwMeasure (A m) = 1 - (1 / 2 : ℝ≥0∞) ^ i := fun m ↦ by
    have hcomp : A m = (block m) ⁻¹' ({fun _ : Fin i ↦ true})ᶜ := by ext b; simp [A, funext_iff]
    have hs : ssrwStepMeasure {true} = (1 / 2 : ℝ≥0∞) := by
      have hhalf : (unitInterval.toNNReal ⟨1 / 2, by norm_num, by norm_num⟩ : ℝ≥0) = 2⁻¹ := by
        ext; norm_num
      rw [ssrwStepMeasure_def, bernoulliMeasure_apply_of_mem_of_notMem _
        (measurableSet_singleton true) rfl (by simp), hhalf]
      simp
    rw [hcomp, ← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete, hproj_eq m,
      measure_compl (MeasurableSet.singleton _) (measure_ne_top _ _), measure_univ,
      Measure.infinitePi_singleton_of_fintype]
    simp [hs]
  have hnull : ssrwMeasure (⋂ m : ℕ, A m) = 0 := by
    have hp_lt : (1 - (1 / 2 : ℝ) ^ i) < 1 := by
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
      linarith
    have hp_nonneg : 0 ≤ (1 - (1 / 2 : ℝ) ^ i) := by
      have : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    refine le_antisymm ?_ bot_le
    have hreal : ssrwMeasure.real (⋂ m : ℕ, A m) = 0 := by
      refine le_antisymm ?_ MeasureTheory.measureReal_nonneg
      refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hp_nonneg hp_lt) ?_
      refine Eventually.of_forall fun N ↦ ?_
      have hsubN : (⋂ m : ℕ, A m) ⊆ ⋂ m ∈ Finset.range N, A m := by
        intro b hb; simp only [Set.mem_iInter] at hb ⊢; intro m _; exact hb m
      have hmeasN : ssrwMeasure (⋂ m ∈ Finset.range N, A m) =
          (1 - (1 / 2 : ℝ≥0∞) ^ i) ^ N := by
        have hindN := hind.meas_biInter (S := Finset.range N)
          (s := fun m ↦ (block m) ⁻¹' {u : Fin i → Bool | ∃ r, u r = false})
          (fun m _ ↦ ⟨{u | ∃ r, u r = false}, MeasurableSet.of_discrete, rfl⟩)
        change ssrwMeasure (⋂ m ∈ Finset.range N, A m) =
          ∏ m ∈ Finset.range N, ssrwMeasure (A m) at hindN
        rw [hindN]; simp [hAm_val]
      have hpow : (1 - (1 / 2 : ℝ) ^ i) ^ N = ((1 - (1 / 2 : ℝ≥0∞) ^ i) ^ N).toReal := by
        rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le
          (pow_le_one₀ (by norm_num) (by norm_num)) ENNReal.one_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_pow]
        simp
      rw [hpow, ← hmeasN]
      exact measureReal_mono hsubN (measure_ne_top _ _)
    by_contra hne
    have hfin : ssrwMeasure (⋂ m : ℕ, A m) ≠ ⊤ := measure_ne_top _ _
    rcases (ENNReal.toReal_eq_zero_iff _).mp hreal with h0 | htop
    · exact hne h0.le
    · exact hfin htop
  rw [ae_iff]
  exact measure_mono_null hsub hnull

theorem ssrwExitTime_finite_ae {i : ℕ} (hi : 1 ≤ i) :
    ∀ᵐ b ∂ssrwMeasure, ∃ t : ℕ, ssrwWalk b t = -1 ∨ ssrwWalk b t = (i : ℤ) - 1 := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · exact Eventually.of_forall fun b ↦ ⟨0, Or.inr (by simp)⟩
  · simpa using ssrwShiftExitTime_finite_ae hi2 le_rfl (by omega)

end SSRW

/-! ### 2. Excursion space and mutual independence of `(Y_i, τ_i^{(j)})` -/

section ExcursionSpace

/-- Product probability space hosting independent geometric boundary trials `Y_i` and arrays of
simple symmetric random walk hitting times `τ_i^{(j)}` for all `i ≥ 1, j ≥ 0`. -/
noncomputable def orrwExcursionMeasure (c : ℝ) : Measure (ℕ → ℕ × (ℕ → ℕ → Bool)) :=
  Measure.infinitePi fun _ : ℕ ↦
    (geometricMeasure (orrwBoundaryProb c)).prod (Measure.infinitePi fun _ : ℕ ↦ ssrwMeasure)

theorem orrwExcursionMeasure_def (c : ℝ) :
    orrwExcursionMeasure c =
      Measure.infinitePi fun _ : ℕ ↦
        (geometricMeasure (orrwBoundaryProb c)).prod
          (Measure.infinitePi fun _ : ℕ ↦ ssrwMeasure) := by rfl

/-- The product excursion measure `orrwExcursionMeasure c` is a probability measure. -/
instance instIsProbabilityMeasureORRWExcursionMeasure (c : ℝ) :
    IsProbabilityMeasure (orrwExcursionMeasure c) := by
  dsimp only [orrwExcursionMeasure]
  infer_instance

/-- Boundary excursion count `Y_i` on the excursion product space. -/
def excursionY (i : ℕ) (ξ : ℕ → ℕ × (ℕ → ℕ → Bool)) : ℕ :=
  (ξ i).1

theorem excursionY_def (i : ℕ) (ξ : ℕ → ℕ × (ℕ → ℕ → Bool)) :
    excursionY i ξ = (ξ i).1 := by rfl

/-- Interior SSRW excursion time `τ_i^{(j)}` on the excursion product space. -/
noncomputable def excursionTau (i j : ℕ) (ξ : ℕ → ℕ × (ℕ → ℕ → Bool)) : ℕ :=
  ssrwExitTime i ((ξ i).2 j)

theorem excursionTau_def (i j : ℕ) (ξ : ℕ → ℕ × (ℕ → ℕ → Bool)) :
    excursionTau i j ξ = ssrwExitTime i ((ξ i).2 j) := by rfl

/-- Excursion representation `1 + ∑_{j < Y_i} (1 + τ_i^{(j)})` on the excursion product space. -/
noncomputable def excursionRep (i : ℕ) (ξ : ℕ → ℕ × (ℕ → ℕ → Bool)) : ℕ :=
  1 + ∑ j ∈ Finset.range (excursionY i ξ), (1 + excursionTau i j ξ)

theorem excursionRep_def (i : ℕ) (ξ : ℕ → ℕ × (ℕ → ℕ → Bool)) :
    excursionRep i ξ = 1 + ∑ j ∈ Finset.range (excursionY i ξ), (1 + excursionTau i j ξ) := by
  rfl

theorem one_le_excursionRep (i : ℕ) (ξ : ℕ → ℕ × (ℕ → ℕ → Bool)) :
    1 ≤ excursionRep i ξ := by
  dsimp only [excursionRep]
  omega

theorem measurable_excursionY (i : ℕ) : Measurable (excursionY i) :=
  measurable_fst.comp (measurable_pi_apply i)

theorem measurable_excursionTau (i j : ℕ) : Measurable (excursionTau i j) :=
  (measurable_ssrwExitTime i).comp
    ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply i)))

private lemma measurable_sum_range {α : Type*} [MeasurableSpace α]
    (n : α → ℕ) (f : ℕ → α → ℕ) (hn : Measurable n) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x ↦ ∑ j ∈ Finset.range (n x), f j x) := by
  apply measurable_to_countable'
  intro m
  have hpre : (fun x ↦ ∑ j ∈ Finset.range (n x), f j x) ⁻¹' {m} =
      ⋃ k : ℕ, {x | n x = k} ∩ {x | ∑ j ∈ Finset.range k, f j x = m} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, exists_eq_left']
  rw [hpre]
  refine MeasurableSet.iUnion fun k ↦ (hn (measurableSet_singleton k)).inter ?_
  have hsum : Measurable (fun x ↦ ∑ j ∈ Finset.range k, f j x) :=
    Finset.measurable_sum _ fun j _ ↦ hf j
  exact hsum (measurableSet_singleton m)

theorem measurable_excursionRep (i : ℕ) : Measurable (excursionRep i) :=
  measurable_const.add (measurable_sum_range (excursionY i) (fun j ξ ↦ 1 + excursionTau i j ξ)
    (measurable_excursionY i) fun j ↦ measurable_const.add (measurable_excursionTau i j))

private lemma measurePreserving_excursion_eval (c : ℝ) (i : ℕ) :
    MeasurePreserving (fun ξ : ℕ → ℕ × (ℕ → ℕ → Bool) ↦ ξ i) (orrwExcursionMeasure c)
      ((geometricMeasure (orrwBoundaryProb c)).prod
        (Measure.infinitePi fun _ : ℕ ↦ ssrwMeasure)) :=
  measurePreserving_eval_infinitePi _ i

theorem iIndepFun_excursionRep (c : ℝ) :
    iIndepFun (fun i ξ ↦ excursionRep i ξ) (orrwExcursionMeasure c) := by
  let g (i : ℕ) (p : ℕ × (ℕ → ℕ → Bool)) : ℕ :=
    1 + ∑ j ∈ Finset.range p.1, (1 + ssrwExitTime i (p.2 j))
  have hg : ∀ i, Measurable (g i) := fun i ↦
    measurable_const.add (measurable_sum_range Prod.fst
      (fun j (p : ℕ × (ℕ → ℕ → Bool)) ↦ 1 + ssrwExitTime i (p.2 j)) measurable_fst
      fun j ↦ measurable_const.add ((measurable_ssrwExitTime i).comp
        ((measurable_pi_apply j).comp measurable_snd)))
  exact iIndepFun_infinitePi hg

theorem hasLaw_excursionY {c : ℝ} (_hc : 0 < c) (i : ℕ) :
    HasLaw (excursionY i) (geometricMeasure (orrwBoundaryProb c)) (orrwExcursionMeasure c) := by
  have hmp : MeasurePreserving Prod.fst
      ((geometricMeasure (orrwBoundaryProb c)).prod (Measure.infinitePi fun _ : ℕ ↦ ssrwMeasure))
      (geometricMeasure (orrwBoundaryProb c)) :=
    measurePreserving_fst
  exact hmp.comp_hasLaw (measurePreserving_excursion_eval c i).hasLaw

theorem indepFun_excursionY_excursionTau (c : ℝ) (i : ℕ) :
    IndepFun (excursionY i) (fun ξ j ↦ excursionTau i j ξ) (orrwExcursionMeasure c) := by
  let μi : Measure (ℕ × (ℕ → ℕ → Bool)) :=
    (geometricMeasure (orrwBoundaryProb c)).prod (Measure.infinitePi fun _ : ℕ ↦ ssrwMeasure)
  let φ : (ℕ → ℕ → Bool) → (ℕ → ℕ) := fun u j ↦ ssrwExitTime i (u j)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun j ↦
    (measurable_ssrwExitTime i).comp (measurable_pi_apply j)
  have hind0 : IndepFun (Prod.fst : ℕ × (ℕ → ℕ → Bool) → ℕ) (fun p ↦ φ p.2) μi :=
    indepFun_prod measurable_id hφ
  have hmp := measurePreserving_excursion_eval c i
  have hpair : Measurable (fun p : ℕ × (ℕ → ℕ → Bool) ↦ (p.1, φ p.2)) :=
    measurable_fst.prodMk (hφ.comp measurable_snd)
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_excursionY i).aemeasurable
    (measurable_pi_iff.mpr fun j ↦ measurable_excursionTau i j).aemeasurable]
  have hcomp1 : (fun ξ ↦ (excursionY i ξ, fun j ↦ excursionTau i j ξ)) =
      (fun p : ℕ × (ℕ → ℕ → Bool) ↦ (p.1, φ p.2)) ∘ (fun ξ ↦ ξ i) := rfl
  have hcomp2 : excursionY i = Prod.fst ∘ (fun ξ ↦ ξ i) := rfl
  have hcomp3 : (fun ξ j ↦ excursionTau i j ξ) = (φ ∘ Prod.snd) ∘ (fun ξ ↦ ξ i) := rfl
  rw [hcomp1, hcomp2, hcomp3,
    ← Measure.map_map hpair (measurable_pi_apply i),
    ← Measure.map_map measurable_fst (measurable_pi_apply i),
    ← Measure.map_map (hφ.comp measurable_snd) (measurable_pi_apply i), hmp.map_eq]
  exact hind0.map_prod_eq_prod_map_map measurable_fst.aemeasurable
    (hφ.comp measurable_snd).aemeasurable

theorem iIndepFun_excursionTau (c : ℝ) (i : ℕ) :
    iIndepFun (fun j ξ ↦ excursionTau i j ξ) (orrwExcursionMeasure c) := by
  let σ : Measure (ℕ → ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ ssrwMeasure
  have h0 : iIndepFun (fun j (u : ℕ → ℕ → Bool) ↦ ssrwExitTime i (u j)) σ :=
    iIndepFun_infinitePi fun _ ↦ measurable_ssrwExitTime i
  have hmp : MeasurePreserving (fun ξ : ℕ → ℕ × (ℕ → ℕ → Bool) ↦ (ξ i).2)
      (orrwExcursionMeasure c) σ :=
    measurePreserving_snd.comp (measurePreserving_excursion_eval c i)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h0 ⊢
  intro S s hs
  have hpre : (⋂ j ∈ S, (fun ξ ↦ excursionTau i j ξ) ⁻¹' s j) =
      (fun ξ ↦ (ξ i).2) ⁻¹' (⋂ j ∈ S, (fun u ↦ ssrwExitTime i (u j)) ⁻¹' s j) := by
    ext ξ; simp [excursionTau]
  have hmset : MeasurableSet (⋂ j ∈ S, (fun u : ℕ → ℕ → Bool ↦ ssrwExitTime i (u j)) ⁻¹' s j) :=
    Finset.measurableSet_biInter S fun j hj ↦
      (measurable_ssrwExitTime i).comp (measurable_pi_apply j) (hs j hj)
  rw [hpre, hmp.measure_preimage hmset.nullMeasurableSet, h0 S hs]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hprej : (fun ξ ↦ excursionTau i j ξ) ⁻¹' s j =
      (fun ξ ↦ (ξ i).2) ⁻¹' ((fun u ↦ ssrwExitTime i (u j)) ⁻¹' s j) := rfl
  have hmsetj : MeasurableSet ((fun u : ℕ → ℕ → Bool ↦ ssrwExitTime i (u j)) ⁻¹' s j) :=
    (measurable_ssrwExitTime i).comp (measurable_pi_apply j) (hs j hj)
  rw [hprej, hmp.measure_preimage hmsetj.nullMeasurableSet]

theorem hasLaw_excursionTau (c : ℝ) (i j : ℕ) :
    HasLaw (excursionTau i j) (ssrwMeasure.map (ssrwExitTime i)) (orrwExcursionMeasure c) := by
  have hmp1 : MeasurePreserving (fun ξ : ℕ → ℕ × (ℕ → ℕ → Bool) ↦ (ξ i).2 j)
      (orrwExcursionMeasure c) ssrwMeasure :=
    (measurePreserving_eval_infinitePi _ j).comp
      (measurePreserving_snd.comp (measurePreserving_excursion_eval c i))
  have hmp2 : MeasurePreserving (ssrwExitTime i) ssrwMeasure (ssrwMeasure.map (ssrwExitTime i)) :=
    ⟨measurable_ssrwExitTime i, rfl⟩
  exact hmp2.comp_hasLaw hmp1.hasLaw

end ExcursionSpace

/-! ### 3. Dynamic programming recurrence and excursion hitting law -/

section Recurrence

/-- Probability that an ORRW started at boundary offset `z ∈ {0, …, i}` inside a visited span of
length `i` stays inside `{0, …, i}` for `t - 1` steps and exits to `-1` or `i + 1` at step `t`. -/
noncomputable def qStay (c : ℝ) (i : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, z => if z = 0 ∨ z = i then 1 / (1 + c) else 0
  | t + 2, z =>
    if z = 0 then (c / (1 + c)) * qStay c i (t + 1) 1
    else if z = i then (c / (1 + c)) * qStay c i (t + 1) (i - 1)
    else (1 / 2) * (qStay c i (t + 1) (z + 1) + qStay c i (t + 1) (z - 1))

theorem qStay_zero (c : ℝ) (i z : ℕ) : qStay c i 0 z = 0 := by rfl

theorem qStay_one (c : ℝ) (i z : ℕ) :
    qStay c i 1 z = if z = 0 ∨ z = i then 1 / (1 + c) else 0 := by rfl

theorem qStay_add_two (c : ℝ) (i t z : ℕ) :
    qStay c i (t + 2) z =
      if z = 0 then (c / (1 + c)) * qStay c i (t + 1) 1
      else if z = i then (c / (1 + c)) * qStay c i (t + 1) (i - 1)
      else (1 / 2) * (qStay c i (t + 1) (z + 1) + qStay c i (t + 1) (z - 1)) := by rfl

theorem qStay_symm (c : ℝ) {i : ℕ} (hi : 1 ≤ i) (t : ℕ) :
    ∀ z ≤ i, qStay c i t z = qStay c i t (i - z) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro z hz
    rcases t with _ | _ | t
    · rfl
    · rw [qStay_one, qStay_one]
      by_cases h1 : z = 0 ∨ z = i
      · have h2 : i - z = 0 ∨ i - z = i := by rcases h1 with rfl | rfl <;> omega
        simp [h1, h2]
      · have h2 : ¬ (i - z = 0 ∨ i - z = i) := by
          rintro (h | h) <;> apply h1 <;> omega
        simp [h1, h2]
    · rw [qStay_add_two, qStay_add_two]
      by_cases hz0 : z = 0
      · subst hz0
        simp only [↓reduceIte, Nat.sub_zero, show i ≠ 0 by omega]
        rw [ih (t + 1) (by omega) 1 hi]
      · by_cases hzi : z = i
        · simp only [hzi, show i ≠ 0 by omega, ↓reduceIte, Nat.sub_self]
          rw [ih (t + 1) (by omega) (i - 1) (by omega)]
          have : i - (i - 1) = 1 := by omega
          rw [this]
        · have hiz0 : i - z ≠ 0 := by omega
          have hizi : i - z ≠ i := by omega
          simp only [hz0, hzi, hiz0, hizi, ↓reduceIte]
          rw [ih (t + 1) (by omega) (z + 1) (by omega), ih (t + 1) (by omega) (z - 1) (by omega)]
          have h1 : i - (z + 1) = i - z - 1 := by omega
          have h2 : i - (z - 1) = i - z + 1 := by omega
          rw [h1, h2, add_comm]

theorem qStay_nonneg {c : ℝ} (hc : 0 < c) (i t z : ℕ) : 0 ≤ qStay c i t z := by
  induction t using Nat.strongRecOn generalizing z with
  | ind t ih =>
    rcases t with _ | _ | t
    · simp [qStay_zero]
    · rw [qStay_one]
      split_ifs <;> positivity
    · rw [qStay_add_two]
      have h1 := ih (t + 1) (by omega) 1
      have h2 := ih (t + 1) (by omega) (i - 1)
      have h3 := ih (t + 1) (by omega) (z + 1)
      have h4 := ih (t + 1) (by omega) (z - 1)
      split_ifs <;> positivity

/-- Probability that an SSRW started at `w : ℤ` hits `{-1, i - 1}` at exact time `s`. -/
private noncomputable def rHit (i s : ℕ) (w : ℤ) : ℝ :=
  ssrwMeasure.real {b | ssrwShiftExitTime i w b = s}

private lemma indepFun_head_tail_ssrwMeasure :
    IndepFun (fun b : ℕ → Bool ↦ b 0) (fun b (k : ℕ) ↦ b (k + 1)) ssrwMeasure := by
  have hind : iIndepFun (fun n (b : ℕ → Bool) ↦ b n) ssrwMeasure :=
    iIndepFun_infinitePi (X := fun _ (x : Bool) ↦ x) fun _ ↦ measurable_id
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Set.mem_singleton_iff] at hx1; rw [Set.mem_Ioi] at hx2; omega
  have hst := hind.indepFun_set ({0} : Set ℕ) (Set.Ioi 0) hdisj fun _ ↦ measurable_pi_apply _
  have h1 : (fun b : ℕ → Bool ↦ b 0) =
      (fun f : ({0} : Set ℕ) → Bool ↦ f ⟨0, rfl⟩) ∘ (fun b (x : ({0} : Set ℕ)) ↦ b x.1) := rfl
  have h2 : (fun b : ℕ → Bool ↦ fun k : ℕ ↦ b (k + 1)) =
      (fun f : Set.Ioi (0 : ℕ) → Bool ↦ fun k : ℕ ↦ f ⟨k + 1, by simp⟩) ∘
        (fun b (x : Set.Ioi (0 : ℕ)) ↦ b x.1) := rfl
  rw [h1, h2]
  exact hst.comp (measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ)))
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨k + 1, by simp⟩ : Set.Ioi (0 : ℕ)))

private lemma measurePreserving_tail_ssrwMeasure :
    MeasurePreserving (fun b : ℕ → Bool ↦ fun k : ℕ ↦ b (k + 1)) ssrwMeasure ssrwMeasure :=
  ⟨measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1),
    Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective⟩

private lemma rHit_zero_of_interior {i : ℕ} (hi2 : 1 < i) {w : ℤ}
    (hw0 : 0 ≤ w) (hwi : w ≤ (i : ℤ) - 2) :
    rHit i 0 w = 0 := by
  rw [rHit, measureReal_eq_zero_iff]
  refine measure_mono_null ?_ (ae_iff.mp (ssrwShiftExitTime_finite_ae hi2 hw0 hwi))
  intro b hb
  simp only [Set.mem_ofPred_eq, ssrwShiftExitTime, nat_sInf_eq_iff] at hb
  rcases hb with ⟨_, h0 | hemp⟩ | ⟨hpos, _, _⟩
  · simp only [ssrwWalk_zero, add_zero] at h0; omega
  · intro hex; rcases hex with ⟨t, ht⟩
    have hmem : t ∈ {t : ℕ | w + ssrwWalk b t = -1 ∨ w + ssrwWalk b t = (i : ℤ) - 1} := ht
    rw [hemp] at hmem
    exact hmem
  · omega

private lemma sInf_eq_succ_iff {S : Set ℕ} (hne : S.Nonempty) (h0 : 0 ∉ S) (s : ℕ) :
    sInf S = s + 1 ↔ sInf {u : ℕ | u + 1 ∈ S} = s := by
  have hne' : {u : ℕ | u + 1 ∈ S}.Nonempty := by
    rcases hne with ⟨t, ht⟩
    have ht0 : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ht0
    exact ⟨u, ht⟩
  rw [nat_sInf_eq_iff, nat_sInf_eq_iff]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [one_ne_zero, false_and, false_or, zero_lt_one, true_and, Nat.lt_one_iff,
      Set.mem_ofPred_eq, zero_add]
    constructor
    · rintro ⟨h1, _⟩; exact Or.inl (Or.inl h1)
    · rintro ((h1 | hemp) | ⟨hpos, _, _⟩)
      · refine ⟨h1, fun j hj ↦ ?_⟩; subst hj; exact h0
      · exfalso; rcases hne' with ⟨u, hu⟩; rw [hemp] at hu; exact hu
      · omega
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, false_or,
      Nat.succ_pos, true_and, hs0, hspos, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hs1, hmin⟩
      exact ⟨hs1, fun u hu ↦ hmin (u + 1) (by omega)⟩
    · rintro ⟨hs1, hmin⟩
      refine ⟨hs1, fun j hj ↦ ?_⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · exact h0
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj0
        exact hmin u (by omega)

private lemma rHit_succ_interior {i : ℕ} (hi2 : 1 < i) (s : ℕ) {w : ℤ}
    (hw0 : 0 ≤ w) (hwi : w ≤ (i : ℤ) - 2) :
    rHit i (s + 1) w = (1 / 2) * (rHit i s (w + 1) + rHit i s (w - 1)) := by
  let S (b : ℕ → Bool) : Set ℕ := {t | w + ssrwWalk b t = -1 ∨ w + ssrwWalk b t = (i : ℤ) - 1}
  have hae : ∀ᵐ b ∂ssrwMeasure, (S b).Nonempty ∧ 0 ∉ S b := by
    filter_upwards [ssrwShiftExitTime_finite_ae hi2 hw0 hwi] with b hb
    refine ⟨hb, fun h0 ↦ ?_⟩
    change w + ssrwWalk b 0 = -1 ∨ w + ssrwWalk b 0 = (i : ℤ) - 1 at h0
    rw [ssrwWalk_zero, add_zero] at h0
    omega
  have hsplit : {b | ssrwShiftExitTime i w b = s + 1} =ᵐ[ssrwMeasure]
      ({b | b 0 = true} ∩
        {b | ssrwShiftExitTime i (w + 1) (fun k ↦ b (k + 1)) = s}) ∪
      ({b | b 0 = false} ∩
        {b | ssrwShiftExitTime i (w - 1) (fun k ↦ b (k + 1)) = s}) := by
    filter_upwards [hae] with b ⟨hne, h0⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    dsimp only [ssrwShiftExitTime]
    rw [sInf_eq_succ_iff hne h0 s]
    cases hb0 : b 0
    · simp only [Bool.false_eq_true, false_and, false_or, true_and]
      have hset : {u : ℕ | u + 1 ∈ S b} =
          {u : ℕ | (w - 1) + ssrwWalk (fun k ↦ b (k + 1)) u = -1 ∨
            (w - 1) + ssrwWalk (fun k ↦ b (k + 1)) u = (i : ℤ) - 1} := by
        ext u
        simp only [S, Set.mem_ofPred_eq, ssrwWalk_succ_shift, hb0, Bool.false_eq_true, ↓reduceIte]
        constructor <;> intro h <;> omega
      rw [hset]
    · simp only [true_and, Bool.true_eq_false, false_and, or_false]
      have hset : {u : ℕ | u + 1 ∈ S b} =
          {u : ℕ | (w + 1) + ssrwWalk (fun k ↦ b (k + 1)) u = -1 ∨
            (w + 1) + ssrwWalk (fun k ↦ b (k + 1)) u = (i : ℤ) - 1} := by
        ext u
        simp only [S, Set.mem_ofPred_eq, ssrwWalk_succ_shift, hb0, ↓reduceIte]
        constructor <;> intro h <;> omega
      rw [hset]
  have hmeas_head : ∀ v : Bool, MeasurableSet {b : ℕ → Bool | b 0 = v} := fun v ↦ by
    change MeasurableSet ((fun b : ℕ → Bool ↦ b 0) ⁻¹' {v})
    exact measurable_pi_apply 0 (measurableSet_singleton v)
  have hmeas_tail : ∀ w' : ℤ,
      MeasurableSet {b : ℕ → Bool | ssrwShiftExitTime i w' (fun k ↦ b (k + 1)) = s} := fun w' ↦
    (measurable_ssrwShiftExitTime i w').comp measurePreserving_tail_ssrwMeasure.measurable
      (measurableSet_singleton s)
  have hdisj : Disjoint
      ({b : ℕ → Bool | b 0 = true} ∩
        {b | ssrwShiftExitTime i (w + 1) (fun k ↦ b (k + 1)) = s})
      ({b : ℕ → Bool | b 0 = false} ∩
        {b | ssrwShiftExitTime i (w - 1) (fun k ↦ b (k + 1)) = s}) :=
    Set.disjoint_left.mpr fun b h1 h2 ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      rw [h1.1] at h2
      cases h2.1
  have hhead_val : ∀ v : Bool, ssrwMeasure.real {b : ℕ → Bool | b 0 = v} = 1 / 2 := fun v ↦ by
    have hmp0 : MeasurePreserving (fun b : ℕ → Bool ↦ b 0) ssrwMeasure ssrwStepMeasure :=
      measurePreserving_eval_infinitePi _ 0
    have hpre0 : {b : ℕ → Bool | b 0 = v} = (fun b ↦ b 0) ⁻¹' {v} := rfl
    rw [hpre0, Measure.real, hmp0.measure_preimage (measurableSet_singleton v).nullMeasurableSet]
    exact ssrwStepMeasure_real_singleton v
  have htail_val : ∀ w' : ℤ,
      ssrwMeasure.real {b : ℕ → Bool | ssrwShiftExitTime i w' (fun k ↦ b (k + 1)) = s} =
        rHit i s w' := fun w' ↦ by
    have hpre1 : {b : ℕ → Bool | ssrwShiftExitTime i w' (fun k ↦ b (k + 1)) = s} =
        (fun b (k : ℕ) ↦ b (k + 1)) ⁻¹' {b | ssrwShiftExitTime i w' b = s} := rfl
    have hm1 : MeasurableSet {b : ℕ → Bool | ssrwShiftExitTime i w' b = s} :=
      (measurable_ssrwShiftExitTime i w') (measurableSet_singleton s)
    rw [hpre1, Measure.real,
      measurePreserving_tail_ssrwMeasure.measure_preimage hm1.nullMeasurableSet]
    rfl
  have hind_mul : ∀ (v : Bool) (w' : ℤ),
      ssrwMeasure.real ({b : ℕ → Bool | b 0 = v} ∩
        {b | ssrwShiftExitTime i w' (fun k ↦ b (k + 1)) = s}) =
      (1 / 2) * rHit i s w' := fun v w' ↦ by
    have hm := indepFun_head_tail_ssrwMeasure.measure_inter_preimage_eq_mul
      {v} {b : ℕ → Bool | ssrwShiftExitTime i w' b = s}
      (measurableSet_singleton v)
      ((measurable_ssrwShiftExitTime i w') (measurableSet_singleton s))
    change ssrwMeasure ({b : ℕ → Bool | b 0 = v} ∩
        {b | ssrwShiftExitTime i w' (fun k ↦ b (k + 1)) = s}) =
      ssrwMeasure {b : ℕ → Bool | b 0 = v} *
        ssrwMeasure {b | ssrwShiftExitTime i w' (fun k ↦ b (k + 1)) = s} at hm
    rw [Measure.real, hm, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      hhead_val v, htail_val w']
  rw [rHit, measureReal_congr hsplit,
    measureReal_union hdisj (hmeas_head false |>.inter (hmeas_tail (w - 1))),
    hind_mul true (w + 1), hind_mul false (w - 1), mul_add]

private lemma rHit_boundary_left (i s : ℕ) : rHit i s (-1) = if s = 0 then 1 else 0 := by
  have heq : {b : ℕ → Bool | ssrwShiftExitTime i (-1) b = s} =
      if s = 0 then Set.univ else ∅ := by
    ext b
    have h0 : ssrwShiftExitTime i (-1) b = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inl (by simp)))
    split_ifs with hs
    · simp [h0, hs]
    · simp [h0, Ne.symm hs]
  rw [rHit, heq]
  split_ifs <;> simp

private lemma rHit_boundary_right {i : ℕ} (_hi : 1 ≤ i) (s : ℕ) :
    rHit i s ((i : ℤ) - 1) = if s = 0 then 1 else 0 := by
  have heq : {b : ℕ → Bool | ssrwShiftExitTime i ((i : ℤ) - 1) b = s} =
      if s = 0 then Set.univ else ∅ := by
    ext b
    have h0 : ssrwShiftExitTime i ((i : ℤ) - 1) b = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inr (by simp)))
    split_ifs with hs
    · simp [h0, hs]
    · simp [h0, Ne.symm hs]
  rw [rHit, heq]
  split_ifs <;> simp

private lemma qStay_eq_sum_rHit (c : ℝ) {i : ℕ} (hi : 1 ≤ i) (t : ℕ) :
    ∀ z ≤ i, qStay c i (t + 1) z =
      ∑ s ∈ Finset.range (t + 1), rHit i s ((z : ℤ) - 1) * qStay c i (t + 1 - s) 0 := by
  induction t with
  | zero =>
    intro z hz
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero]
    by_cases hz0 : z = 0
    · subst hz0; simp [qStay_one, rHit_boundary_left]
    · by_cases hzi : z = i
      · subst hzi; simp [qStay_one, rHit_boundary_right hi]
      · have hi2 : 1 < i := by omega
        have h0 := rHit_zero_of_interior hi2 (w := (z : ℤ) - 1) (by omega) (by omega)
        simp [qStay_one, hz0, hzi, h0]
  | succ t ih =>
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_sub, tsub_zero]
      rw [rHit_boundary_left]
      simp only [↓reduceIte, one_mul]
      have hzero : ∑ k ∈ Finset.range (t + 1),
          rHit i (k + 1) (-1) * qStay c i (t + 1 + 1 - (k + 1)) 0 = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [rHit_boundary_left]
      rw [hzero, zero_add]
    · by_cases hzi : z = i
      · rw [Finset.sum_range_succ', hzi]
        simp only [tsub_zero]
        rw [rHit_boundary_right hi]
        simp only [↓reduceIte, one_mul]
        have hzero : ∑ k ∈ Finset.range (t + 1),
            rHit i (k + 1) ((i : ℤ) - 1) * qStay c i (t + 1 + 1 - (k + 1)) 0 = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [rHit_boundary_right hi]
        rw [hzero, zero_add]
        have hsym := qStay_symm c hi (t + 2) i le_rfl
        rw [Nat.sub_self] at hsym
        exact hsym
      · have hi2 : 1 < i := by omega
        have hq : qStay c i (t + 2) z =
            (1 / 2) * (qStay c i (t + 1) (z + 1) + qStay c i (t + 1) (z - 1)) := by
          rw [qStay_add_two]; simp [hz0, hzi]
        rw [hq, ih (z + 1) (by omega), ih (z - 1) (by omega)]
        symm
        rw [Finset.sum_range_succ']
        have h0 := rHit_zero_of_interior hi2 (w := (z : ℤ) - 1) (by omega) (by omega)
        rw [h0, zero_mul, add_zero, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hrec := rHit_succ_interior hi2 s (w := (z : ℤ) - 1) (by omega) (by omega)
        have hw1 : ((z : ℤ) - 1) + 1 = ((z + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
        have hw2 : ((z : ℤ) - 1) - 1 = ((z - 1 : ℕ) : ℤ) - 1 := by
          have : 1 ≤ z := by omega
          omega
        rw [hw1, hw2] at hrec
        have hsub : t + 1 + 1 - (s + 1) = t + 1 - s := by omega
        rw [hrec, hsub]
        ring

private lemma qStay_succ_zero_rec (c : ℝ) {i : ℕ} (hi : 1 ≤ i) (t : ℕ) :
    qStay c i (t + 2) 0 =
      (c / (1 + c)) * ∑ s ∈ Finset.range (t + 1),
        ssrwMeasure.real {b | ssrwExitTime i b = s} * qStay c i (t + 1 - s) 0 := by
  have h1 : qStay c i (t + 2) 0 = (c / (1 + c)) * qStay c i (t + 1) 1 := by
    rw [qStay_add_two]; rfl
  rw [h1, qStay_eq_sum_rHit c hi t 1 hi]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  simp [rHit, ssrwShiftExitTime, ssrwExitTime]

/-- Excursion probability `ℙ(1 + ∑_{j < Y_i} (1 + τ_i^{(j)}) = t)` equals `qStay c i t 0`. -/
theorem real_excursionRep_eq_qStay {c : ℝ} (hc : 0 < c) {i : ℕ} (hi : 1 ≤ i) (t : ℕ) :
    (orrwExcursionMeasure c).real {ξ | excursionRep i ξ = t} = qStay c i t 0 := by
  have hp_coe : (orrwBoundaryProb c : ℝ) = 1 / (1 + c) := coe_orrwBoundaryProb hc
  have hp_ne : orrwBoundaryProb c ≠ 0 := by
    intro h0
    have : (orrwBoundaryProb c : ℝ) = 0 := by rw [h0]; rfl
    rw [hp_coe] at this
    have : (0 : ℝ) < 1 / (1 + c) := by positivity
    linarith
  have h1p : 1 - (orrwBoundaryProb c : ℝ) = c / (1 + c) := by
    rw [hp_coe]
    have hc1 : 1 + c ≠ 0 := by linarith
    field_simp; ring
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases t with _ | _ | t
    · have hemp : {ξ | excursionRep i ξ = 0} = ∅ := by
        ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := one_le_excursionRep i ξ; omega
      simp [hemp, qStay_zero]
    · have heq : {ξ | excursionRep i ξ = 1} = {ξ | excursionY i ξ = 0} := by
        ext ξ
        simp only [Set.mem_ofPred_eq, excursionRep]
        constructor
        · intro h
          by_contra hy0
          obtain ⟨y, hy⟩ := Nat.exists_eq_add_one_of_ne_zero hy0
          rw [hy, Finset.sum_range_succ] at h
          omega
        · intro hy0; simp [hy0]
      rw [heq]
      have hlaw := (hasLaw_excursionY hc i).map_eq
      have hpre : {ξ | excursionY i ξ = 0} = excursionY i ⁻¹' {0} := rfl
      rw [hpre, Measure.real,
        ← Measure.map_apply (measurable_excursionY i) (measurableSet_singleton 0),
        hlaw, geometricMeasure_singleton hp_ne 0]
      simp [hp_coe, qStay_one]
      linarith
    · rw [qStay_succ_zero_rec c hi t]
      let μg : Measure ℕ := geometricMeasure (orrwBoundaryProb c)
      let σ : Measure (ℕ → ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ ssrwMeasure
      let rep : ℕ → (ℕ → ℕ → Bool) → ℕ :=
        fun y u ↦ 1 + ∑ j ∈ Finset.range y, (1 + ssrwExitTime i (u j))
      have hrep_meas : ∀ y, Measurable (rep y) := fun y ↦
        measurable_const.add (Finset.measurable_sum _ fun j _ ↦
          measurable_const.add ((measurable_ssrwExitTime i).comp (measurable_pi_apply j)))
      let S : Set (ℕ × (ℕ → ℕ → Bool)) := {q | rep q.1 q.2 = t + 2}
      have hS_meas : MeasurableSet S := by
        have : S = (fun q : ℕ × (ℕ → ℕ → Bool) ↦ rep q.1 q.2) ⁻¹' {t + 2} := rfl
        rw [this]
        have hpair : Measurable (fun q : ℕ × (ℕ → ℕ → Bool) ↦ rep q.1 q.2) := by
          apply measurable_to_countable'
          intro m
          have hp : (fun q : ℕ × (ℕ → ℕ → Bool) ↦ rep q.1 q.2) ⁻¹' {m} =
              ⋃ y : ℕ, ({y} : Set ℕ) ×ˢ {u | rep y u = m} := by
            ext q; simp [Set.mem_iUnion]
          rw [hp]
          exact MeasurableSet.iUnion fun y ↦
            (measurableSet_singleton y).prod (hrep_meas y (measurableSet_singleton m))
        exact hpair (measurableSet_singleton (t + 2))
      have hpre_i : {ξ | excursionRep i ξ = t + 2} = (fun ξ ↦ ξ i) ⁻¹' S := rfl
      have hmp_i := measurePreserving_excursion_eval c i
      have hS_decomp : S = ⋃ y : ℕ, ({y + 1} : Set ℕ) ×ˢ
          (⋃ s ∈ Finset.range (t + 1),
            {u : ℕ → ℕ → Bool | ssrwExitTime i (u 0) = s} ∩
            {u | rep y (fun j ↦ u (j + 1)) = t + 1 - s}) := by
        ext ⟨y0, u⟩
        simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_inter_iff]
        constructor
        · intro h
          have hy0 : y0 ≠ 0 := by intro h0; subst h0; simp [rep] at h
          obtain ⟨y, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hy0
          refine ⟨y, rfl, ssrwExitTime i (u 0), ?_, rfl, ?_⟩
          · dsimp only [rep] at h; rw [Finset.sum_range_succ'] at h; rw [Finset.mem_range]; omega
          · dsimp only [rep] at h ⊢; rw [Finset.sum_range_succ'] at h; omega
        · rintro ⟨y, rfl, s, hs, rfl, hrest⟩
          rw [Finset.mem_range] at hs
          dsimp only [rep] at hrest ⊢
          rw [Finset.sum_range_succ']; omega
      have hdisj_y : Pairwise (Function.onFun Disjoint fun y : ℕ ↦
          ({y + 1} : Set ℕ) ×ˢ
            (⋃ s ∈ Finset.range (t + 1),
              {u : ℕ → ℕ → Bool | ssrwExitTime i (u 0) = s} ∩
              {u | rep y (fun j ↦ u (j + 1)) = t + 1 - s})) := by
        intro y₁ y₂ hy
        refine Set.disjoint_left.mpr fun q hq₁ hq₂ ↦ hy ?_
        simp only [Set.mem_prod, Set.mem_singleton_iff] at hq₁ hq₂; omega
      have hmeas_y : ∀ y : ℕ, MeasurableSet (({y + 1} : Set ℕ) ×ˢ
          (⋃ s ∈ Finset.range (t + 1),
            {u : ℕ → ℕ → Bool | ssrwExitTime i (u 0) = s} ∩
            {u | rep y (fun j ↦ u (j + 1)) = t + 1 - s})) := fun y ↦
        (measurableSet_singleton _).prod (Finset.measurableSet_biUnion _ fun _ _ ↦
          (((measurable_ssrwExitTime i).comp (measurable_pi_apply 0))
              (measurableSet_singleton _)).inter
            ((hrep_meas y).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
              (measurableSet_singleton _)))
      have hind_0 : ∀ y : ℕ,
          IndepFun (fun u : ℕ → ℕ → Bool ↦ ssrwExitTime i (u 0))
            (fun u ↦ rep y (fun j ↦ u (j + 1))) σ := fun y ↦ by
        have h0 : iIndepFun (fun j (u : ℕ → ℕ → Bool) ↦ u j) σ :=
          iIndepFun_infinitePi fun _ ↦ measurable_id
        have hdisj : Disjoint ({0} : Set ℕ) (Set.Ioi 0) :=
          Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
            rw [Set.mem_singleton_iff] at hx1; rw [Set.mem_Ioi] at hx2; omega
        have hst := h0.indepFun_set ({0} : Set ℕ) (Set.Ioi 0) hdisj fun _ ↦ measurable_pi_apply _
        have h1 : (fun u : ℕ → ℕ → Bool ↦ ssrwExitTime i (u 0)) =
            (fun f : ({0} : Set ℕ) → ℕ → Bool ↦ ssrwExitTime i (f ⟨0, rfl⟩)) ∘
              (fun u (x : ({0} : Set ℕ)) ↦ u x.1) := rfl
        have h2 : (fun u : ℕ → ℕ → Bool ↦ rep y (fun j ↦ u (j + 1))) =
            (fun f : Set.Ioi (0 : ℕ) → ℕ → Bool ↦ rep y (fun j ↦ f ⟨j + 1, by simp⟩)) ∘
              (fun u (x : Set.Ioi (0 : ℕ)) ↦ u x.1) := rfl
        rw [h1, h2]
        exact hst.comp
          ((measurable_ssrwExitTime i).comp (measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ))))
          ((hrep_meas y).comp
            (measurable_pi_iff.mpr fun j ↦
              measurable_pi_apply (⟨j + 1, by simp⟩ : Set.Ioi (0 : ℕ))))
      have hmp_tail : MeasurePreserving (fun u : ℕ → ℕ → Bool ↦ fun j ↦ u (j + 1)) σ σ :=
        ⟨measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1),
          Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective⟩
      have hmp_head : MeasurePreserving (fun u : ℕ → ℕ → Bool ↦ u 0) σ ssrwMeasure :=
        measurePreserving_eval_infinitePi _ 0
      have h_inner : ∀ y s,
          σ ({u : ℕ → ℕ → Bool | ssrwExitTime i (u 0) = s} ∩
              {u | rep y (fun j ↦ u (j + 1)) = t + 1 - s}) =
            ssrwMeasure {b | ssrwExitTime i b = s} * σ {u | rep y u = t + 1 - s} := by
        intro y s
        have hm := (hind_0 y).measure_inter_preimage_eq_mul {s} {t + 1 - s}
          (measurableSet_singleton s) (measurableSet_singleton (t + 1 - s))
        change σ ({u : ℕ → ℕ → Bool | ssrwExitTime i (u 0) = s} ∩
            {u | rep y (fun j ↦ u (j + 1)) = t + 1 - s}) =
          σ {u | ssrwExitTime i (u 0) = s} * σ {u | rep y (fun j ↦ u (j + 1)) = t + 1 - s} at hm
        rw [hm]
        congr 1
        · exact hmp_head.measure_preimage
            ((measurable_ssrwExitTime i) (measurableSet_singleton s)).nullMeasurableSet
        · exact hmp_tail.measure_preimage
            ((hrep_meas y) (measurableSet_singleton (t + 1 - s))).nullMeasurableSet
      have hpos_c : 0 ≤ c / (1 + c) := div_nonneg (by linarith) (by linarith)
      have hp_geom_succ : ∀ y : ℕ, μg {y + 1} = ENNReal.ofReal (c / (1 + c)) * μg {y} := by
        intro y
        simp only [μg, geometricMeasure_singleton hp_ne, pow_succ', mul_assoc]
        rw [h1p, ENNReal.ofReal_mul hpos_c]
      have h_union_s : ∀ y : ℕ,
          σ (⋃ s ∈ Finset.range (t + 1),
              {u : ℕ → ℕ → Bool | ssrwExitTime i (u 0) = s} ∩
              {u | rep y (fun j ↦ u (j + 1)) = t + 1 - s}) =
            ∑ s ∈ Finset.range (t + 1),
              ssrwMeasure {b | ssrwExitTime i b = s} * σ {u | rep y u = t + 1 - s} := by
        intro y
        rw [measure_biUnion_finset]
        · exact Finset.sum_congr rfl fun s _ ↦ h_inner y s
        · intro s₁ _ s₂ _ hs
          refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hs ?_
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hu₁ hu₂
          rw [← hu₁.1, ← hu₂.1]
        · intro s _
          exact (((measurable_ssrwExitTime i).comp (measurable_pi_apply 0))
              (measurableSet_singleton s)).inter
            ((hrep_meas y).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
              (measurableSet_singleton (t + 1 - s)))
      have h_sum_y : ∀ m : ℕ,
          ∑' y : ℕ, μg {y} * σ {u | rep y u = m} =
            (orrwExcursionMeasure c) {ξ | excursionRep i ξ = m} := by
        intro m
        let Sm : Set (ℕ × (ℕ → ℕ → Bool)) := {q | rep q.1 q.2 = m}
        have hSm_eq : Sm = ⋃ y : ℕ, ({y} : Set ℕ) ×ˢ {u | rep y u = m} := by
          ext q; simp [Sm, Set.mem_iUnion]
        have hdisj_m : Pairwise (Function.onFun Disjoint fun y : ℕ ↦
            ({y} : Set ℕ) ×ˢ {u | rep y u = m}) := by
          intro y₁ y₂ hy
          refine Set.disjoint_left.mpr fun q hq₁ hq₂ ↦ hy ?_
          simp only [Set.mem_prod, Set.mem_singleton_iff] at hq₁ hq₂
          rw [← hq₁.1, ← hq₂.1]
        have hpre_m : {ξ | excursionRep i ξ = m} = (fun ξ ↦ ξ i) ⁻¹' Sm := rfl
        have hSm_meas : MeasurableSet Sm := by
          rw [hSm_eq]
          exact MeasurableSet.iUnion fun y ↦
            (measurableSet_singleton y).prod (hrep_meas y (measurableSet_singleton m))
        rw [hpre_m, hmp_i.measure_preimage hSm_meas.nullMeasurableSet]
        symm
        change (μg.prod σ) Sm = _
        rw [hSm_eq, measure_iUnion hdisj_m fun y ↦
          (measurableSet_singleton y).prod (hrep_meas y (measurableSet_singleton m))]
        refine tsum_congr fun y ↦ ?_
        rw [Measure.prod_prod]
      have h_enn : (orrwExcursionMeasure c) {ξ | excursionRep i ξ = t + 2} =
          ENNReal.ofReal (c / (1 + c)) *
            ∑ s ∈ Finset.range (t + 1),
              ssrwMeasure {b | ssrwExitTime i b = s} *
                (orrwExcursionMeasure c) {ξ | excursionRep i ξ = t + 1 - s} := by
        rw [hpre_i, hmp_i.measure_preimage hS_meas.nullMeasurableSet]
        change (μg.prod σ) S = _
        rw [hS_decomp, measure_iUnion hdisj_y hmeas_y]
        have hterm : ∀ y : ℕ,
            (μg.prod σ) (({y + 1} : Set ℕ) ×ˢ
              (⋃ s ∈ Finset.range (t + 1),
                {u : ℕ → ℕ → Bool | ssrwExitTime i (u 0) = s} ∩
                {u | rep y (fun j ↦ u (j + 1)) = t + 1 - s})) =
            ∑ s ∈ Finset.range (t + 1),
              ENNReal.ofReal (c / (1 + c)) * ssrwMeasure {b | ssrwExitTime i b = s} *
                (μg {y} * σ {u | rep y u = t + 1 - s}) := fun y ↦ by
          rw [Measure.prod_prod, hp_geom_succ y, h_union_s y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
        simp_rw [hterm]
        rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ENNReal.tsum_mul_left, h_sum_y (t + 1 - s), mul_assoc]
      rw [Measure.real, h_enn, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos_c,
        ENNReal.toReal_sum
          (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
        ih (t + 1 - s) (by rw [Finset.mem_range] at hs; omega)]

end Recurrence

end Papers.arxiv_2610_36790
