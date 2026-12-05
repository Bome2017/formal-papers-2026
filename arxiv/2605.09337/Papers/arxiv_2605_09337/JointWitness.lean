module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09337.AsymptoticConvergence
public import Papers.arxiv_2605_09337.ConvergenceRates

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases

/-!
# Joint Multi-Worker Adversarial Non-Vacuity Witness for FAR-SIGN

This module constructs an explicit, non-degenerate infinite-horizon probability space
`JointWitnessSpace := ℕ → Fin 4` carrying alternating oracle-noise bits (even coordinates `2 * n`)
and independent uniform 4-worker arrivals (odd coordinates `2 * n + 1`), verifying that all six
headline convergence results of `arXiv:2605.09337v1` hold simultaneously on a single multi-worker
adversarial execution with `d = 2`, `N = 4`, `m = 1`, `A = fourWorkerScalarDict`, nonempty
adversary `A_adv = {0}`, nonzero causal staleness `min 1 n`, nonzero Rademacher oracle noise
(`σ = 1`, `K = 1`), nonzero adversarial payload `Y_adv = ![1]`, and nonzero initialization
`x₀ = ![1, -2]`.

## Main declarations

* `Papers.arxiv_2605_09337.JointWitnessSpace`, `Papers.arxiv_2605_09337.fin4CoinMeasure`,
  `Papers.arxiv_2605_09337.jointWitnessMeasure`, `Papers.arxiv_2605_09337.jointFiltrationF`,
  `Papers.arxiv_2605_09337.jointFiltrationG`.
* `Papers.arxiv_2605_09337.joint_adversarial_nonvacuity_witness`: simultaneously satisfies every
  standing and local assumption and establishes all three variants of **Theorem 2.3**,
  **Theorem 2.5**, **Theorem 2.7 (1)**, and **Theorem 2.7 (2)** (under the shared `[theorem]`
  counter in `neurips_2026.tex:63-69`), explicitly witnessing the nonzero initial condition
  `x₀ = ![1, -2]` and `FAR-SIGN` recursion (`farSignStepX` / `farSignStepY`) for all six
  trajectories.
-/

public section

namespace Papers.arxiv_2605_09337

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

/-! ### 1. Probability Space, Measure, and Nested Filtrations -/

/-- Infinite product sample space `ℕ → Fin 4` carrying alternating two-bit oracle noise
(even coordinates `2 * n`) and uniform 4-worker arrival indices (odd coordinates `2 * n + 1`). -/
abbrev JointWitnessSpace := ℕ → Fin 4

/-- Uniform probability measure on `Fin 4`. -/
noncomputable def fin4CoinMeasure : Measure (Fin 4) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

/-- `fin4CoinMeasure` is a probability measure on `Fin 4`. -/
scoped instance instIsProbabilityMeasureFin4CoinMeasure : IsProbabilityMeasure fin4CoinMeasure where
  measure_univ := by
    change ((4 : ℝ≥0∞)⁻¹ • Measure.count) (Set.univ : Set (Fin 4)) = 1
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Product probability measure of independent uniform `Fin 4` coordinates on
`JointWitnessSpace`. -/
noncomputable def jointWitnessMeasure : Measure JointWitnessSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ fin4CoinMeasure)

/-- `jointWitnessMeasure` is a probability measure on `JointWitnessSpace`. -/
scoped instance instIsProbabilityMeasureJointWitnessMeasure :
    IsProbabilityMeasure jointWitnessMeasure := by
  dsimp only [jointWitnessMeasure]; infer_instance

/-- Step filtration `ℱ_n = σ(ω 0, …, ω (2n - 1))` on `JointWitnessSpace`. -/
noncomputable def jointFiltrationF :
    Filtration ℕ (inferInstance : MeasurableSpace JointWitnessSpace) where
  seq n := ⨆ k ∈ Set.Iio (2 * n),
    MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance
  mono' _ _ hij := biSup_mono fun _ hk ↦ Nat.lt_of_lt_of_le hk (by omega)
  le' _ := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

/-- Intermediate oracle filtration `𝒢_n = σ(ω 0, …, ω (2n))` satisfying `ℱ_n ≤ 𝒢_n ≤ ℱ_{n+1}`. -/
noncomputable def jointFiltrationG :
    Filtration ℕ (inferInstance : MeasurableSpace JointWitnessSpace) where
  seq n := ⨆ k ∈ Set.Iio (2 * n + 1),
    MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance
  mono' _ _ hij := biSup_mono fun _ hk ↦ Nat.lt_of_lt_of_le hk (by omega)
  le' _ := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

private theorem jointFiltrationF_le_G (n : ℕ) : jointFiltrationF n ≤ jointFiltrationG n :=
  biSup_mono fun _ hk ↦ Nat.lt_succ_of_lt hk

private theorem jointFiltrationG_le_F_succ (n : ℕ) :
    jointFiltrationG n ≤ jointFiltrationF (n + 1) :=
  biSup_mono fun _ hk ↦ by rw [Set.mem_Iio] at hk ⊢; omega

private theorem measurable_eval_odd_F_succ (n : ℕ) :
    Measurable[jointFiltrationF (n + 1)] (fun ω : JointWitnessSpace ↦ ω (2 * n + 1)) :=
  (comap_measurable (m := (inferInstance : MeasurableSpace (Fin 4)))
    (fun ω : JointWitnessSpace ↦ ω (2 * n + 1))).mono
    (le_iSup₂ (f := fun k _ ↦
      MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance) (2 * n + 1)
      (Set.mem_Iio.mpr (by omega))) le_rfl

private theorem measurable_eval_even_G (n : ℕ) :
    Measurable[jointFiltrationG n] (fun ω : JointWitnessSpace ↦ ω (2 * n)) :=
  (comap_measurable (m := (inferInstance : MeasurableSpace (Fin 4)))
    (fun ω : JointWitnessSpace ↦ ω (2 * n))).mono
    (le_iSup₂ (f := fun k _ ↦
      MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance) (2 * n)
      (Set.mem_Iio.mpr (by omega))) le_rfl

private theorem stronglyMeasurable_comp_even (g : Fin 4 → ℝ) (n : ℕ) :
    StronglyMeasurable (fun ω : JointWitnessSpace ↦ g (ω (2 * n))) :=
  ((measurable_of_countable g).comp (measurable_pi_apply (2 * n))).stronglyMeasurable

private theorem integral_fin4CoinMeasure (g : Fin 4 → ℝ) :
    ∫ u : Fin 4, g u ∂fin4CoinMeasure = (4 : ℝ)⁻¹ * (g 0 + g 1 + g 2 + g 3) := by
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ u : Fin 4, fin4CoinMeasure.real {u} = (4 : ℝ)⁻¹ := fun u ↦ by
    simp [Measure.real, fin4CoinMeasure, smul_apply]
  simp_rw [hreal, smul_eq_mul, Fin.sum_univ_four]; ring

private theorem jointWitnessMeasure_hasUniformArrival :
    HasUniformArrival jointWitnessMeasure jointFiltrationG
      (fun n ω ↦ ω (2 * n + 1)) (fun _ _ ↦ (0 : Fin 1)) where
  m_pos := one_pos
  N_pos := by decide
  stronglyMeasurable_indicator n w j := by
    have hm_n : Measurable[jointFiltrationG (n + 1)]
        (fun ω : JointWitnessSpace ↦ ω (2 * n + 1)) :=
      (measurable_eval_odd_F_succ n).mono (jointFiltrationF_le_G (n + 1)) le_rfl
    have hj : (0 : Fin 1) = j := Subsingleton.elim 0 j
    have hset : MeasurableSet[jointFiltrationG (n + 1)]
        {ω : JointWitnessSpace | ω (2 * n + 1) = w ∧ (0 : Fin 1) = j} := by
      have heq : {ω : JointWitnessSpace | ω (2 * n + 1) = w ∧ (0 : Fin 1) = j} =
          (fun ω : JointWitnessSpace ↦ ω (2 * n + 1)) ⁻¹' {w} := by ext ω; simp [hj]
      rw [heq]; exact hm_n (measurableSet_singleton w)
    exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
  condExp_indicator n w j := by
    have hindep_all : ProbabilityTheory.iIndep
        (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance)
        jointWitnessMeasure :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ fin4CoinMeasure)
        (X := fun _ (x : Fin 4) ↦ x) (fun _ ↦ measurable_id)
    have hdisj : Disjoint ({2 * n + 1} : Set ℕ) (Set.Iio (2 * n + 1)) :=
      Set.disjoint_singleton_left.mpr (by simp)
    have hindep_sup : ProbabilityTheory.Indep
        (⨆ k ∈ ({2 * n + 1} : Set ℕ),
          MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance)
        (jointFiltrationG n) jointWitnessMeasure :=
      ProbabilityTheory.indep_iSup_of_disjoint
        (fun k ↦ (measurable_pi_apply k).comap_le) hindep_all hdisj
    have hindep_n : ProbabilityTheory.Indep
        (MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω (2 * n + 1)) inferInstance)
        (jointFiltrationG n) jointWitnessMeasure := by
      have hsup : (⨆ k ∈ ({2 * n + 1} : Set ℕ),
          MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance) =
          MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω (2 * n + 1)) inferInstance :=
        le_antisymm (iSup₂_le fun k hk ↦ by rw [Set.mem_singleton_iff.mp hk])
          (le_iSup₂ (f := fun k _ ↦
            MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance)
            (2 * n + 1) (Set.mem_singleton _))
      rwa [hsup] at hindep_sup
    have hf_meas : StronglyMeasurable[MeasurableSpace.comap
        (fun ω : JointWitnessSpace ↦ ω (2 * n + 1)) inferInstance]
        (fun ω : JointWitnessSpace ↦
          if ω (2 * n + 1) = w ∧ (0 : Fin 1) = j then (1 : ℝ) else 0) := by
      have hm := comap_measurable (m := (inferInstance : MeasurableSpace (Fin 4)))
        (fun ω : JointWitnessSpace ↦ ω (2 * n + 1))
      have hj : (0 : Fin 1) = j := Subsingleton.elim 0 j
      have hset : MeasurableSet[MeasurableSpace.comap
          (fun ω : JointWitnessSpace ↦ ω (2 * n + 1)) inferInstance]
          {ω : JointWitnessSpace | ω (2 * n + 1) = w ∧ (0 : Fin 1) = j} := by
        have heq : {ω : JointWitnessSpace | ω (2 * n + 1) = w ∧ (0 : Fin 1) = j} =
            (fun ω : JointWitnessSpace ↦ ω (2 * n + 1)) ⁻¹' {w} := by ext ω; simp [hj]
        rw [heq]; exact hm (measurableSet_singleton w)
      exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
    have hce := MeasureTheory.condExp_indep_eq ((measurable_pi_apply (2 * n + 1)).comap_le)
      (jointFiltrationG.le n) hf_meas hindep_n
    have hint_eq : ∫ ω, (if ω (2 * n + 1) = w ∧ (0 : Fin 1) = j then (1 : ℝ) else 0)
        ∂jointWitnessMeasure = ((1 : ℝ) * (4 : ℝ))⁻¹ := by
      let g : Fin 4 → ℝ := fun u ↦ if u = w ∧ (0 : Fin 1) = j then (1 : ℝ) else 0
      have hmap : jointWitnessMeasure.map (fun ω : JointWitnessSpace ↦ ω (2 * n + 1)) =
          fin4CoinMeasure :=
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ fin4CoinMeasure) (2 * n + 1)
      have hg_sm : StronglyMeasurable g := StronglyMeasurable.of_discrete
      have h1 : ∫ ω, g (ω (2 * n + 1)) ∂jointWitnessMeasure =
          ∫ u, g u ∂fin4CoinMeasure := by
        rw [← hmap]
        exact (integral_map (measurable_pi_apply (2 * n + 1)).aemeasurable
          hg_sm.aestronglyMeasurable).symm
      change ∫ ω, g (ω (2 * n + 1)) ∂jointWitnessMeasure = ((1 : ℝ) * (4 : ℝ))⁻¹
      rw [h1, integral_fin4CoinMeasure]
      fin_cases w <;> fin_cases j <;> norm_num [g]
    filter_upwards [hce] with ω hω
    simpa [hint_eq] using hω

/-! ### 2. Independent Rademacher Bits, Causal Delays, and Recursive Execution -/

private def rademacherA (u : Fin 4) : ℝ := if u.val < 2 then 1 else -1

private def rademacherB (u : Fin 4) : ℝ := if u.val % 2 = 0 then 1 else -1

private theorem rademacherA_sq (u : Fin 4) : rademacherA u ^ 2 = 1 := by
  fin_cases u <;> norm_num [rademacherA]

private theorem rademacherB_sq (u : Fin 4) : rademacherB u ^ 2 = 1 := by
  fin_cases u <;> norm_num [rademacherB]

private theorem abs_rademacherA (u : Fin 4) : |rademacherA u| = 1 := by
  fin_cases u <;> norm_num [rademacherA]

private theorem abs_rademacherB (u : Fin 4) : |rademacherB u| = 1 := by
  fin_cases u <;> norm_num [rademacherB]

private theorem rademacherA_sum :
    rademacherA 0 + rademacherA 1 + rademacherA 2 + rademacherA 3 = 0 := by
  norm_num [rademacherA]

private theorem rademacherB_sum :
    rademacherB 0 + rademacherB 1 + rademacherB 2 + rademacherB 3 = 0 := by
  norm_num [rademacherB]

private theorem rademacher_condExp_zero {g : Fin 4 → ℝ} (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    (n : ℕ) :
    jointWitnessMeasure[fun ω ↦ g (ω (2 * n)) | jointFiltrationF n] =ᵐ[jointWitnessMeasure] 0 := by
  have hindep_all : ProbabilityTheory.iIndep
      (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance)
      jointWitnessMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ fin4CoinMeasure)
      (X := fun _ (x : Fin 4) ↦ x) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({2 * n} : Set ℕ) (Set.Iio (2 * n)) :=
    Set.disjoint_singleton_left.mpr (by simp)
  have hindep_sup : ProbabilityTheory.Indep
      (⨆ k ∈ ({2 * n} : Set ℕ),
        MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance)
      (jointFiltrationF n) jointWitnessMeasure :=
    ProbabilityTheory.indep_iSup_of_disjoint
      (fun k ↦ (measurable_pi_apply k).comap_le) hindep_all hdisj
  have hindep_n : ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω (2 * n)) inferInstance)
      (jointFiltrationF n) jointWitnessMeasure := by
    have hsup : (⨆ k ∈ ({2 * n} : Set ℕ),
        MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance) =
        MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω (2 * n)) inferInstance :=
      le_antisymm (iSup₂_le fun k hk ↦ by rw [Set.mem_singleton_iff.mp hk])
        (le_iSup₂ (f := fun k _ ↦
          MeasurableSpace.comap (fun ω : JointWitnessSpace ↦ ω k) inferInstance)
          (2 * n) (Set.mem_singleton _))
    rwa [hsup] at hindep_sup
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap
      (fun ω : JointWitnessSpace ↦ ω (2 * n)) inferInstance]
      (fun ω : JointWitnessSpace ↦ g (ω (2 * n))) :=
    ((measurable_of_countable g).comp (comap_measurable
      (m := (inferInstance : MeasurableSpace (Fin 4)))
      (fun ω : JointWitnessSpace ↦ ω (2 * n)))).stronglyMeasurable
  have hce := MeasureTheory.condExp_indep_eq ((measurable_pi_apply (2 * n)).comap_le)
    (jointFiltrationF.le n) hg_meas hindep_n
  have hint : ∫ ω, g (ω (2 * n)) ∂jointWitnessMeasure = 0 := by
    have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ fin4CoinMeasure) (2 * n)
    have hg_sm : StronglyMeasurable g := StronglyMeasurable.of_discrete
    have h1 : ∫ ω, g (ω (2 * n)) ∂jointWitnessMeasure = ∫ u, g u ∂fin4CoinMeasure := by
      rw [← hmap]
      exact (integral_map (measurable_pi_apply (2 * n)).aemeasurable
        hg_sm.aestronglyMeasurable).symm
    rw [h1, integral_fin4CoinMeasure, hsum, mul_zero]
  filter_upwards [hce] with ω hω
  rw [hω, hint]; rfl

private theorem rademacher_sq_condExp_le_one (g : Fin 4 → ℝ) (hsq : ∀ u, g u ^ 2 = 1) (n : ℕ) :
    jointWitnessMeasure[fun ω ↦ g (ω (2 * n)) ^ 2 | jointFiltrationF n] ≤ᵐ[jointWitnessMeasure]
      fun _ ↦ (1 : ℝ) := by
  have heq : (fun ω : JointWitnessSpace ↦ g (ω (2 * n)) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext ω; exact hsq (ω (2 * n))
  rw [heq, condExp_const (jointFiltrationF.le n) (1 : ℝ)]

private theorem rademacher_condExp_smul_zero (g : Fin 4 → ℝ)
    (hsum : g 0 + g 1 + g 2 + g 3 = 0) (v : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    jointWitnessMeasure[fun ω ↦ g (ω (2 * n)) • v | jointFiltrationF n] =ᵐ[jointWitnessMeasure]
      0 := by
  let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  have hg_int : Integrable (fun ω : JointWitnessSpace ↦ g (ω (2 * n))) jointWitnessMeasure := by
    let M : ℝ := max (max |g 0| |g 1|) (max |g 2| |g 3|)
    refine Integrable.of_bound (stronglyMeasurable_comp_even g n).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hle : ∀ u : Fin 4, |g u| ≤ M := fun u ↦ by
      fin_cases u <;> dsimp only [M]
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact hle (ω (2 * n))
  have hcomm := (T.comp_condExp_comm hg_int (m := jointFiltrationF n)).symm
  filter_upwards [hcomm, rademacher_condExp_zero hsum n] with ω hc hz
  have h1 : jointWitnessMeasure[fun ω' ↦ T (g (ω' (2 * n))) | jointFiltrationF n] ω =
      T (jointWitnessMeasure[fun ω' ↦ g (ω' (2 * n)) | jointFiltrationF n] ω) := hc
  change jointWitnessMeasure[fun ω' ↦ g (ω' (2 * n)) • v | jointFiltrationF n] ω = 0
  have hz' : jointWitnessMeasure[fun ω' ↦ g (ω' (2 * n)) | jointFiltrationF n] ω = 0 := hz
  rw [show (fun ω' : JointWitnessSpace ↦ g (ω' (2 * n)) • v) =
      fun ω' ↦ T (g (ω' (2 * n))) by rfl, h1, hz', map_zero]

private theorem joint_tau_rate_admissible (a : ℝ) (ha : 0 ≤ a) :
    IsRateAdmissibleStaleness jointWitnessMeasure
      (fun n (_ : JointWitnessSpace) (_ : Fin 4) ↦ min 1 n) (fun _ ↦ 1) a :=
  IsRateAdmissibleStaleness.of_bdd (M := 1) ha measurable_const
    (ae_of_all _ fun _ ↦ le_rfl) (fun _ _ _ ↦ ae_of_all _ fun _ ↦ Nat.min_le_left 1 _)

private theorem stronglyMeasurable_eval_fin4_ite {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Ω → Fin 4} (hl : Measurable[m] l)
    {F : Fin 4 → Ω → E} (hF : ∀ u, StronglyMeasurable[m] (F u)) :
    StronglyMeasurable[m] (fun ω ↦ F (l ω) ω) := by
  have heq : (fun ω ↦ F (l ω) ω) =
      ∑ u : Fin 4, fun ω ↦ (if l ω = u then (1 : ℝ) else 0) • F u ω := by
    ext ω
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (l ω)]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro hu; exact False.elim (hu (Finset.mem_univ _))
  rw [heq]
  refine Finset.stronglyMeasurable_sum Finset.univ fun u _ ↦ ?_
  have hset : MeasurableSet[m] {ω | l ω = u} := hl (measurableSet_singleton u)
  exact ((Measurable.ite hset measurable_const measurable_const).stronglyMeasurable).smul (hF u)

private noncomputable def witnessExecState (α_alg β_alg : ℕ → ℝ)
    (resp : ℕ → JointWitnessSpace → EuclideanSpace ℝ (Fin 2) →
      Fin 4 → EuclideanSpace ℝ (Fin 1)) :
    ℕ → JointWitnessSpace → EuclideanSpace ℝ (Fin 2) × (Fin 4 → EuclideanSpace ℝ (Fin 1))
  | 0, _ => (WithLp.toLp 2 (![1, -2] : Fin 2 → ℝ),
      fun w ↦ WithLp.toLp 2 (![((w : ℕ) : ℝ) + 1] : Fin 1 → ℝ))
  | n + 1, ω =>
      let prev : ℕ → EuclideanSpace ℝ (Fin 2) × (Fin 4 → EuclideanSpace ℝ (Fin 1)) :=
        fun k ↦ if k ≤ n then witnessExecState α_alg β_alg resp k ω else (0, 0)
      (farSignStepX fourWorkerScalarDict {ω (2 * n + 1)} (fun _ ↦ {0}) (α_alg n)
        (prev n).1 (prev n).2,
       farSignStepY {ω (2 * n + 1)} (fun _ ↦ {0}) (β_alg n) (prev n).2
        (resp n ω (prev (n - min 1 n)).1))
termination_by n _ => n

private theorem witnessExecState_zero (α_alg β_alg : ℕ → ℝ)
    (resp : ℕ → JointWitnessSpace → EuclideanSpace ℝ (Fin 2) →
      Fin 4 → EuclideanSpace ℝ (Fin 1))
    (ω : JointWitnessSpace) :
    witnessExecState α_alg β_alg resp 0 ω =
      (WithLp.toLp 2 (![1, -2] : Fin 2 → ℝ),
        fun w : Fin 4 ↦ WithLp.toLp 2 (![((w : ℕ) : ℝ) + 1] : Fin 1 → ℝ)) := by
  rw [witnessExecState]

private theorem witnessExecState_succ (α_alg β_alg : ℕ → ℝ)
    (resp : ℕ → JointWitnessSpace → EuclideanSpace ℝ (Fin 2) →
      Fin 4 → EuclideanSpace ℝ (Fin 1))
    (n : ℕ) (ω : JointWitnessSpace) :
    witnessExecState α_alg β_alg resp (n + 1) ω =
      (farSignStepX fourWorkerScalarDict {ω (2 * n + 1)} (fun _ ↦ {0}) (α_alg n)
         (witnessExecState α_alg β_alg resp n ω).1
         (witnessExecState α_alg β_alg resp n ω).2,
       farSignStepY {ω (2 * n + 1)} (fun _ ↦ {0}) (β_alg n)
         (witnessExecState α_alg β_alg resp n ω).2
         (resp n ω (witnessExecState α_alg β_alg resp (n - min 1 n) ω).1)) := by
  conv_lhs => rw [witnessExecState]
  have hn : n ≤ n := le_rfl
  have hsub : n - min 1 n ≤ n := Nat.sub_le n (min 1 n)
  simp only [hn, hsub, ↓reduceIte]

private theorem farSignStepY_singleton_fin1 (l₀ : Fin 4) (β_n : ℝ)
    (y_n R : Fin 4 → EuclideanSpace ℝ (Fin 1)) (w : Fin 4) :
    farSignStepY {l₀} (fun _ ↦ {0}) β_n y_n R w =
      if w = l₀ then y_n w + β_n • (R w - y_n w) else y_n w := by
  ext j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  simp only [farSignStepY_apply, Finset.mem_singleton, and_true]
  split_ifs <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem measurable_scalarSgn : Measurable ODE.scalarSgn := by
  have heq : ODE.scalarSgn = fun x : ℝ ↦ if 0 < x then 1 else if x < 0 then -1 else 0 :=
    funext ODE.scalarSgn_def
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private theorem witnessExecState_props (α_alg β_alg : ℕ → ℝ)
    (resp : ℕ → JointWitnessSpace → EuclideanSpace ℝ (Fin 2) →
      Fin 4 → EuclideanSpace ℝ (Fin 1))
    (hresp : ∀ n (z : JointWitnessSpace → EuclideanSpace ℝ (Fin 2)),
      StronglyMeasurable[jointFiltrationF n] z →
        ∀ w, StronglyMeasurable[jointFiltrationF (n + 1)] (fun ω ↦ resp n ω (z ω) w)) (n : ℕ) :
    StronglyMeasurable[jointFiltrationF n]
      (fun ω ↦ (witnessExecState α_alg β_alg resp n ω).1) ∧
    (∀ w, StronglyMeasurable[jointFiltrationF n]
      (fun ω ↦ (witnessExecState α_alg β_alg resp n ω).2 w)) ∧
    MemLp (fun ω ↦ (witnessExecState α_alg β_alg resp n ω).1) 2 jointWitnessMeasure := by
  let P : ℕ → Prop := fun k ↦
    StronglyMeasurable[jointFiltrationF k]
      (fun ω ↦ (witnessExecState α_alg β_alg resp k ω).1) ∧
    (∀ w, StronglyMeasurable[jointFiltrationF k]
      (fun ω ↦ (witnessExecState α_alg β_alg resp k ω).2 w)) ∧
    ∃ M : ℝ, ∀ ω, ‖(witnessExecState α_alg β_alg resp k ω).1‖ ≤ M
  have hP : ∀ k, P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        dsimp only [P]
        simp_rw [witnessExecState_zero]
        exact ⟨stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
          ‖WithLp.toLp 2 (![1, -2] : Fin 2 → ℝ)‖, fun _ ↦ le_rfl⟩
      | succ n =>
        have hprev := ih n (Nat.lt_succ_self n)
        have hdel := ih (n - min 1 n) (by omega)
        have hdel_meas : StronglyMeasurable[jointFiltrationF n]
            (fun ω ↦ (witnessExecState α_alg β_alg resp (n - min 1 n) ω).1) :=
          hdel.1.mono (jointFiltrationF.mono (Nat.sub_le n (min 1 n)))
        have hresp_meas : ∀ w, StronglyMeasurable[jointFiltrationF (n + 1)]
            (fun ω ↦ resp n ω (witnessExecState α_alg β_alg resp (n - min 1 n) ω).1 w) :=
          hresp n _ hdel_meas
        have hx_step : (fun ω ↦ (witnessExecState α_alg β_alg resp (n + 1) ω).1) =
            fun ω ↦ farSignStepX fourWorkerScalarDict {ω (2 * n + 1)} (fun _ ↦ {0})
              (α_alg n) (witnessExecState α_alg β_alg resp n ω).1
              (witnessExecState α_alg β_alg resp n ω).2 :=
          funext fun ω ↦ by rw [witnessExecState_succ]
        have hy_step : ∀ w, (fun ω ↦ (witnessExecState α_alg β_alg resp (n + 1) ω).2 w) =
            fun ω ↦ farSignStepY {ω (2 * n + 1)} (fun _ ↦ {0}) (β_alg n)
              (witnessExecState α_alg β_alg resp n ω).2
              (resp n ω (witnessExecState α_alg β_alg resp (n - min 1 n) ω).1) w :=
          fun w ↦ funext fun ω ↦ by rw [witnessExecState_succ]
        have hx_meas : StronglyMeasurable[jointFiltrationF (n + 1)]
            (fun ω ↦ (witnessExecState α_alg β_alg resp (n + 1) ω).1) := by
          rw [hx_step]
          refine stronglyMeasurable_eval_fin4_ite
            (F := fun l₀ ω ↦ farSignStepX fourWorkerScalarDict {l₀} (fun _ ↦ {0}) (α_alg n)
              (witnessExecState α_alg β_alg resp n ω).1
              (witnessExecState α_alg β_alg resp n ω).2)
            (measurable_eval_odd_F_succ n) fun l₀ ↦ ?_
          simp only [farSignStepX_def, Finset.sum_singleton]
          refine (hprev.1.mono (jointFiltrationF.mono (Nat.le_succ n))).add ?_
          have hsc : StronglyMeasurable[jointFiltrationF (n + 1)]
              (fun ω ↦ ODE.scalarSgn
                (-(witnessExecState α_alg β_alg resp n ω).2 l₀ 0)) := by
            have hc : StronglyMeasurable[jointFiltrationF n]
                (fun ω ↦ -(witnessExecState α_alg β_alg resp n ω).2 l₀ 0) :=
              ((EuclideanSpace.proj (0 : Fin 1) :
                EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
                (hprev.2.1 l₀)).neg
            exact (measurable_scalarSgn.comp (hc.mono (jointFiltrationF.mono
              (Nat.le_succ n))).measurable).stronglyMeasurable
          exact (hsc.smul stronglyMeasurable_const).const_smul (α_alg n)
        have hy_meas : ∀ w, StronglyMeasurable[jointFiltrationF (n + 1)]
            (fun ω ↦ (witnessExecState α_alg β_alg resp (n + 1) ω).2 w) := by
          intro w; rw [hy_step w]
          refine stronglyMeasurable_eval_fin4_ite
            (F := fun l₀ ω ↦ farSignStepY {l₀} (fun _ ↦ {0}) (β_alg n)
              (witnessExecState α_alg β_alg resp n ω).2
              (resp n ω (witnessExecState α_alg β_alg resp (n - min 1 n) ω).1) w)
            (measurable_eval_odd_F_succ n) fun l₀ ↦ ?_
          simp_rw [farSignStepY_singleton_fin1]
          by_cases hwl : w = l₀
          · simp only [hwl, ↓reduceIte]
            have hyn := (hprev.2.1 l₀).mono (jointFiltrationF.mono (Nat.le_succ n))
            exact hyn.add (((hresp_meas l₀).sub hyn).const_smul (β_alg n))
          · simp only [hwl, ↓reduceIte]
            exact (hprev.2.1 w).mono (jointFiltrationF.mono (Nat.le_succ n))
        obtain ⟨M, hM⟩ := hprev.2.2
        have hM_succ : ∃ M', ∀ ω,
            ‖(witnessExecState α_alg β_alg resp (n + 1) ω).1‖ ≤ M' := by
          refine ⟨M + |α_alg n| * canonicalDictBound fourWorkerScalarDict, fun ω ↦ ?_⟩
          rw [congr_fun hx_step ω, farSignStepX_def, Finset.sum_singleton, Finset.sum_singleton]
          refine (norm_add_le _ _).trans (add_le_add (hM ω) ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |ODE.scalarSgn (-(witnessExecState α_alg β_alg resp n ω).2
              (ω (2 * n + 1)) 0)| ≤ 1 := ODE.abs_scalarSgn_le_one _
          have h2 : ‖fourWorkerScalarDict (ω (2 * n + 1)) 0‖ ≤
              canonicalDictBound fourWorkerScalarDict :=
            (isDictionaryBound_canonicalDictBound fourWorkerScalarDict).norm_col_le _ _
          have h3 : |ODE.scalarSgn (-(witnessExecState α_alg β_alg resp n ω).2
                (ω (2 * n + 1)) 0)| *
              ‖fourWorkerScalarDict (ω (2 * n + 1)) 0‖ ≤
              canonicalDictBound fourWorkerScalarDict := by
            calc |ODE.scalarSgn _| * ‖fourWorkerScalarDict (ω (2 * n + 1)) 0‖
                ≤ 1 * canonicalDictBound fourWorkerScalarDict :=
                  mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ = canonicalDictBound fourWorkerScalarDict := one_mul _
          exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        exact ⟨hx_meas, hy_meas, hM_succ⟩
  obtain ⟨hx_meas, hy_meas, M, hM⟩ := hP n
  exact ⟨hx_meas, hy_meas,
    MemLp.of_bound (hx_meas.mono (jointFiltrationF.le n)).aestronglyMeasurable M
      (ae_of_all _ hM)⟩

private theorem resp_const_adv_meas (g : Fin 4 → ℝ) (n : ℕ)
    (z : JointWitnessSpace → EuclideanSpace ℝ (Fin 2))
    (hz : StronglyMeasurable[jointFiltrationF n] z) :
    (∀ w, StronglyMeasurable[jointFiltrationF (n + 1)]
      (fun ω ↦ farSignFirstOrderResp fourWorkerScalarDict {(0 : Fin 4)}
        (fun _ ↦ (1 : ℝ) • z ω + g (ω (2 * n)) • EuclideanSpace.single 0 (1 : ℝ))
        (fun _ ↦ WithLp.toLp 2 ![1]) w)) ∧
    (∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (lam_n : ℝ),
      Continuous f →
      ∀ w, StronglyMeasurable[jointFiltrationF (n + 1)]
        (fun ω ↦ farSignZerothOrderResp f fourWorkerScalarDict {(0 : Fin 4)}
          (fun _ ↦ z ω) lam_n (fun _ _ ↦ rademacherA (ω (2 * n)))
          (fun _ _ ↦ g (ω (2 * n))) (fun _ ↦ WithLp.toLp 2 ![1]) w)) := by
  have hz_F1 : StronglyMeasurable[jointFiltrationF (n + 1)] z :=
    hz.mono (jointFiltrationF.mono (Nat.le_succ n))
  have hg_meas : Measurable[jointFiltrationF (n + 1)]
      (fun ω : JointWitnessSpace ↦ g (ω (2 * n))) :=
    (measurable_of_countable g).comp
      ((measurable_eval_even_G n).mono (jointFiltrationG_le_F_succ n) le_rfl)
  have hradA_meas : Measurable[jointFiltrationF (n + 1)]
      (fun ω : JointWitnessSpace ↦ rademacherA (ω (2 * n))) :=
    (measurable_of_countable rademacherA).comp
      ((measurable_eval_even_G n).mono (jointFiltrationG_le_F_succ n) le_rfl)
  refine ⟨fun w ↦ ?_, fun f lam_n hf_cont w ↦ ?_⟩
  · by_cases hw : w ∈ ({(0 : Fin 4)} : Finset (Fin 4))
    · have hconst : (fun ω : JointWitnessSpace ↦ farSignFirstOrderResp fourWorkerScalarDict
          {(0 : Fin 4)} (fun _ ↦ (1 : ℝ) • z ω + g (ω (2 * n)) • EuclideanSpace.single 0 1)
          (fun _ ↦ WithLp.toLp 2 ![1]) w) = fun _ ↦ WithLp.toLp 2 ![1] := by
        ext ω j; simp [farSignFirstOrderResp_of_mem _ _ _ hw]
      rw [hconst]; exact stronglyMeasurable_const
    · have hwc : w ∈ ({(0 : Fin 4)} : Finset (Fin 4))ᶜ := Finset.mem_compl.mpr hw
      have hhon : (fun ω : JointWitnessSpace ↦ farSignFirstOrderResp fourWorkerScalarDict
          {(0 : Fin 4)} (fun _ ↦ (1 : ℝ) • z ω + g (ω (2 * n)) • EuclideanSpace.single 0 1)
          (fun _ ↦ WithLp.toLp 2 ![1]) w) =
          fun ω ↦ dictTransposeCLM fourWorkerScalarDict w
            ((1 : ℝ) • z ω + g (ω (2 * n)) • EuclideanSpace.single 0 1) := by
        ext ω j
        simp only [farSignFirstOrderResp_of_mem_compl _ _ _ hwc, firstOrderResponse_def,
          dictTransposeCLM_apply]
      rw [hhon]
      have harg : StronglyMeasurable[jointFiltrationF (n + 1)]
          (fun ω ↦ (1 : ℝ) • z ω + g (ω (2 * n)) • EuclideanSpace.single 0 (1 : ℝ)) :=
        (hz_F1.const_smul (1 : ℝ)).add (hg_meas.stronglyMeasurable.smul stronglyMeasurable_const)
      exact (dictTransposeCLM fourWorkerScalarDict w).continuous.comp_stronglyMeasurable harg
  · by_cases hw : w ∈ ({(0 : Fin 4)} : Finset (Fin 4))
    · have hconst : (fun ω : JointWitnessSpace ↦ farSignZerothOrderResp f fourWorkerScalarDict
          {(0 : Fin 4)} (fun _ ↦ z ω) lam_n (fun _ _ ↦ rademacherA (ω (2 * n)))
          (fun _ _ ↦ g (ω (2 * n))) (fun _ ↦ WithLp.toLp 2 ![1]) w) =
          fun _ ↦ WithLp.toLp 2 ![1] := by
        ext ω j; simp [farSignZerothOrderResp_of_mem _ _ _ _ _ _ _ hw]
      rw [hconst]; exact stronglyMeasurable_const
    · have hwc : w ∈ ({(0 : Fin 4)} : Finset (Fin 4))ᶜ := Finset.mem_compl.mpr hw
      have hhon : (fun ω : JointWitnessSpace ↦ farSignZerothOrderResp f fourWorkerScalarDict
          {(0 : Fin 4)} (fun _ ↦ z ω) lam_n (fun _ _ ↦ rademacherA (ω (2 * n)))
          (fun _ _ ↦ g (ω (2 * n))) (fun _ ↦ WithLp.toLp 2 ![1]) w) =
          fun ω ↦ zerothOrderResponse f fourWorkerScalarDict (z ω) lam_n
            (fun _ ↦ rademacherA (ω (2 * n))) (fun _ ↦ g (ω (2 * n))) w := by
        ext ω j; simp [farSignZerothOrderResp_of_mem_compl _ _ _ _ _ _ _ hwc]
      rw [hhon]
      have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
          p + lam_n • fourWorkerScalarDict w 0 := continuous_id.add continuous_const
      have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
          p - lam_n • fourWorkerScalarDict w 0 := continuous_id.sub continuous_const
      have hplus : StronglyMeasurable[jointFiltrationF (n + 1)]
          (fun ω ↦ f (z ω + lam_n • fourWorkerScalarDict w 0) + rademacherA (ω (2 * n))) :=
        ((hf_cont.comp hc1).comp_stronglyMeasurable hz_F1).add hradA_meas.stronglyMeasurable
      have hminus : StronglyMeasurable[jointFiltrationF (n + 1)]
          (fun ω ↦ f (z ω - lam_n • fourWorkerScalarDict w 0) + g (ω (2 * n))) :=
        ((hf_cont.comp hc2).comp_stronglyMeasurable hz_F1).add hg_meas.stronglyMeasurable
      have hcoord : StronglyMeasurable[jointFiltrationF (n + 1)]
          (fun ω ↦ (f (z ω + lam_n • fourWorkerScalarDict w 0) + rademacherA (ω (2 * n)) -
            (f (z ω - lam_n • fourWorkerScalarDict w 0) + g (ω (2 * n)))) / (2 * lam_n)) := by
        simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.mul_apply] using
          (hplus.sub hminus).mul_const (2 * lam_n)⁻¹
      have heq_lp : (fun ω ↦ zerothOrderResponse f fourWorkerScalarDict (z ω) lam_n
            (fun _ ↦ rademacherA (ω (2 * n))) (fun _ ↦ g (ω (2 * n))) w) =
          fun ω ↦ ((f (z ω + lam_n • fourWorkerScalarDict w 0) + rademacherA (ω (2 * n)) -
            (f (z ω - lam_n • fourWorkerScalarDict w 0) + g (ω (2 * n)))) / (2 * lam_n)) •
            WithLp.toLp 2 (![1] : Fin 1 → ℝ) := by
        ext ω j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        simp [zerothOrderResponse_apply]
      rw [heq_lp]
      exact hcoord.smul stronglyMeasurable_const

/-! ### 3. Shared Witness Definitions & Per-Theorem Verification -/

private noncomputable def witnessF (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 : ℝ) / 2) * ‖z‖ ^ 2

private noncomputable def witnessGradF (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 : ℝ) • z

private theorem witnessF_isSmoothCoercive :
    IsSmoothCoerciveObjective witnessF witnessGradF 1 :=
  isSmoothCoerciveObjective_quadratic one_pos

private def witnessAdv : Finset (Fin 4) := {0}

private theorem witness_robust :
    SatisfiesDirectionalRobustness fourWorkerScalarDict witnessAdv :=
  satisfiesDirectionalRobustness_fourWorkerScalar (by decide)

private def witnessTauW (n : ℕ) (_ : JointWitnessSpace) (_ : Fin 4) : ℕ := min 1 n

private noncomputable def witnessYAdv (_ : ℕ) (_ : JointWitnessSpace) (_ : Fin 4) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

private def witnessZeta1 (n : ℕ) (ω : JointWitnessSpace) (_ : Fin 4) (_ : Fin 1) : ℝ :=
  rademacherA (ω (2 * n))

private def witnessZeta2 (n : ℕ) (ω : JointWitnessSpace) (_ : Fin 4) (_ : Fin 1) : ℝ :=
  rademacherB (ω (2 * n))

private theorem witnessTauW_adp (w : Fin 4) :
    StronglyAdapted jointFiltrationF (fun n ω ↦ witnessTauW n ω w) :=
  fun _ ↦ stronglyMeasurable_const

private theorem witnessTauW_le (n : ℕ) (ω : JointWitnessSpace) (w : Fin 4) :
    witnessTauW n ω w ≤ n :=
  Nat.min_le_right 1 n

private theorem witnessYAdv_meas (n : ℕ) (w : Fin 4) (_ : w ∈ witnessAdv) :
    StronglyMeasurable[jointFiltrationF (n + 1)] (fun ω ↦ witnessYAdv n ω w) :=
  stronglyMeasurable_const

private theorem witnessZeta1_meas (n : ℕ) (w : Fin 4) (_ : w ∈ witnessAdvᶜ) (j : Fin 1) :
    StronglyMeasurable[jointFiltrationG n] (fun ω ↦ witnessZeta1 n ω w j) :=
  ((measurable_of_countable rademacherA).comp (measurable_eval_even_G n)).stronglyMeasurable

private theorem witnessZeta2_meas (n : ℕ) (w : Fin 4) (_ : w ∈ witnessAdvᶜ) (j : Fin 1) :
    StronglyMeasurable[jointFiltrationG n] (fun ω ↦ witnessZeta2 n ω w j) :=
  ((measurable_of_countable rademacherB).comp (measurable_eval_even_G n)).stronglyMeasurable

private theorem witnessZeta1_L2 (n : ℕ) (w : Fin 4) (_ : w ∈ witnessAdvᶜ) (j : Fin 1) :
    MemLp (fun ω ↦ witnessZeta1 n ω w j) 2 jointWitnessMeasure :=
  MemLp.of_bound (stronglyMeasurable_comp_even rademacherA n).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, witnessZeta1, abs_rademacherA])

private theorem witnessZeta2_L2 (n : ℕ) (w : Fin 4) (_ : w ∈ witnessAdvᶜ) (j : Fin 1) :
    MemLp (fun ω ↦ witnessZeta2 n ω w j) 2 jointWitnessMeasure :=
  MemLp.of_bound (stronglyMeasurable_comp_even rademacherB n).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, witnessZeta2, abs_rademacherB])

private theorem witnessZeta1_mean (n : ℕ) (w : Fin 4) (_ : w ∈ witnessAdvᶜ) (j : Fin 1) :
    jointWitnessMeasure[fun ω ↦ witnessZeta1 n ω w j | jointFiltrationF n] =ᵐ[jointWitnessMeasure]
      0 :=
  rademacher_condExp_zero rademacherA_sum n

private theorem witnessZeta2_mean (n : ℕ) (w : Fin 4) (_ : w ∈ witnessAdvᶜ) (j : Fin 1) :
    jointWitnessMeasure[fun ω ↦ witnessZeta2 n ω w j | jointFiltrationF n] =ᵐ[jointWitnessMeasure]
      0 :=
  rademacher_condExp_zero rademacherB_sum n

private theorem witnessZeta1_var (n : ℕ) (w : Fin 4) (_ : w ∈ witnessAdvᶜ) (j : Fin 1) :
    jointWitnessMeasure[fun ω ↦ (witnessZeta1 n ω w j) ^ 2 | jointFiltrationF n]
      ≤ᵐ[jointWitnessMeasure] fun _ ↦ (1 : ℝ) :=
  rademacher_sq_condExp_le_one rademacherA rademacherA_sq n

private theorem witnessZeta2_var (n : ℕ) (w : Fin 4) (_ : w ∈ witnessAdvᶜ) (j : Fin 1) :
    jointWitnessMeasure[fun ω ↦ (witnessZeta2 n ω w j) ^ 2 | jointFiltrationF n]
      ≤ᵐ[jointWitnessMeasure] fun _ ↦ (1 : ℝ) :=
  rademacher_sq_condExp_le_one rademacherB rademacherB_sq n

private noncomputable def witnessFOState (α_s β_s : ℕ → ℝ) (n : ℕ) (ω : JointWitnessSpace) :
    EuclideanSpace ℝ (Fin 2) × (Fin 4 → EuclideanSpace ℝ (Fin 1)) :=
  witnessExecState α_s β_s
    (fun k ω' z ↦ farSignFirstOrderResp fourWorkerScalarDict witnessAdv
      (fun _ ↦ witnessGradF z + rademacherA (ω' (2 * k)) • EuclideanSpace.single 0 1)
      (witnessYAdv k ω')) n ω

private theorem witnessGradF_eq (z : EuclideanSpace ℝ (Fin 2)) : witnessGradF z = z :=
  one_smul ℝ z

private noncomputable def witnessFOGradEst (α_s β_s : ℕ → ℝ) (n : ℕ) (ω : JointWitnessSpace) :
    Fin 4 → EuclideanSpace ℝ (Fin 2) := fun _ ↦
  witnessGradF ((witnessFOState α_s β_s (n - witnessTauW n ω 0) ω).1) +
    rademacherA (ω (2 * n)) • EuclideanSpace.single 0 1

private noncomputable def witnessZOState (α_s β_s lam_s : ℕ → ℝ) (n : ℕ)
    (ω : JointWitnessSpace) :
    EuclideanSpace ℝ (Fin 2) × (Fin 4 → EuclideanSpace ℝ (Fin 1)) :=
  witnessExecState α_s β_s
    (fun k ω' z ↦ farSignZerothOrderResp witnessF fourWorkerScalarDict witnessAdv (fun _ ↦ z)
      (lam_s k) (witnessZeta1 k ω') (witnessZeta2 k ω') (witnessYAdv k ω')) n ω

private noncomputable def witnessZOCState (α_s β_s lam_s : ℕ → ℝ) (n : ℕ)
    (ω : JointWitnessSpace) :
    EuclideanSpace ℝ (Fin 2) × (Fin 4 → EuclideanSpace ℝ (Fin 1)) :=
  witnessExecState α_s β_s
    (fun k ω' z ↦ farSignZerothOrderResp witnessF fourWorkerScalarDict witnessAdv (fun _ ↦ z)
      (lam_s k) (witnessZeta1 k ω') (witnessZeta1 k ω') (witnessYAdv k ω')) n ω

private theorem witnessFOState_props (α_s β_s : ℕ → ℝ) (n : ℕ) :
    StronglyMeasurable[jointFiltrationF n] (fun ω ↦ (witnessFOState α_s β_s n ω).1) ∧
    (∀ w, StronglyMeasurable[jointFiltrationF n] (fun ω ↦ (witnessFOState α_s β_s n ω).2 w)) ∧
    MemLp (fun ω ↦ (witnessFOState α_s β_s n ω).1) 2 jointWitnessMeasure :=
  witnessExecState_props α_s β_s _ (fun k z hz ↦ (resp_const_adv_meas rademacherA k z hz).1) n

private theorem witnessZOState_props (α_s β_s lam_s : ℕ → ℝ) (n : ℕ) :
    StronglyMeasurable[jointFiltrationF n] (fun ω ↦ (witnessZOState α_s β_s lam_s n ω).1) ∧
    (∀ w, StronglyMeasurable[jointFiltrationF n]
      (fun ω ↦ (witnessZOState α_s β_s lam_s n ω).2 w)) ∧
    MemLp (fun ω ↦ (witnessZOState α_s β_s lam_s n ω).1) 2 jointWitnessMeasure :=
  witnessExecState_props α_s β_s _
    (fun k z hz ↦ (resp_const_adv_meas rademacherB k z hz).2 witnessF (lam_s k)
      witnessF_isSmoothCoercive.continuous_f) n

private theorem witnessZOCState_props (α_s β_s lam_s : ℕ → ℝ) (n : ℕ) :
    StronglyMeasurable[jointFiltrationF n] (fun ω ↦ (witnessZOCState α_s β_s lam_s n ω).1) ∧
    (∀ w, StronglyMeasurable[jointFiltrationF n]
      (fun ω ↦ (witnessZOCState α_s β_s lam_s n ω).2 w)) ∧
    MemLp (fun ω ↦ (witnessZOCState α_s β_s lam_s n ω).1) 2 jointWitnessMeasure :=
  witnessExecState_props α_s β_s _
    (fun k z hz ↦ (resp_const_adv_meas rademacherA k z hz).2 witnessF (lam_s k)
      witnessF_isSmoothCoercive.continuous_f) n

private theorem witnessFO_gradEst_props (α_s β_s : ℕ → ℝ) :
    (∀ w ∈ witnessAdvᶜ,
      MemLp (fun ω ↦ (witnessFOState α_s β_s 0 ω).2 w) 2 jointWitnessMeasure) ∧
    (∀ n, ∀ w ∈ witnessAdvᶜ,
      StronglyMeasurable[jointFiltrationG n] (fun ω ↦ witnessFOGradEst α_s β_s n ω w)) ∧
    (∀ n, ∀ w ∈ witnessAdvᶜ,
      MemLp (fun ω ↦ witnessFOGradEst α_s β_s n ω w) 2 jointWitnessMeasure) ∧
    (∀ n, ∀ w ∈ witnessAdvᶜ,
      jointWitnessMeasure[fun ω ↦ witnessFOGradEst α_s β_s n ω w | jointFiltrationF n]
        =ᵐ[jointWitnessMeasure]
        fun ω ↦ witnessGradF ((witnessFOState α_s β_s (n - witnessTauW n ω w) ω).1)) ∧
    (∀ n, ∀ w ∈ witnessAdvᶜ,
      jointWitnessMeasure[fun ω ↦
          ‖witnessFOGradEst α_s β_s n ω w -
            witnessGradF ((witnessFOState α_s β_s (n - witnessTauW n ω w) ω).1)‖ ^ 2 |
        jointFiltrationF n] ≤ᵐ[jointWitnessMeasure] fun _ ↦ (1 : ℝ) ^ 2) := by
  refine ⟨fun w _ ↦ ?_, fun n _ _ ↦ ?_, fun n w _ ↦ ?_, fun n _ _ ↦ ?_, fun n w _ ↦ ?_⟩
  · have hconst : (fun ω : JointWitnessSpace ↦ (witnessFOState α_s β_s 0 ω).2 w) =
        fun _ ↦ WithLp.toLp 2 (![((w : ℕ) : ℝ) + 1] : Fin 1 → ℝ) :=
      funext fun ω ↦ by dsimp only [witnessFOState]; rw [witnessExecState_zero]
    rw [hconst]; exact memLp_const _
  · have hdel_m : StronglyMeasurable[jointFiltrationG n]
        (fun ω ↦ (witnessFOState α_s β_s (n - min 1 n) ω).1) :=
      ((witnessFOState_props α_s β_s (n - min 1 n)).1.mono
        (jointFiltrationF.mono (Nat.sub_le n _))).mono (jointFiltrationF_le_G n)
    have hr_m : StronglyMeasurable[jointFiltrationG n]
        (fun ω : JointWitnessSpace ↦ rademacherA (ω (2 * n))) :=
      ((measurable_of_countable rademacherA).comp (measurable_eval_even_G n)).stronglyMeasurable
    have hsum : StronglyMeasurable[jointFiltrationG n]
        (fun ω ↦ (witnessFOState α_s β_s (n - min 1 n) ω).1 +
          rademacherA (ω (2 * n)) • EuclideanSpace.single (0 : Fin 2) 1) :=
      hdel_m.add (hr_m.smul stronglyMeasurable_const)
    simpa only [witnessFOGradEst, witnessGradF_eq, witnessTauW] using hsum
  · have hdel_L2 := (witnessFOState_props α_s β_s (n - min 1 n)).2.2
    have hsm : StronglyMeasurable (fun ω : JointWitnessSpace ↦
        rademacherA (ω (2 * n)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
      (stronglyMeasurable_comp_even rademacherA n).smul stronglyMeasurable_const
    have hr_L2 : MemLp (fun ω : JointWitnessSpace ↦
        rademacherA (ω (2 * n)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 2
        jointWitnessMeasure :=
      MemLp.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_rademacherA])
    have heq : (fun ω : JointWitnessSpace ↦ witnessFOGradEst α_s β_s n ω w) =
        (fun ω ↦ (witnessFOState α_s β_s (n - min 1 n) ω).1) +
        fun ω ↦ rademacherA (ω (2 * n)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      funext ω; dsimp only [witnessFOGradEst, witnessTauW]; rw [witnessGradF_eq]; rfl
    rw [heq]; exact hdel_L2.add hr_L2
  · have hxdel_m : StronglyMeasurable[jointFiltrationF n]
        (fun ω ↦ (witnessFOState α_s β_s (n - min 1 n) ω).1) :=
      (witnessFOState_props α_s β_s (n - min 1 n)).1.mono (jointFiltrationF.mono (Nat.sub_le n _))
    have hxdel_int : Integrable (fun ω ↦ (witnessFOState α_s β_s (n - min 1 n) ω).1)
        jointWitnessMeasure :=
      (witnessFOState_props α_s β_s (n - min 1 n)).2.2.integrable one_le_two
    have hsm : StronglyMeasurable (fun ω : JointWitnessSpace ↦
        rademacherA (ω (2 * n)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
      (stronglyMeasurable_comp_even rademacherA n).smul stronglyMeasurable_const
    have hr_int : Integrable (fun ω : JointWitnessSpace ↦
        rademacherA (ω (2 * n)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        jointWitnessMeasure :=
      (MemLp.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
          abs_rademacherA])).integrable one_le_two
    have hce1 := condExp_of_stronglyMeasurable (jointFiltrationF.le n) hxdel_m hxdel_int
    have hce2 := rademacher_condExp_smul_zero rademacherA rademacherA_sum
      (EuclideanSpace.single (0 : Fin 2) 1) n
    simp only [witnessFOGradEst, witnessGradF_eq, witnessTauW]
    filter_upwards [condExp_add hxdel_int hr_int (jointFiltrationF n), hce2] with ω hadd hzero
    have hadd' : jointWitnessMeasure[(fun ω' ↦ (witnessFOState α_s β_s (n - min 1 n) ω').1) +
        fun ω' ↦ rademacherA (ω' (2 * n)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) |
      jointFiltrationF n] ω =
        jointWitnessMeasure[fun ω' ↦ (witnessFOState α_s β_s (n - min 1 n) ω').1 |
          jointFiltrationF n] ω +
        jointWitnessMeasure[fun ω' ↦ rademacherA (ω' (2 * n)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) | jointFiltrationF n] ω := hadd
    change jointWitnessMeasure[(fun ω' ↦ (witnessFOState α_s β_s (n - min 1 n) ω').1) +
        fun ω' ↦ rademacherA (ω' (2 * n)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) |
      jointFiltrationF n] ω = (witnessFOState α_s β_s (n - min 1 n) ω).1
    rw [hadd', hce1, hzero, Pi.zero_apply, add_zero]
  · have hnorm_sq : (fun ω : JointWitnessSpace ↦
        ‖witnessFOGradEst α_s β_s n ω w -
          witnessGradF ((witnessFOState α_s β_s (n - witnessTauW n ω w) ω).1)‖ ^ 2) =
        fun _ ↦ (1 : ℝ) ^ 2 := by
      ext ω
      simp only [witnessFOGradEst, witnessGradF_eq, witnessTauW]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
        sq_abs, rademacherA_sq, one_pow]
    rw [hnorm_sq, condExp_const (jointFiltrationF.le n) ((1 : ℝ) ^ 2)]

private noncomputable def wAlphaRem : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (91 / 100)
private noncomputable def wBetaRem : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (4 / 5)
private noncomputable def wLamRem : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (1 / 4)

private noncomputable def wAlpha1 : ℕ → ℝ :=
  fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-((3 : ℝ) / 4 + 1 / 8))

private noncomputable def wBeta1 : ℕ → ℝ :=
  fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))

private noncomputable def wAlpha2 : ℕ → ℝ :=
  fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-((5 : ℝ) / 6 + 1 / 12))

private noncomputable def wBeta2 : ℕ → ℝ :=
  fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-((2 : ℝ) / 3))

private noncomputable def wLam2 : ℕ → ℝ :=
  fun k ↦ (1 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 6 : ℝ))

private noncomputable def wAlpha3 : ℕ → ℝ :=
  fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-((1 : ℝ) / 2 + 1 / 4))

private noncomputable def wBeta3 : ℕ → ℝ :=
  fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-(1 / 8 : ℝ))

private noncomputable def wLam3 : ℕ → ℝ :=
  fun k ↦ (1 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))

private theorem witness_asym_fo :
    ∀ᵐ ω ∂jointWitnessMeasure,
      Tendsto (fun n ↦ Metric.infDist ((witnessFOState wAlphaRem wBetaRem n ω).1)
        (stationarySet witnessGradF)) atTop (𝓝 0) := by
  have hp := witnessFOState_props wAlphaRem wBetaRem
  have hg := witnessFO_gradEst_props wAlphaRem wBetaRem
  refine (ae_tendsto_infDist_stationarySet_firstOrder witnessF_isSmoothCoercive witness_robust
    jointFiltrationF_le_G jointFiltrationG_le_F_succ
    isZerothOrderStepSizeSchedule_remark_example.toIsStepSizeSchedule
    jointWitnessMeasure_hasUniformArrival measurable_eval_odd_F_succ (fun _ ↦ measurable_const)
    (joint_tau_rate_admissible 0 le_rfl).to_isL2DominatedStaleness
    (x := fun n ω ↦ (witnessFOState wAlphaRem wBetaRem n ω).1)
    (y := fun n ω ↦ (witnessFOState wAlphaRem wBetaRem n ω).2)
    (witnessFOGradEst wAlphaRem wBetaRem) witnessYAdv one_pos
    (hp 0).1 (hp 0).2.1 (hp 0).2.2 hg.1 witnessTauW_adp witnessTauW_le hg.2.1 hg.2.2.1
    hg.2.2.2.1 hg.2.2.2.2 witnessYAdv_meas
    (fun n ω ↦ by simp only [witnessFOState, witnessExecState_succ, wAlphaRem])
    (fun n ω w ↦ by
      dsimp only [witnessFOState]; rw [witnessExecState_succ]
      unfold witnessFOGradEst; dsimp only [witnessFOState, witnessTauW, wBetaRem])).1

private theorem witness_asym_zo :
    ∀ᵐ ω ∂jointWitnessMeasure,
      Tendsto (fun n ↦ Metric.infDist ((witnessZOState wAlphaRem wBetaRem wLamRem n ω).1)
        (stationarySet witnessGradF)) atTop (𝓝 0) := by
  have hp := witnessZOState_props wAlphaRem wBetaRem wLamRem
  have hy0 : ∀ w ∈ witnessAdvᶜ,
      MemLp (fun ω ↦ (witnessZOState wAlphaRem wBetaRem wLamRem 0 ω).2 w) 2 jointWitnessMeasure :=
    fun w _ ↦ by
      have hc : (fun ω : JointWitnessSpace ↦
          (witnessZOState wAlphaRem wBetaRem wLamRem 0 ω).2 w) =
          fun _ ↦ WithLp.toLp 2 (![((w : ℕ) : ℝ) + 1] : Fin 1 → ℝ) :=
        funext fun ω ↦ by dsimp only [witnessZOState]; rw [witnessExecState_zero]
      rw [hc]; exact memLp_const _
  refine (ae_tendsto_infDist_stationarySet_zerothOrder witnessF_isSmoothCoercive witness_robust
    jointFiltrationF_le_G jointFiltrationG_le_F_succ isZerothOrderStepSizeSchedule_remark_example
    jointWitnessMeasure_hasUniformArrival measurable_eval_odd_F_succ (fun _ ↦ measurable_const)
    (joint_tau_rate_admissible 0 le_rfl).to_isL2DominatedStaleness
    (x := fun n ω ↦ (witnessZOState wAlphaRem wBetaRem wLamRem n ω).1)
    (y := fun n ω ↦ (witnessZOState wAlphaRem wBetaRem wLamRem n ω).2)
    witnessZeta1 witnessZeta2 witnessYAdv one_pos (hp 0).1 (hp 0).2.1 (hp 0).2.2 hy0
    witnessTauW_adp witnessTauW_le witnessZeta1_meas witnessZeta2_meas witnessZeta1_L2
    witnessZeta2_L2 witnessZeta1_mean witnessZeta2_mean witnessZeta1_var witnessZeta2_var
    witnessYAdv_meas
    (fun n ω ↦ by simp only [witnessZOState, witnessExecState_succ, wAlphaRem])
    (fun n ω w ↦ by
      simp only [witnessZOState, witnessExecState_succ, wBetaRem, wLamRem])).1

private theorem witness_asym_zoc :
    ∀ᵐ ω ∂jointWitnessMeasure,
      Tendsto (fun n ↦ Metric.infDist ((witnessZOCState wAlphaRem wBetaRem wLamRem n ω).1)
        (stationarySet witnessGradF)) atTop (𝓝 0) := by
  have hp := witnessZOCState_props wAlphaRem wBetaRem wLamRem
  have hy0 : ∀ w ∈ witnessAdvᶜ,
      MemLp (fun ω ↦ (witnessZOCState wAlphaRem wBetaRem wLamRem 0 ω).2 w) 2 jointWitnessMeasure :=
    fun w _ ↦ by
      have hc : (fun ω : JointWitnessSpace ↦
          (witnessZOCState wAlphaRem wBetaRem wLamRem 0 ω).2 w) =
          fun _ ↦ WithLp.toLp 2 (![((w : ℕ) : ℝ) + 1] : Fin 1 → ℝ) :=
        funext fun ω ↦ by dsimp only [witnessZOCState]; rw [witnessExecState_zero]
      rw [hc]; exact memLp_const _
  refine (ae_tendsto_infDist_stationarySet_zerothOrderCoupled witnessF_isSmoothCoercive
    witness_robust jointFiltrationF_le_G jointFiltrationG_le_F_succ
    isZerothOrderStepSizeSchedule_remark_example jointWitnessMeasure_hasUniformArrival
    measurable_eval_odd_F_succ (fun _ ↦ measurable_const)
    (joint_tau_rate_admissible 0 le_rfl).to_isL2DominatedStaleness
    (x := fun n ω ↦ (witnessZOCState wAlphaRem wBetaRem wLamRem n ω).1)
    (y := fun n ω ↦ (witnessZOCState wAlphaRem wBetaRem wLamRem n ω).2)
    witnessZeta1 witnessYAdv one_pos (hp 0).1 (hp 0).2.1 (hp 0).2.2 hy0 witnessTauW_adp
    witnessTauW_le witnessZeta1_meas witnessZeta1_L2 witnessZeta1_mean witnessZeta1_var
    witnessYAdv_meas
    (fun n ω ↦ by simp only [witnessZOCState, witnessExecState_succ, wAlphaRem])
    (fun n ω w ↦ by
      simp only [witnessZOCState, witnessExecState_succ, wBetaRem, wLamRem])).1

private theorem witness_rate_fo :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n,
        wAlpha1 k * ∫ ω, l1Norm (witnessGradF ((witnessFOState wAlpha1 wBeta1 k ω).1))
          ∂jointWitnessMeasure) / stepPartialSum wAlpha1 n ≤
        C * (1 : ℝ) ^ (3 / 2 : ℝ) * (4 : ℝ) * ((n : ℝ) + 1) ^ (-1 / 4 + (1 / 8 : ℝ)) := by
  have hp := witnessFOState_props wAlpha1 wBeta1
  have hg := witnessFO_gradEst_props wAlpha1 wBeta1
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    firstOrder_ergodic_convergence_rate witnessF_isSmoothCoercive
      (isDictionaryBound_canonicalDictBound fourWorkerScalarDict) witness_robust
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4)
      jointFiltrationF_le_G jointFiltrationG_le_F_succ wAlpha1 wBeta1
      (fun _ ↦ by simp only [wAlpha1, Nat.cast_one, Nat.cast_ofNat])
      (fun _ ↦ by simp only [wBeta1, Nat.cast_one, Nat.cast_ofNat])
      (fun n ω ↦ ω (2 * n + 1)) (fun _ _ ↦ 0)
      jointWitnessMeasure_hasUniformArrival measurable_eval_odd_F_succ (fun _ ↦ measurable_const)
      (fun n ω ↦ (witnessFOState wAlpha1 wBeta1 n ω).1)
      (fun n ω ↦ (witnessFOState wAlpha1 wBeta1 n ω).2) witnessTauW
      (witnessFOGradEst wAlpha1 wBeta1) witnessYAdv one_pos
      (hp 0).1 (hp 0).2.1 (hp 0).2.2 hg.1 witnessTauW_adp witnessTauW_le
      (joint_tau_rate_admissible 0 le_rfl).to_isL2DominatedStaleness
      hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
      witnessYAdv_meas
      (fun n ω ↦ by simp only [witnessFOState, witnessExecState_succ])
      (fun n ω w ↦ by
        dsimp only [witnessFOState]; rw [witnessExecState_succ]
        unfold witnessFOGradEst; dsimp only [witnessFOState, witnessTauW])

private theorem witness_rate_zo :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n,
        wAlpha2 k * ∫ ω, l1Norm (witnessGradF ((witnessZOState wAlpha2 wBeta2 wLam2 k ω).1))
          ∂jointWitnessMeasure) / stepPartialSum wAlpha2 n ≤
        C * (1 : ℝ) ^ (3 / 2 : ℝ) * (4 : ℝ) * ((n : ℝ) + 1) ^ (-1 / 6 + (1 / 12 : ℝ)) := by
  have hp := witnessZOState_props wAlpha2 wBeta2 wLam2
  have hy0 : ∀ w ∈ witnessAdvᶜ,
      MemLp (fun ω ↦ (witnessZOState wAlpha2 wBeta2 wLam2 0 ω).2 w) 2 jointWitnessMeasure :=
    fun w _ ↦ by
      have hc : (fun ω : JointWitnessSpace ↦
          (witnessZOState wAlpha2 wBeta2 wLam2 0 ω).2 w) =
          fun _ ↦ WithLp.toLp 2 (![((w : ℕ) : ℝ) + 1] : Fin 1 → ℝ) :=
        funext fun ω ↦ by dsimp only [witnessZOState]; rw [witnessExecState_zero]
      rw [hc]; exact memLp_const _
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    zerothOrder_decoupled_ergodic_convergence_rate witnessF_isSmoothCoercive
      (isDictionaryBound_canonicalDictBound fourWorkerScalarDict) witness_robust
      (by norm_num : (0 : ℝ) < 1 / 12) (by norm_num : (1 / 12 : ℝ) < 1 / 6) one_pos
      jointFiltrationF_le_G jointFiltrationG_le_F_succ wAlpha2 wBeta2 wLam2
      (fun _ ↦ by simp only [wAlpha2, Nat.cast_one, Nat.cast_ofNat])
      (fun _ ↦ by simp only [wBeta2, Nat.cast_one, Nat.cast_ofNat])
      (fun _ ↦ by simp only [wLam2])
      (fun n ω ↦ ω (2 * n + 1)) (fun _ _ ↦ 0)
      jointWitnessMeasure_hasUniformArrival measurable_eval_odd_F_succ (fun _ ↦ measurable_const)
      (fun n ω ↦ (witnessZOState wAlpha2 wBeta2 wLam2 n ω).1)
      (fun n ω ↦ (witnessZOState wAlpha2 wBeta2 wLam2 n ω).2) witnessTauW
      witnessZeta1 witnessZeta2 witnessYAdv one_pos
      (hp 0).1 (hp 0).2.1 (hp 0).2.2 hy0 witnessTauW_adp witnessTauW_le
      (joint_tau_rate_admissible 0 le_rfl).to_isL2DominatedStaleness
      witnessZeta1_meas witnessZeta2_meas
      witnessZeta1_L2 witnessZeta2_L2 witnessZeta1_mean witnessZeta2_mean witnessZeta1_var
      witnessZeta2_var witnessYAdv_meas
      (fun n ω ↦ by simp only [witnessZOState, witnessExecState_succ])
      (fun n ω w ↦ by
        dsimp only [witnessZOState]; rw [witnessExecState_succ]; dsimp only [witnessTauW])

private theorem witness_rate_zoc :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n,
        wAlpha3 k * ∫ ω, l1Norm (witnessGradF ((witnessZOCState wAlpha3 wBeta3 wLam3 k ω).1))
          ∂jointWitnessMeasure) / stepPartialSum wAlpha3 n ≤
        C * (1 : ℝ) ^ (3 / 2 : ℝ) * (4 : ℝ) * ((n : ℝ) + 1) ^ (-1 / 2 + (1 / 4 : ℝ)) := by
  have hp := witnessZOCState_props wAlpha3 wBeta3 wLam3
  have hy0 : ∀ w ∈ witnessAdvᶜ,
      MemLp (fun ω ↦ (witnessZOCState wAlpha3 wBeta3 wLam3 0 ω).2 w) 2 jointWitnessMeasure :=
    fun w _ ↦ by
      have hc : (fun ω : JointWitnessSpace ↦
          (witnessZOCState wAlpha3 wBeta3 wLam3 0 ω).2 w) =
          fun _ ↦ WithLp.toLp 2 (![((w : ℕ) : ℝ) + 1] : Fin 1 → ℝ) :=
        funext fun ω ↦ by dsimp only [witnessZOCState]; rw [witnessExecState_zero]
      rw [hc]; exact memLp_const _
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    zerothOrder_coupled_ergodic_convergence_rate witnessF_isSmoothCoercive
      (isDictionaryBound_canonicalDictBound fourWorkerScalarDict) witness_robust
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) one_pos
      jointFiltrationF_le_G jointFiltrationG_le_F_succ wAlpha3 wBeta3 wLam3
      (fun _ ↦ by simp only [wAlpha3, Nat.cast_one, Nat.cast_ofNat])
      (fun _ ↦ by simp only [wBeta3, Nat.cast_one, Nat.cast_ofNat])
      (fun _ ↦ by simp only [wLam3])
      (fun n ω ↦ ω (2 * n + 1)) (fun _ _ ↦ 0)
      jointWitnessMeasure_hasUniformArrival measurable_eval_odd_F_succ (fun _ ↦ measurable_const)
      (fun n ω ↦ (witnessZOCState wAlpha3 wBeta3 wLam3 n ω).1)
      (fun n ω ↦ (witnessZOCState wAlpha3 wBeta3 wLam3 n ω).2) witnessTauW
      witnessZeta1 witnessYAdv one_pos
      (hp 0).1 (hp 0).2.1 (hp 0).2.2 hy0 witnessTauW_adp witnessTauW_le
      (joint_tau_rate_admissible 0 le_rfl).to_isL2DominatedStaleness
      witnessZeta1_meas witnessZeta1_L2
      witnessZeta1_mean witnessZeta1_var witnessYAdv_meas
      (fun n ω ↦ by simp only [witnessZOCState, witnessExecState_succ])
      (fun n ω w ↦ by
        dsimp only [witnessZOCState]; rw [witnessExecState_succ]; dsimp only [witnessTauW])

/-- Joint non-degenerate multi-worker adversarial non-vacuity witness on `JointWitnessSpace`
(`d = 2`, `N = 4`, `m = 1`, `A = fourWorkerScalarDict`, nonempty adversary `A_adv = {0}`,
nonzero causal staleness `min 1 n`, nonzero Rademacher oracle noise `σ = 1, K = 1`, nonzero
adversarial payload `Y_adv = ![1]`, and nonzero initialization `x₀ = ![1, -2]`): simultaneously
satisfies every standing and local hypothesis, certifies exact `FAR-SIGN` recursion
(`farSignStepX` and `farSignStepY`) and nonzero initial state `x₀ ≠ 0` for all six trajectories,
and concludes all three variants of **Theorem 2.3** (asymptotic almost sure stationarity under
Remark 2.1), **Theorem 2.5** (first-order ergodic rate), **Theorem 2.7 (1)** (decoupled
zeroth-order ergodic rate), and **Theorem 2.7 (2)** (coupled zeroth-order ergodic rate). -/
theorem joint_adversarial_nonvacuity_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ((1 : ℝ) / 2) * ‖z‖ ^ 2
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (1 : ℝ) • z
    let A : WorkerDictionary 2 4 1 := fourWorkerScalarDict
    let A_adv : Finset (Fin 4) := {0}
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, -2] : Fin 2 → ℝ)
    let τ : ℕ → JointWitnessSpace → Fin 4 → ℕ := fun n _ _ ↦ min 1 n
    let l : ℕ → JointWitnessSpace → Fin 4 := fun n ω ↦ ω (2 * n + 1)
    let j : ℕ → JointWitnessSpace → Fin 1 := fun _ _ ↦ 0
    let Y_adv : ℕ → JointWitnessSpace → Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ ↦ WithLp.toLp 2 ![1]
    let α_rem : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (91 / 100)
    let β_rem : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (4 / 5)
    let lam_rem : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (1 / 4)
    let α₁ : ℕ → ℝ :=
      fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-((3 : ℝ) / 4 + 1 / 8))
    let β₁ : ℕ → ℝ :=
      fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))
    let α₂ : ℕ → ℝ :=
      fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-((5 : ℝ) / 6 + 1 / 12))
    let β₂ : ℕ → ℝ :=
      fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-((2 : ℝ) / 3))
    let lam₂ : ℕ → ℝ :=
      fun k ↦ (1 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 6 : ℝ))
    let α₃ : ℕ → ℝ :=
      fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-((1 : ℝ) / 2 + 1 / 4))
    let β₃ : ℕ → ℝ :=
      fun k ↦ (1 / ((1 : ℝ) * (4 : ℝ))) * ((k : ℝ) + 1) ^ (-(1 / 8 : ℝ))
    let lam₃ : ℕ → ℝ :=
      fun k ↦ (1 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))
    ∃ (x_afo x_azo x_azoc x_rfo x_rzo x_rzoc : ℕ → JointWitnessSpace →
        EuclideanSpace ℝ (Fin 2))
      (y_afo y_azo y_azoc y_rfo y_rzo y_rzoc : ℕ → JointWitnessSpace →
        Fin 4 → EuclideanSpace ℝ (Fin 1))
      (g_afo g_rfo : ℕ → JointWitnessSpace → Fin 4 → EuclideanSpace ℝ (Fin 2))
      (ζ₁ ζ₂ : ℕ → JointWitnessSpace → Fin 4 → Fin 1 → ℝ),
      A_adv.Nonempty ∧
      x₀ ≠ 0 ∧
      (∀ ω w, τ 1 ω w = 1) ∧
      IsSmoothCoerciveObjective f gradf 1 ∧
      IsDictionaryBound A (canonicalDictBound A) ∧
      SatisfiesDirectionalRobustness A A_adv ∧
      IsZerothOrderStepSizeSchedule α_rem β_rem lam_rem ∧
      (∀ n, jointFiltrationF n ≤ jointFiltrationG n) ∧
      (∀ n, jointFiltrationG n ≤ jointFiltrationF (n + 1)) ∧
      HasUniformArrival jointWitnessMeasure jointFiltrationG l j ∧
      IsL2DominatedStaleness jointWitnessMeasure τ (fun _ ↦ 1) ∧
      (∀ ω, x_afo 0 ω = x₀ ∧ x_azo 0 ω = x₀ ∧ x_azoc 0 ω = x₀ ∧
        x_rfo 0 ω = x₀ ∧ x_rzo 0 ω = x₀ ∧ x_rzoc 0 ω = x₀) ∧
      (∀ n ω,
        x_afo (n + 1) ω = farSignStepX A {l n ω} (fun _ ↦ {j n ω}) (α_rem n)
          (x_afo n ω) (y_afo n ω) ∧
        y_afo (n + 1) ω = farSignStepY {l n ω} (fun _ ↦ {j n ω}) (β_rem n) (y_afo n ω)
          (farSignFirstOrderResp A A_adv (g_afo n ω) (Y_adv n ω))) ∧
      (∀ n ω,
        x_azo (n + 1) ω = farSignStepX A {l n ω} (fun _ ↦ {j n ω}) (α_rem n)
          (x_azo n ω) (y_azo n ω) ∧
        y_azo (n + 1) ω = farSignStepY {l n ω} (fun _ ↦ {j n ω}) (β_rem n) (y_azo n ω)
          (farSignZerothOrderResp f A A_adv (fun w ↦ x_azo (n - τ n ω w) ω) (lam_rem n)
            (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω))) ∧
      (∀ n ω,
        x_azoc (n + 1) ω = farSignStepX A {l n ω} (fun _ ↦ {j n ω}) (α_rem n)
          (x_azoc n ω) (y_azoc n ω) ∧
        y_azoc (n + 1) ω = farSignStepY {l n ω} (fun _ ↦ {j n ω}) (β_rem n) (y_azoc n ω)
          (farSignZerothOrderResp f A A_adv (fun w ↦ x_azoc (n - τ n ω w) ω) (lam_rem n)
            (ζ₁ n ω) (ζ₁ n ω) (Y_adv n ω))) ∧
      (∀ n ω,
        x_rfo (n + 1) ω = farSignStepX A {l n ω} (fun _ ↦ {j n ω}) (α₁ n)
          (x_rfo n ω) (y_rfo n ω) ∧
        y_rfo (n + 1) ω = farSignStepY {l n ω} (fun _ ↦ {j n ω}) (β₁ n) (y_rfo n ω)
          (farSignFirstOrderResp A A_adv (g_rfo n ω) (Y_adv n ω))) ∧
      (∀ n ω,
        x_rzo (n + 1) ω = farSignStepX A {l n ω} (fun _ ↦ {j n ω}) (α₂ n)
          (x_rzo n ω) (y_rzo n ω) ∧
        y_rzo (n + 1) ω = farSignStepY {l n ω} (fun _ ↦ {j n ω}) (β₂ n) (y_rzo n ω)
          (farSignZerothOrderResp f A A_adv (fun w ↦ x_rzo (n - τ n ω w) ω) (lam₂ n)
            (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω))) ∧
      (∀ n ω,
        x_rzoc (n + 1) ω = farSignStepX A {l n ω} (fun _ ↦ {j n ω}) (α₃ n)
          (x_rzoc n ω) (y_rzoc n ω) ∧
        y_rzoc (n + 1) ω = farSignStepY {l n ω} (fun _ ↦ {j n ω}) (β₃ n) (y_rzoc n ω)
          (farSignZerothOrderResp f A A_adv (fun w ↦ x_rzoc (n - τ n ω w) ω) (lam₃ n)
            (ζ₁ n ω) (ζ₁ n ω) (Y_adv n ω))) ∧
      (∀ n, ∀ w ∈ A_advᶜ,
        jointWitnessMeasure[fun ω ↦ g_afo n ω w | jointFiltrationF n] =ᵐ[jointWitnessMeasure]
          fun ω ↦ gradf (x_afo (n - τ n ω w) ω)) ∧
      (∀ n, ∀ w ∈ A_advᶜ,
        jointWitnessMeasure[fun ω ↦ g_rfo n ω w | jointFiltrationF n] =ᵐ[jointWitnessMeasure]
          fun ω ↦ gradf (x_rfo (n - τ n ω w) ω)) ∧
      (∀ n, ∀ w ∈ A_advᶜ, ∀ k,
        jointWitnessMeasure[fun ω ↦ ζ₁ n ω w k | jointFiltrationF n] =ᵐ[jointWitnessMeasure]
          0) ∧
      (∀ n, ∀ w ∈ A_advᶜ, ∀ k,
        jointWitnessMeasure[fun ω ↦ ζ₂ n ω w k | jointFiltrationF n] =ᵐ[jointWitnessMeasure]
          0) ∧
      (∀ n ω w,
        ‖g_afo n ω w - gradf (x_afo (n - τ n ω w) ω)‖ = 1 ∧
        ‖g_rfo n ω w - gradf (x_rfo (n - τ n ω w) ω)‖ = 1 ∧
        |ζ₁ n ω w 0| = 1 ∧ |ζ₂ n ω w 0| = 1) ∧
      (∀ᵐ ω ∂jointWitnessMeasure,
        Tendsto (fun n ↦ Metric.infDist (x_afo n ω) (stationarySet gradf)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂jointWitnessMeasure,
        Tendsto (fun n ↦ Metric.infDist (x_azo n ω) (stationarySet gradf)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂jointWitnessMeasure,
        Tendsto (fun n ↦ Metric.infDist (x_azoc n ω) (stationarySet gradf)) atTop (𝓝 0)) ∧
      (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
        (∑ k ∈ Finset.Icc 1 n, α₁ k * ∫ ω, l1Norm (gradf (x_rfo k ω)) ∂jointWitnessMeasure) /
            stepPartialSum α₁ n ≤
          C * (1 : ℝ) ^ (3 / 2 : ℝ) * (4 : ℝ) * ((n : ℝ) + 1) ^ (-1 / 4 + (1 / 8 : ℝ))) ∧
      (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
        (∑ k ∈ Finset.Icc 1 n, α₂ k * ∫ ω, l1Norm (gradf (x_rzo k ω)) ∂jointWitnessMeasure) /
            stepPartialSum α₂ n ≤
          C * (1 : ℝ) ^ (3 / 2 : ℝ) * (4 : ℝ) * ((n : ℝ) + 1) ^ (-1 / 6 + (1 / 12 : ℝ))) ∧
      (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
        (∑ k ∈ Finset.Icc 1 n, α₃ k * ∫ ω, l1Norm (gradf (x_rzoc k ω)) ∂jointWitnessMeasure) /
            stepPartialSum α₃ n ≤
          C * (1 : ℝ) ^ (3 / 2 : ℝ) * (4 : ℝ) * ((n : ℝ) + 1) ^ (-1 / 2 + (1 / 4 : ℝ))) := by
  refine ⟨fun n ω ↦ (witnessFOState wAlphaRem wBetaRem n ω).1,
    fun n ω ↦ (witnessZOState wAlphaRem wBetaRem wLamRem n ω).1,
    fun n ω ↦ (witnessZOCState wAlphaRem wBetaRem wLamRem n ω).1,
    fun n ω ↦ (witnessFOState wAlpha1 wBeta1 n ω).1,
    fun n ω ↦ (witnessZOState wAlpha2 wBeta2 wLam2 n ω).1,
    fun n ω ↦ (witnessZOCState wAlpha3 wBeta3 wLam3 n ω).1,
    fun n ω ↦ (witnessFOState wAlphaRem wBetaRem n ω).2,
    fun n ω ↦ (witnessZOState wAlphaRem wBetaRem wLamRem n ω).2,
    fun n ω ↦ (witnessZOCState wAlphaRem wBetaRem wLamRem n ω).2,
    fun n ω ↦ (witnessFOState wAlpha1 wBeta1 n ω).2,
    fun n ω ↦ (witnessZOState wAlpha2 wBeta2 wLam2 n ω).2,
    fun n ω ↦ (witnessZOCState wAlpha3 wBeta3 wLam3 n ω).2,
    witnessFOGradEst wAlphaRem wBetaRem,
    witnessFOGradEst wAlpha1 wBeta1,
    witnessZeta1, witnessZeta2,
    ⟨0, Finset.mem_singleton_self 0⟩,
    ?_,
    fun _ _ ↦ rfl,
    witnessF_isSmoothCoercive,
    isDictionaryBound_canonicalDictBound fourWorkerScalarDict,
    witness_robust,
    isZerothOrderStepSizeSchedule_remark_example,
    jointFiltrationF_le_G,
    jointFiltrationG_le_F_succ,
    jointWitnessMeasure_hasUniformArrival,
    (joint_tau_rate_admissible 0 le_rfl).to_isL2DominatedStaleness,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (witnessFO_gradEst_props wAlphaRem wBetaRem).2.2.2.1,
    (witnessFO_gradEst_props wAlpha1 wBeta1).2.2.2.1,
    witnessZeta1_mean,
    witnessZeta2_mean,
    ?_,
    witness_asym_fo,
    witness_asym_zo,
    witness_asym_zoc,
    witness_rate_fo,
    witness_rate_zo,
    witness_rate_zoc⟩
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  · intro ω
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [witnessFOState, witnessZOState, witnessZOCState, witnessExecState_zero]
  · intro n ω
    refine ⟨?_, ?_⟩
    · simp only [witnessFOState, witnessExecState_succ, wAlphaRem]
    · simp only [witnessFOState, witnessExecState_succ, witnessAdv, wBetaRem]; rfl
  · intro n ω
    refine ⟨?_, ?_⟩
    · simp only [witnessZOState, witnessExecState_succ, wAlphaRem]
    · simp only [witnessZOState, witnessExecState_succ, witnessAdv, wBetaRem, wLamRem]; rfl
  · intro n ω
    refine ⟨?_, ?_⟩
    · simp only [witnessZOCState, witnessExecState_succ, wAlphaRem]
    · simp only [witnessZOCState, witnessExecState_succ, witnessAdv, wBetaRem, wLamRem]; rfl
  · intro n ω
    refine ⟨?_, ?_⟩
    · simp only [witnessFOState, witnessExecState_succ, wAlpha1]
    · simp only [witnessFOState, witnessExecState_succ, witnessAdv, wBeta1]; rfl
  · intro n ω
    refine ⟨?_, ?_⟩
    · simp only [witnessZOState, witnessExecState_succ, wAlpha2]
    · simp only [witnessZOState, witnessExecState_succ, witnessAdv, wBeta2, wLam2]; rfl
  · intro n ω
    refine ⟨?_, ?_⟩
    · simp only [witnessZOCState, witnessExecState_succ, wAlpha3]
    · simp only [witnessZOCState, witnessExecState_succ, witnessAdv, wBeta3, wLam3]; rfl
  · intro n ω w
    refine ⟨?_, ?_, abs_rademacherA _, abs_rademacherB _⟩
    · simp only [witnessFOGradEst, witnessGradF, witnessTauW, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_rademacherA]
    · simp only [witnessFOGradEst, witnessGradF, witnessTauW, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_rademacherA]

end Papers.arxiv_2605_09337
