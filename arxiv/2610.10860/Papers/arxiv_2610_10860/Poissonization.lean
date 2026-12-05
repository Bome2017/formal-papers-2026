module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.PoissonReconstruction

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Lower-Tail Bound and De-Poissonization

Section 4.2.4 (third part): `poissonMeasure_ge_gt_half`, `truncProj`, `truncKernel`,
`poissonSeqLaw_map_truncProj`, `dePoissonization_tvDist_le`, `half_tvDist_fixed_le_two_mul_poisson`,
and `half_tvDist_fixed_lt_of_poisson`.
-/

public section

open scoped BigOperators NNReal ENNReal Nat
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Poisson lower-tail bound and de-Poissonization -/
section DePoissonization

private lemma poissonMeasure_two_mul_ge_gt_half_aux
    (k : ℕ) (r : ℝ≥0) (hr : (r : ℝ) = 2 * (k : ℝ)) :
    (1 / 2 : ℝ) < (poissonMeasure r).real {n : ℕ | k ≤ n} := by
  have hcompl : (poissonMeasure r).real {n : ℕ | k ≤ n} =
      1 - (poissonMeasure r).real {n : ℕ | k ≤ n}ᶜ := by
    have hsum : (poissonMeasure r).real {n : ℕ | k ≤ n} +
        (poissonMeasure r).real {n : ℕ | k ≤ n}ᶜ = 1 := by
      simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl MeasurableSet.of_discrete, measure_univ, ENNReal.toReal_one]
    linarith
  have hexp_pow (m : ℕ) (hm : m ≠ 0) : (2 : ℝ) ^ m < Real.exp m :=
    (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) hm).trans_eq
      (by rw [← Real.exp_nat_mul, mul_one])
  rcases k with _ | _ | _ | n
  · simp [Measure.real]; norm_num
  · have hinv : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num)
        (by simpa [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num] using hexp_pow 2 (by omega))
    have h0 : (poissonMeasure r).real {0} = Real.exp (-2) := by
      rw [poissonMeasure_real_singleton, show (r : ℝ) = 2 by norm_num [hr]]; norm_num
    rw [hcompl, show ({n : ℕ | 1 ≤ n}ᶜ : Set ℕ) = {0} from by ext n; simp, h0]; linarith
  · have h01 : (poissonMeasure r).real ({0} ∪ {1}) = 5 * Real.exp (-4) := by
      rw [measureReal_union (by simp) MeasurableSet.of_discrete, poissonMeasure_real_singleton,
        poissonMeasure_real_singleton, show (r : ℝ) = 4 by norm_num [hr]]
      norm_num [Nat.factorial]; ring
    have hinv : Real.exp (-4) < 1 / 16 := by
      rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num)
        (by simpa [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num] using hexp_pow 4 (by omega))
    rw [hcompl, show ({n : ℕ | 2 ≤ n}ᶜ : Set ℕ) = {0} ∪ {1} from by ext n; simp; omega, h01]
    linarith
  · have hr_coe : (r : ℝ) = 2 * ((n + 3 : ℕ) : ℝ) := by push_cast [hr]; ring
    have hr_pos : 0 < r := by rw [← NNReal.coe_pos, hr_coe]; positivity
    have hsub : ({m : ℕ | n + 3 ≤ m}ᶜ : Set ℕ) ⊆
        {m : ℕ | (m : ℝ) - (r : ℝ) ≤ -((n + 3 : ℕ) : ℝ)} := fun m hm ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hm
      simp only [Set.mem_ofPred_eq, hr_coe]
      linarith [show (m : ℝ) ≤ ((n + 3 : ℕ) : ℝ) by exact_mod_cast hm.le]
    have hben := poissonMeasure_real_sub_le_neg_le_exp_bennettRate hr_pos
      (t := ((n + 3 : ℕ) : ℝ)) (by positivity)
      (by rw [hr_coe]; linarith [show (0 : ℝ) < ((n + 3 : ℕ) : ℝ) by positivity])
    have hne : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrate : bennettRate (-((n + 3 : ℕ) : ℝ) / (r : ℝ)) = (1 - Real.log 2) / 2 := by
      rw [show -((n + 3 : ℕ) : ℝ) / (r : ℝ) = (-1 / 2 : ℝ) by rw [hr_coe]; field_simp,
        bennettRate_def, show (1 + (-1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    have hk_real : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
    have harg_lt : Real.log 2 < ((n + 3 : ℕ) : ℝ) * (1 - Real.log 2) := by
      nlinarith [Real.log_two_lt_d9]
    have hexp_lt : Real.exp (-((n + 3 : ℕ) : ℝ) * (1 - Real.log 2)) < 1 / 2 := by
      have hlt : -((n + 3 : ℕ) : ℝ) * (1 - Real.log 2) < -Real.log 2 := by linarith
      exact (Real.exp_lt_exp.mpr hlt).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div])
    rw [show -(r : ℝ) * bennettRate (-((n + 3 : ℕ) : ℝ) / (r : ℝ)) =
      -((n + 3 : ℕ) : ℝ) * (1 - Real.log 2) by rw [hrate, hr_coe]; ring] at hben
    rw [hcompl]; linarith [(measureReal_mono hsub).trans_lt (hben.trans_lt hexp_lt)]

/-- Uniform Poisson lower-tail bound: for every `m ≥ 1`,
$\mathbb{P}_{N^\circ \sim \mathrm{Poi}(2(m-1))}(N^\circ \ge m - 1) > 1 / 2$. -/
theorem poissonMeasure_ge_gt_half {m : ℕ} (_hm : 1 ≤ m) : (1 / 2 : ℝ) <
    (poissonMeasure ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩).real {n : ℕ | m - 1 ≤ n} :=
  poissonMeasure_two_mul_ge_gt_half_aux (m - 1) _ rfl

/-- Truncate-or-dummy projection from `(k : ℕ) × (Fin k → A)` to `(Fin n → A) ⊕ Unit`. -/
def truncProj {A : Type*} (n : ℕ) (p : (k : ℕ) × (Fin k → A)) : (Fin n → A) ⊕ Unit :=
  if h : n ≤ p.1 then Sum.inl (fun i : Fin n ↦ p.2 ⟨i.1, lt_of_lt_of_le i.2 h⟩) else Sum.inr ()
lemma truncProj_def {A : Type*} (n : ℕ) : truncProj (A := A) n = fun p ↦ if h : n ≤ p.1 then
    Sum.inl (fun i : Fin n ↦ p.2 ⟨i.1, lt_of_lt_of_le i.2 h⟩) else Sum.inr () := by
  ext p; rw [truncProj]
@[simp]
lemma truncProj_apply {A : Type*} (n k : ℕ) (w : Fin k → A) : truncProj n ⟨k, w⟩ =
    if h : n ≤ k then Sum.inl (fun i : Fin n ↦ w ⟨i.1, lt_of_lt_of_le i.2 h⟩)
    else Sum.inr () := by rw [truncProj]

lemma measurable_truncProj {A : Type*} [MeasurableSpace A] (n : ℕ) :
    Measurable (truncProj (A := A) n) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun k ↦ by
    have hm : Measurable (fun w : Fin k → A ↦ truncProj n ⟨k, w⟩) := by
      by_cases h : n ≤ k
      · simp only [truncProj_apply, h, ↓reduceDIte]
        exact measurable_inl.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
      · simp only [truncProj_apply, h, ↓reduceDIte]; exact measurable_const
    exact hm hs

/-- Deterministic Markov kernel implementing the parameter-free de-Poissonization truncation. -/
noncomputable def truncKernel (A : Type*) [MeasurableSpace A] (n : ℕ) :
    Kernel ((k : ℕ) × (Fin k → A)) ((Fin n → A) ⊕ Unit) :=
  Kernel.deterministic (truncProj n) (measurable_truncProj n)
lemma truncKernel_def (A : Type*) [MeasurableSpace A] (n : ℕ) :
    truncKernel A n = Kernel.deterministic (truncProj n) (measurable_truncProj n) := by
  rw [truncKernel]

private lemma pi_map_take {A : Type*} [MeasurableSpace A] (q : Measure A) [IsProbabilityMeasure q]
    {n k : ℕ} (h : n ≤ k) : (Measure.pi fun _ : Fin k ↦ q).map
      (fun w : Fin k → A ↦ fun i : Fin n ↦ w ⟨i.1, lt_of_lt_of_le i.2 h⟩) =
      Measure.pi fun _ : Fin n ↦ q := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦
    measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 h⟩ : Fin k)) (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : Fin k → A ↦ fun i : Fin n ↦ w ⟨i.1, lt_of_lt_of_le i.2 h⟩) ⁻¹'
      (Set.univ.pi s) =
      Set.univ.pi (fun j : Fin k ↦ if hj : j.1 < n then s ⟨j.1, hj⟩ else Set.univ) := by
    ext w; simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun hw j ↦ ?_, fun hw i ↦ by simpa [i.2] using hw ⟨i.1, lt_of_lt_of_le i.2 h⟩⟩
    split_ifs with hj; · exact hw ⟨j.1, hj⟩
    · exact Set.mem_univ _
  have hge : ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < n),
      q (if hj : j.1 < n then s ⟨j.1, hj⟩ else Set.univ) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [hpre, Measure.pi_pi,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ j.1 < n), hge, mul_one]
  exact (Finset.prod_bij (fun i _ ↦ (⟨i.1, lt_of_lt_of_le i.2 h⟩ : Fin k))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun i _ ↦ by simp [i.2])).symm

/-- Pushforward of `poissonSeqLaw r q` under `truncProj n`. -/
theorem poissonSeqLaw_map_truncProj (r : ℝ≥0) (n : ℕ) {A : Type*} [MeasurableSpace A]
    (q : Measure A) [IsProbabilityMeasure q] : (poissonSeqLaw r q).map (truncProj n) =
      poissonMeasure r {k : ℕ | n ≤ k} • ((Measure.pi fun _ : Fin n ↦ q).map Sum.inl) +
        poissonMeasure r {k : ℕ | k < n} • Measure.dirac (Sum.inr ()) := by
  ext s hs
  rw [Measure.map_apply (measurable_truncProj n) hs, poissonSeqLaw_def, Measure.bind_apply
    ((measurable_truncProj n) hs) (Kernel.aemeasurable _), lintegral_countable', add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hterm (k : ℕ) : iidSeqKernel q k (truncProj n ⁻¹' s) * poissonMeasure r {k} =
      (if n ≤ k then poissonMeasure r {k} * ((Measure.pi fun _ : Fin n ↦ q).map Sum.inl) s
        else 0) + (if k < n then poissonMeasure r {k} * Measure.dirac (Sum.inr ()) s else 0) := by
    simp only [iidSeqKernel_def, Kernel.coe_mk]
    rw [Measure.map_apply (measurable_sigma_mk k) ((measurable_truncProj n) hs),
      show (Measure.pi fun _ : Fin k ↦ q) ((fun w : Fin k → A ↦ (⟨k, w⟩ :
        (m : ℕ) × (Fin m → A))) ⁻¹' (truncProj n ⁻¹' s)) =
        ((Measure.pi fun _ : Fin k ↦ q).map (truncProj n ∘ fun w ↦ ⟨k, w⟩)) s from
        (Measure.map_apply ((measurable_truncProj n).comp (measurable_sigma_mk k)) hs).symm]
    by_cases hk : n ≤ k
    · have htake : Measurable (fun w : Fin k → A ↦ fun i : Fin n ↦
          w ⟨i.1, lt_of_lt_of_le i.2 hk⟩) := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      rw [show (truncProj n ∘ fun w : Fin k → A ↦ ⟨k, w⟩) =
        Sum.inl ∘ (fun w : Fin k → A ↦ fun i : Fin n ↦ w ⟨i.1, lt_of_lt_of_le i.2 hk⟩) from
          funext fun w ↦ by simp [truncProj_apply, hk],
        ← Measure.map_map measurable_inl htake, pi_map_take q hk]
      simp [hk, show ¬ k < n by omega, mul_comm]
    · rw [show (truncProj n ∘ fun w : Fin k → A ↦ ⟨k, w⟩) = fun _ ↦ Sum.inr () from
        funext fun w ↦ by simp [truncProj_apply, hk], Measure.map_const, measure_univ, one_smul]
      simp [hk, show k < n by omega, mul_comm]
  have hsum (P : ℕ → Prop) [DecidablePred P] (v : ℝ≥0∞) :
      (∑' k : ℕ, if P k then poissonMeasure r {k} * v else 0) =
        poissonMeasure r {k : ℕ | P k} * v := by
    rw [show (fun k : ℕ ↦ if P k then poissonMeasure r {k} * v else 0) =
      fun k : ℕ ↦ (if P k then poissonMeasure r {k} else 0) * v from
        funext fun k ↦ by split_ifs <;> simp, ENNReal.tsum_mul_right,
      ← Measure.tsum_indicator_apply_singleton (poissonMeasure r) _ MeasurableSet.of_discrete]
    congr 1; exact tsum_congr fun k ↦ by by_cases h : P k <;> simp [h]
  simp_rw [hterm, tsum_add, hsum]

/-- General de-Poissonization data-processing inequality. -/
theorem dePoissonization_tvDist_le_of_map_truncProj {A : Type*} [MeasurableSpace A] (n : ℕ)
    {poi₀ poi₁ : Measure ((k : ℕ) × (Fin k → A))} [IsProbabilityMeasure poi₀]
    [IsProbabilityMeasure poi₁] {fixed₀ fixed₁ : Measure (Fin n → A)}
    [IsProbabilityMeasure fixed₀] [IsProbabilityMeasure fixed₁] {p p₀ : ℝ≥0∞} (hp : p ≠ ⊤)
    (h0 : poi₀.map (truncProj n) = p • (fixed₀.map Sum.inl) + p₀ • Measure.dirac (Sum.inr ()))
    (h1 : poi₁.map (truncProj n) = p • (fixed₁.map Sum.inl) + p₀ • Measure.dirac (Sum.inr ())) :
    p.toReal * MeasureTheory.tvDist fixed₀ fixed₁ ≤ MeasureTheory.tvDist poi₀ poi₁ := by
  let inl : (Fin n → A) → (Fin n → A) ⊕ Unit := Sum.inl
  let S : Set ((Fin n → A) ⊕ Unit) := Set.range inl
  have hS : MeasurableSet S := measurableSet_range_inl
  have _ : IsFiniteMeasure (p • fixed₀.map inl) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hp.lt_top (measure_lt_top _ _)⟩
  have _ : IsFiniteMeasure (p • fixed₁.map inl) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hp.lt_top (measure_lt_top _ _)⟩
  have hres (μ : Measure (Fin n → A)) : (p • (μ.map inl) +
      p₀ • Measure.dirac (Sum.inr ())).restrict S = p • (μ.map inl) := by
    ext B hB
    have hnot : (Sum.inr () : (Fin n → A) ⊕ Unit) ∉ B ∩ S := by rintro ⟨_, ⟨_, h⟩⟩; simp at h
    rw [Measure.restrict_apply hB, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (hB.inter hS), Set.indicator_of_notMem
      hnot, mul_zero, add_zero, Measure.map_apply measurable_inl (hB.inter hS),
      Measure.map_apply measurable_inl hB, Set.preimage_inter,
      show inl ⁻¹' S = Set.univ from Set.preimage_range _, Set.inter_univ]
  have hpart (ξ₀ ξ₁ : Measure (Fin n → A)) [IsFiniteMeasure ξ₀] [IsFiniteMeasure ξ₁] :
      p * (⨆ (B : Set _) (_ : MeasurableSet B), ξ₀ B - ξ₁ B) ≤
        ⨆ (C : Set _) (_ : MeasurableSet C), (p • ξ₀.map inl) C - (p • ξ₁.map inl) C := by
    simp_rw [ENNReal.mul_iSup]; refine iSup₂_le fun B hB ↦ le_trans ?_
      (le_iSup₂ (f := fun C _ ↦ (p • ξ₀.map inl) C - (p • ξ₁.map inl) C) (inl '' B) hB.inl_image)
    lift p to ℝ≥0 using hp
    obtain ⟨a, ha⟩ := ENNReal.lt_iff_exists_coe.mp (measure_lt_top ξ₀ B)
    obtain ⟨b, hb⟩ := ENNReal.lt_iff_exists_coe.mp (measure_lt_top ξ₁ B)
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply measurable_inl
      hB.inl_image, Measure.map_apply measurable_inl hB.inl_image,
      Sum.inl_injective.preimage_image, ha.1, hb.1]
    simp only [← ENNReal.coe_sub, ← ENNReal.coe_mul, mul_tsub, le_refl]
  have hletv : p * etvDist fixed₀ fixed₁ ≤ etvDist poi₀ poi₁ := calc
    p * etvDist fixed₀ fixed₁
        = p * (⨆ (B : Set _) (_ : MeasurableSet B), fixed₀ B - fixed₁ B) +
          p * (⨆ (B : Set _) (_ : MeasurableSet B), fixed₁ B - fixed₀ B) := by
          rw [etvDist_eq_iSup_sub_add_iSup_sub, mul_add]
      _ ≤ etvDist (p • fixed₀.map inl) (p • fixed₁.map inl) := by
          rw [etvDist_eq_iSup_sub_add_iSup_sub]; exact add_le_add (hpart _ _) (hpart _ _)
      _ ≤ etvDist ((poi₀.map (truncProj n)).restrict S) ((poi₁.map (truncProj n)).restrict S) +
          etvDist ((poi₀.map (truncProj n)).restrict Sᶜ)
            ((poi₁.map (truncProj n)).restrict Sᶜ) := by
          rw [h0, h1, hres fixed₀, hres fixed₁]; exact le_self_add
      _ = etvDist (poi₀.map (truncProj n)) (poi₁.map (truncProj n)) :=
          etvDist_restrict_add_compl hS
      _ ≤ etvDist poi₀ poi₁ := etvDist_map_le poi₀ poi₁ (measurable_truncProj n)
  have htoReal := ENNReal.toReal_mono (etvDist_ne_top poi₀ poi₁) hletv
  rwa [ENNReal.toReal_mul, ← MeasureTheory.tvDist, ← MeasureTheory.tvDist] at htoReal

private lemma map_truncProj_mixture {Θ A : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    (r : ℝ≥0) (n : ℕ) (prior : Measure Θ) [IsProbabilityMeasure prior] (q : Θ → Measure A)
    [∀ θ, IsProbabilityMeasure (q θ)] (seqK : Kernel Θ ((k : ℕ) × (Fin k → A)))
    (fixedK : Kernel Θ (Fin n → A))
    (hs : ∀ θ, seqK θ = poissonSeqLaw r (q θ))
    (hf : ∀ θ, fixedK θ = Measure.pi fun _ : Fin n ↦ q θ) :
    (seqK ∘ₘ prior).map (truncProj n) = poissonMeasure r {k : ℕ | n ≤ k} •
      ((fixedK ∘ₘ prior).map Sum.inl) + poissonMeasure r {k : ℕ | k < n} •
      Measure.dirac (Sum.inr ()) := by
  ext s hs_meas
  rw [Measure.map_apply (measurable_truncProj n) hs_meas,
    Measure.bind_apply ((measurable_truncProj n) hs_meas) seqK.aemeasurable, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply measurable_inl hs_meas,
    Measure.bind_apply (measurable_inl hs_meas) fixedK.aemeasurable]
  have hpt (θ : Θ) : seqK θ (truncProj n ⁻¹' s) =
      poissonMeasure r {k : ℕ | n ≤ k} * fixedK θ (Sum.inl ⁻¹' s) +
        poissonMeasure r {k : ℕ | k < n} * Measure.dirac (Sum.inr ()) s := by
    have hms := congrArg (fun μ : Measure _ ↦ μ s) (poissonSeqLaw_map_truncProj r n (q θ))
    simpa [Measure.map_apply (measurable_truncProj n) hs_meas, hs θ,
      Measure.map_apply measurable_inl hs_meas, hf θ] using hms
  simp_rw [hpt, lintegral_add_left ((fixedK.measurable_coe (measurable_inl hs_meas)).const_mul _),
    lintegral_const_mul _ (fixedK.measurable_coe (measurable_inl hs_meas)), lintegral_const,
    measure_univ, mul_one]

/-- Mixture de-Poissonization theorem. -/
theorem dePoissonization_tvDist_le {Θ₀ Θ₁ A : Type*} [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    [MeasurableSpace A] (m : ℕ) (_hm : 1 ≤ m) (prior₀ : Measure Θ₀) [IsProbabilityMeasure prior₀]
    (prior₁ : Measure Θ₁) [IsProbabilityMeasure prior₁] (q₀ : Θ₀ → Measure A)
    [∀ θ, IsProbabilityMeasure (q₀ θ)] (q₁ : Θ₁ → Measure A) [∀ θ, IsProbabilityMeasure (q₁ θ)]
    (seqK₀ : Kernel Θ₀ ((k : ℕ) × (Fin k → A))) [IsMarkovKernel seqK₀]
    (seqK₁ : Kernel Θ₁ ((k : ℕ) × (Fin k → A))) [IsMarkovKernel seqK₁]
    (fixedK₀ : Kernel Θ₀ (Fin (m - 1) → A)) [IsMarkovKernel fixedK₀]
    (fixedK₁ : Kernel Θ₁ (Fin (m - 1) → A)) [IsMarkovKernel fixedK₁]
    (hseq₀ : ∀ θ, seqK₀ θ = poissonSeqLaw ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩ (q₀ θ))
    (hseq₁ : ∀ θ, seqK₁ θ = poissonSeqLaw ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩ (q₁ θ))
    (hfix₀ : ∀ θ, fixedK₀ θ = Measure.pi fun _ : Fin (m - 1) ↦ q₀ θ)
    (hfix₁ : ∀ θ, fixedK₁ θ = Measure.pi fun _ : Fin (m - 1) ↦ q₁ θ) :
    (poissonMeasure ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩).real {n : ℕ | m - 1 ≤ n} *
        MeasureTheory.tvDist (fixedK₀ ∘ₘ prior₀) (fixedK₁ ∘ₘ prior₁) ≤
      MeasureTheory.tvDist (seqK₀ ∘ₘ prior₀) (seqK₁ ∘ₘ prior₁) :=
  dePoissonization_tvDist_le_of_map_truncProj (m - 1) (measure_ne_top (poissonMeasure _) _)
    (map_truncProj_mixture _ (m - 1) prior₀ q₀ seqK₀ fixedK₀ hseq₀ hfix₀)
    (map_truncProj_mixture _ (m - 1) prior₁ q₁ seqK₁ fixedK₁ hseq₁ hfix₁)

/-- Half-TV corollary of `dePoissonization_tvDist_le` using `P(N° ≥ m - 1) > 1/2`. -/
theorem half_tvDist_fixed_le_two_mul_poisson {A : Type*} [MeasurableSpace A] (m : ℕ) (hm : 1 ≤ m)
    {poi₀ poi₁ : Measure ((k : ℕ) × (Fin k → A))} {fixed₀ fixed₁ : Measure (Fin (m - 1) → A)}
    (hde : (poissonMeasure ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩).real {n : ℕ | m - 1 ≤ n} *
        MeasureTheory.tvDist fixed₀ fixed₁ ≤ MeasureTheory.tvDist poi₀ poi₁) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist fixed₀ fixed₁ ≤
      2 * ((1 / 2 : ℝ) * MeasureTheory.tvDist poi₀ poi₁) := by
  linarith [mul_le_mul_of_nonneg_right (poissonMeasure_ge_gt_half hm).le
    (tvDist_nonneg (μ := fixed₀) (ν := fixed₁))]

/-- Strict `< 1/40` half-TV de-Poissonization bound from `< 1/80` on the Poissonized laws. -/
theorem half_tvDist_fixed_lt_of_poisson {A : Type*} [MeasurableSpace A] (m : ℕ) (hm : 1 ≤ m)
    {poi₀ poi₁ : Measure ((k : ℕ) × (Fin k → A))} {fixed₀ fixed₁ : Measure (Fin (m - 1) → A)}
    (hde : (poissonMeasure ⟨2 * ((m - 1 : ℕ) : ℝ), by positivity⟩).real {n : ℕ | m - 1 ≤ n} *
        MeasureTheory.tvDist fixed₀ fixed₁ ≤ MeasureTheory.tvDist poi₀ poi₁)
    (hpoi : (1 / 2 : ℝ) * MeasureTheory.tvDist poi₀ poi₁ < 1 / 80) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist fixed₀ fixed₁ < 1 / 40 := by
  linarith [half_tvDist_fixed_le_two_mul_poisson m hm hde]
end DePoissonization

end Papers.arxiv_2610_10860
