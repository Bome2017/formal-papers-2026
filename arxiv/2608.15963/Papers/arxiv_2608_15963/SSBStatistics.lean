module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yan, "Classical Verification of Quantum
   Advantage via Clifford Obfuscation", arXiv:2608.15963, https://arxiv.org/abs/2608.15963.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2608_15963.Defs
public import Papers.arxiv_2608_15963.StabilizerSupport

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer-Support Benchmarking (SSB) Statistics

This module formalizes the exact distribution, mean, and variance of the stabilizer-support
benchmarking (SSB) statistic in Section 5.1 and Appendix A.2–A.4 of Bin Yan, *"Classical
Verification of Quantum Advantage via Clifford Obfuscation"* (`arXiv:2608.15963`).

## Main definitions

* `Papers.arxiv_2608_15963.supportMass`: total probability mass `P(S) = ∑_{z ∈ S} p(z)` assigned
  by a bitstring PMF `p` to a support `S`.
* `Papers.arxiv_2608_15963.depolarizingPMF`: global depolarizing mixture
  `p_η(z) = (1 - η) p(z) + η · 2^{-n}`
  (`main.tex:251, 396`).

## Main results

* `Papers.arxiv_2608_15963.ssbCount_pmf_apply` &
  `Papers.arxiv_2608_15963.ssbCount_hasLaw_binomial`: `N · s ~ Binomial(N, P(S))`
  (`main.tex:247, 378, 414`).
* `Papers.arxiv_2608_15963.ssbStatistic_general_mean_variance`: for any bitstring PMF `p` and
  `0 < N`, `𝔼[s] = P(S)` and `Var(s) = P(S)(1 - P(S)) / N`
  (`main.tex:256-259, 421-428`).
* `Papers.arxiv_2608_15963.ssbStatistic_ideal` &
  `Papers.arxiv_2608_15963.ssbStatistic_ideal_mean_variance`: ideal completeness `s_ideal = 1`
  with mean `1` and variance `0` (`main.tex:235, 357`).
* `Papers.arxiv_2608_15963.ssbStatistic_uniform_random` &
  `Papers.arxiv_2608_15963.ssbStatistic_uniform_codim_one`: uninformed random baseline
  `𝔼_rand[s] = 2^{r - n}`, `Var_rand(s) = 2^{r - n}(1 - 2^{r - n}) / N`, and the `r = n - 1`
  baseline `1 / 2` with standard deviation `1 / (2 √N)`
  (`main.tex:241-247, 365-390`).
* `Papers.arxiv_2608_15963.ssbStatistic_depolarizing`: depolarizing mixture mean
  `q_η = (1 - η) + η · 2^{r - n}` and variance `q_η (1 - q_η) / N`
  (`main.tex:251-255, 396-419`).

## References

* Bin Yan, *Classical Verification of Quantum Advantage via Clifford Obfuscation*,
  `arXiv:2608.15963`, Section 5.1 and Appendix A.2–A.4.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open InformationTheory.Coding
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_15963

section SupportMassGeneral

variable {ι : Type*}

/-- Total probability mass `P(S) = ∑_{z ∈ S} p(z)` assigned by a bitstring distribution `p` to a
finite set `S ⊆ 𝔽₂^ι` (`main.tex:256, 423`). -/
def supportMass (p : PMF (ι → ZMod 2)) (S : Finset (ι → ZMod 2)) : ℝ :=
  ∑ z ∈ S, (p z).toReal

theorem supportMass_eq (p : PMF (ι → ZMod 2)) (S : Finset (ι → ZMod 2)) :
    supportMass p S = ∑ z ∈ S, (p z).toReal := by
  rfl

theorem sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑ a : α, p a = 1 := by
    rw [← p.tsum_coe, tsum_fintype]
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

theorem supportMass_nonneg (p : PMF (ι → ZMod 2)) (S : Finset (ι → ZMod 2)) :
    0 ≤ supportMass p S := by
  rw [supportMass_eq]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem supportMass_le_one (p : PMF (ι → ZMod 2)) (S : Finset (ι → ZMod 2)) :
    supportMass p S ≤ 1 := by
  rw [supportMass_eq]
  have hne : ∀ z ∈ S, p z ≠ ⊤ := fun z _ ↦ p.apply_ne_top z
  rw [← ENNReal.toReal_sum hne]
  have hle : ∑ z ∈ S, p z ≤ 1 := (sum_le_tsum S).trans (le_of_eq p.tsum_coe)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

end SupportMassGeneral

section SupportMassFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem supportMass_measure_eq_measureProb (ψ : QubitHilbert ι) (hψ : ‖ψ‖ = 1)
    (S : Finset (ι → ZMod 2)) :
    supportMass (Cslib.Quantum.measure ψ hψ) S = Cslib.Quantum.measureProb ψ S := by
  rw [supportMass_eq, Cslib.Quantum.measureProb]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem supportMass_measure_self (ψ : QubitHilbert ι) (hψ : ‖ψ‖ = 1) :
    supportMass (Cslib.Quantum.measure ψ hψ) (stateSupport ψ) = 1 := by
  rw [supportMass_measure_eq_measureProb]
  have huniv : Cslib.Quantum.measureProb ψ Finset.univ = 1 := by
    rw [Cslib.Quantum.measureProb_univ, hψ, one_pow]
  rw [← huniv, Cslib.Quantum.measureProb, Cslib.Quantum.measureProb]
  refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
  have hz0 : ψ.ofLp z = 0 := not_ne_iff.mp (fun h ↦ hz (mem_stateSupport_iff.mpr h))
  rw [hz0, norm_zero, zero_pow two_ne_zero]

private lemma card_bitstrings : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]

theorem supportMass_uniform (S : Finset (ι → ZMod 2)) :
    supportMass (Cslib.Probability.PMF.uniformOfFintype (ι → ZMod 2)) S =
      (S.card : ℝ) / ((2 : ℝ) ^ Fintype.card ι) := by
  rw [supportMass_eq]
  have hterm : ∀ z ∈ S,
      (Cslib.Probability.PMF.uniformOfFintype (ι → ZMod 2) z).toReal =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ := fun z _ ↦ by
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      card_bitstrings, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Uninformed random-sampling support probability `q_r = |S| / 2^n = 2^{r - n}`
(`main.tex:241, 365`). -/
theorem supportMass_uniform_of_card_eq_two_pow {S : Finset (ι → ZMod 2)} {r : ℕ}
    (hcard : S.card = 2 ^ r) :
    supportMass (Cslib.Probability.PMF.uniformOfFintype (ι → ZMod 2)) S =
      (2 : ℝ) ^ ((r : ℤ) - (Fintype.card ι : ℤ)) := by
  rw [supportMass_uniform, hcard, Nat.cast_pow, Nat.cast_ofNat, zpow_sub₀ two_ne_zero,
    zpow_natCast, zpow_natCast]

/-- Global depolarizing mixture `p_η(z) = (1 - η) p(z) + η · 2^{-n}` for `0 ≤ η ≤ 1`
(`main.tex:251, 396`). -/
def depolarizingPMF (p : PMF (ι → ZMod 2)) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    PMF (ι → ZMod 2) :=
  PMF.ofFintype
    (fun z ↦ ENNReal.ofReal ((1 - η) * (p z).toReal + η * ((2 : ℝ) ^ Fintype.card ι)⁻¹)) <| by
    have hnn : ∀ z : ι → ZMod 2,
        0 ≤ (1 - η) * (p z).toReal + η * ((2 : ℝ) ^ Fintype.card ι)⁻¹ := fun z ↦ by
      have h1η : 0 ≤ 1 - η := sub_nonneg.mpr h1
      have hpz : 0 ≤ (p z).toReal := ENNReal.toReal_nonneg
      positivity
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnn z), Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_pmf_toReal_eq_one, mul_one, Finset.sum_const, Finset.card_univ,
      card_bitstrings, nsmul_eq_mul]
    have hpow : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsum1 : (1 - η) + ((2 ^ Fintype.card ι : ℕ) : ℝ) *
        (η * ((2 : ℝ) ^ Fintype.card ι)⁻¹) = 1 := by
      push_cast
      field_simp [hpow]
      ring
    rw [hsum1, ENNReal.ofReal_one]

theorem depolarizingPMF_toReal (p : PMF (ι → ZMod 2)) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (z : ι → ZMod 2) :
    (depolarizingPMF p η h0 h1 z).toReal =
      (1 - η) * (p z).toReal + η * ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr h1
  have hpz : 0 ≤ (p z).toReal := ENNReal.toReal_nonneg
  have hnn : 0 ≤ (1 - η) * (p z).toReal + η * ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
  simp only [depolarizingPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]

theorem supportMass_depolarizingPMF (p : PMF (ι → ZMod 2)) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (S : Finset (ι → ZMod 2)) :
    supportMass (depolarizingPMF p η h0 h1) S =
      (1 - η) * supportMass p S + η * ((S.card : ℝ) / ((2 : ℝ) ^ Fintype.card ι)) := by
  rw [supportMass_eq, supportMass_eq]
  simp_rw [depolarizingPMF_toReal]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  ring

theorem supportMass_depolarizingPMF_stabilizer {ψ : QubitHilbert ι}
    (hψ : IsStabilizerState ψ) {r : ℕ} (hcard : (stateSupport ψ).card = 2 ^ r)
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    supportMass (depolarizingPMF (Cslib.Quantum.measure ψ ((isStabilizerState_iff ψ).mp hψ).1)
        η h0 h1) (stateSupport ψ) =
      (1 - η) + η * (2 : ℝ) ^ ((r : ℤ) - (Fintype.card ι : ℤ)) := by
  rw [supportMass_depolarizingPMF, supportMass_measure_self, mul_one, hcard, Nat.cast_pow,
    Nat.cast_ofNat, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]

end SupportMassFinite

/-! ### 1. Binomial distribution of the SSB count `N · s` -/

section BinomialLaw

variable {ι : Type*} [Fintype ι]

/-- **Binomial Point-Mass Formula for `N · s`** (`main.tex:247, 378, 414`): for `N` i.i.d. draws
from any bitstring PMF `p`, the count
`N · s = ssbCount S` assigns exact binomial probability
`(N.choose k) * q ^ k * (1 - q) ^ (N - k)` to each integer `k : ℕ`, where `q = supportMass p S`. -/
theorem ssbCount_pmf_apply (p : PMF (ι → ZMod 2)) (S : Finset (ι → ZMod 2)) :
    ∀ (N k : ℕ),
      ((Cslib.Probability.PMF.iid p N).map (ssbCount S)) k =
        ENNReal.ofReal ((N.choose k : ℝ) * (supportMass p S) ^ k *
          (1 - supportMass p S) ^ (N - k)) := by
  classical
  set q : ℝ := supportMass p S
  have hq0 : 0 ≤ q := supportMass_nonneg p S
  have hq1 : q ≤ 1 := supportMass_le_one p S
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hsum_S : (∑ z ∈ S, p z) = ENNReal.ofReal q := by
    rw [show q = ∑ z ∈ S, (p z).toReal from rfl,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun z _ ↦ (ENNReal.ofReal_toReal (p.apply_ne_top z)).symm
  have hsum_Sc : (∑ z ∈ Sᶜ, p z) = ENNReal.ofReal (1 - q) := by
    have hreal_compl : ∑ z ∈ Sᶜ, (p z).toReal = 1 - q := by
      have htot := sum_pmf_toReal_eq_one p
      rw [← Finset.sum_add_sum_compl S] at htot
      have hq_def : ∑ z ∈ S, (p z).toReal = q := rfl
      linarith
    rw [← hreal_compl, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun z _ ↦ (ENNReal.ofReal_toReal (p.apply_ne_top z)).symm
  intro N
  induction N with
  | zero =>
    intro k
    simp only [Cslib.Probability.PMF.iid, PMF.pure_map, ssbCount_eq, Finset.univ_eq_empty,
      Finset.sum_empty, PMF.pure_apply]
    cases k with
    | zero => simp
    | succ k => simp
  | succ N ih =>
    intro k
    have hstep :
        ((Cslib.Probability.PMF.iid p (N + 1)).map (ssbCount S)) k =
          ∑ z : ι → ZMod 2, p z *
            (((Cslib.Probability.PMF.iid p N).map (ssbCount S)).map
              (fun m ↦ (if z ∈ S then 1 else 0) + m)) k := by
      change ((p.bind fun a ↦ (Cslib.Probability.PMF.iid p N).map (Fin.cons a)).map
        (ssbCount S)) k = _
      rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      congr 1
      rw [PMF.map_comp, PMF.map_comp]
      have hfun : (ssbCount (N := N + 1) S) ∘ (Fin.cons (α := fun _ ↦ ι → ZMod 2) z) =
          (fun m ↦ (if z ∈ S then 1 else 0) + m) ∘ (ssbCount (N := N) S) := by
        funext rest
        simp only [Function.comp_apply, ssbCount_eq, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
      rw [hfun]
    rw [hstep, ← Finset.sum_add_sum_compl S]
    have hpart_S :
        (∑ z ∈ S, p z * (((Cslib.Probability.PMF.iid p N).map (ssbCount S)).map
          (fun m ↦ (if z ∈ S then 1 else 0) + m)) k) =
        ENNReal.ofReal q * (((Cslib.Probability.PMF.iid p N).map (ssbCount S)).map (1 + ·)) k := by
      have hcongr : ∀ z ∈ S,
          p z * (((Cslib.Probability.PMF.iid p N).map (ssbCount S)).map
            (fun m ↦ (if z ∈ S then 1 else 0) + m)) k =
          p z * (((Cslib.Probability.PMF.iid p N).map (ssbCount S)).map (1 + ·)) k := fun z hz ↦ by
        simp only [hz, ↓reduceIte]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hsum_S]
    have hpart_Sc :
        (∑ z ∈ Sᶜ, p z * (((Cslib.Probability.PMF.iid p N).map (ssbCount S)).map
          (fun m ↦ (if z ∈ S then 1 else 0) + m)) k) =
        ENNReal.ofReal (1 - q) * ((Cslib.Probability.PMF.iid p N).map (ssbCount S)) k := by
      have hcongr : ∀ z ∈ Sᶜ,
          p z * (((Cslib.Probability.PMF.iid p N).map (ssbCount S)).map
            (fun m ↦ (if z ∈ S then 1 else 0) + m)) k =
          p z * ((Cslib.Probability.PMF.iid p N).map (ssbCount S)) k := fun z hz ↦ by
        have hnot : z ∉ S := Finset.mem_compl.mp hz
        simp only [hnot, ↓reduceIte, zero_add]
        have hid : (fun m : ℕ ↦ m) = id := rfl
        rw [hid, PMF.map_id]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hsum_Sc]
    rw [hpart_S, hpart_Sc]
    cases k with
    | zero =>
      have h1z : (((Cslib.Probability.PMF.iid p N).map (ssbCount S)).map (1 + ·)) 0 = 0 := by
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun m ↦ by
          have hne : (0 : ℕ) ≠ 1 + m := by omega
          simp [hne]
      rw [h1z, mul_zero, zero_add, ih 0, ← ENNReal.ofReal_mul h1q]
      congr 1; simp [pow_succ']
    | succ k =>
      have hshift : (((Cslib.Probability.PMF.iid p N).map (ssbCount S)).map (1 + ·)) (k + 1) =
          ((Cslib.Probability.PMF.iid p N).map (ssbCount S)) k := by
        rw [PMF.map_apply, tsum_eq_single k]
        · simp [add_comm]
        · intro m hm
          have hne : k + 1 ≠ 1 + m := by omega
          simp [hne]
      rw [hshift, ih k, ih (k + 1), ← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul h1q]
      have hnn1 : 0 ≤ q * ((N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)) := by positivity
      have hnn2 : 0 ≤ (1 - q) * ((N.choose (k + 1) : ℝ) * q ^ (k + 1) *
          (1 - q) ^ (N - (k + 1))) := by positivity
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1
      by_cases hkN : k + 1 ≤ N
      · have hsub1 : N - k = (N - (k + 1)) + 1 := by omega
        have hsub2 : N + 1 - (k + 1) = N - k := by omega
        rw [hsub2, Nat.choose_succ_succ, Nat.cast_add, hsub1, pow_succ (1 - q) (N - (k + 1)),
          pow_succ q k]
        ring
      · by_cases hkeq : k = N
        · subst hkeq
          simp [pow_succ']
        · have hch1 : N.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hch2 : N.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hch3 : (N + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hch1, hch2, hch3]

/-- **Binomial Measure Law of `N · s`** (`main.tex:378, 414`):
`ssbCount S` has law `ProbabilityTheory.binomial N ⟨supportMass p S, ...⟩` under the i.i.d.
product probability measure `(Cslib.Probability.PMF.iid p N).toMeasure`. -/
theorem ssbCount_hasLaw_binomial (p : PMF (ι → ZMod 2))
    (S : Finset (ι → ZMod 2)) (N : ℕ) :
    ProbabilityTheory.HasLaw (ssbCount (N := N) S)
      (ProbabilityTheory.binomial N
        ⟨supportMass p S, ⟨supportMass_nonneg p S, supportMass_le_one p S⟩⟩)
      (Cslib.Probability.PMF.iid p N).toMeasure := by
  have hmeas : Measurable (ssbCount (N := N) S) := measurable_of_finite _
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [(Cslib.Probability.PMF.iid p N).toMeasure_map _ hmeas]
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    ProbabilityTheory.binomial_singleton, ssbCount_pmf_apply]

end BinomialLaw

/-! ### 2. Exact expectation and variance of the SSB statistic (Appendix A.2–A.4) -/

section MeanVariance

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma iid_toMeasure_eq_pi [Finite ι] (p : PMF (ι → ZMod 2)) (N : ℕ) :
    (Cslib.Probability.PMF.iid p N).toMeasure =
      Measure.pi (fun _ : Fin N ↦ p.toMeasure) := by
  refine Measure.ext_of_singleton fun v ↦ ?_
  rw [PMF.toMeasure_apply_singleton (Cslib.Probability.PMF.iid p N) v (measurableSet_singleton v),
    Measure.pi_singleton, Cslib.Probability.PMF.iid_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton p (v i) (measurableSet_singleton (v i))]

private lemma integral_supportIndicator (p : PMF (ι → ZMod 2)) (S : Finset (ι → ZMod 2)) :
    ∫ z, supportIndicator S z ∂p.toMeasure = supportMass p S := by
  classical
  rw [PMF.integral_eq_sum, supportMass_eq]
  have hsplit : (∑ z : ι → ZMod 2, (p z).toReal • supportIndicator S z) =
      ∑ z ∈ S, (p z).toReal • supportIndicator S z := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz ↦ ?_
    rw [supportIndicator_of_notMem hz, smul_zero]
  rw [hsplit]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [supportIndicator_of_mem hz, smul_eq_mul, mul_one]

private lemma variance_supportIndicator (p : PMF (ι → ZMod 2)) (S : Finset (ι → ZMod 2)) :
    ProbabilityTheory.variance (supportIndicator S) p.toMeasure =
      supportMass p S * (1 - supportMass p S) := by
  have hmem : MemLp (supportIndicator S) 2 p.toMeasure := MemLp.of_discrete
  rw [ProbabilityTheory.variance_eq_sub hmem, integral_supportIndicator]
  have hsq : (supportIndicator S) ^ 2 = supportIndicator S := by
    funext z
    simp only [Pi.pow_apply]
    by_cases hz : z ∈ S
    · rw [supportIndicator_of_mem hz, one_pow]
    · rw [supportIndicator_of_notMem hz, zero_pow two_ne_zero]
  rw [hsq, integral_supportIndicator]
  ring

/-- **General Mean and Variance of the SSB Statistic** (Section 5.1 & Appendix A.4,
`main.tex:256-259, 421-428`):
for `N > 0` i.i.d. draws from any bitstring distribution `p`, letting `q = supportMass p S`,
`𝔼[s] = q` and `Var(s) = q (1 - q) / N`. -/
theorem ssbStatistic_general_mean_variance (p : PMF (ι → ZMod 2))
    (S : Finset (ι → ZMod 2)) {N : ℕ} (hN : 0 < N) :
    let μ := (Cslib.Probability.PMF.iid p N).toMeasure
    (∫ samples, ssbStatistic S samples ∂μ = supportMass p S) ∧
    (ProbabilityTheory.variance (ssbStatistic S) μ =
      supportMass p S * (1 - supportMass p S) / (N : ℝ)) := by
  intro μ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hstat : ssbStatistic S =
      fun samples : Fin N → (ι → ZMod 2) ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, supportIndicator S (samples i) := by
    funext samples
    exact ssbStatistic_eq S samples
  have hcoord_int : ∀ i : Fin N,
      ∫ samples, supportIndicator S (samples i) ∂μ = supportMass p S := by
    intro i
    have hmap : (Cslib.Probability.PMF.iid p N).map (fun samples : Fin N → (ι → ZMod 2) ↦
        samples i) = p := by
      rw [← Cslib.Probability.PMF.piFin_const, Cslib.Probability.PMF.piFin_map_eval]
    have hmeas_eval : Measurable (fun samples : Fin N → (ι → ZMod 2) ↦ samples i) :=
      measurable_of_finite _
    have hmeas_ind : AEStronglyMeasurable (supportIndicator S) (μ.map (fun s ↦ s i)) :=
      (measurable_of_finite _).aestronglyMeasurable
    have hpush : ∫ z, supportIndicator S z ∂(μ.map (fun s ↦ s i)) =
        ∫ samples, supportIndicator S (samples i) ∂μ :=
      integral_map hmeas_eval.aemeasurable hmeas_ind
    rw [← hpush, show μ.map (fun s ↦ s i) = p.toMeasure from by
      rw [(Cslib.Probability.PMF.iid p N).toMeasure_map _ hmeas_eval, hmap]]
    exact integral_supportIndicator p S
  constructor
  · rw [hstat, integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ Integrable.of_finite)]
    simp_rw [hcoord_int]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hN_ne]
  · rw [hstat, ProbabilityTheory.variance_const_mul,
      show μ = Measure.pi (fun _ : Fin N ↦ p.toMeasure) from iid_toMeasure_eq_pi p N]
    have hsum_fn : (fun samples : Fin N → (ι → ZMod 2) ↦
          ∑ i : Fin N, supportIndicator S (samples i)) =
        ∑ i : Fin N, fun samples : Fin N → (ι → ZMod 2) ↦ supportIndicator S (samples i) := by
      funext samples
      simp only [Finset.sum_apply]
    rw [hsum_fn, ProbabilityTheory.variance_sum_pi (fun _ ↦ MemLp.of_discrete)]
    simp_rw [variance_supportIndicator]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]

/-- **Ideal SSB Completeness (Deterministic)** (Section 5.1 & Appendix A.2,
`main.tex:235, 357`): if every observed sample lies in `S`, then
`s = 1` for every `N > 0`. -/
theorem ssbStatistic_ideal {N : ℕ} (hN : 0 < N) (S : Finset (ι → ZMod 2))
    (samples : Fin N → (ι → ZMod 2)) (hall : ∀ i, samples i ∈ S) :
    ssbStatistic S samples = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [ssbStatistic_eq]
  have hsum : (∑ i : Fin N, supportIndicator S (samples i)) = (N : ℝ) := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), supportIndicator S (samples i) = 1 :=
      fun i _ ↦ supportIndicator_of_mem (hall i)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsum, inv_mul_cancel₀ hN_ne]

/-- **Ideal SSB Completeness (Distributional)** (`main.tex:235, 352-358`):
under `N > 0` i.i.d. computational-basis measurements of any unit state `ψ`, `s = 1` almost surely,
with expectation `1` and variance `0`. -/
theorem ssbStatistic_ideal_mean_variance [DecidableEq ι] (ψ : QubitHilbert ι) (hψ : ‖ψ‖ = 1)
    {N : ℕ} (hN : 0 < N) :
    let μ := (Cslib.Probability.PMF.iid (Cslib.Quantum.measure ψ hψ) N).toMeasure
    (∀ᵐ samples ∂μ, ssbStatistic (stateSupport ψ) samples = 1) ∧
    (∫ samples, ssbStatistic (stateSupport ψ) samples ∂μ = 1) ∧
    (ProbabilityTheory.variance (ssbStatistic (stateSupport ψ)) μ = 0) := by
  intro μ
  have hmv := ssbStatistic_general_mean_variance (Cslib.Quantum.measure ψ hψ) (stateSupport ψ) hN
  rw [supportMass_measure_self ψ hψ] at hmv
  refine ⟨?_, hmv.1, by rw [hmv.2]; ring⟩
  rw [ae_iff]
  have hsub : { samples : Fin N → (ι → ZMod 2) | ¬ ssbStatistic (stateSupport ψ) samples = 1 } ⊆
      ((Cslib.Probability.PMF.iid (Cslib.Quantum.measure ψ hψ) N).support)ᶜ := by
    intro samples hnot hmem
    apply hnot
    apply ssbStatistic_ideal hN
    intro i
    have hsupp := (Cslib.Probability.PMF.mem_support_piFin_iff _ samples).mp
      (by rwa [Cslib.Probability.PMF.piFin_const]) i
    rw [PMF.mem_support_iff, Cslib.Quantum.measure_apply] at hsupp
    rw [mem_stateSupport_iff]
    intro h0
    apply hsupp
    simp [h0]
  have hdisj : Disjoint (Cslib.Probability.PMF.iid (Cslib.Quantum.measure ψ hψ) N).support
      { samples | ¬ ssbStatistic (stateSupport ψ) samples = 1 } :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hsub h2 h1
  exact (PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet).mpr hdisj

/-- **Uninformed Random-Sampling SSB Mean and Variance** (Section 5.1 & Appendix A.3,
`main.tex:241-246, 365-388`):
for a support `S` of cardinality `2^r` and `N > 0` independent uniformly random bitstrings,
`𝔼_rand[s] = 2^{r - n}` and `Var_rand(s) = 2^{r - n}(1 - 2^{r - n}) / N`. -/
theorem ssbStatistic_uniform_random [DecidableEq ι] {S : Finset (ι → ZMod 2)} {r : ℕ}
    (hcard : S.card = 2 ^ r) {N : ℕ} (hN : 0 < N) :
    let q : ℝ := (2 : ℝ) ^ ((r : ℤ) - (Fintype.card ι : ℤ))
    let μ := (Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype (ι → ZMod 2)) N).toMeasure
    (∫ samples, ssbStatistic S samples ∂μ = q) ∧
    (ProbabilityTheory.variance (ssbStatistic S) μ = q * (1 - q) / (N : ℝ)) := by
  intro q μ
  have hmv := ssbStatistic_general_mean_variance
    (Cslib.Probability.PMF.uniformOfFintype (ι → ZMod 2)) S hN
  rw [supportMass_uniform_of_card_eq_two_pow hcard] at hmv
  exact hmv

/-- **Codimension-One (`r = n - 1`) Random Baseline** (Section 5.1 & Appendix A.3,
`main.tex:247, 390`): when `n ≥ 1` and `|S| = 2^{n - 1}`, uniformly random sampling has
`𝔼_rand[s] = 1 / 2`, `Var_rand(s) = 1 / (4 N)`, and standard deviation `1 / (2 √N)`. -/
theorem ssbStatistic_uniform_codim_one [DecidableEq ι] (hn : 1 ≤ Fintype.card ι)
    {S : Finset (ι → ZMod 2)} (hcard : S.card = 2 ^ (Fintype.card ι - 1))
    {N : ℕ} (hN : 0 < N) :
    let μ := (Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype (ι → ZMod 2)) N).toMeasure
    (∫ samples, ssbStatistic S samples ∂μ = 1 / 2) ∧
    (ProbabilityTheory.variance (ssbStatistic S) μ = 1 / (4 * (N : ℝ))) ∧
    (Real.sqrt (ProbabilityTheory.variance (ssbStatistic S) μ) = 1 / (2 * Real.sqrt (N : ℝ))) := by
  intro μ
  have hrand := ssbStatistic_uniform_random hcard hN
  have hexp : (((Fintype.card ι - 1 : ℕ) : ℤ) - (Fintype.card ι : ℤ)) = -1 := by omega
  have hq : (2 : ℝ) ^ (((Fintype.card ι - 1 : ℕ) : ℤ) - (Fintype.card ι : ℤ)) = 1 / 2 := by
    rw [hexp, zpow_neg_one, one_div]
  rw [hq] at hrand
  have hvar : ProbabilityTheory.variance (ssbStatistic S) μ = 1 / (4 * (N : ℝ)) := by
    rw [hrand.2]; ring
  refine ⟨hrand.1, hvar, ?_⟩
  rw [hvar, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4]

/-- **Depolarizing-Noise SSB Mean and Variance** (Section 5.1 & Appendix A.4,
`main.tex:251-255, 396-419`):
for a pure stabilizer state `ψ` with `|stateSupport ψ| = 2^r`, depolarizing strength
`0 ≤ η ≤ 1`, and `N > 0` i.i.d. samples from `p_η = (1 - η) p_C + η · 2^{-n}`, letting
`q_η = (1 - η) + η · 2^{r - n}`, we have `𝔼_η[s] = q_η` and `Var_η(s) = q_η (1 - q_η) / N`. -/
theorem ssbStatistic_depolarizing [DecidableEq ι] {ψ : QubitHilbert ι}
    (hψ : IsStabilizerState ψ) {r : ℕ} (hcard : (stateSupport ψ).card = 2 ^ r)
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) {N : ℕ} (hN : 0 < N) :
    let qη : ℝ := (1 - η) + η * (2 : ℝ) ^ ((r : ℤ) - (Fintype.card ι : ℤ))
    let pη := depolarizingPMF (Cslib.Quantum.measure ψ ((isStabilizerState_iff ψ).mp hψ).1)
      η h0 h1
    let μ := (Cslib.Probability.PMF.iid pη N).toMeasure
    (∫ samples, ssbStatistic (stateSupport ψ) samples ∂μ = qη) ∧
    (ProbabilityTheory.variance (ssbStatistic (stateSupport ψ)) μ =
      qη * (1 - qη) / (N : ℝ)) := by
  intro qη pη μ
  have hmv := ssbStatistic_general_mean_variance pη (stateSupport ψ) hN
  rw [supportMass_depolarizingPMF_stabilizer hψ hcard η h0 h1] at hmv
  exact hmv

end MeanVariance

end Papers.arxiv_2608_15963
