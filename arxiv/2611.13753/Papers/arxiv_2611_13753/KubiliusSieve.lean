module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import PaperLib.NumberTheory.Sieve.BrunPureSieve
public import PaperLib.NumberTheory.Sieve.CombinatorialSieve
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Geometric
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Kubilius Total-Variation Approximation and Expectation Transfer

Formalizes the integer Kubilius total-variation estimate for the prime-valuation vector
$(v_p(n) : p \le y)$ under the uniform integer measure $\mathbb{P}_x$ against the independent
geometric model, its specialization to $y(x) = x^{1/\log_3 x}$, the asymptotic smallness
corollaries, pushforward to the independent Bernoulli indicator model, and bounded-statistic
expectation transfer under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory ArithmeticFunction
open scoped BigOperators ENNReal Topology unitInterval

namespace MeasureTheory

/-- Expectation transfer across probability measures: for any bounded nonnegative measurable
function `0 ≤ f ω ≤ M`, `|∫ f dμ - ∫ f dν| ≤ M * (tvDist μ ν / 2)`. -/
theorem abs_integral_sub_integral_le_mul_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfM : ∀ ω, f ω ≤ M) :
    |∫ ω, f ω ∂μ - ∫ ω, f ω ∂ν| ≤ M * (tvDist μ ν / 2) := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hμ_int : Integrable f μ :=
    Integrable.of_mem_Icc 0 M hf.aemeasurable (Eventually.of_forall fun ω ↦ ⟨hf0 ω, hfM ω⟩)
  have hν_int : Integrable f ν :=
    Integrable.of_mem_Icc 0 M hf.aemeasurable (Eventually.of_forall fun ω ↦ ⟨hf0 ω, hfM ω⟩)
  have hmass : ν.real s - μ.real s = μ.real sᶜ - ν.real sᶜ := by
    have h1 := measureReal_add_measureReal_compl (μ := μ) hs.measurableSet
    have h2 := measureReal_add_measureReal_compl (μ := ν) hs.measurableSet
    have hu1 : μ.real Set.univ = 1 := by simp [Measure.real_def]
    have hu2 : ν.real Set.univ = 1 := by simp [Measure.real_def]
    linarith
  have htv_half : ν.real s - μ.real s = tvDist μ ν / 2 := by linarith [hs.tvDist_eq]
  have htv_half' : μ.real sᶜ - ν.real sᶜ = tvDist μ ν / 2 := hmass ▸ htv_half
  have hfin1 : IsFiniteMeasure (ν.restrict s - μ.restrict s) :=
    isFiniteMeasure_of_le (ν.restrict s) Measure.sub_le
  have hfin2 : IsFiniteMeasure (μ.restrict sᶜ - ν.restrict sᶜ) :=
    isFiniteMeasure_of_le (μ.restrict sᶜ) Measure.sub_le
  have hint1 : Integrable f (ν.restrict s - μ.restrict s) :=
    Integrable.of_mem_Icc 0 M hf.aemeasurable (Eventually.of_forall fun ω ↦ ⟨hf0 ω, hfM ω⟩)
  have hint2 : Integrable f (μ.restrict sᶜ - ν.restrict sᶜ) :=
    Integrable.of_mem_Icc 0 M hf.aemeasurable (Eventually.of_forall fun ω ↦ ⟨hf0 ω, hfM ω⟩)
  have hdiff_s : ∫ ω in s, f ω ∂ν - ∫ ω in s, f ω ∂μ =
      ∫ ω, f ω ∂(ν.restrict s - μ.restrict s) := by
    have hadd := integral_add_measure hint1 (hμ_int.integrableOn (s := s))
    rw [Measure.sub_add_cancel_of_le hs.le_on] at hadd; linarith
  have hdiff_sc : ∫ ω in sᶜ, f ω ∂μ - ∫ ω in sᶜ, f ω ∂ν =
      ∫ ω, f ω ∂(μ.restrict sᶜ - ν.restrict sᶜ) := by
    have hadd := integral_add_measure hint2 (hν_int.integrableOn (s := sᶜ))
    rw [Measure.sub_add_cancel_of_le hs.ge_on_compl] at hadd; linarith
  have hbound1 : 0 ≤ ∫ ω, f ω ∂(ν.restrict s - μ.restrict s) ∧
      ∫ ω, f ω ∂(ν.restrict s - μ.restrict s) ≤ M * (tvDist μ ν / 2) := by
    refine ⟨integral_nonneg hf0, ?_⟩
    have hle := integral_mono hint1 (integrable_const M) hfM
    rw [integral_const, smul_eq_mul, Measure.real_def,
      Measure.sub_apply MeasurableSet.univ hs.le_on,
      ENNReal.toReal_sub_of_le (hs.le_on .univ) (measure_ne_top _ _),
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, ← Measure.real_def,
      ← Measure.real_def, htv_half, mul_comm] at hle
    exact hle
  have hbound2 : 0 ≤ ∫ ω, f ω ∂(μ.restrict sᶜ - ν.restrict sᶜ) ∧
      ∫ ω, f ω ∂(μ.restrict sᶜ - ν.restrict sᶜ) ≤ M * (tvDist μ ν / 2) := by
    refine ⟨integral_nonneg hf0, ?_⟩
    have hle := integral_mono hint2 (integrable_const M) hfM
    rw [integral_const, smul_eq_mul, Measure.real_def,
      Measure.sub_apply MeasurableSet.univ hs.ge_on_compl,
      ENNReal.toReal_sub_of_le (hs.ge_on_compl .univ) (measure_ne_top _ _),
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, ← Measure.real_def,
      ← Measure.real_def, htv_half', mul_comm] at hle
    exact hle
  have hsplit : ∫ ω, f ω ∂μ - ∫ ω, f ω ∂ν =
      (∫ ω in sᶜ, f ω ∂μ - ∫ ω in sᶜ, f ω ∂ν) -
        (∫ ω in s, f ω ∂ν - ∫ ω in s, f ω ∂μ) := by
    rw [← integral_add_compl hs.measurableSet hμ_int,
      ← integral_add_compl hs.measurableSet hν_int]; ring
  rw [hsplit, hdiff_s, hdiff_sc, abs_le]
  exact ⟨by linarith, by linarith⟩

lemma tvDist_map_le_of_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  have hμf : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›
  have hνf : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›
  refine ENNReal.toReal_mono (etvDist_ne_top μ ν) ?_
  rw [etvDist_eq_two_mul_iSup_sub (by simp), etvDist_eq_two_mul_iSup_sub (by simp)]
  refine mul_le_mul_right (iSup₂_le fun A hA ↦ ?_) 2
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ μ B - ν B) (f ⁻¹' A) (hf hA)

end MeasureTheory

namespace ProbabilityTheory

/-- Kubilius total-variation distance
`δ_x(y) = d_TV((v_p(n) : p ≤ y), (G_p : p ≤ y))`. -/
noncomputable def kubiliusTV (x y : ℝ) : ℝ :=
  tvDist ((unifIntMeasure x).map (primeValVec y)) (geomPrimeMeasure y) / 2

lemma kubiliusTV_def (x y : ℝ) :
    kubiliusTV x y = tvDist ((unifIntMeasure x).map (primeValVec y)) (geomPrimeMeasure y) / 2 :=
  rfl

lemma kubiliusTV_nonneg (x y : ℝ) : 0 ≤ kubiliusTV x y :=
  div_nonneg tvDist_nonneg zero_le_two

lemma kubiliusTV_le_one (x y : ℝ) : kubiliusTV x y ≤ 1 := by
  rw [kubiliusTV_def]
  have hm : Measurable (primeValVec y) := measurable_of_countable _
  have hprob : IsProbabilityMeasure ((unifIntMeasure x).map (primeValVec y)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h := tvDist_le_add (μ := (unifIntMeasure x).map (primeValVec y)) (ν := geomPrimeMeasure y)
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one] at h
  linarith

lemma primeOneSubInvUnitInterval_ne_zero {p : ℕ} (hp : p.Prime) :
    primeOneSubInvUnitInterval p ≠ 0 := by
  intro h0
  have hval : (primeOneSubInvUnitInterval p : ℝ) = 0 := congrArg Subtype.val h0
  rw [primeOneSubInvUnitInterval_coe] at hval
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith [one_div_le_one_div_of_le two_pos hp2]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Integer reconstructed from a finite vector of prime valuations `(v_p : p ≤ y)`:
`∏_{p ≤ y} p^{v_p}`. -/
noncomputable def valProd (y : ℝ) (v : ↥(Nat.primesLE ⌊y⌋₊) → ℕ) : ℕ :=
  ∏ p : ↥(Nat.primesLE ⌊y⌋₊), p.1 ^ v p

lemma valProd_pos (y : ℝ) (v : ↥(Nat.primesLE ⌊y⌋₊) → ℕ) : 0 < valProd y v :=
  Finset.prod_pos fun p _ ↦ pow_pos (Nat.prime_of_mem_primesLE p.2).pos _

private lemma factorization_valProd_of_mem {y : ℝ} (v : ↥(Nat.primesLE ⌊y⌋₊) → ℕ)
    {q : ℕ} (hq : q ∈ Nat.primesLE ⌊y⌋₊) :
    (valProd y v).factorization q = v ⟨q, hq⟩ := by
  classical
  have hgen : ∀ S : Finset ↥(Nat.primesLE ⌊y⌋₊),
      (∏ p ∈ S, p.1 ^ v p).factorization q = ∑ p ∈ S, v p * p.1.factorization q := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert p S hpS ih =>
      have hp0 : p.1 ^ v p ≠ 0 := pow_ne_zero _ (Nat.prime_of_mem_primesLE p.2).ne_zero
      have hS0 : ∏ r ∈ S, r.1 ^ v r ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (Nat.prime_of_mem_primesLE r.2).ne_zero
      rw [Finset.prod_insert hpS, Nat.factorization_mul hp0 hS0, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ih, Finset.sum_insert hpS]
  rw [valProd, hgen, Finset.sum_eq_single ⟨q, hq⟩]
  · rw [(Nat.prime_of_mem_primesLE hq).factorization_self, mul_one]
  · intro p _ hp
    have hne : q ≠ p.1 := fun h ↦ hp (Subtype.ext h.symm)
    rw [(Nat.prime_of_mem_primesLE p.2).factorization, Finsupp.single_eq_of_ne hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma primeFactors_valProd_subset (y : ℝ) (v : ↥(Nat.primesLE ⌊y⌋₊) → ℕ) :
    (valProd y v).primeFactors ⊆ Nat.primesLE ⌊y⌋₊ := by
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases (Prime.dvd_finsetProd_iff hqp.prime _).mp (Nat.dvd_of_mem_primeFactors hq) with
    ⟨p, _, hqp_pow⟩
  exact ((Nat.prime_dvd_prime_iff_eq hqp (Nat.prime_of_mem_primesLE p.2)).mp
    (hqp.dvd_of_dvd_pow hqp_pow)) ▸ p.2

lemma valProd_primeValVec_eq {y : ℝ} {m : ℕ} (hm0 : m ≠ 0)
    (hm : m.primeFactors ⊆ Nat.primesLE ⌊y⌋₊) : valProd y (primeValVec y m) = m := by
  refine Nat.eq_of_factorization_eq (valProd_pos y _).ne' hm0 fun q ↦ ?_
  by_cases hq : q ∈ Nat.primesLE ⌊y⌋₊
  · rw [factorization_valProd_of_mem _ hq, primeValVec_apply]
  · by_cases hqp : q.Prime
    · have hq1 : ¬ q ∣ valProd y (primeValVec y m) := fun hdvd ↦ hq
        (primeFactors_valProd_subset y _ (Nat.mem_primeFactors.mpr
          ⟨hqp, hdvd, (valProd_pos y _).ne'⟩))
      have hq2 : ¬ q ∣ m := fun hdvd ↦ hq (hm (Nat.mem_primeFactors.mpr ⟨hqp, hdvd, hm0⟩))
      rw [Nat.factorization_eq_zero_of_not_dvd hq1, Nat.factorization_eq_zero_of_not_dvd hq2]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hqp,
        Nat.factorization_eq_zero_of_not_prime _ hqp]

private lemma primeValVec_valProd_eq (y : ℝ) (v : ↥(Nat.primesLE ⌊y⌋₊) → ℕ) :
    primeValVec y (valProd y v) = v := by
  ext ⟨q, hq⟩; exact factorization_valProd_of_mem v hq

lemma geomPrimeMeasure_real_singleton (y : ℝ) (v : ↥(Nat.primesLE ⌊y⌋₊) → ℕ) :
    (geomPrimeMeasure y).real {v} =
      (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))) / (valProd y v : ℝ) := by
  have hpi : ({v} : Set (↥(Nat.primesLE ⌊y⌋₊) → ℕ)) = Set.univ.pi fun p ↦ {v p} := by
    ext w; simp [funext_iff]
  rw [Measure.real_def, hpi, geomPrimeMeasure_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hfac : ∀ p : ↥(Nat.primesLE ⌊y⌋₊),
      ((geometricMeasure (primeOneSubInvUnitInterval p.1) {v p}).toReal) =
        (1 - 1 / (p.1 : ℝ)) * ((p.1 : ℝ) ^ (v p))⁻¹ := by
    intro p
    rw [← Measure.real_def, geometricMeasure_real_singleton
      (primeOneSubInvUnitInterval_ne_zero (Nat.prime_of_mem_primesLE p.2)) (v p)]
    simp [primeOneSubInvUnitInterval_coe, one_div, inv_pow, mul_comm]
  simp_rw [hfac, Finset.prod_mul_distrib]
  rw [Finset.prod_inv_distrib]
  have hprod1 : (∏ p : ↥(Nat.primesLE ⌊y⌋₊), (1 - 1 / (p.1 : ℝ))) =
      ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) :=
    Finset.prod_coe_sort (Nat.primesLE ⌊y⌋₊) (fun p ↦ (1 - 1 / (p : ℝ)))
  have hprod2 : (∏ p : ↥(Nat.primesLE ⌊y⌋₊), (p.1 : ℝ) ^ v p) = (valProd y v : ℝ) := by
    rw [valProd, Nat.cast_prod]; exact Finset.prod_congr rfl fun p _ ↦ by push_cast; rfl
  rw [hprod1, hprod2, div_eq_mul_inv]

lemma map_unifIntMeasure_real_singleton {x y : ℝ} (hx : 1 ≤ x)
    (v : ↥(Nat.primesLE ⌊y⌋₊) → ℕ) :
    ((unifIntMeasure x).map (primeValVec y)).real {v} =
      Nat.siftedSeqSum (fun _ ↦ 1) (⌊x⌋₊ / valProd y v) (Nat.siftingPrimeProd ∅ y) /
        (⌊x⌋₊ : ℝ) := by
  classical
  have hm : Measurable (primeValVec y) := measurable_of_countable _
  rw [Measure.real_def, Measure.map_apply hm (measurableSet_singleton v), ← Measure.real_def,
    measureReal_unifIntMeasure hx]
  congr 1
  set m := valProd y v; set P := Nat.siftingPrimeProd ∅ y
  have hm_pos : 0 < m := valProd_pos y v
  have hmdvd_of_eq : ∀ {n : ℕ}, 1 ≤ n → primeValVec y n = v → m ∣ n := by
    intro n hn hnv
    rw [← Nat.factorization_le_iff_dvd hm_pos.ne' (by omega)]
    intro p
    by_cases hp : p ∈ Nat.primesLE ⌊y⌋₊
    · rw [factorization_valProd_of_mem v hp]; exact le_of_eq (congrFun hnv ⟨p, hp⟩).symm
    · by_cases hqp : p.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hp (primeFactors_valProd_subset y v
          (Nat.mem_primeFactors.mpr ⟨hqp, hdvd, hm_pos.ne'⟩))]
        exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime m hqp]; exact Nat.zero_le _
  have hbij : ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ primeValVec y ⁻¹' {v})).card =
      ((Finset.Icc 1 (⌊x⌋₊ / m)).filter (fun k ↦ Nat.gcd k P = 1)).card := by
    refine Finset.card_bij (fun n _ ↦ n / m) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnv⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hnv
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hmdvd : m ∣ n := hmdvd_of_eq hn1 hnv
      have hk1 : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd hn1 hmdvd) hm_pos
      have hk_ne : n / m ≠ 0 := by omega
      have hgcd : Nat.gcd (n / m) P = 1 := by
        refine Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_of_dvd fun p hp hpk hpP ↦ ?_)
        have hp_mem : p ∈ Nat.primesLE ⌊y⌋₊ := by
          simpa using (Nat.dvd_siftingPrimeProd_iff_of_prime hp).mp hpP
        have hsum : n.factorization p = m.factorization p + (n / m).factorization p := by
          rw [← Nat.mul_div_cancel' hmdvd, Nat.factorization_mul hm_pos.ne' hk_ne]
          simp [Nat.mul_div_cancel' hmdvd]
        have hvn : n.factorization p = v ⟨p, hp_mem⟩ := congrFun hnv ⟨p, hp_mem⟩
        have hvm : m.factorization p = v ⟨p, hp_mem⟩ := factorization_valProd_of_mem v hp_mem
        have hkf0 : (n / m).factorization p = 0 := by omega
        exact absurd ((hp.dvd_iff_one_le_factorization hk_ne).mp hpk) (by omega)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk1, Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩, hgcd⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := hmdvd_of_eq (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
        (Finset.mem_filter.mp hn₁).2
      have h2 := hmdvd_of_eq (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
        (Finset.mem_filter.mp hn₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkI, hgcd⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
      refine ⟨m * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm_pos hk1,
        mul_comm k m ▸ (Nat.le_div_iff_mul_le hm_pos).mp (Finset.mem_Icc.mp hkI).2⟩, ?_⟩,
        Nat.mul_div_cancel_left k hm_pos⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff]; ext ⟨p, hp⟩
      rw [primeValVec_apply, Nat.factorization_mul hm_pos.ne' (by omega), Finsupp.coe_add,
        Pi.add_apply, factorization_valProd_of_mem v hp]
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
      have hpP : p ∣ P := (Nat.dvd_siftingPrimeProd_iff_of_prime hp_prime).mpr (by simpa using hp)
      rw [Nat.factorization_eq_zero_of_not_dvd fun hpk ↦
        hp_prime.not_dvd_one (hgcd ▸ Nat.dvd_gcd hpk hpP), add_zero]
  rw [hbij, Nat.siftedSeqSum_def]; simp

lemma measureReal_finset_eq_sum {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (ρ : Measure V) [IsProbabilityMeasure ρ] (G : Finset V) :
    ρ.real (G : Set V) = ∑ v ∈ G, ρ.real {v} := by
  classical
  induction G using Finset.induction with
  | empty => simp
  | insert a G ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measureReal_union (Set.disjoint_singleton_left.mpr (by simpa using ha)) G.measurableSet,
      Finset.sum_insert ha, ih]

private lemma one_sub_sum_finset_eq_compl {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (ρ : Measure V) [IsProbabilityMeasure ρ] (G : Finset V) :
    1 - ∑ v ∈ G, ρ.real {v} = ρ.real ((G : Set V)ᶜ) := by
  have h1 := measureReal_add_measureReal_compl (μ := ρ) G.measurableSet
  have hu : ρ.real Set.univ = 1 := by simp [Measure.real_def]
  rw [measureReal_finset_eq_sum] at h1; linarith

lemma tvDist_half_le_sum_good_add_bad {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (μ ν : Measure V) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (G : Finset V) :
    tvDist μ ν / 2 ≤ (∑ v ∈ G, |μ.real {v} - ν.real {v}|) + (1 - ∑ v ∈ G, ν.real {v}) := by
  have htv := tvDist_eq_tsum_abs_singleton (μ := μ) (ν := ν)
  have hsum := summable_abs_measureReal_singleton_sub (μ := μ) (ν := ν)
  have hsplit := hsum.sum_add_tsum_compl (s := G)
  have htsum_tot : ∀ (ρ : Measure V) [IsProbabilityMeasure ρ],
      (∑ v ∈ G, ρ.real {v}) + (∑' v : ↥((G : Set V)ᶜ), ρ.real {v.1}) = 1 := by
    intro ρ _
    have hsρ : Summable (fun v : V ↦ ρ.real {v}) := by
      have := summable_abs_measureReal_singleton_sub (μ := ρ) (ν := 0)
      simpa [abs_of_nonneg measureReal_nonneg] using this
    rw [hsρ.sum_add_tsum_compl (s := G)]
    have h1 := tvDist_eq_tsum_abs_singleton (μ := ρ) (ν := 0)
    rw [tvDist_zero_right] at h1
    simp only [Measure.real_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero,
      abs_of_nonneg ENNReal.toReal_nonneg, measure_univ, ENNReal.toReal_one] at h1
    exact h1.symm
  have hcompl : (∑' v : ↥((G : Set V)ᶜ), |μ.real {v.1} - ν.real {v.1}|) ≤
      (∑' v : ↥((G : Set V)ᶜ), μ.real {v.1}) + (∑' v : ↥((G : Set V)ᶜ), ν.real {v.1}) := by
    have hsμ : Summable (fun v : V ↦ μ.real {v}) := by
      have := summable_abs_measureReal_singleton_sub (μ := μ) (ν := 0)
      simpa [abs_of_nonneg measureReal_nonneg] using this
    have hsν : Summable (fun v : V ↦ ν.real {v}) := by
      have := summable_abs_measureReal_singleton_sub (μ := ν) (ν := 0)
      simpa [abs_of_nonneg measureReal_nonneg] using this
    have hs1 : Summable (fun v : ↥((G : Set V)ᶜ) ↦ μ.real {v.1}) := hsμ.subtype (· ∈ (G : Set V)ᶜ)
    have hs2 : Summable (fun v : ↥((G : Set V)ᶜ) ↦ ν.real {v.1}) := hsν.subtype (· ∈ (G : Set V)ᶜ)
    rw [← hs1.tsum_add hs2]
    exact Summable.tsum_le_tsum (fun v ↦ (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]))
      (hsum.subtype _) (hs1.add hs2)
  have hdiff : (∑ v ∈ G, ν.real {v}) - (∑ v ∈ G, μ.real {v}) ≤
      ∑ v ∈ G, |μ.real {v} - ν.real {v}| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun v _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
  linarith [htv, hsplit, hcompl, htsum_tot μ, htsum_tot ν, hdiff]

private lemma sum_rpow_primes_sub_one_div_le {y δ : ℝ} (hy : 2 ≤ y) (hδ0 : 0 ≤ δ) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊, ((p : ℝ) ^ δ - 1) / (p : ℝ) ≤
      δ * y ^ δ * (Real.log y + 7) := by
  have hy0 : 0 < y := by linarith
  have hmert := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hy)).2
  have hterm : ∀ p ∈ Nat.primesLE ⌊y⌋₊, ((p : ℝ) ^ δ - 1) / (p : ℝ) ≤
      δ * y ^ δ * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    have hp_le : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp (Nat.le_of_mem_primesLE hp)
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
      exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
    have hexp_bound : Real.exp (δ * Real.log (p : ℝ)) - 1 ≤
        (δ * Real.log (p : ℝ)) * Real.exp (δ * Real.log (p : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(δ * Real.log (p : ℝ))))
        (Real.exp_nonneg (δ * Real.log (p : ℝ)))
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
    have hrpow : (p : ℝ) ^ δ = Real.exp (δ * Real.log (p : ℝ)) := by
      rw [Real.rpow_def_of_pos hp_pos, mul_comm]
    have hexp_le_y : Real.exp (δ * Real.log (p : ℝ)) ≤ y ^ δ :=
      hrpow ▸ Real.rpow_le_rpow hp_pos.le hp_le hδ0
    have hnum : (p : ℝ) ^ δ - 1 ≤ δ * y ^ δ * Real.log (p : ℝ) := by
      rw [hrpow]
      exact hexp_bound.trans ((mul_le_mul_of_nonneg_left hexp_le_y
        (mul_nonneg hδ0 hlogp)).trans_eq (by ring))
    rw [div_le_iff₀ hp_pos]
    calc (p : ℝ) ^ δ - 1 ≤ δ * y ^ δ * Real.log (p : ℝ) := hnum
      _ = δ * y ^ δ * (Real.log (p : ℝ) / (p : ℝ)) * (p : ℝ) := by field_simp
  calc ∑ p ∈ Nat.primesLE ⌊y⌋₊, ((p : ℝ) ^ δ - 1) / (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, δ * y ^ δ * (Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
    _ = δ * y ^ δ * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ δ * y ^ δ * (Real.log y + 7) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hδ0 (Real.rpow_nonneg hy0.le _))

private lemma valProd_rpow_eq_prod (y δ : ℝ) :
    (fun v : ↥(Nat.primesLE ⌊y⌋₊) → ℕ ↦ (valProd y v : ℝ) ^ δ) =
      fun v ↦ ∏ p : ↥(Nat.primesLE ⌊y⌋₊), ((p.1 : ℝ) ^ δ) ^ v p := by
  ext v
  rw [valProd, Nat.cast_prod, finset_prod_rpow _ _ (fun _ _ ↦ by positivity)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_; push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]

private lemma integrable_valProd_rpow_geom {y δ : ℝ} (hδ1 : δ < 1) :
    Integrable (fun v ↦ (valProd y v : ℝ) ^ δ) (geomPrimeMeasure y) := by
  rw [valProd_rpow_eq_prod, geomPrimeMeasure_def]
  refine Integrable.fintype_prod_dep fun p ↦ ?_
  have hp_prime : p.1.Prime := Nat.prime_of_mem_primesLE p.2
  have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp_prime.two_le
  have hp_pos : (0 : ℝ) < p.1 := by linarith
  rw [integrable_geometricMeasure_iff (primeOneSubInvUnitInterval_ne_zero hp_prime)]
  have h1sub : (1 - (primeOneSubInvUnitInterval p.1 : ℝ)) = 1 / (p.1 : ℝ) := by
    rw [primeOneSubInvUnitInterval_coe]; ring
  have hcoe : (primeOneSubInvUnitInterval p.1 : ℝ) = 1 - 1 / (p.1 : ℝ) :=
    primeOneSubInvUnitInterval_coe p.1
  rw [h1sub, hcoe]
  simp only [Real.norm_of_nonneg (pow_nonneg (Real.rpow_nonneg hp_pos.le _) _)]
  have hpow : (1 / (p.1 : ℝ)) * (p.1 : ℝ) ^ δ = (p.1 : ℝ) ^ (δ - 1) := by
    rw [one_div, ← Real.rpow_neg_one (p.1 : ℝ), ← Real.rpow_add hp_pos, neg_add_eq_sub]
  simp_rw [show ∀ n, (1 / (p.1 : ℝ)) ^ n * (1 - 1 / (p.1 : ℝ)) * ((p.1 : ℝ) ^ δ) ^ n =
    (1 - 1 / (p.1 : ℝ)) * ((p.1 : ℝ) ^ (δ - 1)) ^ n from fun n ↦ by
      rw [mul_comm ((1 / (p.1 : ℝ)) ^ n) _, mul_assoc, ← mul_pow, hpow]]
  exact (summable_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))).mul_left _

private lemma integral_valProd_rpow_geom_eq {y δ : ℝ} (hδ1 : δ < 1) :
    (∫ v, (valProd y v : ℝ) ^ δ ∂geomPrimeMeasure y) =
      ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) / (1 - (p : ℝ) ^ (δ - 1)) := by
  rw [valProd_rpow_eq_prod, geomPrimeMeasure_def, integral_fintype_prod_eq_prod]
  refine (Finset.prod_congr rfl fun p _ ↦ ?_).trans
    (Finset.prod_coe_sort (Nat.primesLE ⌊y⌋₊)
      (fun p ↦ (1 - 1 / (p : ℝ)) / (1 - (p : ℝ) ^ (δ - 1))))
  have hp_prime : p.1.Prime := Nat.prime_of_mem_primesLE p.2
  have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp_prime.two_le
  have hp_pos : (0 : ℝ) < p.1 := by linarith
  rw [integral_geometricMeasure (primeOneSubInvUnitInterval_ne_zero hp_prime)]
  have h1sub : (1 - (primeOneSubInvUnitInterval p.1 : ℝ)) = 1 / (p.1 : ℝ) := by
    rw [primeOneSubInvUnitInterval_coe]; ring
  have hcoe : (primeOneSubInvUnitInterval p.1 : ℝ) = 1 - 1 / (p.1 : ℝ) :=
    primeOneSubInvUnitInterval_coe p.1
  rw [h1sub, hcoe]; simp only [smul_eq_mul]
  have hpow : (1 / (p.1 : ℝ)) * (p.1 : ℝ) ^ δ = (p.1 : ℝ) ^ (δ - 1) := by
    rw [one_div, ← Real.rpow_neg_one (p.1 : ℝ), ← Real.rpow_add hp_pos, neg_add_eq_sub]
  simp_rw [show ∀ k : ℕ, (1 / (p.1 : ℝ)) ^ k * (1 - 1 / (p.1 : ℝ)) * ((p.1 : ℝ) ^ δ) ^ k =
    (1 - 1 / (p.1 : ℝ)) * ((p.1 : ℝ) ^ (δ - 1)) ^ k from fun k ↦ by
      rw [mul_comm ((1 / (p.1 : ℝ)) ^ k) _, mul_assoc, ← mul_pow, hpow]]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le (δ - 1))
      (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)), ← div_eq_mul_inv, one_div]

private lemma markov_good_tail_le {x y M_exp δ : ℝ} (hx : 1 < x) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let G := ((Finset.Icc 1 ⌊x ^ M_exp⌋₊).filter
      (fun m ↦ m.primeFactors ⊆ Nat.primesLE ⌊y⌋₊)).image (primeValVec y)
    (x ^ M_exp) ^ δ * (1 - ∑ v ∈ G, (geomPrimeMeasure y).real {v}) ≤
      ∫ v, (valProd y v : ℝ) ^ δ ∂geomPrimeMeasure y := by
  intro G
  have hM_pos : 0 < x ^ M_exp := Real.rpow_pos_of_pos (by linarith) _
  have hsub : ((G : Set (↥(Nat.primesLE ⌊y⌋₊) → ℕ))ᶜ) ⊆
      {v | (x ^ M_exp) ^ δ ≤ (valProd y v : ℝ) ^ δ} := by
    intro v hv
    have hv_not : v ∉ G := by simpa using hv
    have hgt : x ^ M_exp < (valProd y v : ℝ) := by
      by_contra! hle
      exact hv_not (Finset.mem_image.mpr ⟨valProd y v, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨valProd_pos y v, Nat.le_floor hle⟩, primeFactors_valProd_subset y v⟩,
        primeValVec_valProd_eq y v⟩)
    exact Real.rpow_le_rpow hM_pos.le hgt.le hδ0
  rw [one_sub_sum_finset_eq_compl]
  have hmul := mul_meas_ge_le_integral_of_nonneg (μ := geomPrimeMeasure y)
    (Eventually.of_forall fun (v : ↥(Nat.primesLE ⌊y⌋₊) → ℕ) ↦
      Real.rpow_nonneg (Nat.cast_nonneg (valProd y v)) δ)
    (integrable_valProd_rpow_geom hδ1) ((x ^ M_exp) ^ δ)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
    (Real.rpow_nonneg hM_pos.le _)).trans ?_
  simpa [Measure.real_def] using hmul

lemma bad_tail_geom_le_of_log_le {x y : ℝ} (hx2 : 2 ≤ x) (hy : 2 ≤ y)
    (hu : (10 ^ 12 : ℝ) ≤ Real.log x / Real.log y)
    (hreg : Real.log (Real.log x / Real.log y) ≤ 4 * Real.log y) :
    let u := Real.log x / Real.log y
    let G := ((Finset.Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊).filter
      (fun m ↦ m.primeFactors ⊆ Nat.primesLE ⌊y⌋₊)).image (primeValVec y)
    1 - ∑ v ∈ G, (geomPrimeMeasure y).real {v} ≤
      Real.exp (-(1 / 64 : ℝ) * u * Real.log u) := by
  intro u G
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) Nat.exp_half_le_two
  have hlogy : 1 / 2 ≤ Real.log y := hlog2.trans (Real.log_le_log two_pos hy)
  have hu_pos : 0 < u := by linarith
  let δ : ℝ := Real.log u / (8 * Real.log y)
  have hδ0 : 0 ≤ δ := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hδ1 : δ ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hmarkov := markov_good_tail_le (x := x) (y := y) (M_exp := 1 / 4) (δ := δ)
    (by linarith) hδ0 (by linarith)
  have hint_le : ∫ v, (valProd y v : ℝ) ^ δ ∂geomPrimeMeasure y ≤
      Real.exp (4 * δ * y ^ δ * (Real.log y + 7)) := by
    rw [integral_valProd_rpow_geom_eq (by linarith)]
    have hprod_le : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) / (1 - (p : ℝ) ^ (δ - 1)) ≤
        ∏ p ∈ Nat.primesLE ⌊y⌋₊, Real.exp (4 * (((p : ℝ) ^ δ - 1) / (p : ℝ))) := by
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
        have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
        have h2 : 0 < 1 - (p : ℝ) ^ (δ - 1) :=
          sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
        exact div_nonneg (by linarith) h2.le
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
        have hp_pos : (0 : ℝ) < p := by linarith
        have hden_ge : (1 / 4 : ℝ) ≤ 1 - (p : ℝ) ^ (δ - 1) := by
          have hpow1 : (p : ℝ) ^ (δ - 1) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
              (Real.rpow_le_rpow_of_nonpos two_pos hp2 (by norm_num))
          have hpow2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
            rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_mul two_pos.le]; norm_num
          linarith
        have hfrac : (1 - 1 / (p : ℝ)) / (1 - (p : ℝ) ^ (δ - 1)) =
            1 + ((p : ℝ) ^ (δ - 1) - 1 / (p : ℝ)) / (1 - (p : ℝ) ^ (δ - 1)) := by
          have hne : 1 - (p : ℝ) ^ (δ - 1) ≠ 0 := by linarith
          field_simp; ring
        have hdiff_eq : (p : ℝ) ^ (δ - 1) - 1 / (p : ℝ) = ((p : ℝ) ^ δ - 1) / (p : ℝ) := by
          rw [sub_div, div_eq_mul_inv ((p : ℝ) ^ δ), one_div, ← Real.rpow_neg_one (p : ℝ),
            ← Real.rpow_add hp_pos, ← sub_eq_add_neg]
        have hdiv_le : ((p : ℝ) ^ δ - 1) / (p : ℝ) / (1 - (p : ℝ) ^ (δ - 1)) ≤
            4 * (((p : ℝ) ^ δ - 1) / (p : ℝ)) := by
          have hnn : 0 ≤ ((p : ℝ) ^ δ - 1) / (p : ℝ) :=
            div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by linarith) hδ0)) hp_pos.le
          rw [div_le_iff₀ (by linarith)]; nlinarith
        rw [hfrac, hdiff_eq]
        exact (by linarith : 1 + _ ≤ 4 * (((p : ℝ) ^ δ - 1) / (p : ℝ)) + 1).trans
          (Real.add_one_le_exp _)
    refine hprod_le.trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left (sum_rpow_primes_sub_one_div_le hy hδ0)
        (by norm_num : (0 : ℝ) ≤ 4)
      linarith)
  have hMδ : (x ^ (1 / 4 : ℝ)) ^ δ = Real.exp ((u / 32) * Real.log u) := by
    rw [← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
    congr 1; simp only [δ, u]; field_simp [hlogy_pos.ne']; ring
  have hyδ : y ^ δ = u ^ (1 / 8 : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hu_pos]
    congr 1; simp only [δ]; field_simp [hlogy_pos.ne']
  have hexp_bound : 4 * δ * y ^ δ * (Real.log y + 7) ≤ (1 / 64 : ℝ) * u * Real.log u := by
    have h1 : 4 * δ * (Real.log y + 7) = (Real.log u / 2) * (1 + 7 / Real.log y) := by
      simp only [δ]; field_simp [hlogy_pos.ne']; ring
    have h2 : 1 + 7 / Real.log y ≤ 15 := by
      have : 7 / Real.log y ≤ 14 := (div_le_iff₀ hlogy_pos).mpr (by linarith); linarith
    have h3 : u ^ (1 / 8 : ℝ) ≤ (1 / 480 : ℝ) * u := by
      have hu8 : (480 : ℝ) ≤ u ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 8),
          ← Real.rpow_mul hu_pos.le, show (7 / 8 : ℝ) * 8 = ((7 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h7 : (10 ^ 12 : ℝ) ^ (7 : ℕ) ≤ u ^ (7 : ℕ) := pow_le_pow_left₀ (by positivity) hu 7
        exact (by norm_num : ((480 : ℝ) ^ (8 : ℕ)) ≤ (10 ^ 12 : ℝ) ^ (7 : ℕ)).trans h7
      have hmul : (1 : ℝ) ≤ (1 / 480 : ℝ) * u ^ (7 / 8 : ℝ) := by linarith
      calc u ^ (1 / 8 : ℝ) = u ^ (1 / 8 : ℝ) * 1 := (mul_one _).symm
        _ ≤ u ^ (1 / 8 : ℝ) * ((1 / 480 : ℝ) * u ^ (7 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hu_pos.le _)
        _ = (1 / 480 : ℝ) * (u ^ (1 / 8 : ℝ) * u ^ (7 / 8 : ℝ)) := by ring
        _ = (1 / 480 : ℝ) * u := by
          rw [← Real.rpow_add hu_pos, show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, Real.rpow_one]
    have hlu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    calc 4 * δ * y ^ δ * (Real.log y + 7)
        = (4 * δ * (Real.log y + 7)) * y ^ δ := by ring
      _ ≤ (Real.log u / 2 * 15) * ((1 / 480 : ℝ) * u) := by
          rw [h1, hyδ]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
            (Real.rpow_nonneg hu_pos.le _) (by positivity)
      _ = (1 / 64 : ℝ) * u * Real.log u := by ring
  rw [hMδ] at hmarkov
  have hfin := hmarkov.trans (hint_le.trans (Real.exp_le_exp.mpr hexp_bound))
  rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at hfin
  exact hfin.trans_eq (by congr 1; ring)

lemma bad_tail_geom_le_of_lt_log {x y : ℝ} (hx2 : 2 ≤ x) (hy : 2 ≤ y)
    (hu : (10 ^ 12 : ℝ) ≤ Real.log x / Real.log y)
    (hreg : 4 * Real.log y < Real.log (Real.log x / Real.log y)) :
    let G := ((Finset.Icc 1 ⌊x ^ (5 / 8 : ℝ)⌋₊).filter
      (fun m ↦ m.primeFactors ⊆ Nat.primesLE ⌊y⌋₊)).image (primeValVec y)
    1 - ∑ v ∈ G, (geomPrimeMeasure y).real {v} ≤ x ^ (-(1 / 2 : ℝ)) := by
  intro G
  set u := Real.log x / Real.log y
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) Nat.exp_half_le_two
  have hlogy : 1 / 2 ≤ Real.log y := hlog2.trans (Real.log_le_log two_pos hy)
  have hu_pos : 0 < u := by linarith
  let δ : ℝ := 9 / 10
  have hmarkov := markov_good_tail_le (x := x) (y := y) (M_exp := 5 / 8) (δ := δ)
    (by linarith) (by norm_num) (by norm_num)
  have hint_le : ∫ v, (valProd y v : ℝ) ^ δ ∂geomPrimeMeasure y ≤ (16 : ℝ) ^ ⌊y⌋₊ := by
    rw [integral_valProd_rpow_geom_eq (by norm_num)]
    have hle16 : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) / (1 - (p : ℝ) ^ (δ - 1)) ≤
        ∏ _p ∈ Nat.primesLE ⌊y⌋₊, (16 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
        have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
        have h2 : 0 < 1 - (p : ℝ) ^ (δ - 1) :=
          sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))
        exact div_nonneg (by linarith) h2.le
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
        have hden : (1 / 16 : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 / 10 : ℝ)) := by
          have hp_neg : (p : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 10 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos two_pos hp2 (by norm_num)
          have h2_lt : (2 : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 15 / 16 := by
            rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 10),
              ← Real.rpow_mul two_pos.le]; norm_num
          linarith
        have hnum : 1 - 1 / (p : ℝ) ≤ 1 := sub_le_self _ (by positivity)
        rw [show δ - 1 = -(1 / 10 : ℝ) by norm_num]
        exact (div_le_div₀ zero_le_one hnum (by norm_num) hden).trans (by norm_num)
    rw [Finset.prod_const] at hle16
    have hcard : (Nat.primesLE ⌊y⌋₊).card ≤ ⌊y⌋₊ :=
      (Finset.card_le_card (t := Finset.Icc 1 ⌊y⌋₊) fun p hp ↦ Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩).trans (by simp)
    exact hle16.trans (pow_le_pow_right₀ (by norm_num) hcard)
  have hy_lt : y < u ^ (1 / 4 : ℝ) := by
    rw [← Real.log_lt_log_iff (by linarith) (Real.rpow_pos_of_pos hu_pos _), Real.log_rpow hu_pos]
    linarith
  have h16_le : (16 : ℝ) ^ ⌊y⌋₊ ≤ x ^ (1 / 16 : ℝ) := by
    have h16_rpow : (16 : ℝ) ^ ⌊y⌋₊ ≤ Real.exp (y * Real.log 16) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith))
        (Real.log_nonneg (by norm_num)))
    have hylog16 : y * Real.log 16 ≤ (1 / 16 : ℝ) * Real.log x := by
      have hlog16 : Real.log 16 ≤ 4 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
        norm_num; linarith [Real.log_two_lt_d9]
      have hu34 : (128 : ℝ) ≤ u ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4),
          ← Real.rpow_mul hu_pos.le, show (3 / 4 : ℝ) * 4 = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h3 : (10 ^ 12 : ℝ) ^ (3 : ℕ) ≤ u ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hu 3
        exact (by norm_num : ((128 : ℝ) ^ (4 : ℕ)) ≤ (10 ^ 12 : ℝ) ^ (3 : ℕ)).trans h3
      have hmul : y * Real.log 16 ≤ 4 * u ^ (1 / 4 : ℝ) :=
        (mul_le_mul hy_lt.le hlog16 (Real.log_nonneg (by norm_num))
          (Real.rpow_nonneg hu_pos.le _)).trans_eq (mul_comm _ 4)
      have hlogx : (1 / 2 : ℝ) * u ≤ Real.log x := by
        have : Real.log x = u * Real.log y := by simp only [u]; field_simp [hlogy_pos.ne']
        nlinarith
      have hcmp : 4 * u ^ (1 / 4 : ℝ) ≤ (1 / 32 : ℝ) * u := by
        have h1 : 128 * u ^ (1 / 4 : ℝ) ≤ u :=
          (mul_le_mul_of_nonneg_right hu34 (Real.rpow_nonneg hu_pos.le _)).trans_eq (by
            rw [← Real.rpow_add hu_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one])
        linarith
      linarith
    exact h16_rpow.trans ((Real.exp_le_exp.mpr hylog16).trans_eq (by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]))
  have hMδ : (x ^ (5 / 8 : ℝ)) ^ δ = x ^ (9 / 16 : ℝ) := by
    rw [← Real.rpow_mul (by linarith)]; norm_num [δ]
  rw [hMδ] at hmarkov
  have hcomb := hmarkov.trans (hint_le.trans h16_le)
  rw [← le_div_iff₀' (Real.rpow_pos_of_pos (by linarith) _)] at hcomb
  refine hcomb.trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith), ← Real.rpow_add (by linarith)]; norm_num

private lemma rpow_brunLadderLength_ge_two {y : ℝ} (hy2 : 2 ≤ y) :
    2 ≤ y ^ ((2 : ℝ)⁻¹ ^ Nat.brunLadderLength y) := by
  have hy_pos : 0 < y := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  rw [Nat.brunLadderLength_apply]
  split_ifs with hy4
  · set v := Real.log y / Real.log 2; set K := Nat.log 2 ⌊v⌋₊
    have hv2 : 2 ≤ v := (le_div_iff₀ hlog2).mpr (hlog4 ▸ Real.log_le_log (by norm_num) hy4)
    have hfv2 : 2 ≤ ⌊v⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hv2)
    have hlo : (2 : ℝ) ^ K ≤ v := (show (2 : ℝ) ^ K ≤ ⌊v⌋₊ by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)).trans
      (Nat.floor_le (by linarith))
    refine (Real.log_le_log_iff two_pos (Real.rpow_pos_of_pos hy_pos _)).mp ?_
    rw [Real.log_rpow hy_pos]
    calc Real.log 2 ≤ Real.log y / 2 ^ K :=
          (le_div_iff₀' (by positivity)).mpr ((le_div_iff₀ hlog2).mp hlo)
      _ = (2 : ℝ)⁻¹ ^ K * Real.log y := by rw [inv_pow, div_eq_inv_mul]
  · simpa using hy2

private lemma sum_brunLadderStep_inv_le {y : ℝ} (hy2 : 2 ≤ y) {k : ℕ}
    (hk : k < Nat.brunLadderLength y) :
    ∑ p ∈ Nat.brunLadderStep ∅ y k, (1 / (p : ℝ)) ≤ 85 := by
  have hy4 : 4 ≤ y := by
    by_contra hy4
    rw [Nat.brunLadderLength_apply, ite_eq_right_iff.mpr fun _ ↦ False.elim (hy4 ‹_›)] at hk
    omega
  have hy_pos : 0 < y := by linarith
  set w₁ := y ^ ((2 : ℝ)⁻¹ ^ (k + 1)); set w₂ := y ^ ((2 : ℝ)⁻¹ ^ k)
  have hw1_ge2 : 2 ≤ w₁ := (rpow_brunLadderLength_ge_two hy2).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  have hw2_le_y : w₂ ≤ y := (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans_eq (Real.rpow_one y)
  have hw1_le_w2 : w₁ ≤ w₂ := Real.rpow_le_rpow_of_exponent_le (by linarith)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) Nat.exp_half_le_two
  have hlogw1 : Real.log 2 ≤ Real.log w₁ := Real.log_le_log two_pos hw1_ge2
  have hlogw1_pos : 0 < Real.log w₁ :=
    (by linarith : (0 : ℝ) < 1 / 2).trans_le (hlog2.trans hlogw1)
  have hlogw2 : Real.log w₂ = 2 * Real.log w₁ := by
    simp only [w₁, w₂, Real.log_rpow hy_pos, pow_succ]; ring
  have hA2 := Nat.satisfiesSieveAxiomA2_inv_cast ∅ y
  simp only [Finset.sum_empty, add_zero] at hA2
  have hlog_sum : ∑ p ∈ Nat.brunLadderStep ∅ y k, (1 / (p : ℝ)) * Real.log (p : ℝ) ≤
      Real.log w₁ + 42 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hle : ∑ p ∈ Nat.brunLadderStep ∅ y 0, (1 / (p : ℝ)) * Real.log (p : ℝ) ≤
          Nat.sievePrimeLogSum ∅ (fun d ↦ 1 / (d : ℝ)) w₁ y := by
        rw [Nat.sievePrimeLogSum_eq_sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_filter.mpr
          ⟨(Nat.mem_brunLadderStep_iff.mp hp).1, (Nat.mem_brunLadderStep_iff.mp hp).2.1⟩)
          fun p _ _ ↦ mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
      have hzw1 : Real.log (y / w₁) = Real.log w₁ := by
        have hw2y : w₂ = y := by simp [w₂]
        rw [Real.log_div hy_pos.ne' (by linarith), ← hw2y, hlogw2]; ring
      have h1 := hA2.sievePrimeLogSum_le hw1_ge2 (hw1_le_w2.trans hw2_le_y)
      rw [one_mul, hzw1] at h1; linarith
    · have hunion : (Nat.siftingPrimes ∅ y).filter (fun p : ℕ ↦ w₁ ≤ (p : ℝ)) =
          Nat.brunLadderStep ∅ y k ∪ (Nat.siftingPrimes ∅ y).filter (fun p : ℕ ↦ w₂ ≤ (p : ℝ)) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_brunLadderStep_iff]
        exact ⟨fun ⟨hp, h1⟩ ↦ if h2 : (p : ℝ) < w₂ then Or.inl ⟨hp, h1, Or.inr h2⟩
          else Or.inr ⟨hp, not_lt.mp h2⟩,
          fun h ↦ h.elim (fun ⟨hp, h1, _⟩ ↦ ⟨hp, h1⟩) (fun ⟨hp, h2⟩ ↦ ⟨hp, hw1_le_w2.trans h2⟩)⟩
      have hdiff : ∑ p ∈ Nat.brunLadderStep ∅ y k, (1 / (p : ℝ)) * Real.log (p : ℝ) =
          Nat.sievePrimeLogSum ∅ (fun d ↦ 1 / (d : ℝ)) w₁ y -
            Nat.sievePrimeLogSum ∅ (fun d ↦ 1 / (d : ℝ)) w₂ y := by
        simp only [Nat.sievePrimeLogSum_eq_sum_filter]
        rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦ not_le.mpr
          (((Nat.mem_brunLadderStep_iff.mp h1).2.2).resolve_left hk0) (Finset.mem_filter.mp h2).2)]
        ring
      have h1 := hA2.sievePrimeLogSum_le hw1_ge2 (hw1_le_w2.trans hw2_le_y)
      have h2 := hA2.le_sievePrimeLogSum (hw1_ge2.trans hw1_le_w2) hw2_le_y
      rw [one_mul] at h1 h2
      linarith [show Real.log (y / w₁) - Real.log (y / w₂) = Real.log w₁ by
        rw [Real.log_div hy_pos.ne' (by linarith), Real.log_div hy_pos.ne' (by linarith), hlogw2]
        ring]
  have hsum_mul : (∑ p ∈ Nat.brunLadderStep ∅ y k, (1 / (p : ℝ))) * Real.log w₁ ≤
      ∑ p ∈ Nat.brunLadderStep ∅ y k, (1 / (p : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (Nat.mem_brunLadderStep_iff.mp hp).2.1) (by positivity)
  have hdiv := (le_div_iff₀ hlogw1_pos).mpr (hsum_mul.trans hlog_sum)
  rw [add_div, div_self hlogw1_pos.ne'] at hdiv
  have h42 : 42 / Real.log w₁ ≤ 84 := (div_le_iff₀ hlogw1_pos).mpr (by linarith)
  linarith

lemma sum_brunTheta_order_le {y : ℝ} (hy2 : 2 ≤ y) {b₀ : ℕ} (hb₀ : 120000 ≤ b₀) :
    let β : ℕ → ℝ := fun d ↦ 1 / (d : ℝ)
    let θ := ∑ k ∈ Finset.range (Nat.brunLadderLength y),
      Finset.brunTheta β 2 (Nat.brunLadderStep ∅ y k) (b₀ + k)
    θ ≤ 2 * Real.exp 170 * (85 ^ 2 / (b₀ : ℝ)) ^ b₀ ∧ θ ≤ 1 / 8 := by
  intro β θ
  have hfac_lb : ∀ n : ℕ, (n : ℝ) ^ (n + 1) ≤ ((2 * n + 1).factorial : ℝ) := by
    intro n
    have hsub : Finset.Icc (n + 1) (2 * n + 1) ⊆ Finset.Ico 1 (2 * n + 2) := fun j hj ↦
      Finset.mem_Ico.mpr
        ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
         by have := (Finset.mem_Icc.mp hj).2; omega⟩
    have hprod_le : ∏ _j ∈ Finset.Icc (n + 1) (2 * n + 1), (n : ℝ) ≤
        ∏ j ∈ Finset.Icc (n + 1) (2 * n + 1), (j : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j hj ↦ by
        exact_mod_cast (show n ≤ j by have := (Finset.mem_Icc.mp hj).1; omega)
    have hcard : (Finset.Icc (n + 1) (2 * n + 1)).card = n + 1 := by simp; omega
    have hprod_fac : ∏ j ∈ Finset.Icc (n + 1) (2 * n + 1), (j : ℝ) ≤
        ((2 * n + 1).factorial : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast (Finset.prod_le_prod_of_subset_of_one_le hsub
        fun j hj _ ↦ (Finset.mem_Ico.mp hj).1).trans_eq (Finset.prod_Ico_id_eq_factorial _)
    rw [Finset.prod_const, hcard] at hprod_le
    exact hprod_le.trans hprod_fac
  have hbase_le : (85 : ℝ) ^ (2 * b₀ + 1) / ((2 * b₀ + 1).factorial : ℝ) ≤
      (85 ^ 2 / (b₀ : ℝ)) ^ b₀ := by
    have hbpos : (0 : ℝ) < b₀ := by exact_mod_cast (by omega : 0 < b₀)
    refine (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 85 ^ (2 * b₀ + 1))
      (pow_pos hbpos (b₀ + 1)) (hfac_lb b₀)).trans ?_
    rw [show (85 : ℝ) ^ (2 * b₀ + 1) / (b₀ : ℝ) ^ (b₀ + 1) =
        (85 / (b₀ : ℝ)) * (85 ^ 2 / (b₀ : ℝ)) ^ b₀ by
      rw [pow_succ, pow_succ, div_pow, pow_mul]; ring]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one hbpos).mpr (by exact_mod_cast (by omega : 85 ≤ b₀)))
  have hstep_le : ∀ k : ℕ,
      (85 : ℝ) ^ (2 * (b₀ + k) + 1) / ((2 * (b₀ + k) + 1).factorial : ℝ) ≤
        ((85 : ℝ) ^ (2 * b₀ + 1) / ((2 * b₀ + 1).factorial : ℝ)) * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hratio : (85 : ℝ) ^ 2 /
          (((2 * (b₀ + k) + 2 : ℕ) : ℝ) * ((2 * (b₀ + k) + 3 : ℕ) : ℝ)) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : (240000 : ℝ) ≤ (2 * (b₀ + k) + 2 : ℕ) := by
          exact_mod_cast (by omega : 240000 ≤ 2 * (b₀ + k) + 2)
        have h3 : (240000 : ℝ) ≤ (2 * (b₀ + k) + 3 : ℕ) := by
          exact_mod_cast (by omega : 240000 ≤ 2 * (b₀ + k) + 3)
        nlinarith
      have hfac_succ : ((2 * (b₀ + (k + 1)) + 1).factorial : ℝ) =
          (((2 * (b₀ + k) + 2 : ℕ) : ℝ) * ((2 * (b₀ + k) + 3 : ℕ) : ℝ)) *
            ((2 * (b₀ + k) + 1).factorial : ℝ) := by
        rw [show 2 * (b₀ + (k + 1)) + 1 = (2 * (b₀ + k) + 1 + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hpow_succ : (85 : ℝ) ^ (2 * (b₀ + (k + 1)) + 1) =
          (85 : ℝ) ^ (2 * (b₀ + k) + 1) * (85 : ℝ) ^ 2 := by
        rw [show 2 * (b₀ + (k + 1)) + 1 = (2 * (b₀ + k) + 1) + 2 by omega, pow_add]
      have hsucc : (85 : ℝ) ^ (2 * (b₀ + (k + 1)) + 1) /
          ((2 * (b₀ + (k + 1)) + 1).factorial : ℝ) =
          ((85 : ℝ) ^ (2 * (b₀ + k) + 1) / ((2 * (b₀ + k) + 1).factorial : ℝ)) *
            ((85 : ℝ) ^ 2 / (((2 * (b₀ + k) + 2 : ℕ) : ℝ) * ((2 * (b₀ + k) + 3 : ℕ) : ℝ))) := by
        rw [hpow_succ, hfac_succ]
        set F := ((2 * (b₀ + k) + 1).factorial : ℝ)
        have hF : F ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hF]
      rw [hsucc, pow_succ]
      calc _ ≤ ((85 : ℝ) ^ (2 * b₀ + 1) / ((2 * b₀ + 1).factorial : ℝ)) * (1 / 4 : ℝ) ^ k *
              (1 / 4 : ℝ) := mul_le_mul ih hratio (by positivity) (by positivity)
        _ = _ := by ring
  have hterm : ∀ k ∈ Finset.range (Nat.brunLadderLength y),
      Finset.brunTheta β 2 (Nat.brunLadderStep ∅ y k) (b₀ + k) ≤
        Real.exp 170 * (85 ^ 2 / (b₀ : ℝ)) ^ b₀ * (1 / 4 : ℝ) ^ k := by
    intro k hk
    have hsum_nn : 0 ≤ ∑ p ∈ Nat.brunLadderStep ∅ y k, β p :=
      Finset.sum_nonneg fun p _ ↦ by positivity
    have hsum_le : ∑ p ∈ Nat.brunLadderStep ∅ y k, β p ≤ 85 :=
      sum_brunLadderStep_inv_le hy2 (Finset.mem_range.mp hk)
    rw [Finset.brunTheta_apply]
    have hpow2 := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hsum_nn hsum_le _)
      (by positivity)).trans ((hstep_le k).trans
        (mul_le_mul_of_nonneg_right hbase_le (by positivity)))
    have hexp_le : Real.exp (2 * ∑ p ∈ Nat.brunLadderStep ∅ y k, β p) ≤ Real.exp 170 :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul hexp_le hpow2 (by positivity) (Real.exp_nonneg _)).trans_eq (by ring)
  have hgeom : ∑ k ∈ Finset.range (Nat.brunLadderLength y), (1 / 4 : ℝ) ^ k ≤ 2 := by
    have ht := Finset.sum_range_sub'
      (fun k ↦ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k) (Nat.brunLadderLength y)
    simp_rw [show ∀ k, (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k - (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) =
      (1 / 4 : ℝ) ^ k from fun k ↦ by rw [pow_succ]; ring] at ht
    have hpos_rem : (0 : ℝ) ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ Nat.brunLadderLength y := by positivity
    rw [ht]; linarith
  have hθ_le : θ ≤ 2 * Real.exp 170 * (85 ^ 2 / (b₀ : ℝ)) ^ b₀ := by
    calc θ ≤ ∑ k ∈ Finset.range (Nat.brunLadderLength y),
          Real.exp 170 * (85 ^ 2 / (b₀ : ℝ)) ^ b₀ * (1 / 4 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = Real.exp 170 * (85 ^ 2 / (b₀ : ℝ)) ^ b₀ *
          ∑ k ∈ Finset.range (Nat.brunLadderLength y), (1 / 4 : ℝ) ^ k :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
  refine ⟨hθ_le, hθ_le.trans ?_⟩
  have he1 : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9.le).trans (by norm_num)
  have he170 : Real.exp 170 ≤ (2 : ℝ) ^ 340 := by
    rw [show (170 : ℝ) = ((170 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) he1 170).trans_eq (by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul])
  have hpow16 : (85 ^ 2 / (b₀ : ℝ)) ^ b₀ ≤ (1 / 16 : ℝ) ^ 100 := by
    have hbase : 85 ^ 2 / (b₀ : ℝ) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have : (85 : ℝ) ^ 2 * 16 ≤ (b₀ : ℝ) := by exact_mod_cast (by omega : 85 ^ 2 * 16 ≤ b₀)
      linarith
    exact (pow_le_pow_left₀ (by positivity) hbase b₀).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
  have hpow16_eq : (1 / 16 : ℝ) ^ 100 = (2 : ℝ) ^ (-400 : ℤ) := by
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ by norm_num, inv_pow, ← pow_mul, ← zpow_natCast,
      zpow_neg]
    norm_num
  have hpow_calc : (2 : ℝ) * (2 : ℝ) ^ 340 * (2 : ℝ) ^ (-400 : ℤ) = (2 : ℝ) ^ (-59 : ℤ) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ 340 = (2 : ℝ) ^ (341 : ℤ) by
        rw [← pow_succ', ← zpow_natCast]; norm_num, ← zpow_add₀ two_ne_zero]
    norm_num
  calc 2 * Real.exp 170 * (85 ^ 2 / (b₀ : ℝ)) ^ b₀
      ≤ 2 * (2 : ℝ) ^ 340 * (2 : ℝ) ^ (-400 : ℤ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he170 zero_le_two) (hpow16.trans_eq hpow16_eq)
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (-59 : ℤ) := hpow_calc
    _ ≤ 1 / 8 := by norm_num

private lemma sum_divisors_brunLadderWeight_inv_eq (b : Bool) (t y : ℝ) :
    let β : ℕ → ℝ := fun d ↦ 1 / (d : ℝ)
    let U := (Finset.range (Nat.brunLadderLength y)).biUnion (Nat.brunLadderStep ∅ y)
    (∑ d ∈ (Nat.siftingPrimeProd ∅ y).divisors,
        Nat.brunLadderWeight b ∅ t 2 21 y d * β d) =
      (∏ p ∈ Nat.primesLE ⌊y⌋₊ \ U, (1 - β p)) *
        Finset.brunPowersetSum β
          (Nat.brunInd (Nat.brunLadderStep ∅ y) (fun k ↦ Nat.brunBaseOrder t 2 21 + k) b
            (Nat.brunLadderLength y)) U := by
  intro β U
  set S := Nat.brunLadderStep ∅ y; set m := fun k ↦ Nat.brunBaseOrder t 2 21 + k
  set K := Nat.brunLadderLength y; set R := Nat.primesLE ⌊y⌋₊ \ U
  have hU_sub : U ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpk⟩
    simpa using (Nat.mem_brunLadderStep_iff.mp hpk).1
  have hRU_disj : Disjoint R U := Finset.sdiff_disjoint
  have hRU_union : R ∪ U = Nat.primesLE ⌊y⌋₊ := Finset.sdiff_union_of_subset hU_sub
  have hrew : (∑ d ∈ (Nat.siftingPrimeProd ∅ y).divisors,
        Nat.brunLadderWeight b ∅ t 2 21 y d * β d) =
      ∑ d ∈ (Nat.siftingPrimeProd ∅ y).divisors,
        Nat.moebiusSieveWeight d * Nat.brunInd S m b K d.primeFactors * β d :=
    Finset.sum_congr rfl fun d _ ↦ by rw [Nat.brunLadderWeight_apply, Nat.brunWeight_apply]
  rw [hrew, Nat.sum_divisors_moebiusSieveWeight_mul_primeFactors (Nat.siftingPrimeProd_pos ∅ y),
    Nat.siftingPrimeProd_def, Nat.siftingPrimes_empty,
    Nat.primeFactors_prod (fun p hp ↦ Nat.prime_of_mem_primesLE hp)]
  have hpow : (∑ A ∈ (Nat.primesLE ⌊y⌋₊).powerset,
      (-1 : ℝ) ^ A.card * Nat.brunInd S m b K A * β (∏ p ∈ A, p)) =
      Finset.brunPowersetSum β (Nat.brunInd S m b K) (R ∪ U) := by
    rw [hRU_union, Finset.brunPowersetSum_def]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [β, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
  rw [hpow, Finset.brunPowersetSum_split hRU_disj (g₁ := fun _ ↦ 1) (g₂ := Nat.brunInd S m b K)
      (fun A₁ h1 A₂ h2 ↦ by
        rw [one_mul, ← Nat.brunInd_inter_of_subset S m b K subset_rfl (A₁ ∪ A₂),
          Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hRU_disj.mono_left h1), Finset.empty_union,
          Finset.inter_eq_left.mpr h2])]
  congr 1; simp only [Finset.brunPowersetSum_def, mul_one]
  exact Nat.sum_powerset_neg_one_pow_mul_prod R β

lemma siftedSeqSum_const_one_abs_sub_le {N : ℕ} {y : ℝ} (hy2 : 2 ≤ y) {b₀ : ℕ}
    (hb₀ : 120000 ≤ b₀) (_hDN : (y ^ (4 * (b₀ : ℝ) + 9)) ^ 2 < (N : ℝ)) :
    let V := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))
    let D := y ^ (4 * (b₀ : ℝ) + 9)
    let θ := ∑ k ∈ Finset.range (Nat.brunLadderLength y),
      Finset.brunTheta (fun d : ℕ ↦ 1 / (d : ℝ)) 2 (Nat.brunLadderStep ∅ y k) (b₀ + k)
    |Nat.siftedSeqSum (fun _ ↦ 1) N (Nat.siftingPrimeProd ∅ y) - (N : ℝ) * V| ≤
      4 * θ * (N : ℝ) * V + D := by
  intro V D θ
  set β : ℕ → ℝ := fun d ↦ 1 / (d : ℝ)
  set t : ℝ := ((b₀ - 2 : ℕ) : ℝ) / 4 - 42 / Real.log 2
  have hb₀_eq : Nat.brunBaseOrder t 2 21 = b₀ := by
    rw [Nat.brunBaseOrder_apply]
    have hcalc : (2 + 2 : ℝ) * (t + 2 * 21 / Real.log 2) = ((b₀ - 2 : ℕ) : ℝ) := by
      simp only [t]; ring
    rw [hcalc, Nat.ceil_natCast]; omega
  have hfun_eq : (fun k ↦ Nat.brunBaseOrder t 2 21 + k) = fun k ↦ b₀ + k := by
    ext k; rw [hb₀_eq]
  have hsupp_t := Nat.isSupportedOnSieveDivisors_brunLadderWeight true ∅ (t := t) (c₁ := 2)
    (c₂ := 21) (s := 4 * (b₀ : ℝ) + 9) (D := D) hy2
    (by rw [Nat.fundamentalLemmaExponent_apply, hb₀_eq]) le_rfl
  have hsupp_f := Nat.isSupportedOnSieveDivisors_brunLadderWeight false ∅ (t := t) (c₁ := 2)
    (c₂ := 21) (s := 4 * (b₀ : ℝ) + 9) (D := D) hy2
    (by rw [Nat.fundamentalLemmaExponent_apply, hb₀_eq]) le_rfl
  have hdisj := Nat.pairwiseDisjoint_brunLadderStep ∅ y (Finset.range (Nat.brunLadderLength y))
  have hS : ∀ k < Nat.brunLadderLength y,
      (∀ p ∈ Nat.brunLadderStep ∅ y k, 0 ≤ β p ∧ β p ≤ 1 - 1 / (2 : ℝ)) ∧
        2 * ∑ p ∈ Nat.brunLadderStep ∅ y k, β p ≤ ((2 * (b₀ + k) + 1 : ℕ) : ℝ) := by
    intro k hk
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_siftingPrimes (Nat.mem_brunLadderStep_iff.mp hp).1).two_le
      exact ⟨by positivity, by norm_num; exact one_div_le_one_div_of_le two_pos hp2⟩
    · have hsum := sum_brunLadderStep_inv_le hy2 hk
      have hb_le : (170 : ℝ) ≤ (2 * (b₀ + k) + 1 : ℕ) := by
        exact_mod_cast (by omega : 170 ≤ 2 * (b₀ + k) + 1)
      linarith
  have hθ_pair := sum_brunTheta_order_le hy2 hb₀
  have hpow_hi := Nat.brunPowersetSum_brunInd_true_le one_lt_two hdisj hS hθ_pair.2
  have hpow_lo := Nat.le_brunPowersetSum_brunInd_false one_lt_two hdisj hS hθ_pair.2
  change _ ≤ Real.exp (2 * θ) * _ at hpow_hi
  change (1 - 4 * θ) * _ ≤ _ at hpow_lo
  set U := (Finset.range (Nat.brunLadderLength y)).biUnion (Nat.brunLadderStep ∅ y)
  have hU_sub : U ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpk⟩
    simpa using (Nat.mem_brunLadderStep_iff.mp hpk).1
  have hprod_R_nn : 0 ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊ \ U, (1 - β p) :=
    Finset.prod_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast Nat.two_le_of_mem_primesLE (Finset.sdiff_subset hp)
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
      simp only [β]; linarith
  have hprod_V_eq : (∏ p ∈ Nat.primesLE ⌊y⌋₊ \ U, (1 - β p)) * (∏ p ∈ U, (1 - β p)) = V := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hU_sub]
  have hmain_hi : ∑ d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D,
      Nat.brunLadderWeight true ∅ t 2 21 y d * β d ≤ Real.exp (2 * θ) * V := by
    rw [← hsupp_t.sum_divisors_mul_eq β, sum_divisors_brunLadderWeight_inv_eq, hfun_eq]
    calc _ ≤ (∏ p ∈ Nat.primesLE ⌊y⌋₊ \ U, (1 - β p)) * (Real.exp (2 * θ) * ∏ p ∈ U, (1 - β p)) :=
          mul_le_mul_of_nonneg_left hpow_hi hprod_R_nn
      _ = Real.exp (2 * θ) * V := by rw [← hprod_V_eq]; ring
  have hmain_lo : (1 - 4 * θ) * V ≤
      ∑ d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D,
        Nat.brunLadderWeight false ∅ t 2 21 y d * β d := by
    rw [← hsupp_f.sum_divisors_mul_eq β, sum_divisors_brunLadderWeight_inv_eq, hfun_eq]
    calc (1 - 4 * θ) * V
        = (∏ p ∈ Nat.primesLE ⌊y⌋₊ \ U, (1 - β p)) * ((1 - 4 * θ) * ∏ p ∈ U, (1 - β p)) := by
          rw [← hprod_V_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow_lo hprod_R_nn
  have hθ_nn : 0 ≤ θ := Finset.sum_nonneg fun k _ ↦
    Finset.brunTheta_nonneg 2 (fun p _ ↦ by positivity) (b₀ + k)
  have hexp_le : Real.exp (2 * θ) ≤ 1 + 4 * θ := by
    have h1 := Real.add_one_le_exp (-(2 * θ))
    have hexp_pos := Real.exp_pos (2 * θ)
    have h2 : (1 - 2 * θ) * Real.exp (2 * θ) ≤ 1 := by
      have h1' : 1 - 2 * θ ≤ Real.exp (-(2 * θ)) := by linarith
      simpa [Real.exp_neg, mul_comm] using mul_le_mul_of_nonneg_right h1' hexp_pos.le
    have h4 : Real.exp (2 * θ) ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith [hθ_pair.2])).trans Nat.exp_half_le_two
    nlinarith
  have hV_nn : 0 ≤ V := Finset.prod_nonneg fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
    linarith
  have hP_ne : Nat.siftingPrimeProd ∅ y ≠ 0 := (Nat.siftingPrimeProd_pos ∅ y).ne'
  have hrem_one : ∀ d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D,
      |Nat.progressionRemainder (fun _ ↦ 1) N β (N : ℝ) d| ≤ 1 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos
      (Nat.dvd_of_mem_divisors (Nat.mem_sieveDivisors_iff.mp hd).1) (Nat.siftingPrimeProd_pos ∅ y)
    have hcard : ((Finset.Icc 1 N).filter (d ∣ ·)) =
        (Finset.Icc 1 (N / d)).map ⟨(d * ·), mul_right_injective₀ hd_pos.ne'⟩ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨hm1, hmN⟩, k, hmk⟩ ↦ ⟨k, ⟨Nat.pos_of_mul_pos_left (hmk ▸ hm1),
        (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, hmk.symm⟩,
        fun ⟨k, ⟨hk1, hkN⟩, hmk⟩ ↦ ⟨⟨hmk ▸ Nat.mul_pos hd_pos hk1,
        hmk ▸ (mul_comm d k) ▸ (Nat.le_div_iff_mul_le hd_pos).mp hkN⟩, ⟨k, hmk.symm⟩⟩⟩
    have hprog : Nat.progressionSeqSum (fun _ ↦ 1) N d = ((N / d : ℕ) : ℝ) := by
      rw [Nat.progressionSeqSum_def, Finset.sum_const, hcard, Finset.card_map,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [Nat.progressionRemainder_apply, hprog]; simp only [β, one_div, inv_mul_eq_div, abs_le]
    have hd_cast_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hsub1 : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd_cast_pos]
      exact_mod_cast (Nat.lt_mul_div_succ N hd_pos).le.trans_eq (mul_comm _ _)
    exact ⟨by linarith, by linarith [Nat.cast_div_le (m := N) (n := d) (α := ℝ)]⟩
  have hrem_le : ∑ d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D,
      |Nat.progressionRemainder (fun _ ↦ 1) N β (N : ℝ) d| ≤ D := by
    calc ∑ d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D,
          |Nat.progressionRemainder (fun _ ↦ 1) N β (N : ℝ) d|
        ≤ ∑ _d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D, (1 : ℝ) :=
          Finset.sum_le_sum hrem_one
      _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊D⌋₊, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors (Nat.mem_sieveDivisors_iff.mp hd).1,
             Nat.le_floor (Nat.mem_sieveDivisors_iff.mp hd).2⟩) fun _ _ _ ↦ zero_le_one
      _ ≤ D := by simpa using Nat.floor_le (by positivity : 0 ≤ D)
  have hup := Nat.siftedSeqSum_le_main_add_rem_of_isUpperMoebius hP_ne (N := N) β (N : ℝ)
    (fun _ _ ↦ zero_le_one) (by
      rw [funext (Nat.brunLadderWeight_apply true ∅ t 2 21 y)]
      exact Nat.isUpperMoebius_brunWeight_true _ (Nat.pairwiseDisjoint_brunLadderStep ∅ y _))
    hsupp_t
  have hlo := Nat.main_sub_rem_le_siftedSeqSum_of_isLowerMoebius hP_ne (N := N) β (N : ℝ)
    (fun _ _ ↦ zero_le_one) (by
      rw [funext (Nat.brunLadderWeight_apply false ∅ t 2 21 y)]
      exact Nat.isLowerMoebius_brunWeight_false _ (Nat.pairwiseDisjoint_brunLadderStep ∅ y _))
    hsupp_f
  have hrem_up : ∑ d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D,
      |Nat.brunLadderWeight true ∅ t 2 21 y d| * |Nat.progressionRemainder (fun _ ↦ 1) N β N d| ≤
      D :=
    (Finset.sum_le_sum fun d _ ↦ mul_le_of_le_one_left (abs_nonneg _)
      (Nat.abs_brunLadderWeight_le_one true ∅ t 2 21 y d)).trans hrem_le
  have hrem_lo : ∑ d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D,
      |Nat.brunLadderWeight false ∅ t 2 21 y d| * |Nat.progressionRemainder (fun _ ↦ 1) N β N d| ≤
      D :=
    (Finset.sum_le_sum fun d _ ↦ mul_le_of_le_one_left (abs_nonneg _)
      (Nat.abs_brunLadderWeight_le_one false ∅ t 2 21 y d)).trans hrem_le
  have hm1 : (N : ℝ) * ∑ d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D,
      Nat.brunLadderWeight true ∅ t 2 21 y d * β d ≤ (N : ℝ) * V + 4 * θ * (N : ℝ) * V :=
    (mul_le_mul_of_nonneg_left (hmain_hi.trans (mul_le_mul_of_nonneg_right hexp_le hV_nn))
      (Nat.cast_nonneg N)).trans_eq (by ring)
  have hm2 : (N : ℝ) * V - 4 * θ * (N : ℝ) * V ≤
      (N : ℝ) * ∑ d ∈ Nat.sieveDivisors (Nat.siftingPrimeProd ∅ y) D,
        Nat.brunLadderWeight false ∅ t 2 21 y d * β d :=
    (by ring : (N : ℝ) * V - 4 * θ * (N : ℝ) * V = (N : ℝ) * ((1 - 4 * θ) * V)).trans_le
      (mul_le_mul_of_nonneg_left hmain_lo (Nat.cast_nonneg N))
  rw [abs_le]; exact ⟨by linarith, by linarith⟩


end ProbabilityTheory

end
