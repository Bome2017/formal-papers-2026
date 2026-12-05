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
public import Papers.arxiv_2611_13753.PrimeSums
public import Papers.arxiv_2611_13753.CovarianceIntegrals
public import Papers.arxiv_2611_13753.ModelMeans
public import Papers.arxiv_2611_13753.ModelSmallOutputs
public import Papers.arxiv_2611_13753.ModelDependence
public import Papers.arxiv_2611_13753.PNTPartialSum

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.Probability.Coupling.PseudoMinorization
import PaperLib.Probability.SteinMethod.MultivariatePoisson
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli Model Covariance Matrix

Formalizes Section 6.4 ("The model covariance matrix") of `arXiv:2611.13753v1`:
- uniform Bernoulli-to-Poisson covariance approximation on `α log_2 x ≤ q ≤ β log_2 x`;
- small- and large-`q` covariance tail bounds;
- full random-model covariance convergence `(log_3 x / log_2 x) Cov_B(Z_i, Z_j) → (Σ_K)_{ij}`
  (`eq:modelcov`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ArithmeticFunction

namespace ProbabilityTheory

open ArithmeticFunction

section LocalPoissonCovApprox

private def coordEvent (K : ℕ) (i : Fin (K + 1)) : Set (Fin 2 → ℕ) :=
  if i.1 = 0 then {v : Fin 2 → ℕ | 2 ≤ v 0}
  else if i.1 = 1 then {v : Fin 2 → ℕ | 1 ≤ v 0 ∧ 1 ≤ v 1}
  else {v : Fin 2 → ℕ | v 0 = i.1}

private lemma modelCoordInd_eq_sum_leCam_event {K : ℕ} (y : ℝ) (q : ℕ) (_hq5 : 5 ≤ q)
    (i : Fin (K + 1)) :
    let J := ↥(Nat.primesLE ⌊y⌋₊)
    let P : Measure (J → Bool) := bernoulliPrimeMeasure y
    let X : J → (J → Bool) → (Fin 2 → ℕ) := fun p ω k ↦
      if k = 0 then (if p.1 ≡ 1 [MOD q] ∧ ω p = true then 1 else 0)
      else (if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ ω p = true then 1 else 0)
    (∀ ω, modelCoordInd K y i q ω =
        Set.indicator (coordEvent K i) (fun _ ↦ (1 : ℝ)) (∑ p : J, X p ω)) ∧
      (∫ ω, modelCoordInd K y i q ω ∂P =
        (P.map (fun ω ↦ ∑ p : J, X p ω)).real (coordEvent K i)) := by
  classical
  intro J P X
  have hsum0 : ∀ ω, (∑ p : J, X p ω) 0 = modelClassCountPlus y q ω := fun ω ↦ by
    rw [Finset.sum_apply, modelClassCountPlus_def, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p.1 ≡ 1 [MOD q] <;> by_cases h2 : ω p = true <;> simp [X, h1, h2]
  have hsum1 : ∀ ω, (∑ p : J, X p ω) 1 = modelClassCountMinus y q ω := fun ω ↦ by
    rw [Finset.sum_apply, modelClassCountMinus_def, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] <;> by_cases h2 : ω p = true <;> simp [X, h1, h2]
  have hpt : ∀ ω, modelCoordInd K y i q ω =
      Set.indicator (coordEvent K i) (fun _ ↦ (1 : ℝ)) (∑ p : J, X p ω) := fun ω ↦ by
    rw [modelCoordInd_def, Set.indicator_apply]; dsimp [coordEvent]
    by_cases hi0 : i.1 = 0
    · simp [hi0, hsum0]
    · by_cases hi1 : i.1 = 1
      · simp [hi1, hsum0, hsum1]
      · simp [hi0, hi1, hsum0]
  refine ⟨hpt, ?_⟩
  have hmeas : Measurable (fun ω ↦ ∑ p : J, X p ω) :=
    Finset.measurable_sum Finset.univ fun p _ ↦ Measurable.of_discrete (f := X p)
  have hind : (fun ω ↦ modelCoordInd K y i q ω) =
      Set.indicator ((fun ω ↦ ∑ p : J, X p ω) ⁻¹' coordEvent K i) (fun _ ↦ (1 : ℝ)) := by
    ext ω; rw [hpt ω, Set.indicator_apply, Set.indicator_apply]; simp
  rw [hind, integral_indicator (hmeas (MeasurableSet.of_discrete)), integral_const, smul_eq_mul,
    mul_one, measureReal_def, Measure.restrict_apply_univ,
    ← Measure.map_apply hmeas (MeasurableSet.of_discrete)]; rfl

private lemma poissonLocalCov_eq_pi_finTwo {K : ℕ} (i j : Fin (K + 1)) (a : ℝ≥0) :
    let π : Measure (Fin 2 → ℕ) := Measure.pi (fun _ : Fin 2 ↦ poissonMeasure a)
    poissonLocalCov i.1 j.1 (a : ℝ) =
      π.real (coordEvent K i ∩ coordEvent K j) -
        π.real (coordEvent K i) * π.real (coordEvent K j) := by
  classical
  intro π
  rw [poissonLocalCov_eq_covariance i.1 j.1 a,
    covariance_eq_sub (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rcases i.1 with _ | _ | r <;> simp <;> split_ifs <;> norm_num))
      (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rcases j.1 with _ | _ | s <;> simp <;> split_ifs <;> norm_num))]
  let e2 : (Fin 2 → ℕ) ≃ᵐ ℕ × ℕ := MeasurableEquiv.piFinTwo (fun _ ↦ ℕ)
  have hmp : MeasurePreserving e2 π ((poissonMeasure a).prod (poissonMeasure a)) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 ↦ poissonMeasure a)
  have hind_match : ∀ (k : Fin (K + 1)) (v : Fin 2 → ℕ),
      poissonIndicator k.1 (e2 v) =
        Set.indicator (coordEvent K k) (fun _ ↦ (1 : ℝ)) v := fun k v ↦ by
    have hev0 : (e2 v).1 = v 0 := rfl; have hev1 : (e2 v).2 = v 1 := rfl
    rw [Set.indicator_apply]; dsimp [coordEvent]
    by_cases hk0 : k.1 = 0
    · simp [hk0, hev0]
    · by_cases hk1 : k.1 = 1
      · simp [hk1, hev0, hev1]
      · obtain ⟨m, hm⟩ : ∃ m, k.1 = m + 2 := ⟨k.1 - 2, by omega⟩
        simp [hm, hev0]
  have h1 : ∀ k : Fin (K + 1),
      ∫ ω, poissonIndicator k.1 ω ∂((poissonMeasure a).prod (poissonMeasure a)) =
        π.real (coordEvent K k) := fun k ↦ by
    rw [← hmp.integral_comp' (g := poissonIndicator k.1)]
    have hfun : (fun v ↦ poissonIndicator k.1 (e2 v)) =
        Set.indicator (coordEvent K k) (fun _ ↦ (1 : ℝ)) := funext (hind_match k)
    rw [hfun, integral_indicator (MeasurableSet.of_discrete), integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply_univ]
    rfl
  have h2 : ∫ ω, poissonIndicator i.1 ω * poissonIndicator j.1 ω
        ∂((poissonMeasure a).prod (poissonMeasure a)) =
      π.real (coordEvent K i ∩ coordEvent K j) := by
    rw [← hmp.integral_comp' (g := fun ω ↦ poissonIndicator i.1 ω * poissonIndicator j.1 ω)]
    have hfun : (fun v ↦ poissonIndicator i.1 (e2 v) * poissonIndicator j.1 (e2 v)) =
        Set.indicator (coordEvent K i ∩ coordEvent K j) (fun _ ↦ (1 : ℝ)) := by
      ext v
      rw [hind_match i v, hind_match j v, Set.indicator_apply, Set.indicator_apply,
        Set.indicator_apply]
      by_cases hi : v ∈ coordEvent K i <;> by_cases hj : v ∈ coordEvent K j <;> simp [hi, hj]
    rw [hfun, integral_indicator (MeasurableSet.of_discrete), integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply_univ]
    rfl
  change (∫ ω, poissonIndicator i.1 ω * poissonIndicator j.1 ω
        ∂((poissonMeasure a).prod (poissonMeasure a))) -
      (∫ ω, poissonIndicator i.1 ω ∂((poissonMeasure a).prod (poissonMeasure a))) *
        (∫ ω, poissonIndicator j.1 ω ∂((poissonMeasure a).prod (poissonMeasure a))) = _
  rw [h2, h1 i, h1 j]

private lemma sum_inv_sq_primesMod_le {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {a : ℤ} (ha : a = 1 ∨ a = -1) (y : ℝ) :
    ∑ p ∈ Nat.primesMod q a y, (1 / (p : ℝ) ^ 2) ≤ 8 / (q : ℝ) ^ 2 := by
  have hy_split : ∀ p ∈ Nat.primesMod q a y, q < p ∧ (a = 1 → p % q = 1) ∧
      (a = -1 → q ∣ p + 1) := fun p hp ↦ by
    rcases Nat.mem_primesMod_iff.mp hp with ⟨hp_pr, _, hmod⟩
    have hp2 : 2 ≤ p := hp_pr.two_le
    have hqp : q < p := by
      by_contra hle; have hpq : p ≤ q := not_lt.mp hle
      rcases ha with rfl | rfl
      · obtain ⟨k, hk⟩ := Int.ModEq.dvd hmod.symm
        have : 1 ≤ k := by nlinarith
        nlinarith
      · obtain ⟨k, hk⟩ := (by simpa [sub_neg_eq_add] using Int.ModEq.dvd hmod.symm :
          (q : ℤ) ∣ (p : ℤ) + 1)
        have hk1 : 1 ≤ k := by nlinarith
        have hk2 : k < 2 := by nlinarith
        have hkeq : k = 1 := by omega
        subst hkeq
        have h2dvd : 2 ∣ q - 1 := (hq.even_sub_one (by omega)).two_dvd
        have hp2eq : p = 2 :=
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp (by omega : 2 ∣ p)).symm
        omega
    refine ⟨hqp, fun ha1 ↦ ?_, fun ha1 ↦ ?_⟩
    · subst ha1; simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] using
        Int.natCast_modEq_iff.mp hmod
    · subst ha1
      exact Int.natCast_dvd_natCast.mp (by simpa [sub_neg_eq_add] using Int.ModEq.dvd hmod.symm)
  let N : ℕ := ⌊max 0 y⌋₊ + 1
  let κ : ℕ → ℕ := fun p ↦ p / q + 1
  have hκ_inj : ∀ p₁ ∈ Nat.primesMod q a y, ∀ p₂ ∈ Nat.primesMod q a y,
      κ p₁ = κ p₂ → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rcases hy_split p₁ hp₁ with ⟨_, h1p₁, h2p₁⟩; rcases hy_split p₂ hp₂ with ⟨_, h1p₂, h2p₂⟩
    have hdiv_eq : p₁ / q = p₂ / q := by dsimp [κ] at heq; omega
    have hd1 := Nat.div_add_mod p₁ q; have hd2 := Nat.div_add_mod p₂ q
    rcases ha with rfl | rfl
    · rw [h1p₁ rfl] at hd1; rw [h1p₂ rfl] at hd2; rw [hdiv_eq] at hd1; omega
    · obtain ⟨m₁, hm₁⟩ := h2p₁ rfl; obtain ⟨m₂, hm₂⟩ := h2p₂ rfl
      have hlt1 := Nat.mod_lt p₁ (by omega : 0 < q); have hlt2 := Nat.mod_lt p₂ (by omega : 0 < q)
      have hm1' : p₁ / q < m₁ := Nat.lt_of_mul_lt_mul_left (by omega : q * (p₁ / q) < q * m₁)
      have hm1'' : m₁ ≤ p₁ / q + 1 :=
        Nat.le_of_mul_le_mul_left (by nlinarith : q * m₁ ≤ q * (p₁ / q + 1)) (by omega)
      have hm2' : p₂ / q < m₂ := Nat.lt_of_mul_lt_mul_left (by omega : q * (p₂ / q) < q * m₂)
      have hm2'' : m₂ ≤ p₂ / q + 1 :=
        Nat.le_of_mul_le_mul_left (by nlinarith : q * m₂ ≤ q * (p₂ / q + 1)) (by omega)
      have hm_eq1 : m₁ = p₁ / q + 1 := by omega
      have hm_eq2 : m₂ = p₂ / q + 1 := by omega
      rw [hm_eq1] at hm₁; rw [hm_eq2] at hm₂; rw [hdiv_eq] at hm₁; omega
  have hκ_mem : ∀ p ∈ Nat.primesMod q a y, κ p ∈ Finset.Icc 1 N := fun p hp ↦
    Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.add_le_add_right
      ((Nat.div_le_self p q).trans (Nat.le_floor (le_max_of_le_right
        (Nat.mem_primesMod_iff.mp hp).2.1))) 1⟩
  have hκ_le : ∀ p ∈ Nat.primesMod q a y,
      (1 / (p : ℝ) ^ 2) ≤ (4 / (q : ℝ) ^ 2) * (1 / ((κ p : ℝ) ^ 2)) := fun p hp ↦ by
    rcases hy_split p hp with ⟨hqp, _, _⟩
    have hp2 : 2 ≤ p := (Nat.mem_primesMod_iff.mp hp).1.two_le
    have hmul_le : κ p * q ≤ 2 * p := by
      have : 1 ≤ p / q := Nat.div_pos hqp.le (by omega)
      have := Nat.div_mul_le_self p q; dsimp [κ]; nlinarith
    have hp_ge : (κ p : ℝ) * (q : ℝ) / 2 ≤ (p : ℝ) := by
      have : (κ p : ℝ) * (q : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hmul_le
      linarith
    have hsq : ((κ p : ℝ) * (q : ℝ) / 2) ^ 2 ≤ (p : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hp_ge 2
    rw [one_div, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) ≤ (p : ℝ) ^ 2 / ((κ p : ℝ) * (q : ℝ) / 2) ^ 2 :=
          (one_le_div (by positivity)).mpr hsq
      _ = (4 / (q : ℝ) ^ 2) * (1 / ((κ p : ℝ) ^ 2)) * (p : ℝ) ^ 2 := by field_simp; ring
  have himg := Finset.sum_image (f := fun k : ℕ ↦ (1 / ((k : ℝ) ^ 2)))
    (fun p₁ hp₁ p₂ hp₂ h ↦ hκ_inj p₁ (Finset.mem_coe.mp hp₁) p₂ (Finset.mem_coe.mp hp₂) h)
  calc ∑ p ∈ Nat.primesMod q a y, (1 / (p : ℝ) ^ 2)
      ≤ (4 / (q : ℝ) ^ 2) * ∑ p ∈ Nat.primesMod q a y, (1 / ((κ p : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hκ_le
    _ ≤ (4 / (q : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 N, (1 / ((k : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← himg]; exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hκ_mem) (fun _ _ _ ↦ by positivity)
    _ ≤ (4 / (q : ℝ) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (Nat.sum_inv_sq_Icc_le_two N) (by positivity)
    _ = 8 / (q : ℝ) ^ 2 := by ring

/-- Uniform Bernoulli-to-Poisson covariance approximation (`eq:APmain` + Le Cam) for primes
`5 ≤ q ≤ Q(x)`. -/
theorem abs_cov_modelCoordInd_sub_poissonLocalCov_le (K : ℕ) (_hK : 2 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ), q.Prime → 5 ≤ q → (q : ℝ) ≤ cutoffQ x →
      ∀ i j : Fin (K + 1),
        |cov[modelCoordInd K (cutoffY x) i q, modelCoordInd K (cutoffY x) j q;
            bernoulliPrimeMeasure (cutoffY x)] -
            poissonLocalCov i.1 j.1 (Real.iterLog 2 x / (q : ℝ))| ≤
          C * ((Real.iterLog 4 x + Real.log (2 * (q : ℝ))) / (q : ℝ) +
            Real.iterLog 2 x / ((q : ℝ) ^ 2) + ((q : ℝ) ^ 2)⁻¹) := by
  obtain ⟨C₁, hC₁, hAP⟩ := abs_reciprocalPrimeClassSum_sub_le_main
  refine ⟨12 * C₁ + 60, by positivity, ?_⟩
  filter_upwards [hAP, eventually_cutoff_ranges,
    (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 4).eventually_gt_atTop 0]
    with x hxAP _hxCut hl2_pos hl4_pos q hq hq5 hqQ i j
  let J := ↥(Nat.primesLE ⌊cutoffY x⌋₊)
  let P := bernoulliPrimeMeasure (cutoffY x)
  let g : J → Bool → (Fin 2 → ℕ) := fun p b k ↦
    if k = 0 then (if p.1 ≡ 1 [MOD q] ∧ b = true then 1 else 0)
    else (if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ b = true then 1 else 0)
  let X : J → (J → Bool) → (Fin 2 → ℕ) := fun p ω ↦ g p (ω p)
  have hX_meas : ∀ p : J, Measurable (X p) := fun p ↦
    (Measurable.of_discrete (f := g p)).comp (measurable_pi_apply p)
  have hX_ind : iIndepFun X P :=
    iIndepFun_pi (X := g) fun _ ↦ Measurable.of_discrete.aemeasurable
  have hnot : ∀ p : ℕ, ¬ (p ≡ 1 [MOD q] ∧ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)]) := by
    intro p ⟨h1, h2⟩
    have h12 : (1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] := (Int.natCast_modEq_iff.mpr h1).symm.trans h2
    have hdvd : (q : ℤ) ∣ 2 := by
      simpa [show (1 : ℤ) - (-1) = 2 by norm_num] using Int.ModEq.dvd h12.symm
    have hqle : (q : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
    omega
  have hX_sum : ∀ p ω, ∑ k : Fin 2, X p ω k ≤ 1 := fun p ω ↦ by
    rw [Fin.sum_univ_two]; dsimp [X, g]
    by_cases h1 : p.1 ≡ 1 [MOD q] ∧ ω p = true
    · have h2 : ¬ ((p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)]) := fun h2 ↦ hnot p.1 ⟨h1.1, h2⟩
      simp [h1, h2]
    · simp only [h1, ↓reduceIte, zero_add]; split_ifs <;> norm_num
  let p_rate : J → Fin 2 → ℝ≥0 := fun p k ↦
    ⟨P.real {ω | X p ω = Pi.single k 1}, measureReal_nonneg⟩
  let r : Fin 2 → ℝ≥0 := fun k ↦ ∑ p : J, p_rate p k
  have hprob_true : ∀ p : J, P.real {ω : J → Bool | ω p = true} = 1 / (p.1 : ℝ) := fun p ↦ by
    have hmp : MeasurePreserving (fun ω : J → Bool ↦ ω p) P
        (bernoulliMeasure true false (primeInvUnitInterval p.1)) := measurePreserving_eval _ p
    have hev : {ω : J → Bool | ω p = true} = (fun ω ↦ ω p) ⁻¹' {true} := by ext; simp
    rw [hev, measureReal_def, ← Measure.map_apply (measurable_pi_apply p)
        (measurableSet_singleton true), hmp.map_eq, ← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl
        (by decide), primeInvUnitInterval_def]
  have hrate0 : ∀ p : J, (p_rate p 0 : ℝ) =
      if p.1 ≡ 1 [MOD q] then 1 / (p.1 : ℝ) else 0 := fun p ↦ by
    have hset : {ω : J → Bool | X p ω = Pi.single 0 1} =
        {ω | p.1 ≡ 1 [MOD q] ∧ ω p = true} := by
      ext ω; simp only [Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_two, X, g]
      refine ⟨fun ⟨h0, _⟩ ↦ by by_cases h : p.1 ≡ 1 [MOD q] ∧ ω p = true <;> simp_all,
        fun h1 ↦ ?_⟩
      have h2 : ¬ ((p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)]) := fun h2 ↦ hnot p.1 ⟨h1.1, h2⟩
      simp [h1, h2]
    change P.real {ω | X p ω = Pi.single 0 1} = _
    rw [hset]
    by_cases h1 : p.1 ≡ 1 [MOD q]
    · simp only [h1, true_and, ↓reduceIte]; exact hprob_true p
    · simp [h1]
  have hrate1 : ∀ p : J, (p_rate p 1 : ℝ) =
      if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] then 1 / (p.1 : ℝ) else 0 := fun p ↦ by
    have hset : {ω : J → Bool | X p ω = Pi.single 1 1} =
        {ω | (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ ω p = true} := by
      ext ω; simp only [Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_two, X, g]
      refine ⟨fun ⟨_, h1⟩ ↦ by by_cases h : (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] ∧ ω p = true <;>
          simp_all, fun h2 ↦ ?_⟩
      have h1 : ¬ (p.1 ≡ 1 [MOD q]) := fun h1 ↦ hnot p.1 ⟨h1, h2.1⟩
      simp [h1, h2]
    change P.real {ω | X p ω = Pi.single 1 1} = _
    rw [hset]
    by_cases h2 : (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)]
    · simp only [h2, true_and, ↓reduceIte]; exact hprob_true p
    · simp [h2]
  have hr0_eq : (r 0 : ℝ) = reciprocalPrimeClassSum q 1 (cutoffY x) := by
    dsimp [r]; push_cast; simp_rw [hrate0]
    rw [reciprocalPrimeClassSum_def, Nat.primesMod_def, Finset.sum_filter,
      ← Finset.sum_coe_sort (Nat.primesLE ⌊cutoffY x⌋₊)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp1 : p.1 ≡ 1 [MOD q]
    · have hp1' : (p.1 : ℤ) ≡ 1 [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hp1
      simp [hp1, hp1']
    · have hp1' : ¬ ((p.1 : ℤ) ≡ 1 [ZMOD (q : ℤ)]) := mt Int.natCast_modEq_iff.mp hp1
      simp [hp1, hp1']
  have hr1_eq : (r 1 : ℝ) = reciprocalPrimeClassSum q (-1) (cutoffY x) := by
    dsimp [r]; push_cast; simp_rw [hrate1]
    rw [reciprocalPrimeClassSum_def, Nat.primesMod_def, Finset.sum_filter,
      ← Finset.sum_coe_sort (Nat.primesLE ⌊cutoffY x⌋₊)]
  have hlecam := tvDist_map_sum_pi_poissonMeasure_div_two_le_sum_sq
    hX_meas hX_ind (fun p ↦ ae_of_all P (hX_sum p))
  dsimp only at hlecam
  have hsum_sq : (∑ p : J, (∑ k : Fin 2, (p_rate p k : ℝ)) ^ 2) ≤ 16 / (q : ℝ) ^ 2 := by
    have hterm : ∀ p : J, (∑ k : Fin 2, (p_rate p k : ℝ)) ^ 2 =
        (p_rate p 0 : ℝ) ^ 2 + (p_rate p 1 : ℝ) ^ 2 := fun p ↦ by
      rw [Fin.sum_univ_two]
      have h01 : (p_rate p 0 : ℝ) * (p_rate p 1 : ℝ) = 0 := by
        rw [hrate0 p, hrate1 p]
        by_cases h1 : p.1 ≡ 1 [MOD q]
        · have h2 : ¬ ((p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)]) := fun h2 ↦ hnot p.1 ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      linarith [show ((p_rate p 0 : ℝ) + (p_rate p 1 : ℝ)) ^ 2 =
        (p_rate p 0 : ℝ) ^ 2 + (p_rate p 1 : ℝ) ^ 2 + 2 * ((p_rate p 0 : ℝ) * (p_rate p 1 : ℝ))
        by ring]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h0_le : (∑ p : J, (p_rate p 0 : ℝ) ^ 2) ≤ 8 / (q : ℝ) ^ 2 := by
      have h0eq : (∑ p : J, (p_rate p 0 : ℝ) ^ 2) =
          ∑ p ∈ Nat.primesMod q 1 (cutoffY x), (1 / (p : ℝ) ^ 2) := by
        simp_rw [hrate0]; rw [Nat.primesMod_def, Finset.sum_filter,
          ← Finset.sum_coe_sort (Nat.primesLE ⌊cutoffY x⌋₊)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp1 : p.1 ≡ 1 [MOD q]
        · have hp1' : (p.1 : ℤ) ≡ 1 [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hp1
          simp [hp1, hp1']
        · have hp1' : ¬ ((p.1 : ℤ) ≡ 1 [ZMOD (q : ℤ)]) := mt Int.natCast_modEq_iff.mp hp1
          simp [hp1, hp1']
      rw [h0eq]; exact sum_inv_sq_primesMod_le hq hq5 (Or.inl rfl) (cutoffY x)
    have h1_le : (∑ p : J, (p_rate p 1 : ℝ) ^ 2) ≤ 8 / (q : ℝ) ^ 2 := by
      have h1eq : (∑ p : J, (p_rate p 1 : ℝ) ^ 2) =
          ∑ p ∈ Nat.primesMod q (-1) (cutoffY x), (1 / (p : ℝ) ^ 2) := by
        simp_rw [hrate1]; rw [Nat.primesMod_def, Finset.sum_filter,
          ← Finset.sum_coe_sort (Nat.primesLE ⌊cutoffY x⌋₊)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
      rw [h1eq]; exact sum_inv_sq_primesMod_le hq hq5 (Or.inr rfl) (cutoffY x)
    exact (add_le_add h0_le h1_le).trans_eq (by ring)
  have hq_ge5 : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let a : ℝ := Real.iterLog 2 x / (q : ℝ)
  let aNN : ℝ≥0 := ⟨a, div_nonneg hl2_pos.le hq_pos.le⟩
  let πr : Measure (Fin 2 → ℕ) := Measure.pi fun k : Fin 2 ↦ poissonMeasure (r k)
  let πa : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ poissonMeasure aNN
  have htv_po : tvDist πr πa / 2 ≤ |(r 0 : ℝ) - a| + |(r 1 : ℝ) - a| := by
    have h := tvDist_pi_poissonMeasure_div_two_le r (fun _ ↦ aNN)
    simpa [πr, πa, Fin.sum_univ_two, show (aNN : ℝ) = a from rfl] using h
  have hap0 := hxAP q hq hq5 hqQ 1 (Or.inl rfl)
  have hap1 := hxAP q hq hq5 hqQ (-1) (Or.inr rfl)
  rw [← hr0_eq] at hap0; rw [← hr1_eq] at hap1
  have ha_diff : |(Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1) - a| ≤
      2 * Real.iterLog 4 x / (q : ℝ) + 2 * Real.iterLog 2 x / (q : ℝ) ^ 2 := by
    have heq : (Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1) - a =
        Real.iterLog 2 x / ((q : ℝ) * ((q : ℝ) - 1)) - Real.iterLog 4 x / ((q : ℝ) - 1) := by
      dsimp [a]; field_simp; ring
    rw [heq]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg hl2_pos.le (mul_pos hq_pos hq1_pos).le),
      abs_of_nonneg (div_nonneg hl4_pos.le hq1_pos.le)]
    have hq_quad : (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by nlinarith
    have h1 : Real.iterLog 2 x / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        2 * Real.iterLog 2 x / (q : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hq_pos hq1_pos) (sq_pos_of_pos hq_pos)]
      nlinarith [mul_le_mul_of_nonneg_left hq_quad hl2_pos.le]
    have h2 : Real.iterLog 4 x / ((q : ℝ) - 1) ≤ 2 * Real.iterLog 4 x / (q : ℝ) := by
      rw [div_le_div_iff₀ hq1_pos hq_pos]; nlinarith
    linarith
  have hr_bd : ∀ k : Fin 2, |(r k : ℝ) - a| ≤ C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) +
      2 * Real.iterLog 4 x / (q : ℝ) + 2 * Real.iterLog 2 x / (q : ℝ) ^ 2 := fun k ↦ by
    have hk : |(r k : ℝ) - (Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1)| ≤
        C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) :=
      Fin.cases hap0 (fun m ↦ by fin_cases m; exact hap1) k
    exact (abs_sub_le _ ((Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1)) _).trans
      (by linarith)
  have hr0_bd := hr_bd 0; have hr1_bd := hr_bd 1
  have hS_meas : Measurable (fun ω ↦ ∑ p : J, X p ω) :=
    Finset.measurable_sum Finset.univ fun p _ ↦ hX_meas p
  have hprob : (P.map (fun ω ↦ ∑ p : J, X p ω)) Set.univ = πr Set.univ := by
    rw [Measure.map_apply hS_meas MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]
  let δ : ℝ := 16 / (q : ℝ) ^ 2 + 2 * (C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) +
      2 * Real.iterLog 4 x / (q : ℝ) + 2 * Real.iterLog 2 x / (q : ℝ) ^ 2)
  have hE_diff : ∀ E : Set (Fin 2 → ℕ),
      |(P.map (fun ω ↦ ∑ p : J, X p ω)).real E - πa.real E| ≤ δ := fun E ↦ by
    have h1 := (abs_measureReal_sub_le_tvDist_div_two hprob
      (MeasurableSet.of_discrete (s := E))).trans (hlecam.trans hsum_sq)
    have hprob2 : πr Set.univ = πa Set.univ := by rw [measure_univ, measure_univ]
    have h2 := (abs_measureReal_sub_le_tvDist_div_two hprob2
      (MeasurableSet.of_discrete (s := E))).trans htv_po
    exact (abs_sub_le _ (πr.real E) _).trans (by linarith)
  have hZi_eq := modelCoordInd_eq_sum_leCam_event (K := K) (cutoffY x) q hq5 i
  have hZj_eq := modelCoordInd_eq_sum_leCam_event (K := K) (cutoffY x) q hq5 j
  have hZij_int : ∫ ω, modelCoordInd K (cutoffY x) i q ω * modelCoordInd K (cutoffY x) j q ω ∂P =
      (P.map (fun ω ↦ ∑ p : J, X p ω)).real (coordEvent K i ∩ coordEvent K j) := by
    have hfun : (fun ω ↦ modelCoordInd K (cutoffY x) i q ω *
          modelCoordInd K (cutoffY x) j q ω) =
        Set.indicator ((fun ω ↦ ∑ p : J, X p ω) ⁻¹' (coordEvent K i ∩ coordEvent K j))
          (fun _ ↦ (1 : ℝ)) := by
      classical
      ext ω; rw [hZi_eq.1 ω, hZj_eq.1 ω]
      simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_inter_iff]
      split_ifs with h1 h2 h3 <;> simp <;> tauto
    rw [hfun, integral_indicator (hS_meas (MeasurableSet.of_discrete)), integral_const,
      smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
      ← Measure.map_apply hS_meas (MeasurableSet.of_discrete)]
    rfl
  have hcov_P : cov[modelCoordInd K (cutoffY x) i q, modelCoordInd K (cutoffY x) j q; P] =
      (P.map (fun ω ↦ ∑ p : J, X p ω)).real (coordEvent K i ∩ coordEvent K j) -
        (P.map (fun ω ↦ ∑ p : J, X p ω)).real (coordEvent K i) *
          (P.map (fun ω ↦ ∑ p : J, X p ω)).real (coordEvent K j) := by
    have hmem_ind : ∀ k : Fin (K + 1), MemLp (modelCoordInd K (cutoffY x) k q) 2 P := fun k ↦
      MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [modelCoordInd_def, Real.norm_eq_abs]; split_ifs <;> norm_num)
    rw [covariance_eq_sub (hmem_ind i) (hmem_ind j)]
    change (∫ ω, modelCoordInd K (cutoffY x) i q ω * modelCoordInd K (cutoffY x) j q ω ∂P) -
        (∫ ω, modelCoordInd K (cutoffY x) i q ω ∂P) *
          (∫ ω, modelCoordInd K (cutoffY x) j q ω ∂P) = _
    rw [hZij_int, hZi_eq.2, hZj_eq.2]
  have hcov_π := poissonLocalCov_eq_pi_finTwo (K := K) i j aNN
  change poissonLocalCov i.1 j.1 a = πa.real (coordEvent K i ∩ coordEvent K j) -
      πa.real (coordEvent K i) * πa.real (coordEvent K j) at hcov_π
  rw [hcov_P, hcov_π]
  let p1 := (P.map (fun ω ↦ ∑ p : J, X p ω)).real (coordEvent K i)
  let p2 := (P.map (fun ω ↦ ∑ p : J, X p ω)).real (coordEvent K j)
  let p12 := (P.map (fun ω ↦ ∑ p : J, X p ω)).real (coordEvent K i ∩ coordEvent K j)
  let q1 := πa.real (coordEvent K i)
  let q2 := πa.real (coordEvent K j)
  let q12 := πa.real (coordEvent K i ∩ coordEvent K j)
  have hmul_bd : |p1 * p2 - q1 * q2| ≤ |p1 - q1| + |p2 - q2| := by
    have hp2_bd : |p2| ≤ 1 := (abs_of_nonneg measureReal_nonneg).symm ▸ measureReal_le_one
    have hq1_bd : |q1| ≤ 1 := (abs_of_nonneg measureReal_nonneg).symm ▸ measureReal_le_one
    calc |p1 * p2 - q1 * q2| = |(p1 - q1) * p2 + q1 * (p2 - q2)| := by ring_nf
      _ ≤ |p1 - q1| * |p2| + |q1| * |p2 - q2| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |p1 - q1| * 1 + 1 * |p2 - q2| :=
          add_le_add (mul_le_mul_of_nonneg_left hp2_bd (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hq1_bd (abs_nonneg _))
      _ = |p1 - q1| + |p2 - q2| := by ring
  have h12_diff : |p12 - q12| ≤ δ := hE_diff (coordEvent K i ∩ coordEvent K j)
  have h1_diff : |p1 - q1| ≤ δ := hE_diff (coordEvent K i)
  have h2_diff : |p2 - q2| ≤ δ := hE_diff (coordEvent K j)
  have h3δ : |p12 - p1 * p2 - (q12 - q1 * q2)| ≤ 3 * δ := by
    rw [show p12 - p1 * p2 - (q12 - q1 * q2) = (p12 - q12) - (p1 * p2 - q1 * q2) by ring]
    exact (abs_sub _ _).trans
      ((add_le_add h12_diff (hmul_bd.trans (add_le_add h1_diff h2_diff))).trans_eq (by ring))
  refine h3δ.trans ?_
  have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hqsq : ((q : ℝ) ^ 2)⁻¹ = 1 / (q : ℝ) ^ 2 := (one_div _).symm
  dsimp [δ]; rw [hqsq]
  have h_1 : 48 * (1 / (q : ℝ) ^ 2) ≤ (12 * C₁ + 60) * (1 / (q : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_2 : 6 * C₁ * (Real.log (2 * (q : ℝ)) / (q : ℝ)) ≤
      (12 * C₁ + 60) * (Real.log (2 * (q : ℝ)) / (q : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlog_nn hq_pos.le)
  have h_3 : 12 * (Real.iterLog 4 x / (q : ℝ)) ≤
      (12 * C₁ + 60) * (Real.iterLog 4 x / (q : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hl4_pos.le hq_pos.le)
  have h_4 : 12 * (Real.iterLog 2 x / (q : ℝ) ^ 2) ≤
      (12 * C₁ + 60) * (Real.iterLog 2 x / (q : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hl2_pos.le (sq_nonneg _))
  have hL4 : Real.iterLog 4 x = Real.log (Real.log (Real.log (Real.log x))) := by
    simp [Real.iterLog_succ, Real.iterLog_zero]
  have hL2 : Real.iterLog 2 x = Real.log (Real.log x) := Real.iterLog_two x
  rw [hL4] at h_3; rw [hL2] at h_4
  calc 3 * (16 / (q : ℝ) ^ 2 + 2 * (C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) +
          2 * Real.log (Real.log (Real.log (Real.log x))) / (q : ℝ) +
          2 * Real.log (Real.log x) / (q : ℝ) ^ 2))
      = 48 * (1 / (q : ℝ) ^ 2) + 6 * C₁ * (Real.log (2 * (q : ℝ)) / (q : ℝ)) +
          12 * (Real.log (Real.log (Real.log (Real.log x))) / (q : ℝ)) +
          12 * (Real.log (Real.log x) / (q : ℝ) ^ 2) := by ring
    _ ≤ (12 * C₁ + 60) * (1 / (q : ℝ) ^ 2) + (12 * C₁ + 60) * (Real.log (2 * (q : ℝ)) / (q : ℝ)) +
          (12 * C₁ + 60) * (Real.log (Real.log (Real.log (Real.log x))) / (q : ℝ)) +
          (12 * C₁ + 60) * (Real.log (Real.log x) / (q : ℝ) ^ 2) :=
        add_le_add (add_le_add (add_le_add h_1 h_2) h_3) h_4
    _ = (12 * C₁ + 60) * ((Real.log (Real.log (Real.log (Real.log x))) +
          Real.log (2 * (q : ℝ))) / (q : ℝ) +
          Real.log (Real.log x) / (q : ℝ) ^ 2 + 1 / (q : ℝ) ^ 2) := by ring

end LocalPoissonCovApprox

section LargeQTailAndCovMatrix

private lemma bernoulliPrimeMeasure_two_eval_true (y : ℝ) (p₁ p₂ : ↥(Nat.primesLE ⌊y⌋₊))
    (hne : p₁ ≠ p₂) :
    ∫ ω, (if ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0) ∂bernoulliPrimeMeasure y =
      (1 / (p₁.1 : ℝ)) * (1 / (p₂.1 : ℝ)) := by
  let P := bernoulliPrimeMeasure y
  have hind : IndepFun (fun ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool ↦ ω p₁)
      (fun ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool ↦ ω p₂) P :=
    (iIndepFun_pi (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable).indepFun hne
  have hprod : (fun ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool ↦
        if ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0) =
      fun ω ↦ (if ω p₁ = true then (1 : ℝ) else 0) * (if ω p₂ = true then (1 : ℝ) else 0) := by
    ext ω; by_cases h1 : ω p₁ = true <;> by_cases h2 : ω p₂ = true <;> simp [h1, h2]
  rw [hprod]
  let f₁ : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  let f₂ : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  have hind_comp : IndepFun (f₁ ∘ fun ω ↦ ω p₁) (f₂ ∘ fun ω ↦ ω p₂) P :=
    hind.comp Measurable.of_discrete Measurable.of_discrete
  have hint_eq := hind_comp.integral_fun_mul_eq_mul_integral
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
  change ∫ ω, (f₁ ∘ fun ω ↦ ω p₁) ω * (f₂ ∘ fun ω ↦ ω p₂) ω ∂P = _
  rw [hint_eq]
  have heval : ∀ p : ↥(Nat.primesLE ⌊y⌋₊),
      ∫ ω, (if ω p = true then (1 : ℝ) else 0) ∂P = 1 / (p.1 : ℝ) := fun p ↦ by
    have hmp : MeasurePreserving (fun ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool ↦ ω p) P
        (bernoulliMeasure true false (primeInvUnitInterval p.1)) := measurePreserving_eval _ p
    have hind : (fun ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool ↦ if ω p = true then (1 : ℝ) else 0) =
        Set.indicator ((fun ω ↦ ω p) ⁻¹' {true}) (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : ω p = true <;> simp [h]
    rw [hind, integral_indicator ((measurable_pi_apply p) (measurableSet_singleton true)),
      integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
      ← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton true),
      hmp.map_eq, ← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
      primeInvUnitInterval_def]
  change (∫ ω, (if ω p₁ = true then (1 : ℝ) else 0) ∂P) *
      (∫ ω, (if ω p₂ = true then (1 : ℝ) else 0) ∂P) = _
  rw [heval p₁, heval p₂]

private lemma integral_modelCoordInd_le_const_mul_div_sq (K : ℕ) (_hK : 2 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ), q.Prime → 5 ≤ q →
      ∀ i : Fin (K + 1),
        ∫ ω, modelCoordInd K (cutoffY x) i q ω ∂bernoulliPrimeMeasure (cutoffY x) ≤
          C * (Real.iterLog 2 x / (q : ℝ)) ^ 2 := by
  obtain ⟨C_ap, hC_ap, hAP⟩ := reciprocalPrimeClassSum_le_all
  refine ⟨16 * C_ap ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_cutoff_ranges, eventually_ge_atTop (3 : ℝ),
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 2] with x hxCut hx3 hl2_ge2 q hq hq5 i
  let y := cutoffY x
  let J := ↥(Nat.primesLE ⌊y⌋₊)
  let P := bernoulliPrimeMeasure y
  let S_pos : Finset J := Finset.univ.filter fun p ↦ p.1 ≡ 1 [MOD q]
  let S_neg : Finset J := Finset.univ.filter fun p ↦ (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)]
  have hSp_sum : (∑ p ∈ S_pos, (1 / (p.1 : ℝ))) = reciprocalPrimeClassSum q 1 y := by
    trans (∑ p : J, if (p.1 : ℤ) ≡ 1 [ZMOD (q : ℤ)] then 1 / (p.1 : ℝ) else 0)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp1 : p.1 ≡ 1 [MOD q]
      · have hp1' : (p.1 : ℤ) ≡ 1 [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hp1
        simp [hp1, hp1']
      · have hp1' : ¬ ((p.1 : ℤ) ≡ 1 [ZMOD (q : ℤ)]) := mt Int.natCast_modEq_iff.mp hp1
        simp [hp1, hp1']
    · rw [reciprocalPrimeClassSum_def, Nat.primesMod_def, Finset.sum_filter]
      exact Finset.sum_coe_sort (Nat.primesLE ⌊y⌋₊)
        (fun p ↦ if (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] then 1 / (p : ℝ) else 0)
  have hSn_sum : (∑ p ∈ S_neg, (1 / (p.1 : ℝ))) = reciprocalPrimeClassSum q (-1) y := by
    trans (∑ p : J, if (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] then 1 / (p.1 : ℝ) else 0)
    · rw [Finset.sum_filter]
    · rw [reciprocalPrimeClassSum_def, Nat.primesMod_def, Finset.sum_filter]
      exact Finset.sum_coe_sort (Nat.primesLE ⌊y⌋₊)
        (fun p ↦ if (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] then 1 / (p : ℝ) else 0)
  have hy3 : 3 ≤ y := by
    have hQ2 : 2 ≤ cutoffQ x := by
      rw [cutoffQ_def]
      calc (2 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.iterLog 2 x) ^ 5 := pow_le_pow_left₀ (by norm_num) hl2_ge2 5
    have hQ4 : 16 ≤ (cutoffQ x) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (cutoffQ x) ^ 4 := pow_le_pow_left₀ (by norm_num) hQ2 4
    dsimp [y]; linarith [hxCut.2.2]
  have hlog3y_le : 1 + Real.log (Real.log (3 * y)) ≤ 2 * Real.iterLog 2 x := by
    have h3y_le : 3 * y ≤ x ^ 2 := by nlinarith [hxCut.2.1]
    have h1 : 1 < Real.log (3 * y) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hlogx_pos : 0 < Real.log x := by
      rw [← Real.log_one]; exact Real.log_lt_log zero_lt_one (by linarith)
    have h2 : Real.log (Real.log (3 * y)) ≤ Real.log (2 * Real.log x) :=
      Real.log_le_log (by linarith) ((Real.log_le_log (by positivity) h3y_le).trans_eq
        (Real.log_pow x 2))
    have h3 : Real.log (2 * Real.log x) = Real.log 2 + Real.iterLog 2 x := by
      rw [Real.log_mul two_ne_zero hlogx_pos.ne', Real.iterLog_succ, Real.iterLog_one]
    linarith [Real.log_two_le_one]
  have hqt : (q.totient : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq_ge5 : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hq_frac : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hr_le : ∀ a : ℤ, a = 1 ∨ a = -1 →
      reciprocalPrimeClassSum q a y ≤ 4 * C_ap * (Real.iterLog 2 x / (q : ℝ)) := fun a ha ↦ by
    refine (hAP q (by omega) a ha y hy3).trans ?_
    rw [hqt]
    calc C_ap * (1 + Real.log (Real.log (3 * y))) / ((q : ℝ) - 1)
        ≤ C_ap * (2 * Real.iterLog 2 x) / ((q : ℝ) - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3y_le hC_ap.le) hq1_pos.le
      _ = 2 * C_ap * (Real.iterLog 2 x / (q : ℝ)) * ((q : ℝ) / ((q : ℝ) - 1)) := by
          have : (0 : ℝ) < q := by positivity
          field_simp [hq1_pos.ne']
      _ ≤ 2 * C_ap * (Real.iterLog 2 x / (q : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hq_frac (by positivity)
      _ = 4 * C_ap * (Real.iterLog 2 x / (q : ℝ)) := by ring
  have hr0_le : (∑ p ∈ S_pos, (1 / (p.1 : ℝ))) ≤ 4 * C_ap * (Real.iterLog 2 x / (q : ℝ)) :=
    hSp_sum ▸ hr_le 1 (Or.inl rfl)
  have hr1_le : (∑ p ∈ S_neg, (1 / (p.1 : ℝ))) ≤ 4 * C_ap * (Real.iterLog 2 x / (q : ℝ)) :=
    hSn_sum ▸ hr_le (-1) (Or.inr rfl)
  by_cases hi1 : i.1 = 1
  · have hpt : ∀ ω, modelCoordInd K y i q ω ≤
        ∑ p₁ ∈ S_pos, ∑ p₂ ∈ S_neg, (if ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0) := by
      intro ω; rw [modelCoordInd_def]; simp only [hi1, one_ne_zero]
      by_cases hcond : 1 ≤ modelClassCountPlus y q ω ∧ 1 ≤ modelClassCountMinus y q ω
      · simp only [hcond, ↓reduceIte]
        obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by rw [← modelClassCountPlus_def]; exact hcond.1)
        obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by rw [← modelClassCountMinus_def]; exact hcond.2)
        rcases Finset.mem_filter.mp hp₁ with ⟨_, h1m, h1t⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨_, h2m, h2t⟩
        have h1 : (1 : ℝ) ≤ ∑ p₂ ∈ S_neg,
            (if ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0) := by
          have heq : (if ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0) = 1 := by simp [h1t, h2t]
          exact heq.ge.trans (Finset.single_le_sum
            (f := fun p₂ ↦ if ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0)
            (fun _ _ ↦ ite_nonneg zero_le_one le_rfl)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2m⟩))
        exact h1.trans (Finset.single_le_sum
          (f := fun p₁ ↦ ∑ p₂ ∈ S_neg, if ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1m⟩))
      · simp only [hcond, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
    have hdisj : ∀ p₁ ∈ S_pos, ∀ p₂ ∈ S_neg, p₁ ≠ p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq; subst heq
      have h12 : (1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] :=
        (Int.natCast_modEq_iff.mpr (Finset.mem_filter.mp hp₁).2).symm.trans
          (Finset.mem_filter.mp hp₂).2
      have : (q : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num)
        (by simpa [show (1 : ℤ) - (-1) = 2 by norm_num] using Int.ModEq.dvd h12.symm)
      omega
    calc ∫ ω, modelCoordInd K y i q ω ∂P
        ≤ ∫ ω, (∑ p₁ ∈ S_pos, ∑ p₂ ∈ S_neg,
            (if ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0)) ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = ∑ p₁ ∈ S_pos, ∑ p₂ ∈ S_neg, (1 / (p₁.1 : ℝ)) * (1 / (p₂.1 : ℝ)) := by
          rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
          refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
          rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
          exact Finset.sum_congr rfl fun p₂ hp₂ ↦
            bernoulliPrimeMeasure_two_eval_true y p₁ p₂ (hdisj p₁ hp₁ p₂ hp₂)
      _ = (∑ p₁ ∈ S_pos, (1 / (p₁.1 : ℝ))) * (∑ p₂ ∈ S_neg, (1 / (p₂.1 : ℝ))) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (4 * C_ap * (Real.iterLog 2 x / (q : ℝ))) *
            (4 * C_ap * (Real.iterLog 2 x / (q : ℝ))) :=
          mul_le_mul hr0_le hr1_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 16 * C_ap ^ 2 * (Real.iterLog 2 x / (q : ℝ)) ^ 2 := by ring
  · have hpt : ∀ ω, modelCoordInd K y i q ω ≤
        ∑ p₁ ∈ S_pos, ∑ p₂ ∈ S_pos,
          (if p₁ ≠ p₂ ∧ ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0) := by
      intro ω
      have hge2 : modelCoordInd K y i q ω = 1 → 2 ≤ modelClassCountPlus y q ω := by
        rw [modelCoordInd_def]
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte]; split_ifs with h <;> [exact fun _ ↦ h; simp]
        · simp only [hi0, hi1, ↓reduceIte]; split_ifs with h
          · intro _; exact h ▸ (by omega : 2 ≤ i.1)
          · simp
      by_cases h1 : modelCoordInd K y i q ω = 1
      · have hc2 : 2 ≤ (Finset.univ.filter fun p : J ↦ p.1 ≡ 1 [MOD q] ∧ ω p = true).card := by
          rw [← modelClassCountPlus_def]; exact hge2 h1
        obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega :
          1 < (Finset.univ.filter fun p : J ↦ p.1 ≡ 1 [MOD q] ∧ ω p = true).card)
        rcases Finset.mem_filter.mp hp₁ with ⟨_, h1m, h1t⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨_, h2m, h2t⟩
        have h1_le : (1 : ℝ) ≤ ∑ p₂ ∈ S_pos,
            (if p₁ ≠ p₂ ∧ ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0) := by
          have heq : (if p₁ ≠ p₂ ∧ ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0) = 1 := by
            simp [hne, h1t, h2t]
          exact heq.ge.trans (Finset.single_le_sum
            (f := fun p₂ ↦ if p₁ ≠ p₂ ∧ ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0)
            (fun _ _ ↦ ite_nonneg zero_le_one le_rfl)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2m⟩))
        rw [h1]
        exact h1_le.trans (Finset.single_le_sum
          (f := fun p₁ ↦ ∑ p₂ ∈ S_pos,
            if p₁ ≠ p₂ ∧ ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1m⟩))
      · have h0 : modelCoordInd K y i q ω = 0 := by
          rw [modelCoordInd_def] at h1 ⊢
          split_ifs at h1 ⊢ <;> first | exact absurd rfl h1 | rfl
        rw [h0]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
    calc ∫ ω, modelCoordInd K y i q ω ∂P
        ≤ ∫ ω, (∑ p₁ ∈ S_pos, ∑ p₂ ∈ S_pos,
            (if p₁ ≠ p₂ ∧ ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0)) ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ ≤ ∑ p₁ ∈ S_pos, ∑ p₂ ∈ S_pos, (1 / (p₁.1 : ℝ)) * (1 / (p₂.1 : ℝ)) := by
          rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
          refine Finset.sum_le_sum fun p₁ _ ↦ ?_
          rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
          refine Finset.sum_le_sum fun p₂ _ ↦ ?_
          by_cases hne : p₁ = p₂
          · subst hne; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, integral_zero]
            positivity
          · have heq : (fun ω : J → Bool ↦
                  if p₁ ≠ p₂ ∧ ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0) =
                fun ω : J → Bool ↦ if ω p₁ = true ∧ ω p₂ = true then (1 : ℝ) else 0 := by
              ext ω; simp [hne]
            rw [heq, bernoulliPrimeMeasure_two_eval_true y p₁ p₂ hne]
      _ = (∑ p₁ ∈ S_pos, (1 / (p₁.1 : ℝ))) * (∑ p₂ ∈ S_pos, (1 / (p₂.1 : ℝ))) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (4 * C_ap * (Real.iterLog 2 x / (q : ℝ))) ^ 2 := by
          rw [sq]
          exact mul_le_mul hr0_le hr0_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 16 * C_ap ^ 2 * (Real.iterLog 2 x / (q : ℝ)) ^ 2 := by ring

private lemma abs_cov_modelCoordInd_le_const_mul_div_sq (K : ℕ) (hK : 2 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ), q.Prime → 5 ≤ q →
      ∀ i j : Fin (K + 1),
        |cov[modelCoordInd K (cutoffY x) i q, modelCoordInd K (cutoffY x) j q;
            bernoulliPrimeMeasure (cutoffY x)]| ≤
          C * (Real.iterLog 2 x / (q : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hInt⟩ := integral_modelCoordInd_le_const_mul_div_sq K hK
  refine ⟨C, hC, ?_⟩
  filter_upwards [hInt] with x hx q hq hq5 i j
  let P := bernoulliPrimeMeasure (cutoffY x)
  have hbd : ∀ (k : Fin (K + 1)) ω,
      0 ≤ modelCoordInd K (cutoffY x) k q ω ∧ modelCoordInd K (cutoffY x) k q ω ≤ 1 := by
    intro k ω; rw [modelCoordInd_def]; split_ifs <;> norm_num
  have hcov_eq : cov[modelCoordInd K (cutoffY x) i q, modelCoordInd K (cutoffY x) j q; P] =
      (∫ ω, modelCoordInd K (cutoffY x) i q ω * modelCoordInd K (cutoffY x) j q ω ∂P) -
        (∫ ω, modelCoordInd K (cutoffY x) i q ω ∂P) *
          (∫ ω, modelCoordInd K (cutoffY x) j q ω ∂P) :=
    covariance_eq_sub (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbd i ω).1]; exact (hbd i ω).2))
      (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbd j ω).1]; exact (hbd j ω).2))
  have ha_nn : 0 ≤ ∫ ω, modelCoordInd K (cutoffY x) i q ω *
      modelCoordInd K (cutoffY x) j q ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (hbd i ω).1 (hbd j ω).1
  have ha_le : ∫ ω, modelCoordInd K (cutoffY x) i q ω *
      modelCoordInd K (cutoffY x) j q ω ∂P ≤ ∫ ω, modelCoordInd K (cutoffY x) i q ω ∂P :=
    integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
      mul_le_of_le_one_right (hbd i ω).1 (hbd j ω).2
  have hb_nn : 0 ≤ (∫ ω, modelCoordInd K (cutoffY x) i q ω ∂P) *
      (∫ ω, modelCoordInd K (cutoffY x) j q ω ∂P) :=
    mul_nonneg (integral_nonneg fun ω ↦ (hbd i ω).1) (integral_nonneg fun ω ↦ (hbd j ω).1)
  have hj_le1 : ∫ ω, modelCoordInd K (cutoffY x) j q ω ∂P ≤ 1 := by
    calc ∫ ω, modelCoordInd K (cutoffY x) j q ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono Integrable.of_finite (integrable_const 1) fun ω ↦ (hbd j ω).2
      _ = 1 := by simp
  have hb_le : (∫ ω, modelCoordInd K (cutoffY x) i q ω ∂P) *
      (∫ ω, modelCoordInd K (cutoffY x) j q ω ∂P) ≤
      ∫ ω, modelCoordInd K (cutoffY x) i q ω ∂P :=
    mul_le_of_le_one_right (integral_nonneg fun ω ↦ (hbd i ω).1) hj_le1
  rw [hcov_eq, abs_le]
  exact ⟨by linarith [hx q hq hq5 i], by linarith [hx q hq hq5 i]⟩

private lemma abs_cov_modelCoordInd_le_one {K : ℕ} (y : ℝ) (i j : Fin (K + 1)) (q : ℕ) :
    |cov[modelCoordInd K y i q, modelCoordInd K y j q; bernoulliPrimeMeasure y]| ≤ 1 := by
  let P := bernoulliPrimeMeasure y
  have hbd : ∀ (k : Fin (K + 1)) ω,
      0 ≤ modelCoordInd K y k q ω ∧ modelCoordInd K y k q ω ≤ 1 := fun k ω ↦ by
    rw [modelCoordInd_def]; split_ifs <;> norm_num
  have hmem : ∀ k : Fin (K + 1), MemLp (modelCoordInd K y k q) 2 P := fun k ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbd k ω).1]; exact (hbd k ω).2)
  have hint_le : ∀ (f : (↥(Nat.primesLE ⌊y⌋₊) → Bool) → ℝ), (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) →
      0 ≤ ∫ ω, f ω ∂P ∧ ∫ ω, f ω ∂P ≤ 1 := fun f hf ↦
    ⟨integral_nonneg fun ω ↦ (hf ω).1,
      (integral_mono Integrable.of_finite (integrable_const 1) fun ω ↦ (hf ω).2).trans_eq (by simp)⟩
  have hij := hint_le (fun ω ↦ modelCoordInd K y i q ω * modelCoordInd K y j q ω) fun ω ↦
    ⟨mul_nonneg (hbd i ω).1 (hbd j ω).1,
      (mul_le_mul (hbd i ω).2 (hbd j ω).2 (hbd j ω).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hi := hint_le _ (hbd i); have hj := hint_le _ (hbd j)
  have hb0 := mul_nonneg hi.1 hj.1
  have hb1 := (mul_le_mul hi.2 hj.2 hj.1 zero_le_one).trans_eq (one_mul 1)
  rw [covariance_eq_sub (hmem i) (hmem j)]
  change |(∫ ω, modelCoordInd K y i q ω * modelCoordInd K y j q ω ∂P) -
      (∫ ω, modelCoordInd K y i q ω ∂P) * (∫ ω, modelCoordInd K y j q ω ∂P)| ≤ 1
  rw [abs_le]; constructor <;> linarith

/-- Diagonal model covariance sum over `z(x) ≤ q ≤ Q(x)` (`eq:integral`):
`(log_3 x / log_2 x) ∑_{z(x) ≤ q ≤ Q(x)} Cov_B(Z_{i,q}, Z_{j,q}) → (Σ_K)_{ij}`. -/
theorem tendsto_sum_cov_modelCoordInd_mid (K : ℕ) (hK : 2 ≤ K) (i j : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter
          (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
        cov[modelCoordInd K (cutoffY x) i q, modelCoordInd K (cutoffY x) j q;
          bernoulliPrimeMeasure (cutoffY x)])
      atTop (𝓝 (sylowLimitCovarianceMatrix K i j)) := by
  obtain ⟨C_ap, hC_ap, hLocal⟩ := abs_cov_modelCoordInd_sub_poissonLocalCov_le K hK
  obtain ⟨C_tail, hC_tail, hTailCov⟩ := abs_cov_modelCoordInd_le_const_mul_div_sq K hK
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim_int := tendsto_integral_poissonLocalCov_div_sq hK i j
  rw [Metric.tendsto_nhds] at hlim_int
  have hmem := (hlim_int (ε / 5) (by positivity)).and
    ((tendsto_fst.eventually (eventually_mem_nhdsWithin)).and
      ((tendsto_fst.eventually (mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (by positivity : (0 : ℝ) < min 1 (ε / 15))))).and
        (tendsto_snd.eventually (eventually_gt_atTop (max 4 (40 * C_tail / ε))))))
  obtain ⟨⟨α, β⟩, h1, hα_pos, hα_sm, hβ_big⟩ :=
    Filter.Eventually.exists (hmem : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ atTop, _)
  have hα_pos' : 0 < α := hα_pos
  have hα_lt1 : α < 1 := hα_sm.trans_le (min_le_left _ _)
  have hα_eps : α < ε / 15 := hα_sm.trans_le (min_le_right _ _)
  have hβ_gt4 : 4 < β := (le_max_left _ _).trans_lt hβ_big
  have hαβ : α < β := hα_lt1.trans (by linarith)
  have hPNT_int := tendsto_sum_primes_Ioc_div_log_eq_integral hα_pos' hαβ
    (continuous_poissonLocalCov i.1 j.1).continuousOn
  have h_log_bd : Tendsto (fun x : ℝ ↦
      C_ap * ((Real.iterLog 4 x + Real.log (2 * β * Real.iterLog 2 x)) / (α * Real.iterLog 2 x) +
        Real.iterLog 2 x / ((α * Real.iterLog 2 x) ^ 2) + ((α * Real.iterLog 2 x) ^ 2)⁻¹) *
        (2 * β)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ Real.iterLog 4 x / (α * Real.iterLog 2 x)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ ↦ Real.log (Real.log t) / t) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hmul := (h1.comp Real.tendsto_log_atTop).mul h1
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
        simp [Function.comp_apply]; field_simp
      have hc := (hdiv.comp (Real.tendsto_iterLog_atTop 2)).div_const α
      rw [zero_div] at hc
      refine hc.congr' (Eventually.of_forall fun x ↦ ?_)
      simp only [Function.comp_apply, Real.iterLog_succ]; ring
    have ht2 : Tendsto (fun x : ℝ ↦
        Real.log (2 * β * Real.iterLog 2 x) / (α * Real.iterLog 2 x)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hc := (hdiv.comp ((Real.tendsto_iterLog_atTop 2).const_mul_atTop (by positivity :
        0 < 2 * β))).const_mul (2 * β / α)
      rw [mul_zero] at hc
      refine hc.congr' ?_
      filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0] with x hl2
      simp only [Function.comp_apply]; field_simp [hl2.ne', hα_pos'.ne']
    have ht3 : Tendsto (fun x : ℝ ↦ Real.iterLog 2 x / ((α * Real.iterLog 2 x) ^ 2))
        atTop (𝓝 0) := by
      have hc := (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        (Real.tendsto_iterLog_atTop 2)).const_mul (1 / α ^ 2)
      rw [mul_zero] at hc
      refine hc.congr' ?_
      filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0] with x hl2
      field_simp [hl2.ne', hα_pos'.ne']
    have ht4 : Tendsto (fun x : ℝ ↦ ((α * Real.iterLog 2 x) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop (by norm_num) |>.comp ((Real.tendsto_iterLog_atTop 2).const_mul_atTop
          hα_pos'))
    have hsum4 := (((((ht1.add ht2).add ht3).add ht4).const_mul C_ap).const_mul (2 * β))
    simp only [add_zero, mul_zero] at hsum4
    exact hsum4.congr' (Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hQ_small_lim := tendsto_primeCounting_scale_mul_iterLog hα_pos'
  have hQ_mid_lim := tendsto_primeCounting_scale_mul_iterLog (by linarith : 0 < β)
  filter_upwards [hLocal, hTailCov, eventually_cutoff_ranges,
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (max β (Real.exp 1 / β)),
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (5 / α),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop (max 1 (1 / Real.sqrt α + 1)),
    (Metric.tendsto_nhds.mp hPNT_int) (ε / 5) (by positivity),
    (tendsto_order.mp h_log_bd).2 (ε / 5) (by positivity),
    (tendsto_order.mp hQ_small_lim).2 (2 * α) (by linarith),
    (tendsto_order.mp hQ_mid_lim).2 (2 * β) (by linarith)]
    with x hxLoc hxTail _hxCut hl2_geβ hl2_ge5α hl3_ge hPNT_err hLoc_err hS_bd hM_bd
  let L2 := Real.iterLog 2 x
  let L3 := Real.iterLog 3 x
  let P := bernoulliPrimeMeasure (cutoffY x)
  have hl2_geβ' : β ≤ L2 := (le_max_left _ _).trans hl2_geβ
  have hl2_pos : 0 < L2 := lt_of_lt_of_le (by positivity) hl2_geβ'
  have hl3_ge1 : 1 ≤ L3 := (le_max_left _ _).trans hl3_ge
  have hl3_pos : 0 < L3 := lt_of_lt_of_le one_pos hl3_ge1
  have h5_le_αL2 : 5 ≤ α * L2 := (div_le_iff₀' hα_pos').mp hl2_ge5α
  have hβ_le_Q : β * L2 ≤ cutoffQ x := by
    rw [cutoffQ_def]
    calc β * L2 ≤ L2 * L2 := mul_le_mul_of_nonneg_right hl2_geβ' hl2_pos.le
      _ = L2 ^ 2 := by ring
      _ ≤ L2 ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
  have hz_le_αL2 : cutoffZ x ≤ α * L2 := by
    rw [cutoffZ_def, div_le_iff₀ (sq_pos_of_pos hl3_pos)]
    have hsq_rt : 1 / Real.sqrt α ≤ L3 := by
      have := (le_max_right (1 : ℝ) (1 / Real.sqrt α + 1)).trans hl3_ge
      linarith
    have hsq : 1 / α ≤ L3 ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hsq_rt 2
      rwa [div_pow, one_pow, Real.sq_sqrt hα_pos'.le] at this
    calc L2 = (1 / α) * (α * L2) := by field_simp [hα_pos'.ne']
      _ ≤ L3 ^ 2 * (α * L2) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = α * L2 * L3 ^ 2 := by ring
  let Q_mid := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))
  let Q_lo := Q_mid.filter (fun q : ℕ ↦ (q : ℝ) < α * L2)
  let Q_band := (Nat.primesLE ⌊β * L2⌋₊).filter (fun q : ℕ ↦ α * L2 ≤ (q : ℝ))
  let Q_hi := Q_mid.filter (fun q : ℕ ↦ β * L2 < (q : ℝ))
  have hQ_band_eq : Q_band = Q_mid.filter (fun q : ℕ ↦ α * L2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ β * L2) := by
    ext q
    simp only [Q_band, Q_mid, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hq_fl, hqp⟩, hq_lo⟩
      have hq_le_β : (q : ℝ) ≤ β * L2 := (Nat.le_floor_iff (by positivity)).mp hq_fl
      have hq_le_Q : q ≤ ⌊cutoffQ x⌋₊ := Nat.le_floor (hq_le_β.trans hβ_le_Q)
      have h5q : (5 : ℝ) ≤ q := h5_le_αL2.trans hq_lo
      exact ⟨⟨⟨hq_le_Q, hqp⟩, by exact_mod_cast h5q, hz_le_αL2.trans hq_lo⟩, hq_lo, hq_le_β⟩
    · rintro ⟨⟨⟨_, hqp⟩, _, _⟩, hq_lo, hq_hi⟩
      exact ⟨⟨Nat.le_floor hq_hi, hqp⟩, hq_lo⟩
  have hQ_part : Q_mid = Q_lo ∪ (Q_band ∪ Q_hi) := by
    rw [hQ_band_eq]
    ext q; simp only [Q_lo, Q_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      rcases lt_or_ge (q : ℝ) (α * L2) with hlt | hge
      · exact Or.inl ⟨hq, hlt⟩
      · rcases le_or_gt (q : ℝ) (β * L2) with hle | hgt
        · exact Or.inr (Or.inl ⟨hq, hge, hle⟩)
        · exact Or.inr (Or.inr ⟨hq, hgt⟩)
    · rintro (⟨hq, _⟩ | ⟨hq, _, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj1 : Disjoint Q_lo (Q_band ∪ Q_hi) := by
    rw [hQ_band_eq, Finset.disjoint_left]
    intro q h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2a | h2b
    · linarith [(Finset.mem_filter.mp h2a).2.1]
    · linarith [(Finset.mem_filter.mp h2b).2, mul_le_mul_of_nonneg_right hαβ.le hl2_pos.le]
  have hdisj2 : Disjoint Q_band Q_hi := by
    rw [hQ_band_eq, Finset.disjoint_left]
    intro q h1 h2; linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2]
  have hQ_lo_bd : (L3 / L2) * |∑ q ∈ Q_lo, cov[modelCoordInd K (cutoffY x) i q,
      modelCoordInd K (cutoffY x) j q; P]| < ε / 5 := by
    have hsub : Q_lo ⊆ Nat.primesLE ⌊α * L2⌋₊ := fun q hq ↦ by
      have h1 := (Finset.mem_filter.mp hq).1
      have hqp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp h1).1
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((Finset.mem_filter.mp hq).2.le), hqp⟩
    have hcard : (Q_lo.card : ℝ) ≤ Nat.primeCounting ⌊α * L2⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card hsub
    have hsum : |∑ q ∈ Q_lo, cov[modelCoordInd K (cutoffY x) i q,
        modelCoordInd K (cutoffY x) j q; P]| ≤ (Q_lo.card : ℝ) := by
      calc |∑ q ∈ Q_lo, cov[modelCoordInd K (cutoffY x) i q,
              modelCoordInd K (cutoffY x) j q; P]|
          ≤ ∑ q ∈ Q_lo, |cov[modelCoordInd K (cutoffY x) i q,
              modelCoordInd K (cutoffY x) j q; P]| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ Q_lo, (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ abs_cov_modelCoordInd_le_one _ i j q
        _ = (Q_lo.card : ℝ) := by simp
    calc (L3 / L2) * |∑ q ∈ Q_lo, cov[modelCoordInd K (cutoffY x) i q,
            modelCoordInd K (cutoffY x) j q; P]|
        ≤ (L3 / L2) * (Q_lo.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg hl3_pos.le hl2_pos.le)
      _ ≤ (L3 / L2) * (Nat.primeCounting ⌊α * L2⌋₊ : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (div_nonneg hl3_pos.le hl2_pos.le)
      _ < 2 * α := hS_bd
      _ < ε / 5 := by linarith
  have hQ_hi_bd : (L3 / L2) * |∑ q ∈ Q_hi, cov[modelCoordInd K (cutoffY x) i q,
      modelCoordInd K (cutoffY x) j q; P]| < ε / 5 := by
    have hsum : |∑ q ∈ Q_hi, cov[modelCoordInd K (cutoffY x) i q,
        modelCoordInd K (cutoffY x) j q; P]| ≤
        C_tail * L2 ^ 2 * ∑ q ∈ Q_hi, (1 / (q : ℝ) ^ 2) := by
      calc |∑ q ∈ Q_hi, cov[modelCoordInd K (cutoffY x) i q,
              modelCoordInd K (cutoffY x) j q; P]|
          ≤ ∑ q ∈ Q_hi, |cov[modelCoordInd K (cutoffY x) i q,
              modelCoordInd K (cutoffY x) j q; P]| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ Q_hi, C_tail * (L2 / (q : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have h1 := (Finset.mem_filter.mp hq).1
            exact hxTail q (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp h1).1)
              (Finset.mem_filter.mp h1).2.1 i j
        _ = C_tail * L2 ^ 2 * ∑ q ∈ Q_hi, (1 / (q : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    have htsum_le : (∑ q ∈ Q_hi, (1 / (q : ℝ) ^ 2)) ≤
        ∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 := by
      have hsumm := EulerProduct.summable_prime_gt_one_div_sq (β * L2)
      refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
        (Summable.sum_le_tsum Q_hi (fun q _ ↦ by split_ifs <;> positivity) hsumm)
      have h1 := (Finset.mem_filter.mp hq).1
      simp [Nat.prime_of_mem_primesLE (Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp hq).2]
    have hgt_e : Real.exp 1 < β * L2 := by
      have h1 : Real.exp 1 ≤ β * L2 :=
        (div_le_iff₀' (by linarith)).mp ((le_max_right β (Real.exp 1 / β)).trans hl2_geβ)
      rcases lt_or_eq_of_le h1 with hlt | heq
      · exact hlt
      · exfalso; have : β * L2 > 4 * 4 := by nlinarith
        linarith [Real.exp_one_lt_d9]
    have htail_tsum := EulerProduct.tsum_prime_gt_one_div_sq_le hgt_e
    have hlog4 : Real.log 4 ≤ 2 := by
      calc Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        _ ≤ 2 := by linarith [Real.log_two_le_one]
    have hlogβL2 : L3 ≤ Real.log (β * L2) := by
      rw [show L3 = Real.log L2 from Real.iterLog_succ 2 x]
      exact Real.log_le_log hl2_pos (by nlinarith)
    have hprod_bd : (L3 / L2) *
        (C_tail * L2 ^ 2 * (4 * Real.log 4 / (β * L2 * Real.log (β * L2)))) ≤ 8 * C_tail / β := by
      have hden : β * L2 * L3 ≤ β * L2 * Real.log (β * L2) :=
        mul_le_mul_of_nonneg_left hlogβL2 (by positivity)
      calc (L3 / L2) * (C_tail * L2 ^ 2 * (4 * Real.log 4 / (β * L2 * Real.log (β * L2))))
          ≤ (L3 / L2) * (C_tail * L2 ^ 2 * (8 / (β * L2 * L3))) := by gcongr; linarith
        _ = 8 * C_tail / β := by field_simp [hl2_pos.ne', hl3_pos.ne', (by linarith : β ≠ 0)]
    have hβ_eps : 8 * C_tail / β < ε / 5 := by
      have hβ40 : 40 * C_tail / ε < β := (le_max_right _ _).trans_lt hβ_big
      rw [div_lt_iff₀ (by linarith : 0 < β)]; linarith [(div_lt_iff₀ hε).mp hβ40]
    calc (L3 / L2) * |∑ q ∈ Q_hi, cov[modelCoordInd K (cutoffY x) i q,
            modelCoordInd K (cutoffY x) j q; P]|
        ≤ (L3 / L2) * (C_tail * L2 ^ 2 * ∑ q ∈ Q_hi, (1 / (q : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg hl3_pos.le hl2_pos.le)
      _ ≤ (L3 / L2) * (C_tail * L2 ^ 2 * (4 * Real.log 4 / (β * L2 * Real.log (β * L2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htsum_le.trans htail_tsum)
            (by positivity)) (div_nonneg hl3_pos.le hl2_pos.le)
      _ ≤ 8 * C_tail / β := hprod_bd
      _ < ε / 5 := hβ_eps
  have hQ_band_bd : (L3 / L2) * |∑ q ∈ Q_band, (cov[modelCoordInd K (cutoffY x) i q,
      modelCoordInd K (cutoffY x) j q; P] - poissonLocalCov i.1 j.1 (L2 / (q : ℝ)))| < ε / 5 := by
    let err_sup : ℝ := C_ap * ((Real.iterLog 4 x + Real.log (2 * β * L2)) / (α * L2) +
        L2 / ((α * L2) ^ 2) + ((α * L2) ^ 2)⁻¹)
    have herr_q : ∀ q ∈ Q_band, |cov[modelCoordInd K (cutoffY x) i q,
        modelCoordInd K (cutoffY x) j q; P] -
          poissonLocalCov i.1 j.1 (L2 / (q : ℝ))| ≤ err_sup := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqp := Nat.prime_of_mem_primesLE hq'.1
      have hq_lo : α * L2 ≤ (q : ℝ) := hq'.2
      have hq_hi : (q : ℝ) ≤ β * L2 := (Nat.le_floor_iff (by positivity)).mp
        (Nat.mem_primesLE.mp hq'.1).1
      have hq5 : 5 ≤ q := by exact_mod_cast h5_le_αL2.trans hq_lo
      have hqQ : (q : ℝ) ≤ cutoffQ x := hq_hi.trans hβ_le_Q
      refine (hxLoc q hqp hq5 hqQ i j).trans ?_
      dsimp [err_sup]
      have hq_pos : (0 : ℝ) < q := by positivity
      have h2q : Real.log (2 * (q : ℝ)) ≤ Real.log (2 * β * L2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hq_sq : (α * L2) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hq_lo 2
      have h1_le : (Real.iterLog 4 x + Real.log (2 * (q : ℝ))) / (q : ℝ) ≤
          (Real.iterLog 4 x + Real.log (2 * β * L2)) / (α * L2) := by
        have h4nn : 0 ≤ Real.iterLog 4 x + Real.log (2 * (q : ℝ)) := by
          have : 0 ≤ Real.iterLog 4 x := by
            rw [Real.iterLog_succ 3 x]; exact Real.log_nonneg hl3_ge1
          have : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by
            have : (5 : ℝ) ≤ q := by exact_mod_cast hq5
            linarith)
          linarith
        exact div_le_div₀ (h4nn.trans (add_le_add le_rfl h2q)) (add_le_add le_rfl h2q)
          (by positivity) hq_lo
      have h2_le : L2 / (q : ℝ) ^ 2 ≤ L2 / (α * L2) ^ 2 :=
        div_le_div_of_nonneg_left hl2_pos.le (by positivity) hq_sq
      have h3_le : ((q : ℝ) ^ 2)⁻¹ ≤ ((α * L2) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hq_sq
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1_le h2_le) h3_le) hC_ap.le
    have hcard_le : (Q_band.card : ℝ) ≤ Nat.primeCounting ⌊β * L2⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have herr_nn : 0 ≤ err_sup := by
      have h4nn : 0 ≤ Real.iterLog 4 x := by
        rw [Real.iterLog_succ 3 x]; exact Real.log_nonneg hl3_ge1
      have h2bL2 : (1 : ℝ) ≤ 2 * β * L2 :=
        calc (1 : ℝ) ≤ 2 * 4 * 4 := by norm_num
          _ ≤ 2 * β * L2 := by gcongr; linarith
      exact mul_nonneg hC_ap.le (add_nonneg (add_nonneg
        (div_nonneg (add_nonneg h4nn (Real.log_nonneg h2bL2)) (mul_pos hα_pos' hl2_pos).le)
        (div_nonneg hl2_pos.le (sq_nonneg _))) (inv_nonneg.mpr (sq_nonneg _)))
    have herr_sum : |∑ q ∈ Q_band, (cov[modelCoordInd K (cutoffY x) i q,
        modelCoordInd K (cutoffY x) j q; P] - poissonLocalCov i.1 j.1 (L2 / (q : ℝ)))| ≤
        (Q_band.card : ℝ) * err_sup := by
      calc |∑ q ∈ Q_band, (cov[modelCoordInd K (cutoffY x) i q,
              modelCoordInd K (cutoffY x) j q; P] - poissonLocalCov i.1 j.1 (L2 / (q : ℝ)))|
          ≤ ∑ q ∈ Q_band, |cov[modelCoordInd K (cutoffY x) i q,
              modelCoordInd K (cutoffY x) j q; P] - poissonLocalCov i.1 j.1 (L2 / (q : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ Q_band, err_sup := Finset.sum_le_sum herr_q
        _ = (Q_band.card : ℝ) * err_sup := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (L3 / L2) * |∑ q ∈ Q_band, (cov[modelCoordInd K (cutoffY x) i q,
            modelCoordInd K (cutoffY x) j q; P] - poissonLocalCov i.1 j.1 (L2 / (q : ℝ)))|
        ≤ (L3 / L2) * ((Q_band.card : ℝ) * err_sup) :=
          mul_le_mul_of_nonneg_left herr_sum (div_nonneg hl3_pos.le hl2_pos.le)
      _ = err_sup * ((L3 / L2) * (Q_band.card : ℝ)) := by ring
      _ ≤ err_sup * ((L3 / L2) * (Nat.primeCounting ⌊β * L2⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard_le
            (div_nonneg hl3_pos.le hl2_pos.le)) herr_nn
      _ ≤ err_sup * (2 * β) := mul_le_mul_of_nonneg_left hM_bd.le herr_nn
      _ < ε / 5 := hLoc_err
  rw [Real.dist_eq]
  rw [Real.dist_eq] at h1 hPNT_err
  have hsum_eq : (L3 / L2) * ∑ q ∈ Q_mid, cov[modelCoordInd K (cutoffY x) i q,
        modelCoordInd K (cutoffY x) j q; P] - sylowLimitCovarianceMatrix K i j =
      ((L3 / L2) * ∑ q ∈ Q_lo, cov[modelCoordInd K (cutoffY x) i q,
          modelCoordInd K (cutoffY x) j q; P]) +
      ((L3 / L2) * ∑ q ∈ Q_hi, cov[modelCoordInd K (cutoffY x) i q,
          modelCoordInd K (cutoffY x) j q; P]) +
      ((L3 / L2) * ∑ q ∈ Q_band, (cov[modelCoordInd K (cutoffY x) i q,
          modelCoordInd K (cutoffY x) j q; P] - poissonLocalCov i.1 j.1 (L2 / (q : ℝ)))) +
      ((L3 / L2) * ∑ q ∈ Q_band, poissonLocalCov i.1 j.1 (L2 / (q : ℝ)) -
          ∫ a in (1 / β)..(1 / α), poissonLocalCov i.1 j.1 a / a ^ 2) +
      ((∫ a in (1 / β)..(1 / α), poissonLocalCov i.1 j.1 a / a ^ 2) -
          sylowLimitCovarianceMatrix K i j) := by
    rw [hQ_part, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_sub_distrib]
    ring
  rw [hsum_eq]
  have ha1 : |(L3 / L2) * ∑ q ∈ Q_lo, cov[modelCoordInd K (cutoffY x) i q,
      modelCoordInd K (cutoffY x) j q; P]| < ε / 5 := by
    rwa [abs_mul, abs_of_nonneg (div_nonneg hl3_pos.le hl2_pos.le)]
  have ha2 : |(L3 / L2) * ∑ q ∈ Q_hi, cov[modelCoordInd K (cutoffY x) i q,
      modelCoordInd K (cutoffY x) j q; P]| < ε / 5 := by
    rwa [abs_mul, abs_of_nonneg (div_nonneg hl3_pos.le hl2_pos.le)]
  have ha3 : |(L3 / L2) * ∑ q ∈ Q_band, (cov[modelCoordInd K (cutoffY x) i q,
      modelCoordInd K (cutoffY x) j q; P] - poissonLocalCov i.1 j.1 (L2 / (q : ℝ)))| < ε / 5 := by
    rwa [abs_mul, abs_of_nonneg (div_nonneg hl3_pos.le hl2_pos.le)]
  set A₁ := (L3 / L2) * ∑ q ∈ Q_lo, cov[modelCoordInd K (cutoffY x) i q,
      modelCoordInd K (cutoffY x) j q; P]
  set A₂ := (L3 / L2) * ∑ q ∈ Q_hi, cov[modelCoordInd K (cutoffY x) i q,
      modelCoordInd K (cutoffY x) j q; P]
  set A₃ := (L3 / L2) * ∑ q ∈ Q_band, (cov[modelCoordInd K (cutoffY x) i q,
      modelCoordInd K (cutoffY x) j q; P] - poissonLocalCov i.1 j.1 (L2 / (q : ℝ)))
  set A₄ := (L3 / L2) * ∑ q ∈ Q_band, poissonLocalCov i.1 j.1 (L2 / (q : ℝ)) -
      ∫ a in (1 / β)..(1 / α), poissonLocalCov i.1 j.1 a / a ^ 2
  set A₅ := (∫ a in (1 / β)..(1 / α), poissonLocalCov i.1 j.1 a / a ^ 2) -
      sylowLimitCovarianceMatrix K i j
  linarith [abs_add_le (A₁ + A₂ + A₃ + A₄) A₅, abs_add_le (A₁ + A₂ + A₃) A₄,
    abs_add_le (A₁ + A₂) A₃, abs_add_le A₁ A₂]

private lemma cov_eq_integral_centered {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    cov[f, g; P] = ∫ ω, (f ω - ∫ ω', f ω' ∂P) * (g ω - ∫ ω', g ω' ∂P) ∂P := by
  rw [covariance_eq_sub hf hg]
  have hint_f := hf.integrable one_le_two
  have hint_g := hg.integrable one_le_two
  have hint_fg : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  have hsub1 : Integrable (fun ω ↦ f ω * g ω - (∫ ω', g ω' ∂P) * f ω) P :=
    hint_fg.sub (hint_f.const_mul _)
  have hsub2 : Integrable (fun ω ↦ f ω * g ω - (∫ ω', g ω' ∂P) * f ω -
      (∫ ω', f ω' ∂P) * g ω) P := hsub1.sub (hint_g.const_mul _)
  have hlin : (fun ω ↦ (f ω - ∫ ω', f ω' ∂P) * (g ω - ∫ ω', g ω' ∂P)) =
      fun ω ↦ f ω * g ω - (∫ ω', g ω' ∂P) * f ω - (∫ ω', f ω' ∂P) * g ω +
        (∫ ω', f ω' ∂P) * (∫ ω', g ω' ∂P) := by ext ω; ring
  rw [hlin, integral_add hsub2 (integrable_const _), integral_sub hsub1 (hint_g.const_mul _),
    integral_sub hint_fg (hint_f.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  change (∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) = _
  ring

private lemma abs_cov_le_sqrt_var_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |cov[f, g; P]| ≤ Real.sqrt (Var[f; P]) * Real.sqrt (Var[g; P]) := by
  let u := fun ω ↦ f ω - ∫ ω', f ω' ∂P
  let v := fun ω ↦ g ω - ∫ ω', g ω' ∂P
  have hu : MemLp u 2 P := hf.sub (memLp_const _)
  have hv : MemLp v 2 P := hg.sub (memLp_const _)
  let A := ∫ ω, u ω ^ 2 ∂P
  let B := ∫ ω, v ω ^ 2 ∂P
  let C := ∫ ω, u ω * v ω ∂P
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * u ω - v ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have huv : Integrable (fun ω ↦ u ω * v ω) P := hu.integrable_mul hv
    have hsub : Integrable (fun ω ↦ t ^ 2 * u ω ^ 2 - 2 * t * (u ω * v ω)) P :=
      (hu.integrable_sq.const_mul _).sub (huv.const_mul _)
    have heq : (fun ω ↦ (t * u ω - v ω) ^ 2) =
        fun ω ↦ t ^ 2 * u ω ^ 2 - 2 * t * (u ω * v ω) + v ω ^ 2 := by ext ω; ring
    rw [heq, integral_add hsub hv.integrable_sq,
      integral_sub (hu.integrable_sq.const_mul _) (huv.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hCS : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · by_cases hC : C = 0
      · simp [hC, hA]
      · exfalso
        have hq := hquad ((B + 1) / (2 * C))
        rw [hA, mul_zero, zero_sub] at hq
        have hid : -(2 * ((B + 1) / (2 * C)) * C) + B = -1 := by field_simp [hC]; ring
        linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
      have hmul := mul_nonneg hA_pos.le (hquad (C / A))
      have hid : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hA]; ring
      linarith
  have hA_var : A = Var[f; P] := by
    rw [← covariance_self hf.aemeasurable, cov_eq_integral_centered P hf hf]; simp_rw [← sq]; rfl
  have hB_var : B = Var[g; P] := by
    rw [← covariance_self hg.aemeasurable, cov_eq_integral_centered P hg hg]; simp_rw [← sq]; rfl
  rw [cov_eq_integral_centered P hf hg, ← hA_var, ← hB_var]
  change |C| ≤ Real.sqrt A * Real.sqrt B
  rw [← Real.sqrt_sq_eq_abs C]
  exact (Real.sqrt_le_sqrt hCS).trans_eq (Real.sqrt_mul hA_nn B)

private lemma cov_modelCoordInd_eq_threshold (K : ℕ) (hK : 2 ≤ K) (y : ℝ) (q r : ℕ)
    (i j : Fin (K + 1)) :
    |cov[modelCoordInd K y i q, modelCoordInd K y j r; bernoulliPrimeMeasure y]| ≤
      4 * ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit,
        cov[modelThresholdInd y h q, modelThresholdInd y h' r; bernoulliPrimeMeasure y] := by
  let P := bernoulliPrimeMeasure y
  let X (h : Fin K ⊕ Unit) (t : ℕ) := modelThresholdInd y h t
  have hnn : ∀ h h', 0 ≤ cov[X h q, X h' r; P] := fun h h' ↦
    cov_modelThresholdInd_nonneg y h h' q r
  have hcoord : ∀ (k : Fin (K + 1)) (t : ℕ),
      (∃ a, modelCoordInd K y k t = X a t) ∨
      (∃ (h₁ h₂ : Fin K ⊕ Unit), modelCoordInd K y k t = X h₁ t - X h₂ t) := fun k t ↦ by
    by_cases hk0 : k.1 = 0
    · left; refine ⟨Sum.inl ⟨0, by omega⟩, ?_⟩
      ext ω; simp [modelCoordInd_def, hk0, X, modelThresholdInd_def]
    · by_cases hk1 : k.1 = 1
      · left; refine ⟨Sum.inr (), ?_⟩
        ext ω; simp [modelCoordInd_def, hk1, X, modelThresholdInd_def]
      · right
        have hk2 : 2 ≤ k.1 := by omega
        have hkK : k.1 ≤ K := Nat.lt_succ_iff.mp k.2
        refine ⟨Sum.inl ⟨k.1 - 2, by omega⟩, Sum.inl ⟨k.1 - 1, by omega⟩, ?_⟩
        ext ω; simp only [Pi.sub_apply, modelCoordInd_def, hk0, hk1, ↓reduceIte, X,
          modelThresholdInd_def]
        rw [show k.1 - 2 + 2 = k.1 by omega, show k.1 - 1 + 2 = k.1 + 1 by omega]
        by_cases h1 : k.1 ≤ modelClassCountPlus y t ω <;>
          by_cases h2 : k.1 + 1 ≤ modelClassCountPlus y t ω
        · have hne : modelClassCountPlus y t ω ≠ k.1 := by omega
          simp [h1, h2, hne]
        · have heq : modelClassCountPlus y t ω = k.1 := by omega
          simp [heq]
        · omega
        · have hne : modelClassCountPlus y t ω ≠ k.1 := by omega
          simp [h1, h2, hne]
  have hmemX : ∀ (h : Fin K ⊕ Unit) (t : ℕ), MemLp (X h t) 2 P := fun h t ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      cases h <;> simp only [X, modelThresholdInd_def, Real.norm_eq_abs] <;> split_ifs <;> norm_num)
  let S : ℝ := ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit, cov[X h q, X h' r; P]
  have hle_sum : ∀ h₁ h₂, cov[X h₁ q, X h₂ r; P] ≤ S := fun h₁ h₂ ↦
    (Finset.single_le_sum (fun h' _ ↦ hnn h₁ h') (Finset.mem_univ h₂)).trans
      (Finset.single_le_sum (fun h _ ↦ Finset.sum_nonneg fun h' _ ↦ hnn h h')
        (Finset.mem_univ h₁))
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _
  have h1_side : ∀ (a : Fin K ⊕ Unit) (g : (↥(Nat.primesLE ⌊y⌋₊) → Bool) → ℝ),
      ((∃ b, g = X b r) ∨ ∃ b₁ b₂, g = X b₁ r - X b₂ r) → |cov[X a q, g; P]| ≤ 2 * S := by
    rintro a g (⟨b, rfl⟩ | ⟨b₁, b₂, rfl⟩)
    · rw [abs_of_nonneg (hnn a b)]; exact (hle_sum a b).trans (by linarith)
    · rw [covariance_sub_right (hmemX a q) (hmemX b₁ r) (hmemX b₂ r)]
      have hab := abs_sub cov[X a q, X b₁ r; P] cov[X a q, X b₂ r; P]
      rw [abs_of_nonneg (hnn a b₁), abs_of_nonneg (hnn a b₂)] at hab
      exact hab.trans (by linarith [hle_sum a b₁, hle_sum a b₂])
  have hg_repr := hcoord j r
  have hg_mem : MemLp (modelCoordInd K y j r) 2 P := by
    rcases hg_repr with ⟨b, hb⟩ | ⟨b₁, b₂, hb⟩ <;> rw [hb]
    · exact hmemX b r
    · exact (hmemX b₁ r).sub (hmemX b₂ r)
  change |cov[modelCoordInd K y i q, modelCoordInd K y j r; P]| ≤ 4 * S
  rcases hcoord i q with ⟨a, ha⟩ | ⟨a₁, a₂, ha⟩
  · rw [ha]; exact (h1_side a _ hg_repr).trans (by linarith)
  · rw [ha, covariance_sub_left (hmemX a₁ q) (hmemX a₂ q) hg_mem]
    exact (abs_sub _ _).trans (by linarith [h1_side a₁ _ hg_repr, h1_side a₂ _ hg_repr])

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_scaled_cov_zero {α : ℝ → Type*} [∀ x, MeasurableSpace (α x)]
    (P : ∀ x, Measure (α x)) [∀ x, IsProbabilityMeasure (P x)]
    (c : ℝ → ℝ) (hc_nn : ∀ᶠ x in atTop, 0 ≤ c x)
    (f g : ∀ x, α x → ℝ) (hf : ∀ x, MemLp (f x) 2 (P x)) (hg : ∀ x, MemLp (g x) 2 (P x))
    (hf_var : Tendsto (fun x ↦ c x * Var[f x; P x]) atTop (𝓝 0))
    (hg_var : ∃ L, Tendsto (fun x ↦ c x * Var[g x; P x]) atTop (𝓝 L)) :
    Tendsto (fun x ↦ c x * cov[f x, g x; P x]) atTop (𝓝 0) := by
  obtain ⟨L, hg_lim⟩ := hg_var
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa using hf_var.sqrt.mul hg_lim.sqrt))
  filter_upwards [hc_nn] with x hc
  dsimp only [Function.comp_def]; rw [abs_mul, abs_of_nonneg hc]
  calc c x * |cov[f x, g x; P x]|
      ≤ c x * (Real.sqrt (Var[f x; P x]) * Real.sqrt (Var[g x; P x])) :=
        mul_le_mul_of_nonneg_left (abs_cov_le_sqrt_var_mul (P x) (hf x) (hg x)) hc
    _ = (Real.sqrt (c x) * Real.sqrt (Var[f x; P x])) *
          (Real.sqrt (c x) * Real.sqrt (Var[g x; P x])) := by
        rw [← mul_mul_mul_comm, Real.mul_self_sqrt hc]

/-- **Full model covariance convergence (`eq:modelcov`)**:
`(log_3 x / log_2 x) Cov_B(Z_i, Z_j) → (Σ_K)_{ij}` for all `K ≥ 2` and `i, j : Fin (K + 1)`. -/
theorem tendsto_cov_modelCoordSum (K : ℕ) (hK : 2 ≤ K) (i j : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      cov[modelCoordSum K x i, modelCoordSum K x j; bernoulliPrimeMeasure (cutoffY x)])
      atTop (𝓝 (sylowLimitCovarianceMatrix K i j)) := by
  let Q_sm : ℝ → Finset ℕ := fun x ↦
    (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)
  let Q_md : ℝ → Finset ℕ := fun x ↦
    (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))
  let smallSum (k : Fin (K + 1)) (x : ℝ) (ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) : ℝ :=
    ∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) k q ω
  let midSum (k : Fin (K + 1)) (x : ℝ) (ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) : ℝ :=
    ∑ q ∈ Q_md x, modelCoordInd K (cutoffY x) k q ω
  have hsplit : ∀ k x, modelCoordSum K x k = smallSum k x + midSum k x := by
    intro k x; ext ω; rw [modelCoordSum_def]
    let Q_fin := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)
    rw [← Finset.sum_filter_add_sum_filter_not Q_fin (fun q ↦ (q : ℝ) < cutoffZ x)]
    congr 1 <;> refine Finset.sum_congr (by ext q; simp [Q_fin, Q_sm, Q_md, not_lt, and_assoc])
      fun _ _ ↦ rfl
  have hmem_S : ∀ (S : ℝ → Finset ℕ) k x,
      MemLp (fun ω ↦ ∑ q ∈ S x, modelCoordInd K (cutoffY x) k q ω) 2
        (bernoulliPrimeMeasure (cutoffY x)) := fun S k x ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable ((S x).card : ℝ)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ q ∈ S x, modelCoordInd K (cutoffY x) k q ω|
            ≤ ∑ q ∈ S x, |modelCoordInd K (cutoffY x) k q ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ S x, (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ by
              rw [modelCoordInd_def]; split_ifs <;> norm_num
          _ = ((S x).card : ℝ) := by simp)
  have hmem_sm : ∀ k x, MemLp (smallSum k x) 2 (bernoulliPrimeMeasure (cutoffY x)) := hmem_S Q_sm
  have hmem_md : ∀ k x, MemLp (midSum k x) 2 (bernoulliPrimeMeasure (cutoffY x)) := hmem_S Q_md
  have hL3L2 : Tendsto (fun x : ℝ ↦ Real.iterLog 3 x / Real.iterLog 2 x) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact (hdiv.comp (Real.tendsto_iterLog_atTop 2)).congr'
      (Eventually.of_forall fun x ↦ by rw [Function.comp_apply, ← Real.iterLog_succ 2 x])
  have hvar_small : ∀ k : Fin (K + 1),
      Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
        Var[smallSum k x; bernoulliPrimeMeasure (cutoffY x)]) atTop (𝓝 0) := fun k ↦ by
    have hlim := tendsto_integral_sq_small_output_modelCoordSum_sub_zero K hK k
    have hvar_le : ∀ x, Var[smallSum k x; bernoulliPrimeMeasure (cutoffY x)] ≤
        ∫ ω, (smallSum k x ω - (if k.1 ≤ 1 then ((Q_sm x).card : ℝ) else 0)) ^ 2
          ∂bernoulliPrimeMeasure (cutoffY x) := fun x ↦ by
      let P := bernoulliPrimeMeasure (cutoffY x)
      let c : ℝ := if k.1 ≤ 1 then ((Q_sm x).card : ℝ) else 0
      have hmem_sub : MemLp (fun ω ↦ smallSum k x ω - c) 2 P :=
        (hmem_sm k x).sub (memLp_const c)
      rw [← variance_sub_const (hmem_sm k x).aestronglyMeasurable,
        ← covariance_self hmem_sub.aemeasurable, cov_eq_integral_centered P hmem_sub hmem_sub]
      simp_rw [← sq]
      let f := fun ω ↦ smallSum k x ω - c; let m := ∫ ω', f ω' ∂P
      have hsub1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P :=
        hmem_sub.integrable_sq.sub ((hmem_sub.integrable one_le_two).const_mul (2 * m))
      have hlin : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * m * f ω + m ^ 2 := by
        ext ω; ring
      rw [hlin, integral_add hsub1 (integrable_const _),
        integral_sub hmem_sub.integrable_sq ((hmem_sub.integrable one_le_two).const_mul (2 * m)),
        integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul]
      linarith [sq_nonneg m]
    simpa only [mul_zero] using hL3L2.mul (squeeze_zero (fun x ↦ variance_nonneg _ _) hvar_le hlim)
  have hmid_diag : ∀ a b : Fin (K + 1),
      Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
        ∑ q ∈ Q_md x, cov[modelCoordInd K (cutoffY x) a q,
          modelCoordInd K (cutoffY x) b q; bernoulliPrimeMeasure (cutoffY x)])
        atTop (𝓝 (sylowLimitCovarianceMatrix K a b)) :=
    fun a b ↦ tendsto_sum_cov_modelCoordInd_mid K hK a b
  have hmid_offdiag : ∀ a b : Fin (K + 1),
      Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
        ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
          cov[modelCoordInd K (cutoffY x) a q, modelCoordInd K (cutoffY x) b ℓ;
            bernoulliPrimeMeasure (cutoffY x)]
        else 0) atTop (𝓝 0) := fun a b ↦ by
    have hlim := tendsto_sum_offdiag_cov_modelThresholdInd K (by omega : 1 ≤ K)
    have hbound : ∀ᶠ x : ℝ in atTop,
        |(Real.iterLog 3 x / Real.iterLog 2 x) *
          ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
            cov[modelCoordInd K (cutoffY x) a q, modelCoordInd K (cutoffY x) b ℓ;
              bernoulliPrimeMeasure (cutoffY x)] else 0| ≤
        4 * ((Real.iterLog 3 x / Real.iterLog 2 x) *
          ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
            ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit,
              cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) h' ℓ;
                bernoulliPrimeMeasure (cutoffY x)] else 0) := by
      filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
        (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hl2 hl3
      rw [abs_mul, abs_of_nonneg (div_nonneg hl3.le hl2.le), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hl3.le hl2.le)
      calc |∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
              cov[modelCoordInd K (cutoffY x) a q, modelCoordInd K (cutoffY x) b ℓ;
                bernoulliPrimeMeasure (cutoffY x)] else 0|
          ≤ ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, |if q ≠ ℓ then
              cov[modelCoordInd K (cutoffY x) a q, modelCoordInd K (cutoffY x) b ℓ;
                bernoulliPrimeMeasure (cutoffY x)] else 0| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
              Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
              4 * ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit,
                cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) h' ℓ;
                  bernoulliPrimeMeasure (cutoffY x)] else 0 :=
            Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun ℓ _ ↦ by
              split_ifs with hne
              · exact cov_modelCoordInd_eq_threshold K hK (cutoffY x) q ℓ a b
              · simp
        _ = 4 * ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
              ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit,
                cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) h' ℓ;
                  bernoulliPrimeMeasure (cutoffY x)] else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hlim4 : Tendsto (fun x : ℝ ↦ 4 * ((Real.iterLog 3 x / Real.iterLog 2 x) *
        ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
          ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit,
            cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) h' ℓ;
              bernoulliPrimeMeasure (cutoffY x)] else 0)) atTop (𝓝 0) := by
      let innerF (h h' : Fin K ⊕ Unit) (x : ℝ) : ℝ := (Real.iterLog 3 x / Real.iterLog 2 x) *
        ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
          cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) h' ℓ;
            bernoulliPrimeMeasure (cutoffY x)] else 0
      have htot : Tendsto (fun x : ℝ ↦ 4 * ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit, innerF h h' x)
          atTop (𝓝 0) := by
        simpa using (tendsto_finset_sum_zero Finset.univ
          (fun h x ↦ ∑ h' : Fin K ⊕ Unit, innerF h h' x) fun h _ ↦
            tendsto_finset_sum_zero Finset.univ (fun h' x ↦ innerF h h' x) fun h' _ ↦
              hlim h h').const_mul 4
      refine htot.congr' (Eventually.of_forall fun x ↦ congrArg (4 * ·) ?_)
      simp_rw [innerF, ← Finset.mul_sum]
      refine congrArg ((Real.iterLog 3 x / Real.iterLog 2 x) * ·) ?_
      have h1 : ∀ q ℓ, (if q ≠ ℓ then ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit,
            cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) h' ℓ;
              bernoulliPrimeMeasure (cutoffY x)] else 0) =
          ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit, if q ≠ ℓ then
            cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) h' ℓ;
              bernoulliPrimeMeasure (cutoffY x)] else 0 := fun q ℓ ↦ by split_ifs <;> simp
      simp_rw [h1]
      trans (∑ q ∈ Q_md x, ∑ h : Fin K ⊕ Unit, ∑ h' : Fin K ⊕ Unit, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
          cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) h' ℓ;
            bernoulliPrimeMeasure (cutoffY x)] else 0)
      · rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound hlim4)
  have hmid_cov : ∀ a b : Fin (K + 1),
      Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
        cov[midSum a x, midSum b x; bernoulliPrimeMeasure (cutoffY x)])
        atTop (𝓝 (sylowLimitCovarianceMatrix K a b)) := fun a b ↦ by
    have hlim := (hmid_diag a b).add (hmid_offdiag a b); rw [add_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun x ↦ ?_); dsimp only
    have hmem_ind : ∀ (k : Fin (K + 1)) (q : ℕ),
        MemLp (modelCoordInd K (cutoffY x) k q) 2 (bernoulliPrimeMeasure (cutoffY x)) := fun _ _ ↦
      MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by rw [modelCoordInd_def]; split_ifs <;> norm_num)
    have hmid_fn : ∀ k, midSum k x = ∑ q ∈ Q_md x, modelCoordInd K (cutoffY x) k q :=
      fun k ↦ by ext ω; simp [midSum, Finset.sum_apply]
    have hcov_sum : cov[midSum a x, midSum b x; bernoulliPrimeMeasure (cutoffY x)] =
        ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, cov[modelCoordInd K (cutoffY x) a q,
          modelCoordInd K (cutoffY x) b ℓ; bernoulliPrimeMeasure (cutoffY x)] := by
      rw [hmid_fn a, hmid_fn b]
      exact covariance_sum_sum' (fun q _ ↦ hmem_ind a q) (fun ℓ _ ↦ hmem_ind b ℓ)
    have hdiag_split : (∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, cov[modelCoordInd K (cutoffY x) a q,
          modelCoordInd K (cutoffY x) b ℓ; bernoulliPrimeMeasure (cutoffY x)]) =
        (∑ q ∈ Q_md x, cov[modelCoordInd K (cutoffY x) a q,
          modelCoordInd K (cutoffY x) b q; bernoulliPrimeMeasure (cutoffY x)]) +
        (∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, if q ≠ ℓ then
          cov[modelCoordInd K (cutoffY x) a q, modelCoordInd K (cutoffY x) b ℓ;
            bernoulliPrimeMeasure (cutoffY x)] else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [← Finset.sum_filter (p := fun ℓ ↦ q ≠ ℓ), show (Q_md x).filter (fun ℓ ↦ q ≠ ℓ) =
        (Q_md x).erase q by ext ℓ; rw [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]]
      linarith [Finset.add_sum_erase (Q_md x) (fun ℓ ↦ cov[modelCoordInd K (cutoffY x) a q,
        modelCoordInd K (cutoffY x) b ℓ; bernoulliPrimeMeasure (cutoffY x)]) hq]
    rw [hcov_sum, hdiag_split, mul_add]
  have hc_nn : ∀ᶠ x : ℝ in atTop, 0 ≤ Real.iterLog 3 x / Real.iterLog 2 x := by
    filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hl2 hl3
    exact div_nonneg hl3.le hl2.le
  have hcov_sm_sm := tendsto_scaled_cov_zero (fun x ↦ bernoulliPrimeMeasure (cutoffY x)) _ hc_nn
    (smallSum i) (smallSum j) (hmem_sm i) (hmem_sm j) (hvar_small i) ⟨0, hvar_small j⟩
  have hcov_sm_md := tendsto_scaled_cov_zero (fun x ↦ bernoulliPrimeMeasure (cutoffY x)) _ hc_nn
    (smallSum i) (midSum j) (hmem_sm i) (hmem_md j) (hvar_small i)
    ⟨sylowLimitCovarianceMatrix K j j, (hmid_cov j j).congr' (Eventually.of_forall fun x ↦ by
      dsimp only; rw [covariance_self (hmem_md j x).aemeasurable])⟩
  have hcov_md_sm : Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      cov[midSum i x, smallSum j x; bernoulliPrimeMeasure (cutoffY x)]) atTop (𝓝 0) :=
    (tendsto_scaled_cov_zero (fun x ↦ bernoulliPrimeMeasure (cutoffY x)) _ hc_nn
      (smallSum j) (midSum i) (hmem_sm j) (hmem_md i) (hvar_small j)
      ⟨sylowLimitCovarianceMatrix K i i, (hmid_cov i i).congr' (Eventually.of_forall fun x ↦ by
        dsimp only; rw [covariance_self (hmem_md i x).aemeasurable])⟩).congr'
      (Eventually.of_forall fun x ↦ by dsimp only; rw [covariance_comm])
  have htot := (((hcov_sm_sm.add hcov_sm_md).add hcov_md_sm).add (hmid_cov i j))
  rw [zero_add, zero_add, zero_add] at htot
  refine htot.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hsplit i x, hsplit j x,
    covariance_add_left (hmem_sm i x) (hmem_md i x) ((hmem_sm j x).add (hmem_md j x)),
    covariance_add_right (hmem_sm i x) (hmem_sm j x) (hmem_md j x),
    covariance_add_right (hmem_md i x) (hmem_sm j x) (hmem_md j x)]
  ring

end LargeQTailAndCovMatrix

end ProbabilityTheory

end
