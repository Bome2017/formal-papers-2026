module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Podvigin, V. V. Ryzhikov, "The full
   diapason of convergence rates of Birkhoff averages for ergodic flows", arXiv:2601.21404,
   https://arxiv.org/abs/2601.21404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.Order.LiminfLimsup

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Maximum Convergence Rate and Slow-Rate Ergodicity Upgrade

This module formalizes the maximum $O(1/t)$ convergence rate of continuous-time Birkhoff averages
for zero-mean observables along the unit circle rotation and for flows with essentially bounded
periods, together with the shared `limsup` slow-rate divergence predicate and semiflow-ergodicity
upgrade lemma.

## Main declarations

- `Papers.arxiv_2601_21404.circleTranslationFlow_birkhoffAverage_eq_zero_of_nat`,
  `Papers.arxiv_2601_21404.circleTranslationFlow_birkhoffAverage_eq_zero_of_int`,
  `Papers.arxiv_2601_21404.abs_circleTranslationFlow_birkhoffAverage_le`: exact integer-time
  vanishing and uniform $O(1/t)$ bound for zero-mean $L^1$ functions along unit circle rotation.
- `Papers.arxiv_2601_21404.flowPeriod`,
  `Papers.arxiv_2601_21404.flowPeriod_eq_of_isMinimalPeriod`,
  `Papers.arxiv_2601_21404.isPeriod_toReal_flowPeriod_of_continuous`,
  `Papers.arxiv_2601_21404.periodic_flowBirkhoffAverage_sub_periodAverage_le`,
  `Papers.arxiv_2601_21404.boundedPeriod_flowBirkhoffAverage_rate`,
  `Papers.arxiv_2601_21404.boundedPeriod_flowBirkhoffAverage_rate_of_continuous`,
  `Papers.arxiv_2601_21404.ae_boundedPeriod_flowBirkhoffAverage_rate`: minimal period attainment
  and pointwise/almost-everywhere $O(1/t)$ convergence toward the period average.
- `Papers.arxiv_2601_21404.HasSlowBirkhoffRate`,
  `Papers.arxiv_2601_21404.hasSlowBirkhoffRate_iff`,
  `Papers.arxiv_2601_21404.hasSlowBirkhoffRate_of_le`,
  `Papers.arxiv_2601_21404.hasSlowBirkhoffRate_congr`,
  `Papers.arxiv_2601_21404.hasSlowBirkhoffRate_of_eventually_pos_eq`,
  `Papers.arxiv_2601_21404.hasSlowBirkhoffRate_of_tendsto_seq`,
  `Papers.arxiv_2601_21404.ae_hasSlowBirkhoffRate_of_ergodic`: `limsup` slow-rate predicate,
  comparison and eventual-positivity criteria, measurability, semiflow invariance, and ergodic
  zero-one upgrade.
- `Papers.arxiv_2601_21404.circleTranslationFlow_maximum_rate_witness`,
  `Papers.arxiv_2601_21404.boundedPeriod_flowBirkhoffAverage_rate_witness`: concrete
  non-vacuity witnesses on `UnitAddCircle`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21404

section CircleRotation

local instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma birkhoffSum_zero_const {α M : Type*} [AddCommMonoid M] (g : α → α)
    (n : ℕ) (x : α) : birkhoffSum g (fun _ ↦ (0 : M)) n x = 0 := by
  induction n with
  | zero => simp
  | succ n _ => simp [birkhoffSum_succ]

private lemma periodic_circleTranslationFlow_comp (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    Function.Periodic (fun s : ℝ ↦ f (circleTranslationFlow s x)) 1 := by
  intro s
  simp [circleTranslationFlow_apply]

private lemma intervalIntegrable_circleTranslationFlow_comp {f : UnitAddCircle → ℝ}
    (hf : Integrable f volume) (x : UnitAddCircle) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ f (circleTranslationFlow s x)) volume a b := by
  have hf_shift : Integrable (fun z : UnitAddCircle ↦ f (x + z)) volume :=
    hf.comp_add_left x
  have h01 : IntervalIntegrable (fun s : ℝ ↦ f (x + (s : UnitAddCircle))) volume 0 (0 + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      ((AddCircle.measurePreserving_mk 1 0).integrable_comp_of_integrable hf_shift)
  exact (periodic_circleTranslationFlow_comp f x).intervalIntegrable one_ne_zero h01 a b

/-- Along `MeasureTheory.circleTranslationFlow`, the unit-time orbital integral of a function
`f : UnitAddCircle → ℝ` equals its spatial Haar integral `∫ y, f y`. -/
theorem circleTranslationFlow_orbitalIntegral_one_eq (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    flowOrbitalIntegral circleTranslationFlow f 1 x = ∫ y : UnitAddCircle, f y := by
  rw [flowOrbitalIntegral_def, intervalIntegral.integral_of_le zero_le_one]
  have h01 : ∫ s in Ioc (0 : ℝ) (0 + 1), f (x + (s : UnitAddCircle)) =
      ∫ z : UnitAddCircle, f (x + z) :=
    UnitAddCircle.integral_preimage 0 (fun z : UnitAddCircle ↦ f (x + z))
  rw [zero_add] at h01
  exact h01.trans (integral_add_left_eq_self f x)

/-- For an integrable zero-mean observable `f : UnitAddCircle → ℝ`, the continuous-time Birkhoff
average along `MeasureTheory.circleTranslationFlow` vanishes at every natural-number time `n`. -/
theorem circleTranslationFlow_birkhoffAverage_eq_zero_of_nat {f : UnitAddCircle → ℝ}
    (hf : Integrable f volume) (hmean : ∫ x : UnitAddCircle, f x = 0)
    (n : ℕ) (x : UnitAddCircle) :
    flowBirkhoffAverage circleTranslationFlow f (n : ℝ) x = 0 := by
  rw [flowBirkhoffAverage_def,
    flowOrbitalIntegral_nat_eq_birkhoffSum circleTranslationFlow_zero
      (fun _ _ _ _ y ↦ circleTranslationFlow_add _ _ y) f x
      (fun N _ ↦ intervalIntegrable_circleTranslationFlow_comp hf x 0 N) n]
  have h1 : (fun y : UnitAddCircle ↦ flowOrbitalIntegral circleTranslationFlow f 1 y) =
      fun _ ↦ 0 := by
    ext y
    exact (circleTranslationFlow_orbitalIntegral_one_eq f y).trans hmean
  rw [h1, birkhoffSum_zero_const, smul_zero]

/-- For an integrable zero-mean observable `f : UnitAddCircle → ℝ`, the continuous-time Birkhoff
average along `MeasureTheory.circleTranslationFlow` vanishes at every integer time `k : ℤ`. -/
theorem circleTranslationFlow_birkhoffAverage_eq_zero_of_int {f : UnitAddCircle → ℝ}
    (hf : Integrable f volume) (hmean : ∫ x : UnitAddCircle, f x = 0)
    (k : ℤ) (x : UnitAddCircle) :
    flowBirkhoffAverage circleTranslationFlow f (k : ℝ) x = 0 := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast circleTranslationFlow_birkhoffAverage_eq_zero_of_nat hf hmean n x
  · rw [Int.cast_neg, Int.cast_natCast, flowBirkhoffAverage_def, flowOrbitalIntegral_def,
      intervalIntegral.integral_symm]
    have hshift : ∫ s in (-(n : ℝ))..0, f (circleTranslationFlow s x) =
        flowOrbitalIntegral circleTranslationFlow f (n : ℝ)
          (circleTranslationFlow (-(n : ℝ)) x) := by
      rw [flowOrbitalIntegral_def]
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun s : ℝ ↦ f (circleTranslationFlow s x)) (-(n : ℝ)) (a := 0) (b := (n : ℝ))
      simp only [add_zero, neg_add_cancel] at hcomp
      refine hcomp.symm.trans (intervalIntegral.integral_congr fun u _ ↦ ?_)
      rw [circleTranslationFlow_add]
    have hnat_orb : flowOrbitalIntegral circleTranslationFlow f (n : ℝ)
        (circleTranslationFlow (-(n : ℝ)) x) = 0 := by
      rw [flowOrbitalIntegral_nat_eq_birkhoffSum circleTranslationFlow_zero
        (fun _ _ _ _ y ↦ circleTranslationFlow_add _ _ y) f _
        (fun N _ ↦ intervalIntegrable_circleTranslationFlow_comp hf _ 0 N) n]
      have h1 : (fun y : UnitAddCircle ↦ flowOrbitalIntegral circleTranslationFlow f 1 y) =
          fun _ ↦ 0 := by
        ext y
        exact (circleTranslationFlow_orbitalIntegral_one_eq f y).trans hmean
      rw [h1, birkhoffSum_zero_const]
    rw [hshift, hnat_orb, neg_zero, smul_zero]

/-- For an integrable zero-mean observable `f : UnitAddCircle → ℝ`, the continuous-time Birkhoff
average along `MeasureTheory.circleTranslationFlow` satisfies the uniform $O(1/t)$ bound
`|flowBirkhoffAverage circleTranslationFlow f t x| ≤ (∫ y, |f y|) / t` for all `t > 0`. -/
theorem abs_circleTranslationFlow_birkhoffAverage_le {f : UnitAddCircle → ℝ}
    (hf : Integrable f volume) (hmean : ∫ x : UnitAddCircle, f x = 0)
    {t : ℝ} (ht : 0 < t) (x : UnitAddCircle) :
    |flowBirkhoffAverage circleTranslationFlow f t x| ≤ (∫ y : UnitAddCircle, |f y|) / t := by
  have hint_all : ∀ N : ℝ, 0 ≤ N →
      IntervalIntegrable (fun s : ℝ ↦ f (circleTranslationFlow s x)) volume 0 N :=
    fun N _ ↦ intervalIntegrable_circleTranslationFlow_comp hf x 0 N
  have horb : flowOrbitalIntegral circleTranslationFlow f t x =
      ∫ s in (⌊t⌋₊ : ℝ)..t, f (circleTranslationFlow s x) := by
    rw [flowOrbitalIntegral_eq_birkhoffSum_add_rem_of_intervalIntegrable
      circleTranslationFlow_zero (fun _ _ _ _ y ↦ circleTranslationFlow_add _ _ y)
      f ht.le x hint_all]
    have h1 : (fun y : UnitAddCircle ↦ flowOrbitalIntegral circleTranslationFlow f 1 y) =
        fun _ ↦ 0 := by
      ext y
      exact (circleTranslationFlow_orbitalIntegral_one_eq f y).trans hmean
    rw [h1, birkhoffSum_zero_const, zero_add]
  have hloc : LocallyIntegrableOn (fun s : ℝ ↦ f (circleTranslationFlow s x)) (Ici 0) volume := by
    intro s hs
    have hs0 : 0 ≤ s := hs
    exact ⟨Icc (-1) (s + 1),
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
        (intervalIntegrable_circleTranslationFlow_comp hf x (-1) (s + 1))⟩
  have hrem_bound : ‖∫ s in (⌊t⌋₊ : ℝ)..t, f (circleTranslationFlow s x)‖ ≤
      ∫ y : UnitAddCircle, |f y| := by
    refine (norm_rem_le_flowNormIntegral_one_iterate circleTranslationFlow_zero
      (fun _ _ _ _ y ↦ circleTranslationFlow_add _ _ y) hloc ht.le).trans_eq ?_
    have h1_abs := circleTranslationFlow_orbitalIntegral_one_eq (fun y ↦ |f y|)
      ((circleTranslationFlow 1)^[⌊t⌋₊] x)
    rw [flowOrbitalIntegral_def] at h1_abs
    simpa only [Real.norm_eq_abs] using h1_abs
  rw [flowBirkhoffAverage_def, horb, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht),
    div_eq_inv_mul]
  gcongr
  simpa only [Real.norm_eq_abs] using hrem_bound

end CircleRotation

section BoundedPeriodFlow

/-- The minimal positive period $\mathcal{P}(x) \in [0, \infty]$ of a point $x \in X$ under a
flow $T : \mathbb{R} \to X \to X$, defined as the infimum of $\{t > 0 \mid T_t(x) = x\}$ in
$\mathbb{R}_{\ge 0}^\infty$ (taking the value $\infty$ when $x$ has no positive period). -/
noncomputable def flowPeriod {X : Type*} (T : ℝ → X → X) (x : X) : ℝ≥0∞ :=
  sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 < t ∧ T t x = x})

/-- Definitional expansion of `flowPeriod`. -/
theorem flowPeriod_def {X : Type*} (T : ℝ → X → X) (x : X) :
    flowPeriod T x = sInf ((fun t : ℝ ↦ ENNReal.ofReal t) '' {t : ℝ | 0 < t ∧ T t x = x}) := by
  unfold flowPeriod; rfl

/-- Any positive period $P > 0$ of $x$ satisfies `flowPeriod T x ≤ ENNReal.ofReal P`. -/
theorem flowPeriod_le_of_isPeriod {X : Type*} {T : ℝ → X → X} {x : X} {P : ℝ}
    (hP : 0 < P) (hper : T P x = x) :
    flowPeriod T x ≤ ENNReal.ofReal P :=
  sInf_le ⟨P, ⟨hP, hper⟩, rfl⟩

/-- If `flowPeriod T x < ENNReal.ofReal b`, then $x$ admits a positive period $P \in (0, b)$. -/
theorem exists_period_lt_of_flowPeriod_lt {X : Type*} {T : ℝ → X → X} {x : X} {b : ℝ}
    (hlt : flowPeriod T x < ENNReal.ofReal b) :
    ∃ P : ℝ, 0 < P ∧ T P x = x ∧ P < b := by
  have hb_pos : 0 < b := by
    by_contra! hle
    rw [ENNReal.ofReal_of_nonpos hle] at hlt
    exact not_lt_bot hlt
  obtain ⟨_, ⟨P, ⟨hP_pos, hP_per⟩, rfl⟩, hP_lt⟩ := sInf_lt_iff.mp hlt
  exact ⟨P, hP_pos, hP_per, (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp hP_lt⟩

private lemma semiflow_nsmul_period {X : Type*} {T : ℝ → X → X} (h0 : ∀ y, T 0 y = y)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, T (s + t) y = T t (T s y))
    {P : ℝ} (hP : 0 ≤ P) {x : X} (hper : T P x = x) :
    ∀ k : ℕ, T ((k : ℝ) * P) x = x
  | 0 => by simp [h0]
  | k + 1 => by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        hadd (mul_nonneg (Nat.cast_nonneg k) hP) hP x,
        semiflow_nsmul_period h0 hadd hP hper k, hper]

private lemma flowOrbitalIntegral_nsmul_period {X : Type*} {T : ℝ → X → X} (h0 : ∀ y, T 0 y = y)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, T (s + t) y = T t (T s y))
    (f : X → ℝ) {P : ℝ} (hP : 0 ≤ P) {x : X} (hper : T P x = x) :
    ∀ k : ℕ, IntervalIntegrable (fun s : ℝ ↦ f (T s x)) volume 0 ((k : ℝ) * P) →
      flowOrbitalIntegral T f ((k : ℝ) * P) x = (k : ℝ) * flowOrbitalIntegral T f P x
  | 0, _ => by simp
  | k + 1, hint => by
      have heq : (((k + 1 : ℕ) : ℝ) * P) = (k : ℝ) * P + P := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [heq] at hint ⊢
      have hk_mem : (k : ℝ) * P ∈ uIcc 0 ((k : ℝ) * P + P) := by
        rw [uIcc_of_le (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hP) hP)]
        exact ⟨mul_nonneg (Nat.cast_nonneg k) hP, le_add_of_nonneg_right hP⟩
      obtain ⟨hint1, _⟩ := (IntervalIntegrable.trans_iff hk_mem).mp hint
      rw [flowOrbitalIntegral_add_horizon hadd f (mul_nonneg (Nat.cast_nonneg k) hP) hP x hint,
        semiflow_nsmul_period h0 hadd hP hper k,
        flowOrbitalIntegral_nsmul_period h0 hadd f hP hper k hint1,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- **Periodic trajectory Birkhoff rate**: along a semiflow $T$, if $P > 0$ satisfies $T_P(x) = x$
and $s \mapsto f(T_s(x))$ is interval-integrable on $[0, \max(t, P)]$, then for every $t > 0$,
$$
  \left|A(f, t, x) - \frac{1}{P} \int_0^P f(T_s(x))\,\mathrm{d}s\right|
  \le \frac{2}{t} \int_0^P |f(T_s(x))|\,\mathrm{d}s.
$$ -/
theorem periodic_flowBirkhoffAverage_sub_periodAverage_le {X : Type*} {T : ℝ → X → X}
    (h0 : ∀ y, T 0 y = y)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, T (s + t) y = T t (T s y))
    (f : X → ℝ) {P : ℝ} (hP : 0 < P) {x : X} (hper : T P x = x)
    {t : ℝ} (ht : 0 < t)
    (hint : IntervalIntegrable (fun s : ℝ ↦ f (T s x)) volume 0 (max t P)) :
    |flowBirkhoffAverage T f t x - P⁻¹ * ∫ s in (0 : ℝ)..P, f (T s x)| ≤
      (2 / t) * ∫ s in (0 : ℝ)..P, |f (T s x)| := by
  let N : ℕ := ⌊t / P⌋₊
  let r : ℝ := t - (N : ℝ) * P
  have hNP_le : (N : ℝ) * P ≤ t :=
    (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg ht.le hP.le))
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hNP_le
  have hr_lt : r < P := by
    have hlt : t / P < (N : ℝ) + 1 := Nat.lt_floor_add_one (t / P)
    have hmul : t < ((N : ℝ) + 1) * P := (div_lt_iff₀ hP).mp hlt
    dsimp only [r]
    linarith
  have ht_decomp : t = (N : ℝ) * P + r := by dsimp only [r]; ring
  have hint_t : IntervalIntegrable (fun s : ℝ ↦ f (T s x)) volume 0 t :=
    hint.mono_set (by
      rw [uIcc_of_le ht.le, uIcc_of_le (le_sup_of_le_left ht.le)]
      exact Icc_subset_Icc_right (le_max_left t P))
  have hint_P : IntervalIntegrable (fun s : ℝ ↦ f (T s x)) volume 0 P :=
    hint.mono_set (by
      rw [uIcc_of_le hP.le, uIcc_of_le (le_sup_of_le_right hP.le)]
      exact Icc_subset_Icc_right (le_max_right t P))
  have hint_NP : IntervalIntegrable (fun s : ℝ ↦ f (T s x)) volume 0 ((N : ℝ) * P) :=
    hint_t.mono_set (by
      rw [uIcc_of_le (mul_nonneg (Nat.cast_nonneg N) hP.le), uIcc_of_le ht.le]
      exact Icc_subset_Icc_right hNP_le)
  have horb_t : flowOrbitalIntegral T f t x =
      (N : ℝ) * flowOrbitalIntegral T f P x + flowOrbitalIntegral T f r x := by
    rw [ht_decomp] at hint_t ⊢
    rw [flowOrbitalIntegral_add_horizon hadd f (mul_nonneg (Nat.cast_nonneg N) hP.le) hr_nonneg x
        hint_t,
      semiflow_nsmul_period h0 hadd hP.le hper N,
      flowOrbitalIntegral_nsmul_period h0 hadd f hP.le hper N hint_NP]
  set IP : ℝ := ∫ s in (0 : ℝ)..P, f (T s x)
  set Ir : ℝ := ∫ s in (0 : ℝ)..r, f (T s x)
  set IAP : ℝ := ∫ s in (0 : ℝ)..P, |f (T s x)|
  have hdiff_eq : flowBirkhoffAverage T f t x - P⁻¹ * IP =
      ((N : ℝ) / t - P⁻¹) * IP + t⁻¹ * Ir := by
    rw [flowBirkhoffAverage_def, horb_t, smul_eq_mul, flowOrbitalIntegral_def,
      flowOrbitalIntegral_def]
    change t⁻¹ * ((N : ℝ) * IP + Ir) - P⁻¹ * IP = ((N : ℝ) / t - P⁻¹) * IP + t⁻¹ * Ir
    ring
  have hcoeff_bound : |(N : ℝ) / t - P⁻¹| ≤ t⁻¹ := by
    have hcoeff_eq : (N : ℝ) / t - P⁻¹ = -(r / (t * P)) := by
      have ht_ne : t ≠ 0 := ht.ne'
      have hP_ne : P ≠ 0 := hP.ne'
      dsimp only [r]
      field_simp [ht_ne, hP_ne]
      ring
    rw [hcoeff_eq, abs_neg, abs_of_nonneg (div_nonneg hr_nonneg (mul_nonneg ht.le hP.le))]
    calc r / (t * P) ≤ P / (t * P) := by gcongr
      _ = t⁻¹ := by field_simp [ht.ne', hP.ne']
  have hIP_le : |IP| ≤ IAP := by
    simpa only [IP, IAP, Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun s : ℝ ↦ f (T s x)) (a := 0) (b := P) (μ := volume) hP.le
  have hIr_le : |Ir| ≤ IAP := by
    have h1 : |Ir| ≤ ∫ s in (0 : ℝ)..r, |f (T s x)| := by
      simpa only [Ir, Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s : ℝ ↦ f (T s x)) (a := 0) (b := r) (μ := volume) hr_nonneg
    refine h1.trans ?_
    dsimp only [IAP]
    rw [intervalIntegral.integral_of_le hr_nonneg, intervalIntegral.integral_of_le hP.le]
    exact setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hP.le).mp hint_P.norm)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans hr_lt.le⟩)
  calc |flowBirkhoffAverage T f t x - P⁻¹ * IP|
      = |((N : ℝ) / t - P⁻¹) * IP + t⁻¹ * Ir| := by rw [hdiff_eq]
    _ ≤ |((N : ℝ) / t - P⁻¹) * IP| + |t⁻¹ * Ir| := abs_add_le _ _
    _ = |(N : ℝ) / t - P⁻¹| * |IP| + t⁻¹ * |Ir| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    _ ≤ t⁻¹ * IAP + t⁻¹ * IAP := by gcongr
    _ = (2 / t) * IAP := by ring

/-- Almost-everywhere $O(1/t)$ convergence toward the period average when `flowPeriod T` is
almost everywhere positive, essentially bounded by $M$, and attained as a period. -/
theorem boundedPeriod_flowBirkhoffAverage_rate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ℝ → X → X} (h0 : ∀ y, T 0 y = y)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, T (s + t) y = T t (T s y))
    {f : X → ℝ}
    (hloc : ∀ᵐ x ∂μ, LocallyIntegrableOn (fun s : ℝ ↦ f (T s x)) (Ici 0) volume)
    {M : ℝ}
    (hper : ∀ᵐ x ∂μ, 0 < flowPeriod T x ∧ flowPeriod T x ≤ ENNReal.ofReal M ∧
      T (flowPeriod T x).toReal x = x)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂μ, |flowBirkhoffAverage T f t x -
        (flowPeriod T x).toReal⁻¹ * ∫ s in (0 : ℝ)..(flowPeriod T x).toReal, f (T s x)| ≤
      (2 / t) * ∫ s in (0 : ℝ)..(flowPeriod T x).toReal, |f (T s x)| := by
  filter_upwards [hloc, hper] with x hx_loc ⟨hx_pos, hx_le, hx_per⟩
  have hx_ne_top : flowPeriod T x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx_le
  have hP_pos : 0 < (flowPeriod T x).toReal := ENNReal.toReal_pos hx_pos.ne' hx_ne_top
  have hmax_nonneg : 0 ≤ max t (flowPeriod T x).toReal := le_sup_of_le_left ht.le
  have hint : IntervalIntegrable (fun s : ℝ ↦ f (T s x)) volume 0 (max t (flowPeriod T x).toReal) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hmax_nonneg).mpr
      (hx_loc.integrableOn_compact_subset (fun _ hs ↦ hs.1) isCompact_Icc)
  exact periodic_flowBirkhoffAverage_sub_periodAverage_le h0 hadd f hP_pos hx_per ht hint

/-- Uniform-in-space $O(1/t)$ bound for a bounded observable `f` along a flow with periods
bounded by `M > 0`. -/
theorem boundedPeriod_flowBirkhoffAverage_rate_of_bdd {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : ℝ → X → X} (h0 : ∀ y, T 0 y = y)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, T (s + t) y = T t (T s y))
    {f : X → ℝ}
    (hloc : ∀ᵐ x ∂μ, LocallyIntegrableOn (fun s : ℝ ↦ f (T s x)) (Ici 0) volume)
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ y : X, |f y| ≤ C)
    {M : ℝ} (hM : 0 < M)
    (hper : ∀ᵐ x ∂μ, 0 < flowPeriod T x ∧ flowPeriod T x ≤ ENNReal.ofReal M ∧
      T (flowPeriod T x).toReal x = x)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂μ, |flowBirkhoffAverage T f t x -
        (flowPeriod T x).toReal⁻¹ * ∫ s in (0 : ℝ)..(flowPeriod T x).toReal, f (T s x)| ≤
      (2 * C * M) / t := by
  filter_upwards [boundedPeriod_flowBirkhoffAverage_rate h0 hadd hloc hper ht, hper] with
    x hx_rate ⟨hx_pos, hx_le, _⟩
  have hx_ne_top : flowPeriod T x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx_le
  have hP_pos : 0 < (flowPeriod T x).toReal := ENNReal.toReal_pos hx_pos.ne' hx_ne_top
  have hP_le_M : (flowPeriod T x).toReal ≤ M := ENNReal.toReal_le_of_le_ofReal hM.le hx_le
  have hint_P : ∫ s in (0 : ℝ)..(flowPeriod T x).toReal, |f (T s x)| ≤ C * M := by
    rw [intervalIntegral.integral_of_le hP_pos.le]
    have hnonneg : 0 ≤ ∫ s in Ioc (0 : ℝ) (flowPeriod T x).toReal, |f (T s x)| :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
    calc ∫ s in Ioc (0 : ℝ) (flowPeriod T x).toReal, |f (T s x)|
        = |(∫ s in Ioc (0 : ℝ) (flowPeriod T x).toReal, |f (T s x)|)| :=
          (abs_of_nonneg hnonneg).symm
      _ ≤ C * Measure.real volume (Ioc (0 : ℝ) (flowPeriod T x).toReal) := by
          simpa only [Real.norm_eq_abs] using
            norm_setIntegral_le_of_norm_le_const
              (f := fun s : ℝ ↦ |f (T s x)|) (C := C)
              (s := Ioc (0 : ℝ) (flowPeriod T x).toReal) (μ := volume) measure_Ioc_lt_top
              (fun s _ ↦ by simpa only [Real.norm_eq_abs, abs_abs] using hf_bdd (T s x))
      _ = C * (flowPeriod T x).toReal := by
          rw [Real.volume_real_Ioc_of_le hP_pos.le, sub_zero]
      _ ≤ C * M := by gcongr
  calc |flowBirkhoffAverage T f t x -
          (flowPeriod T x).toReal⁻¹ * (∫ s in (0 : ℝ)..(flowPeriod T x).toReal, f (T s x))|
      ≤ (2 / t) * ∫ s in (0 : ℝ)..(flowPeriod T x).toReal, |f (T s x)| := hx_rate
    _ ≤ (2 / t) * (C * M) := by gcongr
    _ = (2 * C * M) / t := by ring

/-- If $P > 0$ satisfies $T_P(x) = x$ and $T_t(x) \ne x$ for every $t \in (0, P)$, then
`flowPeriod T x = ENNReal.ofReal P`. -/
theorem flowPeriod_eq_of_isMinimalPeriod {X : Type*} {T : ℝ → X → X} {x : X} {P : ℝ}
    (hP : 0 < P) (hper : T P x = x) (hmin : ∀ t : ℝ, 0 < t → t < P → T t x ≠ x) :
    flowPeriod T x = ENNReal.ofReal P := by
  refine le_antisymm (flowPeriod_le_of_isPeriod hP hper) (le_sInf ?_)
  rintro _ ⟨t, ⟨ht_pos, ht_per⟩, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hlt
  exact hmin t ht_pos hlt ht_per

/-- For a continuous trajectory $t \mapsto T_t(x)$ in a Hausdorff space $X$, if
`0 < flowPeriod T x` and `flowPeriod T x ≠ ⊤`, then
$P = (\mathrm{flowPeriod}\; T\; x).\mathrm{toReal}$ is itself a period: $T_P(x) = x$. -/
theorem isPeriod_toReal_flowPeriod_of_continuous {X : Type*} [TopologicalSpace X] [T2Space X]
    {T : ℝ → X → X} {x : X} (hcont : Continuous (fun t : ℝ ↦ T t x))
    (hpos : 0 < flowPeriod T x) (hne_top : flowPeriod T x ≠ ⊤) :
    T (flowPeriod T x).toReal x = x := by
  set P : ℝ := (flowPeriod T x).toReal
  have hP_pos : 0 < P := ENNReal.toReal_pos hpos.ne' hne_top
  have hP_ofReal : ENNReal.ofReal P = flowPeriod T x := ENNReal.ofReal_toReal hne_top
  have hclosed : IsClosed {t : ℝ | T t x = x} := isClosed_eq hcont continuous_const
  suffices hmem : P ∈ closure {t : ℝ | T t x = x} by rwa [hclosed.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : flowPeriod T x < ENNReal.ofReal (P + ε) := by
    rw [← hP_ofReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨t, ht_pos, ht_per, ht_lt⟩ := exists_period_lt_of_flowPeriod_lt hlt
  have hP_le : P ≤ t := by
    have hle : ENNReal.ofReal P ≤ ENNReal.ofReal t :=
      hP_ofReal.le.trans (flowPeriod_le_of_isPeriod ht_pos ht_per)
    exact (ENNReal.ofReal_le_ofReal_iff ht_pos.le).mp hle
  refine ⟨t, ht_per, ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hP_le), neg_sub]
  linarith

/-- Almost-everywhere $O(1/t)$ convergence toward the period average for a flow with
almost-everywhere continuous trajectories and positive periods essentially bounded by $M$. -/
theorem boundedPeriod_flowBirkhoffAverage_rate_of_continuous {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [T2Space X] {μ : Measure X}
    {T : ℝ → X → X} (h0 : ∀ y, T 0 y = y)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, T (s + t) y = T t (T s y))
    (hcont : ∀ᵐ x ∂μ, Continuous (fun t : ℝ ↦ T t x))
    {f : X → ℝ}
    (hloc : ∀ᵐ x ∂μ, LocallyIntegrableOn (fun s : ℝ ↦ f (T s x)) (Ici 0) volume)
    {M : ℝ}
    (hper : ∀ᵐ x ∂μ, 0 < flowPeriod T x ∧ flowPeriod T x ≤ ENNReal.ofReal M)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂μ, |flowBirkhoffAverage T f t x -
        (flowPeriod T x).toReal⁻¹ * ∫ s in (0 : ℝ)..(flowPeriod T x).toReal, f (T s x)| ≤
      (2 / t) * ∫ s in (0 : ℝ)..(flowPeriod T x).toReal, |f (T s x)| := by
  have hper' : ∀ᵐ x ∂μ, 0 < flowPeriod T x ∧ flowPeriod T x ≤ ENNReal.ofReal M ∧
      T (flowPeriod T x).toReal x = x := by
    filter_upwards [hcont, hper] with x hx_cont ⟨hx_pos, hx_le⟩
    have hx_ne_top : flowPeriod T x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx_le
    exact ⟨hx_pos, hx_le, isPeriod_toReal_flowPeriod_of_continuous hx_cont hx_pos hx_ne_top⟩
  exact boundedPeriod_flowBirkhoffAverage_rate h0 hadd hloc hper' ht

/-- Simultaneous almost-everywhere $O(1/t)$ convergence for all $t > 0$ toward the period average
when `flowPeriod T` is almost everywhere positive, essentially bounded by $M$, and attained as a
period. -/
theorem ae_boundedPeriod_flowBirkhoffAverage_rate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ℝ → X → X} (h0 : ∀ y, T 0 y = y)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, T (s + t) y = T t (T s y))
    {f : X → ℝ}
    (hloc : ∀ᵐ x ∂μ, LocallyIntegrableOn (fun s : ℝ ↦ f (T s x)) (Ici 0) volume)
    {M : ℝ}
    (hper : ∀ᵐ x ∂μ, 0 < flowPeriod T x ∧ flowPeriod T x ≤ ENNReal.ofReal M ∧
      T (flowPeriod T x).toReal x = x) :
    ∀ᵐ x ∂μ, ∀ {t : ℝ}, 0 < t →
      |flowBirkhoffAverage T f t x -
          (flowPeriod T x).toReal⁻¹ * ∫ s in (0 : ℝ)..(flowPeriod T x).toReal, f (T s x)| ≤
        (2 / t) * ∫ s in (0 : ℝ)..(flowPeriod T x).toReal, |f (T s x)| := by
  filter_upwards [hloc, hper] with x hx_loc ⟨hx_pos, hx_le, hx_per⟩
  intro t ht
  have hx_ne_top : flowPeriod T x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx_le
  have hP_pos : 0 < (flowPeriod T x).toReal := ENNReal.toReal_pos hx_pos.ne' hx_ne_top
  have hmax_nonneg : 0 ≤ max t (flowPeriod T x).toReal := le_sup_of_le_left ht.le
  have hint : IntervalIntegrable (fun s : ℝ ↦ f (T s x)) volume 0 (max t (flowPeriod T x).toReal) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hmax_nonneg).mpr
      (hx_loc.integrableOn_compact_subset (fun _ hs ↦ hs.1) isCompact_Icc)
  exact periodic_flowBirkhoffAverage_sub_periodAverage_le h0 hadd f hP_pos hx_per ht hint

end BoundedPeriodFlow

section SlowRateErgodicity

/-- A point $x \in X$ exhibits slow Birkhoff convergence relative to $\varphi : \mathbb{R} \to
\mathbb{R}$ when $\limsup_{t \to +\infty} |A(f, t, x)| / \varphi(t) = +\infty$. -/
noncomputable def HasSlowBirkhoffRate {X : Type*} (T : ℝ → X → X) (f : X → ℝ) (φ : ℝ → ℝ)
    (x : X) : Prop :=
  Filter.limsup (fun t : ℝ ↦ ((|MeasureTheory.flowBirkhoffAverage T f t x| / φ t : ℝ) : EReal))
    Filter.atTop = ⊤

/-- Definitional expansion of `HasSlowBirkhoffRate`. -/
theorem hasSlowBirkhoffRate_def {X : Type*} (T : ℝ → X → X) (f : X → ℝ) (φ : ℝ → ℝ) (x : X) :
    HasSlowBirkhoffRate T f φ x =
      (Filter.limsup
        (fun t : ℝ ↦ ((|MeasureTheory.flowBirkhoffAverage T f t x| / φ t : ℝ) : EReal))
        Filter.atTop = ⊤) := by
  unfold HasSlowBirkhoffRate; rfl

/-- Characterization of `HasSlowBirkhoffRate` via unboundedness along cofinal times:
$\limsup_{t \to +\infty} |A(f, t, x)| / \varphi(t) = +\infty$ if and only if for every
$M \in \mathbb{R}$, $|A(f, t, x)| / \varphi(t) > M$ holds frequently as $t \to +\infty$. -/
@[simp]
theorem hasSlowBirkhoffRate_iff {X : Type*} {T : ℝ → X → X} {f : X → ℝ} {φ : ℝ → ℝ} {x : X} :
    HasSlowBirkhoffRate T f φ x ↔
      ∀ M : ℝ, ∃ᶠ t in Filter.atTop, M < |MeasureTheory.flowBirkhoffAverage T f t x| / φ t := by
  unfold HasSlowBirkhoffRate
  refine ⟨fun h M ↦ ?_, fun h ↦ ?_⟩
  · have hlt : ((M : ℝ) : EReal) <
        Filter.limsup (fun t : ℝ ↦ ((|flowBirkhoffAverage T f t x| / φ t : ℝ) : EReal)) atTop := by
      rw [h]; exact EReal.coe_lt_top M
    exact (Filter.frequently_lt_of_lt_limsup
      (hu := Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ OrderBot.bot_le _) hlt).mono
      fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht
  · refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
    induction b using EReal.rec with
    | bot => exact bot_lt_iff_ne_bot.mpr (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (Filter.le_limsup_of_frequently_le ((h 0).mono fun _ ht ↦
          EReal.coe_le_coe_iff.mpr ht.le))))
    | top => exact (lt_irrefl _ hb).elim
    | coe M =>
      have hfreq : ∃ᶠ t in atTop,
          (((M + 1 : ℝ) : EReal)) ≤ ((|flowBirkhoffAverage T f t x| / φ t : ℝ) : EReal) :=
        (h (M + 1)).mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht.le
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith))
        (Filter.le_limsup_of_frequently_le hfreq)

/-- Monotonicity of `HasSlowBirkhoffRate` with respect to smaller comparison rates: if
$0 < \varphi_1(t) \le \varphi_2(t)$ eventually as $t \to +\infty$ and
`HasSlowBirkhoffRate T f φ₂ x`, then `HasSlowBirkhoffRate T f φ₁ x`. -/
theorem hasSlowBirkhoffRate_of_le {X : Type*} {T : ℝ → X → X} {f : X → ℝ}
    {φ₁ φ₂ : ℝ → ℝ} {x : X}
    (hφ₁_pos : ∀ᶠ t : ℝ in Filter.atTop, 0 < φ₁ t)
    (hle : ∀ᶠ t : ℝ in Filter.atTop, φ₁ t ≤ φ₂ t)
    (hslow : HasSlowBirkhoffRate T f φ₂ x) :
    HasSlowBirkhoffRate T f φ₁ x := by
  rw [hasSlowBirkhoffRate_iff] at hslow ⊢
  intro M
  refine ((hslow (max M 0)).and_eventually (hφ₁_pos.and hle)).mono fun t ⟨hM, hpos, hle_t⟩ ↦ ?_
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hquot_nonneg : 0 ≤ |flowBirkhoffAverage T f t x| / φ₂ t := (hM0.trans_lt hM).le
  have hdiv : |flowBirkhoffAverage T f t x| / φ₂ t ≤ |flowBirkhoffAverage T f t x| / φ₁ t :=
    div_le_div_of_nonneg_left (abs_nonneg _) hpos hle_t
  exact (le_max_left M 0).trans_lt (hM.trans_le hdiv)

/-- Sequence criterion for `HasSlowBirkhoffRate`: if $t_n \to +\infty$ and
$|A(f, t_n, x)| / \varphi(t_n) \to +\infty$, then `HasSlowBirkhoffRate T f φ x`. -/
theorem hasSlowBirkhoffRate_of_tendsto_seq {X : Type*} {T : ℝ → X → X} {f : X → ℝ}
    {φ : ℝ → ℝ} {x : X} {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto
      (fun n : ℕ ↦ |MeasureTheory.flowBirkhoffAverage T f (t n) x| / φ (t n))
      Filter.atTop Filter.atTop) :
    HasSlowBirkhoffRate T f φ x := by
  rw [hasSlowBirkhoffRate_iff]
  intro M
  rw [Filter.frequently_atTop]
  intro a
  have hev : ∀ᶠ n : ℕ in atTop,
      a ≤ t n ∧ M < |flowBirkhoffAverage T f (t n) x| / φ (t n) :=
    (ht.eventually_ge_atTop a).and (hlim.eventually_gt_atTop M)
  obtain ⟨n, hn_ge, hn_gt⟩ := hev.exists
  exact ⟨t n, hn_ge, hn_gt⟩

private lemma measurable_flowBirkhoffAverage_of_bdd {X : Type*} [MeasurableSpace X]
    {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    {f : X → ℝ} (hf_meas : Measurable f) {t : ℝ} (ht : 0 < t) :
    Measurable (fun x : X ↦ flowBirkhoffAverage T f t x) := by
  have heq : (fun x : X ↦ flowBirkhoffAverage T f t x) =
      fun x : X ↦ t⁻¹ * ∫ s in Ioc (0 : ℝ) t, f (T s x) := by
    ext x
    rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def,
      intervalIntegral.integral_of_le ht.le, smul_eq_mul]
  rw [heq]
  have hjoint : StronglyMeasurable (Function.uncurry fun s x ↦ f (T s x)) :=
    (hf_meas.comp hT_meas).stronglyMeasurable
  exact measurable_const.mul
    (hjoint.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) t))).measurable

private lemma abs_flowBirkhoffAverage_sub_le_of_bdd {X : Type*} [MeasurableSpace X]
    {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    {f : X → ℝ} (hf_meas : Measurable f) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hf_bdd : ∀ x : X, |f x| ≤ C₀)
    (x : X) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    |flowBirkhoffAverage T f t x - flowBirkhoffAverage T f s x| ≤ (2 * C₀ + 1) * |t - s| := by
  have ht : 1 ≤ t := hs.trans hst
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hint_t : IntervalIntegrable (fun u : ℝ ↦ f (T u x)) volume 0 t :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := C₀))
      (hf_meas.comp (hT_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by simpa only [Real.norm_eq_abs] using hf_bdd (T u x))
  have hs_mem : s ∈ uIcc 0 t := by rw [uIcc_of_le ht0.le]; exact ⟨hs0.le, hst⟩
  obtain ⟨hint_s, hint_st⟩ := (IntervalIntegrable.trans_iff hs_mem).mp hint_t
  have horb_split : flowOrbitalIntegral T f t x =
      flowOrbitalIntegral T f s x + ∫ u in s..t, f (T u x) := by
    rw [flowOrbitalIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals hint_s hint_st,
      flowOrbitalIntegral_def]
  have hdiff : flowBirkhoffAverage T f t x - flowBirkhoffAverage T f s x =
      (t⁻¹ - s⁻¹) * flowOrbitalIntegral T f s x + t⁻¹ * ∫ u in s..t, f (T u x) := by
    rw [flowBirkhoffAverage_def, flowBirkhoffAverage_def, horb_split, smul_eq_mul, smul_eq_mul]
    ring
  have hIs_le : |flowOrbitalIntegral T f s x| ≤ s * C₀ := by
    rw [flowOrbitalIntegral_def, intervalIntegral.integral_of_le hs0.le]
    calc |∫ u in Ioc (0 : ℝ) s, f (T u x)|
        ≤ C₀ * Measure.real volume (Ioc (0 : ℝ) s) := by
          simpa only [Real.norm_eq_abs] using
            norm_setIntegral_le_of_norm_le_const
              (f := fun u : ℝ ↦ f (T u x)) (C := C₀) (s := Ioc (0 : ℝ) s) (μ := volume)
              measure_Ioc_lt_top
              (fun u _ ↦ by simpa only [Real.norm_eq_abs] using hf_bdd (T u x))
      _ = s * C₀ := by
          rw [Real.volume_real_Ioc_of_le hs0.le, sub_zero, mul_comm]
  have hIst_le : |∫ u in s..t, f (T u x)| ≤ (t - s) * C₀ := by
    rw [intervalIntegral.integral_of_le hst]
    calc |∫ u in Ioc s t, f (T u x)|
        ≤ C₀ * Measure.real volume (Ioc s t) := by
          simpa only [Real.norm_eq_abs] using
            norm_setIntegral_le_of_norm_le_const
              (f := fun u : ℝ ↦ f (T u x)) (C := C₀) (s := Ioc s t) (μ := volume)
              measure_Ioc_lt_top
              (fun u _ ↦ by simpa only [Real.norm_eq_abs] using hf_bdd (T u x))
      _ = (t - s) * C₀ := by
          rw [Real.volume_real_Ioc_of_le hst, mul_comm]
  have hinv_diff : |t⁻¹ - s⁻¹| * (s * C₀) = ((t - s) / t) * C₀ := by
    have heq : t⁻¹ - s⁻¹ = -((t - s) / (t * s)) := by
      field_simp [ht0.ne', hs0.ne']
      ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) (mul_nonneg ht0.le hs0.le))]
    field_simp [ht0.ne', hs0.ne']
  rw [hdiff, abs_of_nonneg (sub_nonneg.mpr hst)]
  calc |(t⁻¹ - s⁻¹) * flowOrbitalIntegral T f s x + t⁻¹ * ∫ u in s..t, f (T u x)|
      ≤ |(t⁻¹ - s⁻¹) * flowOrbitalIntegral T f s x| + |t⁻¹ * ∫ u in s..t, f (T u x)| :=
        abs_add_le _ _
    _ = |t⁻¹ - s⁻¹| * |flowOrbitalIntegral T f s x| + t⁻¹ * |∫ u in s..t, f (T u x)| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    _ ≤ |t⁻¹ - s⁻¹| * (s * C₀) + t⁻¹ * ((t - s) * C₀) := by gcongr
    _ = ((t - s) / t) * C₀ + ((t - s) / t) * C₀ := by rw [hinv_diff]; ring
    _ = 2 * C₀ * ((t - s) / t) := by ring
    _ ≤ 2 * C₀ * (t - s) := by
        gcongr
        exact div_le_self (sub_nonneg.mpr hst) ht
    _ ≤ (2 * C₀ + 1) * (t - s) := by nlinarith [sub_nonneg.mpr hst]

private lemma abs_flowBirkhoffAverage_lip_of_bdd {X : Type*} [MeasurableSpace X]
    {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    {f : X → ℝ} (hf_meas : Measurable f) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hf_bdd : ∀ x : X, |f x| ≤ C₀)
    (x : X) {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    |(|flowBirkhoffAverage T f t x| - |flowBirkhoffAverage T f s x|)| ≤ (2 * C₀ + 1) * |t - s| := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rcases le_total s t with hst | hts
  · exact abs_flowBirkhoffAverage_sub_le_of_bdd hT_meas hf_meas hC₀ hf_bdd x hs hst
  · rw [abs_sub_comm, abs_sub_comm t s]
    exact abs_flowBirkhoffAverage_sub_le_of_bdd hT_meas hf_meas hC₀ hf_bdd x ht hts

/-- Measurability of the set of points with slow Birkhoff convergence rate for a jointly
measurable semiflow, a bounded measurable observable `f`, and any positive rate function `φ`. -/
theorem measurableSet_hasSlowBirkhoffRate {X : Type*} [MeasurableSpace X]
    {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    {f : X → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x : X, |f x| ≤ C)
    {φ : ℝ → ℝ} (hφ_pos : ∀ t : ℝ, 0 < t → 0 < φ t) :
    MeasurableSet {x : X | HasSlowBirkhoffRate T f φ x} := by
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hf_bdd₀ : ∀ x : X, |f x| ≤ C₀ := fun x ↦ (hf_bdd x).trans (le_max_left C 0)
  let L : ℝ := 2 * C₀ + 1
  have hL : 0 < L := by dsimp only [L]; linarith
  let d : ℕ → ℕ × ℕ → ℝ := fun N p ↦ ((N + 1 : ℕ) : ℝ) + (p.1 : ℝ) / ((p.2 : ℝ) + 1)
  have hd_ge : ∀ N p, ((N + 1 : ℕ) : ℝ) ≤ d N p := fun N p ↦
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (by positivity))
  let δ : ℕ → ℝ := fun m ↦ 1 / (4 * ((m : ℝ) + 1) * L)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by dsimp only [δ]; positivity
  let I : ℕ → ℕ × ℕ → ℕ → Set ℝ := fun N p m ↦
    {t : ℝ | ((N + 1 : ℕ) : ℝ) ≤ t ∧ |t - d N p| < δ m}
  have hI_ne : ∀ N p m, (I N p m).Nonempty := fun N p m ↦
    ⟨d N p, hd_ge N p, by simp [hδ_pos m]⟩
  let α : ℕ → ℕ → ℕ × ℕ → ℕ → ℝ := fun k N p m ↦
    sInf ((fun t : ℝ ↦ (k : ℝ) * φ t) '' I N p m)
  have hα_bdd : ∀ (k N : ℕ) (p : ℕ × ℕ) (m : ℕ),
      BddBelow ((fun t : ℝ ↦ (k : ℝ) * φ t) '' I N p m) :=
    fun k N p m ↦ ⟨(0 : ℝ), by
      rintro _ ⟨t, ht, rfl⟩
      have ht_pos : (0 : ℝ) < t :=
        lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos N)) ht.1
      exact mul_nonneg (Nat.cast_nonneg k) (hφ_pos t ht_pos).le⟩
  let S_step : ℕ → ℕ → Set X := fun k N ↦
    ⋃ (m : ℕ) (p : ℕ × ℕ),
      {x : X | α k N p m + 1 / (2 * ((m : ℝ) + 1)) < |flowBirkhoffAverage T f (d N p) x|}
  have hS_step_meas : ∀ k N, MeasurableSet (S_step k N) := fun k N ↦ by
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun p ↦ ?_
    have hd_pos : 0 < d N p :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos N)) (hd_ge N p)
    exact measurableSet_lt measurable_const
      (measurable_flowBirkhoffAverage_of_bdd hT_meas hf_meas hd_pos).norm
  have hS_step_iff : ∀ k N x, x ∈ S_step k N ↔
      ∃ t : ℝ, ((N + 1 : ℕ) : ℝ) ≤ t ∧
        (k : ℝ) < |flowBirkhoffAverage T f t x| / φ t := by
    intro k N x
    simp only [S_step, mem_iUnion, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, p, hlt⟩
      have hne : ((fun t : ℝ ↦ (k : ℝ) * φ t) '' I N p m).Nonempty := (hI_ne N p m).image _
      have hα_lt : α k N p m < α k N p m + 1 / (4 * ((m : ℝ) + 1)) := by
        linarith [show (0 : ℝ) < 1 / (4 * ((m : ℝ) + 1)) by positivity]
      obtain ⟨_, ⟨t, ⟨ht_ge, ht_close⟩, rfl⟩, ht_lt⟩ := (csInf_lt_iff (hα_bdd k N p m) hne).mp hα_lt
      have ht1 : 1 ≤ t := le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) ht_ge
      have hd1 : 1 ≤ d N p :=
        le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) (hd_ge N p)
      have hlip : |(|flowBirkhoffAverage T f t x| - |flowBirkhoffAverage T f (d N p) x|)| ≤
          1 / (4 * ((m : ℝ) + 1)) := by
        calc |(|flowBirkhoffAverage T f t x| - |flowBirkhoffAverage T f (d N p) x|)|
            ≤ L * |t - d N p| :=
              abs_flowBirkhoffAverage_lip_of_bdd hT_meas hf_meas hC₀ hf_bdd₀ x hd1 ht1
          _ ≤ L * δ m := by gcongr
          _ = 1 / (4 * ((m : ℝ) + 1)) := by
              dsimp only [δ]
              field_simp [hL.ne', show ((m : ℝ) + 1) ≠ 0 by positivity]
      have hfd_le : |flowBirkhoffAverage T f (d N p) x| ≤
          |flowBirkhoffAverage T f t x| + 1 / (4 * ((m : ℝ) + 1)) := by
        linarith [(abs_sub_le_iff.mp hlip).2]
      have hprod_lt : (k : ℝ) * φ t < |flowBirkhoffAverage T f t x| := by
        have hstep : 1 / (2 * ((m : ℝ) + 1)) =
            1 / (4 * ((m : ℝ) + 1)) + 1 / (4 * ((m : ℝ) + 1)) := by
          field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity]
          ring
        linarith
      exact ⟨t, ht_ge, (lt_div_iff₀ (hφ_pos t (by linarith))).mpr hprod_lt⟩
    · rintro ⟨t, ht_ge, hquot⟩
      have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
      have ht1 : 1 ≤ t := le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) ht_ge
      have hprod_lt : (k : ℝ) * φ t < |flowBirkhoffAverage T f t x| :=
        (lt_div_iff₀ (hφ_pos t ht_pos)).mp hquot
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hprod_lt)
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt (hδ_pos m)
      let p1 : ℕ := ⌊(t - ((N + 1 : ℕ) : ℝ)) * ((q : ℝ) + 1)⌋₊
      let p : ℕ × ℕ := (p1, q)
      have hdiff_nonneg : 0 ≤ t - ((N + 1 : ℕ) : ℝ) := sub_nonneg.mpr ht_ge
      have hp1_le : (p1 : ℝ) ≤ (t - ((N + 1 : ℕ) : ℝ)) * ((q : ℝ) + 1) :=
        Nat.floor_le (mul_nonneg hdiff_nonneg (by positivity))
      have hp1_gt : (t - ((N + 1 : ℕ) : ℝ)) * ((q : ℝ) + 1) - 1 < (p1 : ℝ) := by
        linarith [Nat.lt_floor_add_one ((t - ((N + 1 : ℕ) : ℝ)) * ((q : ℝ) + 1))]
      have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hd_le_t : d N p ≤ t := by
        dsimp only [d, p]
        have hdiv : (p1 : ℝ) / ((q : ℝ) + 1) ≤ t - ((N + 1 : ℕ) : ℝ) :=
          (div_le_iff₀ hq_pos).mpr hp1_le
        linarith
      have ht_sub_d_lt : t - d N p < δ m := by
        dsimp only [d, p]
        have hdiv : t - ((N + 1 : ℕ) : ℝ) - 1 / ((q : ℝ) + 1) < (p1 : ℝ) / ((q : ℝ) + 1) := by
          rw [lt_div_iff₀ hq_pos]
          have : (t - ((N + 1 : ℕ) : ℝ) - 1 / ((q : ℝ) + 1)) * ((q : ℝ) + 1) =
              (t - ((N + 1 : ℕ) : ℝ)) * ((q : ℝ) + 1) - 1 := by
            field_simp [hq_pos.ne']
          linarith
        linarith
      have ht_mem : t ∈ I N p m := ⟨ht_ge, by
        rw [abs_of_nonneg (sub_nonneg.mpr hd_le_t)]
        exact ht_sub_d_lt⟩
      have hα_le : α k N p m ≤ (k : ℝ) * φ t :=
        csInf_le (hα_bdd k N p m) ⟨t, ht_mem, rfl⟩
      have hd1 : 1 ≤ d N p :=
        le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) (hd_ge N p)
      have hlip : |(|flowBirkhoffAverage T f t x| - |flowBirkhoffAverage T f (d N p) x|)| ≤
          1 / (4 * ((m : ℝ) + 1)) := by
        calc |(|flowBirkhoffAverage T f t x| - |flowBirkhoffAverage T f (d N p) x|)|
            ≤ L * |t - d N p| :=
              abs_flowBirkhoffAverage_lip_of_bdd hT_meas hf_meas hC₀ hf_bdd₀ x hd1 ht1
          _ ≤ L * δ m := by
              gcongr
              rw [abs_of_nonneg (sub_nonneg.mpr hd_le_t)]
              exact ht_sub_d_lt.le
          _ = 1 / (4 * ((m : ℝ) + 1)) := by
              dsimp only [δ]
              field_simp [hL.ne', show ((m : ℝ) + 1) ≠ 0 by positivity]
      have hft_le : |flowBirkhoffAverage T f t x| ≤
          |flowBirkhoffAverage T f (d N p) x| + 1 / (4 * ((m : ℝ) + 1)) := by
        linarith [(abs_sub_le_iff.mp hlip).1]
      refine ⟨m, p, ?_⟩
      have h4 : (0 : ℝ) < 1 / (4 * ((m : ℝ) + 1)) := by positivity
      have hstep : 1 / ((m : ℝ) + 1) =
          1 / (2 * ((m : ℝ) + 1)) + 2 * (1 / (4 * ((m : ℝ) + 1))) := by
        field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity]
        ring
      linarith
  have heq_inter : {x : X | HasSlowBirkhoffRate T f φ x} = ⋂ (k : ℕ) (N : ℕ), S_step k N := by
    ext x
    simp only [mem_ofPred_eq, hasSlowBirkhoffRate_iff, mem_iInter, hS_step_iff, frequently_atTop]
    refine ⟨fun h k N ↦ h (k : ℝ) ((N + 1 : ℕ) : ℝ), fun h M a ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge M
    obtain ⟨N, hN⟩ := exists_nat_ge a
    obtain ⟨t, ht_ge, ht_gt⟩ := h k N
    have hN_le : a ≤ ((N + 1 : ℕ) : ℝ) := hN.trans (by exact_mod_cast Nat.le_succ N)
    exact ⟨t, hN_le.trans ht_ge, hk.trans_lt ht_gt⟩
  rw [heq_inter]
  exact MeasurableSet.iInter fun (k : ℕ) ↦ MeasurableSet.iInter fun (N : ℕ) ↦ hS_step_meas k N

/-- Forward-orbit invariance of `HasSlowBirkhoffRate`: when $t \cdot \varphi(t) \to +\infty$,
$\{x \in X \mid \mathrm{HasSlowBirkhoffRate}\; T\; f\; \varphi\; x\}$ is strictly invariant under
$T_s^{-1}$ for every $s \ge 0$. -/
theorem preimage_hasSlowBirkhoffRate_eq {X : Type*} [MeasurableSpace X]
    {T : ℝ → X → X} (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T))
    {f : X → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x : X, |f x| ≤ C)
    {φ : ℝ → ℝ} (hφ_pos : ∀ t : ℝ, 0 < t → 0 < φ t)
    (hφ_lim : Tendsto (fun t : ℝ ↦ t * φ t) atTop atTop)
    {s : ℝ} (hs : 0 ≤ s) :
    T s ⁻¹' {x : X | HasSlowBirkhoffRate T f φ x} = {x : X | HasSlowBirkhoffRate T f φ x} := by
  have hshift_iff : ∀ x : X,
      HasSlowBirkhoffRate T f φ (T s x) ↔ HasSlowBirkhoffRate T f φ x := by
    intro x
    have hcomm_bound : ∀ {t : ℝ}, 0 < t →
        |flowBirkhoffAverage T f t (T s x) - flowBirkhoffAverage T f t x| ≤ (2 * s * C) / t := by
      intro t ht
      have hint : IntervalIntegrable (fun u : ℝ ↦ f (T u x)) volume 0 (s + t) :=
        IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := C))
          (hf_meas.comp (hT_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun u ↦ by simpa only [Real.norm_eq_abs] using hf_bdd (T u x))
      have hIs_le : ∀ y : X, |flowOrbitalIntegral T f s y| ≤ s * C := fun y ↦ by
        rw [flowOrbitalIntegral_def, intervalIntegral.integral_of_le hs]
        calc |∫ u in Ioc (0 : ℝ) s, f (T u y)|
            ≤ C * Measure.real volume (Ioc (0 : ℝ) s) := by
              simpa only [Real.norm_eq_abs] using
                norm_setIntegral_le_of_norm_le_const
                  (f := fun u : ℝ ↦ f (T u y)) (C := C) (s := Ioc (0 : ℝ) s) (μ := volume)
                  measure_Ioc_lt_top
                  (fun u _ ↦ by simpa only [Real.norm_eq_abs] using hf_bdd (T u y))
          _ = s * C := by
              rw [Real.volume_real_Ioc_of_le hs, sub_zero, mul_comm]
      rw [flowBirkhoffAverage_def, flowBirkhoffAverage_def, smul_eq_mul, smul_eq_mul, ← mul_sub,
        flowOrbitalIntegral_comm_sub hadd f hs ht.le x hint, abs_mul,
        abs_of_pos (inv_pos.mpr ht)]
      calc t⁻¹ * |flowOrbitalIntegral T f s (T t x) - flowOrbitalIntegral T f s x|
          ≤ t⁻¹ * (|flowOrbitalIntegral T f s (T t x)| + |flowOrbitalIntegral T f s x|) := by
            gcongr; exact abs_sub _ _
        _ ≤ t⁻¹ * (s * C + s * C) := by gcongr <;> exact hIs_le _
        _ = (2 * s * C) / t := by ring
    have hev_diff : ∀ᶠ t : ℝ in atTop,
        |(|flowBirkhoffAverage T f t (T s x)| / φ t -
          |flowBirkhoffAverage T f t x| / φ t)| ≤ 1 := by
      have htend0 : Tendsto (fun t : ℝ ↦ (2 * s * C) / (t * φ t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hφ_lim
      have hball : ∀ᶠ t : ℝ in atTop, (2 * s * C) / (t * φ t) ∈ Metric.ball (0 : ℝ) 1 :=
        tendsto_nhds.mp htend0 (Metric.ball (0 : ℝ) 1) Metric.isOpen_ball
          (Metric.mem_ball_self zero_lt_one)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hball] with t ht hlt
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlt
      have hφt : 0 ≤ φ t := (hφ_pos t ht).le
      calc |(|flowBirkhoffAverage T f t (T s x)| / φ t - |flowBirkhoffAverage T f t x| / φ t)|
          = |(|flowBirkhoffAverage T f t (T s x)| - |flowBirkhoffAverage T f t x|)| / φ t := by
            rw [← sub_div, abs_div, abs_of_pos (hφ_pos t ht)]
        _ ≤ |flowBirkhoffAverage T f t (T s x) - flowBirkhoffAverage T f t x| / φ t :=
            div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) hφt
        _ ≤ ((2 * s * C) / t) / φ t :=
            div_le_div_of_nonneg_right (hcomm_bound ht) hφt
        _ = (2 * s * C) / (t * φ t) := by rw [div_div]
        _ ≤ |(2 * s * C) / (t * φ t)| := le_abs_self _
        _ ≤ 1 := hlt.le
    simp only [hasSlowBirkhoffRate_iff]
    refine ⟨fun h M ↦ ((h (M + 1)).and_eventually hev_diff).mono fun t ⟨hM, hdiff⟩ ↦ ?_,
      fun h M ↦ ((h (M + 1)).and_eventually hev_diff).mono fun t ⟨hM, hdiff⟩ ↦ ?_⟩
    · have hle := (abs_sub_le_iff.mp hdiff).1
      linarith
    · have hle := (abs_sub_le_iff.mp hdiff).2
      linarith
  ext x
  exact hshift_iff x

/-- **Semiflow zero-one upgrade for slow Birkhoff convergence**: if $T$ is an ergodic
semiflow with respect to $\mu$, $f$ is bounded and measurable, $\varphi(t) > 0$ satisfies
$t \cdot \varphi(t) \to +\infty$, and `HasSlowBirkhoffRate T f φ x` holds on a set $F$ of
positive $\mu$-measure, then `HasSlowBirkhoffRate T f φ x` holds $\mu$-almost everywhere. -/
theorem ae_hasSlowBirkhoffRate_of_ergodic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ℝ → X → X} (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T)) (herg : IsErgodicSemiflow T μ)
    {f : X → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x : X, |f x| ≤ C)
    {φ : ℝ → ℝ} (hφ_pos : ∀ t : ℝ, 0 < t → 0 < φ t)
    (hφ_lim : Tendsto (fun t : ℝ ↦ t * φ t) atTop atTop)
    {F : Set X} (hF_pos : 0 < μ F) (hF : ∀ x ∈ F, HasSlowBirkhoffRate T f φ x) :
    ∀ᵐ x ∂μ, HasSlowBirkhoffRate T f φ x := by
  let S : Set X := {x : X | HasSlowBirkhoffRate T f φ x}
  have hS_meas : MeasurableSet S := measurableSet_hasSlowBirkhoffRate hT_meas hf_meas hf_bdd hφ_pos
  have hS_inv : ∀ s : ℝ, 0 ≤ s → T s ⁻¹' S = S := fun _ hs ↦
    preimage_hasSlowBirkhoffRate_eq hadd hT_meas hf_meas hf_bdd hφ_pos hφ_lim hs
  rcases isErgodicSemiflow_iff.mp herg hS_meas hS_inv with hS0 | hSc0
  · exact ((hF_pos.trans_le (measure_mono fun x hx ↦ hF x hx)).ne' hS0).elim
  · exact mem_ae_iff.mpr hSc0

/-- Congruence of `HasSlowBirkhoffRate` under eventual equality of the comparison rate $\varphi$ as
$t \to +\infty$. -/
theorem hasSlowBirkhoffRate_congr {X : Type*} {T : ℝ → X → X} {f : X → ℝ}
    {φ₁ φ₂ : ℝ → ℝ} {x : X} (hφ : φ₁ =ᶠ[Filter.atTop] φ₂) :
    HasSlowBirkhoffRate T f φ₁ x ↔ HasSlowBirkhoffRate T f φ₂ x := by
  unfold HasSlowBirkhoffRate
  have hcongr :
      (fun t : ℝ ↦ ((|MeasureTheory.flowBirkhoffAverage T f t x| / φ₁ t : ℝ) : EReal)) =ᶠ[atTop]
        (fun t : ℝ ↦ ((|MeasureTheory.flowBirkhoffAverage T f t x| / φ₂ t : ℝ) : EReal)) :=
    hφ.mono fun t ht ↦ by simp only [ht]
  rw [Filter.limsup_congr hcongr]

/-- Any rate function $\varphi : \mathbb{R} \to \mathbb{R}$ that is eventually positive as
$t \to +\infty$ agrees eventually with the everywhere-positive modification
$\varphi_1(t) = \mathbf{1}_{\varphi(t) > 0}\,\varphi(t) + \mathbf{1}_{\varphi(t) \le 0}\,(1/t)$,
preserving convergence to $0$ and `HasSlowBirkhoffRate`. -/
theorem hasSlowBirkhoffRate_of_eventually_pos_eq {X : Type*} {T : ℝ → X → X} {f : X → ℝ}
    {φ : ℝ → ℝ} {x : X} (hφ_pos : ∀ᶠ t : ℝ in Filter.atTop, 0 < φ t) :
    let φ₁ : ℝ → ℝ := fun t ↦ if 0 < φ t then φ t else 1 / t
    (∀ t : ℝ, 0 < t → 0 < φ₁ t) ∧
      (Tendsto φ atTop (𝓝 0) → Tendsto φ₁ atTop (𝓝 0)) ∧
      (HasSlowBirkhoffRate T f φ₁ x ↔ HasSlowBirkhoffRate T f φ x) := by
  dsimp only
  have heq : (fun t : ℝ ↦ if 0 < φ t then φ t else 1 / t) =ᶠ[atTop] φ :=
    hφ_pos.mono fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim
  refine ⟨fun t ht ↦ ?_, fun hlim ↦ hlim.congr' heq.symm, hasSlowBirkhoffRate_congr heq⟩
  split_ifs with h
  · exact h
  · exact one_div_pos.mpr ht

end SlowRateErgodicity

section NonVacuityWitnesses

local instance instFactZeroLtOneWitness : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def unitCircleStepObservable : UnitAddCircle → ℝ :=
  fun z ↦ if (QuotientAddGroup.equivIcoMod (hp := zero_lt_one) 0 z : ℝ) < 1 / 2 then 1 else -1

private lemma abs_unitCircleStepObservable (z : UnitAddCircle) :
    |unitCircleStepObservable z| = 1 := by
  dsimp only [unitCircleStepObservable]
  split_ifs <;> norm_num

private lemma measurable_unitCircleStepObservable :
    Measurable unitCircleStepObservable := by
  have hcoord : Measurable (fun z : UnitAddCircle ↦
      (QuotientAddGroup.equivIcoMod (hp := zero_lt_one) 0 z : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable
  exact Measurable.ite (measurableSet_lt hcoord measurable_const) measurable_const measurable_const

private lemma integrable_unitCircleStepObservable :
    Integrable unitCircleStepObservable volume :=
  Integrable.of_bound measurable_unitCircleStepObservable.aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_unitCircleStepObservable])

private lemma integral_abs_unitCircleStepObservable :
    ∫ y : UnitAddCircle, |unitCircleStepObservable y| = 1 := by
  simp [abs_unitCircleStepObservable, Measure.real]

private lemma integral_unitCircleStepObservable_eq_zero :
    ∫ y : UnitAddCircle, unitCircleStepObservable y = 0 := by
  have hpre : ∫ y : UnitAddCircle, unitCircleStepObservable y =
      ∫ s in Ioc (0 : ℝ) 1, unitCircleStepObservable (s : UnitAddCircle) := by
    simpa only [zero_add] using (UnitAddCircle.integral_preimage 0 unitCircleStepObservable).symm
  have hIco : ∫ s in Ioc (0 : ℝ) 1, unitCircleStepObservable (s : UnitAddCircle) =
      ∫ s in Ico (0 : ℝ) 1, (if s < 1 / 2 then (1 : ℝ) else -1) := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_
    have hs' : s ∈ Ico (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hs
    have hmod :
        (QuotientAddGroup.equivIcoMod (hp := zero_lt_one) 0 (s : UnitAddCircle) : ℝ) = s := by
      rw [QuotientAddGroup.equivIcoMod_coe]
      exact (toIcoMod_eq_self (hp := zero_lt_one)).mpr hs'
    simp only [unitCircleStepObservable, hmod]
  have h01 : ∫ s in Ico (0 : ℝ) 1, (if s < 1 / 2 then (1 : ℝ) else -1) =
      ∫ s in (0 : ℝ)..1, (if s < 1 / 2 then (1 : ℝ) else -1) := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hmeas_step : Measurable (fun s : ℝ ↦ if s < 1 / 2 then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hint_all : IntervalIntegrable (fun s : ℝ ↦ if s < 1 / 2 then (1 : ℝ) else -1)
      volume 0 1 := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
      hmeas_step.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hhalf_mem : (1 / 2 : ℝ) ∈ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one]
    constructor <;> norm_num
  obtain ⟨hint1, hint2⟩ := (IntervalIntegrable.trans_iff hhalf_mem).mp hint_all
  have hleft : ∫ s in (0 : ℝ)..(1 / 2), (if s < 1 / 2 then (1 : ℝ) else -1) = 1 / 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Ioo (0 : ℝ) (1 / 2), (if s < 1 / 2 then (1 : ℝ) else -1) =
        ∫ _ in Ioo (0 : ℝ) (1 / 2), (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ hs ↦
        ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim
    rw [hcongr]
    simp [Measure.real]
  have hright : ∫ s in (1 / 2 : ℝ)..1, (if s < 1 / 2 then (1 : ℝ) else -1) = -(1 / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hcongr : ∫ s in Ioc (1 / 2 : ℝ) 1, (if s < 1 / 2 then (1 : ℝ) else -1) =
        ∫ _ in Ioc (1 / 2 : ℝ) 1, (-1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦
        ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt hs.1 h).elim
    rw [hcongr]
    simp [Measure.real]
    norm_num
  rw [hpre, hIco, h01, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    hleft, hright, add_neg_cancel]

private lemma flowPeriod_circleTranslationFlow_eq_one (x : UnitAddCircle) :
    flowPeriod circleTranslationFlow x = ENNReal.ofReal 1 := by
  refine flowPeriod_eq_of_isMinimalPeriod zero_lt_one
    (congr_fun circleTranslationFlow_one x) fun t ht0 ht1 heq ↦ ?_
  rw [circleTranslationFlow_apply, add_eq_left] at heq
  have hmem : t ∈ Ico (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
  exact ht0.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp heq)

/-- Non-vacuity witness for `circleTranslationFlow_birkhoffAverage_eq_zero_of_int` and
`abs_circleTranslationFlow_birkhoffAverage_le`: the centered unit-circle step function
$f(z) = \mathbf{1}_{[0, 1/2)}(z) - \mathbf{1}_{[1/2, 1)}(z)$ is integrable on `UnitAddCircle` with
zero mean, strictly positive $L^1$ norm, vanishing Birkhoff averages at all integer times, and
uniform $O(1/t)$ decay for all $t > 0$. -/
theorem circleTranslationFlow_maximum_rate_witness :
    ∃ f : UnitAddCircle → ℝ,
      Integrable f volume ∧
      (∫ y : UnitAddCircle, f y = 0) ∧
      (0 < ∫ y : UnitAddCircle, |f y|) ∧
      (∀ k : ℤ, ∀ x : UnitAddCircle,
        flowBirkhoffAverage circleTranslationFlow f (k : ℝ) x = 0) ∧
      (∀ {t : ℝ}, 0 < t → ∀ x : UnitAddCircle,
        |flowBirkhoffAverage circleTranslationFlow f t x| ≤
          (∫ y : UnitAddCircle, |f y|) / t) := by
  refine ⟨unitCircleStepObservable, integrable_unitCircleStepObservable,
    integral_unitCircleStepObservable_eq_zero, ?_, ?_, ?_⟩
  · rw [integral_abs_unitCircleStepObservable]
    exact zero_lt_one
  · intro k x
    exact circleTranslationFlow_birkhoffAverage_eq_zero_of_int
      integrable_unitCircleStepObservable integral_unitCircleStepObservable_eq_zero k x
  · intro t ht x
    exact abs_circleTranslationFlow_birkhoffAverage_le
      integrable_unitCircleStepObservable integral_unitCircleStepObservable_eq_zero ht x

/-- Non-vacuity witness for `boundedPeriod_flowBirkhoffAverage_rate` and
`boundedPeriod_flowBirkhoffAverage_rate_of_bdd`: on `(UnitAddCircle, volume, circleTranslationFlow)`
with period bound $M = 1$ and observable bound $C = 1$, every point has minimal period $1$,
the centered step observable has nonvanishing period $L^1$ norm, and all hypotheses of both
rate theorems hold simultaneously. -/
theorem boundedPeriod_flowBirkhoffAverage_rate_witness :
    ∃ (f : UnitAddCircle → ℝ) (C M : ℝ),
      0 ≤ C ∧ 0 < M ∧ M = 1 ∧
      (∀ y : UnitAddCircle, circleTranslationFlow 0 y = y) ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y : UnitAddCircle,
        circleTranslationFlow (s + t) y = circleTranslationFlow t (circleTranslationFlow s y)) ∧
      (∀ x : UnitAddCircle, flowPeriod circleTranslationFlow x = ENNReal.ofReal 1) ∧
      (∀ x : UnitAddCircle, 0 < ∫ s in (0 : ℝ)..1, |f (circleTranslationFlow s x)|) ∧
      (∀ᵐ x ∂(volume : Measure UnitAddCircle),
        LocallyIntegrableOn (fun s : ℝ ↦ f (circleTranslationFlow s x)) (Ici 0) volume) ∧
      (∀ y : UnitAddCircle, |f y| ≤ C) ∧
      (∀ᵐ x ∂(volume : Measure UnitAddCircle),
        0 < flowPeriod circleTranslationFlow x ∧
          flowPeriod circleTranslationFlow x ≤ ENNReal.ofReal M ∧
          circleTranslationFlow (flowPeriod circleTranslationFlow x).toReal x = x) := by
  refine ⟨unitCircleStepObservable, 1, 1, zero_le_one, zero_lt_one, rfl,
    circleTranslationFlow_zero, fun _ _ _ _ y ↦ circleTranslationFlow_add _ _ y,
    flowPeriod_circleTranslationFlow_eq_one, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [abs_unitCircleStepObservable]
  · refine Eventually.of_forall fun x s hs ↦ ?_
    have hs0 : 0 ≤ s := hs
    refine ⟨Icc (-1) (s + 1),
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
      (intervalIntegrable_circleTranslationFlow_comp integrable_unitCircleStepObservable x
        (-1) (s + 1))
  · intro y
    exact (abs_unitCircleStepObservable y).le
  · refine Eventually.of_forall fun x ↦ ?_
    rw [flowPeriod_circleTranslationFlow_eq_one, ENNReal.toReal_ofReal zero_le_one]
    exact ⟨ENNReal.ofReal_pos.mpr zero_lt_one, le_rfl, congr_fun circleTranslationFlow_one x⟩

end NonVacuityWitnesses

end Papers.arxiv_2601_21404
