module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.BandLayerBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fixed-Band Anti-Concentration Profile Estimate (`prop:fixed-band`)

Step 3 (absorption of lower-order discrepancy terms, averaging over $\theta \in (1, 2)$, and
closing the contracting future-band recurrence) together with the small-$\ell$ regime of
Proposition `prop:fixed-band` (`eq:fixed-band`): for all $0 < a < 1$, $\ell > 0$,
$n \in \mathbb{N}$, and strictly positive $f$ with $\mathbb{E}[f] = 1$,
$$\mathfrak{A}_{t_a}((\ell, \ell + 1]) \le C \frac{K_a}{\sqrt{\ell}},$$
formalized in Lean with standard Lean axioms.

## Main declarations

- `fixedBandConst`, `fixedBandConst_def`, `fixedBandConst_pos`: explicit universal constant for
  `prop:fixed-band`.
- `logBandMass_fixed_band_le`: Proposition `prop:fixed-band` (`eq:fixed-band`) in terms of
  `constK a`.
- `logBandMass_fixed_band_explicit_le`, `exists_logBandMass_fixed_band_le`: expanded
  $\kappa_a^2 \sqrt{\log \kappa_a / (\kappa_a - 1)}$ and existential universal-constant forms.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Section 3.1, Proposition `prop:fixed-band`, Eq. `eq:fixed-band`, Step 3).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section FixedBandEstimate

/-- Explicit universal constant for Proposition `prop:fixed-band` (`eq:fixed-band`). -/
@[expose] def fixedBandConst : ℝ := 310000

/-- Definitional unfolding of `fixedBandConst`. -/
lemma fixedBandConst_def : fixedBandConst = 310000 := rfl

/-- Positivity of `fixedBandConst`. -/
lemma fixedBandConst_pos : 0 < fixedBandConst := by
  rw [fixedBandConst_def]; norm_num

private lemma revFiltration_le_fb (n : ℕ) (M t : ℝ) :
    revFiltration n M t ≤ (inferInstance : MeasurableSpace (CubePoissonSpace n)) :=
  revSigma_le n M t

private lemma revJumpRate_le_M_fb {n : ℕ} {a To T M t : ℝ} {f : (Fin n → Bool) → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a) (hM : kappa a ≤ M)
    (ht : t ≤ To) (hf : ∀ z, 0 < f z) (i : Fin n) (x : Fin n → Bool) :
    revJumpRate T t f i x ≤ M :=
  (revJumpRate_le ha0 ha1 hT ht hf i x).trans
    ((half_le_self (zero_lt_one.trans (one_lt_kappa ha0 ha1)).le).trans hM)

private lemma log_exp_mul_div_sqrt_antitone {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.exp 1 * y) / Real.sqrt y ≤ Real.log (Real.exp 1 * x) / Real.sqrt x := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hx_pos : 0 < x := he_pos.trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  let t : ℝ := Real.sqrt (y / x)
  have h1_div : 1 ≤ y / x := (one_le_div hx_pos).mpr hxy
  have ht1 : 1 ≤ t := by simpa only [t, Real.sqrt_one] using Real.sqrt_le_sqrt h1_div
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hy_eq : y = x * t ^ 2 := by
    dsimp only [t]
    rw [Real.sq_sqrt (div_nonneg hy_pos.le hx_pos.le)]
    field_simp [hx_pos.ne']
  have hsq_eq : Real.sqrt y = Real.sqrt x * t := by
    dsimp only [t]
    rw [← Real.sqrt_mul hx_pos.le]
    congr 1
    field_simp [hx_pos.ne']
  have hlog_eq : Real.log (Real.exp 1 * y) = Real.log (Real.exp 1 * x) + 2 * Real.log t := by
    rw [hy_eq, ← mul_assoc, Real.log_mul (mul_pos he_pos hx_pos).ne' (pow_pos ht_pos 2).ne',
      Real.log_pow, Nat.cast_ofNat]
  have hLx : 2 ≤ Real.log (Real.exp 1 * x) := by
    rw [Real.log_mul he_pos.ne' hx_pos.ne', Real.log_exp]
    have hx_log : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log he_pos hx
    linarith
  have h_log_t : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have h_num : Real.log (Real.exp 1 * y) ≤ Real.log (Real.exp 1 * x) * t := by
    have h2t : 2 * (t - 1) ≤ Real.log (Real.exp 1 * x) * (t - 1) :=
      mul_le_mul_of_nonneg_right hLx (sub_nonneg.mpr ht1)
    linarith
  rw [hsq_eq, div_le_div_iff₀ (mul_pos hsqx ht_pos) hsqx]
  calc Real.log (Real.exp 1 * y) * Real.sqrt x
      ≤ (Real.log (Real.exp 1 * x) * t) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right h_num hsqx.le
    _ = Real.log (Real.exp 1 * x) * (Real.sqrt x * t) := by ring

private lemma active_discrepancy_absorption {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : 64 * constK a ^ 2 ≤ r) :
    6000 * constK a / Real.sqrt r +
      52000 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * r) / r +
      97000 * kappa a ^ 2 * lambdaConst a ^ 2 / r ≤
      96125 * constK a / Real.sqrt r := by
  have hk1 : 1 < kappa a := one_lt_kappa ha0 ha1
  have hk0 : 0 < kappa a := zero_lt_one.trans hk1
  have hL1 : 1 ≤ lambdaConst a := one_le_lambdaConst ha0 ha1
  have hL0 : 0 < lambdaConst a := zero_lt_one.trans_le hL1
  have hLk : lambdaConst a ≤ kappa a := lambdaConst_le_kappa ha0 ha1
  have hK1 : 1 < constK a := one_lt_constK ha0 ha1
  have hK0 : 0 < constK a := zero_lt_one.trans hK1
  have hKsq : constK a ^ 2 = kappa a ^ 3 * lambdaConst a := constK_sq ha0 ha1
  have h64K : Real.exp 1 ≤ 64 * constK a ^ 2 := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hK2 : 1 ≤ constK a ^ 2 := one_le_pow₀ hK1.le
    linarith
  have hr_pos : 0 < r := (Real.exp_pos 1).trans_le (h64K.trans hr)
  have hsqr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsq64_eq : Real.sqrt (64 * constK a ^ 2) = 8 * constK a := by
    rw [show (64 : ℝ) * constK a ^ 2 = (8 * constK a) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hsq64_le : 8 * constK a ≤ Real.sqrt r := by
    rw [← hsq64_eq]; exact Real.sqrt_le_sqrt hr
  have hlog64 : Real.log (Real.exp 1 * (64 * constK a ^ 2)) ≤ 12 * kappa a := by
    have hexp_ge2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp8 : 256 ≤ Real.exp 8 := by
      have hpow : (2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ zero_le_two hexp_ge2 8
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
      linarith
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hprod_le : Real.exp 1 * (64 * constK a ^ 2) ≤ Real.exp 8 * kappa a ^ 4 := by
      calc Real.exp 1 * (64 * constK a ^ 2)
          ≤ 3 * (64 * (kappa a ^ 3 * lambdaConst a)) := by
            rw [hKsq]; exact mul_le_mul_of_nonneg_right he3 (by positivity)
        _ ≤ 192 * (kappa a ^ 3 * kappa a) := by
            nlinarith [pow_pos hk0 3]
        _ = 192 * kappa a ^ 4 := by ring
        _ ≤ Real.exp 8 * kappa a ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hlog_step : Real.log (Real.exp 1 * (64 * constK a ^ 2)) ≤
        8 + 4 * Real.log (kappa a) := by
      calc Real.log (Real.exp 1 * (64 * constK a ^ 2))
          ≤ Real.log (Real.exp 8 * kappa a ^ 4) :=
            Real.log_le_log (by positivity) hprod_le
        _ = 8 + 4 * Real.log (kappa a) := by
            rw [Real.log_mul (Real.exp_pos 8).ne' (pow_pos hk0 4).ne', Real.log_exp,
              Real.log_pow, Nat.cast_ofNat]
    have hlog_k : Real.log (kappa a) ≤ kappa a := by
      linarith [Real.log_le_sub_one_of_pos hk0]
    linarith
  have ht2 : 52000 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * r) / r ≤
      78000 * constK a / Real.sqrt r := by
    have hr_sq : r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr_pos.le).symm
    have hanti := log_exp_mul_div_sqrt_antitone h64K hr
    rw [hsq64_eq] at hanti
    have hrat : Real.log (Real.exp 1 * r) / Real.sqrt r ≤ 12 * kappa a / (8 * constK a) :=
      hanti.trans (div_le_div_of_nonneg_right hlog64 (by positivity))
    calc 52000 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * r) / r
        = (52000 * kappa a ^ 2 * lambdaConst a / Real.sqrt r) *
            (Real.log (Real.exp 1 * r) / Real.sqrt r) := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hr_pos.le]
      _ ≤ (52000 * kappa a ^ 2 * lambdaConst a / Real.sqrt r) *
            (12 * kappa a / (8 * constK a)) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = 78000 * (kappa a ^ 3 * lambdaConst a) / (constK a * Real.sqrt r) := by ring
      _ = 78000 * constK a ^ 2 / (constK a * Real.sqrt r) := by rw [hKsq]
      _ = 78000 * constK a / Real.sqrt r := by
          field_simp [hK0.ne', hsqr_pos.ne']
  have ht3 : 97000 * kappa a ^ 2 * lambdaConst a ^ 2 / r ≤
      12125 * constK a / Real.sqrt r := by
    have hinv : 1 / Real.sqrt r ≤ 1 / (8 * constK a) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hsq64_le
    have hnum : kappa a ^ 2 * lambdaConst a ^ 2 ≤ constK a ^ 2 := by
      rw [hKsq]
      calc kappa a ^ 2 * lambdaConst a ^ 2
          = (kappa a ^ 2 * lambdaConst a) * lambdaConst a := by ring
        _ ≤ (kappa a ^ 2 * lambdaConst a) * kappa a :=
            mul_le_mul_of_nonneg_left hLk (by positivity)
        _ = kappa a ^ 3 * lambdaConst a := by ring
    calc 97000 * kappa a ^ 2 * lambdaConst a ^ 2 / r
        = (97000 * kappa a ^ 2 * lambdaConst a ^ 2 / Real.sqrt r) * (1 / Real.sqrt r) := by
          rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hr_pos.le]
      _ ≤ (97000 * constK a ^ 2 / Real.sqrt r) * (1 / (8 * constK a)) :=
          mul_le_mul
            (div_le_div_of_nonneg_right
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnum (by norm_num)) hsqr_pos.le)
            hinv (by positivity) (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hsqr_pos.le)
      _ = 12125 * constK a / Real.sqrt r := by
          field_simp [hK0.ne', hsqr_pos.ne']; ring
  calc 6000 * constK a / Real.sqrt r +
        52000 * kappa a ^ 2 * lambdaConst a * Real.log (Real.exp 1 * r) / r +
        97000 * kappa a ^ 2 * lambdaConst a ^ 2 / r
      ≤ 6000 * constK a / Real.sqrt r + 78000 * constK a / Real.sqrt r +
          12125 * constK a / Real.sqrt r := add_le_add (add_le_add le_rfl ht2) ht3
    _ = 96125 * constK a / Real.sqrt r := by ring

private lemma activeBandMass_add_inactiveBandMass_eq {n : ℕ} {a T M : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = 2 - Real.log a) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (hf1 : BooleanFunction.cubeExpect f = 1)
    (θ r : ℝ) :
    activeBandMass (heatDensityMeasure T f) T M f θ 2 r r +
        inactiveBandMass (heatDensityMeasure T f) T M f θ 2 r =
      logBandMass (-Real.log a) f (Set.Ioc r (r + 1)) := by
  classical
  have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
  have hT0 : 0 ≤ T := by linarith
  have h2T : (2 : ℝ) ≤ T := by linarith
  have hMpos : 0 < M := (zero_lt_one.trans (one_lt_kappa ha0 ha1)).trans_le hM
  have hM_rate : ∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ i x, revJumpRate T t f i x ≤ M := fun t ht i x ↦
    revJumpRate_le_M_fb ha0 ha1 hT hM ht.2 hf i x
  let μ₀ := heatDensityMeasure T f
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_heatDensityMeasure (fun x ↦ (hf x).le) hf1 hT0
  let μ := cubePoissonMeasure μ₀ T M
  let E := activeEvent T M f θ r
  let B : Set (CubePoissonSpace n) :=
    {ω | revLogDensity T 2 f (reverseProcess T M f 2 ω) ∈ Set.Ioc r (r + 1)}
  have hV2_m : Measurable (reverseProcess T M f 2) :=
    (measurable_reverseProcess_revFiltration T M f 2).mono (revFiltration_le_fb n M 2) le_rfl
  have hBm : MeasurableSet B :=
    ((Measurable.of_discrete (f := revLogDensity T 2 f)).comp hV2_m) measurableSet_Ioc
  have hEm : MeasurableSet E :=
    revFiltration_le_fb n M θ _ (measurableSet_activeEvent_revFiltration T M f θ r)
  have hdisj : Disjoint (E ∩ B) (Eᶜ ∩ B) := Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.1 h1.1
  have hun : (E ∩ B) ∪ (Eᶜ ∩ B) = B := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    exact ⟨fun h ↦ h.elim And.right And.right, fun hB ↦ by
      by_cases hE : ω ∈ E <;> [exact Or.inl ⟨hE, hB⟩; exact Or.inr ⟨hE, hB⟩]⟩
  have hsum : activeBandMass μ₀ T M f θ 2 r r + inactiveBandMass μ₀ T M f θ 2 r = μ.real B := by
    rw [activeBandMass_def, inactiveBandMass_def,
      ← measureReal_union (μ := μ) hdisj (hEm.compl.inter hBm)
        (measure_ne_top μ _) (measure_ne_top μ _),
      hun]
  let S : Set (Fin n → Bool) := {x | revLogDensity T 2 f x ∈ Set.Ioc r (r + 1)}
  let ψ : (Fin n → Bool) → ℝ := fun x ↦ if x ∈ S then 1 else 0
  have hL : μ.real B = ∫ ω, ψ (reverseProcess T M f 2 ω) ∂μ := by
    rw [show μ.real B = ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
      rw [integral_indicator_const (1 : ℝ) hBm, smul_eq_mul, mul_one]]
    congr 1; ext ω; dsimp only [ψ]
    by_cases hω : ω ∈ B
    · have hxS : reverseProcess T M f 2 ω ∈ S := hω
      rw [Set.indicator_of_mem hω]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hxS h).symm
    · have hxS : reverseProcess T M f 2 ω ∉ S := hω
      rw [Set.indicator_of_notMem hω]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hxS).symm
  have hTsub : T - 2 = -Real.log a := by linarith
  rw [hsum, hL, law_reverseProcess_eq_heatDensityMeasure (by norm_num) h2T hMpos hf hf1 hM_rate ψ,
    hTsub, logBandMass_apply]
  congr 1; ext x
  have hiff : x ∈ S ↔ Real.log (heatFlow (-Real.log a) f x) ∈ Set.Ioc r (r + 1) := by
    simp only [S, revLogDensity_def, hTsub]; rfl
  dsimp only [ψ]
  by_cases hx : x ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), one_mul,
      ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hx) h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul,
      ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hx)]

private lemma activeBandMass_le_logBandMass {n : ℕ} {a T M : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = 2 - Real.log a) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (hf1 : BooleanFunction.cubeExpect f = 1)
    (θ ℓ r : ℝ) :
    activeBandMass (heatDensityMeasure T f) T M f θ 2 ℓ r ≤
      logBandMass (-Real.log a) f (Set.Ioc r (r + 1)) := by
  classical
  have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
  have hT0 : 0 ≤ T := by linarith
  have h2T : (2 : ℝ) ≤ T := by linarith
  have hMpos : 0 < M := (zero_lt_one.trans (one_lt_kappa ha0 ha1)).trans_le hM
  have hM_rate : ∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ i x, revJumpRate T t f i x ≤ M := fun t ht i x ↦
    revJumpRate_le_M_fb ha0 ha1 hT hM ht.2 hf i x
  let μ₀ := heatDensityMeasure T f
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_heatDensityMeasure (fun x ↦ (hf x).le) hf1 hT0
  let μ := cubePoissonMeasure μ₀ T M
  let B : Set (CubePoissonSpace n) :=
    {ω | revLogDensity T 2 f (reverseProcess T M f 2 ω) ∈ Set.Ioc r (r + 1)}
  have hV2_m : Measurable (reverseProcess T M f 2) :=
    (measurable_reverseProcess_revFiltration T M f 2).mono (revFiltration_le_fb n M 2) le_rfl
  have hBm : MeasurableSet B :=
    ((Measurable.of_discrete (f := revLogDensity T 2 f)).comp hV2_m) measurableSet_Ioc
  have hmono : activeBandMass μ₀ T M f θ 2 ℓ r ≤ μ.real B := by
    rw [activeBandMass_def]
    exact measureReal_mono Set.inter_subset_right
  let S : Set (Fin n → Bool) := {x | revLogDensity T 2 f x ∈ Set.Ioc r (r + 1)}
  let ψ : (Fin n → Bool) → ℝ := fun x ↦ if x ∈ S then 1 else 0
  have hL : μ.real B = ∫ ω, ψ (reverseProcess T M f 2 ω) ∂μ := by
    rw [show μ.real B = ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
      rw [integral_indicator_const (1 : ℝ) hBm, smul_eq_mul, mul_one]]
    congr 1; ext ω; dsimp only [ψ]
    by_cases hω : ω ∈ B
    · have hxS : reverseProcess T M f 2 ω ∈ S := hω
      rw [Set.indicator_of_mem hω]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hxS h).symm
    · have hxS : reverseProcess T M f 2 ω ∉ S := hω
      rw [Set.indicator_of_notMem hω]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hxS).symm
  refine hmono.trans ?_
  have hTsub : T - 2 = -Real.log a := by linarith
  rw [hL, law_reverseProcess_eq_heatDensityMeasure (by norm_num) h2T hMpos hf hf1 hM_rate ψ,
    hTsub, logBandMass_apply]
  refine le_of_eq (congr_arg BooleanFunction.cubeExpect (funext fun x ↦ ?_))
  have hiff : x ∈ S ↔ Real.log (heatFlow (-Real.log a) f x) ∈ Set.Ioc r (r + 1) := by
    simp only [S, revLogDensity_def, hTsub]; rfl
  dsimp only [ψ]
  by_cases hx : x ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), one_mul,
      ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hx) h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul,
      ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hx)]

/-- **Proposition `prop:fixed-band` (`eq:fixed-band`)**: for every $0 < a < 1$, $\ell > 0$,
$n \in \mathbb{N}$, and strictly positive $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to (0, \infty)$
with $\mathbb{E}[f] = 1$,
$\mathfrak{A}_{t_a}((\ell, \ell + 1]) \le \mathrm{fixedBandConst} \cdot K_a / \sqrt{\ell}$. -/
theorem logBandMass_fixed_band_le {n : ℕ} {a ℓ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hℓ : 0 < ℓ)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (hf1 : BooleanFunction.cubeExpect f = 1) :
    logBandMass (-Real.log a) f (Set.Ioc ℓ (ℓ + 1)) ≤
      fixedBandConst * constK a / Real.sqrt ℓ := by
  have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
  have hta_pos : 0 < -Real.log a := neg_pos.mpr hlog_neg
  have hK1 : 1 < constK a := one_lt_constK ha0 ha1
  have hK0 : 0 < constK a := zero_lt_one.trans hK1
  by_cases hsmall : ℓ < 64 * constK a ^ 2
  · have hmass1 : logBandMass (-Real.log a) f (Set.Ioc ℓ (ℓ + 1)) ≤ 1 :=
      logBandMass_le_one (fun z ↦ (hf z).le) hf1 hta_pos.le _
    have hsqrt_lt : Real.sqrt ℓ < 8 * constK a := by
      calc Real.sqrt ℓ < Real.sqrt (64 * constK a ^ 2) := Real.sqrt_lt_sqrt hℓ.le hsmall
        _ = 8 * constK a := by
            rw [show (64 : ℝ) * constK a ^ 2 = (8 * constK a) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
    have h1_le : 1 ≤ 8 * constK a / Real.sqrt ℓ :=
      (one_le_div hsqrt_pos).mpr hsqrt_lt.le
    have h8_le : 8 * constK a / Real.sqrt ℓ ≤ fixedBandConst * constK a / Real.sqrt ℓ := by
      rw [fixedBandConst_def]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hK0.le)
        hsqrt_pos.le
    exact hmass1.trans (h1_le.trans h8_le)
  · have hlarge : 64 * constK a ^ 2 ≤ ℓ := not_lt.mp hsmall
    let T : ℝ := 2 - Real.log a
    let M : ℝ := kappa a
    let μ₀ := heatDensityMeasure T f
    have hT : T = 2 - Real.log a := rfl
    have hM : kappa a ≤ M := le_rfl
    have hT0 : 0 ≤ T := by linarith
    have hprob₀ : IsProbabilityMeasure μ₀ :=
      isProbabilityMeasure_heatDensityMeasure (fun z ↦ (hf z).le) hf1 hT0
    have hexp_ge2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp4_ge : 16 ≤ Real.exp 4 := by
      have hpow : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ zero_le_two hexp_ge2 4
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
      linarith
    have hc0_pos : 0 < Real.exp (-4) := Real.exp_pos (-4)
    have hc0_le : Real.exp (-4) ≤ 1 / 16 := by
      rw [Real.exp_neg, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hexp4_ge
    have hc0_lt1 : Real.exp (-4) < 1 := hc0_le.trans_lt (by norm_num)
    have h1c0_ge : 15 / 16 ≤ 1 - Real.exp (-4) := by linarith
    have h1c0_pos : 0 < 1 - Real.exp (-4) := sub_pos.mpr hc0_lt1
    have h2div_le : 2 / (1 - Real.exp (-4)) ≤ 3 := by
      rw [div_le_iff₀ h1c0_pos]; linarith
    let ρ : ℝ := Real.exp (-4) / (1 - Real.exp (-4))
    have hρ0 : 0 ≤ ρ := div_nonneg hc0_pos.le h1c0_pos.le
    have hρ_le : ρ ≤ 1 / 15 := by
      dsimp only [ρ]
      rw [div_le_iff₀ h1c0_pos]; linarith
    have hesub1_ge : 1 ≤ Real.exp 1 - 1 := by linarith
    have hesub_inv_le : (Real.exp 1 - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hesub1_ge
    have hesub_inv_pos : 0 < (Real.exp 1 - 1)⁻¹ := inv_pos.mpr (by linarith)
    have hρ_prod_le : ρ * (Real.exp 1 - 1)⁻¹ ≤ 1 / 15 := by
      calc ρ * (Real.exp 1 - 1)⁻¹ ≤ (1 / 15) * 1 :=
            mul_le_mul hρ_le hesub_inv_le hesub_inv_pos.le (by norm_num)
        _ = 1 / 15 := mul_one _
    have hρ_lt : ρ * (Real.exp 1 - 1)⁻¹ < 1 := hρ_prod_le.trans_lt (by norm_num)
    let A : ℝ → ℝ := fun r ↦ logBandMass (-Real.log a) f (Set.Ioc r (r + 1))
    have hA_nonneg : ∀ r, 0 ≤ A r := fun r ↦
      logBandMass_nonneg (fun z ↦ (hf z).le) hta_pos.le _
    have hA_le_one : ∀ r, A r ≤ 1 := fun r ↦
      logBandMass_le_one (fun z ↦ (hf z).le) hf1 hta_pos.le _
    have hA_supp : ∃ M_s : ℝ, ∀ r ≥ M_s, A r = 0 := by
      refine ⟨(n : ℝ) * Real.log 2 + 1, fun r hr ↦ ?_⟩
      classical
      dsimp only [A]
      rw [logBandMass_apply]
      have hfun : (fun x ↦ if Real.log (heatFlow (-Real.log a) f x) ∈ Set.Ioc r (r + 1) then
          heatFlow (-Real.log a) f x else 0) = fun _ ↦ 0 := funext fun x ↦ by
        have hbd : Real.log (heatFlow (-Real.log a) f x) ≤ (n : ℝ) * Real.log 2 := by
          simpa only [revLogDensity_def, sub_zero] using
            revLogDensity_le_mul_log_two (T := -Real.log a) (t := 0) hf hf1 hta_pos.le x
        have hnot : Real.log (heatFlow (-Real.log a) f x) ∉ Set.Ioc r (r + 1) := fun hm ↦
          by linarith [hm.1]
        simp [hnot]
      rw [hfun, BooleanFunction.cubeExpect_const]
    have hgeom_sum : Summable (fun j : ℕ ↦ Real.exp (-((j : ℝ) + 1))) := by
      have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      have heq : (fun j : ℕ ↦ Real.exp (-((j : ℝ) + 1))) =
          fun j ↦ (Real.exp 1)⁻¹ * ((Real.exp 1)⁻¹) ^ j := by
        ext j
        rw [neg_add, Real.exp_add, Real.exp_neg, ← mul_one (j : ℝ), Real.exp_nat_mul,
          Real.exp_neg, ← inv_pow, mul_comm]
      rw [heq]
      exact (summable_geometric_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
        (inv_lt_one_of_one_lt₀ hexp_gt)).mul_left _
    have hrec : ∀ r ≥ 64 * constK a ^ 2, A r ≤ 288675 * constK a / Real.sqrt r +
        ρ * ∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) * A (r + (j : ℝ) + 1) := by
      intro r hr
      have hr64 : 64 ≤ r := by
        have h1 : 1 ≤ constK a ^ 2 := one_le_pow₀ hK1.le
        linarith
      have hr_pos : 0 < r := by linarith
      have hsqr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      let Ttail : ℝ := ∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) * A (r + (j : ℝ) + 1)
      have hpw : ∀ θ ∈ Set.Ioo (1 : ℝ) 2,
          A r ≤ inactiveBandMassBound T f r θ +
            (2 / (1 - Real.exp (-4))) * activeDiscrepancyLayerBound a T f r θ +
            ρ * Ttail := by
        intro θ hθ
        have hθ0 : 0 ≤ θ := by linarith [hθ.1]
        have hθ2 : θ ≤ 2 := hθ.2.le
        have hbc := bandContraction_le μ₀ ha0 ha1 hT hθ0 hθ2 hM hf r
        have h_tsum_le :
            (∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) *
              activeBandMass μ₀ T M f θ 2 r (r + (j : ℝ) + 1)) ≤ Ttail := by
          have hsum_act : Summable (fun j : ℕ ↦
              Real.exp (-((j : ℝ) + 1)) * activeBandMass μ₀ T M f θ 2 r (r + (j : ℝ) + 1)) :=
            Summable.of_nonneg_of_le
              (fun j ↦ mul_nonneg (Real.exp_pos _).le (activeBandMass_nonneg _ _ _ _ _ _ _ _))
              (fun j ↦ mul_le_of_le_one_right (Real.exp_pos _).le
                (activeBandMass_le_one _ _ _ _ _ _ _ _))
              hgeom_sum
          have hsum_A : Summable (fun j : ℕ ↦
              Real.exp (-((j : ℝ) + 1)) * A (r + (j : ℝ) + 1)) :=
            Summable.of_nonneg_of_le
              (fun j ↦ mul_nonneg (Real.exp_pos _).le (hA_nonneg _))
              (fun j ↦ mul_le_of_le_one_right (Real.exp_pos _).le (hA_le_one _))
              hgeom_sum
          exact hsum_act.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left
            (activeBandMass_le_logBandMass ha0 ha1 hT hM hf hf1 θ r (r + (j : ℝ) + 1))
            (Real.exp_pos _).le) hsum_A
        have hact_le : activeBandMass μ₀ T M f θ 2 r r ≤
            ρ * Ttail + (2 / (1 - Real.exp (-4))) *
              localTVDiscrepancy μ₀ T M f θ 2 r (activeEvent T M f θ r) := by
          have h1 : (1 - Real.exp (-4)) * activeBandMass μ₀ T M f θ 2 r r ≤
              Real.exp (-4) * Ttail +
                2 * localTVDiscrepancy μ₀ T M f θ 2 r (activeEvent T M f θ r) :=
            hbc.trans (add_le_add (mul_le_mul_of_nonneg_left h_tsum_le hc0_pos.le) le_rfl)
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1c0_pos]
          linarith
        have hsplit := activeBandMass_add_inactiveBandMass_eq ha0 ha1 hT hM hf hf1 θ r
        have hinact := inactiveBandMass_le_layerBound ha0 ha1 hT hM hθ.1 hθ.2 hf hf1 r
        have hdisc :=
          localTVDiscrepancy_activeEvent_le_layerBound ha0 ha1 hT hM hθ.1 hθ.2 hf hf1 hr64
        calc A r = activeBandMass μ₀ T M f θ 2 r r + inactiveBandMass μ₀ T M f θ 2 r :=
              hsplit.symm
          _ ≤ (ρ * Ttail + (2 / (1 - Real.exp (-4))) *
                localTVDiscrepancy μ₀ T M f θ 2 r (activeEvent T M f θ r)) +
                inactiveBandMassBound T f r θ := add_le_add hact_le hinact
          _ ≤ (ρ * Ttail + (2 / (1 - Real.exp (-4))) *
                activeDiscrepancyLayerBound a T f r θ) +
                inactiveBandMassBound T f r θ :=
              add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdisc (by positivity)))
                le_rfl
          _ = inactiveBandMassBound T f r θ +
                (2 / (1 - Real.exp (-4))) * activeDiscrepancyLayerBound a T f r θ +
                ρ * Ttail := by ring
      have h_int1 : IntegrableOn (inactiveBandMassBound T f r) (Set.Ioo (1 : ℝ) 2) volume :=
        integrableOn_inactiveBandMassBound ha0 ha1 hT (fun z ↦ (hf z).le) hf1 r
      have h_int2 : IntegrableOn (fun θ ↦ (2 / (1 - Real.exp (-4))) *
          activeDiscrepancyLayerBound a T f r θ) (Set.Ioo (1 : ℝ) 2) volume :=
        (integrableOn_activeDiscrepancyLayerBound ha0 ha1 hT (fun z ↦ (hf z).le) hf1 r).const_mul _
      have h_int3 : IntegrableOn (fun _ : ℝ ↦ ρ * Ttail) (Set.Ioo (1 : ℝ) 2) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have h_intA : IntegrableOn (fun _ : ℝ ↦ A r) (Set.Ioo (1 : ℝ) 2) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hvol1 : volume.real (Set.Ioo (1 : ℝ) 2) = 1 := by
        rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      have h_avg : A r ≤
          (∫ θ in Set.Ioo (1 : ℝ) 2, inactiveBandMassBound T f r θ) +
          (2 / (1 - Real.exp (-4))) *
            (∫ θ in Set.Ioo (1 : ℝ) 2, activeDiscrepancyLayerBound a T f r θ) +
          ρ * Ttail := by
        have h_int12 : IntegrableOn (fun θ ↦ inactiveBandMassBound T f r θ +
            (2 / (1 - Real.exp (-4))) * activeDiscrepancyLayerBound a T f r θ)
            (Set.Ioo (1 : ℝ) 2) volume := h_int1.add h_int2
        have h_int123 : IntegrableOn (fun θ ↦ inactiveBandMassBound T f r θ +
            (2 / (1 - Real.exp (-4))) * activeDiscrepancyLayerBound a T f r θ + ρ * Ttail)
            (Set.Ioo (1 : ℝ) 2) volume := h_int12.add h_int3
        have hmono := setIntegral_mono_on h_intA h_int123 measurableSet_Ioo hpw
        rw [setIntegral_const, smul_eq_mul, hvol1, one_mul,
          integral_add h_int12 h_int3,
          integral_add h_int1 h_int2, integral_const_mul,
          setIntegral_const, smul_eq_mul, hvol1, one_mul] at hmono
        exact hmono
      have h_inact_int : (∫ θ in Set.Ioo (1 : ℝ) 2, inactiveBandMassBound T f r θ) ≤
          300 * constK a / Real.sqrt r := by
        have h1 := inactiveBandMassBound_integral_le ha0 ha1 hT (fun z ↦ (hf z).le) hf1 hr64
        have hsq8 : 8 ≤ Real.sqrt r := by
          calc (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ = Real.sqrt 64 := by norm_num
            _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hr64
        have hinv : 1 / Real.sqrt r ≤ 1 / 8 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hsq8
        have h300 : 2400 / r ≤ 300 / Real.sqrt r := by
          calc 2400 / r = (2400 / Real.sqrt r) * (1 / Real.sqrt r) := by
                rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hr_pos.le]
            _ ≤ (2400 / Real.sqrt r) * (1 / 8) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 300 / Real.sqrt r := by ring
        have h300K : 300 / Real.sqrt r ≤ 300 * constK a / Real.sqrt r :=
          div_le_div_of_nonneg_right (by linarith [hK1]) hsqr_pos.le
        exact h1.trans (h300.trans h300K)
      have h_disc_int : (∫ θ in Set.Ioo (1 : ℝ) 2, activeDiscrepancyLayerBound a T f r θ) ≤
          96125 * constK a / Real.sqrt r :=
        (activeDiscrepancyLayerBound_integral_le ha0 ha1 hT (fun z ↦ (hf z).le) hf1 hr64).trans
          (active_discrepancy_absorption ha0 ha1 hr)
      have h_disc_mul : (2 / (1 - Real.exp (-4))) *
          (∫ θ in Set.Ioo (1 : ℝ) 2, activeDiscrepancyLayerBound a T f r θ) ≤
          3 * (96125 * constK a / Real.sqrt r) := by
        have h0_disc : 0 ≤ 96125 * constK a / Real.sqrt r := by positivity
        calc (2 / (1 - Real.exp (-4))) *
              (∫ θ in Set.Ioo (1 : ℝ) 2, activeDiscrepancyLayerBound a T f r θ)
            ≤ (2 / (1 - Real.exp (-4))) * (96125 * constK a / Real.sqrt r) :=
              mul_le_mul_of_nonneg_left h_disc_int (by positivity)
          _ ≤ 3 * (96125 * constK a / Real.sqrt r) :=
              mul_le_mul_of_nonneg_right h2div_le h0_disc
      calc A r ≤ (∫ θ in Set.Ioo (1 : ℝ) 2, inactiveBandMassBound T f r θ) +
            (2 / (1 - Real.exp (-4))) *
              (∫ θ in Set.Ioo (1 : ℝ) 2, activeDiscrepancyLayerBound a T f r θ) +
            ρ * Ttail := h_avg
        _ ≤ 300 * constK a / Real.sqrt r + 3 * (96125 * constK a / Real.sqrt r) +
              ρ * Ttail := add_le_add (add_le_add h_inact_int h_disc_mul) le_rfl
        _ = 288675 * constK a / Real.sqrt r + ρ * Ttail := by ring
    have hclosed := bandRecurrence_closure hA_nonneg hA_supp
      (by positivity : 0 < 64 * constK a ^ 2) (by norm_num : (0 : ℝ) ≤ 288675) hK0.le
      hρ0 hρ_lt hrec ℓ hlarge
    have h1q_ge : 14 / 15 ≤ 1 - ρ * (Real.exp 1 - 1)⁻¹ := by linarith
    have h1q_pos : 0 < 1 - ρ * (Real.exp 1 - 1)⁻¹ := sub_pos.mpr hρ_lt
    have hC_le : 288675 / (1 - ρ * (Real.exp 1 - 1)⁻¹) ≤ fixedBandConst := by
      rw [fixedBandConst_def, div_le_iff₀ h1q_pos]
      linarith
    have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
    exact hclosed.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_le hK0.le) hsqrt_pos.le)

/-- Explicit-form Proposition `prop:fixed-band` (`eq:fixed-band`) in terms of
$\kappa_a^2 \sqrt{\log \kappa_a / (\kappa_a - 1)}$. -/
theorem logBandMass_fixed_band_explicit_le {n : ℕ} {a ℓ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hℓ : 0 < ℓ) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hf1 : BooleanFunction.cubeExpect f = 1) :
    logBandMass (-Real.log a) f (Set.Ioc ℓ (ℓ + 1)) ≤
      fixedBandConst *
        (kappa a ^ 2 * Real.sqrt (Real.log (kappa a) / (kappa a - 1))) / Real.sqrt ℓ := by
  simpa only [constK_eq ha0 ha1] using logBandMass_fixed_band_le ha0 ha1 hℓ hf hf1

/-- Existential universal-constant form of Proposition `prop:fixed-band` (`eq:fixed-band`). -/
theorem exists_logBandMass_fixed_band_le :
    ∃ C > 0, ∀ {n : ℕ} {a ℓ : ℝ}, 0 < a → a < 1 → 0 < ℓ →
      ∀ {f : (Fin n → Bool) → ℝ}, (∀ z, 0 < f z) → BooleanFunction.cubeExpect f = 1 →
        logBandMass (-Real.log a) f (Set.Ioc ℓ (ℓ + 1)) ≤
          C * (kappa a ^ 2 * Real.sqrt (Real.log (kappa a) / (kappa a - 1))) / Real.sqrt ℓ :=
  ⟨fixedBandConst, fixedBandConst_pos, fun {_ _ _} ha0 ha1 hℓ {_} hf hf1 ↦
    logBandMass_fixed_band_explicit_le ha0 ha1 hℓ hf hf1⟩

end FixedBandEstimate

end Papers.arxiv_2608_15515
