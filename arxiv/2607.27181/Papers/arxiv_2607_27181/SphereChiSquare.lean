module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Mazzoncini, Hugo Defienne, Romain
   Alléaume, Sylvain Gigan, "Reconfigurable Optical Platform for One-way Quantum Communication
   Complexity", arXiv:2607.27181, https://arxiv.org/abs/2607.27181. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Chi-Square Upper Tail and Spherical Projection Concentration (`arXiv:2607.27181`)

This module proves the chi-square upper-tail inequality (Laurent–Massart 2000; Supplementary
Lemma 4) and Lévy's concentration bound for random subspace projections on the Euclidean unit
sphere (Supplementary Lemma 3) from Mazzoncini–Defienne–Alléaume–Gigan (`arXiv:2607.27181`),
strictly under standard Lean axioms.

## Main results

* `chi_square_upper_tail` (Supplementary Lemma 4, `supp:lemma:chi_square_tail`,
  `main.tex:1052-1059`): for `U ~ χ²(D)` (`D ≥ 0`) and `x > 0`,
  `P(U - D ≥ 2 √(Dx) + 2x) ≤ e^{-x}`.
* `hasLaw_norm_sq_starProjection_uniformSphere`: for `ν ~ uniformSphereMeasure E` and a proper
  nonzero subspace `F ≤ E`, `‖F.starProjection ν‖² ~ Beta(dim F / 2, (dim E - dim F) / 2)`.
* `levy_subspace_projection` (Supplementary Lemma 3, `supp:lemma:Levy`, `main.tex:1034-1048`):
  for `ν ~ uniformSphereMeasure E` with `N = finrank ℝ E > 2`, any subspace `F ≤ E` of dimension
  `l`, and `u > 0`, `P(|‖F.starProjection ν‖² - l / N| ≥ u / √N) ≤ 2 e^{-u² / 2}`.
-/

public section

namespace Papers.arxiv_2607_27181

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped RealInnerProductSpace

/-! ### Supplementary Lemma 4: Laurent–Massart chi-square upper-tail inequality -/

/-- Elementary logarithmic inequality `-log(1 - s) - s ≤ s² / (2 (1 - s))` for `0 ≤ s < 1`. -/
private lemma neg_log_one_sub_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    -Real.log (1 - s) - s ≤ s ^ 2 / (2 * (1 - s)) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * (1 - t)) + t + Real.log (1 - t)
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt φ (t ^ 2 / (2 * (1 - t) ^ 2)) t := by
    intro t ht
    have h1 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1ne : 1 - t ≠ 0 := h1.ne'
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      norm_num
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x)) (-2) t := by
      convert hsub.const_mul 2 using 1
      norm_num
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1
      ring
    have hq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * (1 - x)))
        ((2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2) t :=
      hnum.div hden (mul_ne_zero two_ne_zero h1ne)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t :=
      hsub.log h1ne
    have hsum : HasDerivAt φ
        ((2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2 + 1 + -1 / (1 - t)) t :=
      (hq.add (hasDerivAt_id' t)).add hlog
    convert hsum using 1
    field_simp
    ring
  have hmono : MonotoneOn φ (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have h1 : 0 < 1 - t := sub_pos.mpr hmem.2
      positivity
  have h0le : φ 0 ≤ φ s := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hs0, hs1⟩ hs0
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at h0le
  dsimp only [φ] at h0le
  linarith

/-- **Supplementary Lemma 4 (`supp:lemma:chi_square_tail`, Laurent–Massart 2000,
`main.tex:1052-1059`)**: If `U ~ χ²(D)` with `D ≥ 0`, then for every `x > 0`,
`P(U - D ≥ 2 √(D x) + 2 x) ≤ e^{-x}`. -/
theorem chi_square_upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hU : HasLaw U (chiSquaredMeasure D) P) {x : ℝ} (hx : 0 < x) :
    P.real {ω | 2 * Real.sqrt (D * x) + 2 * x ≤ U ω - D} ≤ Real.exp (-x) := by
  have hset : {ω | 2 * Real.sqrt (D * x) + 2 * x ≤ U ω - D} =
      U ⁻¹' {u | D + 2 * Real.sqrt (D * x) + 2 * x ≤ u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hmeas_set : MeasurableSet {u : ℝ | D + 2 * Real.sqrt (D * x) + 2 * x ≤ u} :=
    measurableSet_Ici
  have hlaw_real : P.real (U ⁻¹' {u | D + 2 * Real.sqrt (D * x) + 2 * x ≤ u}) =
      (chiSquaredMeasure D).real {u | D + 2 * Real.sqrt (D * x) + 2 * x ≤ u} := by
    rw [Measure.real, Measure.real, ← hU.map_eq, Measure.map_apply_of_aemeasurable hU.aemeasurable
      hmeas_set]
  rw [hlaw_real]
  have : IsProbabilityMeasure (chiSquaredMeasure D) := isProbabilityMeasure_chiSquaredMeasure hD
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · -- Case `D = 0`: `chiSquaredMeasure 0 = dirac 0` with `mgf = 1`
    have hint : Integrable (fun u : ℝ ↦ Real.exp ((1 / 2 : ℝ) * u)) (chiSquaredMeasure 0) := by
      have hmem : (1 / 2 : ℝ) ∈ integrableExpSet id (chiSquaredMeasure 0) := by
        rw [integrableExpSet_id_chiSquaredMeasure_zero]
        trivial
      simpa [integrableExpSet] using hmem
    have hmarkov := measure_ge_le_exp_mul_mgf (μ := chiSquaredMeasure 0) (X := id)
      (t := (1 / 2 : ℝ)) (0 + 2 * Real.sqrt (0 * x) + 2 * x) (by norm_num) hint
    rw [mgf_id_chiSquaredMeasure_zero, mul_one] at hmarkov
    refine hmarkov.trans_eq ?_
    congr 1
    simp only [zero_mul, Real.sqrt_zero, mul_zero, zero_add]
    ring
  · -- Case `D > 0`: optimal Chernoff parameter `t = √x / (√D + 2 √x) ∈ (0, 1/2)`
    have hsqrtD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have hsqrtx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hden_pos : 0 < Real.sqrt D + 2 * Real.sqrt x := by positivity
    let t : ℝ := Real.sqrt x / (Real.sqrt D + 2 * Real.sqrt x)
    have ht0 : 0 ≤ t := by positivity
    have h2t_lt : 2 * t < 1 := by
      dsimp only [t]
      rw [mul_div_assoc', div_lt_one hden_pos]
      linarith
    have ht_lt : t < 1 / 2 := by linarith
    have hint : Integrable (fun u : ℝ ↦ Real.exp (t * u)) (chiSquaredMeasure D) := by
      have hmem : t ∈ integrableExpSet id (chiSquaredMeasure D) := by
        rw [integrableExpSet_id_chiSquaredMeasure hD_pos]
        exact ht_lt
      simpa [integrableExpSet] using hmem
    have hmarkov := measure_ge_le_exp_mul_mgf (μ := chiSquaredMeasure D) (X := id)
      (t := t) (D + 2 * Real.sqrt (D * x) + 2 * x) ht0 hint
    have hmgf : mgf id (chiSquaredMeasure D) t = (1 - 2 * t) ^ (-(D / 2)) :=
      mgf_id_chiSquaredMeasure hD_pos.le (by simpa [one_div] using ht_lt)
    rw [hmgf] at hmarkov
    have h12t_pos : 0 < 1 - 2 * t := sub_pos.mpr h2t_lt
    rw [Real.rpow_def_of_pos h12t_pos, ← Real.exp_add] at hmarkov
    refine hmarkov.trans (Real.exp_le_exp.mpr ?_)
    have hlog := neg_log_one_sub_sub_le (s := 2 * t) (by positivity) h2t_lt
    have hlog_scaled :
        -(D / 2) * Real.log (1 - 2 * t) - D * t ≤ D * t ^ 2 / (1 - 2 * t) := by
      have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ D / 2 by positivity)
      calc
        -(D / 2) * Real.log (1 - 2 * t) - D * t = (D / 2) * (-Real.log (1 - 2 * t) - 2 * t) := by
          ring
        _ ≤ (D / 2) * ((2 * t) ^ 2 / (2 * (1 - 2 * t))) := hmul
        _ = D * t ^ 2 / (1 - 2 * t) := by
          have h12ne : 1 - 2 * t ≠ 0 := h12t_pos.ne'
          field_simp
    have h12t_eq : 1 - 2 * t = Real.sqrt D / (Real.sqrt D + 2 * Real.sqrt x) := by
      dsimp only [t]
      field_simp
      ring
    have halg : -t * (2 * Real.sqrt (D * x) + 2 * x) + D * t ^ 2 / (1 - 2 * t) = -x := by
      rw [h12t_eq, Real.sqrt_mul hD_pos.le]
      dsimp only [t]
      have hDsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
      have hxsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
      field_simp
      nlinarith [hDsq, hxsq]
    have hsplit : -t * (D + 2 * Real.sqrt (D * x) + 2 * x) + Real.log (1 - 2 * t) * -(D / 2) =
        -t * (2 * Real.sqrt (D * x) + 2 * x) + (-(D / 2) * Real.log (1 - 2 * t) - D * t) := by
      ring
    rw [hsplit]
    linarith

/-! ### Supplementary Lemma 3: Lévy's concentration bound for sphere projections -/

/-- Bernoulli Pinsker inequality: for `0 < q ≤ p < 1`,
`2 (p - q)² ≤ q log(q/p) + (1 - q) log((1 - q)/(1 - p))`. -/
private lemma bernoulli_kl_ge_two_mul_sq {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : q ≤ p) (hp1 : p < 1) :
    2 * (p - q) ^ 2 ≤ q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  let h : ℝ → ℝ := fun t ↦
    q * Real.log (q / t) + (1 - q) * Real.log ((1 - q) / (1 - t)) - 2 * (t - q) ^ 2
  have hderiv : ∀ t ∈ Ico q 1,
      HasDerivAt h ((t - q) * (1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hq0 ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hqt : q / t ≠ 0 := div_ne_zero hq0.ne' ht0.ne'
    have h1qt : (1 - q) / (1 - t) ≠ 0 := div_ne_zero h1q.ne' h1t.ne'
    have hd1 : HasDerivAt (fun x : ℝ ↦ q / x) (-q / t ^ 2) t := by
      have hdiv := (hasDerivAt_const t q).div (hasDerivAt_id' t) ht0.ne'
      convert hdiv using 1
      ring
    have hd1log : HasDerivAt (fun x : ℝ ↦ q * Real.log (q / x)) (q * ((-q / t ^ 2) / (q / t))) t :=
      (hd1.log hqt).const_mul q
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      norm_num
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - q) / (1 - x)) ((1 - q) / (1 - t) ^ 2) t := by
      have hdiv := (hasDerivAt_const t (1 - q)).div hsub h1t.ne'
      convert hdiv using 1
      ring
    have hd2log : HasDerivAt (fun x : ℝ ↦ (1 - q) * Real.log ((1 - q) / (1 - x)))
        ((1 - q) * (((1 - q) / (1 - t) ^ 2) / ((1 - q) / (1 - t)))) t :=
      (hd2.log h1qt).const_mul (1 - q)
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * (x - q) ^ 2) (4 * (t - q)) t := by
      have hsq : HasDerivAt (fun x : ℝ ↦ (x - q) ^ 2) (2 * (t - q) ^ (2 - 1) * 1) t :=
        ((hasDerivAt_id' t).sub_const q).pow 2
      convert hsq.const_mul 2 using 1
      ring
    have htot : HasDerivAt h
        (q * ((-q / t ^ 2) / (q / t)) +
          (1 - q) * (((1 - q) / (1 - t) ^ 2) / ((1 - q) / (1 - t))) - 4 * (t - q)) t :=
      (hd1log.add hd2log).sub hd3
    convert htot using 1
    field_simp
    ring
  have hmono : MonotoneOn h (Ico q 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico q 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Ico q 1 := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have ht0 : 0 < t := lt_of_lt_of_le hq0 hmem.1
      have h1t : 0 < 1 - t := sub_pos.mpr hmem.2
      have hsub : 0 ≤ t - q := sub_nonneg.mpr hmem.1
      positivity
  have hq_le : h q ≤ h p := hmono ⟨le_rfl, hq1⟩ ⟨hqp, hp1⟩ hqp
  have hhq : h q = 0 := by
    dsimp only [h]
    rw [div_self hq0.ne', div_self (sub_pos.mpr hq1).ne', Real.log_one, sub_self]
    ring
  rw [hhq] at hq_le
  dsimp only [h] at hq_le
  linarith

/-- Upper-tail concentration for `Beta(l/2, m/2)` via independent chi-square ratio and
Bernoulli Pinsker inequality. -/
private lemma betaMeasure_upper_tail_le {l m : ℕ} (hl : 0 < l) (hm : 0 < m) {u : ℝ}
    (hu : 0 < u) :
    (betaMeasure ((l : ℝ) / 2) ((m : ℝ) / 2)).real
      {x | (l : ℝ) / ((l : ℝ) + (m : ℝ)) + u / Real.sqrt ((l : ℝ) + (m : ℝ)) ≤ x} ≤
      Real.exp (-(u ^ 2) / 2) := by
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : IsProbabilityMeasure (chiSquaredMeasure l) :=
    isProbabilityMeasure_chiSquaredMeasure hl'.le
  have : IsProbabilityMeasure (chiSquaredMeasure m) :=
    isProbabilityMeasure_chiSquaredMeasure hm'.le
  set N : ℝ := (l : ℝ) + (m : ℝ)
  have hN_pos : 0 < N := by positivity
  set q : ℝ := (l : ℝ) / N
  set p : ℝ := q + u / Real.sqrt N
  have hq0 : 0 < q := div_pos hl' hN_pos
  have hq1 : q < 1 := by
    dsimp only [q, N]
    rw [div_lt_one hN_pos]
    linarith
  have hqp : q < p := by
    dsimp only [p]
    have : 0 < u / Real.sqrt N := div_pos hu (Real.sqrt_pos.mpr hN_pos)
    linarith
  by_cases hp1 : 1 ≤ p
  · -- Tail event lies outside `(0, 1)`, hence has probability `0`
    have hzero : betaMeasure ((l : ℝ) / 2) ((m : ℝ) / 2) {x | p ≤ x} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (ae_iff.mp (ae_mem_Ioo_betaMeasure ((l : ℝ) / 2) ((m : ℝ) / 2)))
      intro hmem
      have : x < 1 := hmem.2
      linarith [show p ≤ x from hx]
    rw [Measure.real, hzero, ENNReal.toReal_zero]
    positivity
  · push Not at hp1
    have hp0 : 0 < p := lt_trans hq0 hqp
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    -- Express `betaMeasure (l/2) (m/2)` as `U / (U + V)` for independent `χ²(l)` and `χ²(m)`
    let μ : Measure (ℝ × ℝ) := (chiSquaredMeasure l).prod (chiSquaredMeasure m)
    have hbeta : betaMeasure ((l : ℝ) / 2) ((m : ℝ) / 2) =
        μ.map (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) := by
      dsimp only [μ]
      rw [chiSquaredMeasure_eq_gammaMeasure hl', chiSquaredMeasure_eq_gammaMeasure hm']
      exact (map_div_add_gammaMeasure (by positivity) (by positivity) (by norm_num)).symm
    have hmap_meas : Measurable (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) := by fun_prop
    have hIci : {x : ℝ | p ≤ x} = Ici p := rfl
    rw [hbeta, Measure.real, hIci, Measure.map_apply hmap_meas measurableSet_Ici]
    -- Optimal Chernoff multiplier `t = (p - q) / (2 p (1 - p))`
    let t : ℝ := (p - q) / (2 * p * (1 - p))
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hqp) (by positivity)
    set a : ℝ := t * (1 - p)
    set b : ℝ := -(t * p)
    have ha_eq : 1 - 2 * a = q / p := by
      dsimp only [a, t]
      field_simp
      ring
    have hb_eq : 1 - 2 * b = (1 - q) / (1 - p) := by
      dsimp only [b, t]
      field_simp
      ring
    have ha_lt : a < 1 / 2 := by
      have : 0 < 1 - 2 * a := by rw [ha_eq]; positivity
      linarith
    have hb_lt : b < 1 / 2 := by
      have : 0 < 1 - 2 * b := by rw [hb_eq]; positivity
      linarith
    have hint_a : Integrable (fun u : ℝ ↦ Real.exp (a * u)) (chiSquaredMeasure l) := by
      have hmem : a ∈ integrableExpSet id (chiSquaredMeasure l) := by
        rw [integrableExpSet_id_chiSquaredMeasure hl']
        exact ha_lt
      simpa [integrableExpSet] using hmem
    have hint_b : Integrable (fun v : ℝ ↦ Real.exp (b * v)) (chiSquaredMeasure m) := by
      have hmem : b ∈ integrableExpSet id (chiSquaredMeasure m) := by
        rw [integrableExpSet_id_chiSquaredMeasure hm']
        exact hb_lt
      simpa [integrableExpSet] using hmem
    have hint_prod : Integrable (fun z : ℝ × ℝ ↦ Real.exp (a * z.1) * Real.exp (b * z.2)) μ :=
      hint_a.mul_prod hint_b
    -- Relate preimage `{z | p ≤ z.1 / (z.1 + z.2)}` to `{z | 0 ≤ a * z.1 + b * z.2}` a.e.
    have hae_nonneg : ∀ᵐ z : ℝ × ℝ ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
      have h1 : ∀ᵐ z : ℝ × ℝ ∂μ, 0 ≤ z.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_nonneg_chiSquaredMeasure l)
      have h2 : ∀ᵐ z : ℝ × ℝ ∂μ, 0 ≤ z.2 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_nonneg_chiSquaredMeasure m)
      exact h1.and h2
    have hpre_le : μ.real ((fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) ⁻¹' Ici p) ≤
        μ.real {z : ℝ × ℝ | 0 ≤ a * z.1 + b * z.2} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hae_nonneg] with z ⟨hz1, hz2⟩ hmem
      simp only [Set.mem_preimage, Set.mem_Ici] at hmem ⊢
      have hsum_pos : 0 < z.1 + z.2 := by
        by_contra hle
        have hzero : z.1 + z.2 = 0 := le_antisymm (not_lt.mp hle) (add_nonneg hz1 hz2)
        rw [hzero, div_zero] at hmem
        linarith
      have hmul : p * (z.1 + z.2) ≤ z.1 := (le_div_iff₀ hsum_pos).mp hmem
      have hlin : 0 ≤ (1 - p) * z.1 - p * z.2 := by linarith
      have : a * z.1 + b * z.2 = t * ((1 - p) * z.1 - p * z.2) := by
        dsimp only [a, b]; ring
      rw [this]
      exact mul_nonneg ht_pos.le hlin
    -- Apply Markov inequality on `{z | 0 ≤ a * z.1 + b * z.2}`
    have hmarkov : μ.real {z : ℝ × ℝ | 0 ≤ a * z.1 + b * z.2} ≤
        ∫ z, Real.exp (a * z.1) * Real.exp (b * z.2) ∂μ := by
      have h1 := measure_ge_le_exp_mul_mgf (μ := μ)
        (X := fun z : ℝ × ℝ ↦ a * z.1 + b * z.2) (t := 1) 0 zero_le_one (by
          refine hint_prod.congr (ae_of_all _ fun z ↦ ?_)
          simp only [one_mul, Real.exp_add])
      refine h1.trans_eq ?_
      simp only [mul_zero, Real.exp_zero, one_mul, mgf]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [Real.exp_add]
    have hint_eq : ∫ z, Real.exp (a * z.1) * Real.exp (b * z.2) ∂μ =
        mgf id (chiSquaredMeasure l) a * mgf id (chiSquaredMeasure m) b := by
      simpa [μ, mgf] using integral_prod_mul (μ := chiSquaredMeasure l) (ν := chiSquaredMeasure m)
        (fun u : ℝ ↦ Real.exp (a * u)) (fun v : ℝ ↦ Real.exp (b * v))
    have hmgf_val :
        mgf id (chiSquaredMeasure l) a * mgf id (chiSquaredMeasure m) b =
          Real.exp (-(N / 2) *
            (q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)))) := by
      rw [mgf_id_chiSquaredMeasure hl'.le (by simpa [one_div] using ha_lt),
        mgf_id_chiSquaredMeasure hm'.le (by simpa [one_div] using hb_lt),
        ha_eq, hb_eq, Real.rpow_def_of_pos (div_pos hq0 hp0),
        Real.rpow_def_of_pos (div_pos (sub_pos.mpr hq1) h1p), ← Real.exp_add]
      congr 1
      have hNne : N ≠ 0 := hN_pos.ne'
      have hqN : N * q = (l : ℝ) := by dsimp only [q]; field_simp
      have h1qN : N * (1 - q) = (m : ℝ) := by dsimp only [q, N]; field_simp; ring
      rw [← hqN, ← h1qN]
      ring
    have hkl := bernoulli_kl_ge_two_mul_sq hq0 hq1 hqp.le hp1
    have hbound :
        Real.exp (-(N / 2) * (q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)))) ≤
          Real.exp (-(u ^ 2) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiff : (p - q) ^ 2 = u ^ 2 / N := by
        dsimp only [p]
        rw [add_sub_cancel_left, div_pow, Real.sq_sqrt hN_pos.le]
      have hNkl : -(N / 2) * (q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))) ≤
          -(N / 2) * (2 * (p - q) ^ 2) := by
        nlinarith [hN_pos, hkl]
      have hsimp : -(N / 2) * (2 * (p - q) ^ 2) = -(u ^ 2) := by
        rw [hdiff]
        field_simp
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      linarith
    exact (hpre_le.trans hmarkov).trans (by rw [hint_eq, hmgf_val]; exact hbound)

/-- Two-sided concentration for `Beta(l/2, m/2)` around its mean `l / (l + m)`. -/
private lemma betaMeasure_abs_sub_ge_le {l m : ℕ} (hl : 0 < l) (hm : 0 < m) {u : ℝ}
    (hu : 0 < u) :
    (betaMeasure ((l : ℝ) / 2) ((m : ℝ) / 2)).real
      {x | u / Real.sqrt ((l : ℝ) + (m : ℝ)) ≤ |x - (l : ℝ) / ((l : ℝ) + (m : ℝ))|} ≤
      2 * Real.exp (-(u ^ 2) / 2) := by
  have hl' : (0 : ℝ) < (l : ℝ) / 2 := by positivity
  have hm' : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  set N : ℝ := (l : ℝ) + (m : ℝ)
  set μ := betaMeasure ((l : ℝ) / 2) ((m : ℝ) / 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasureBeta hl' hm'
  have hsub : {x : ℝ | u / Real.sqrt N ≤ |x - (l : ℝ) / N|} ⊆
      {x : ℝ | (l : ℝ) / N + u / Real.sqrt N ≤ x} ∪
        {x : ℝ | (m : ℝ) / N + u / Real.sqrt N ≤ 1 - x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    have hsum : (l : ℝ) / N + (m : ℝ) / N = 1 := by
      have hNne : N ≠ 0 := by positivity
      dsimp only [N]
      field_simp
    rcases le_abs.mp hx with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hupper : μ.real {x | (l : ℝ) / N + u / Real.sqrt N ≤ x} ≤ Real.exp (-(u ^ 2) / 2) :=
    betaMeasure_upper_tail_le hl hm hu
  have hlower : μ.real {x | (m : ℝ) / N + u / Real.sqrt N ≤ 1 - x} ≤ Real.exp (-(u ^ 2) / 2) := by
    have hrefl : μ.map (fun x : ℝ ↦ 1 - x) = betaMeasure ((m : ℝ) / 2) ((l : ℝ) / 2) :=
      betaMeasure_map_one_sub ((l : ℝ) / 2) ((m : ℝ) / 2)
    have hmeas_refl : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
    have hIci : {y : ℝ | (m : ℝ) / ((m : ℝ) + (l : ℝ)) + u / Real.sqrt ((m : ℝ) + (l : ℝ)) ≤ y} =
        Ici ((m : ℝ) / ((m : ℝ) + (l : ℝ)) + u / Real.sqrt ((m : ℝ) + (l : ℝ))) := rfl
    have hpre : μ.real {x | (m : ℝ) / N + u / Real.sqrt N ≤ 1 - x} =
        (betaMeasure ((m : ℝ) / 2) ((l : ℝ) / 2)).real
          {y | (m : ℝ) / ((m : ℝ) + (l : ℝ)) + u / Real.sqrt ((m : ℝ) + (l : ℝ)) ≤ y} := by
      rw [← hrefl, Measure.real, Measure.real, hIci,
        Measure.map_apply hmeas_refl measurableSet_Ici]
      congr 2
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, N, add_comm (m : ℝ) (l : ℝ)]
    rw [hpre]
    exact betaMeasure_upper_tail_le hm hl hu
  calc
    μ.real {x | u / Real.sqrt N ≤ |x - (l : ℝ) / N|}
      ≤ μ.real ({x | (l : ℝ) / N + u / Real.sqrt N ≤ x} ∪
          {x | (m : ℝ) / N + u / Real.sqrt N ≤ 1 - x}) := measureReal_mono hsub
    _ ≤ μ.real {x | (l : ℝ) / N + u / Real.sqrt N ≤ x} +
          μ.real {x | (m : ℝ) / N + u / Real.sqrt N ≤ 1 - x} := measureReal_union_le _ _
    _ ≤ Real.exp (-(u ^ 2) / 2) + Real.exp (-(u ^ 2) / 2) := add_le_add hupper hlower
    _ = 2 * Real.exp (-(u ^ 2) / 2) := by ring

/-- Exact law of `‖F.starProjection ν‖²` for a uniformly random unit vector `ν ∈ S(E)` and a
proper nonzero subspace `F ≤ E`: `Beta(dim F / 2, (dim E - dim F) / 2)`. -/
theorem hasLaw_norm_sq_starProjection_uniformSphere {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Ω → Metric.sphere (0 : E) 1} (hν : HasLaw ν (uniformSphereMeasure E) P)
    (F : Submodule ℝ E) (hl0 : 0 < Module.finrank ℝ F)
    (hlN : Module.finrank ℝ F < Module.finrank ℝ E) :
    HasLaw (fun ω ↦ ‖F.starProjection (ν ω : E)‖ ^ 2)
      (betaMeasure ((Module.finrank ℝ F : ℝ) / 2)
        (((Module.finrank ℝ E - Module.finrank ℝ F : ℕ) : ℝ) / 2)) P := by
  classical
  set l := Module.finrank ℝ F
  set N := Module.finrank ℝ E
  set k := N - l
  have hk_eq : Module.finrank ℝ Fᗮ = k := by
    have hadd := Submodule.finrank_add_finrank_orthogonal F
    omega
  let bF : OrthonormalBasis (Fin l) ℝ F := stdOrthonormalBasis ℝ F
  let bFc : OrthonormalBasis (Fin k) ℝ Fᗮ :=
    (stdOrthonormalBasis ℝ Fᗮ).reindex (finCongr hk_eq)
  -- Build a `LinearIsometryEquiv` `E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l ⊕ Fin k)` adapted to `F ⊕ Fᗮ`
  let fwdLin : E →ₗ[ℝ] EuclideanSpace ℝ (Fin l ⊕ Fin k) :=
    { toFun := fun x ↦ WithLp.toLp 2 (Sum.elim
        (fun i ↦ bF.repr (F.orthogonalProjectionOnto x) i)
        (fun j ↦ bFc.repr (Fᗮ.orthogonalProjectionOnto x) j))
      map_add' := fun x y ↦ by
        ext t
        cases t with
        | inl i => simp [map_add]
        | inr j => simp [map_add]
      map_smul' := fun r x ↦ by
        ext t
        cases t with
        | inl i => simp [map_smul]
        | inr j => simp [map_smul] }
  let invLin : EuclideanSpace ℝ (Fin l ⊕ Fin k) →ₗ[ℝ] E :=
    { toFun := fun v ↦
        ((bF.repr.symm (WithLp.toLp 2 fun i ↦ v (Sum.inl i)) : F) : E) +
        ((bFc.repr.symm (WithLp.toLp 2 fun j ↦ v (Sum.inr j)) : Fᗮ) : E)
      map_add' := fun v w ↦ by
        simp only [PiLp.add_apply]
        have h1 : (WithLp.toLp 2 fun i ↦ v (Sum.inl i) + w (Sum.inl i)) =
            (WithLp.toLp 2 fun i ↦ v (Sum.inl i)) + (WithLp.toLp 2 fun i ↦ w (Sum.inl i)) := by
          ext i; rfl
        have h2 : (WithLp.toLp 2 fun j ↦ v (Sum.inr j) + w (Sum.inr j)) =
            (WithLp.toLp 2 fun j ↦ v (Sum.inr j)) + (WithLp.toLp 2 fun j ↦ w (Sum.inr j)) := by
          ext j; rfl
        rw [h1, h2, map_add, map_add, Submodule.coe_add, Submodule.coe_add]
        abel
      map_smul' := fun r v ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply]
        have h1 : (WithLp.toLp 2 fun i ↦ r • v (Sum.inl i)) =
            r • (WithLp.toLp 2 fun i ↦ v (Sum.inl i)) := by ext i; rfl
        have h2 : (WithLp.toLp 2 fun j ↦ r • v (Sum.inr j)) =
            r • (WithLp.toLp 2 fun j ↦ v (Sum.inr j)) := by ext j; rfl
        rw [h1, h2, map_smul, map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
          smul_add] }
  have hleft : ∀ x : E, invLin (fwdLin x) = x := by
    intro x
    dsimp only [invLin, fwdLin, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : (WithLp.toLp 2 fun i ↦ (WithLp.toLp 2 (Sum.elim
        (fun i ↦ bF.repr (F.orthogonalProjectionOnto x) i)
        (fun j ↦ bFc.repr (Fᗮ.orthogonalProjectionOnto x) j))) (Sum.inl i)) =
        bF.repr (F.orthogonalProjectionOnto x) := by ext i; rfl
    have h2 : (WithLp.toLp 2 fun j ↦ (WithLp.toLp 2 (Sum.elim
        (fun i ↦ bF.repr (F.orthogonalProjectionOnto x) i)
        (fun j ↦ bFc.repr (Fᗮ.orthogonalProjectionOnto x) j))) (Sum.inr j)) =
        bFc.repr (Fᗮ.orthogonalProjectionOnto x) := by ext j; rfl
    rw [h1, h2, bF.repr.symm_apply_apply, bFc.repr.symm_apply_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_add_starProjection_orthogonal x
  have hright : ∀ v : EuclideanSpace ℝ (Fin l ⊕ Fin k), fwdLin (invLin v) = v := by
    intro v
    set uF : F := bF.repr.symm (WithLp.toLp 2 fun i ↦ v (Sum.inl i))
    set uFc : Fᗮ := bFc.repr.symm (WithLp.toLp 2 fun j ↦ v (Sum.inr j))
    have hpF : F.orthogonalProjectionOnto ((uF : E) + (uFc : E)) = uF := by
      rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self uF,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal uFc.2, add_zero]
    have hpFc : Fᗮ.orthogonalProjectionOnto ((uF : E) + (uFc : E)) = uFc := by
      have huF_orth : (uF : E) ∈ Fᗮᗮ := Submodule.le_orthogonal_orthogonal F uF.2
      rw [map_add, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal huF_orth,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self uFc, zero_add]
    ext t
    cases t with
    | inl i =>
      change bF.repr (F.orthogonalProjectionOnto ((uF : E) + (uFc : E))) i = v (Sum.inl i)
      rw [hpF, bF.repr.apply_symm_apply]
    | inr j =>
      change bFc.repr (Fᗮ.orthogonalProjectionOnto ((uF : E) + (uFc : E))) j = v (Sum.inr j)
      rw [hpFc, bFc.repr.apply_symm_apply]
  have hnorm_sq : ∀ x : E, ‖fwdLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hsum1 : ∑ i : Fin l, ‖fwdLin x (Sum.inl i)‖ ^ 2 = ‖F.orthogonalProjectionOnto x‖ ^ 2 := by
      rw [← bF.repr.norm_map (F.orthogonalProjectionOnto x), EuclideanSpace.norm_sq_eq]
      rfl
    have hsum2 : ∑ j : Fin k, ‖fwdLin x (Sum.inr j)‖ ^ 2 =
        ‖Fᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
      rw [← bFc.repr.norm_map (Fᗮ.orthogonalProjectionOnto x), EuclideanSpace.norm_sq_eq]
      rfl
    rw [hsum1, hsum2]
    have hdecomp : F.starProjection x + Fᗮ.starProjection x = x :=
      Submodule.starProjection_add_starProjection_orthogonal x
    have horth : ⟪F.starProjection x, Fᗮ.starProjection x⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (F.orthogonalProjectionOnto x).2
        (Fᗮ.orthogonalProjectionOnto x).2
    have hpyth := norm_add_sq_real (F.starProjection x) (Fᗮ.starProjection x)
    rw [hdecomp, horth] at hpyth
    have hn1 : ‖F.starProjection x‖ = ‖F.orthogonalProjectionOnto x‖ := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      rfl
    have hn2 : ‖Fᗮ.starProjection x‖ = ‖Fᗮ.orthogonalProjectionOnto x‖ := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      rfl
    rw [hn1, hn2] at hpyth
    linarith
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l ⊕ Fin k) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap fwdLin invLin (LinearMap.ext hright)
        (LinearMap.ext hleft)
      norm_map' := fun x ↦ by
        change ‖fwdLin x‖ = ‖x‖
        have hsq := hnorm_sq x
        nlinarith [norm_nonneg (fwdLin x), norm_nonneg x] }
  -- Push forward `uniformSphereMeasure E` along `e` and sum over `Sum.inl` coordinates
  let s : Finset (Fin l ⊕ Fin k) := Finset.univ.image Sum.inl
  have hs_card : s.card = l := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hsc_card : sᶜ.card = k := by
    rw [Finset.card_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hs_card]
    omega
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hsc_ne : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  let sphereMap :
      Metric.sphere (0 : E) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin l ⊕ Fin k)) 1 :=
    Subtype.map e (fun x hx ↦ by
      simp only [Metric.mem_sphere, dist_zero_right] at hx ⊢
      rw [e.norm_map, hx])
  have hlaw_e : HasLaw (fun ω ↦ sphereMap (ν ω))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin l ⊕ Fin k))) P := by
    have hmap : (uniformSphereMeasure E).map sphereMap =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin l ⊕ Fin k)) :=
      LinearIsometryEquiv.map_uniformSphereMeasure e
    exact (HasLaw.mk (by fun_prop) hmap).fun_comp hν
  have hlaw_sum := hlaw_e.sum_sq_uniformSphereMeasure hs_ne hsc_ne
  rw [hs_card, hsc_card] at hlaw_sum
  have hfun_eq : (fun ω ↦ ∑ t ∈ s, ((sphereMap (ν ω)).val t) ^ 2) =
      fun ω ↦ ‖F.starProjection (ν ω : E)‖ ^ 2 := by
    ext ω
    rw [Finset.sum_image (fun a _ b _ h ↦ Sum.inl_injective h)]
    have hproj_norm : ‖F.starProjection (ν ω : E)‖ ^ 2 =
        ‖bF.repr (F.orthogonalProjectionOnto (ν ω : E))‖ ^ 2 := by
      rw [bF.repr.norm_map, ← Submodule.coe_orthogonalProjectionOnto_apply]
      rfl
    rw [hproj_norm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  rwa [hfun_eq] at hlaw_sum

/-- **Supplementary Lemma 3 (`supp:lemma:Levy`, Lévy's lemma on `S^{N-1}`, `main.tex:1034-1048`)**:
Let `ν ∈ S^{N-1}` be uniformly distributed on the unit sphere of an `N`-dimensional real Euclidean
space `E` with `N > 2`, and let `F ⊆ E` be a subspace of dimension `l`. Then for every `u > 0`,
`P(|‖Proj_F ν‖² - l / N| ≥ u / √N) ≤ 2 e^{-u² / 2}`. -/
theorem levy_subspace_projection {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hN : 2 < Module.finrank ℝ E)
    {ν : Ω → Metric.sphere (0 : E) 1}
    (hν : HasLaw ν (uniformSphereMeasure E) P)
    (F : Submodule ℝ E) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u / Real.sqrt (Module.finrank ℝ E) ≤
        |‖F.starProjection (ν ω : E)‖ ^ 2 -
          (Module.finrank ℝ F : ℝ) / (Module.finrank ℝ E : ℝ)|} ≤
      2 * Real.exp (-(u ^ 2) / 2) := by
  set l := Module.finrank ℝ F
  set N := Module.finrank ℝ E
  have hle : l ≤ N := Submodule.finrank_le F
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < u / Real.sqrt N := div_pos hu (Real.sqrt_pos.mpr hN_pos)
  by_cases hl0 : l = 0
  · -- Degenerate case `F = ⊥`: projection norm is identically `0 = 0 / N`
    have hFbot : F = ⊥ := Submodule.finrank_eq_zero.mp hl0
    have hempty : {ω | u / Real.sqrt N ≤
        |‖F.starProjection (ν ω : E)‖ ^ 2 - (l : ℝ) / (N : ℝ)|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hFbot, hl0,
        Submodule.starProjection_bot, zero_apply, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), Nat.cast_zero, zero_div, sub_self, abs_zero]
      exact hu_pos
    rw [hempty, measureReal_empty]
    positivity
  · by_cases hlN : l = N
    · -- Degenerate case `F = ⊤`: projection norm is identically `‖ν‖² = 1 = N / N`
      have hFtop : F = ⊤ := Submodule.eq_top_of_finrank_eq hlN
      have hempty : {ω | u / Real.sqrt N ≤
          |‖F.starProjection (ν ω : E)‖ ^ 2 - (l : ℝ) / (N : ℝ)|} = ∅ := by
        ext ω
        have hnorm1 : ‖(ν ω : E)‖ = 1 := by
          simp
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hFtop, hlN,
          Submodule.starProjection_top, ContinuousLinearMap.id_apply, hnorm1, one_pow,
          div_self hN_pos.ne', sub_self, abs_zero]
        exact hu_pos
      rw [hempty, measureReal_empty]
      positivity
    · -- Main case `0 < l < N`: apply Beta law and two-sided Beta concentration
      have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
      have hl_lt : l < N := lt_of_le_of_ne hle hlN
      have hm_pos : 0 < N - l := Nat.sub_pos_of_lt hl_lt
      have hlaw := hasLaw_norm_sq_starProjection_uniformSphere hν F hl_pos hl_lt
      have hcast : (l : ℝ) + ((N - l : ℕ) : ℝ) = (N : ℝ) := by
        rw [Nat.cast_sub hl_lt.le]
        ring
      have hmeas_set : MeasurableSet
          {x : ℝ | u / Real.sqrt (N : ℝ) ≤ |x - (l : ℝ) / (N : ℝ)|} :=
        measurableSet_le measurable_const (by fun_prop)
      have hpre : P.real {ω | u / Real.sqrt (N : ℝ) ≤
            |‖F.starProjection (ν ω : E)‖ ^ 2 - (l : ℝ) / (N : ℝ)|} =
          (betaMeasure ((l : ℝ) / 2) (((N - l : ℕ) : ℝ) / 2)).real
            {x | u / Real.sqrt ((l : ℝ) + ((N - l : ℕ) : ℝ)) ≤
              |x - (l : ℝ) / ((l : ℝ) + ((N - l : ℕ) : ℝ))|} := by
        rw [hcast, Measure.real, Measure.real, ← hlaw.map_eq,
          Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas_set]
        rfl
      rw [hpre]
      exact betaMeasure_abs_sub_ge_le hl_pos hm_pos hu

end Papers.arxiv_2607_27181
