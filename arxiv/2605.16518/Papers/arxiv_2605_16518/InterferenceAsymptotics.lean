module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Cañas, Daniel A. Bonilla, J.
   Bernal, A. Martín-Ruiz, "Exact classical emergence from high-energy quantum superpositions",
   arXiv:2605.16518 (v1), https://arxiv.org/abs/2605.16518, DOI:
   https://doi.org/10.1016/j.physleta.2026.131810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16518.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Off-Diagonal Interference Asymptotics (`arxiv-2605.16518`)

Formalizes Section 3 (off-diagonal interference terms, Eq. 466–535) of
Cañas–Bonilla–Bernal–Martín-Ruiz (`arXiv:2605.16518v1`) under standard Lean axioms, including:

* Product-to-sum cosine decomposition, zero integral for `alpha ≥ 1`, unit integral for `alpha = 0`,
  and exact Fourier transform `iswOffDiagFourierTrue` together with the factor `-1 / (2 π ℏ)`
  discrepancy of `iswOffDiagFourierPaper` (Eq. 477).
* Real-valuedness (`iswOffDiagAsymp_im_eq_zero`) and explicit real representation
  `iswOffDiagAsymp_eq_real` of `iswOffDiagAsymp` (Eq. 501–504), plus its `n → ∞` limits inside
  `(0, L)` and outside `[0, L]`.
* Explicit disproofs for Eq. (511): the claimed limit `iswOffDiagAsympLimitPaper` is twice the
  true local-average limit `iswOffDiagAsympLimitTrue`, and `|ρ_α^qm|` exceeds
  `|iswOffDiagAsympLimitPaper|` at `n = 1, alpha = 1, x = 2L/3` and for all even `n = 2m ≥ 2`.
* Exact relative energy spacing formula and `n → ∞` limit (Eq. 531).
-/

public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2605_16518

/-! ### Off-Diagonal Interference Density and Energy Spacing -/

/-- Outside `(0, L)`, the off-diagonal interference density `iswOffDiagQPD` vanishes. -/
lemma iswOffDiagQPD_of_not_mem_Ioo {L : ℝ} (n alpha : ℕ) {x : ℝ} (hx : x ≤ 0 ∨ L ≤ x) :
    iswOffDiagQPD L n alpha x = 0 := by
  rw [iswOffDiagQPD_def, iswEigenfn_of_not_mem_Ioo hx, zero_mul]

/-- Product-to-sum cosine decomposition of `iswOffDiagQPD` on `(0, L)`. -/
lemma iswOffDiagQPD_eq_cos_sub_cos {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) (n alpha : ℕ) :
    iswOffDiagQPD L n alpha x =
      (1 / L) *
        (Real.cos (Real.pi * (alpha : ℝ) * x / L) -
          Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * x / L)) := by
  have hL : 0 < L := hx0.trans hxL
  rw [iswOffDiagQPD_def, iswEigenfn_of_mem_Ioo hx0 hxL, iswEigenfn_of_mem_Ioo hx0 hxL]
  have hsqrt : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
    Real.mul_self_sqrt (by positivity)
  have hcos :=
    Real.cos_sub ((n : ℝ) * Real.pi * x / L) (((n + alpha : ℕ) : ℝ) * Real.pi * x / L)
  have hcos' :=
    Real.cos_add ((n : ℝ) * Real.pi * x / L) (((n + alpha : ℕ) : ℝ) * Real.pi * x / L)
  have hdiff :
      ((n : ℝ) * Real.pi * x / L) - (((n + alpha : ℕ) : ℝ) * Real.pi * x / L) =
        -(Real.pi * (alpha : ℝ) * x / L) := by
    push_cast; ring
  have hsum :
      ((n : ℝ) * Real.pi * x / L) + (((n + alpha : ℕ) : ℝ) * Real.pi * x / L) =
        Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * x / L := by
    push_cast; ring
  rw [hdiff, Real.cos_neg] at hcos
  rw [hsum] at hcos'
  have hsin :
      2 * (Real.sin ((n : ℝ) * Real.pi * x / L) *
          Real.sin (((n + alpha : ℕ) : ℝ) * Real.pi * x / L)) =
        Real.cos (Real.pi * (alpha : ℝ) * x / L) -
          Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * x / L) := by
    linarith
  calc
    Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L) *
        (Real.sqrt (2 / L) * Real.sin (((n + alpha : ℕ) : ℝ) * Real.pi * x / L))
      = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (Real.sin ((n : ℝ) * Real.pi * x / L) *
            Real.sin (((n + alpha : ℕ) : ℝ) * Real.pi * x / L)) := by ring
    _ = (1 / L) *
          (2 * (Real.sin ((n : ℝ) * Real.pi * x / L) *
            Real.sin (((n + alpha : ℕ) : ℝ) * Real.pi * x / L))) := by
        rw [hsqrt]; ring
    _ = (1 / L) *
          (Real.cos (Real.pi * (alpha : ℝ) * x / L) -
            Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * x / L)) := by rw [hsin]

/-- Setting `alpha = 0` recovers the diagonal quantum probability density `iswDiagonalQPD`. -/
lemma iswOffDiagQPD_zero_eq_iswDiagonalQPD (L : ℝ) (n : ℕ) (x : ℝ) :
    iswOffDiagQPD L n 0 x = iswDiagonalQPD L n x := by
  rw [iswOffDiagQPD_def, iswDiagonalQPD_def, add_zero, sq]

private lemma integral_cos_nat_mul_pi_div_zero_eq {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..L, Real.cos (Real.pi * (k : ℝ) * x / L) = 0 := by
  let c : ℝ := Real.pi * (k : ℝ) / L
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : c ≠ 0 := by positivity
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (Real.pi * (k : ℝ) * x / L)) volume 0 L :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 L
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (Real.pi * (k : ℝ) * x / L)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 := ((Real.hasDerivAt_sin (c * x)).comp x h1).div_const c
    refine h2.congr_deriv ?_
    have hcx : c * x = Real.pi * (k : ℝ) * x / L := by dsimp [c]; ring
    rw [hcx]
    field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hcL : c * L = (k : ℝ) * Real.pi := by dsimp [c]; field_simp [hL.ne']
  rw [hcL, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_self]

/-- For `alpha ≥ 1`, the off-diagonal interference density has zero integral over `[0, L]`. -/
lemma iswOffDiagQPD_integral_zero {L : ℝ} (hL : 0 < L) (n : ℕ) {alpha : ℕ} (halpha : 1 ≤ alpha) :
    ∫ x in (0 : ℝ)..L, iswOffDiagQPD L n alpha x = 0 := by
  have hcongr :
      ∫ x in (0 : ℝ)..L, iswOffDiagQPD L n alpha x =
        ∫ x in (0 : ℝ)..L,
          (1 / L) *
            (Real.cos (Real.pi * (alpha : ℝ) * x / L) -
              Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * x / L)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton L)] with x hx hmem
    rw [uIoc_of_le hL.le] at hmem
    exact iswOffDiagQPD_eq_cos_sub_cos hmem.1 (lt_of_le_of_ne hmem.2 (by simpa using hx)) n alpha
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hint1 :
      IntervalIntegrable (fun x : ℝ ↦ Real.cos (Real.pi * (alpha : ℝ) * x / L)) volume 0 L :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 L
  have hint2 :
      IntervalIntegrable
        (fun x : ℝ ↦ Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * x / L)) volume 0 L :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_sub hint1 hint2]
  have h1 := integral_cos_nat_mul_pi_div_zero_eq hL halpha
  have h2 := integral_cos_nat_mul_pi_div_zero_eq hL (k := 2 * n + alpha) (by omega)
  have hcast :
      (fun x : ℝ ↦ Real.cos (Real.pi * ((2 * n + alpha : ℕ) : ℝ) * x / L)) =
        fun x : ℝ ↦ Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * x / L) := by
    ext x; push_cast; ring_nf
  rw [hcast] at h2
  rw [h1, h2, sub_zero, mul_zero]

/-- For `alpha = 0` and `n ≥ 1`, `iswOffDiagQPD` integrates to `1` over `[0, L]`. -/
lemma iswOffDiagQPD_zero_integral_eq_one {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..L, iswOffDiagQPD L n 0 x = 1 := by
  have hcongr :
      ∫ x in (0 : ℝ)..L, iswOffDiagQPD L n 0 x =
        ∫ x in (0 : ℝ)..L,
          (1 / L) * ((1 : ℝ) - Real.cos (Real.pi * (2 * (n : ℝ) + 0) * x / L)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton L)] with x hx hmem
    rw [uIoc_of_le hL.le] at hmem
    rw [iswOffDiagQPD_eq_cos_sub_cos hmem.1 (lt_of_le_of_ne hmem.2 (by simpa using hx)) n 0]
    simp
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hint2 :
      IntervalIntegrable
        (fun x : ℝ ↦ Real.cos (Real.pi * (2 * (n : ℝ) + 0) * x / L)) volume 0 L :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint2]
  have h2 := integral_cos_nat_mul_pi_div_zero_eq hL (k := 2 * n) (by omega)
  have hcast :
      (fun x : ℝ ↦ Real.cos (Real.pi * ((2 * n : ℕ) : ℝ) * x / L)) =
        fun x : ℝ ↦ Real.cos (Real.pi * (2 * (n : ℝ) + 0) * x / L) := by
    ext x; push_cast; ring_nf
  rw [hcast] at h2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, h2, sub_zero]
  field_simp [hL.ne']

/-- Exact identity `Γ_α^n = 1 - α² / (4 (n + α/2)²)` for `n ≥ 1`. -/
lemma gammaPrefactor_eq_one_sub {n : ℕ} (hn : 1 ≤ n) (alpha : ℕ) :
    gammaPrefactor n alpha =
      1 - (alpha : ℝ) ^ 2 / (4 * ((n : ℝ) + (alpha : ℝ) / 2) ^ 2) := by
  rw [gammaPrefactor_def]
  have hnpos : (0 : ℝ) < (n : ℝ) + (alpha : ℝ) / 2 := by positivity
  field_simp [hnpos.ne']
  ring

/-- Limit `Γ_α^n → 1` as `n → ∞` for fixed `alpha` (Eq. 486–488). -/
lemma gammaPrefactor_tendsto_one (alpha : ℕ) :
    Tendsto (fun n : ℕ ↦ gammaPrefactor n alpha) atTop (𝓝 1) := by
  have hden :
      Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + (alpha : ℝ) / 2) ^ 2) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + (alpha : ℝ) / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin |>.const_mul_atTop (by norm_num)
  have hlim :
      Tendsto (fun n : ℕ ↦ 1 - (alpha : ℝ) ^ 2 / (4 * ((n : ℝ) + (alpha : ℝ) / 2) ^ 2))
        atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (gammaPrefactor_eq_one_sub hn alpha).symm

/-! ### Exact Fourier Transform and Eq. (477) Sign/Factor Discrepancy -/

private lemma exp_nat_mul_pi_mul_I (k : ℕ) :
    Complex.exp (Complex.I * ((k : ℂ) * (Real.pi : ℂ))) = (-1 : ℂ) ^ k := by
  have h : Complex.I * ((k : ℂ) * (Real.pi : ℂ)) = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma exp_neg_nat_mul_pi_mul_I (k : ℕ) :
    Complex.exp (-Complex.I * ((k : ℂ) * (Real.pi : ℂ))) = (-1 : ℂ) ^ k := by
  have h :
      -Complex.I * ((k : ℂ) * (Real.pi : ℂ)) = (k : ℂ) * (-((Real.pi : ℂ) * Complex.I)) := by
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma integral_exp_complex_mul_zero_eq {L : ℝ} {c : ℂ} (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..L, Complex.exp (c * (x : ℂ)) = (Complex.exp (c * (L : ℂ)) - 1) / c := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) volume 0 L :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 L
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    have h2 := ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1).div_const c
    refine h2.congr_deriv ?_
    field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, sub_div]

private lemma integral_cos_mul_exp_neg_I {L : ℝ} (hL : 0 < L) (k : ℕ) {q : ℝ}
    (hq1 : q * L ≠ Real.pi * (k : ℝ)) (hq2 : q * L ≠ -(Real.pi * (k : ℝ))) :
    ∫ x in (0 : ℝ)..L,
        (Real.cos (Real.pi * (k : ℝ) * x / L) : ℂ) *
          Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ)) =
      let Q : ℂ := ((q * L : ℝ) : ℂ)
      let a : ℂ := ((Real.pi * (k : ℝ) : ℝ) : ℂ)
      L * (-Complex.I * Q * (1 - (-1 : ℂ) ^ k * Complex.exp (-Complex.I * Q))) /
        (Q ^ 2 - a ^ 2) := by
  let ω : ℝ := Real.pi * (k : ℝ) / L
  let c1 : ℂ := Complex.I * ((ω - q : ℝ) : ℂ)
  let c2 : ℂ := -Complex.I * ((ω + q : ℝ) : ℂ)
  have hω1 : ω - q ≠ 0 := by
    intro h
    apply hq1
    have h' : ω = q := sub_eq_zero.mp h
    dsimp [ω] at h'
    field_simp [hL.ne'] at h' ⊢
    exact h'.symm
  have hω2 : ω + q ≠ 0 := by
    intro h
    apply hq2
    have h' : q = -ω := eq_neg_of_add_eq_zero_right h
    dsimp [ω] at h'
    rw [h']
    field_simp [hL.ne']
  have hc1 : c1 ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω1)
  have hc2 : c2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hω2)
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c1 * (x : ℂ))) volume 0 L :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c2 * (x : ℂ))) volume 0 L :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 L
  have hrew :
      (fun x : ℝ ↦ (Real.cos (Real.pi * (k : ℝ) * x / L) : ℂ) *
          Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ))) =
        fun x : ℝ ↦
          (1 / 2 : ℂ) * (Complex.exp (c1 * (x : ℂ)) + Complex.exp (c2 * (x : ℂ))) := by
    ext x
    have hcos_eq :
        (Real.cos (Real.pi * (k : ℝ) * x / L) : ℂ) =
          (Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ))) / 2 := by
      have harg : Real.pi * (k : ℝ) * x / L = ω * x := by dsimp [ω]; ring
      have h1 : Complex.I * ((ω * x : ℝ) : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by ring
      have h2 : -Complex.I * ((ω * x : ℝ) : ℂ) = ((-(ω * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, harg]
      ring
    rw [hcos_eq]
    have e1 :
        Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ)) =
          Complex.exp (c1 * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [c1]
      push_cast
      ring
    have e2 :
        Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ)) =
          Complex.exp (c2 * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [c2]
      push_cast
      ring
    calc
      (Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ))) / 2 *
          Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ))
        = (1 / 2 : ℂ) *
            (Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ))) := by ring
      _ = (1 / 2 : ℂ) * (Complex.exp (c1 * (x : ℂ)) + Complex.exp (c2 * (x : ℂ))) := by
          rw [e1, e2]
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    integral_exp_complex_mul_zero_eq hc1, integral_exp_complex_mul_zero_eq hc2]
  have hωL : (ω : ℂ) * (L : ℂ) = (k : ℂ) * (Real.pi : ℂ) := by
    dsimp [ω]
    push_cast
    field_simp [hL.ne']
  have hexp1 :
      Complex.exp (c1 * (L : ℂ)) =
        (-1 : ℂ) ^ k * Complex.exp (-Complex.I * ((q * L : ℝ) : ℂ)) := by
    have hsplit :
        c1 * (L : ℂ) =
          Complex.I * ((k : ℂ) * (Real.pi : ℂ)) + (-Complex.I * ((q * L : ℝ) : ℂ)) := by
      dsimp [c1]
      push_cast
      calc
        Complex.I * ((ω : ℂ) - (q : ℂ)) * (L : ℂ)
          = Complex.I * ((ω : ℂ) * (L : ℂ)) + (-Complex.I * ((q : ℂ) * (L : ℂ))) := by ring
        _ = Complex.I * ((k : ℂ) * (Real.pi : ℂ)) + (-Complex.I * ((q : ℂ) * (L : ℂ))) := by
            rw [hωL]
    rw [hsplit, Complex.exp_add, exp_nat_mul_pi_mul_I]
  have hexp2 :
      Complex.exp (c2 * (L : ℂ)) =
        (-1 : ℂ) ^ k * Complex.exp (-Complex.I * ((q * L : ℝ) : ℂ)) := by
    have hsplit :
        c2 * (L : ℂ) =
          -Complex.I * ((k : ℂ) * (Real.pi : ℂ)) + (-Complex.I * ((q * L : ℝ) : ℂ)) := by
      dsimp [c2]
      push_cast
      calc
        -Complex.I * ((ω : ℂ) + (q : ℂ)) * (L : ℂ)
          = -Complex.I * ((ω : ℂ) * (L : ℂ)) + (-Complex.I * ((q : ℂ) * (L : ℂ))) := by ring
        _ = -Complex.I * ((k : ℂ) * (Real.pi : ℂ)) + (-Complex.I * ((q : ℂ) * (L : ℂ))) := by
            rw [hωL]
    rw [hsplit, Complex.exp_add, exp_neg_nat_mul_pi_mul_I]
  rw [hexp1, hexp2]
  have hc1' : c1 = Complex.I * (((Real.pi * (k : ℝ) : ℝ) : ℂ) - ((q * L : ℝ) : ℂ)) / (L : ℂ) := by
    dsimp [c1, ω]; push_cast; field_simp [hL.ne']
  have hc2' : c2 = -Complex.I * (((Real.pi * (k : ℝ) : ℝ) : ℂ) + ((q * L : ℝ) : ℂ)) / (L : ℂ) := by
    dsimp [c2, ω]; push_cast; field_simp [hL.ne']
  have hQsub : ((Real.pi * (k : ℝ) : ℝ) : ℂ) - ((q * L : ℝ) : ℂ) ≠ 0 := by
    intro h
    apply hq1
    have h' : ((q * L : ℝ) : ℂ) = ((Real.pi * (k : ℝ) : ℝ) : ℂ) := (sub_eq_zero.mp h).symm
    exact Complex.ofReal_injective h'
  have hQadd : ((Real.pi * (k : ℝ) : ℝ) : ℂ) + ((q * L : ℝ) : ℂ) ≠ 0 := by
    intro h
    apply hq2
    have h' : ((q * L : ℝ) : ℂ) = ((-(Real.pi * (k : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg]
      exact eq_neg_of_add_eq_zero_right h
    exact Complex.ofReal_injective h'
  have hden : ((q * L : ℝ) : ℂ) ^ 2 - ((Real.pi * (k : ℝ) : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have hfac :
        ((q * L : ℝ) : ℂ) ^ 2 - ((Real.pi * (k : ℝ) : ℝ) : ℂ) ^ 2 =
          -((((Real.pi * (k : ℝ) : ℝ) : ℂ) - ((q * L : ℝ) : ℂ)) *
            (((Real.pi * (k : ℝ) : ℝ) : ℂ) + ((q * L : ℝ) : ℂ))) := by ring
    rw [hfac]
    exact neg_ne_zero.mpr (mul_ne_zero hQsub hQadd)
  rw [hc1', hc2']
  field_simp [hL.ne', hQsub, hQadd, hden]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Exact Fourier integral of the off-diagonal interference density `iswOffDiagQPD` under the
unit-normalized convention matching Eq. (357), holding away from the poles `Q = ± π α` and
`Q = ± π (2n + α)`. -/
lemma iswOffDiagQPD_fourierIntegral_eq {L hbar p : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n alpha : ℕ} (hn : 1 ≤ n)
    (hQ1 : dimlessQ L hbar p ≠ Real.pi * (alpha : ℝ))
    (hQ2 : dimlessQ L hbar p ≠ -(Real.pi * (alpha : ℝ)))
    (hQ3 : dimlessQ L hbar p ≠ Real.pi * (2 * (n : ℝ) + (alpha : ℝ)))
    (hQ4 : dimlessQ L hbar p ≠ -(Real.pi * (2 * (n : ℝ) + (alpha : ℝ)))) :
    ∫ x in (0 : ℝ)..L,
        (iswOffDiagQPD L n alpha x : ℂ) *
          Complex.exp (-Complex.I * ((p * x / hbar : ℝ) : ℂ)) =
      iswOffDiagFourierTrue L hbar n alpha p := by
  let q : ℝ := p / hbar
  have hqL : q * L = dimlessQ L hbar p := by
    rw [dimlessQ_def]; dsimp [q]; field_simp [hhbar.ne']
  have hpx : ∀ x : ℝ, p * x / hbar = q * x := fun x ↦ by dsimp [q]; ring
  have hcongr :
      ∫ x in (0 : ℝ)..L,
          (iswOffDiagQPD L n alpha x : ℂ) *
            Complex.exp (-Complex.I * ((p * x / hbar : ℝ) : ℂ)) =
        ((1 / L : ℝ) : ℂ) *
          ((∫ x in (0 : ℝ)..L,
              (Real.cos (Real.pi * (alpha : ℝ) * x / L) : ℂ) *
                Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ))) -
            (∫ x in (0 : ℝ)..L,
              (Real.cos (Real.pi * ((2 * n + alpha : ℕ) : ℝ) * x / L) : ℂ) *
                Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ)))) := by
    have h1 :
        ∫ x in (0 : ℝ)..L,
            (iswOffDiagQPD L n alpha x : ℂ) *
              Complex.exp (-Complex.I * ((p * x / hbar : ℝ) : ℂ)) =
          ∫ x in (0 : ℝ)..L,
            ((1 / L : ℝ) : ℂ) *
              ((Real.cos (Real.pi * (alpha : ℝ) * x / L) : ℂ) *
                  Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ)) -
                (Real.cos (Real.pi * ((2 * n + alpha : ℕ) : ℝ) * x / L) : ℂ) *
                  Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton L)] with x hx hmem
      rw [uIoc_of_le hL.le] at hmem
      rw [iswOffDiagQPD_eq_cos_sub_cos hmem.1 (lt_of_le_of_ne hmem.2 (by simpa using hx)) n alpha,
        hpx x]
      push_cast
      ring
    have hint1 :
        IntervalIntegrable
          (fun x : ℝ ↦ (Real.cos (Real.pi * (alpha : ℝ) * x / L) : ℂ) *
            Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ))) volume 0 L :=
      (by fun_prop :
        Continuous fun x : ℝ ↦
          (Real.cos (Real.pi * (alpha : ℝ) * x / L) : ℂ) *
            Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ))).intervalIntegrable 0 L
    have hint2 :
        IntervalIntegrable
          (fun x : ℝ ↦ (Real.cos (Real.pi * ((2 * n + alpha : ℕ) : ℝ) * x / L) : ℂ) *
            Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ))) volume 0 L :=
      (by fun_prop :
        Continuous fun x : ℝ ↦
          (Real.cos (Real.pi * ((2 * n + alpha : ℕ) : ℝ) * x / L) : ℂ) *
            Complex.exp (-Complex.I * ((q * x : ℝ) : ℂ))).intervalIntegrable 0 L
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2]
  have hQ1' : q * L ≠ Real.pi * (alpha : ℝ) := by rw [hqL]; exact hQ1
  have hQ2' : q * L ≠ -(Real.pi * (alpha : ℝ)) := by rw [hqL]; exact hQ2
  have hQ3' : q * L ≠ Real.pi * ((2 * n + alpha : ℕ) : ℝ) := by
    rw [hqL]; push_cast; exact hQ3
  have hQ4' : q * L ≠ -(Real.pi * ((2 * n + alpha : ℕ) : ℝ)) := by
    rw [hqL]; push_cast; exact hQ4
  rw [hcongr, integral_cos_mul_exp_neg_I hL alpha hQ1' hQ2',
    integral_cos_mul_exp_neg_I hL (2 * n + alpha) hQ3' hQ4']
  have hpow : (-1 : ℂ) ^ (2 * n + alpha) = (-1 : ℂ) ^ alpha := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow, hqL, iswOffDiagFourierTrue_def, gammaPrefactor_def]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2na : (2 * (n : ℂ) + (alpha : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 2 * (n : ℝ) + (alpha : ℝ) := by positivity
    exact_mod_cast this.ne'
  have hna2 : ((n : ℂ) + (alpha : ℂ) / 2) ≠ 0 := by
    have hre : (0 : ℝ) < ((n : ℂ) + (alpha : ℂ) / 2).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re]; positivity
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  have hD1 : ((dimlessQ L hbar p : ℝ) : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2 ≠ 0 := by
    have hsub : ((dimlessQ L hbar p : ℝ) : ℂ) - (Real.pi : ℂ) * (alpha : ℂ) ≠ 0 := by
      intro h; apply hQ1; apply Complex.ofReal_injective
      push_cast; exact sub_eq_zero.mp h
    have hadd : ((dimlessQ L hbar p : ℝ) : ℂ) + (Real.pi : ℂ) * (alpha : ℂ) ≠ 0 := by
      intro h; apply hQ2; apply Complex.ofReal_injective
      push_cast; exact eq_neg_of_add_eq_zero_left h
    have hfac :
        ((dimlessQ L hbar p : ℝ) : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2 =
          (((dimlessQ L hbar p : ℝ) : ℂ) - (Real.pi : ℂ) * (alpha : ℂ)) *
            (((dimlessQ L hbar p : ℝ) : ℂ) + (Real.pi : ℂ) * (alpha : ℂ)) := by ring
    rw [hfac]
    exact mul_ne_zero hsub hadd
  have hD2 :
      ((dimlessQ L hbar p : ℝ) : ℂ) ^ 2 -
        ((Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ))) ^ 2 ≠ 0 := by
    have hsub :
        ((dimlessQ L hbar p : ℝ) : ℂ) - (Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ)) ≠ 0 := by
      intro h; apply hQ3; apply Complex.ofReal_injective
      push_cast; exact sub_eq_zero.mp h
    have hadd :
        ((dimlessQ L hbar p : ℝ) : ℂ) + (Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ)) ≠ 0 := by
      intro h; apply hQ4; apply Complex.ofReal_injective
      push_cast; exact eq_neg_of_add_eq_zero_left h
    have hfac :
        ((dimlessQ L hbar p : ℝ) : ℂ) ^ 2 -
            ((Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ))) ^ 2 =
          (((dimlessQ L hbar p : ℝ) : ℂ) - (Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ))) *
            (((dimlessQ L hbar p : ℝ) : ℂ) + (Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ))) := by
      ring
    rw [hfac]
    exact mul_ne_zero hsub hadd
  have hrew_den :
      1 - (((dimlessQ L hbar p : ℝ) : ℂ) /
        ((Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ)))) ^ 2 =
        -(((dimlessQ L hbar p : ℝ) : ℂ) ^ 2 -
          ((Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ))) ^ 2) /
          ((Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ))) ^ 2 := by
    have hden_ne : (Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ)) ≠ 0 := mul_ne_zero hpi_ne h2na
    field_simp [hden_ne]
    ring
  dsimp only
  rw [hrew_den]
  push_cast
  have hL_c : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hR_c : (Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ)) ≠ 0 := mul_ne_zero hpi_ne h2na
  set Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
  set N : ℂ := -Complex.I * Q * (1 - (-1 : ℂ) ^ alpha * Complex.exp (-Complex.I * Q))
  set D1 : ℂ := Q ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2
  set D2 : ℂ := Q ^ 2 - ((Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ))) ^ 2
  have hLHS :
      (1 / (L : ℂ)) * ((L : ℂ) * N / D1 - (L : ℂ) * N / D2) =
        N * (-4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) * ((n : ℂ) + (alpha : ℂ))) / (D1 * D2) := by
    have hD2_diff : D2 - D1 = -4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) * ((n : ℂ) + (alpha : ℂ)) := by
      dsimp [D1, D2]; ring
    rw [← hD2_diff]
    field_simp [hL_c, hD1, hD2]
  have hRHS :
      ((n : ℂ) * ((n : ℂ) + (alpha : ℂ)) / ((n : ℂ) + (alpha : ℂ) / 2) ^ 2) *
          (N / (D1 * (-D2 / ((Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ))) ^ 2))) =
        N * (-4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) * ((n : ℂ) + (alpha : ℂ))) / (D1 * D2) := by
    have hna2_eq : (n : ℂ) + (alpha : ℂ) / 2 = (2 * (n : ℂ) + (alpha : ℂ)) / 2 := by ring
    have h2na' : (n : ℂ) * 2 + (alpha : ℂ) ≠ 0 := by rw [mul_comm]; exact h2na
    rw [hna2_eq]
    field_simp [h2na, h2na', hD1, hD2, hR_c]
    ring
  rw [show Q ^ 2 - ((Real.pi : ℂ) * (alpha : ℂ)) ^ 2 = D1 by dsimp [D1]; ring, hLHS, hRHS]

/-- `iswOffDiagFourierPaper` equals `(-1 / (2 π ℏ))` times `iswOffDiagFourierTrue`. -/
lemma iswOffDiagFourierPaper_eq_factor_mul_true (L hbar : ℝ) (n alpha : ℕ) (p : ℝ) :
    iswOffDiagFourierPaper L hbar n alpha p =
      (-1 / (2 * (Real.pi : ℂ) * (hbar : ℂ))) * iswOffDiagFourierTrue L hbar n alpha p := by
  rw [iswOffDiagFourierPaper_def, iswOffDiagFourierTrue_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- As `p → 0` (`p ≠ 0`), `iswOffDiagFourierTrue L hbar n 0 p → 1`, matching
`∫₀^L ρ_n^qm(x) dx = 1`. -/
lemma tendsto_iswOffDiagFourierTrue_zero_nhdsNE {L hbar : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun p : ℝ ↦ iswOffDiagFourierTrue L hbar n 0 p) (𝓝[≠] 0) (𝓝 1) := by
  have hexp_lim : Tendsto (fun z : ℂ ↦ (Complex.exp z - 1) / z) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
    rw [Complex.exp_zero] at hd
    refine hd.congr fun z ↦ ?_
    simp [smul_eq_mul, inv_mul_eq_div]
  have hq_lim :
      Tendsto (fun p : ℝ ↦ -Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun p : ℝ ↦ -Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ)) := by
        simp only [dimlessQ_def]; fun_prop
      have h0 : -Complex.I * ((dimlessQ L hbar 0 : ℝ) : ℂ) = 0 := by simp [dimlessQ_def]
      simpa only [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp0 : p ≠ 0 := Set.mem_compl_singleton_iff.mp hp
      have hQ0 : dimlessQ L hbar p ≠ 0 := by
        rw [dimlessQ_def]; exact div_ne_zero (mul_ne_zero hp0 hL.ne') hhbar.ne'
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hQ0)
  have hnum_lim :
      Tendsto
        (fun p : ℝ ↦
          (Complex.exp (-Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ)) - 1) /
            (-Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ)))
        (𝓝[≠] 0) (𝓝 1) :=
    hexp_lim.comp hq_lim
  have hden_lim :
      Tendsto
        (fun p : ℝ ↦
          1 - (((dimlessQ L hbar p : ℝ) : ℂ) / ((Real.pi : ℂ) * (2 * (n : ℂ) + 0))) ^ 2)
        (𝓝[≠] 0) (𝓝 1) := by
    have hc :
        Continuous
          (fun p : ℝ ↦
            1 - (((dimlessQ L hbar p : ℝ) : ℂ) / ((Real.pi : ℂ) * (2 * (n : ℂ) + 0))) ^ 2) := by
      simp only [dimlessQ_def]; fun_prop
    have h0 :
        1 - (((dimlessQ L hbar 0 : ℝ) : ℂ) / ((Real.pi : ℂ) * (2 * (n : ℂ) + 0))) ^ 2 = 1 := by
      simp [dimlessQ_def]
    simpa only [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hquot :
      Tendsto
        (fun p : ℝ ↦
          ((Complex.exp (-Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ)) - 1) /
              (-Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ))) /
            (1 - (((dimlessQ L hbar p : ℝ) : ℂ) / ((Real.pi : ℂ) * (2 * (n : ℂ) + 0))) ^ 2))
        (𝓝[≠] 0) (𝓝 1) := by
    have hdiv := hnum_lim.div hden_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun p ↦ Pi.div_apply _ _ p
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp0 : p ≠ 0 := Set.mem_compl_singleton_iff.mp hp
  have hQ0 : ((dimlessQ L hbar p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    rw [dimlessQ_def]; exact div_ne_zero (mul_ne_zero hp0 hL.ne') hhbar.ne')
  have hgamma : gammaPrefactor n 0 = 1 := by simpa using gammaPrefactor_eq_one_sub hn 0
  rw [iswOffDiagFourierTrue_def, hgamma]
  simp only [Complex.ofReal_one, one_mul, pow_zero, Nat.cast_zero, sq, mul_zero, sub_zero,
    add_zero]
  field_simp [hQ0, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

/-- Disproof of Eq. (477) (`iswOffDiagFourierPaper`): as `p → 0` for `alpha = 0`, it
converges to `-1 / (2 π ℏ)` rather than `∫₀^L ρ_n^qm(x) dx = 1`. -/
theorem iswOffDiagFourierPaper_discrepancy {L hbar : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun p : ℝ ↦ iswOffDiagFourierPaper L hbar n 0 p) (𝓝[≠] 0)
        (𝓝 (-1 / (2 * (Real.pi : ℂ) * (hbar : ℂ)))) ∧
      (-1 / (2 * (Real.pi : ℂ) * (hbar : ℂ))) ≠
        ∫ x in (0 : ℝ)..L, (iswOffDiagQPD L n 0 x : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hlim :
        Tendsto
          (fun p : ℝ ↦ (-1 / (2 * (Real.pi : ℂ) * (hbar : ℂ))) *
            iswOffDiagFourierTrue L hbar n 0 p)
          (𝓝[≠] 0) (𝓝 (-1 / (2 * (Real.pi : ℂ) * (hbar : ℂ)))) := by
      simpa only [mul_one] using
        tendsto_const_nhds.mul (tendsto_iswOffDiagFourierTrue_zero_nhdsNE hL hhbar hn)
    exact hlim.congr fun p ↦ (iswOffDiagFourierPaper_eq_factor_mul_true L hbar n 0 p).symm
  · have hint : ∫ x in (0 : ℝ)..L, (iswOffDiagQPD L n 0 x : ℂ) = 1 := by
      rw [intervalIntegral.integral_ofReal, iswOffDiagQPD_zero_integral_eq_one hL hn,
        Complex.ofReal_one]
    rw [hint]
    intro heq
    have hre := congrArg Complex.re heq
    have hneg : (-1 / (2 * Real.pi * hbar) : ℝ) < 0 := by
      rw [neg_div]
      have : 0 < 2 * Real.pi * hbar := by positivity
      linarith [div_pos one_pos this]
    have hre_val :
        (-1 / (2 * (Real.pi : ℂ) * (hbar : ℂ))).re = -1 / (2 * Real.pi * hbar) := by
      have hcast :
          (-1 / (2 * (Real.pi : ℂ) * (hbar : ℂ))) =
            ((-1 / (2 * Real.pi * hbar) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [hre_val, Complex.one_re] at hre
    linarith

/-- Geometric series expansion of `iswOffDiagFourierTrue` in Eq. (493), valid for `|Q| < π(2n +
α)`, i.e. `|p| < π(2n + α) ℏ / L`. -/
lemma iswOffDiagFourierTrue_hasSum_geom {L hbar p : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n alpha : ℕ} (hn : 1 ≤ n)
    (hQ1 : dimlessQ L hbar p ≠ Real.pi * (alpha : ℝ))
    (hQ2 : dimlessQ L hbar p ≠ -(Real.pi * (alpha : ℝ)))
    (hp : |p| < Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * hbar / L) :
    let Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
    HasSum
      (fun k : ℕ ↦
        ((gammaPrefactor n alpha : ℝ) : ℂ) *
          (-Complex.I * Q * (1 - (-1 : ℂ) ^ alpha * Complex.exp (-Complex.I * Q)) /
            (Q ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2)) *
          (Q / (Real.pi * (2 * (n : ℂ) + (alpha : ℂ)))) ^ (2 * k))
      (iswOffDiagFourierTrue L hbar n alpha p) := by
  intro Q
  let w : ℂ := Q / ((Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ)))
  have h2na_pos : (0 : ℝ) < Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity [Real.pi_pos]
  have hw_norm : ‖w‖ < 1 := by
    have hQ_abs : |dimlessQ L hbar p| < Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) := by
      rw [dimlessQ_def, abs_div, abs_mul, abs_of_pos hL, abs_of_pos hhbar, div_lt_iff₀ hhbar]
      calc |p| * L < (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * hbar / L) * L :=
            mul_lt_mul_of_pos_right hp hL
        _ = Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * hbar := by field_simp [hL.ne']
    have hw_eq : ‖w‖ = |dimlessQ L hbar p| / (Real.pi * (2 * (n : ℝ) + (alpha : ℝ))) := by
      dsimp only [w, Q]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      congr 1
      have hcast :
          ((Real.pi : ℂ) * (2 * (n : ℂ) + (alpha : ℂ))) =
            ((Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2na_pos]
    rw [hw_eq, div_lt_one h2na_pos]
    exact hQ_abs
  have hw2_norm : ‖w ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw_norm (by norm_num)
  have hgeom : HasSum (fun k : ℕ ↦ (w ^ 2) ^ k) (1 - w ^ 2)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hw2_norm
  let C : ℂ :=
    ((gammaPrefactor n alpha : ℝ) : ℂ) *
      (-Complex.I * Q * (1 - (-1 : ℂ) ^ alpha * Complex.exp (-Complex.I * Q)) /
        (Q ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2))
  have hmul : HasSum (fun k : ℕ ↦ C * (w ^ 2) ^ k) (C * (1 - w ^ 2)⁻¹) :=
    hgeom.mul_left C
  have hD1 : Q ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2 ≠ 0 := by
    have hsub : Q - (Real.pi : ℂ) * (alpha : ℂ) ≠ 0 := by
      intro h; apply hQ1; apply Complex.ofReal_injective
      push_cast; exact sub_eq_zero.mp h
    have hadd : Q + (Real.pi : ℂ) * (alpha : ℂ) ≠ 0 := by
      intro h; apply hQ2; apply Complex.ofReal_injective
      push_cast; exact eq_neg_of_add_eq_zero_left h
    have hfac :
        Q ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2 =
          (Q - (Real.pi : ℂ) * (alpha : ℂ)) * (Q + (Real.pi : ℂ) * (alpha : ℂ)) := by ring
    rw [hfac]
    exact mul_ne_zero hsub hadd
  have h1w : 1 - w ^ 2 ≠ 0 := by
    intro h
    have hnorm : ‖w ^ 2‖ = 1 := by
      rw [show w ^ 2 = 1 by linear_combination -h, norm_one]
    linarith
  have hsum_eq : C * (1 - w ^ 2)⁻¹ = iswOffDiagFourierTrue L hbar n alpha p := by
    rw [iswOffDiagFourierTrue_def]
    dsimp only [C, w, Q]
    field_simp [hD1, h1w]
  rw [hsum_eq] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  dsimp only [C, w]
  rw [← pow_mul]

/-! ### Real Representation and `n → ∞` Limits of `iswOffDiagAsymp` -/

private lemma eiImag_neg (y : ℝ) :
    eiImag (-y) = (Real.cosineIntegral y : ℂ) - Complex.I * (Real.sineIntegral y : ℂ) := by
  rw [eiImag_def, Real.cosineIntegral_neg, Real.sineIntegral_neg, Complex.ofReal_neg]
  ring

private lemma exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I]
  rw [← Complex.cos_ofReal_re, ← Complex.sin_ofReal_re]
  push_cast [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

/-- Explicit real-valued representation of `iswOffDiagAsymp` using `Ci` and `Si` parity. -/
lemma iswOffDiagAsymp_eq_real (L : ℝ) (n alpha : ℕ) (x : ℝ) :
    iswOffDiagAsymp L n alpha x =
      ((gammaPrefactor n alpha / (2 * Real.pi * L) *
        ((Real.cosineIntegral (zetaReal L n alpha 1 x) -
            Real.cosineIntegral (zetaReal L n 0 1 x) +
            Real.cosineIntegral (zetaReal L n 0 0 x) -
            Real.cosineIntegral (zetaReal L n alpha 0 x)) *
          Real.sin (Real.pi * (alpha : ℝ) * x / L) +
         (Real.sineIntegral (zetaReal L n alpha 1 x) +
            Real.sineIntegral (zetaReal L n 0 1 x) +
            Real.sineIntegral (zetaReal L n 0 0 x) +
            Real.sineIntegral (zetaReal L n alpha 0 x)) *
          Real.cos (Real.pi * (alpha : ℝ) * x / L)) : ℝ) : ℂ) := by
  rw [iswOffDiagAsymp_def]
  simp only [eiImag_def, Real.cosineIntegral_neg, Real.sineIntegral_neg]
  have hexp1 :
      Complex.exp (-Complex.I * ((Real.pi * (alpha : ℝ) * x / L : ℝ) : ℂ)) =
        (Real.cos (Real.pi * (alpha : ℝ) * x / L) : ℂ) -
          Complex.I * (Real.sin (Real.pi * (alpha : ℝ) * x / L) : ℂ) := by
    have harg :
        -Complex.I * ((Real.pi * (alpha : ℝ) * x / L : ℝ) : ℂ) =
          Complex.I * ((-(Real.pi * (alpha : ℝ) * x / L) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hexp2 :
      Complex.exp (Complex.I * ((Real.pi * (alpha : ℝ) * x / L : ℝ) : ℂ)) =
        (Real.cos (Real.pi * (alpha : ℝ) * x / L) : ℂ) +
          Complex.I * (Real.sin (Real.pi * (alpha : ℝ) * x / L) : ℂ) :=
    exp_I_mul_ofReal _
  have hpre :
      Complex.I * ((gammaPrefactor n alpha : ℝ) : ℂ) / (4 * Real.pi * (L : ℂ)) =
        Complex.I * ((gammaPrefactor n alpha / (4 * Real.pi * L) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp1, hexp2, hpre]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- `iswOffDiagAsymp` is purely real everywhere. -/
lemma iswOffDiagAsymp_im_eq_zero (L : ℝ) (n alpha : ℕ) (x : ℝ) :
    (iswOffDiagAsymp L n alpha x).im = 0 := by
  rw [iswOffDiagAsymp_eq_real, Complex.ofReal_im]

private lemma tendsto_zetaReal_atTop {L x : ℝ} (hL : 0 < L) (hx : 0 < x) (alpha : ℕ) :
    Tendsto (fun n : ℕ ↦ zetaReal L n alpha 0 x) atTop atTop := by
  have hc : 0 < 2 * Real.pi * x / L := by positivity
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + (alpha : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmul : Tendsto (fun n : ℕ ↦ (2 * Real.pi * x / L) * ((n : ℝ) + (alpha : ℝ)))
      atTop atTop := hlin.const_mul_atTop hc
  refine hmul.congr fun n ↦ ?_
  rw [zetaReal_zero]; ring

private lemma tendsto_zetaReal_atBot {L x : ℝ} (hL : 0 < L) (hx : x < 0) (alpha : ℕ) :
    Tendsto (fun n : ℕ ↦ zetaReal L n alpha 0 x) atTop atBot := by
  have hpos : Tendsto (fun n : ℕ ↦ zetaReal L n alpha 0 (-x)) atTop atTop :=
    tendsto_zetaReal_atTop hL (neg_pos.mpr hx) alpha
  have hneg := tendsto_neg_atTop_atBot.comp hpos
  refine hneg.congr fun n ↦ ?_
  simp only [Function.comp_apply, zetaReal_zero]; ring

private lemma tendsto_zetaReal_one_atTop {L x : ℝ} (hL : 0 < L) (hx : x < L) (alpha : ℕ) :
    Tendsto (fun n : ℕ ↦ zetaReal L n alpha 1 x) atTop atTop := by
  have hc : 0 < 2 * Real.pi * (L - x) / L := by
    have : 0 < L - x := sub_pos.mpr hx
    positivity
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + (alpha : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmul : Tendsto (fun n : ℕ ↦ (2 * Real.pi * (L - x) / L) * ((n : ℝ) + (alpha : ℝ)))
      atTop atTop := hlin.const_mul_atTop hc
  refine hmul.congr fun n ↦ ?_
  rw [zetaReal_one]; ring

private lemma tendsto_zetaReal_one_atBot {L x : ℝ} (hL : 0 < L) (hx : L < x) (alpha : ℕ) :
    Tendsto (fun n : ℕ ↦ zetaReal L n alpha 1 x) atTop atBot := by
  have hc : 0 < 2 * Real.pi * (x - L) / L := by
    have : 0 < x - L := sub_pos.mpr hx
    positivity
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + (alpha : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmul : Tendsto (fun n : ℕ ↦ (2 * Real.pi * (x - L) / L) * ((n : ℝ) + (alpha : ℝ)))
      atTop atTop := hlin.const_mul_atTop hc
  have hneg := tendsto_neg_atTop_atBot.comp hmul
  refine hneg.congr fun n ↦ ?_
  simp only [Function.comp_apply, zetaReal_one]; ring

private lemma tendsto_cosineIntegral_atBot :
    Tendsto Real.cosineIntegral atBot (𝓝 0) := by
  have h := Real.tendsto_cosineIntegral_atTop.comp tendsto_neg_atBot_atTop
  exact h.congr fun y ↦ Real.cosineIntegral_neg y

/-- Inside `(0, L)`, `iswOffDiagAsymp` converges as `n → ∞` to `iswOffDiagAsympLimitTrue`
(namely `(1 / L) cos(π α x / L)`). -/
lemma tendsto_iswOffDiagAsymp_Ioo {L x : ℝ} (hL : 0 < L) (alpha : ℕ)
    (hx : x ∈ Set.Ioo 0 L) :
    Tendsto (fun n : ℕ ↦ iswOffDiagAsymp L n alpha x) atTop
      (𝓝 ((iswOffDiagAsympLimitTrue L alpha x : ℝ) : ℂ)) := by
  have hR1 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n alpha 1 x)) atTop (𝓝 0) :=
    Real.tendsto_cosineIntegral_atTop.comp (tendsto_zetaReal_one_atTop hL hx.2 alpha)
  have hR2 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n 0 1 x)) atTop (𝓝 0) :=
    Real.tendsto_cosineIntegral_atTop.comp (tendsto_zetaReal_one_atTop hL hx.2 0)
  have hR3 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n 0 0 x)) atTop (𝓝 0) :=
    Real.tendsto_cosineIntegral_atTop.comp (tendsto_zetaReal_atTop hL hx.1 0)
  have hR4 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n alpha 0 x)) atTop (𝓝 0) :=
    Real.tendsto_cosineIntegral_atTop.comp (tendsto_zetaReal_atTop hL hx.1 alpha)
  have hR :
      Tendsto
        (fun n : ℕ ↦
          Real.cosineIntegral (zetaReal L n alpha 1 x) -
            Real.cosineIntegral (zetaReal L n 0 1 x) +
            Real.cosineIntegral (zetaReal L n 0 0 x) -
            Real.cosineIntegral (zetaReal L n alpha 0 x))
        atTop (𝓝 0) := by
    simpa only [sub_zero, add_zero] using ((hR1.sub hR2).add hR3).sub hR4
  have hS1 :
      Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n alpha 1 x)) atTop
        (𝓝 (Real.pi / 2)) :=
    Real.tendsto_sineIntegral_atTop.comp (tendsto_zetaReal_one_atTop hL hx.2 alpha)
  have hS2 :
      Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n 0 1 x)) atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_sineIntegral_atTop.comp (tendsto_zetaReal_one_atTop hL hx.2 0)
  have hS3 :
      Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n 0 0 x)) atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_sineIntegral_atTop.comp (tendsto_zetaReal_atTop hL hx.1 0)
  have hS4 :
      Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n alpha 0 x)) atTop
        (𝓝 (Real.pi / 2)) :=
    Real.tendsto_sineIntegral_atTop.comp (tendsto_zetaReal_atTop hL hx.1 alpha)
  have hS :
      Tendsto
        (fun n : ℕ ↦
          Real.sineIntegral (zetaReal L n alpha 1 x) +
            Real.sineIntegral (zetaReal L n 0 1 x) +
            Real.sineIntegral (zetaReal L n 0 0 x) +
            Real.sineIntegral (zetaReal L n alpha 0 x))
        atTop (𝓝 (2 * Real.pi)) := by
    have hsum := ((hS1.add hS2).add hS3).add hS4
    convert hsum using 2
    ring
  have hcomb :
      Tendsto
        (fun n : ℕ ↦
          gammaPrefactor n alpha / (2 * Real.pi * L) *
            ((Real.cosineIntegral (zetaReal L n alpha 1 x) -
                Real.cosineIntegral (zetaReal L n 0 1 x) +
                Real.cosineIntegral (zetaReal L n 0 0 x) -
                Real.cosineIntegral (zetaReal L n alpha 0 x)) *
              Real.sin (Real.pi * (alpha : ℝ) * x / L) +
             (Real.sineIntegral (zetaReal L n alpha 1 x) +
                Real.sineIntegral (zetaReal L n 0 1 x) +
                Real.sineIntegral (zetaReal L n 0 0 x) +
                Real.sineIntegral (zetaReal L n alpha 0 x)) *
              Real.cos (Real.pi * (alpha : ℝ) * x / L)))
        atTop (𝓝 (iswOffDiagAsympLimitTrue L alpha x)) := by
    have hpre := (gammaPrefactor_tendsto_one alpha).div_const (2 * Real.pi * L)
    have hlim :=
      hpre.mul
        ((hR.mul_const (Real.sin (Real.pi * (alpha : ℝ) * x / L))).add
          (hS.mul_const (Real.cos (Real.pi * (alpha : ℝ) * x / L))))
    have hval :
        1 / (2 * Real.pi * L) *
            (0 * Real.sin (Real.pi * (alpha : ℝ) * x / L) +
              2 * Real.pi * Real.cos (Real.pi * (alpha : ℝ) * x / L)) =
          iswOffDiagAsympLimitTrue L alpha x := by
      rw [iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside x),
        heaviside_box_eq_one hx.1 hx.2, mul_one, zero_mul, zero_add]
      field_simp [Real.pi_ne_zero, hL.ne']
    rw [hval] at hlim
    exact hlim
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hcomb
  exact hC.congr fun n ↦ (iswOffDiagAsymp_eq_real L n alpha x).symm

/-- Outside `[0, L]`, `iswOffDiagAsymp` converges to `0` as `n → ∞`. -/
lemma tendsto_iswOffDiagAsymp_outside {L x : ℝ} (hL : 0 < L) (alpha : ℕ)
    (hx : x < 0 ∨ L < x) :
    Tendsto (fun n : ℕ ↦ iswOffDiagAsymp L n alpha x) atTop (𝓝 0) := by
  have hR_and_S :
      Tendsto
        (fun n : ℕ ↦
          Real.cosineIntegral (zetaReal L n alpha 1 x) -
            Real.cosineIntegral (zetaReal L n 0 1 x) +
            Real.cosineIntegral (zetaReal L n 0 0 x) -
            Real.cosineIntegral (zetaReal L n alpha 0 x))
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          Real.sineIntegral (zetaReal L n alpha 1 x) +
            Real.sineIntegral (zetaReal L n 0 1 x) +
            Real.sineIntegral (zetaReal L n 0 0 x) +
            Real.sineIntegral (zetaReal L n alpha 0 x))
        atTop (𝓝 0) := by
    rcases hx with hx0 | hxL
    · have h1 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n alpha 1 x)) atTop (𝓝 0) :=
        Real.tendsto_cosineIntegral_atTop.comp
          (tendsto_zetaReal_one_atTop hL (hx0.trans hL) alpha)
      have h2 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n 0 1 x)) atTop (𝓝 0) :=
        Real.tendsto_cosineIntegral_atTop.comp
          (tendsto_zetaReal_one_atTop hL (hx0.trans hL) 0)
      have h3 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n 0 0 x)) atTop (𝓝 0) :=
        tendsto_cosineIntegral_atBot.comp (tendsto_zetaReal_atBot hL hx0 0)
      have h4 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n alpha 0 x)) atTop (𝓝 0) :=
        tendsto_cosineIntegral_atBot.comp (tendsto_zetaReal_atBot hL hx0 alpha)
      have s1 :
          Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n alpha 1 x)) atTop
            (𝓝 (Real.pi / 2)) :=
        Real.tendsto_sineIntegral_atTop.comp
          (tendsto_zetaReal_one_atTop hL (hx0.trans hL) alpha)
      have s2 :
          Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n 0 1 x)) atTop (𝓝 (Real.pi / 2)) :=
        Real.tendsto_sineIntegral_atTop.comp (tendsto_zetaReal_one_atTop hL (hx0.trans hL) 0)
      have s3 :
          Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n 0 0 x)) atTop
            (𝓝 (-(Real.pi / 2))) :=
        Real.tendsto_sineIntegral_atBot.comp (tendsto_zetaReal_atBot hL hx0 0)
      have s4 :
          Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n alpha 0 x)) atTop
            (𝓝 (-(Real.pi / 2))) :=
        Real.tendsto_sineIntegral_atBot.comp (tendsto_zetaReal_atBot hL hx0 alpha)
      refine ⟨by simpa only [sub_zero, add_zero] using ((h1.sub h2).add h3).sub h4, ?_⟩
      have hs := ((s1.add s2).add s3).add s4
      convert hs using 2
      ring
    · have h1 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n alpha 1 x)) atTop (𝓝 0) :=
        tendsto_cosineIntegral_atBot.comp (tendsto_zetaReal_one_atBot hL hxL alpha)
      have h2 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n 0 1 x)) atTop (𝓝 0) :=
        tendsto_cosineIntegral_atBot.comp (tendsto_zetaReal_one_atBot hL hxL 0)
      have h3 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n 0 0 x)) atTop (𝓝 0) :=
        Real.tendsto_cosineIntegral_atTop.comp (tendsto_zetaReal_atTop hL (hL.trans hxL) 0)
      have h4 : Tendsto (fun n : ℕ ↦ Real.cosineIntegral (zetaReal L n alpha 0 x)) atTop (𝓝 0) :=
        Real.tendsto_cosineIntegral_atTop.comp (tendsto_zetaReal_atTop hL (hL.trans hxL) alpha)
      have s1 :
          Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n alpha 1 x)) atTop
            (𝓝 (-(Real.pi / 2))) :=
        Real.tendsto_sineIntegral_atBot.comp (tendsto_zetaReal_one_atBot hL hxL alpha)
      have s2 :
          Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n 0 1 x)) atTop
            (𝓝 (-(Real.pi / 2))) :=
        Real.tendsto_sineIntegral_atBot.comp (tendsto_zetaReal_one_atBot hL hxL 0)
      have s3 :
          Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n 0 0 x)) atTop (𝓝 (Real.pi / 2)) :=
        Real.tendsto_sineIntegral_atTop.comp (tendsto_zetaReal_atTop hL (hL.trans hxL) 0)
      have s4 :
          Tendsto (fun n : ℕ ↦ Real.sineIntegral (zetaReal L n alpha 0 x)) atTop
            (𝓝 (Real.pi / 2)) :=
        Real.tendsto_sineIntegral_atTop.comp (tendsto_zetaReal_atTop hL (hL.trans hxL) alpha)
      refine ⟨by simpa only [sub_zero, add_zero] using ((h1.sub h2).add h3).sub h4, ?_⟩
      have hs := ((s1.add s2).add s3).add s4
      convert hs using 2
      ring
  have hcomb :
      Tendsto
        (fun n : ℕ ↦
          gammaPrefactor n alpha / (2 * Real.pi * L) *
            ((Real.cosineIntegral (zetaReal L n alpha 1 x) -
                Real.cosineIntegral (zetaReal L n 0 1 x) +
                Real.cosineIntegral (zetaReal L n 0 0 x) -
                Real.cosineIntegral (zetaReal L n alpha 0 x)) *
              Real.sin (Real.pi * (alpha : ℝ) * x / L) +
             (Real.sineIntegral (zetaReal L n alpha 1 x) +
                Real.sineIntegral (zetaReal L n 0 1 x) +
                Real.sineIntegral (zetaReal L n 0 0 x) +
                Real.sineIntegral (zetaReal L n alpha 0 x)) *
              Real.cos (Real.pi * (alpha : ℝ) * x / L)))
        atTop (𝓝 0) := by
    have hpre := (gammaPrefactor_tendsto_one alpha).div_const (2 * Real.pi * L)
    simpa only [zero_mul, add_zero, mul_zero] using
      hpre.mul ((hR_and_S.1.mul_const _).add (hR_and_S.2.mul_const _))
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hcomb
  simpa only [Complex.ofReal_zero] using
    hC.congr fun n ↦ (iswOffDiagAsymp_eq_real L n alpha x).symm

/-! ### Disproofs for Eq. (511) -/

/-- Eq. (511) `iswOffDiagAsympLimitPaper` equals twice `iswOffDiagAsympLimitTrue`. -/
lemma iswOffDiagAsympLimitPaper_eq_two_mul_true (L : ℝ) (alpha : ℕ) (x : ℝ) :
    iswOffDiagAsympLimitPaper L alpha x = 2 * iswOffDiagAsympLimitTrue L alpha x := by
  rw [iswOffDiagAsympLimitPaper_def, iswOffDiagAsympLimitTrue_def]
  ring

/-- Whenever `x ∈ (0, L)` and `cos(π α x / L) ≠ 0`, `iswOffDiagAsympLimitPaper` differs from
the true limit `iswOffDiagAsympLimitTrue` and `iswOffDiagAsymp` does not converge to it. -/
theorem iswOffDiagAsympLimitPaper_ne_true_limit {L x : ℝ} (hL : 0 < L) (alpha : ℕ)
    (hx : x ∈ Set.Ioo 0 L) (hcos : Real.cos (Real.pi * (alpha : ℝ) * x / L) ≠ 0) :
    iswOffDiagAsympLimitPaper L alpha x ≠ iswOffDiagAsympLimitTrue L alpha x ∧
      ¬ Tendsto (fun n : ℕ ↦ iswOffDiagAsymp L n alpha x) atTop
          (𝓝 ((iswOffDiagAsympLimitPaper L alpha x : ℝ) : ℂ)) := by
  have htrue_ne : iswOffDiagAsympLimitTrue L alpha x ≠ 0 := by
    rw [iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside x),
      heaviside_box_eq_one hx.1 hx.2, mul_one]
    exact mul_ne_zero (one_div_ne_zero hL.ne') hcos
  have hne : iswOffDiagAsympLimitPaper L alpha x ≠ iswOffDiagAsympLimitTrue L alpha x := by
    rw [iswOffDiagAsympLimitPaper_eq_two_mul_true]
    intro h
    apply htrue_ne
    linarith
  refine ⟨hne, ?_⟩
  intro hlim
  have hC := tendsto_nhds_unique hlim (tendsto_iswOffDiagAsymp_Ioo hL alpha hx)
  exact hne (Complex.ofReal_injective hC)

/-- Concrete witness refuting Eq. (511) at `alpha = 1`, `x = L / 4`. -/
theorem iswOffDiagAsympLimitPaper_ne_true_limit_witness {L : ℝ} (hL : 0 < L) :
    iswOffDiagAsympLimitPaper L 1 (L / 4) ≠ iswOffDiagAsympLimitTrue L 1 (L / 4) ∧
      ¬ Tendsto (fun n : ℕ ↦ iswOffDiagAsymp L n 1 (L / 4)) atTop
          (𝓝 ((iswOffDiagAsympLimitPaper L 1 (L / 4) : ℝ) : ℂ)) := by
  have hx : L / 4 ∈ Set.Ioo 0 L := ⟨by linarith, by linarith⟩
  have hcos : Real.cos (Real.pi * ((1 : ℕ) : ℝ) * (L / 4) / L) ≠ 0 := by
    have harg : Real.pi * ((1 : ℕ) : ℝ) * (L / 4) / L = Real.pi / 4 := by
      push_cast; field_simp [hL.ne']
    rw [harg, Real.cos_pi_div_four]
    positivity
  exact iswOffDiagAsympLimitPaper_ne_true_limit hL 1 hx hcos

/-- Local spatial average of `iswOffDiagQPD` over `[x - ε_n, x + ε_n]` (Eq. 340–347) converges
to `iswOffDiagAsympLimitTrue` (`(1 / L) cos(π α x / L)`) whenever `ε_n > 0`, `ε_n → 0`, and
`n * ε_n → ∞`. -/
lemma tendsto_iswOffDiagQPD_localAverage {L x : ℝ} (hL : 0 < L) (alpha : ℕ)
    (hx : x ∈ Set.Ioo 0 L) {eps : ℕ → ℝ} (heps_pos : ∀ n : ℕ, 0 < eps n)
    (heps_zero : Tendsto eps atTop (𝓝 0))
    (hn_eps : Tendsto (fun n : ℕ ↦ (n : ℝ) * eps n) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦
        (1 / (2 * eps n)) * ∫ y in (x - eps n)..(x + eps n), iswOffDiagQPD L n alpha y)
      atTop (𝓝 (iswOffDiagAsympLimitTrue L alpha x)) := by
  let g : ℝ → ℝ := fun y ↦ (1 / L) * Real.cos (Real.pi * (alpha : ℝ) * y / L)
  have hg_true : g x = iswOffDiagAsympLimitTrue L alpha x := by
    rw [iswOffDiagAsympLimitTrue_def, mul_assoc _ (heaviside x),
      heaviside_box_eq_one hx.1 hx.2, mul_one]
  have hg_avg :
      Tendsto
        (fun n : ℕ ↦ (1 / (2 * eps n)) * ∫ y in (x - eps n)..(x + eps n), g y)
        atTop (𝓝 (g x)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hg_cont : ContinuousAt g x := by dsimp [g]; fun_prop
    rcases Metric.continuousAt_iff.mp hg_cont (δ / 2) (half_pos hδ) with ⟨η, hη, hη_ball⟩
    rcases (Metric.tendsto_atTop.mp heps_zero) η hη with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have heps_n : eps n < η := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (heps_pos n)] at this
    have hle : x - eps n ≤ x + eps n := by linarith [heps_pos n]
    have hconst : (1 / (2 * eps n)) * ∫ _ in (x - eps n)..(x + eps n), g x = g x := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hne : eps n ≠ 0 := (heps_pos n).ne'
      field_simp [hne]
      ring
    have hint_g : IntervalIntegrable g volume (x - eps n) (x + eps n) :=
      (by dsimp [g]; fun_prop : Continuous g).intervalIntegrable _ _
    rw [Real.dist_eq, ← hconst, ← mul_sub, ← intervalIntegral.integral_sub hint_g
      intervalIntegrable_const, abs_mul, abs_of_pos (one_div_pos.mpr (by linarith [heps_pos n]))]
    have hnorm :
        |∫ y in (x - eps n)..(x + eps n), (g y - g x)| ≤
          ∫ y in (x - eps n)..(x + eps n), (δ / 2 : ℝ) := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm
        (a := x - eps n) (b := x + eps n) (μ := volume) (f := fun y ↦ g y - g x) hle
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (intervalIntegral.integral_mono_on hle
        (hint_g.sub intervalIntegrable_const).norm intervalIntegrable_const fun y hy ↦ ?_)
      have hy_dist : dist y x < η := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      exact le_of_lt (by simpa [Real.norm_eq_abs, Real.dist_eq] using hη_ball hy_dist)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hnorm
    have hmul :
        1 / (2 * eps n) * |∫ y in (x - eps n)..(x + eps n), (g y - g x)| ≤
          1 / (2 * eps n) * ((x + eps n - (x - eps n)) * (δ / 2)) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity [heps_pos n])
    have hsimp : 1 / (2 * eps n) * ((x + eps n - (x - eps n)) * (δ / 2)) = δ / 2 := by
      have hne : eps n ≠ 0 := (heps_pos n).ne'
      field_simp [hne]; ring
    linarith
  have hosc :
      Tendsto
        (fun n : ℕ ↦
          (1 / (2 * eps n)) *
            ∫ y in (x - eps n)..(x + eps n),
              (1 / L) * Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * y / L))
        atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * eps n)
        atTop atTop := by
      have hge : ∀ n : ℕ,
          2 * Real.pi * ((n : ℝ) * eps n) ≤
            Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * eps n := by
        intro n
        have hsub :
            Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * eps n -
              2 * Real.pi * ((n : ℝ) * eps n) =
              Real.pi * (alpha : ℝ) * eps n := by ring
        rw [← sub_nonneg, hsub]
        positivity [heps_pos n]
      exact Filter.tendsto_atTop_mono hge (hn_eps.const_mul_atTop (by positivity))
    have hbound_lim :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * eps n))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    let k : ℝ := Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) / L
    have hkpos : 0 < k := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp [k]; positivity
    have hderiv : ∀ y ∈ uIcc (x - eps n) (x + eps n),
        HasDerivAt (fun t : ℝ ↦ Real.sin (k * t) / k)
          (Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * y / L)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ k * t) k y := by
        simpa using (hasDerivAt_id y).const_mul k
      have h2 := ((Real.hasDerivAt_sin (k * y)).comp y h1).div_const k
      refine h2.congr_deriv ?_
      have hky : k * y = Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * y / L := by dsimp [k]; ring
      rw [hky]
      field_simp [hkpos.ne']
    have hint :
        IntervalIntegrable
          (fun y : ℝ ↦ Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * y / L))
          volume (x - eps n) (x + eps n) :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.norm_eq_abs]
    have habs_sin :
        |Real.sin (k * (x + eps n)) / k - Real.sin (k * (x - eps n)) / k| ≤ 2 / k := by
      rw [← sub_div, abs_div, abs_of_pos hkpos]
      refine div_le_div_of_nonneg_right ?_ hkpos.le
      calc
        |Real.sin (k * (x + eps n)) - Real.sin (k * (x - eps n))|
          ≤ |Real.sin (k * (x + eps n))| + |Real.sin (k * (x - eps n))| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    have hcalc :
        |1 / (2 * eps n) *
            ((1 / L) * (Real.sin (k * (x + eps n)) / k - Real.sin (k * (x - eps n)) / k))| =
          (1 / (2 * eps n * L)) *
            |Real.sin (k * (x + eps n)) / k - Real.sin (k * (x - eps n)) / k| := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (by linarith [heps_pos n])),
        abs_of_pos (one_div_pos.mpr hL)]
      ring
    rw [hcalc]
    refine (mul_le_mul_of_nonneg_left habs_sin (by positivity [heps_pos n])).trans_eq ?_
    dsimp [k]
    field_simp [hL.ne', Real.pi_ne_zero, (heps_pos n).ne']
  have hdiff_lim :
      Tendsto
        (fun n : ℕ ↦
          (1 / (2 * eps n)) * (∫ y in (x - eps n)..(x + eps n), g y) -
            (1 / (2 * eps n)) *
              ∫ y in (x - eps n)..(x + eps n),
                (1 / L) * Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * y / L))
        atTop (𝓝 (iswOffDiagAsympLimitTrue L alpha x)) := by
    rw [← hg_true]
    have hsub := hg_avg.sub hosc
    rw [sub_zero] at hsub
    exact hsub
  refine hdiff_lim.congr' ?_
  have hev_box : ∀ᶠ n : ℕ in atTop, 0 < x - eps n ∧ x + eps n < L := by
    let δ : ℝ := min x (L - x)
    have hδ : 0 < δ := lt_min hx.1 (sub_pos.mpr hx.2)
    rcases Metric.tendsto_atTop.mp heps_zero δ hδ with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have heps_lt : eps n < δ := by
      have hdist := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (heps_pos n)] at hdist
    exact ⟨by linarith [heps_lt.trans_le (min_le_left x (L - x))],
      by linarith [heps_lt.trans_le (min_le_right x (L - x))]⟩
  filter_upwards [hev_box] with n ⟨hxlo, hxhi⟩
  have hcongr :
      ∫ y in (x - eps n)..(x + eps n), iswOffDiagQPD L n alpha y =
        ∫ y in (x - eps n)..(x + eps n),
          (g y - (1 / L) * Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * y / L)) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith [heps_pos n])] at hy
    rw [iswOffDiagQPD_eq_cos_sub_cos (hxlo.trans_le hy.1) (hy.2.trans_lt hxhi) n alpha]
    dsimp [g]; ring
  have hint1 : IntervalIntegrable g volume (x - eps n) (x + eps n) :=
    (by dsimp [g]; fun_prop : Continuous g).intervalIntegrable _ _
  have hint2 :
      IntervalIntegrable
        (fun y : ℝ ↦ (1 / L) * Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * y / L))
        volume (x - eps n) (x + eps n) :=
    (by fun_prop :
      Continuous fun y : ℝ ↦
        (1 / L) * Real.cos (Real.pi * (2 * (n : ℝ) + (alpha : ℝ)) * y / L)).intervalIntegrable
      _ _
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2]
  ring

/-- With the concrete scale `ε_n = 1 / √(n + 1)`, the local average of `iswOffDiagQPD` does not
converge to `iswOffDiagAsympLimitPaper` whenever `cos(π α x / L) ≠ 0`. -/
theorem iswOffDiagQPD_localAverage_ne_paperLimit {L x : ℝ} (hL : 0 < L) (alpha : ℕ)
    (hx : x ∈ Set.Ioo 0 L) (hcos : Real.cos (Real.pi * (alpha : ℝ) * x / L) ≠ 0) :
    ¬ Tendsto
        (fun n : ℕ ↦
          (1 / (2 * (1 / Real.sqrt ((n : ℝ) + 1)))) *
            ∫ y in (x - 1 / Real.sqrt ((n : ℝ) + 1))..(x + 1 / Real.sqrt ((n : ℝ) + 1)),
              iswOffDiagQPD L n alpha y)
        atTop (𝓝 (iswOffDiagAsympLimitPaper L alpha x)) := by
  let eps : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ((n : ℝ) + 1)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heps_zero : Tendsto eps atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt
  have hn_eps : Tendsto (fun n : ℕ ↦ (n : ℝ) * eps n) atTop atTop := by
    have hge : ∀ n : ℕ, 1 ≤ n → Real.sqrt ((n : ℝ) + 1) / 2 ≤ (n : ℝ) * eps n := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsq : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      dsimp [eps]
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) hsq, Real.mul_self_sqrt (by positivity)]
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1) / 2) atTop atTop :=
      hsqrt.atTop_div_const (by norm_num)
    exact Filter.tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono hge) hlim
  have htrue := tendsto_iswOffDiagQPD_localAverage hL alpha hx heps_pos heps_zero hn_eps
  intro hpaper
  have hne := (iswOffDiagAsympLimitPaper_ne_true_limit hL alpha hx hcos).1
  exact hne (tendsto_nhds_unique hpaper htrue)

/-- Disproof of the "envelope" claim for `iswOffDiagAsympLimitPaper` (Fig. `AsympNDTerms` /
Eq. 511): at `n = 1`, `alpha = 1`, `x = 2L / 3`, `|ρ_1^qm(x)| = 3/(2L) > 1/L = |ρ_1^paper(x)|`. -/
theorem iswOffDiagQPD_exceeds_paperEnvelope_at_one {L : ℝ} (hL : 0 < L) :
    |iswOffDiagQPD L 1 1 (2 * L / 3)| = 3 / (2 * L) ∧
      |iswOffDiagAsympLimitPaper L 1 (2 * L / 3)| = 1 / L ∧
      |iswOffDiagAsympLimitPaper L 1 (2 * L / 3)| < |iswOffDiagQPD L 1 1 (2 * L / 3)| := by
  have hx0 : 0 < 2 * L / 3 := by linarith
  have hxL : 2 * L / 3 < L := by linarith
  have harg1 : Real.pi * ((1 : ℕ) : ℝ) * (2 * L / 3) / L = 2 * Real.pi / 3 := by
    push_cast; field_simp [hL.ne']
  have harg2 : Real.pi * (2 * ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (2 * L / 3) / L = 2 * Real.pi := by
    push_cast; field_simp [hL.ne']; ring
  have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have hsplit : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hsplit, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hqm : iswOffDiagQPD L 1 1 (2 * L / 3) = -(3 / (2 * L)) := by
    rw [iswOffDiagQPD_eq_cos_sub_cos hx0 hxL 1 1, harg1, harg2, hcos23, Real.cos_two_pi]
    ring
  have hpap : iswOffDiagAsympLimitPaper L 1 (2 * L / 3) = -(1 / L) := by
    rw [iswOffDiagAsympLimitPaper_def, mul_assoc _ (heaviside _),
      heaviside_box_eq_one hx0 hxL, mul_one, harg1, hcos23]
    ring
  have hqm_abs : |iswOffDiagQPD L 1 1 (2 * L / 3)| = 3 / (2 * L) := by
    rw [hqm, abs_neg, abs_of_pos (by positivity)]
  have hpap_abs : |iswOffDiagAsympLimitPaper L 1 (2 * L / 3)| = 1 / L := by
    rw [hpap, abs_neg, abs_of_pos (by positivity)]
  refine ⟨hqm_abs, hpap_abs, ?_⟩
  rw [hqm_abs, hpap_abs]
  have h2L : 0 < 2 * L := by positivity
  rw [show (1 : ℝ) / L = 2 / (2 * L) by ring]
  exact div_lt_div_of_pos_right (by norm_num) h2L

/-- Large-`n` disproof of the "envelope" claim for `iswOffDiagAsympLimitPaper`: for every
`m ≥ 1`, taking `n = 2m`, `alpha = 1`, and `x = (2m / (4m + 1)) * L ∈ (0, L)` gives
`|ρ_1^paper(x)| < |ρ_1^qm(x)|`. -/
theorem iswOffDiagQPD_exceeds_paperEnvelope_even {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    let x : ℝ := (2 * (m : ℝ) / (4 * (m : ℝ) + 1)) * L
    x ∈ Set.Ioo 0 L ∧ |iswOffDiagAsympLimitPaper L 1 x| < |iswOffDiagQPD L (2 * m) 1 x| := by
  intro x
  have hmpos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) < 4 * (m : ℝ) + 1 := by linarith
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hxL : x < L := by
    dsimp [x]
    calc
      2 * (m : ℝ) / (4 * (m : ℝ) + 1) * L < 1 * L := by
        refine mul_lt_mul_of_pos_right ?_ hL
        rw [div_lt_one hden]; linarith
      _ = L := one_mul L
  refine ⟨⟨hx0, hxL⟩, ?_⟩
  have harg1 :
      Real.pi * ((1 : ℕ) : ℝ) * x / L = Real.pi / 2 - Real.pi / (8 * (m : ℝ) + 2) := by
    dsimp [x]; push_cast; field_simp [hL.ne', hden.ne']; ring
  have harg2 :
      Real.pi * (2 * ((2 * m : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * x / L = ((2 * m : ℕ) : ℝ) * Real.pi := by
    dsimp [x]; push_cast; field_simp [hL.ne', hden.ne']; ring
  have hcos1 : Real.cos (Real.pi * ((1 : ℕ) : ℝ) * x / L) =
      Real.sin (Real.pi / (8 * (m : ℝ) + 2)) := by
    rw [harg1, Real.cos_pi_div_two_sub]
  have hcos2 : Real.cos (Real.pi * (2 * ((2 * m : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * x / L) = 1 := by
    rw [harg2, show ((2 * m : ℕ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_two_pi]
  have hθ_pos : 0 < Real.pi / (8 * (m : ℝ) + 2) := by positivity [Real.pi_pos]
  have hθ_lt : Real.pi / (8 * (m : ℝ) + 2) < 1 / 3 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hden2 : (10 : ℝ) ≤ 8 * (m : ℝ) + 2 := by linarith
    calc
      Real.pi / (8 * (m : ℝ) + 2) < 3.15 / (8 * (m : ℝ) + 2) :=
        div_lt_div_of_pos_right hpi (by positivity)
      _ ≤ 3.15 / 10 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden2
      _ < 1 / 3 := by norm_num
  have hsin_pos : 0 < Real.sin (Real.pi / (8 * (m : ℝ) + 2)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_lt.trans (by linarith [Real.two_le_pi]))
  have hsin_lt : Real.sin (Real.pi / (8 * (m : ℝ) + 2)) < 1 / 3 :=
    (Real.sin_le hθ_pos.le).trans_lt hθ_lt
  have hqm :
      |iswOffDiagQPD L (2 * m) 1 x| =
        (1 / L) * (1 - Real.sin (Real.pi / (8 * (m : ℝ) + 2))) := by
    rw [iswOffDiagQPD_eq_cos_sub_cos hx0 hxL (2 * m) 1, hcos1, hcos2, abs_mul,
      abs_of_pos (one_div_pos.mpr hL)]
    have hnonpos : Real.sin (Real.pi / (8 * (m : ℝ) + 2)) - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos, neg_sub]
  have hpap :
      |iswOffDiagAsympLimitPaper L 1 x| =
        (2 / L) * Real.sin (Real.pi / (8 * (m : ℝ) + 2)) := by
    rw [iswOffDiagAsympLimitPaper_def, mul_assoc _ (heaviside x),
      heaviside_box_eq_one hx0 hxL, mul_one, hcos1, abs_mul,
      abs_of_pos (div_pos two_pos hL), abs_of_pos hsin_pos]
  rw [hqm, hpap, show (2 / L) * Real.sin (Real.pi / (8 * (m : ℝ) + 2)) =
    (1 / L) * (2 * Real.sin (Real.pi / (8 * (m : ℝ) + 2))) by ring]
  have hsin3 :
      2 * Real.sin (Real.pi / (8 * (m : ℝ) + 2)) < 1 - Real.sin (Real.pi / (8 * (m : ℝ) + 2)) := by
    linarith
  exact mul_lt_mul_of_pos_left hsin3 (one_div_pos.mpr hL)

/-! ### Relative Energy Spacing (Eq. 531) -/

/-- Exact relative energy spacing `|E_{n+α} - E_n| / E_n = 2 α / n + (α / n)²` (Eq. 531). -/
lemma iswEnergy_rel_spacing {m hbar L : ℝ} (hm : 0 < m) (hhbar : 0 < hbar) (hL : 0 < L)
    {n : ℕ} (hn : 1 ≤ n) (alpha : ℕ) :
    |iswEnergy m hbar L (n + alpha) - iswEnergy m hbar L n| / iswEnergy m hbar L n =
      2 * (alpha : ℝ) / (n : ℝ) + ((alpha : ℝ) / (n : ℝ)) ^ 2 := by
  rw [iswEnergy_def, iswEnergy_def]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hE_pos : 0 < (n : ℝ) ^ 2 * Real.pi ^ 2 * hbar ^ 2 / (2 * m * L ^ 2) := by positivity
  have hnonneg :
      0 ≤ ((n + alpha : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * hbar ^ 2 / (2 * m * L ^ 2) -
        (n : ℝ) ^ 2 * Real.pi ^ 2 * hbar ^ 2 / (2 * m * L ^ 2) := by
    have hle : (n : ℝ) ^ 2 ≤ ((n + alpha : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [(Nat.cast_nonneg alpha : (0 : ℝ) ≤ (alpha : ℝ))]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))
      (by positivity))
  rw [abs_of_nonneg hnonneg]
  push_cast
  field_simp [hnpos.ne', hE_pos.ne', hm.ne', hhbar.ne', hL.ne', Real.pi_ne_zero]
  ring

/-- For fixed `alpha`, the relative energy spacing `|E_{n+α} - E_n| / E_n → 0` as `n → ∞`. -/
lemma tendsto_iswEnergy_rel_spacing {m hbar L : ℝ} (hm : 0 < m) (hhbar : 0 < hbar) (hL : 0 < L)
    (alpha : ℕ) :
    Tendsto
      (fun n : ℕ ↦ |iswEnergy m hbar L (n + alpha) - iswEnergy m hbar L n| / iswEnergy m hbar L n)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ 2 * (alpha : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ ((alpha : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  have hsum :
      Tendsto (fun n : ℕ ↦ 2 * (alpha : ℝ) / (n : ℝ) + ((alpha : ℝ) / (n : ℝ)) ^ 2)
        atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (iswEnergy_rel_spacing hm hhbar hL hn alpha).symm

end Papers.arxiv_2605_16518
