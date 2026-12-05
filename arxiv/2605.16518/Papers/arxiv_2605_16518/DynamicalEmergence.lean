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
public import Papers.arxiv_2605_16518.FormalismAndEigenstates
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Dynamical Correspondence and Position Expectation Values (`arxiv-2605.16518`, Section 6)

Formalizes Section 6 (`Sec:Time`, Eq. 671–735) of
Cañas–Bonilla–Bernal–Martín-Ruiz (`arXiv:2605.16518v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), including:

* Exact position expectation values on diagonal eigenstates (`L / 2`, Eq. 684) and off-diagonal
  interference densities `iswOffDiagQPD` (Eq. 688–689), proving the `n → ∞` limit has prefactor
  `1` rather than `2`.
* Exact `n → ∞` limit of the time-dependent position expectation value of the equiprobable
  superposition under the semiclassical time scaling `t_n = (m L v_cl / (π ℏ n)) t` (Eq. 671–678,
  703, 707), yielding `correctedTimeExpectation`.
* Half-period reflection identity and exact Fourier cosine series of the classical triangular
  trajectory `classicalPosition` (Eq. 711, line 719).
* Convergence of both `gaussianTimeExpectation` (Eq. 734) and `correctedTimeExpectation` (repaired
  Eq. 696) to `L - classicalPosition L vcl t = classicalPosition L vcl (t + L / vcl)`, together
  with the Case-2 refutation showing literal `paperTimeExpectation` (Eq. 696) converges to
  `3 L / 2 - 2 classicalPosition L vcl t` and exits `[0, L]` at `t = 0`.
-/

public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2605_16518

/-! ### Position Expectation on Diagonal and Off-Diagonal Densities (Eq. 684–689) -/

private lemma integral_eq_of_mem_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E} (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton b)] with x hxb hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact hfg x ⟨hmem.1, lt_of_le_of_ne hmem.2 (by simpa using hxb)⟩

private lemma integral_x_mul_cos_nat_pi_div {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..L, x * Real.cos (Real.pi * (m : ℝ) * x / L) =
      L ^ 2 * ((-1 : ℝ) ^ m - 1) / (Real.pi ^ 2 * (m : ℝ) ^ 2) := by
  let c : ℝ := Real.pi * (m : ℝ) / L
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc : c ≠ 0 := by positivity
  have hint :
      IntervalIntegrable (fun x : ℝ ↦ x * Real.cos (Real.pi * (m : ℝ) * x / L)) volume 0 L :=
    (continuous_id.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable 0 L
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ ↦ t * Real.sin (c * t) / c + Real.cos (c * t) / c ^ 2)
        (x * Real.cos (Real.pi * (m : ℝ) * x / L)) x := by
    intro x _
    have hcx_deriv : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hsin : HasDerivAt (fun t : ℝ ↦ t * Real.sin (c * t) / c)
        ((1 * Real.sin (c * x) + x * (Real.cos (c * x) * c)) / c) x :=
      ((hasDerivAt_id x).mul ((Real.hasDerivAt_sin (c * x)).comp x hcx_deriv)).div_const c
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (c * t) / c ^ 2)
        ((-Real.sin (c * x) * c) / c ^ 2) x :=
      (((Real.hasDerivAt_cos (c * x)).comp x hcx_deriv)).div_const (c ^ 2)
    refine (hsin.add hcos).congr_deriv ?_
    have harg : c * x = Real.pi * (m : ℝ) * x / L := by dsimp [c]; ring
    rw [harg]
    field_simp [hc]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hcL : c * L = (m : ℝ) * Real.pi := by dsimp [c]; field_simp [hL.ne']
  simp only [hcL, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, Real.sin_zero,
    Real.cos_zero, zero_div, zero_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp [c]
  field_simp [hL.ne', hm_pos.ne', hpi]

/-- Position expectation value on any diagonal ISW eigenstate `ρ_k^qm` (`k ≥ 1`) equals `L / 2`
(Eq. (684)). -/
theorem iswDiagonalQPD_expectation_x {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..L, x * iswDiagonalQPD L k x = L / 2 := by
  have hcongr :
      ∫ x in (0 : ℝ)..L, x * iswDiagonalQPD L k x =
        ∫ x in (0 : ℝ)..L,
          ((1 / L) * x -
            (1 / L) * (x * Real.cos (Real.pi * ((2 * k : ℕ) : ℝ) * x / L))) := by
    refine integral_eq_of_mem_Ioo hL.le fun x hx ↦ ?_
    rw [iswDiagonalQPD_eq_half_sub_cos hL hx k]
    have harg : 2 * (k : ℝ) * Real.pi * x / L = Real.pi * ((2 * k : ℕ) : ℝ) * x / L := by
      push_cast; ring
    rw [harg]
    ring
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 / L) * x) volume 0 L :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 L
  have hint2 :
      IntervalIntegrable
        (fun x : ℝ ↦ (1 / L) * (x * Real.cos (Real.pi * ((2 * k : ℕ) : ℝ) * x / L)))
        volume 0 L :=
    (continuous_const.mul
      (continuous_id.mul (Real.continuous_cos.comp (by fun_prop)))).intervalIntegrable 0 L
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id,
    integral_x_mul_cos_nat_pi_div hL (m := 2 * k) (by omega)]
  have heven : (-1 : ℝ) ^ (2 * k) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  rw [heven]
  field_simp [hL.ne']
  ring

private lemma iswOffDiagQPD_eq_cos_sub_cos_aux {L x : ℝ} (hx0 : 0 < x) (hxL : x < L)
    (n alpha : ℕ) :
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

/-- Exact position expectation value of the off-diagonal interference density `ρ_α^qm(x)` on
`[0, L]` for `alpha ≥ 1` (Eq. (688)–(689)). -/
theorem iswOffDiagQPD_expectation_x {L : ℝ} (hL : 0 < L) (n : ℕ) {alpha : ℕ} (halpha : 1 ≤ alpha) :
    ∫ x in (0 : ℝ)..L, x * iswOffDiagQPD L n alpha x =
      L * ((-1 : ℝ) ^ alpha - 1) / (Real.pi ^ 2 * (alpha : ℝ) ^ 2) -
        L * ((-1 : ℝ) ^ (2 * n + alpha) - 1) /
          (Real.pi ^ 2 * ((2 * n + alpha : ℕ) : ℝ) ^ 2) := by
  have hcongr :
      ∫ x in (0 : ℝ)..L, x * iswOffDiagQPD L n alpha x =
        ∫ x in (0 : ℝ)..L,
          ((1 / L) * (x * Real.cos (Real.pi * (alpha : ℝ) * x / L)) -
            (1 / L) *
              (x * Real.cos (Real.pi * ((2 * n + alpha : ℕ) : ℝ) * x / L))) := by
    refine integral_eq_of_mem_Ioo hL.le fun x hx ↦ ?_
    rw [iswOffDiagQPD_eq_cos_sub_cos_aux hx.1 hx.2 n alpha]
    push_cast
    ring
  have hint1 :
      IntervalIntegrable
        (fun x : ℝ ↦ (1 / L) * (x * Real.cos (Real.pi * (alpha : ℝ) * x / L))) volume 0 L :=
    (continuous_const.mul
      (continuous_id.mul (Real.continuous_cos.comp (by fun_prop)))).intervalIntegrable 0 L
  have hint2 :
      IntervalIntegrable
        (fun x : ℝ ↦
          (1 / L) * (x * Real.cos (Real.pi * ((2 * n + alpha : ℕ) : ℝ) * x / L)))
        volume 0 L :=
    (continuous_const.mul
      (continuous_id.mul (Real.continuous_cos.comp (by fun_prop)))).intervalIntegrable 0 L
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_x_mul_cos_nat_pi_div hL halpha,
    integral_x_mul_cos_nat_pi_div hL (m := 2 * n + alpha) (by omega)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha0 : (alpha : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2na0 : ((2 * n + alpha : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hL.ne', hpi, ha0, h2na0]

/-- As `n → ∞`, the off-diagonal position matrix element converges to
`L * ((-1)^α - 1) / (π² α²)` (prefactor `1`, whereas Eq. (689) wrote `2` due to Eq. (511)). -/
theorem tendsto_iswOffDiagQPD_expectation_x {L : ℝ} (hL : 0 < L) {alpha : ℕ} (halpha : 1 ≤ alpha) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..L, x * iswOffDiagQPD L n alpha x) atTop
      (𝓝 (L * ((-1 : ℝ) ^ alpha - 1) / (Real.pi ^ 2 * (alpha : ℝ) ^ 2))) := by
  have hden :
      Tendsto (fun n : ℕ ↦ Real.pi ^ 2 * ((2 * n + alpha : ℕ) : ℝ) ^ 2) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ ((2 * n + alpha : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + (alpha : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
      exact h1.congr fun n ↦ by push_cast; ring
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin |>.const_mul_atTop (by positivity)
  have hbound :
      Tendsto (fun n : ℕ ↦ (2 * L) / (Real.pi ^ 2 * ((2 * n + alpha : ℕ) : ℝ) ^ 2))
        atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have htail :
      Tendsto
        (fun n : ℕ ↦
          L * ((-1 : ℝ) ^ (2 * n + alpha) - 1) /
            (Real.pi ^ 2 * ((2 * n + alpha : ℕ) : ℝ) ^ 2))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards with n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hL]
    have hd_pos : 0 < Real.pi ^ 2 * ((2 * n + alpha : ℕ) : ℝ) ^ 2 := by positivity
    rw [abs_of_pos hd_pos]
    have hnum : |(-1 : ℝ) ^ (2 * n + alpha) - 1| ≤ 2 := by
      calc |(-1 : ℝ) ^ (2 * n + alpha) - 1|
          ≤ |(-1 : ℝ) ^ (2 * n + alpha)| + |(1 : ℝ)| := abs_sub _ _
        _ = 2 := by rw [abs_pow, abs_neg, abs_one, one_pow]; norm_num
    exact div_le_div_of_nonneg_right (by nlinarith) hd_pos.le
  have hlim :=
    (tendsto_const_nhds (x := L * ((-1 : ℝ) ^ alpha - 1) / (Real.pi ^ 2 * (alpha : ℝ) ^ 2))).sub
      htail
  rw [sub_zero] at hlim
  exact hlim.congr fun n ↦ (iswOffDiagQPD_expectation_x hL n halpha).symm

/-! ### Exact Time-Dependent Position Expectation and `n → ∞` Limit (Eq. 671–707) -/

private lemma intervalIntegrable_x_mul_eigenfn_prod {L : ℝ} (hL : 0 < L) (k₁ k₂ : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x * (iswEigenfn L k₁ x * iswEigenfn L k₂ x)) volume 0 L := by
  let g : ℝ → ℝ :=
    fun x ↦ x * ((2 / L) * Real.sin ((k₁ : ℝ) * Real.pi * x / L) *
      Real.sin ((k₂ : ℝ) * Real.pi * x / L))
  have hcg : Continuous g := by dsimp [g]; fun_prop
  have hg : IntervalIntegrable g volume 0 L := hcg.intervalIntegrable 0 L
  refine hg.congr_uIoo fun x hx ↦ ?_
  rw [Set.uIoo, min_eq_left hL.le, max_eq_right hL.le] at hx
  have hx0 : 0 < x := hx.1
  have hxL : x < L := hx.2
  dsimp [g]
  rw [iswEigenfn_of_mem_Ioo hx0 hxL k₁, iswEigenfn_of_mem_Ioo hx0 hxL k₂]
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
    Real.mul_self_sqrt (by positivity)
  calc
    x * (2 / L * Real.sin ((k₁ : ℝ) * Real.pi * x / L) *
        Real.sin ((k₂ : ℝ) * Real.pi * x / L))
      = x * ((Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          Real.sin ((k₁ : ℝ) * Real.pi * x / L) *
          Real.sin ((k₂ : ℝ) * Real.pi * x / L)) := by rw [hsq]
    _ = x * (Real.sqrt (2 / L) * Real.sin ((k₁ : ℝ) * Real.pi * x / L) *
          (Real.sqrt (2 / L) * Real.sin ((k₂ : ℝ) * Real.pi * x / L))) := by ring

private lemma normSq_equiprobSuperpositionTime_eq
    (m hbar L : ℝ) (n Delta : ℕ) (t x : ℝ) :
    Complex.normSq (equiprobSuperpositionTime m hbar L n Delta t x) =
      (1 / (2 * (Delta : ℝ) + 1)) *
        ∑ j ∈ Finset.range (2 * Delta + 1),
          ∑ j' ∈ Finset.range (2 * Delta + 1),
            Real.cos ((iswEnergy m hbar L (n - Delta + j) -
                iswEnergy m hbar L (n - Delta + j')) * t / hbar) *
              (iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j') x) := by
  let a : ℕ → ℂ := fun j ↦
    Complex.exp (-Complex.I * ((iswEnergy m hbar L (n - Delta + j) * t / hbar : ℝ) : ℂ)) *
      (iswEigenfn L (n - Delta + j) x : ℂ)
  rw [equiprobSuperpositionTime_def]
  have hpref :
      (1 / (Real.sqrt (2 * (Delta : ℝ) + 1) : ℂ)) =
        ((1 / Real.sqrt (2 * (Delta : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hpref, Complex.normSq_mul, Complex.normSq_ofReal]
  have hsq :
      (1 / Real.sqrt (2 * (Delta : ℝ) + 1)) * (1 / Real.sqrt (2 * (Delta : ℝ) + 1)) =
        1 / (2 * (Delta : ℝ) + 1) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  rw [hsq]
  congr 1
  have hnormSq :
      Complex.normSq (∑ j ∈ Finset.range (2 * Delta + 1), a j) =
        ((∑ j ∈ Finset.range (2 * Delta + 1), a j) *
          starRingEnd ℂ (∑ j ∈ Finset.range (2 * Delta + 1), a j)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [hnormSq, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  dsimp [a]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj_arg :
      starRingEnd ℂ
          (-Complex.I * ((iswEnergy m hbar L (n - Delta + j') * t / hbar : ℝ) : ℂ)) =
        Complex.I * ((iswEnergy m hbar L (n - Delta + j') * t / hbar : ℝ) : ℂ) := by
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [hconj_arg]
  have hprod :
      Complex.exp (-Complex.I * ((iswEnergy m hbar L (n - Delta + j) * t / hbar : ℝ) : ℂ)) *
          (iswEigenfn L (n - Delta + j) x : ℂ) *
        (Complex.exp (Complex.I * ((iswEnergy m hbar L (n - Delta + j') * t / hbar : ℝ) : ℂ)) *
          (iswEigenfn L (n - Delta + j') x : ℂ)) =
        Complex.exp
            ((((-((iswEnergy m hbar L (n - Delta + j) -
                iswEnergy m hbar L (n - Delta + j')) * t / hbar) : ℝ) : ℂ)) * Complex.I) *
          ((iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j') x : ℝ) : ℂ) := by
    have hexp :
        Complex.exp (-Complex.I * ((iswEnergy m hbar L (n - Delta + j) * t / hbar : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((iswEnergy m hbar L (n - Delta + j') * t / hbar : ℝ) : ℂ)) =
          Complex.exp
            ((((-((iswEnergy m hbar L (n - Delta + j) -
                iswEnergy m hbar L (n - Delta + j')) * t / hbar) : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      Complex.exp (-Complex.I * ((iswEnergy m hbar L (n - Delta + j) * t / hbar : ℝ) : ℂ)) *
            (iswEigenfn L (n - Delta + j) x : ℂ) *
          (Complex.exp (Complex.I * ((iswEnergy m hbar L (n - Delta + j') * t / hbar : ℝ) : ℂ)) *
            (iswEigenfn L (n - Delta + j') x : ℂ))
        = (Complex.exp (-Complex.I * ((iswEnergy m hbar L (n - Delta + j) * t / hbar : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((iswEnergy m hbar L (n - Delta + j') * t / hbar : ℝ) : ℂ))) *
          ((iswEigenfn L (n - Delta + j) x : ℂ) * (iswEigenfn L (n - Delta + j') x : ℂ)) := by
            ring
      _ = Complex.exp
            ((((-((iswEnergy m hbar L (n - Delta + j) -
                iswEnergy m hbar L (n - Delta + j')) * t / hbar) : ℝ) : ℂ)) * Complex.I) *
          ((iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j') x : ℝ) : ℂ) := by
            rw [hexp]; push_cast; rfl
  rw [hprod, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, Real.cos_neg]
  ring

private lemma double_sum_split_offdiag (M : ℕ) (f : ℕ → ℕ → ℝ) (hsymm : ∀ j j', f j j' = f j' j) :
    ∑ j ∈ Finset.range M, ∑ j' ∈ Finset.range M, f j j' =
      (∑ j ∈ Finset.range M, f j j) +
        2 * ∑ alpha ∈ Finset.Icc 1 (M - 1), ∑ j ∈ Finset.range (M - alpha), f j (j + alpha) := by
  have hdiag :
      ∑ j ∈ Finset.range M, ∑ j' ∈ Finset.range M, f j j' =
        (∑ j ∈ Finset.range M, f j j) +
          ∑ j ∈ Finset.range M, ∑ j' ∈ (Finset.range M).filter (· ≠ j), f j j' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [add_comm, ← Finset.sum_filter_add_sum_filter_not (Finset.range M) (· ≠ j)]
    congr 1
    have hfilt : (Finset.range M).filter (fun j' ↦ ¬ j' ≠ j) = {j} := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_range, ne_eq, not_not, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.mem_range.mp hj, h⟩⟩
    rw [hfilt, Finset.sum_singleton]
  rw [hdiag]
  congr 1
  have hlt_gt :
      ∑ j ∈ Finset.range M, ∑ j' ∈ (Finset.range M).filter (· ≠ j), f j j' =
        2 * ∑ j ∈ Finset.range M, ∑ j' ∈ (Finset.range M).filter (j < ·), f j j' := by
    have hsplit :
        ∑ j ∈ Finset.range M, ∑ j' ∈ (Finset.range M).filter (· ≠ j), f j j' =
          (∑ j ∈ Finset.range M, ∑ j' ∈ (Finset.range M).filter (j < ·), f j j') +
            ∑ j ∈ Finset.range M, ∑ j' ∈ (Finset.range M).filter (· < j), f j j' := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hunion :
          (Finset.range M).filter (· ≠ j) =
            (Finset.range M).filter (j < ·) ∪ (Finset.range M).filter (· < j) := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_range, ne_eq, Finset.mem_union]
        omega
      have hdisj :
          Disjoint ((Finset.range M).filter (j < ·)) ((Finset.range M).filter (· < j)) := by
        rw [Finset.disjoint_filter]
        intro j' _ h1 h2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hswap :
        ∑ j ∈ Finset.range M, ∑ j' ∈ (Finset.range M).filter (· < j), f j j' =
          ∑ j ∈ Finset.range M, ∑ j' ∈ (Finset.range M).filter (j < ·), f j j' := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; cases h; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq.1, hq.2.1, hq.2.2], rfl⟩
      · intro p _
        exact hsymm p.1 p.2
    rw [hsplit, hswap, two_mul]
  rw [hlt_gt]
  congr 1
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    cases p₁ with
    | mk a₁ b₁ =>
      cases p₂ with
      | mk a₂ b₂ =>
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        obtain ⟨hsub, ha⟩ := h
        subst ha
        have hb : b₁ = b₂ := by omega
        subst hb
        rfl
  · intro q hq
    cases q with
    | mk alpha j =>
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
      refine ⟨⟨j, j + alpha⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
        omega
      · simp only [add_tsub_cancel_left]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
    dsimp only
    rw [Nat.add_sub_of_le hp.2.2.le]

private lemma equiprobSuperpositionTime_expectation_x_eq
    {m hbar L : ℝ} (hL : 0 < L) {n Delta : ℕ} (hn : Delta + 1 ≤ n) (t : ℝ) :
    ∫ x in (0 : ℝ)..L,
        x * Complex.normSq (equiprobSuperpositionTime m hbar L n Delta t x) =
      L / 2 + (2 / (2 * (Delta : ℝ) + 1)) *
        ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
          ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
            Real.cos ((iswEnergy m hbar L (n - Delta + j + alpha) -
                iswEnergy m hbar L (n - Delta + j)) * t / hbar) *
              ∫ x in (0 : ℝ)..L, x * iswOffDiagQPD L (n - Delta + j) alpha x := by
  have hcongr :
      ∫ x in (0 : ℝ)..L,
          x * Complex.normSq (equiprobSuperpositionTime m hbar L n Delta t x) =
        ∫ x in (0 : ℝ)..L,
          (1 / (2 * (Delta : ℝ) + 1)) *
            ∑ j ∈ Finset.range (2 * Delta + 1),
              ∑ j' ∈ Finset.range (2 * Delta + 1),
                Real.cos ((iswEnergy m hbar L (n - Delta + j) -
                    iswEnergy m hbar L (n - Delta + j')) * t / hbar) *
                  (x * (iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j') x)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [normSq_equiprobSuperpositionTime_eq, ← mul_assoc,
      mul_comm x (1 / (2 * (Delta : ℝ) + 1)), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have hsum_inner :
        ∀ j ∈ Finset.range (2 * Delta + 1),
          ∫ x in (0 : ℝ)..L,
              ∑ j' ∈ Finset.range (2 * Delta + 1),
                Real.cos ((iswEnergy m hbar L (n - Delta + j) -
                    iswEnergy m hbar L (n - Delta + j')) * t / hbar) *
                  (x * (iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j') x)) =
            ∑ j' ∈ Finset.range (2 * Delta + 1),
              Real.cos ((iswEnergy m hbar L (n - Delta + j) -
                  iswEnergy m hbar L (n - Delta + j')) * t / hbar) *
                ∫ x in (0 : ℝ)..L,
                  x * (iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j') x) := by
      intro j _
      rw [intervalIntegral.integral_finsetSum
        (fun j' _ ↦ (intervalIntegrable_x_mul_eigenfn_prod hL _ _).const_mul _)]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      exact intervalIntegral.integral_const_mul _ _
    rw [Finset.sum_congr rfl hsum_inner]
    let f : ℕ → ℕ → ℝ := fun j j' ↦
      Real.cos ((iswEnergy m hbar L (n - Delta + j) -
          iswEnergy m hbar L (n - Delta + j')) * t / hbar) *
        ∫ x in (0 : ℝ)..L, x * (iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j') x)
    have hsymm : ∀ j j', f j j' = f j' j := by
      intro j j'
      dsimp [f]
      have hcos :
          Real.cos ((iswEnergy m hbar L (n - Delta + j) -
              iswEnergy m hbar L (n - Delta + j')) * t / hbar) =
            Real.cos ((iswEnergy m hbar L (n - Delta + j') -
                iswEnergy m hbar L (n - Delta + j)) * t / hbar) := by
        rw [← Real.cos_neg]
        congr 1
        ring
      have hprod :
          (fun x : ℝ ↦ x * (iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j') x)) =
            fun x ↦ x * (iswEigenfn L (n - Delta + j') x * iswEigenfn L (n - Delta + j) x) := by
        ext x; ring
      rw [hcos, hprod]
    have hsplit := double_sum_split_offdiag (2 * Delta + 1) f hsymm
    rw [Nat.add_sub_cancel] at hsplit
    change (1 / (2 * (Delta : ℝ) + 1)) *
        ∑ j ∈ Finset.range (2 * Delta + 1), ∑ j' ∈ Finset.range (2 * Delta + 1), f j j' = _
    rw [hsplit]
    have hdiag_sum : ∑ j ∈ Finset.range (2 * Delta + 1), f j j =
      (2 * (Delta : ℝ) + 1) * (L / 2) := by
      have hterm : ∀ j ∈ Finset.range (2 * Delta + 1), f j j = L / 2 := by
        intro j _
        dsimp [f]
        simp only [sub_self, zero_mul, zero_div, Real.cos_zero, one_mul]
        have hsq :
            (fun x : ℝ ↦ x * (iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j) x)) =
              fun x ↦ x * iswDiagonalQPD L (n - Delta + j) x := by
          ext x; rw [iswDiagonalQPD_def, sq]
        rw [hsq, iswDiagonalQPD_expectation_x hL (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [hdiag_sum, mul_add]
    have hden : 2 * (Delta : ℝ) + 1 ≠ 0 := by positivity
    have hfirst : (1 / (2 * (Delta : ℝ) + 1)) * ((2 * (Delta : ℝ) + 1) * (L / 2)) = L / 2 := by
      field_simp [hden]
    rw [hfirst]
    congr 1
    rw [show (1 / (2 * (Delta : ℝ) + 1)) * (2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
        ∑ j ∈ Finset.range (2 * Delta + 1 - alpha), f j (j + alpha)) =
      (2 / (2 * (Delta : ℝ) + 1)) * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
        ∑ j ∈ Finset.range (2 * Delta + 1 - alpha), f j (j + alpha) by ring]
    congr 1
    refine Finset.sum_congr rfl fun alpha _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    have hcos :
        Real.cos ((iswEnergy m hbar L (n - Delta + j) -
            iswEnergy m hbar L (n - Delta + (j + alpha))) * t / hbar) =
          Real.cos ((iswEnergy m hbar L (n - Delta + j + alpha) -
              iswEnergy m hbar L (n - Delta + j)) * t / hbar) := by
      rw [← Real.cos_neg]
      congr 1
      have hidx : n - Delta + (j + alpha) = n - Delta + j + alpha := by omega
      rw [hidx]
      ring
    have hqpd :
        (fun x : ℝ ↦ x * (iswEigenfn L (n - Delta + j) x *
            iswEigenfn L (n - Delta + (j + alpha)) x)) =
          fun x ↦ x * iswOffDiagQPD L (n - Delta + j) alpha x := by
      ext x
      have hidx : n - Delta + (j + alpha) = n - Delta + j + alpha := by omega
      rw [iswOffDiagQPD_def, hidx]
    rw [hcos, hqpd]
  · intro j _
    have hint_sum :
        IntervalIntegrable
          (∑ j' ∈ Finset.range (2 * Delta + 1), fun x : ℝ ↦
            Real.cos ((iswEnergy m hbar L (n - Delta + j) -
                iswEnergy m hbar L (n - Delta + j')) * t / hbar) *
              (x * (iswEigenfn L (n - Delta + j) x * iswEigenfn L (n - Delta + j') x)))
          volume 0 L :=
      IntervalIntegrable.sum (Finset.range (2 * Delta + 1)) fun j' _ ↦
        (intervalIntegrable_x_mul_eigenfn_prod hL (n - Delta + j) (n - Delta + j')).const_mul _
    refine hint_sum.congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_apply]

private lemma energy_diff_scaled_phase_eq
    {m hbar L vcl t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar) (hL : 0 < L)
    {n Delta j alpha : ℕ} (hn : Delta + 1 ≤ n) :
    (iswEnergy m hbar L (n - Delta + j + alpha) - iswEnergy m hbar L (n - Delta + j)) *
        ((m * L * vcl / (Real.pi * hbar * (n : ℝ))) * t) / hbar =
      dynamicalOmega L vcl t * (alpha : ℝ) *
        (1 + ((alpha : ℝ) - 2 * (Delta : ℝ) + 2 * (j : ℝ)) / (2 * (n : ℝ))) := by
  rw [iswEnergy_def, iswEnergy_def, dynamicalOmega_def]
  have hn_cast : ((n - Delta + j : ℕ) : ℝ) = (n : ℝ) - (Delta : ℝ) + (j : ℝ) := by
    have hle : Delta ≤ n := by omega
    rw [Nat.cast_add, Nat.cast_sub hle]
  have hn_cast' : ((n - Delta + j + alpha : ℕ) : ℝ) =
      (n : ℝ) - (Delta : ℝ) + (j : ℝ) + (alpha : ℝ) := by
    rw [Nat.cast_add, hn_cast]
  rw [hn_cast', hn_cast]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hm.ne', hhbar.ne', hL.ne', hn0, hpi0]
  ring

private lemma tendsto_finset_sum_seq {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- In the high-energy limit `n → ∞` under the semiclassical time scaling
`t_n = (m L v_cl / (π ℏ n)) t` (Eq. (671)–(678), (703), (707)), the exact quantum position
expectation value of the equiprobable superposition converges to `correctedTimeExpectation`. -/
theorem tendsto_equiprobSuperpositionTime_expectation_x
    {m hbar L vcl t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar) (hL : 0 < L) (_hvcl : 0 < vcl)
    (Delta : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ x in (0 : ℝ)..L,
          x * Complex.normSq
            (equiprobSuperpositionTime m hbar L n Delta
              ((m * L * vcl / (Real.pi * hbar * (n : ℝ))) * t) x))
      atTop (𝓝 (correctedTimeExpectation L vcl Delta t)) := by
  have hterm :
      ∀ alpha ∈ Finset.Icc 1 (2 * Delta),
        Tendsto
          (fun n : ℕ ↦
            ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
              Real.cos
                  ((iswEnergy m hbar L (n - Delta + j + alpha) -
                      iswEnergy m hbar L (n - Delta + j)) *
                    ((m * L * vcl / (Real.pi * hbar * (n : ℝ))) * t) / hbar) *
                ∫ x in (0 : ℝ)..L, x * iswOffDiagQPD L (n - Delta + j) alpha x)
          atTop
          (𝓝 ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) *
            (Real.cos (dynamicalOmega L vcl t * (alpha : ℝ)) *
              (L * ((-1 : ℝ) ^ alpha - 1) / (Real.pi ^ 2 * (alpha : ℝ) ^ 2))))) := by
    intro alpha halpha
    have halpha1 : 1 ≤ alpha := (Finset.mem_Icc.mp halpha).1
    have halpha2 : alpha ≤ 2 * Delta := (Finset.mem_Icc.mp halpha).2
    have hj_lim :
        ∀ j ∈ Finset.range (2 * Delta + 1 - alpha),
          Tendsto
            (fun n : ℕ ↦
              Real.cos
                  ((iswEnergy m hbar L (n - Delta + j + alpha) -
                      iswEnergy m hbar L (n - Delta + j)) *
                    ((m * L * vcl / (Real.pi * hbar * (n : ℝ))) * t) / hbar) *
                ∫ x in (0 : ℝ)..L, x * iswOffDiagQPD L (n - Delta + j) alpha x)
            atTop
            (𝓝 (Real.cos (dynamicalOmega L vcl t * (alpha : ℝ)) *
              (L * ((-1 : ℝ) ^ alpha - 1) / (Real.pi ^ 2 * (alpha : ℝ) ^ 2)))) := by
      intro j _
      have hphase :
          Tendsto
            (fun n : ℕ ↦
              dynamicalOmega L vcl t * (alpha : ℝ) *
                (1 + ((alpha : ℝ) - 2 * (Delta : ℝ) + 2 * (j : ℝ)) / (2 * (n : ℝ))))
            atTop (𝓝 (dynamicalOmega L vcl t * (alpha : ℝ))) := by
        have hden : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
        have hdiv :
            Tendsto (fun n : ℕ ↦ ((alpha : ℝ) - 2 * (Delta : ℝ) + 2 * (j : ℝ)) / (2 * (n : ℝ)))
              atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hden
        have hlim1 :
            Tendsto
              (fun n : ℕ ↦
                (dynamicalOmega L vcl t * (alpha : ℝ)) *
                  ((1 : ℝ) + ((alpha : ℝ) - 2 * (Delta : ℝ) + 2 * (j : ℝ)) / (2 * (n : ℝ))))
              atTop (𝓝 ((dynamicalOmega L vcl t * (alpha : ℝ)) * ((1 : ℝ) + 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.add hdiv)
        simpa only [add_zero, mul_one] using hlim1
      have hcos_lim :
          Tendsto
            (fun n : ℕ ↦
              Real.cos
                ((iswEnergy m hbar L (n - Delta + j + alpha) -
                    iswEnergy m hbar L (n - Delta + j)) *
                  ((m * L * vcl / (Real.pi * hbar * (n : ℝ))) * t) / hbar))
            atTop (𝓝 (Real.cos (dynamicalOmega L vcl t * (alpha : ℝ)))) := by
        refine (Real.continuous_cos.continuousAt.tendsto.comp hphase).congr' ?_
        filter_upwards [eventually_ge_atTop (Delta + 1)] with n hn
        dsimp only [Function.comp_def]
        rw [energy_diff_scaled_phase_eq (vcl := vcl) (t := t) (j := j) (alpha := alpha)
          hm hhbar hL hn]
      have hshift_nat : Tendsto (fun n : ℕ ↦ n - Delta + j) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + Delta, fun n hn ↦ by omega⟩
      have hint_lim := (tendsto_iswOffDiagQPD_expectation_x hL halpha1).comp hshift_nat
      exact hcos_lim.mul hint_lim
    have hsum := tendsto_finset_sum_seq (Finset.range (2 * Delta + 1 - alpha)) hj_lim
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hcard :
        ((2 * Delta + 1 - alpha : ℕ) : ℝ) = 2 * (Delta : ℝ) - (alpha : ℝ) + 1 := by
      have hle : alpha ≤ 2 * Delta + 1 := by omega
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rwa [hcard] at hsum
  have houter := tendsto_finset_sum_seq (Finset.Icc 1 (2 * Delta)) hterm
  have hfull :=
    (tendsto_const_nhds (x := L / 2)).add (houter.const_mul (2 / (2 * (Delta : ℝ) + 1)))
  have htarget :
      L / 2 + (2 / (2 * (Delta : ℝ) + 1)) *
          ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            (2 * (Delta : ℝ) - (alpha : ℝ) + 1) *
              (Real.cos (dynamicalOmega L vcl t * (alpha : ℝ)) *
                (L * ((-1 : ℝ) ^ alpha - 1) / (Real.pi ^ 2 * (alpha : ℝ) ^ 2))) =
        correctedTimeExpectation L vcl Delta t := by
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden0 : 2 * (Delta : ℝ) + 1 ≠ 0 := by positivity
    have hfac :
        2 * L / (Real.pi ^ 2 * (2 * (Delta : ℝ) + 1)) =
          (2 / (2 * (Delta : ℝ) + 1)) * (L / Real.pi ^ 2) := by
      field_simp [hpi0, hden0]
    rw [correctedTimeExpectation_def, oscillatoryExpectSum_def, hfac,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun alpha _ ↦ ?_
    push_cast
    ring
  rw [htarget] at hfull
  refine hfull.congr' ?_
  filter_upwards [eventually_ge_atTop (Delta + 1)] with n hn
  exact (equiprobSuperpositionTime_expectation_x_eq hL hn _).symm

/-! ### Classical Triangular Trajectory: Half-Period Shift and Fourier Series (Eq. 711, 719) -/

/-- Half-period time translation `t ↦ t + L / v_cl` reflects the classical bouncing trajectory
across `L / 2`: `x(t + L / v_cl) = L - x(t)` (line 719). -/
theorem classicalPosition_shift_half_period
    {L vcl : ℝ} (hL : 0 < L) (hvcl : 0 < vcl) (t : ℝ) :
    classicalPosition L vcl (t + L / vcl) = L - classicalPosition L vcl t := by
  let u : ℝ := vcl * t / (2 * L)
  let f : ℝ := Int.fract u
  have hf0 : 0 ≤ f := Int.fract_nonneg u
  have hf1 : f < 1 := Int.fract_lt_one u
  have hu_shift : vcl * (t + L / vcl) / (2 * L) = u + 1 / 2 := by
    dsimp [u]
    field_simp [hL.ne', hvcl.ne']
  rw [classicalPosition_def, classicalPosition_def, hu_shift]
  change |2 * L * Int.fract (u + 1 / 2) - L| = L - |2 * L * f - L|
  by_cases hhalf : f < 1 / 2
  · have hfract : Int.fract (u + 1 / 2) = f + 1 / 2 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊u⌋, ?_⟩
      have hfl : (⌊u⌋ : ℝ) + f = u := Int.floor_add_fract u
      linarith
    rw [hfract, abs_of_nonneg (by nlinarith), abs_of_nonpos (by nlinarith)]
    ring
  · push Not at hhalf
    have hfract : Int.fract (u + 1 / 2) = f - 1 / 2 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊u⌋ + 1, ?_⟩
      have hfl : (⌊u⌋ : ℝ) + f = u := Int.floor_add_fract u
      push_cast
      linarith
    rw [hfract, abs_of_nonpos (by nlinarith), abs_of_nonneg (by nlinarith)]
    ring

private noncomputable def unitTriangleLift : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIco (1 : ℝ) 0 (fun u : ℝ ↦ ((|2 * u - 1| : ℝ) : ℂ))

private lemma unitTriangleLift_continuous : Continuous unitTriangleLift := by
  refine AddCircle.liftIco_zero_continuous ?_ ?_
  · norm_num
  · fun_prop

private noncomputable def unitTriangleCont : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨unitTriangleLift, unitTriangleLift_continuous⟩

private lemma unitTriangleLift_coe_apply (u : ℝ) :
    unitTriangleLift (u : AddCircle (1 : ℝ)) = ((|2 * Int.fract u - 1| : ℝ) : ℂ) := by
  have hmem : u - Int.fract u ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    refine ⟨⌊u⌋, ?_⟩
    have hfl : (⌊u⌋ : ℝ) + Int.fract u = u := Int.floor_add_fract u
    simp only [zsmul_eq_mul, mul_one]
    linarith
  have hcoe : (u : AddCircle (1 : ℝ)) = ((Int.fract u : ℝ) : AddCircle (1 : ℝ)) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hmem
  rw [hcoe, unitTriangleLift,
    AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩]

private lemma fourierCoeff_unitTriangleLift_zero :
    fourierCoeff unitTriangleLift 0 = (1 / 2 : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral unitTriangleLift 0 0]
  simp only [neg_zero, zero_add, div_one, one_smul, fourier_zero]
  have hcongr :
      ∫ x in (0 : ℝ)..1, unitTriangleLift (x : AddCircle (1 : ℝ)) =
        ∫ x in (0 : ℝ)..1, ((|2 * x - 1| : ℝ) : ℂ) := by
    refine integral_eq_of_mem_Ioo zero_le_one fun x hx ↦ ?_
    rw [unitTriangleLift, AddCircle.liftIco_zero_coe_apply ⟨hx.1.le, hx.2⟩]
  rw [hcongr, intervalIntegral.integral_ofReal]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ |2 * x - 1|) volume 0 (1 / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ |2 * x - 1|).intervalIntegrable 0 (1 / 2)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ |2 * x - 1|) volume (1 / 2) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ |2 * x - 1|).intervalIntegrable (1 / 2) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ x in (0 : ℝ)..(1 / 2), |2 * x - 1| = ∫ x in (0 : ℝ)..(1 / 2), (1 - 2 * x) := by
    refine integral_eq_of_mem_Ioo (by norm_num) fun x hx ↦ ?_
    rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  have hright : ∫ x in (1 / 2)..1, |2 * x - 1| = ∫ x in (1 / 2)..1, (2 * x - 1) := by
    refine integral_eq_of_mem_Ioo (by norm_num) fun x hx ↦ ?_
    rw [abs_of_nonneg (by linarith [hx.1])]
  rw [hleft, hright]
  have hd1 : ∀ x ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x) x := by
    intro x _
    simpa using (hasDerivAt_id' x).fun_sub (hasDerivAt_pow 2 x)
  have hd2 : ∀ x ∈ uIcc (1 / 2) (1 : ℝ), HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (2 * x - 1) x := by
    intro x _
    simpa using (hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id' x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
      ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x - 1).intervalIntegrable (1 / 2) 1)]
  norm_num

private lemma integral_affine_mul_exp {a b : ℂ} {c : ℂ} (hc : c ≠ 0) (x₀ x₁ : ℝ) :
    ∫ x in x₀..x₁, (a * (x : ℂ) + b) * Complex.exp (c * (x : ℂ)) =
      ((a * (x₁ : ℂ) + b) / c - a / c ^ 2) * Complex.exp (c * (x₁ : ℂ)) -
        ((a * (x₀ : ℂ) + b) / c - a / c ^ 2) * Complex.exp (c * (x₀ : ℂ)) := by
  have hint :
      IntervalIntegrable (fun x : ℝ ↦ (a * (x : ℂ) + b) * Complex.exp (c * (x : ℂ)))
        volume x₀ x₁ :=
    ((continuous_const.mul Complex.continuous_ofReal).add continuous_const |>.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable x₀ x₁
  have hderiv : ∀ x ∈ uIcc x₀ x₁,
      HasDerivAt (fun t : ℝ ↦ ((a * (t : ℂ) + b) / c - a / c ^ 2) * Complex.exp (c * (t : ℂ)))
        ((a * (x : ℂ) + b) * Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ (a * (t : ℂ) + b) / c - a / c ^ 2) (a / c) x := by
      simpa using (((hx.const_mul a).add_const b).div_const c).sub_const (a / c ^ 2)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ)) * c) x :=
      (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x (by simpa using hx.const_mul c)
    refine (hlin.mul hexp).congr_deriv ?_
    field_simp [hc]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

private lemma fourierCoeff_unitTriangleLift_ne_zero {m : ℤ} (hm : m ≠ 0) :
    fourierCoeff unitTriangleLift m =
      (1 - (-1 : ℂ) ^ m) / ((Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2) := by
  rw [fourierCoeff_eq_intervalIntegral unitTriangleLift m 0]
  simp only [zero_add, div_one, one_smul, smul_eq_mul]
  let c : ℂ := -2 * Real.pi * Complex.I * (m : ℂ)
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpiC) Complex.I_ne_zero) hmC
  have hcongr :
      ∫ x in (0 : ℝ)..1,
          @fourier (1 : ℝ) (-m) x * unitTriangleLift (x : AddCircle (1 : ℝ)) =
        ∫ x in (0 : ℝ)..1,
          ((|2 * x - 1| : ℝ) : ℂ) * Complex.exp (c * (x : ℂ)) := by
    refine integral_eq_of_mem_Ioo zero_le_one fun x hx ↦ ?_
    rw [unitTriangleLift, AddCircle.liftIco_zero_coe_apply ⟨hx.1.le, hx.2⟩,
      fourier_coe_apply, Complex.ofReal_one, div_one, mul_comm]
    congr 2
    dsimp [c]
    push_cast
    ring
  rw [hcongr]
  have hint1 :
      IntervalIntegrable (fun x : ℝ ↦ ((|2 * x - 1| : ℝ) : ℂ) * Complex.exp (c * (x : ℂ)))
        volume 0 (1 / 2) :=
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 (1 / 2)
  have hint2 :
      IntervalIntegrable (fun x : ℝ ↦ ((|2 * x - 1| : ℝ) : ℂ) * Complex.exp (c * (x : ℂ)))
        volume (1 / 2) 1 :=
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable (1 / 2) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft :
      ∫ x in (0 : ℝ)..(1 / 2), ((|2 * x - 1| : ℝ) : ℂ) * Complex.exp (c * (x : ℂ)) =
        ∫ x in (0 : ℝ)..(1 / 2), ((-2 : ℂ) * (x : ℂ) + 1) * Complex.exp (c * (x : ℂ)) := by
    refine integral_eq_of_mem_Ioo (by norm_num) fun x hx ↦ ?_
    rw [abs_of_nonpos (by linarith [hx.2])]
    push_cast
    ring
  have hright :
      ∫ x in (1 / 2)..1, ((|2 * x - 1| : ℝ) : ℂ) * Complex.exp (c * (x : ℂ)) =
        ∫ x in (1 / 2)..1, ((2 : ℂ) * (x : ℂ) - 1) * Complex.exp (c * (x : ℂ)) := by
    refine integral_eq_of_mem_Ioo (by norm_num) fun x hx ↦ ?_
    rw [abs_of_nonneg (by linarith [hx.1])]
    push_cast
    ring
  have hright' :
      ∫ x in (1 / 2)..1, ((2 : ℂ) * (x : ℂ) - 1) * Complex.exp (c * (x : ℂ)) =
        ∫ x in (1 / 2)..1, ((2 : ℂ) * (x : ℂ) + (-1 : ℂ)) * Complex.exp (c * (x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hleft, hright, hright', integral_affine_mul_exp hc 0 (1 / 2),
    integral_affine_mul_exp hc (1 / 2) 1]
  have hexp1 : Complex.exp c = 1 := by
    dsimp [c]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hexp_half : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ m := by
    dsimp [c]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        (m : ℂ) * (-(Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hcsq : c ^ 2 = -4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 := by
    dsimp [c]
    ring_nf
    simp [Complex.I_sq]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, zero_add,
    Complex.exp_zero, hexp1, hexp_half]
  have hhalf_zero1 : (-2 : ℂ) * ((1 / 2 : ℝ) : ℂ) + 1 = 0 := by push_cast; norm_num
  have hhalf_zero2 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) + -1 = 0 := by push_cast; norm_num
  rw [hhalf_zero1, hhalf_zero2]
  field_simp [hc]
  rw [hcsq]
  field_simp [hpiC, hmC]
  ring

private lemma summable_fourierCoeff_unitTriangleLift :
    Summable (fourierCoeff unitTriangleLift) := by
  have hnat : Summable (fun k : ℕ ↦ (2 / Real.pi ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (fun a b h ↦ by omega)).mul_left _
  have hpos : Summable (fun k : ℕ ↦ fourierCoeff unitTriangleLift ((k : ℤ) + 1)) := by
    refine Summable.of_norm_bounded hnat fun k ↦ ?_
    have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [hcast, fourierCoeff_unitTriangleLift_ne_zero hne, norm_div, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg, Int.cast_natCast, Complex.norm_natCast]
    have hnum : ‖(1 : ℂ) - (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ)‖ ≤ 2 := by
      calc ‖(1 : ℂ) - (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ)‖
          ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_zpow, norm_neg, norm_one, one_zpow]; norm_num
    have hden : 0 < Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc ‖(1 : ℂ) - (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ)‖ / (Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ 2 / (Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) := div_le_div_of_nonneg_right hnum hden.le
      _ = (2 / Real.pi ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hneg : Summable (fun k : ℕ ↦ fourierCoeff unitTriangleLift (-((k : ℤ) + 1))) := by
    refine Summable.of_norm_bounded hnat fun k ↦ ?_
    have hcast : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hne : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [hcast, fourierCoeff_unitTriangleLift_ne_zero hne, norm_div, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg, Int.cast_neg, Int.cast_natCast,
      norm_neg, Complex.norm_natCast]
    have hnum : ‖(1 : ℂ) - (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ))‖ ≤ 2 := by
      calc ‖(1 : ℂ) - (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ))‖
          ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ))‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_zpow, norm_neg, norm_one, one_zpow]; norm_num
    have hden : 0 < Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc ‖(1 : ℂ) - (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ))‖ / (Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ 2 / (Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) := div_le_div_of_nonneg_right hnum hden.le
      _ = (2 / Real.pi ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
  exact Summable.of_add_one_of_neg_add_one hpos hneg

/-- Exact Fourier cosine series of the classical triangular trajectory `classicalPosition L vcl t`
(Eq. (711)). -/
theorem classicalPosition_eq_fourier_tsum {L vcl : ℝ} (hL : 0 < L) (t : ℝ) :
    classicalPosition L vcl t =
      L / 2 + (4 * L / Real.pi ^ 2) *
        ∑' k : ℕ, (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
          Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1)) := by
  let u : ℝ := vcl * t / (2 * L)
  have hsum_cont : Summable (fourierCoeff unitTriangleCont) :=
    summable_fourierCoeff_unitTriangleLift
  have hpt0 := has_pointwise_sum_fourier_series_of_summable hsum_cont (u : AddCircle (1 : ℝ))
  change HasSum (fun m : ℤ ↦ fourierCoeff unitTriangleLift m • @fourier (1 : ℝ) m u)
    (unitTriangleLift (u : AddCircle (1 : ℝ))) at hpt0
  have hpt :
      HasSum (fun m : ℤ ↦ fourierCoeff unitTriangleLift m * @fourier (1 : ℝ) m u)
        (unitTriangleLift (u : AddCircle (1 : ℝ))) := by
    simpa only [smul_eq_mul] using hpt0
  have hsumm_int :
      Summable (fun m : ℤ ↦ fourierCoeff unitTriangleLift m * @fourier (1 : ℝ) m u) :=
    hpt.summable
  have htsum_int := hpt.tsum_eq
  have hsumm_pos :
      Summable (fun k : ℕ ↦
        fourierCoeff unitTriangleLift ((k + 1 : ℕ) : ℤ) * @fourier (1 : ℝ) ((k + 1 : ℕ) : ℤ) u) :=
    hsumm_int.comp_injective (fun a b h ↦ by omega)
  have hsumm_neg :
      Summable (fun k : ℕ ↦
        fourierCoeff unitTriangleLift (-((k + 1 : ℕ) : ℤ)) *
          @fourier (1 : ℝ) (-((k + 1 : ℕ) : ℤ)) u) :=
    hsumm_int.comp_injective (fun a b h ↦ by omega)
  have hsplit :
      (∑' m : ℤ, fourierCoeff unitTriangleLift m * @fourier (1 : ℝ) m u) =
        (∑' k : ℕ,
          fourierCoeff unitTriangleLift ((k + 1 : ℕ) : ℤ) *
            @fourier (1 : ℝ) ((k + 1 : ℕ) : ℤ) u) +
          (1 / 2 : ℂ) +
          ∑' k : ℕ,
            fourierCoeff unitTriangleLift (-((k + 1 : ℕ) : ℤ)) *
              @fourier (1 : ℝ) (-((k + 1 : ℕ) : ℤ)) u := by
    have h := tsum_of_add_one_of_neg_add_one
      (f := fun m : ℤ ↦ fourierCoeff unitTriangleLift m * @fourier (1 : ℝ) m u)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hsumm_pos)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hsumm_neg)
    simp only [fourier_zero, mul_one, fourierCoeff_unitTriangleLift_zero] at h
    exact h
  rw [hsplit] at htsum_int
  let g : ℕ → ℂ := fun m ↦
    fourierCoeff unitTriangleLift ((m + 1 : ℕ) : ℤ) * @fourier (1 : ℝ) ((m + 1 : ℕ) : ℤ) u +
      fourierCoeff unitTriangleLift (-((m + 1 : ℕ) : ℤ)) *
        @fourier (1 : ℝ) (-((m + 1 : ℕ) : ℤ)) u
  have hsumm_g : Summable g := hsumm_pos.add hsumm_neg
  let gReal : ℕ → ℝ := fun m ↦
    ((1 - (-1 : ℝ) ^ (m + 1)) / (Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) *
      (2 * Real.cos (2 * Real.pi * u * ((m + 1 : ℕ) : ℝ)))
  have hg_val : ∀ m : ℕ, g m = (gReal m : ℂ) := by
    intro m
    dsimp only [g, gReal]
    have hm1 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hm2 : -((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [fourierCoeff_unitTriangleLift_ne_zero hm1, fourierCoeff_unitTriangleLift_ne_zero hm2,
      fourier_coe_apply, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    have hpow_neg : (-1 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (m + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    have hpow_pos : (-1 : ℂ) ^ ((m + 1 : ℕ) : ℤ) = (-1 : ℂ) ^ (m + 1) := zpow_natCast _ _
    rw [hpow_neg, hpow_pos]
    have hcos :
        Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (u : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (u : ℂ)) =
          ((2 * Real.cos (2 * Real.pi * u * ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      have ha :
          2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (u : ℂ) =
            ((2 * Real.pi * u * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hb :
          2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (u : ℂ) =
            -((2 * Real.pi * u * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [ha, hb, ← Complex.two_cos, ← Complex.ofReal_cos]
      push_cast; ring
    rw [Int.cast_neg ((m + 1 : ℕ) : ℤ), neg_sq, ← mul_add, hcos]
    push_cast
    ring
  have htsum_g :
      (∑' m : ℕ, g m) =
        ∑' k : ℕ,
          (((4 / Real.pi ^ 2) * (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
            Real.cos (2 * Real.pi * u * (2 * (k : ℝ) + 1)) : ℝ) : ℂ) := by
    have heq_f : g = fun m : ℕ ↦ (gReal m : ℂ) := funext hg_val
    rw [heq_f]
    have hsumm_real : Summable gReal := by
      rw [← Complex.summable_ofReal, ← heq_f]
      exact hsumm_g
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum]
    congr 1
    rw [← tsum_even_add_odd
      (hsumm_real.comp_injective (fun a b h ↦ by omega))
      (hsumm_real.comp_injective (fun a b h ↦ by omega))]
    dsimp only [gReal]
    have heven_zero :
        (∑' k : ℕ,
          ((1 - (-1 : ℝ) ^ (2 * k + 1)) / (Real.pi ^ 2 * ((2 * k + 1 : ℕ) : ℝ) ^ 2)) *
            (2 * Real.cos (2 * Real.pi * u * ((2 * k + 1 : ℕ) : ℝ)))) =
          ∑' k : ℕ,
            (4 / Real.pi ^ 2) * (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
              Real.cos (2 * Real.pi * u * (2 * (k : ℝ) + 1)) := by
      refine tsum_congr fun k ↦ ?_
      have hodd_pow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hodd_pow]
      push_cast
      have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
      have hden0 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpi0, hden0]
      ring
    have hodd_zero :
        (∑' k : ℕ,
          ((1 - (-1 : ℝ) ^ (2 * k + 1 + 1)) /
              (Real.pi ^ 2 * ((2 * k + 1 + 1 : ℕ) : ℝ) ^ 2)) *
            (2 * Real.cos (2 * Real.pi * u * ((2 * k + 1 + 1 : ℕ) : ℝ)))) = 0 := by
      have hz :
          (fun k : ℕ ↦
            ((1 - (-1 : ℝ) ^ (2 * k + 1 + 1)) /
                (Real.pi ^ 2 * ((2 * k + 1 + 1 : ℕ) : ℝ) ^ 2)) *
              (2 * Real.cos (2 * Real.pi * u * ((2 * k + 1 + 1 : ℕ) : ℝ)))) = fun _ ↦ 0 := by
        ext k
        have heven_pow : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
        rw [heven_pow]
        ring
      rw [hz, tsum_zero]
    rw [heven_zero, hodd_zero, add_zero]
  have hcombine :
      (∑' k : ℕ,
          fourierCoeff unitTriangleLift ((k + 1 : ℕ) : ℤ) *
            @fourier (1 : ℝ) ((k + 1 : ℕ) : ℤ) u) +
        ∑' n : ℕ,
          fourierCoeff unitTriangleLift (-((n + 1 : ℕ) : ℤ)) *
            @fourier (1 : ℝ) (-((n + 1 : ℕ) : ℤ)) u =
      ∑' m : ℕ, g m :=
    (hsumm_pos.tsum_add hsumm_neg).symm
  rw [add_right_comm, hcombine, add_comm _ (1 / 2 : ℂ), htsum_g,
    unitTriangleLift_coe_apply] at htsum_int
  have hre := congrArg Complex.re htsum_int
  rw [Complex.ofReal_re, Complex.add_re, ← Complex.ofReal_tsum, Complex.ofReal_re] at hre
  have hhalf_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [hhalf_re] at hre
  have homega : 2 * Real.pi * u = dynamicalOmega L vcl t := by
    dsimp [u]
    rw [dynamicalOmega_def]
    field_simp [hL.ne']
  rw [homega] at hre
  have hfactor :
      (∑' k : ℕ,
        (4 / Real.pi ^ 2) * (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
          Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))) =
        (4 / Real.pi ^ 2) *
          ∑' k : ℕ, (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
            Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1)) := by
    simp_rw [mul_assoc]
    exact tsum_mul_left
  rw [hfactor] at hre
  calc classicalPosition L vcl t
      = L * |2 * Int.fract u - 1| := by
          rw [classicalPosition_def]
          dsimp [u]
          have hlin : 2 * L * Int.fract (vcl * t / (2 * L)) - L =
              L * (2 * Int.fract (vcl * t / (2 * L)) - 1) := by
            ring
          rw [hlin, abs_mul, abs_of_pos hL]
    _ = L * (1 / 2 + (4 / Real.pi ^ 2) *
          ∑' k : ℕ, (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
            Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))) := by rw [hre]
    _ = L / 2 + (4 * L / Real.pi ^ 2) *
          ∑' k : ℕ, (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
            Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1)) := by ring

/-! ### Classical Convergence of Gaussian and Equiprobable Superpositions (Eq. 696, 734) -/

private lemma summable_inv_two_mul_add_one_sq :
    Summable (fun k : ℕ ↦ 1 / ((2 * (k : ℝ) + 1) ^ 2)) := by
  have h1 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_add_rpow (1 : ℝ) (2 : ℝ)).mpr one_lt_two
    refine h.congr fun k ↦ ?_
    have hnn : 0 ≤ (k : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hnn]
    norm_cast
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h1
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) hle

/-- As the wave-packet width `σ → ∞`, the Gaussian position expectation value (Eq. (734))
converges to `L - classicalPosition L vcl t`. -/
theorem tendsto_gaussianTimeExpectation {L vcl : ℝ} (hL : 0 < L) (t : ℝ) :
    Tendsto (fun sigma : ℝ ↦ gaussianTimeExpectation L vcl sigma t) atTop
      (𝓝 (L - classicalPosition L vcl t)) := by
  let F : ℝ → ℕ → ℝ := fun sigma k ↦
    (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2) / (8 * sigma ^ 2)) *
        Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))
  let f : ℕ → ℝ := fun k ↦
    (1 / ((2 * (k : ℝ) + 1) ^ 2)) * Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))
  have hdom : Tendsto (fun sigma : ℝ ↦ ∑' k : ℕ, F sigma k) atTop (𝓝 (∑' k : ℕ, f k)) := by
    refine tendsto_tsum_of_dominated_convergence summable_inv_two_mul_add_one_sq ?_ ?_
    · intro k
      have hsq : Tendsto (fun sigma : ℝ ↦ 8 * sigma ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id).const_mul_atTop (by norm_num)
      have harg :
          Tendsto (fun sigma : ℝ ↦ -((2 * (k : ℝ) + 1) ^ 2) / (8 * sigma ^ 2))
            atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq
      have hexp :
          Tendsto (fun sigma : ℝ ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2) / (8 * sigma ^ 2)))
            atTop (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto 0).comp harg
        rwa [Real.exp_zero] at h
      simpa [F, f] using (tendsto_const_nhds.mul hexp).mul_const _
    · filter_upwards with sigma k
      dsimp [F]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity :
        0 < 1 / ((2 * (k : ℝ) + 1) ^ 2)), abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-((2 * (k : ℝ) + 1) ^ 2) / (8 * sigma ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
      have hcos_le : |Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))| ≤ 1 :=
        Real.abs_cos_le_one _
      have hprod_le :
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2) / (8 * sigma ^ 2)) *
            |Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))| ≤ 1 :=
        (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)).trans ((one_mul _).trans_le hcos_le)
      nlinarith [show (0 : ℝ) < 1 / ((2 * (k : ℝ) + 1) ^ 2) by positivity]
  have hlim :
      Tendsto (fun sigma : ℝ ↦ L / 2 - (4 * L / Real.pi ^ 2) * ∑' k : ℕ, F sigma k) atTop
        (𝓝 (L / 2 - (4 * L / Real.pi ^ 2) * ∑' k : ℕ, f k)) :=
    tendsto_const_nhds.sub (hdom.const_mul (4 * L / Real.pi ^ 2))
  have htarget :
      L / 2 - (4 * L / Real.pi ^ 2) * ∑' k : ℕ, f k = L - classicalPosition L vcl t := by
    dsimp [f]
    rw [classicalPosition_eq_fourier_tsum hL t]
    ring
  rw [htarget] at hlim
  exact hlim.congr fun sigma ↦ by simp [gaussianTimeExpectation_def, F]

private noncomputable def cesaroOddWeight (Delta k : ℕ) : ℝ :=
  if k < Delta then (2 * (Delta : ℝ) - 2 * (k : ℝ)) / (2 * (Delta : ℝ) + 1) else 0

private lemma cesaroOddWeight_nonneg (Delta k : ℕ) : 0 ≤ cesaroOddWeight Delta k := by
  dsimp [cesaroOddWeight]
  split_ifs with h
  · have hle : (k : ℝ) ≤ (Delta : ℝ) := Nat.cast_le.mpr h.le
    exact div_nonneg (by linarith) (by positivity)
  · exact le_rfl

private lemma cesaroOddWeight_le_one (Delta k : ℕ) : cesaroOddWeight Delta k ≤ 1 := by
  dsimp [cesaroOddWeight]
  split_ifs with h
  · rw [div_le_one (by positivity)]
    linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  · exact zero_le_one

private lemma correctedTimeExpectation_eq_cesaro_tsum (L vcl : ℝ) (Delta : ℕ) (t : ℝ) :
    correctedTimeExpectation L vcl Delta t =
      L / 2 - (4 * L / Real.pi ^ 2) *
        ∑' k : ℕ,
          cesaroOddWeight Delta k * (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
            Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1)) := by
  rw [correctedTimeExpectation_def, oscillatoryExpectSum_def]
  push_cast
  have hsum_odd :
      ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
          ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * (((-1 : ℝ) ^ alpha - 1) / (alpha : ℝ) ^ 2) *
            Real.cos (dynamicalOmega L vcl t * (alpha : ℝ))) =
        ∑ k ∈ Finset.range Delta,
          ((2 * (Delta : ℝ) - (2 * (k : ℝ) + 1) + 1) * (-2 / ((2 * (k : ℝ) + 1) ^ 2)) *
            Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))) := by
    have hsplit :
        Finset.Icc 1 (2 * Delta) =
          (Finset.range Delta).image (fun k ↦ 2 * k + 1) ∪
            (Finset.range Delta).image (fun k ↦ 2 * (k + 1)) := by
      ext alpha
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.even_or_odd alpha with ⟨k, hk⟩ | ⟨k, hk⟩
        · right; refine ⟨k - 1, by omega, by omega⟩
        · left; refine ⟨k, by omega, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj :
        Disjoint ((Finset.range Delta).image (fun k ↦ 2 * k + 1))
          ((Finset.range Delta).image (fun k ↦ 2 * (k + 1))) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_image, Finset.mem_range] at ha1 ha2
      rcases ha1 with ⟨k₁, _, rfl⟩
      rcases ha2 with ⟨k₂, _, h⟩
      omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ by omega),
      Finset.sum_image (fun a _ b _ h ↦ by omega)]
    have heven_zero :
        ∑ k ∈ Finset.range Delta,
          ((2 * (Delta : ℝ) - ((2 * (k + 1) : ℕ) : ℝ) + 1) *
            (((-1 : ℝ) ^ (2 * (k + 1)) - 1) / ((2 * (k + 1) : ℕ) : ℝ) ^ 2) *
            Real.cos (dynamicalOmega L vcl t * ((2 * (k + 1) : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hp : (-1 : ℝ) ^ (2 * (k + 1)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      rw [hp]
      ring
    rw [heven_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hp]
    push_cast
    ring
  rw [hsum_odd]
  have htsum_eq :
      (∑' k : ℕ,
          cesaroOddWeight Delta k * (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
            Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))) =
        ∑ k ∈ Finset.range Delta,
          cesaroOddWeight Delta k * (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
            Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1)) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    simp [cesaroOddWeight, not_lt.mpr hk]
  rw [htsum_eq, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < Delta := Finset.mem_range.mp hk
  simp only [cesaroOddWeight, hk_lt, ↓reduceIte]
  have hden : 2 * (Delta : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- As `Δ → ∞`, the repaired equiprobable position expectation value `correctedTimeExpectation`
converges to `L - classicalPosition L vcl t` (Eq. (696), (719)). -/
theorem tendsto_correctedTimeExpectation {L vcl : ℝ} (hL : 0 < L) (t : ℝ) :
    Tendsto (fun Delta : ℕ ↦ correctedTimeExpectation L vcl Delta t) atTop
      (𝓝 (L - classicalPosition L vcl t)) := by
  let F : ℕ → ℕ → ℝ := fun Delta k ↦
    cesaroOddWeight Delta k * (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
      Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))
  let f : ℕ → ℝ := fun k ↦
    (1 / ((2 * (k : ℝ) + 1) ^ 2)) * Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))
  have hdom : Tendsto (fun Delta : ℕ ↦ ∑' k : ℕ, F Delta k) atTop (𝓝 (∑' k : ℕ, f k)) := by
    refine tendsto_tsum_of_dominated_convergence summable_inv_two_mul_add_one_sq ?_ ?_
    · intro k
      have hw : Tendsto (fun Delta : ℕ ↦ cesaroOddWeight Delta k) atTop (𝓝 1) := by
        have hlim :
            Tendsto (fun Delta : ℕ ↦ (2 * (Delta : ℝ) - 2 * (k : ℝ)) / (2 * (Delta : ℝ) + 1))
              atTop (𝓝 1) := by
          have hrew :
              (fun Delta : ℕ ↦ (2 * (Delta : ℝ) - 2 * (k : ℝ)) / (2 * (Delta : ℝ) + 1)) =
                fun Delta : ℕ ↦ 1 - (2 * (k : ℝ) + 1) / (2 * (Delta : ℝ) + 1) := by
            ext Delta
            have hd : 2 * (Delta : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hd]
            ring
          rw [hrew]
          have hden : Tendsto (fun Delta : ℕ ↦ 2 * (Delta : ℝ) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
          simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop (k + 1)] with Delta hD
        simp [cesaroOddWeight, Nat.lt_of_succ_le hD]
      simpa [F, f] using (hw.mul_const _).mul_const _
    · filter_upwards with Delta k
      dsimp [F]
      rw [abs_mul, abs_mul, abs_of_nonneg (cesaroOddWeight_nonneg Delta k),
        abs_of_pos (by positivity : 0 < 1 / ((2 * (k : ℝ) + 1) ^ 2))]
      have hprod_le :
          cesaroOddWeight Delta k * |Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))| ≤ 1 :=
        (mul_le_mul_of_nonneg_right (cesaroOddWeight_le_one Delta k) (abs_nonneg _)).trans
          ((one_mul _).trans_le (Real.abs_cos_le_one _))
      nlinarith [show (0 : ℝ) < 1 / ((2 * (k : ℝ) + 1) ^ 2) by positivity]
  have hlim :
      Tendsto (fun Delta : ℕ ↦ L / 2 - (4 * L / Real.pi ^ 2) * ∑' k : ℕ, F Delta k) atTop
        (𝓝 (L / 2 - (4 * L / Real.pi ^ 2) * ∑' k : ℕ, f k)) :=
    tendsto_const_nhds.sub (hdom.const_mul (4 * L / Real.pi ^ 2))
  have htarget :
      L / 2 - (4 * L / Real.pi ^ 2) * ∑' k : ℕ, f k = L - classicalPosition L vcl t := by
    dsimp [f]
    rw [classicalPosition_eq_fourier_tsum hL t]
    ring
  rw [htarget] at hlim
  exact hlim.congr fun Delta ↦ (correctedTimeExpectation_eq_cesaro_tsum L vcl Delta t).symm

/-- For `v_cl > 0`, `correctedTimeExpectation` converges as `Δ → ∞` to the half-period shifted
classical trajectory `classicalPosition L vcl (t + L / vcl)` (line 719). -/
theorem tendsto_correctedTimeExpectation_eq_classicalPosition_shift
    {L vcl : ℝ} (hL : 0 < L) (hvcl : 0 < vcl) (t : ℝ) :
    Tendsto (fun Delta : ℕ ↦ correctedTimeExpectation L vcl Delta t) atTop
      (𝓝 (classicalPosition L vcl (t + L / vcl))) := by
  rw [classicalPosition_shift_half_period hL hvcl t]
  exact tendsto_correctedTimeExpectation hL t

/-- For `v_cl > 0`, `gaussianTimeExpectation` converges as `σ → ∞` to the half-period shifted
classical trajectory `classicalPosition L vcl (t + L / vcl)` (Eq. (734)). -/
theorem tendsto_gaussianTimeExpectation_eq_classicalPosition_shift
    {L vcl : ℝ} (hL : 0 < L) (hvcl : 0 < vcl) (t : ℝ) :
    Tendsto (fun sigma : ℝ ↦ gaussianTimeExpectation L vcl sigma t) atTop
      (𝓝 (classicalPosition L vcl (t + L / vcl))) := by
  rw [classicalPosition_shift_half_period hL hvcl t]
  exact tendsto_gaussianTimeExpectation hL t

/-! ### Case-2 Refutation of Literal Eq. (696) (`paperTimeExpectation`) -/

/-- Literal Eq. (696) (`paperTimeExpectation`) satisfies
`paperTimeExpectation = 2 * correctedTimeExpectation - L / 2` and therefore converges as `Δ → ∞`
to `3 L / 2 - 2 classicalPosition L vcl t` rather than `L - classicalPosition L vcl t`. -/
theorem tendsto_paperTimeExpectation_erroneous {L vcl : ℝ} (hL : 0 < L) (t : ℝ) :
    Tendsto (fun Delta : ℕ ↦ paperTimeExpectation L vcl Delta t) atTop
      (𝓝 (3 * L / 2 - 2 * classicalPosition L vcl t)) := by
  have hrel :
      (fun Delta : ℕ ↦ paperTimeExpectation L vcl Delta t) =
        fun Delta : ℕ ↦ 2 * correctedTimeExpectation L vcl Delta t - L / 2 := by
    ext Delta
    rw [paperTimeExpectation_def, correctedTimeExpectation_def]
    ring
  rw [hrel]
  have hlim :
      Tendsto (fun Delta : ℕ ↦ 2 * correctedTimeExpectation L vcl Delta t - L / 2) atTop
        (𝓝 (2 * (L - classicalPosition L vcl t) - L / 2)) :=
    ((tendsto_correctedTimeExpectation (vcl := vcl) hL t).const_mul 2).sub
      (tendsto_const_nhds (x := L / 2))
  convert hlim using 2
  ring

/-- At `t = 0`, literal `paperTimeExpectation` converges to `-L / 2 < 0` as `Δ → ∞`, exiting the
box `[0, L]` and refuting Eq. (696). -/
theorem paperTimeExpectation_escapes_box {L vcl : ℝ} (hL : 0 < L) :
    Tendsto (fun Delta : ℕ ↦ paperTimeExpectation L vcl Delta 0) atTop (𝓝 (-L / 2)) := by
  have h0 : classicalPosition L vcl 0 = L := by
    rw [classicalPosition_def, mul_zero, zero_div, Int.fract_zero, mul_zero, zero_sub,
      abs_neg, abs_of_pos hL]
  have hlim := tendsto_paperTimeExpectation_erroneous (vcl := vcl) hL 0
  rw [h0] at hlim
  convert hlim using 2
  ring

/-- Literal Eq. (696) (`paperTimeExpectation`) fails to converge to the half-period shifted
classical trajectory `classicalPosition L vcl (0 + L / vcl) = 0` at `t = 0` for any `L > 0` and
`v_cl > 0`. -/
theorem not_tendsto_paperTimeExpectation_classicalPosition_shift
    {L vcl : ℝ} (hL : 0 < L) (hvcl : 0 < vcl) :
    ¬ Tendsto (fun Delta : ℕ ↦ paperTimeExpectation L vcl Delta 0) atTop
        (𝓝 (classicalPosition L vcl (0 + L / vcl))) := by
  intro hlim
  have hshift : classicalPosition L vcl (0 + L / vcl) = 0 := by
    rw [classicalPosition_shift_half_period hL hvcl 0, classicalPosition_def, mul_zero,
      zero_div, Int.fract_zero, mul_zero, zero_sub, abs_neg, abs_of_pos hL, sub_self]
  rw [hshift] at hlim
  have heq : (-L / 2 : ℝ) = 0 :=
    tendsto_nhds_unique (paperTimeExpectation_escapes_box hL) hlim
  linarith

/-- Non-vacuity witness demonstrating that the standing parameters `BoxParams.canonical` satisfy
positivity (`L, m, ℏ, v_cl > 0`), literal `paperTimeExpectation` exits the box toward `-L / 2`,
and repaired `correctedTimeExpectation` converges to the half-period shifted trajectory. -/
theorem dynamicalEmergence_nonvacuity :
    0 < BoxParams.canonical.L ∧
      0 < BoxParams.canonical.m ∧
      0 < BoxParams.canonical.hbar ∧
      0 < BoxParams.canonical.vcl ∧
      Tendsto (fun Delta : ℕ ↦ paperTimeExpectation BoxParams.canonical.L
        BoxParams.canonical.vcl Delta 0) atTop (𝓝 (-BoxParams.canonical.L / 2)) ∧
      Tendsto (fun Delta : ℕ ↦ correctedTimeExpectation BoxParams.canonical.L
        BoxParams.canonical.vcl Delta 0) atTop
        (𝓝 (classicalPosition BoxParams.canonical.L BoxParams.canonical.vcl
          (0 + BoxParams.canonical.L / BoxParams.canonical.vcl))) :=
  ⟨BoxParams.canonical.hL,
    BoxParams.canonical.hm,
    BoxParams.canonical.hhbar,
    BoxParams.canonical.hvcl,
    paperTimeExpectation_escapes_box BoxParams.canonical.hL,
    tendsto_correctedTimeExpectation_eq_classicalPosition_shift
      BoxParams.canonical.hL BoxParams.canonical.hvcl 0⟩

end Papers.arxiv_2605_16518
