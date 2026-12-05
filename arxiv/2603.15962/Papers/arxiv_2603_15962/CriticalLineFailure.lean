module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15962.BesselLorentz

import PaperLib.MeasureTheory.Function.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Failure on the Critical `L^∞` Line and Radial Log-Power Profiles

Radial log-power profiles (`radialLogProfile`) and failure of `L^p × L^q → L^∞` boundedness on the
critical line `1 / p + 1 / q = s / dim E` from Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel
Potentials* (`arXiv:2603.15962v1`, Section 7.1).

## Main declarations

* `Papers.arxiv_2603_15962.radialLogProfile`, `Papers.arxiv_2603_15962.memLp_radialLogProfile`,
  `Papers.arxiv_2603_15962.not_memLorentz_radialLogProfile`,
  `Papers.arxiv_2603_15962.integrable_besselKernel_mul_radialLogProfile`.
* `Papers.arxiv_2603_15962.exists_not_memLp_top_bilinearBesselPotential_critical`,
  `Papers.arxiv_2603_15962.not_exists_bilinearBesselPotential_top_bound_critical`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 7.1, `\label{prop:fail-critical-Linfty}`:
    `exists_not_memLp_top_bilinearBesselPotential_critical`,
    `not_exists_bilinearBesselPotential_top_bound_critical`.
  * Section 7.2, `\label{eq:lr-function}`:
    `radialLogProfile`, `memLp_radialLogProfile`, `not_memLorentz_radialLogProfile`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real

/-- Elementary upper bound `log 2 ≤ 1`. -/
theorem log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])

/-- Lower bound `1 ≤ log (e / t)` for `0 < t ≤ 1`. -/
theorem one_le_log_exp_one_div {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / t) := (Real.log_exp 1).symm.trans_le
  (Real.log_le_log (Real.exp_pos 1) (le_div_self (Real.exp_pos 1).le ht0 ht1))

private lemma log_exp_one_div_le_two_mul {u v : ℝ} (hu : 0 < u) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (huv : v / 2 ≤ u) : Real.log (Real.exp 1 / u) ≤ 2 * Real.log (Real.exp 1 / v) := by
  have hdiv : Real.exp 1 / u ≤ 2 * (Real.exp 1 / v) := by
    rw [div_le_iff₀ hu]
    have : Real.exp 1 = (2 * (Real.exp 1 / v)) * (v / 2) := by field_simp [hv0.ne']
    nlinarith [Real.exp_pos 1]
  calc Real.log (Real.exp 1 / u) ≤ Real.log (2 * (Real.exp 1 / v)) :=
        Real.log_le_log (by positivity) hdiv
    _ = Real.log 2 + Real.log (Real.exp 1 / v) := Real.log_mul two_ne_zero (by positivity)
    _ ≤ 2 * Real.log (Real.exp 1 / v) := by
        linarith [log_two_le_one, one_le_log_exp_one_div hv0 hv1]

private lemma pairwise_disjoint_Ioo_of_le_half {t : ℕ → ℝ} (ht0 : ∀ k, 0 < t k)
    (ht : ∀ k, t (k + 1) ≤ t k / 2) :
    Pairwise (Function.onFun Disjoint fun k ↦ Ioo (t k / 2) (t k)) := by
  have hmono : ∀ {i j : ℕ}, i < j → t j ≤ t i / 2 := fun {i j} hij ↦ by
    induction j, hij using Nat.le_induction with
    | base => exact ht i
    | succ m _ ih => exact (ht m).trans ((div_le_self (ht0 m).le one_le_two).trans ih)
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro s hsi hsj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [hsi.1, hsj.2, hmono hlt]
  · exact hij rfl
  · linarith [hsj.1, hsi.2, hmono hgt]

section RadialLogProfileBasic
variable {E : Type*} [NormedAddCommGroup E]

/-- **Radial log-power profile** `‖x‖ ^ (-a) * (log(e / ‖x‖)) ^ (-b)` on `{0 < ‖x‖ < R}`. -/
def radialLogProfile (a b R : ℝ) (x : E) : ℝ :=
  if 0 < ‖x‖ ∧ ‖x‖ < R then ‖x‖ ^ (-a) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b) else 0
/-- Definitional formula for `radialLogProfile`. -/
theorem radialLogProfile_def (a b R : ℝ) (x : E) : radialLogProfile a b R x =
    if 0 < ‖x‖ ∧ ‖x‖ < R then ‖x‖ ^ (-a) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b) else 0 := by rfl
/-- Evaluation of `radialLogProfile` inside `{0 < ‖x‖ < R}`. -/
theorem radialLogProfile_of_mem {a b R : ℝ} {x : E} (hx0 : 0 < ‖x‖) (hxR : ‖x‖ < R) :
    radialLogProfile a b R x = ‖x‖ ^ (-a) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hxR⟩ h
/-- Evaluation of `radialLogProfile` outside `{0 < ‖x‖ < R}`. -/
theorem radialLogProfile_of_notMem {a b R : ℝ} {x : E} (hx : ¬ (0 < ‖x‖ ∧ ‖x‖ < R)) :
    radialLogProfile a b R x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hx
@[simp] theorem radialLogProfile_zero (a b R : ℝ) : radialLogProfile a b R (0 : E) = 0 := by
  simp [radialLogProfile_def]
/-- Pointwise nonnegativity of `radialLogProfile` when `R ≤ e`. -/
theorem radialLogProfile_nonneg {a b R : ℝ} (hR : R ≤ Real.exp 1) (x : E) :
    0 ≤ radialLogProfile a b R x := by
  rw [radialLogProfile_def]; split_ifs with hx
  · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hx.1).mpr (hx.2.le.trans hR))) _)
  · exact le_rfl
/-- Upper bound `radialLogProfile a b R x ≤ ‖x‖ ^ (-a)` when `0 ≤ b` and `R ≤ 1`. -/
theorem radialLogProfile_le_norm_rpow {a b R : ℝ} (hb : 0 ≤ b) (hR1 : R ≤ 1) (x : E) :
    radialLogProfile a b R x ≤ ‖x‖ ^ (-a) := by
  rw [radialLogProfile_def]; split_ifs with hx
  · exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) (Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_log_exp_one_div hx.1 (hx.2.le.trans hR1)) (neg_nonpos.mpr hb))
  · exact Real.rpow_nonneg (norm_nonneg x) _
/-- Away from the origin (`δ ≤ ‖x‖`), `radialLogProfile a b R x ≤ δ ^ (-a)`. -/
theorem radialLogProfile_le_of_norm_ge {a b R δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR1 : R ≤ 1)
    (hδ : 0 < δ) {x : E} (hx : δ ≤ ‖x‖) : radialLogProfile a b R x ≤ δ ^ (-a) :=
  (radialLogProfile_le_norm_rpow hb hR1 x).trans
    (Real.rpow_le_rpow_of_nonpos hδ hx (neg_nonpos.mpr ha))

/-- Lower bound on `radialLogProfile a b 1 z` when `r / 2 ≤ ‖z‖ ≤ c * r < 1` with `1 ≤ c`. -/
theorem radialLogProfile_ge_of_norm_bounds {a b r c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hc1 : 1 ≤ c) {z : E} (hlb : r / 2 ≤ ‖z‖)
    (hub : ‖z‖ ≤ c * r) (hz1 : ‖z‖ < 1) :
    c ^ (-a) * (2 : ℝ) ^ (-b) * (r ^ (-a) * (Real.log (Real.exp 1 / r)) ^ (-b)) ≤
      radialLogProfile a b 1 z := by
  have hz0 : 0 < ‖z‖ := (half_pos hr0).trans_le hlb; have hc0 : 0 < c := zero_lt_one.trans_le hc1
  rw [radialLogProfile_of_mem hz0 hz1]
  have hlog_r := zero_lt_one.trans_le (one_le_log_exp_one_div hr0 hr1)
  have hlog_z := zero_lt_one.trans_le (one_le_log_exp_one_div hz0 hz1.le)
  have hpow : c ^ (-a) * r ^ (-a) ≤ ‖z‖ ^ (-a) := by
    rw [← Real.mul_rpow hc0.le hr0.le]
    exact Real.rpow_le_rpow_of_nonpos hz0 hub (neg_nonpos.mpr ha)
  have hlog : (2 : ℝ) ^ (-b) * (Real.log (Real.exp 1 / r)) ^ (-b) ≤
      (Real.log (Real.exp 1 / ‖z‖)) ^ (-b) := by
    rw [← Real.mul_rpow zero_le_two hlog_r.le]
    exact Real.rpow_le_rpow_of_nonpos hlog_z (log_exp_one_div_le_two_mul hz0 hr0 hr1 hlb)
      (neg_nonpos.mpr hb)
  exact (by ring : c ^ (-a) * (2 : ℝ) ^ (-b) * (r ^ (-a) * (Real.log (Real.exp 1 / r)) ^ (-b)) =
    (c ^ (-a) * r ^ (-a)) * ((2 : ℝ) ^ (-b) * (Real.log (Real.exp 1 / r)) ^ (-b))).trans_le
    (mul_le_mul hpow hlog (by positivity) (by positivity))
end RadialLogProfileBasic

section RadialLogProfileMeasurable
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Borel measurability of `radialLogProfile`. -/
theorem measurable_radialLogProfile (a b R : ℝ) : Measurable (radialLogProfile a b R : E → ℝ) :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)) (by fun_prop) measurable_const
end RadialLogProfileMeasurable

section CriticalLineFailure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lower bound on the Haar volume of the dyadic annulus `ball 0 r \ ball 0 (r / 2)`. -/
theorem volume_dyadic_annulus_ge [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ Module.finrank ℝ E / 2) * volume (ball (0 : E) 1) ≤
      volume (ball (0 : E) r \ ball (0 : E) (r / 2)) := by
  set n := Module.finrank ℝ E; have hn1 : 1 ≤ n := Module.finrank_pos
  set V₁ := volume (ball (0 : E) 1)
  have hsub : ball (0 : E) r ⊆ (ball (0 : E) r \ ball (0 : E) (r / 2)) ∪ ball (0 : E) (r / 2) :=
    fun x hx ↦ by by_cases hx2 : x ∈ ball (0 : E) (r / 2); exacts [Or.inr hx2, Or.inl ⟨hx, hx2⟩]
  have hmeas_le : volume (ball (0 : E) r) ≤
      volume (ball (0 : E) r \ ball (0 : E) (r / 2)) + volume (ball (0 : E) (r / 2)) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [Measure.addHaar_ball_of_pos volume (0 : E) hr,
    Measure.addHaar_ball_of_pos volume (0 : E) (half_pos hr)] at hmeas_le
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1; exact_mod_cast this
  have hhalf_le : (r / 2) ^ n ≤ r ^ n / 2 := by
    rw [div_pow]; exact div_le_div_of_nonneg_left (pow_nonneg hr.le n) zero_lt_two hpow2
  have hsum : ENNReal.ofReal (r ^ n / 2) * V₁ + ENNReal.ofReal ((r / 2) ^ n) * V₁ ≤
      ENNReal.ofReal (r ^ n) * V₁ := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  exact (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)).mp (hsum.trans hmeas_le)

/-- For `0 ≤ b`, `radialLogProfile 0 b 1` belongs to `L^∞(E) ∩ L^1(E)`. -/
theorem memLp_top_and_integrable_radialLogProfile_zero {b : ℝ} (hb : 0 ≤ b) :
    MemLp (radialLogProfile 0 b 1 : E → ℝ) ∞ volume ∧
      Integrable (radialLogProfile 0 b 1 : E → ℝ) volume := by
  have hmeas : AEStronglyMeasurable (radialLogProfile 0 b 1 : E → ℝ) volume :=
    (measurable_radialLogProfile 0 b 1).aestronglyMeasurable
  have hbdd : ∀ x : E, ‖radialLogProfile 0 b 1 x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg (radialLogProfile_nonneg (Real.one_le_exp zero_le_one) x)]
    simpa using radialLogProfile_le_norm_rpow (E := E) (a := 0) hb le_rfl x
  exact ⟨memLp_top_of_bound hmeas 1 (ae_of_all _ hbdd),
    (integrableOn_iff_integrable_of_support_subset (s := ball (0 : E) 1) fun x hx ↦ by
      by_contra hc; exact hx (radialLogProfile_of_notMem fun h ↦ hc (by simpa using h.2))).mp
      ((integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ))).mono' hmeas.restrict
        (ae_of_all _ hbdd))⟩

/-- **Dyadic-shell `L^p` membership of `radialLogProfile`:** for `0 < R ≤ 1`, `0 < p < ∞`, and
`1 < b * p.toReal`, `radialLogProfile (dim E / p.toReal) b R ∈ L^p(E)`. -/
theorem memLp_radialLogProfile {b R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hbp : 1 < b * p.toReal) :
    MemLp (radialLogProfile ((Module.finrank ℝ E : ℝ) / p.toReal) b R : E → ℝ) p volume := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have hzero : (radialLogProfile ((Module.finrank ℝ E : ℝ) / p.toReal) b R : E → ℝ) = 0 :=
      funext fun x ↦ by rw [Subsingleton.elim x 0, radialLogProfile_zero, Pi.zero_apply]
    rw [hzero]; exact MemLp.zero
  set n := Module.finrank ℝ E; set d : ℝ := (n : ℝ); set q : ℝ := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos hp0 hptop
  set f : E → ℝ := radialLogProfile (d / q) b R
  have hf_meas : Measurable f := measurable_radialLogProfile (d / q) b R
  have hf_nonneg : ∀ x, 0 ≤ f x :=
    radialLogProfile_nonneg (hR1.trans (Real.one_le_exp zero_le_one))
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf_meas.aestronglyMeasurable]
  suffices hlt : ∫⁻ x : E, ‖f x‖ₑ ^ q < ∞ from
    ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq.le) hlt.ne
  let S : ℕ → Set E := fun k ↦ {x : E | R / (2 : ℝ) ^ (k + 1) ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ) ^ k}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun _ ↦
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hcov : ∀ x : E, ‖f x‖ₑ ^ q ≤ ∑' k : ℕ, (S k).indicator (fun y ↦ ‖f y‖ₑ ^ q) x := fun x ↦ by
    by_cases hx : 0 < ‖x‖ ∧ ‖x‖ < R
    · have hex : ∃ k : ℕ, R / (2 : ℝ) ^ (k + 1) ≤ ‖x‖ := by
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / ‖x‖) one_lt_two
        have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ m)
        exact ⟨m, (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hx.1).mp hm])⟩
      classical
      have hmem : x ∈ S (Nat.find hex) := ⟨Nat.find_spec hex, by
        rcases hk₀ : Nat.find hex with _ | m
        · simpa using hx.2
        · exact not_le.mp (Nat.find_min hex (by omega))⟩
      exact (by simp [hmem] : ‖f x‖ₑ ^ q = _).trans_le
        (le_tsum (fun k ↦ (S k).indicator _ x) (Nat.find hex))
    · simp [f, radialLogProfile_of_notMem hx, ENNReal.zero_rpow_of_pos hq]
  have hshell : ∀ k : ℕ, ∫⁻ x in S k, ‖f x‖ₑ ^ q ≤
      (ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : E) 1)) *
        ENNReal.ofReal ((1 + (k : ℝ) * Real.log 2) ^ (-(b * q))) := fun k ↦ by
    have hrk : 0 < R / (2 : ℝ) ^ k := by positivity
    have hrk1 : 0 < R / (2 : ℝ) ^ (k + 1) := by positivity
    have hpt : ∀ x ∈ S k, ‖f x‖ₑ ^ q ≤ ENNReal.ofReal (((R / (2 : ℝ) ^ (k + 1)) ^ n)⁻¹ *
        (1 + (k : ℝ) * Real.log 2) ^ (-(b * q))) := fun x ⟨hx1, hx2⟩ ↦ by
      have hx0 : 0 < ‖x‖ := hrk1.trans_le hx1
      have hxR : ‖x‖ < R := hx2.trans_le (div_le_self hR0.le (one_le_pow₀ one_le_two))
      rw [Real.eNorm_eq_ofReal (hf_nonneg x), ENNReal.ofReal_rpow_of_nonneg (hf_nonneg x) hq.le]
      refine ENNReal.ofReal_le_ofReal ?_
      change (radialLogProfile (d / q) b R x) ^ q ≤ _; rw [radialLogProfile_of_mem hx0 hxR]
      have hdiv_ge : Real.exp 1 * (2 : ℝ) ^ k ≤ Real.exp 1 / ‖x‖ := by
        rw [le_div_iff₀ hx0]
        have := (le_div_iff₀ (by positivity)).mp
          (hx2.le.trans (div_le_div_of_nonneg_right hR1 (by positivity)))
        nlinarith [Real.exp_pos 1]
      have hlog_ge : 1 + (k : ℝ) * Real.log 2 ≤ Real.log (Real.exp 1 / ‖x‖) := by
        calc 1 + (k : ℝ) * Real.log 2 = Real.log (Real.exp 1 * (2 : ℝ) ^ k) := by
              rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
          _ ≤ Real.log (Real.exp 1 / ‖x‖) := Real.log_le_log (by positivity) hdiv_ge
      have h1k_pos : 0 < 1 + (k : ℝ) * Real.log 2 := by
        linarith [mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg one_le_two)]
      have hlog_pos : 0 < Real.log (Real.exp 1 / ‖x‖) := h1k_pos.trans_le hlog_ge
      rw [Real.mul_rpow (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hlog_pos.le _),
        ← Real.rpow_mul hx0.le, ← Real.rpow_mul hlog_pos.le,
        show -(d / q) * q = -d by field_simp, show -b * q = -(b * q) by ring]
      have hpow_x : ‖x‖ ^ (-d) ≤ ((R / (2 : ℝ) ^ (k + 1)) ^ n)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hrk1.le]
        exact Real.rpow_le_rpow_of_nonpos hrk1 hx1 (neg_nonpos.mpr (Nat.cast_nonneg n))
      exact mul_le_mul hpow_x (Real.rpow_le_rpow_of_nonpos h1k_pos hlog_ge (by linarith))
        (by positivity) (by positivity)
    have hcancel : ((R / (2 : ℝ) ^ (k + 1)) ^ n)⁻¹ * (R / (2 : ℝ) ^ k) ^ n = (2 : ℝ) ^ n := by
      have hrel : R / (2 : ℝ) ^ k = 2 * (R / (2 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      rw [hrel, mul_pow]; field_simp [hrk1.ne']
    calc ∫⁻ x in S k, ‖f x‖ₑ ^ q
        ≤ ENNReal.ofReal (((R / (2 : ℝ) ^ (k + 1)) ^ n)⁻¹ *
            (1 + (k : ℝ) * Real.log 2) ^ (-(b * q))) * volume (ball (0 : E) (R / (2 : ℝ) ^ k)) :=
          ((setLIntegral_mono' (hS_meas k) hpt).trans_eq (setLIntegral_const _ _)).trans
            (mul_le_mul' le_rfl (measure_mono fun x hx ↦ by simpa [mem_ball_zero_iff] using hx.2))
      _ = (ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : E) 1)) *
            ENNReal.ofReal ((1 + (k : ℝ) * Real.log 2) ^ (-(b * q))) := by
          rw [Measure.addHaar_ball_of_pos volume (0 : E) hrk, ENNReal.ofReal_mul (by positivity)]
          exact (by ring : _ = ((ENNReal.ofReal (((R / (2 : ℝ) ^ (k + 1)) ^ n)⁻¹) *
            ENNReal.ofReal ((R / (2 : ℝ) ^ k) ^ n)) * volume (ball (0 : E) 1)) *
            ENNReal.ofReal ((1 + (k : ℝ) * Real.log 2) ^ (-(b * q)))).trans
            (by rw [← ENNReal.ofReal_mul (by positivity), hcancel])
  have hsum_real : Summable (fun k : ℕ ↦ (1 + (k : ℝ) * Real.log 2) ^ (-(b * q))) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpseries := ((Real.summable_nat_rpow (p := -(b * q))).mpr (by linarith)).mul_left
      ((Real.log 2) ^ (-(b * q)))
    rw [← summable_nat_add_iff 1] at hpseries ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hpseries
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact (Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hlog2) (by linarith)
      (by linarith)).trans_eq (by rw [Real.mul_rpow hk_pos.le hlog2.le, mul_comm])
  calc ∫⁻ x : E, ‖f x‖ₑ ^ q ≤ ∑' k : ℕ, ∫⁻ x in S k, ‖f x‖ₑ ^ q := by
        refine (lintegral_mono hcov).trans_eq ?_
        rw [lintegral_tsum fun k ↦
          ((hf_meas.eNorm.pow_const q).indicator (hS_meas k)).aemeasurable]
        exact tsum_congr fun k ↦ lintegral_indicator (hS_meas k) _
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : E) 1)) *
          ENNReal.ofReal (∑' k : ℕ, (1 + (k : ℝ) * Real.log 2) ^ (-(b * q))) :=
        (tsum_le_tsum hshell).trans_eq (by
          rw [ENNReal.tsum_mul_left,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real])
    _ < ∞ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) ENNReal.ofReal_lt_top

/-- **Global `L^1` integrability of compactly supported `L^p` `radialLogProfile`.** -/
theorem integrable_radialLogProfile {b R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) (hbp : 1 < b * p.toReal) :
    Integrable (radialLogProfile ((Module.finrank ℝ E : ℝ) / p.toReal) b R : E → ℝ) volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'; set q : ℝ := p.toReal
  have hq1 : 1 ≤ q := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hptop hp1
  set f : E → ℝ := radialLogProfile ((Module.finrank ℝ E : ℝ) / q) b R
  have hmem : MemLp f p volume := memLp_radialLogProfile hR0 hR1 hp0 hptop hbp
  have hlt_q : ∫⁻ x : E, ‖f x‖ₑ ^ q < ∞ := by
    have heLp := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmem.aestronglyMeasurable] at heLp
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr (zero_lt_one.trans_le hq1))] at heLp
    exact lt_irrefl _ heLp
  refine ⟨hmem.aestronglyMeasurable, ?_⟩; change ∫⁻ x : E, ‖f x‖ₑ < ∞
  have hpt : ∀ x : E, ‖f x‖ₑ ≤ (ball (0 : E) R).indicator 1 x + ‖f x‖ₑ ^ q := fun x ↦ by
    by_cases hx : x ∈ ball (0 : E) R
    · simp only [hx, indicator_of_mem, Pi.one_apply]
      rcases le_or_gt ‖f x‖ₑ 1 with hle1 | hgt1
      · exact hle1.trans (self_le_add_right 1 _)
      · exact ((ENNReal.rpow_one ‖f x‖ₑ).symm.trans_le
          (ENNReal.rpow_le_rpow_of_exponent_le hgt1.le hq1)).trans le_add_self
    · have hf0 : f x = 0 := radialLogProfile_of_notMem fun h ↦ hx (by simpa using h.2)
      simp [hx, hf0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hq1)]
  calc ∫⁻ x : E, ‖f x‖ₑ ≤ volume (ball (0 : E) R) + ∫⁻ x : E, ‖f x‖ₑ ^ q :=
        (lintegral_mono hpt).trans_eq (by
          rw [lintegral_add_left (measurable_one.indicator measurableSet_ball),
            lintegral_indicator_one measurableSet_ball])
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, hlt_q⟩

/-- **Lorentz norm divergence of `radialLogProfile`:** on nontrivial `E`, for `0 < R ≤ 1`,
`0 < r < ∞`, `0 < α < ∞`, `0 ≤ b`, and `b * α.toReal ≤ 1`,
`eLorentzNorm (radialLogProfile (dim E / r.toReal) b R) r α volume = ∞`. -/
theorem eLorentzNorm_radialLogProfile_eq_top [Nontrivial E] {b R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    {r α : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (hα0 : α ≠ 0) (hαtop : α ≠ ∞)
    (hb0 : 0 ≤ b) (hbα : b * α.toReal ≤ 1) :
    eLorentzNorm
      (radialLogProfile ((Module.finrank ℝ E : ℝ) / r.toReal) b R : E → ℝ) r α volume = ∞ := by
  set n := Module.finrank ℝ E; have hn1 : 1 ≤ n := Module.finrank_pos
  set d : ℝ := (n : ℝ); have hd : 0 < d := Nat.cast_pos.mpr hn1
  have hqr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hqα : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  set h : E → ℝ := radialLogProfile (d / r.toReal) b R
  rw [eLorentzNorm_eq_lintegral_rpow h hr0 hα0 hαtop volume]
  suffices htop : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (r⁻¹).toReal * volume.decreasingRearrangement (‖h ·‖ₑ) s) ^ α.toReal *
        (ENNReal.ofReal s)⁻¹ = ∞ by
    rw [htop, ENNReal.top_rpow_of_pos (by rw [ENNReal.toReal_inv]; exact inv_pos.mpr hqα)]
  set V₁ := volume (ball (0 : E) 1)
  have hV₁ : 0 < V₁.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  let ρ : ℕ → ℝ := fun k ↦ R / (2 : ℝ) ^ (k + 1)
  let t : ℕ → ℝ := fun k ↦ (ρ k) ^ n * V₁.toReal / 2
  let I : ℕ → Set ℝ := fun k ↦ Ioo (t k / 2) (t k)
  have hρ_pos : ∀ k, 0 < ρ k := fun _ ↦ by positivity
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by have := hρ_pos k; positivity
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1; exact_mod_cast this
  have hdisj := pairwise_disjoint_Ioo_of_le_half ht_pos fun k ↦ by
    have hρ_succ : ρ (k + 1) = ρ k / 2 := by simp only [ρ, pow_succ]; ring
    have hpow_le : (ρ k / 2) ^ n ≤ (ρ k) ^ n / 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (pow_nonneg (hρ_pos k).le n) zero_lt_two hpow2
    dsimp only [t]; rw [hρ_succ]
    exact (by gcongr : (ρ k / 2) ^ n * V₁.toReal / 2 ≤ ((ρ k) ^ n / 2) * V₁.toReal / 2).trans_eq
      (by ring)
  set C_log : ℝ := max (1 - Real.log R + 2 * Real.log 2) 1
  have hC_log_pos : 0 < C_log := zero_lt_one.trans_le (le_max_right _ _)
  set c₀ : ℝ := (1 / 2) * ((V₁.toReal / 4) ^ (r⁻¹).toReal) ^ α.toReal * C_log ^ (-1 : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  have hterm : ∀ k : ℕ, ENNReal.ofReal (c₀ * (1 / ((k : ℝ) + 1))) ≤ ∫⁻ s in I k,
      (ENNReal.ofReal s ^ (r⁻¹).toReal * volume.decreasingRearrangement (‖h ·‖ₑ) s) ^ α.toReal *
        (ENNReal.ofReal s)⁻¹ := fun k ↦ by
    let A : Set E := ball (0 : E) (ρ k) \ ball (0 : E) (ρ (k + 1))
    have hvol_A : ENNReal.ofReal (t k) ≤ volume A := by
      have h1 := volume_dyadic_annulus_ge (E := E) (hρ_pos k)
      rw [← (by simp only [ρ, pow_succ]; ring : ρ (k + 1) = ρ k / 2)] at h1
      rwa [show t k = (ρ k) ^ n / 2 * V₁.toReal by dsimp only [t]; ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    let Lk : ℝ := (ρ k) ^ (-(d / r.toReal)) * (Real.log (Real.exp 1 / ρ (k + 1))) ^ (-b)
    have hlog1 : 1 ≤ Real.log (Real.exp 1 / ρ (k + 1)) := one_le_log_exp_one_div (hρ_pos (k + 1))
      ((div_le_self hR0.le (one_le_pow₀ one_le_two)).trans hR1)
    have hLk_pos : 0 < Lk := by have := hρ_pos k; positivity
    have hA_sub : A ⊆ {x : E | ENNReal.ofReal Lk < ‖h x‖ₑ} := fun x ⟨hx_in, hx_out⟩ ↦ by
      rw [mem_ball_zero_iff] at hx_in; rw [mem_ball_zero_iff, not_lt] at hx_out
      have hx0 : 0 < ‖x‖ := (hρ_pos (k + 1)).trans_le hx_out
      have hxR : ‖x‖ < R := hx_in.trans_le (div_le_self hR0.le (one_le_pow₀ one_le_two))
      rw [mem_ofPred_eq,
        Real.eNorm_eq_ofReal (radialLogProfile_nonneg (hR1.trans (Real.one_le_exp zero_le_one)) x),
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hLk_pos.le, radialLogProfile_of_mem hx0 hxR]
      exact (mul_lt_mul_of_pos_right
        (Real.rpow_lt_rpow_of_neg hx0 hx_in (neg_lt_zero.mpr (div_pos hd hqr)))
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) _)).trans_le
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (zero_lt_one.trans_le (one_le_log_exp_one_div hx0 (hxR.le.trans hR1)))
          (Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_left (Real.exp_pos 1).le (hρ_pos (k + 1)) hx_out))
          (neg_nonpos.mpr hb0)) (Real.rpow_nonneg hx0.le _))
    set M_k : ℝ := (((V₁.toReal / 4) ^ (r⁻¹).toReal) ^ α.toReal *
      (C_log * ((k : ℝ) + 1)) ^ (-1 : ℝ)) * (t k)⁻¹
    have hpt : ∀ s ∈ I k, ENNReal.ofReal M_k ≤
        (ENNReal.ofReal s ^ (r⁻¹).toReal * volume.decreasingRearrangement (‖h ·‖ₑ) s) ^ α.toReal *
          (ENNReal.ofReal s)⁻¹ := fun s ⟨hs1, hs2⟩ ↦ by
      have hrearr : ENNReal.ofReal Lk ≤ volume.decreasingRearrangement (‖h ·‖ₑ) s :=
        le_of_lt (volume.lt_decreasingRearrangement_iff.mpr
          (((ENNReal.ofReal_lt_ofReal_iff (ht_pos k)).mpr hs2).trans_le
            (hvol_A.trans (measure_mono hA_sub))))
      have hs_pow : ENNReal.ofReal ((t k / 2) ^ (r⁻¹).toReal) ≤
          ENNReal.ofReal s ^ (r⁻¹).toReal := by
        rw [ENNReal.ofReal_rpow_of_pos ((half_pos (ht_pos k)).trans hs1)]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (half_pos (ht_pos k)).le hs1.le ENNReal.toReal_nonneg)
      have htk_pow : (t k / 2) ^ (r⁻¹).toReal * Lk =
          (V₁.toReal / 4) ^ (r⁻¹).toReal * (Real.log (Real.exp 1 / ρ (k + 1))) ^ (-b) := by
        rw [show t k / 2 = (V₁.toReal / 4) * (ρ k) ^ n by dsimp only [t]; ring,
          Real.mul_rpow (by positivity) (by positivity)]
        have hρ_pow : ((ρ k) ^ n) ^ (r⁻¹).toReal * (ρ k) ^ (-(d / r.toReal)) = 1 := by
          rw [← Real.rpow_natCast (ρ k) n, ← Real.rpow_mul (hρ_pos k).le, ENNReal.toReal_inv,
            show d * (r.toReal)⁻¹ = d / r.toReal by ring, ← Real.rpow_add (hρ_pos k),
            add_neg_cancel, Real.rpow_zero]
        dsimp only [Lk]
        exact (by ring : _ = (V₁.toReal / 4) ^ (r⁻¹).toReal *
          (((ρ k) ^ n) ^ (r⁻¹).toReal * (ρ k) ^ (-(d / r.toReal))) *
          (Real.log (Real.exp 1 / ρ (k + 1))) ^ (-b)).trans (by rw [hρ_pow, mul_one])
      have hprod_le : ENNReal.ofReal ((V₁.toReal / 4) ^ (r⁻¹).toReal *
          (Real.log (Real.exp 1 / ρ (k + 1))) ^ (-b)) ≤
          ENNReal.ofReal s ^ (r⁻¹).toReal * volume.decreasingRearrangement (‖h ·‖ₑ) s := by
        rw [← htk_pow, ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul' hs_pow hrearr
      have hlog_ub : Real.log (Real.exp 1 / ρ (k + 1)) ≤ C_log * ((k : ℝ) + 1) := by
        have hlog_eq : Real.log (Real.exp 1 / ρ (k + 1)) =
            1 - Real.log R + ((k : ℝ) + 2) * Real.log 2 := by
          dsimp only [ρ]; rw [div_div_eq_mul_div, mul_div_assoc,
            Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
            Real.log_div (by positivity) hR0.ne', Real.log_pow]; push_cast; ring
        rw [hlog_eq]; nlinarith [le_max_left (1 - Real.log R + 2 * Real.log 2) 1,
          log_two_le_one.trans (le_max_right (1 - Real.log R + 2 * Real.log 2) 1),
          Nat.cast_nonneg (α := ℝ) k]
      have hlog_lb : (C_log * ((k : ℝ) + 1)) ^ (-1 : ℝ) ≤
          ((Real.log (Real.exp 1 / ρ (k + 1))) ^ (-b)) ^ α.toReal := by
        rw [← Real.rpow_mul (zero_lt_one.trans_le hlog1).le]
        exact (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hlog1) hlog_ub
          (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith))
      have hbase_pos : 0 < (V₁.toReal / 4) ^ (r⁻¹).toReal *
          (Real.log (Real.exp 1 / ρ (k + 1))) ^ (-b) := by
        have := zero_lt_one.trans_le hlog1; positivity
      have hv0 : 0 ≤ (V₁.toReal / 4) ^ (r⁻¹).toReal := by positivity
      have hreal_le : ((V₁.toReal / 4) ^ (r⁻¹).toReal) ^ α.toReal *
          (C_log * ((k : ℝ) + 1)) ^ (-1 : ℝ) ≤ ((V₁.toReal / 4) ^ (r⁻¹).toReal *
            (Real.log (Real.exp 1 / ρ (k + 1))) ^ (-b)) ^ α.toReal := by
        rw [Real.mul_rpow hv0 (Real.rpow_nonneg (zero_lt_one.trans_le hlog1).le _)]
        exact mul_le_mul_of_nonneg_left hlog_lb (Real.rpow_nonneg hv0 _)
      have hrpow_prod := (ENNReal.ofReal_le_ofReal hreal_le).trans
        ((ENNReal.ofReal_rpow_of_pos hbase_pos).symm ▸ ENNReal.rpow_le_rpow hprod_le hqα.le)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (ht_pos k)]
      exact mul_le_mul' hrpow_prod (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs2.le))
    have hM_eq : M_k * (t k / 2) = c₀ * (1 / ((k : ℝ) + 1)) := by
      dsimp only [M_k, c₀]
      rw [Real.mul_rpow hC_log_pos.le (by positivity), Real.rpow_neg_one ((k : ℝ) + 1), one_div]
      field_simp [(ht_pos k).ne']
    calc ENNReal.ofReal (c₀ * (1 / ((k : ℝ) + 1))) = ∫⁻ _ in I k, ENNReal.ofReal M_k := by
          rw [setLIntegral_const, Real.volume_Ioo, show t k - t k / 2 = t k / 2 by ring,
            ← ENNReal.ofReal_mul (by positivity), hM_eq]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hpt
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  obtain ⟨N, hN⟩ :=
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop ((M : ℝ) / c₀)).exists
  have hM_le : (M : ℝ) ≤ c₀ * ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) := by
    linarith [(div_le_iff₀ hc₀_pos).mp hN]
  have hsub_Ioi : (⋃ i ∈ Finset.range N, I i) ⊆ Ioi (0 : ℝ) := fun s hs ↦ by
    rcases mem_iUnion₂.mp hs with ⟨i, _, hsi⟩; exact (half_pos (ht_pos i)).trans hsi.1
  calc (M : ℝ≥0∞) ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (c₀ * (1 / ((i : ℝ) + 1))) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
          ← Finset.mul_sum]; exact ENNReal.ofReal_le_ofReal hM_le
    _ ≤ ∫⁻ s in ⋃ i ∈ Finset.range N, I i,
          (ENNReal.ofReal s ^ (r⁻¹).toReal * volume.decreasingRearrangement (‖h ·‖ₑ) s) ^ α.toReal *
            (ENNReal.ofReal s)⁻¹ := (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
          (lintegral_biUnion_finset (hdisj.set_pairwise _) (fun _ _ ↦ measurableSet_Ioo) _).symm
    _ ≤ _ := lintegral_mono_set hsub_Ioi

/-- **Non-membership of `radialLogProfile` in `L^{r, α}`.** -/
theorem not_memLorentz_radialLogProfile [Nontrivial E] {b R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    {r α : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (hα0 : α ≠ 0) (hαtop : α ≠ ∞)
    (hb0 : 0 ≤ b) (hbα : b * α.toReal ≤ 1) :
    ¬ MemLorentz (radialLogProfile ((Module.finrank ℝ E : ℝ) / r.toReal) b R : E → ℝ) r α volume :=
  by rw [memLorentz_iff, eLorentzNorm_radialLogProfile_eq_top hR0 hR1 hr0 hrtop hα0 hαtop hb0 hbα]
     simp

/-- **Domination transfer of Lorentz norm divergence** from `radialLogProfile`. -/
theorem eLorentzNorm_eq_top_of_const_mul_radialLogProfile_le [Nontrivial E] {b R : ℝ}
    (hR0 : 0 < R) (hR1 : R ≤ 1) {r α : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hα0 : α ≠ 0) (hαtop : α ≠ ∞) (hb0 : 0 ≤ b) (hbα : b * α.toReal ≤ 1)
    {F : E → ℝ} {c : ℝ} (hc : 0 < c) (hF : ∀ x : E, 0 < ‖x‖ → ‖x‖ < R →
      c * radialLogProfile ((Module.finrank ℝ E : ℝ) / r.toReal) b R x ≤ ‖F x‖) :
    eLorentzNorm F r α volume = ∞ := by
  set h : E → ℝ := radialLogProfile ((Module.finrank ℝ E : ℝ) / r.toReal) b R
  have hh0 : ∀ x, 0 ≤ h x := radialLogProfile_nonneg (hR1.trans (Real.one_le_exp zero_le_one))
  have hdom : (fun x ↦ ‖(c • h) x‖ₑ) ≤ (fun x ↦ ‖F x‖ₑ) := fun x ↦ by
    dsimp only; rw [Pi.smul_apply, smul_eq_mul]; by_cases hx : 0 < ‖x‖ ∧ ‖x‖ < R
    · rw [Real.eNorm_eq_ofReal (mul_nonneg hc.le (hh0 x)), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hF x hx.1 hx.2)
    · simp [h, radialLogProfile_of_notMem hx]
  have hmono : eLorentzNorm (c • h) r α volume ≤ eLorentzNorm F r α volume := by
    rw [eLorentzNorm_def, eLorentzNorm_def]
    exact lorentzRearrFunctional_mono (volume.decreasingRearrangement_mono hdom) r α
  rw [eLorentzNorm_const_smul,
    eLorentzNorm_radialLogProfile_eq_top hR0 hR1 hr0 hrtop hα0 hαtop hb0 hbα,
    ENNReal.mul_top (by simpa using hc.ne')] at hmono
  exact top_unique hmono

/-- **Bochner integrability guard (profile × profile):** for `0 < s < dim E`, two integrable
`radialLogProfile`s `f, g`, and `x ≠ 0`, `y ↦ besselKernel s y * f (x - y) * g (x + y)` is
Bochner-integrable on `E`. -/
theorem integrable_besselKernel_mul_radialLogProfile {s a₁ b₁ R₁ a₂ b₂ R₂ : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hR₁ : R₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hR₂ : R₂ ≤ 1)
    (hf_int : Integrable (radialLogProfile a₁ b₁ R₁ : E → ℝ) volume)
    (hg_int : Integrable (radialLogProfile a₂ b₂ R₂ : E → ℝ) volume) {x : E} (hx : x ≠ 0) :
    Integrable (fun y : E ↦ besselKernel s y * radialLogProfile a₁ b₁ R₁ (x - y) *
      radialLogProfile a₂ b₂ R₂ (x + y)) volume := by
  set f : E → ℝ := radialLogProfile a₁ b₁ R₁; set g : E → ℝ := radialLogProfile a₂ b₂ R₂
  have hf0 : ∀ z, 0 ≤ f z := radialLogProfile_nonneg (hR₁.trans (Real.one_le_exp zero_le_one))
  have hg0 : ∀ z, 0 ≤ g z := radialLogProfile_nonneg (hR₂.trans (Real.one_le_exp zero_le_one))
  set δ : ℝ := ‖x‖ / 2; have hδ : 0 < δ := half_pos (norm_pos_iff.mpr hx)
  have hmp_sub : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hmeas_prod : AEStronglyMeasurable
      (fun y : E ↦ besselKernel s y * f (x - y) * g (x + y)) volume :=
    ((((integrable_besselKernel (E := E) hs).aestronglyMeasurable).mul
      (((measurable_radialLogProfile a₁ b₁ R₁).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable)).mul
      (((measurable_radialLogProfile a₂ b₂ R₂).comp
        (measurable_const.add measurable_id)).aestronglyMeasurable))
  obtain ⟨C, hC, hriesz⟩ := exists_besselKernel_le_riesz (E := E) hs hsd
  have hk_bd : ∀ y : E, δ ≤ ‖y‖ → besselKernel s y ≤ C * δ ^ (s - (Module.finrank ℝ E : ℝ)) :=
    fun y hy ↦ (hriesz y (norm_pos_iff.mp (hδ.trans_le hy))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hy (sub_nonpos.mpr hsd.le)) hC.le)
  have hf_bd : ∀ z : E, δ ≤ ‖z‖ → ‖f z‖ ≤ δ ^ (-a₁) := fun z hz ↦
    (Real.norm_of_nonneg (hf0 z)).trans_le (radialLogProfile_le_of_norm_ge ha₁ hb₁ hR₁ hδ hz)
  have hg_bd : ∀ z : E, δ ≤ ‖z‖ → ‖g z‖ ≤ δ ^ (-a₂) := fun z hz ↦
    (Real.norm_of_nonneg (hg0 z)).trans_le (radialLogProfile_le_of_norm_ge ha₂ hb₂ hR₂ hδ hz)
  have hint_B0 : IntegrableOn
      (fun y : E ↦ besselKernel s y * f (x - y) * g (x + y)) (ball 0 δ) volume := by
    refine ((integrable_besselKernel (E := E) hs).integrableOn.const_mul
      (δ ^ (-a₁) * δ ^ (-a₂))).mono' hmeas_prod.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy; rw [mem_ball_zero_iff] at hy
    have hxy : δ ≤ ‖x - y‖ := by have := norm_sub_norm_le x y; dsimp only [δ] at hy ⊢; linarith
    have hxpy : δ ≤ ‖x + y‖ := by
      have : ‖x‖ - ‖y‖ ≤ ‖x + y‖ := by
        simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le x (-y)
      dsimp only [δ] at hy ⊢; linarith
    have hk0 := besselKernel_nonneg hs y; rw [norm_mul, norm_mul, Real.norm_of_nonneg hk0]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd _ hxy) hk0) (hg_bd _ hxpy)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hint_Bx : IntegrableOn
      (fun y : E ↦ besselKernel s y * f (x - y) * g (x + y)) (ball x δ) volume := by
    refine ((hmp_sub.integrable_comp_of_integrable hf_int).norm.integrableOn.const_mul
      (C * δ ^ (s - (Module.finrank ℝ E : ℝ)) * δ ^ (-a₂))).mono' hmeas_prod.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have hy_ge : δ ≤ ‖y‖ := by
      have := norm_sub_norm_le x (x - y); rw [sub_sub_cancel] at this
      dsimp only [δ] at hy ⊢; linarith
    have hxpy : δ ≤ ‖x + y‖ := by
      have h1 := norm_sub_norm_le ((2 : ℝ) • x) (x - y)
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, show (2 : ℝ) • x - (x - y) = x + y by
        rw [two_smul]; abel] at h1
      have := norm_pos_iff.mpr hx; dsimp only [δ] at hy h1 ⊢; linarith
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (besselKernel_nonneg hs y)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hk_bd y hy_ge) (norm_nonneg _)) (hg_bd _ hxpy)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [Function.comp_apply]; ring)
  have hint_compl : IntegrableOn
      (fun y : E ↦ besselKernel s y * f (x - y) * g (x + y)) (ball 0 δ ∪ ball x δ)ᶜ volume := by
    refine (((measurePreserving_add_left volume x).integrable_comp_of_integrable
      hg_int).norm.integrableOn.const_mul
      (C * δ ^ (s - (Module.finrank ℝ E : ℝ)) * δ ^ (-a₁))).mono' hmeas_prod.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.union measurableSet_ball).compl] with y hy
    rw [mem_compl_iff, mem_union, not_or, mem_ball_zero_iff, not_lt, mem_ball, dist_eq_norm,
      norm_sub_rev, not_lt] at hy
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (besselKernel_nonneg hs y)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hk_bd y hy.1) (hf_bd _ hy.2) (norm_nonneg _) (by positivity)) (norm_nonneg _)
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) δ ∪ ball x δ)]
  exact (hint_B0.union hint_Bx).union hint_compl

private lemma iSup_lintegral_critical_shell_eq_top [Nontrivial E] :
    ⨆ N : ℕ, ∫⁻ y in {y : E | (1 / 2 : ℝ) / (2 : ℝ) ^ N ≤ ‖y‖ ∧ ‖y‖ < 1 / 2},
      ‖radialLogProfile (Module.finrank ℝ E : ℝ) 1 (1 / 2) y‖ₑ = ∞ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ); set h₀ : E → ℝ := radialLogProfile d 1 (1 / 2)
  let S : ℕ → Set E := fun N ↦ {y : E | (1 / 2 : ℝ) / (2 : ℝ) ^ N ≤ ‖y‖ ∧ ‖y‖ < 1 / 2}
  have hS : ∀ N, MeasurableSet (S N) := fun _ ↦ (measurableSet_le measurable_const
    measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)
  have hmono : Monotone (fun N : ℕ ↦ (S N).indicator (fun y ↦ ‖h₀ y‖ₑ)) := by
    intro i j hij y; refine Set.indicator_le_indicator_of_subset (fun z hz ↦ ?_) (fun _ ↦ bot_le) y
    exact ⟨(div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ one_le_two hij)).trans hz.1, hz.2⟩
  have hsup : ∀ y : E, (⨆ N : ℕ, (S N).indicator (fun z ↦ ‖h₀ z‖ₑ) y) = ‖h₀ y‖ₑ := fun y ↦ by
    by_cases hy : 0 < ‖y‖ ∧ ‖y‖ < 1 / 2
    · refine le_antisymm (iSup_le fun N ↦ Set.indicator_le_self _ _ y) ?_
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((1 / 2 : ℝ) / ‖y‖) one_lt_two
      have hmem : y ∈ S N := ⟨(div_le_iff₀ (by positivity)).mpr
        (by linarith [(div_lt_iff₀ hy.1).mp hN]), hy.2⟩
      exact le_iSup_of_le N (by simp [hmem])
    · have hnot : ∀ N, y ∉ S N := fun N hyN ↦
        hy ⟨(by positivity : (0 : ℝ) < (1 / 2) / (2 : ℝ) ^ N).trans_le hyN.1, hyN.2⟩
      have hh0 : h₀ y = 0 := radialLogProfile_of_notMem hy; simp [hnot, hh0]
  have hm : AEStronglyMeasurable h₀ volume :=
    (measurable_radialLogProfile d 1 (1 / 2)).aestronglyMeasurable
  have htop : ∫⁻ y : E, ‖h₀ y‖ₑ = ∞ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hm, ← eLorentzNorm_same_eq_eLpNorm hm 1]
    simpa [h₀, d] using eLorentzNorm_radialLogProfile_eq_top (E := E) (b := 1) (R := 1 / 2)
      (by norm_num) (by norm_num) one_ne_zero ENNReal.coe_ne_top
      one_ne_zero ENNReal.coe_ne_top zero_le_one (by simp)
  calc (⨆ N : ℕ, ∫⁻ y in S N, ‖h₀ y‖ₑ) = ⨆ N : ℕ, ∫⁻ y : E, (S N).indicator (fun z ↦ ‖h₀ z‖ₑ) y :=
        iSup_congr fun N ↦ (lintegral_indicator (hS N) _).symm
    _ = ∫⁻ y : E, ⨆ N : ℕ, (S N).indicator (fun z ↦ ‖h₀ z‖ₑ) y := (lintegral_iSup
        (fun N ↦ ((measurable_radialLogProfile d 1 (1 / 2)).eNorm.indicator (hS N))) hmono).symm
    _ = ∞ := (lintegral_congr hsup).trans htop

private lemma eBilinearBesselPotential_critical_shell_ge {s : ℝ}
    (a₁ a₂ β γ : ℝ) (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ha_sum : a₁ + a₂ = s) (hb_sum : β + γ = 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (x : E) (N : ℕ), 2 * ‖x‖ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ N →
      ENNReal.ofReal c₁ * (∫⁻ y in {y : E | (1 / 2 : ℝ) / (2 : ℝ) ^ N ≤ ‖y‖ ∧ ‖y‖ < 1 / 2},
        ‖radialLogProfile (Module.finrank ℝ E : ℝ) 1 (1 / 2) y‖ₑ) ≤
        eBilinearBesselPotential s (fun y ↦ ‖radialLogProfile a₁ β 1 y‖ₑ)
          (fun y ↦ ‖radialLogProfile a₂ γ 1 y‖ₑ) x := by
  set d : ℝ := (Module.finrank ℝ E : ℝ); set h₀ : E → ℝ := radialLogProfile d 1 (1 / 2)
  set f : E → ℝ := radialLogProfile a₁ β 1; set g : E → ℝ := radialLogProfile a₂ γ 1
  have hf0 : ∀ z, 0 ≤ f z := radialLogProfile_nonneg (Real.one_le_exp zero_le_one)
  have hg0 : ∀ z, 0 ≤ g z := radialLogProfile_nonneg (Real.one_le_exp zero_le_one)
  have hh0 : ∀ z, 0 ≤ h₀ z :=
    radialLogProfile_nonneg ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Real.one_le_exp zero_le_one))
  obtain ⟨cK, hcK, hriesz_lb⟩ := exists_besselKernel_ge_riesz (E := E) hs hsd
  set c₁ : ℝ := cK * (3 / 2 : ℝ) ^ (-s) * (2 : ℝ) ^ (-1 : ℝ)
  have hc₁ : 0 < c₁ := by
    have : (0 : ℝ) < (3 / 2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
    have : (0 : ℝ) < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _; positivity
  refine ⟨c₁, hc₁, fun x N hxN ↦ ?_⟩
  have hS_meas : MeasurableSet {y : E | (1 / 2 : ℝ) / (2 : ℝ) ^ N ≤ ‖y‖ ∧ ‖y‖ < 1 / 2} :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  rw [eBilinearBesselPotential_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' hS_meas fun y ⟨hy1, hy2⟩ ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  have h2xy : 2 * ‖x‖ ≤ ‖y‖ := hxN.trans hy1
  have hy0 : 0 < ‖y‖ := (by positivity : (0 : ℝ) < (1 / 2) / (2 : ℝ) ^ N).trans_le hy1
  have hy_le1 : ‖y‖ ≤ 1 := hy2.le.trans (by norm_num)
  have hxy_lb : ‖y‖ / 2 ≤ ‖x - y‖ := by
    have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
  have hxy_ub : ‖x - y‖ ≤ (3 / 2 : ℝ) * ‖y‖ := (norm_sub_le x y).trans (by linarith)
  have hxpy_lb : ‖y‖ / 2 ≤ ‖x + y‖ := by
    have : ‖y‖ - ‖x‖ ≤ ‖x + y‖ := by
      simpa [add_comm, sub_neg_eq_add, norm_neg] using norm_sub_norm_le y (-x)
    linarith
  have hxpy_ub : ‖x + y‖ ≤ (3 / 2 : ℝ) * ‖y‖ := (norm_add_le x y).trans (by linarith)
  rw [Real.eNorm_eq_ofReal (hh0 y), ← ENNReal.ofReal_mul hc₁.le, Real.eNorm_eq_ofReal (hf0 _),
    Real.eNorm_eq_ofReal (hg0 _), ← ENNReal.ofReal_mul (besselKernel_nonneg hs y),
    ← ENNReal.ofReal_mul (mul_nonneg (besselKernel_nonneg hs y) (hf0 _))]
  refine ENNReal.ofReal_le_ofReal ?_
  change c₁ * radialLogProfile d 1 (1 / 2) y ≤ besselKernel s y * f (x - y) * g (x + y)
  rw [radialLogProfile_of_mem hy0 hy2]
  have hf_lb := radialLogProfile_ge_of_norm_bounds (c := 3 / 2) ha₁ hβ hy0 hy_le1 (by norm_num)
    hxy_lb hxy_ub (by linarith)
  have hg_lb := radialLogProfile_ge_of_norm_bounds (c := 3 / 2) ha₂ hγ hy0 hy_le1 (by norm_num)
    hxpy_lb hxpy_ub (by linarith)
  have hlog_y := zero_lt_one.trans_le (one_le_log_exp_one_div hy0 hy_le1)
  have hc32 : (3 / 2 : ℝ) ^ (-a₁) * (3 / 2 : ℝ) ^ (-a₂) = (3 / 2 : ℝ) ^ (-s) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; linarith
  have hc2 : (2 : ℝ) ^ (-β) * (2 : ℝ) ^ (-γ) = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add zero_lt_two]; congr 1; linarith
  have hy_pow : ‖y‖ ^ (s - d) * (‖y‖ ^ (-a₁) * ‖y‖ ^ (-a₂)) = ‖y‖ ^ (-d) := by
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 1; linarith
  have hlog_pow : (Real.log (Real.exp 1 / ‖y‖)) ^ (-β) * (Real.log (Real.exp 1 / ‖y‖)) ^ (-γ) =
      (Real.log (Real.exp 1 / ‖y‖)) ^ (-1 : ℝ) := by rw [← Real.rpow_add hlog_y]; congr 1; linarith
  rw [show c₁ * (‖y‖ ^ (-d) * (Real.log (Real.exp 1 / ‖y‖)) ^ (-1 : ℝ)) = (cK * ‖y‖ ^ (s - d)) *
    ((3 / 2 : ℝ) ^ (-a₁) * (2 : ℝ) ^ (-β) * (‖y‖ ^ (-a₁) * (Real.log (Real.exp 1 / ‖y‖)) ^ (-β))) *
    ((3 / 2 : ℝ) ^ (-a₂) * (2 : ℝ) ^ (-γ) * (‖y‖ ^ (-a₂) * (Real.log (Real.exp 1 / ‖y‖)) ^ (-γ)))
    by dsimp only [c₁]; rw [← hc32, ← hc2, ← hy_pow, ← hlog_pow]; ring]
  exact mul_le_mul (mul_le_mul (hriesz_lb y (norm_pos_iff.mp hy0) hy_le1) hf_lb (by positivity)
    (besselKernel_nonneg hs y)) hg_lb (by positivity)
    (mul_nonneg (besselKernel_nonneg hs y) (hf0 _))

/-- **Counterexample on the critical `L^∞` line.** -/
theorem exists_not_memLp_top_bilinearBesselPotential_critical {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcrit : IsCriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q) :
    ∃ f g : E → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ MemLp f p volume ∧ MemLp g q volume ∧
      eBilinearBesselPotential s (fun y ↦ ‖f y‖ₑ) (fun y ↦ ‖g y‖ₑ) 0 = ∞ ∧
      eLpNorm (bilinearBesselPotential s f g) ∞ volume = ∞ ∧
      ¬ MemLp (bilinearBesselPotential s f g) ∞ volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ); have hd : 0 < d := hs.trans hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd)
  rw [isCriticalLinftyExponent_iff] at hcrit; set η : ℝ := (1 - s / d) / 2
  have hη : 0 < η := by have : s / d < 1 := (div_lt_one hd).mpr hsd; dsimp only [η]; linarith
  have hprof : ∀ {u : ℝ≥0∞}, 1 ≤ u →
      MemLp (radialLogProfile (d * (u⁻¹).toReal) ((u⁻¹).toReal + η) 1 : E → ℝ) u volume ∧
        Integrable (radialLogProfile (d * (u⁻¹).toReal) ((u⁻¹).toReal + η) 1 : E → ℝ) volume := by
    intro u hu; rcases eq_or_ne u ∞ with rfl | hutop
    · simpa using memLp_top_and_integrable_radialLogProfile_zero (E := E) hη.le
    · have hu0 : u ≠ 0 := (zero_lt_one.trans_le hu).ne'
      have hu_pos : 0 < u.toReal := ENNReal.toReal_pos hu0 hutop
      have hbu : 1 < ((u⁻¹).toReal + η) * u.toReal := by
        rw [add_mul, ENNReal.toReal_inv, inv_mul_cancel₀ hu_pos.ne']; linarith [mul_pos hη hu_pos]
      rw [show d * (u⁻¹).toReal = d / u.toReal by rw [ENNReal.toReal_inv, div_eq_mul_inv]]
      exact ⟨memLp_radialLogProfile one_pos le_rfl hu0 hutop hbu,
        integrable_radialLogProfile one_pos le_rfl hu hutop hbu⟩
  have hf := hprof hp; have hg := hprof hq
  set a₁ := d * (p⁻¹).toReal; set β := (p⁻¹).toReal + η
  set a₂ := d * (q⁻¹).toReal; set γ := (q⁻¹).toReal + η
  set f : E → ℝ := radialLogProfile a₁ β 1; set g : E → ℝ := radialLogProfile a₂ γ 1
  have hf0 : ∀ z, 0 ≤ f z := radialLogProfile_nonneg (Real.one_le_exp zero_le_one)
  have hg0 : ∀ z, 0 ≤ g z := radialLogProfile_nonneg (Real.one_le_exp zero_le_one)
  obtain ⟨c₁, hc₁, hlower_N⟩ := eBilinearBesselPotential_critical_shell_ge (E := E) a₁ a₂ β γ hs hsd
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by dsimp only [a₁, a₂]; rw [← mul_add, hcrit, mul_div_cancel₀ s hd.ne'])
    (by dsimp only [β, γ, η]; linarith)
  let S : ℕ → Set E := fun N ↦ {y : E | (1 / 2 : ℝ) / (2 : ℝ) ^ N ≤ ‖y‖ ∧ ‖y‖ < 1 / 2}
  have hsup_top : ⨆ N : ℕ, ENNReal.ofReal c₁ * ∫⁻ y in S N, ‖radialLogProfile d 1 (1 / 2) y‖ₑ =
      ∞ := by rw [← ENNReal.mul_iSup, iSup_lintegral_critical_shell_eq_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₁).ne']
  have h0_top : eBilinearBesselPotential s (fun y ↦ ‖f y‖ₑ) (fun y ↦ ‖g y‖ₑ) 0 = ∞ :=
    top_unique (hsup_top ▸ iSup_le fun N ↦ hlower_N 0 N (by rw [norm_zero, mul_zero]; positivity))
  have hLinfty_top : eLpNorm (bilinearBesselPotential s f g) ∞ volume = ∞ := by
    rw [eLpNorm_exponent_top (aestronglyMeasurable_bilinearBesselPotential hs
      hf.2.aestronglyMeasurable hg.2.aestronglyMeasurable)]
    refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp (by rw [hsup_top]; exact ENNReal.coe_lt_top (r := M))
    let U : Set E := ball (0 : E) ((1 / 4 : ℝ) / (2 : ℝ) ^ N) \ {0}
    have hU_pos : 0 < volume U := by
      rw [measure_sdiff_null (measure_singleton (0 : E))]
      exact measure_ball_pos volume 0 (by positivity)
    have hU_sub : U ⊆ {x : E | (M : ℝ≥0∞) < ‖bilinearBesselPotential s f g x‖ₑ} := by
      intro x ⟨hb, h0⟩; rw [mem_ball_zero_iff] at hb; rw [mem_singleton_iff] at h0
      have hx2N := (mul_le_mul_of_nonneg_left hb.le zero_le_two).trans_eq
        (by ring : 2 * ((1 / 4 : ℝ) / (2 : ℝ) ^ N) = (1 / 2 : ℝ) / (2 : ℝ) ^ N)
      have hint_x := integrable_besselKernel_mul_radialLogProfile hs hsd (by positivity)
        (by positivity) le_rfl (by positivity) (by positivity) le_rfl hf.2 hg.2 h0
      rw [mem_ofPred_eq, Real.eNorm_eq_ofReal (bilinearBesselPotential_nonneg hs hf0 hg0 x),
        ofReal_bilinearBesselPotential_eq_eBilinearBesselPotential hs hf0 hg0 x hint_x]
      have heq : eBilinearBesselPotential s (fun z ↦ ENNReal.ofReal (f z))
          (fun z ↦ ENNReal.ofReal (g z)) x =
          eBilinearBesselPotential s (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ) x := by
        rw [eBilinearBesselPotential_def, eBilinearBesselPotential_def]
        exact lintegral_congr fun y ↦ by
          rw [Real.eNorm_eq_ofReal (hf0 _), Real.eNorm_eq_ofReal (hg0 _)]
      exact hN.trans_le (heq.symm ▸ hlower_N x N hx2N)
    by_contra hlt; exact hU_pos.ne' (measure_mono_null
      (fun x hx ↦ (not_le.mp hlt).trans (hU_sub hx)) meas_eLpNormEssSup_lt)
  exact ⟨f, g, hf0, hg0, hf.1, hg.1, h0_top, hLinfty_top, fun hmem ↦ by
    have := hmem.eLpNorm_lt_top; rw [hLinfty_top] at this; exact lt_irrefl _ this⟩

/-- **Failure of `L^p × L^q → L^∞` boundedness on the critical line.** -/
theorem not_exists_bilinearBesselPotential_top_bound_critical {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcrit : IsCriticalLinftyExponent (Module.finrank ℝ E : ℝ) s p q) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
      eLpNorm (bilinearBesselPotential s f g) ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨f, g, _, _, hf, hg, _, htop, _⟩ :=
    exists_not_memLp_top_bilinearBesselPotential_critical hs hsd hp hq hcrit
  have hle := hbound f g hf hg; rw [htop] at hle
  exact not_top_lt (hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top) hg.eLpNorm_lt_top))
end CriticalLineFailure

end Papers.arxiv_2603_15962
