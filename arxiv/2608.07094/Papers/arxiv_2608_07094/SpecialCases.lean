module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "An
   extension of Ramanujan-Guinand identity for the Dedekind zeta function and a new formula for
   $\zeta_\mathbb{F}(2)$ and $\zeta_\mathbb{F}(2m+1)$", arXiv:2608.07094,
   https://arxiv.org/abs/2608.07094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07094.Defs
public import Papers.arxiv_2608_07094.SteenKernel
public import Papers.arxiv_2608_07094.MainIdentity
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Special Cases ($z = 0$ and $z = 1$), Koshliakov, Ramanujan, and Dedekind Eta

Formalization of the $z = 0$ and $z = 1$ specializations from Sections 2 and 4 of Bansal and Maji
(`arXiv:2608.07094v1`) under standard Lean axioms:

* Continuity of $z \mapsto S_{\mathbb{F}, z}(e^u)$ (`continuous_fieldSteenSeriesLog_left`,
  `continuousAt_fieldSteenSeriesLog_left`).
* Theorem 2.4 (`guinandIotaZeroLog_eq`, `guinandIotaZero_eq`) and Corollary 2.5
  (`guinandIotaZero_rat_eq_koshliakovLHS`, `koshliakovLHS_eq`): Koshliakov identities at $z = 0$.
* Theorem 2.6 (`guinandEtaSeriesLog_eq`, `guinandEtaSeries_eq`): $z = 1$ identity with repaired
  `+` sign on the logarithmic term.
* Corollary 2.7 (`divisorSumExpSeries_sub_inv`) and Remark 2 (`exp_etaLogSeries_eq_eta`,
  `divisorSumExpSeries_iff_etaLogSeries_transform`, `eta_neg_inv_eq_cpow_mul_eta`).

## Main declarations

* `Papers.arxiv_2608_07094.continuous_fieldSteenSeriesLog_left`,
  `continuousAt_fieldSteenSeriesLog_left`.
* `Papers.arxiv_2608_07094.guinandIotaZeroLog`, `guinandIotaZero`,
  `guinandIotaZero_eq_guinandIotaZeroLog`, `guinandIotaZero_apply_ofReal`,
  `guinandIotaZeroLog_eq`, `guinandIotaZero_eq`.
* `Papers.arxiv_2608_07094.koshliakovLHS`, `guinandIotaZero_rat_eq_koshliakovLHS`,
  `koshliakovLHS_eq`.
* `Papers.arxiv_2608_07094.etaSteenParamsF`, `guinandEtaSeriesLog`, `guinandEtaSeries`,
  `guinandEtaSeries_eq_guinandEtaSeriesLog`, `summable_guinandEtaSeriesLog`,
  `guinandEtaSeriesLog_eq`, `guinandEtaSeries_eq`.
* `Papers.arxiv_2608_07094.divisorSumExpSeries`, `divisorSumExpSeries_sub_inv`, `etaLogSeries`,
  `exp_etaLogSeries_eq_eta`, `divisorSumExpSeries_iff_etaLogSeries_transform`,
  `eta_neg_inv_eq_cpow_mul_eta`.

## Source correspondence

* Section 2 (`arXiv:2608.07094v1`): Theorem 2.4, Corollary 2.5, Theorem 2.6, Corollary 2.7,
  and Remark 2. Section 4: limit derivations from Theorem 2.1.

## Formalization Notes

* Theorems 2.4 and 2.6 hold on $\mathrm{Re}(x) > 0$ (`guinandIotaZero_eq`, `guinandEtaSeries_eq`)
  and $|\mathrm{Im}(u)| < \pi d / 2$ (`guinandIotaZeroLog_eq`, `guinandEtaSeriesLog_eq`).
* In Theorem 2.6, the source writes `-` before
  $2^{2r_1 + 2r_2} \pi^{r_2} C_{\mathbb{F}}^2 \log(x)$; substituting
  $\sqrt{D} H_{\mathbb{F}} = -2^{r_1}(2\pi)^{r_2} C_{\mathbb{F}}$ gives `+`
  (`guinandEtaSeriesLog_eq`, `guinandEtaSeries_eq`), matching Corollary 2.7 when
  $\mathbb{F} = \mathbb{Q}$.
* In Remark 2, Corollary 2.7 corresponds to $\log \eta$ under $x = -i z$ rather than $x = i/z$.
-/

public section

open Asymptotics Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Set
  TauCeti TauCeti.LFunctions
open scoped Topology

namespace Papers.arxiv_2608_07094

private lemma nrRealPlaces_rat : nrRealPlaces ℚ = 1 :=
  nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

private lemma nrComplexPlaces_rat : nrComplexPlaces ℚ = 0 :=
  nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

private lemma one_le_places (F : Type*) [Field F] [NumberField F] :
    1 ≤ nrRealPlaces F + nrComplexPlaces F := by
  have := card_add_two_mul_card_eq_rank F; have := Module.finrank_pos (R := ℚ) (M := F); omega

private lemma ne_zero_of_re_pos {x : ℂ} (hx : 0 < x.re) : x ≠ 0 := fun h ↦ by simp [h] at hx

private lemma inv_re_pos {x : ℂ} (hx : 0 < x.re) : 0 < x⁻¹.re := by
  rw [Complex.inv_re]; exact div_pos hx (Complex.normSq_pos.mpr (ne_zero_of_re_pos hx))

private lemma arg_ne_pi_of_re_pos {x : ℂ} (hx : 0 < x.re) : x.arg ≠ Real.pi := by
  have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  intro hpi; rw [hpi, abs_of_pos Real.pi_pos] at hlt; linarith [Real.pi_pos]

private lemma abs_im_log_lt_half_pi_d (F : Type*) [Field F] [NumberField F] {x : ℂ}
    (hx : 0 < x.re) : |(Complex.log x).im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by
  have hd1 : (1 : ℝ) ≤ Module.finrank ℚ F :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne')
  rw [Complex.log_im]
  exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)).trans_le (by nlinarith [Real.pi_pos])

private lemma ofReal_cpow_half {a : ℝ} (ha : 0 < a) :
    ((a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ha.le,
    ← Real.sqrt_eq_rpow]

private lemma ofReal_cpow_neg_half {a : ℝ} (ha : 0 < a) :
    ((a : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = ((Real.sqrt a)⁻¹ : ℂ) := by
  rw [neg_div, Complex.cpow_neg, ofReal_cpow_half ha, ← Complex.ofReal_inv]

private lemma log_ofReal_div_eq_sub {c : ℝ} (hc : 0 < c) {x : ℂ} (hx : 0 < x.re) :
    Complex.log ((c : ℂ) / x) = (Real.log c : ℂ) - Complex.log x := by
  rw [div_eq_mul_inv, Complex.log_ofReal_mul hc (inv_ne_zero (ne_zero_of_re_pos hx)),
    Complex.log_inv x (arg_ne_pi_of_re_pos hx), sub_eq_add_neg]

private lemma tendsto_exp_sub_neg_div (a : ℂ) :
    Tendsto (fun z : ℂ ↦ (Complex.exp (a * z) - Complex.exp (-a * z)) / z)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (2 * a)) := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (a * z)) a 0 := by
    convert ((hasDerivAt_id' (0 : ℂ)).const_mul a).cexp using 1; simp
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-a * z)) (-a) 0 := by
    convert ((hasDerivAt_id' (0 : ℂ)).const_mul (-a)).cexp using 1; simp
  have hg : HasDerivAt (fun z : ℂ ↦ Complex.exp (a * z) - Complex.exp (-a * z)) (2 * a) 0 := by
    convert h1.fun_sub h2 using 1; ring
  refine (hasDerivAt_iff_tendsto_slope.mp hg).congr'
    (eventually_nhdsWithin_iff.mpr <| .of_forall fun z _ ↦ ?_)
  simp [slope_def_field]

/-! ### Part 1: Continuity of $z \mapsto S_{\mathbb{F}, z}(e^u)$ in $z$ -/

section SteenSeriesContinuity

variable (F : Type*) [Field F] [NumberField F]

private lemma exists_norm_fieldDivisorSum_neg_le_disk {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ, 1 ≤ n →
      ‖fieldDivisorSum F (-z) n‖ ≤ C * (n : ℝ) ^ (R + 1) := by
  obtain ⟨C₁, hC₁_pos, hO⟩ := (fieldDivisorSum_isBigO_rpow_max F (R : ℂ) zero_lt_one).exists_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (isBigOWith_iff.mp hO)
  let S : ℝ := ∑ k ∈ Finset.range N₀, ‖fieldDivisorSum F (R : ℂ) k‖
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set C : ℝ := C₁ + S + 1; have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun z hz n hn ↦ ?_⟩
  have hzre : (-z).re ≤ R := by
    rw [Complex.neg_re]; exact (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz)
  have hle_R : ‖fieldDivisorSum F (-z) n‖ ≤ ‖fieldDivisorSum F (R : ℂ) n‖ := by
    rw [fieldDivisorSum_apply]
    refine (norm_sum_le _ _).trans ((?_ : _ ≤ (fieldDivisorSum F (R : ℂ) n).re).trans
      (Complex.re_le_norm _))
    rw [fieldDivisorSum_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hd)
    have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ← Complex.ofReal_natCast d,
      Complex.norm_cpow_eq_rpow_re_of_pos hdpos, ← Complex.ofReal_cpow hdpos.le,
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hzre) (by positivity)
  refine hle_R.trans ?_
  rcases le_or_gt N₀ n with hge | hlt
  · have h := hN₀ n hge
    rw [Complex.ofReal_re, max_eq_left hR,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (R + 1) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by linarith)
    have hsingle : ‖fieldDivisorSum F (R : ℂ) n‖ ≤ S :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hlt)
    exact (hsingle.trans (show S ≤ C by linarith)).trans
      (by simpa using mul_le_mul_of_nonneg_left h1 hC_pos.le)

private lemma continuous_fieldDivisorSum_neg (n : ℕ) :
    Continuous (fun z : ℂ ↦ fieldDivisorSum F (-z) n) := by
  simp_rw [fieldDivisorSum_apply]
  refine continuous_finsetSum _ fun d hd ↦ ?_
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  simp_rw [Complex.cpow_def_of_ne_zero hd0]
  exact continuous_const.mul (continuous_const.mul continuous_id.neg).cexp

/-- For $|\mathrm{Im}(u)| < \pi d / 2$, `z ↦ fieldSteenSeriesLog F z u` is continuous on `ℂ`. -/
theorem continuous_fieldSteenSeriesLog_left {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    Continuous (fun z : ℂ ↦ fieldSteenSeriesLog F z u) := by
  rw [continuous_iff_continuousAt]; intro z₀
  let R : ℝ := ‖z₀‖ + 1; let c : ℝ := R / 2 + 2; let θ' : ℝ := 2 * |u.im|
  obtain ⟨Cd, _, hCd⟩ := exists_norm_fieldDivisorSum_neg_le_disk F (show 0 ≤ R by positivity)
  obtain ⟨Mv, _, hMv⟩ := exists_norm_steenVFLog_le_of_norm_z_le F
    (show R / 2 < c by dsimp [c]; linarith) (show θ' < Real.pi * (Module.finrank ℚ F : ℝ) by
      dsimp [θ']; linarith)
  let α₀ : ℝ := Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ)
  have hα₀ : 0 < α₀ := div_pos (pow_pos Real.pi_pos _) (Nat.cast_pos.mpr (absDiscr_pos F))
  let K : ℝ := Cd * Mv * α₀ ^ (-2 * c) * Real.exp (-2 * c * u.re)
  let term : ℂ → ℕ → ℂ := fun z n ↦ if n = 0 then 0 else
    fieldDivisorSum F (-z) n * steenVFLog F z
      (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u))
  have hcont_term : ∀ n : ℕ, ContinuousAt (fun z ↦ term z n) z₀ := fun n ↦ by
    by_cases hn : n = 0
    · simp [term, hn, continuousAt_const]
    · simp only [term, hn, ↓reduceIte]
      have hw_im : |(2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) /
            (absDiscr F : ℝ)) : ℂ) + u)).im| < Real.pi * (Module.finrank ℚ F : ℝ) := by
        rw [show (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) /
          (absDiscr F : ℝ)) : ℂ) + u)).im = 2 * u.im by simp, abs_mul, abs_of_pos two_pos]
        linarith
      exact (continuous_fieldDivisorSum_neg F n).continuousAt.mul
        (continuousAt_steenVFLog_left F z₀ hw_im)
  have hbound : ∀ᶠ z in 𝓝 z₀, ∀ n : ℕ, ‖term z n‖ ≤ K * (n : ℝ) ^ (-3 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz n
    have hz_le : ‖z‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have htri := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at htri; dsimp [R]; linarith
    by_cases hn : n = 0
    · subst hn; simp [term]
    · simp only [term, hn, ↓reduceIte, norm_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      let w : ℂ :=
        2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u)
      have hw_im : |w.im| ≤ θ' := by
        rw [show w.im = 2 * u.im by simp [w], abs_mul, abs_of_pos two_pos]
      have hw_re : w.re = 2 * (Real.log α₀ + Real.log (n : ℝ) + u.re) := by
        rw [show w.re = 2 * (Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) /
          (absDiscr F : ℝ)) + u.re) by simp [w], ← Real.log_mul hα₀.ne' hn_pos.ne',
          show α₀ * (n : ℝ) = Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) by
            dsimp [α₀]; ring]
      have hexp_split : Real.exp (-c * w.re) =
          α₀ ^ (-2 * c) * (n : ℝ) ^ (-2 * c) * Real.exp (-2 * c * u.re) := by
        rw [hw_re, show -c * (2 * (Real.log α₀ + Real.log (n : ℝ) + u.re)) =
            (-2 * c) * Real.log α₀ + (-2 * c) * Real.log (n : ℝ) + (-2 * c * u.re) by ring,
          Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hα₀, Real.rpow_def_of_pos hn_pos,
          mul_comm (Real.log α₀), mul_comm (Real.log (n : ℝ))]
      have hprod_rpow : (n : ℝ) ^ (R + 1) * (n : ℝ) ^ (-2 * c) = (n : ℝ) ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp [c]; ring
      calc ‖fieldDivisorSum F (-z) n‖ * ‖steenVFLog F z w‖
          ≤ (Cd * (n : ℝ) ^ (R + 1)) * (Mv * Real.exp (-c * w.re)) :=
            mul_le_mul (hCd z hz_le n (Nat.pos_of_ne_zero hn)) (hMv z hz_le w hw_im)
              (norm_nonneg _) (by positivity)
        _ = K * (n : ℝ) ^ (-3 : ℝ) := by
            rw [← hprod_rpow]; dsimp [K]; rw [hexp_split]; ring
  have htend := tendsto_tsum_of_dominated_convergence
    ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left K)
    (fun n ↦ (hcont_term n).tendsto) hbound
  have hfun : (fun z : ℂ ↦ ∑' n : ℕ, term z n) = fun z : ℂ ↦ fieldSteenSeriesLog F z u :=
    funext fun z ↦ by dsimp [term]; rw [fieldSteenSeriesLog_apply]
  have hval : (∑' n : ℕ, term z₀ n) = fieldSteenSeriesLog F z₀ u := congrFun hfun z₀
  rwa [hfun, hval] at htend

/-- Pointwise continuity of `w ↦ fieldSteenSeriesLog F w u` at any `z : ℂ` when
$|\mathrm{Im}(u)| < \pi d / 2$. -/
theorem continuousAt_fieldSteenSeriesLog_left (z : ℂ) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    ContinuousAt (fun w : ℂ ↦ fieldSteenSeriesLog F w u) z :=
  (continuous_fieldSteenSeriesLog_left F hu).continuousAt

private lemma continuous_guinandSeriesPart {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    Continuous (fun z : ℂ ↦
      ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z / 2) * 2 *
        Complex.exp (((1 - z) / 2) * u) * fieldSteenSeriesLog F z u) := by
  have hα₀ : ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (pow_pos Real.pi_pos _)
      (Nat.cast_pos.mpr (absDiscr_pos F))).ne'
  have hpow : Continuous (fun z : ℂ ↦
      ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z / 2)) := by
    simp_rw [Complex.cpow_def_of_ne_zero hα₀]; fun_prop
  exact ((hpow.mul continuous_const).mul (by fun_prop)).mul
    (continuous_fieldSteenSeriesLog_left F hu)

private lemma eventually_guinandIotaLog_sub_eq_zero {z₀ : ℂ} (hz₀ : z₀ = 0 ∨ z₀ = 1) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    (fun z : ℂ ↦ guinandIotaLog F z u - guinandIotaLog F (-z) (-u)) =ᶠ[
      nhdsWithin z₀ ({z₀}ᶜ)] fun _ ↦ 0 := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with z hzb (hz : z ≠ z₀)
  rw [Metric.mem_ball, Complex.dist_eq] at hzb
  have hz0 : z ≠ 0 := by
    rcases hz₀ with rfl | rfl <;> [exact hz; (intro h; subst h; norm_num at hzb)]
  have hz1 : z ≠ 1 := by
    rcases hz₀ with rfl | rfl <;> [(intro h; subst h; norm_num at hzb); exact hz]
  have hzm1 : z ≠ -1 := fun h ↦ by subst h; rcases hz₀ with rfl | rfl <;> norm_num at hzb
  exact sub_eq_zero.mpr (guinandIotaLog_eq F hz0 hz1 hzm1 hu)

end SteenSeriesContinuity

/-! ### Part 2: Theorem 2.4 — Number-Field Koshliakov Identity ($z = 0$) -/

section Theorem24

variable (F : Type*) [Field F] [NumberField F]

/-- Logarithmic-chart $z = 0$ Guinand–Koshliakov functional
$\mathcal{I}_{\mathbb{F}, 0}(e^u)$ (Theorem 2.4). -/
noncomputable def guinandIotaZeroLog (u : ℂ) : ℂ :=
  2 * Complex.exp (u / 2) * fieldSteenSeriesLog F 0 u +
    (4 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.pi : ℂ) ^ nrComplexPlaces F *
      (laurentLeadZero F : ℂ) * Complex.exp (u / 2) *
      ((Module.finrank ℚ F : ℂ) * (Real.eulerMascheroniConstant : ℂ) * (laurentLeadZero F : ℂ) -
        2 * laurentSubleadZero F - (laurentLeadZero F : ℂ) * ((Real.log ((absDiscr F : ℝ) /
          ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) : ℂ) - u))

/-- Function-level unfolding equation for `guinandIotaZeroLog`. -/
theorem guinandIotaZeroLog_def :
    guinandIotaZeroLog F = fun u ↦ 2 * Complex.exp (u / 2) * fieldSteenSeriesLog F 0 u +
      (4 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.pi : ℂ) ^ nrComplexPlaces F *
        (laurentLeadZero F : ℂ) * Complex.exp (u / 2) *
        ((Module.finrank ℚ F : ℂ) * (Real.eulerMascheroniConstant : ℂ) *
            (laurentLeadZero F : ℂ) - 2 * laurentSubleadZero F -
          (laurentLeadZero F : ℂ) * ((Real.log ((absDiscr F : ℝ) /
            ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) : ℂ) - u)) := by rfl

/-- Pointwise evaluation equation for `guinandIotaZeroLog`. -/
@[simp]
theorem guinandIotaZeroLog_apply (u : ℂ) :
    guinandIotaZeroLog F u = 2 * Complex.exp (u / 2) * fieldSteenSeriesLog F 0 u +
      (4 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.pi : ℂ) ^ nrComplexPlaces F *
        (laurentLeadZero F : ℂ) * Complex.exp (u / 2) *
        ((Module.finrank ℚ F : ℂ) * (Real.eulerMascheroniConstant : ℂ) *
            (laurentLeadZero F : ℂ) - 2 * laurentSubleadZero F -
          (laurentLeadZero F : ℂ) * ((Real.log ((absDiscr F : ℝ) /
            ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) : ℂ) - u)) := by rfl

/-- Principal-branch $z = 0$ Guinand–Koshliakov functional
$\mathcal{I}_{\mathbb{F}, 0}(x)$ (Theorem 2.4). -/
noncomputable def guinandIotaZero (x : ℂ) : ℂ :=
  2 * x ^ (1 / 2 : ℂ) * fieldSteenSeries F 0 x +
    (4 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.pi : ℂ) ^ nrComplexPlaces F *
      (laurentLeadZero F : ℂ) * x ^ (1 / 2 : ℂ) *
      ((Module.finrank ℚ F : ℂ) * (Real.eulerMascheroniConstant : ℂ) * (laurentLeadZero F : ℂ) -
        2 * laurentSubleadZero F - (laurentLeadZero F : ℂ) * Complex.log ((absDiscr F : ℂ) /
          ((4 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ Module.finrank ℚ F * x)))

/-- Function-level unfolding equation for `guinandIotaZero`. -/
theorem guinandIotaZero_def :
    guinandIotaZero F = fun x ↦ 2 * x ^ (1 / 2 : ℂ) * fieldSteenSeries F 0 x +
      (4 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.pi : ℂ) ^ nrComplexPlaces F *
        (laurentLeadZero F : ℂ) * x ^ (1 / 2 : ℂ) *
        ((Module.finrank ℚ F : ℂ) * (Real.eulerMascheroniConstant : ℂ) *
            (laurentLeadZero F : ℂ) - 2 * laurentSubleadZero F -
          (laurentLeadZero F : ℂ) * Complex.log ((absDiscr F : ℂ) /
            ((4 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ Module.finrank ℚ F * x))) := by rfl

/-- Pointwise evaluation equation for `guinandIotaZero`. -/
@[simp]
theorem guinandIotaZero_apply (x : ℂ) :
    guinandIotaZero F x = 2 * x ^ (1 / 2 : ℂ) * fieldSteenSeries F 0 x +
      (4 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.pi : ℂ) ^ nrComplexPlaces F *
        (laurentLeadZero F : ℂ) * x ^ (1 / 2 : ℂ) *
        ((Module.finrank ℚ F : ℂ) * (Real.eulerMascheroniConstant : ℂ) *
            (laurentLeadZero F : ℂ) - 2 * laurentSubleadZero F -
          (laurentLeadZero F : ℂ) * Complex.log ((absDiscr F : ℂ) /
            ((4 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ Module.finrank ℚ F * x))) := by rfl

/-- On $\mathrm{Re}(x) > 0$, `guinandIotaZero F x = guinandIotaZeroLog F (Complex.log x)`. -/
theorem guinandIotaZero_eq_guinandIotaZeroLog {x : ℂ} (hx : 0 < x.re) :
    guinandIotaZero F x = guinandIotaZeroLog F (Complex.log x) := by
  let c : ℝ := (absDiscr F : ℝ) / ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)
  have hlog_eq : Complex.log ((absDiscr F : ℂ) /
        ((4 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ Module.finrank ℚ F * x)) =
      (Real.log c : ℂ) - Complex.log x := by
    rw [show (absDiscr F : ℂ) /
          ((4 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ Module.finrank ℚ F * x) =
        (c : ℂ) / x by push_cast [c]; ring]
    exact log_ofReal_div_eq_sub (div_pos (Nat.cast_pos.mpr (absDiscr_pos F)) (by positivity)) hx
  have hx_half : x ^ (1 / 2 : ℂ) = Complex.exp (Complex.log x / 2) := by
    rw [Complex.cpow_def_of_ne_zero (ne_zero_of_re_pos hx), mul_one_div]
  rw [guinandIotaZero_apply, guinandIotaZeroLog_apply, hlog_eq, hx_half,
    fieldSteenSeries_eq_fieldSteenSeriesLog F 0 hx]

/-- Specialization of `guinandIotaZero F` to positive real arguments $x > 0$. -/
theorem guinandIotaZero_apply_ofReal {x : ℝ} (hx : 0 < x) :
    guinandIotaZero F (x : ℂ) =
      2 * (Real.sqrt x : ℂ) * fieldSteenSeries F 0 (x : ℂ) +
        (4 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.pi : ℂ) ^ nrComplexPlaces F *
          (laurentLeadZero F : ℂ) * (Real.sqrt x : ℂ) *
          ((Module.finrank ℚ F : ℂ) * (Real.eulerMascheroniConstant : ℂ) *
              (laurentLeadZero F : ℂ) - 2 * laurentSubleadZero F -
            (laurentLeadZero F : ℂ) * (Real.log ((absDiscr F : ℝ) /
              ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F * x)) : ℂ)) := by
  have harg_pos : 0 < (absDiscr F : ℝ) /
      ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F * x) :=
    div_pos (Nat.cast_pos.mpr (absDiscr_pos F)) (by positivity)
  have hlog : Complex.log ((absDiscr F : ℂ) /
        ((4 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ Module.finrank ℚ F * (x : ℂ))) =
      (Real.log ((absDiscr F : ℝ) /
        ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F * x)) : ℂ) := by
    rw [show (absDiscr F : ℂ) /
          ((4 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ Module.finrank ℚ F * (x : ℂ)) =
        (((absDiscr F : ℝ) /
          ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F * x) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_log harg_pos.le]
  rw [guinandIotaZero_apply, ofReal_cpow_half hx, hlog]

/-- **Theorem 2.4 (Universal cover)**: for
$|\mathrm{Im}(u)| < \pi d / 2$, $\mathcal{I}_{\mathbb{F}, 0}(e^u) =
\mathcal{I}_{\mathbb{F}, 0}(e^{-u})$. -/
theorem guinandIotaZeroLog_eq {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    guinandIotaZeroLog F u = guinandIotaZeroLog F (-u) := by
  let K : ℂ := (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F *
    (laurentLeadZero F : ℂ)
  let A : ℂ := (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)
  let B : ℂ := omegaZeroConst F
  let r : ℂ → ℂ := fun s ↦ completedZetaOmega F s - (A / s + B)
  have hr_lim : Tendsto r (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) :=
    (isBigO_completedZetaOmega_sub_laurent_zero F).trans_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id)
  have hneg_map : Tendsto (fun z : ℂ ↦ -z) (nhdsWithin 0 ({0}ᶜ)) (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr <| .of_forall fun z hz ↦
      mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (mem_compl_singleton_iff.mp hz))⟩
    simpa only [neg_zero] using
      ((continuous_neg : Continuous fun z : ℂ ↦ -z).tendsto 0).mono_left nhdsWithin_le_nhds
  have hu_neg : |(-u).im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by simpa using hu
  have hS1 : Tendsto (fun z : ℂ ↦
        ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z / 2) * 2 *
          Complex.exp (((1 - z) / 2) * u) * fieldSteenSeriesLog F z u)
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 (2 * Complex.exp (u / 2) * fieldSteenSeriesLog F 0 u)) := by
    simpa only [neg_zero, zero_div, Complex.cpow_zero, one_mul, sub_zero,
      show (1 / 2 : ℂ) * u = u / 2 by ring] using
      ((continuous_guinandSeriesPart F hu).tendsto 0).mono_left nhdsWithin_le_nhds
  have hS2 : Tendsto (fun z : ℂ ↦
        ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-(-z) / 2) * 2 *
          Complex.exp (((1 - (-z)) / 2) * (-u)) * fieldSteenSeriesLog F (-z) (-u))
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 (2 * Complex.exp (-u / 2) * fieldSteenSeriesLog F 0 (-u))) := by
    simpa only [Function.comp_def, neg_zero, zero_div, Complex.cpow_zero, one_mul, sub_zero,
      show (1 / 2 : ℂ) * (-u) = -u / 2 by ring] using
      (((continuous_guinandSeriesPart F hu_neg).comp continuous_neg).tendsto 0).mono_left
        nhdsWithin_le_nhds
  let φ₁ : ℂ → ℂ := fun z ↦ Complex.exp (((z - 1) / 2) * u) - Complex.exp (((1 - z) / 2) * u)
  let φ₂ : ℂ → ℂ := fun z ↦
    Complex.exp (((-z - 1) / 2) * (-u)) - Complex.exp (((1 - (-z)) / 2) * (-u))
  have hφ_sum : ∀ z : ℂ, φ₁ z + φ₂ z = (Complex.exp (u / 2) + Complex.exp (-u / 2)) *
      (Complex.exp ((u / 2) * z) - Complex.exp (-(u / 2) * z)) := fun z ↦ by
    dsimp only [φ₁, φ₂]
    rw [show ((z - 1) / 2) * u = -u / 2 + (u / 2) * z by ring,
      show ((1 - z) / 2) * u = u / 2 + -(u / 2) * z by ring,
      show ((-z - 1) / 2) * (-u) = u / 2 + (u / 2) * z by ring,
      show ((1 - (-z)) / 2) * (-u) = -u / 2 + -(u / 2) * z by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring
  have hφ_polar : Tendsto (fun z : ℂ ↦
        completedZetaOmega F z * φ₁ z - completedZetaOmega F (-z) * φ₂ z)
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 (2 * B * (Complex.exp (-u / 2) - Complex.exp (u / 2)) +
        A * u * (Complex.exp (u / 2) + Complex.exp (-u / 2)))) := by
    have hsplit : (fun z : ℂ ↦ completedZetaOmega F z * φ₁ z - completedZetaOmega F (-z) * φ₂ z)
        =ᶠ[nhdsWithin 0 ({0}ᶜ)] fun z ↦ ((B + r z) * φ₁ z - (B + r (-z)) * φ₂ z) +
          A * (Complex.exp (u / 2) + Complex.exp (-u / 2)) *
            ((Complex.exp ((u / 2) * z) - Complex.exp (-(u / 2) * z)) / z) := by
      filter_upwards [self_mem_nhdsWithin] with z _
      have hΩ1 : completedZetaOmega F z = A / z + B + r z := by dsimp [r]; ring
      have hΩ2 : completedZetaOmega F (-z) = A / (-z) + B + r (-z) := by dsimp [r]; ring
      rw [hΩ1, hΩ2]
      have hpole : (A / z) * φ₁ z - (A / (-z)) * φ₂ z =
          A * (Complex.exp (u / 2) + Complex.exp (-u / 2)) *
            ((Complex.exp ((u / 2) * z) - Complex.exp (-(u / 2) * z)) / z) := by
        rw [div_neg, neg_mul, sub_neg_eq_add, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          ← mul_add, hφ_sum z]; ring
      linear_combination hpole
    have hφ1 : Tendsto φ₁ (nhdsWithin 0 ({0}ᶜ))
        (𝓝 (Complex.exp (-u / 2) - Complex.exp (u / 2))) := by
      simpa only [φ₁, zero_sub, sub_zero, show (-1 / 2 : ℂ) * u = -u / 2 by ring,
        show (1 / 2 : ℂ) * u = u / 2 by ring] using
        ((by fun_prop : Continuous φ₁).tendsto 0).mono_left nhdsWithin_le_nhds
    have hφ2 : Tendsto φ₂ (nhdsWithin 0 ({0}ᶜ))
        (𝓝 (Complex.exp (u / 2) - Complex.exp (-u / 2))) := by
      simpa only [φ₂, neg_zero, zero_sub, sub_zero, show (-1 / 2 : ℂ) * (-u) = u / 2 by ring,
        show (1 / 2 : ℂ) * (-u) = -u / 2 by ring] using
        ((by fun_prop : Continuous φ₂).tendsto 0).mono_left nhdsWithin_le_nhds
    have hpart1 : Tendsto (fun z : ℂ ↦ (B + r z) * φ₁ z - (B + r (-z)) * φ₂ z)
        (nhdsWithin 0 ({0}ᶜ)) (𝓝 (2 * B * (Complex.exp (-u / 2) - Complex.exp (u / 2)))) := by
      simpa only [Function.comp_def, add_zero,
        show B * (Complex.exp (-u / 2) - Complex.exp (u / 2)) -
          B * (Complex.exp (u / 2) - Complex.exp (-u / 2)) =
          2 * B * (Complex.exp (-u / 2) - Complex.exp (u / 2)) by ring] using
        ((tendsto_const_nhds (x := B) |>.add hr_lim).mul hφ1).sub
          ((tendsto_const_nhds (x := B) |>.add (hr_lim.comp hneg_map)).mul hφ2)
    have hpart2 : Tendsto (fun z : ℂ ↦ A * (Complex.exp (u / 2) + Complex.exp (-u / 2)) *
          ((Complex.exp ((u / 2) * z) - Complex.exp (-(u / 2) * z)) / z))
        (nhdsWithin 0 ({0}ᶜ)) (𝓝 (A * u * (Complex.exp (u / 2) + Complex.exp (-u / 2)))) := by
      simpa only [show A * (Complex.exp (u / 2) + Complex.exp (-u / 2)) * (2 * (u / 2)) =
        A * u * (Complex.exp (u / 2) + Complex.exp (-u / 2)) by ring] using
        (tendsto_exp_sub_neg_div (u / 2)).const_mul
          (A * (Complex.exp (u / 2) + Complex.exp (-u / 2)))
    exact (hpart1.add hpart2).congr' hsplit.symm
  have hdiff_tend : Tendsto (fun z : ℂ ↦ guinandIotaLog F z u - guinandIotaLog F (-z) (-u))
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 ((2 * Complex.exp (u / 2) * fieldSteenSeriesLog F 0 u -
        2 * Complex.exp (-u / 2) * fieldSteenSeriesLog F 0 (-u)) + K * (2 * B *
          (Complex.exp (-u / 2) - Complex.exp (u / 2)) + A * u * (Complex.exp (u / 2) +
            Complex.exp (-u / 2))))) :=
    ((hS1.sub hS2).add (hφ_polar.const_mul K)).congr fun z ↦ by
      simp only [guinandIotaLog_apply, K, φ₁, φ₂]; ring
  have hlim_zero := tendsto_nhds_unique hdiff_tend
    (tendsto_const_nhds.congr' (eventually_guinandIotaLog_sub_eq_zero F (Or.inl rfl) hu).symm)
  have h4pow : (4 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) *
        (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) =
      K * (2 : ℂ) ^ nrRealPlaces F := by
    have hrank := card_add_two_mul_card_eq_rank F
    rw [show (4 : ℂ) = (2 : ℂ) ^ 2 by norm_num, ← pow_mul,
      show 2 * (nrRealPlaces F + nrComplexPlaces F) = Module.finrank ℚ F + nrRealPlaces F by omega,
      pow_add]
    dsimp [K]; ring
  have hterm (v : ℂ) : (4 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) *
        (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) * Complex.exp (v / 2) *
        ((Module.finrank ℚ F : ℂ) * (Real.eulerMascheroniConstant : ℂ) * (laurentLeadZero F : ℂ) -
          2 * laurentSubleadZero F - (laurentLeadZero F : ℂ) * ((Real.log ((absDiscr F : ℝ) /
            ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) : ℂ) - v)) =
      Complex.exp (v / 2) * (K * (A * v - 2 * B)) := by
    dsimp [A, B]; rw [omegaZeroConst_def, h4pow]; ring
  rw [guinandIotaZeroLog_apply, guinandIotaZeroLog_apply, hterm u, hterm (-u),
    show -u / 2 = (-u) / 2 by ring]
  dsimp only [K, A, B] at hlim_zero ⊢
  linear_combination hlim_zero

/-- **Theorem 2.4 (Principal branch)**: for $\mathrm{Re}(x) > 0$,
$\mathcal{I}_{\mathbb{F}, 0}(x) = \mathcal{I}_{\mathbb{F}, 0}(x^{-1})$. -/
theorem guinandIotaZero_eq {x : ℂ} (hx : 0 < x.re) :
    guinandIotaZero F x = guinandIotaZero F x⁻¹ := by
  rw [guinandIotaZero_eq_guinandIotaZeroLog F hx,
    guinandIotaZero_eq_guinandIotaZeroLog F (inv_re_pos hx),
    Complex.log_inv x (arg_ne_pi_of_re_pos hx)]
  exact guinandIotaZeroLog_eq F (abs_im_log_lt_half_pi_d F hx)

end Theorem24

/-! ### Part 3: Corollary 2.5 — Classical Ramanujan–Koshliakov Identity -/

section Corollary25

/-- Classical Ramanujan–Koshliakov left-hand side $\mathcal{I}_0(x)$
(Eq. `\label{Koshliakov Formula}`). -/
noncomputable def koshliakovLHS (x : ℂ) : ℂ :=
  x ^ (1 / 2 : ℂ) *
      ((Real.eulerMascheroniConstant : ℂ) - ((Real.log (4 * Real.pi) : ℂ) - Complex.log x)) +
    4 * x ^ (1 / 2 : ℂ) * ∑' n : ℕ, if n = 0 then 0 else
      (n.divisors.card : ℂ) * Complex.besselKC 0 (2 * Real.pi * (n : ℂ) * x)

/-- Function-level unfolding equation for `koshliakovLHS`. -/
theorem koshliakovLHS_def :
    koshliakovLHS = fun x ↦ x ^ (1 / 2 : ℂ) *
        ((Real.eulerMascheroniConstant : ℂ) - ((Real.log (4 * Real.pi) : ℂ) - Complex.log x)) +
      4 * x ^ (1 / 2 : ℂ) * ∑' n : ℕ, if n = 0 then 0 else
        (n.divisors.card : ℂ) * Complex.besselKC 0 (2 * Real.pi * (n : ℂ) * x) := by rfl

/-- Pointwise evaluation equation for `koshliakovLHS`. -/
@[simp]
theorem koshliakovLHS_apply (x : ℂ) :
    koshliakovLHS x = x ^ (1 / 2 : ℂ) *
        ((Real.eulerMascheroniConstant : ℂ) - ((Real.log (4 * Real.pi) : ℂ) - Complex.log x)) +
      4 * x ^ (1 / 2 : ℂ) * ∑' n : ℕ, if n = 0 then 0 else
        (n.divisors.card : ℂ) * Complex.besselKC 0 (2 * Real.pi * (n : ℂ) * x) := by rfl

/-- Over $\mathbb{Q}$, `guinandIotaZero ℚ x` specializes to `koshliakovLHS x` on
$\mathrm{Re}(x) > 0$. -/
theorem guinandIotaZero_rat_eq_koshliakovLHS {x : ℂ} (hx : 0 < x.re) :
    guinandIotaZero ℚ x = koshliakovLHS x := by
  have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hseries : fieldSteenSeries ℚ 0 x = 2 * ∑' n : ℕ, if n = 0 then 0 else
      (n.divisors.card : ℂ) * Complex.besselKC 0 (2 * Real.pi * (n : ℂ) * x) := by
    rw [fieldSteenSeries_apply, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, neg_zero, hrank, pow_one, absDiscr_rat, Nat.cast_one, div_one,
        fieldDivisorSum_rat, divisorSumC_zero_left]
      have hw_re : 0 < ((Real.pi : ℂ) * (n : ℂ) * x).re := by
        rw [show (Real.pi : ℂ) * (n : ℂ) * x = ((Real.pi * (n : ℝ) : ℝ) : ℂ) * x by
          push_cast; ring, Complex.re_ofReal_mul]
        exact mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hx
      rw [steenVF_rat_sq 0 hw_re, zero_div, Complex.cpow_zero, mul_one,
        show 2 * ((Real.pi : ℂ) * (n : ℂ) * x) = 2 * (Real.pi : ℂ) * (n : ℂ) * x by ring]
      ring
  have hlog_sub : Complex.log ((1 : ℂ) / ((Real.pi : ℂ) * x)) =
      -((Real.log Real.pi : ℂ) + Complex.log x) := by
    rw [show (1 : ℂ) / ((Real.pi : ℂ) * x) = ((Real.pi⁻¹ : ℝ) : ℂ) / x by push_cast; ring,
      log_ofReal_div_eq_sub (inv_pos.mpr Real.pi_pos) hx, Real.log_inv, Complex.ofReal_neg]; ring
  have hlog4 : (Real.log (4 * Real.pi) : ℂ) =
      2 * (Real.log (2 * Real.pi) : ℂ) - (Real.log Real.pi : ℂ) := by
    have h4 : Real.log (4 * Real.pi) = 2 * Real.log (2 * Real.pi) - Real.log Real.pi := by
      rw [Real.log_mul (by norm_num) Real.pi_ne_zero, Real.log_mul two_ne_zero Real.pi_ne_zero,
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    exact_mod_cast h4
  rw [guinandIotaZero_apply, koshliakovLHS_apply, nrRealPlaces_rat, nrComplexPlaces_rat, hrank,
    absDiscr_rat, laurentLeadZero_rat, laurentSubleadZero_rat, hseries]
  simp only [Nat.add_zero, Nat.cast_one, pow_zero, pow_one, one_mul, mul_one, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hlog_sub, hlog4]; ring

/-- **Corollary 2.5 (`\label{Case Koshliakov id}`, Eq. `\label{Koshliakov Formula}`)**: for
$\mathrm{Re}(x) > 0$, $\mathcal{I}_0(x) = \mathcal{I}_0(x^{-1})$. -/
theorem koshliakovLHS_eq {x : ℂ} (hx : 0 < x.re) : koshliakovLHS x = koshliakovLHS x⁻¹ := by
  rw [← guinandIotaZero_rat_eq_koshliakovLHS hx,
    ← guinandIotaZero_rat_eq_koshliakovLHS (inv_re_pos hx)]
  exact guinandIotaZero_eq ℚ hx

end Corollary25

/-! ### Part 4: Theorem 2.6 — Number-Field Specialization at $z = 1$ -/

section Theorem26

variable (F : Type*) [Field F] [NumberField F]

/-- Duplicated Steen parameter multiset `(0)_{r₁ + r₂} + (1)_{r₂}` appearing in
Theorem 2.6. -/
noncomputable def etaSteenParamsF : Multiset ℂ :=
  Multiset.replicate (nrRealPlaces F + nrComplexPlaces F) 0 +
    Multiset.replicate (nrComplexPlaces F) 1

/-- Unfolding equation for `etaSteenParamsF`. -/
theorem etaSteenParamsF_def :
    etaSteenParamsF F = Multiset.replicate (nrRealPlaces F + nrComplexPlaces F) 0 +
      Multiset.replicate (nrComplexPlaces F) 1 := by rfl

/-- Pointwise evaluation equation for `etaSteenParamsF`. -/
@[simp]
theorem etaSteenParamsF_apply :
    etaSteenParamsF F = Multiset.replicate (nrRealPlaces F + nrComplexPlaces F) 0 +
      Multiset.replicate (nrComplexPlaces F) 1 := by rfl

/-- The duplicated parameter multiset `etaSteenParamsF F` has cardinality `Module.finrank ℚ F`. -/
theorem card_etaSteenParamsF : (etaSteenParamsF F).card = Module.finrank ℚ F := by
  have := card_add_two_mul_card_eq_rank F
  rw [etaSteenParamsF_def]; simp only [Multiset.card_add, Multiset.card_replicate]; omega

/-- The duplicated parameter multiset `etaSteenParamsF F` is nonempty for every number field `F`. -/
theorem etaSteenParamsF_ne_zero : etaSteenParamsF F ≠ 0 := by
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  exact Multiset.card_pos.mp (by rw [card_etaSteenParamsF]; exact this)

/-- Over `ℚ`, `etaSteenParamsF ℚ` reduces to `{0}`. -/
theorem etaSteenParamsF_rat : etaSteenParamsF ℚ = {0} := by
  rw [etaSteenParamsF_def, nrRealPlaces_rat, nrComplexPlaces_rat]; simp

/-- Logarithmic-chart $z = 1$ functional $\mathcal{L}_{\mathbb{F}}(e^u)$
(Eq. `\label{IFx}`). -/
noncomputable def guinandEtaSeriesLog (u : ℂ) : ℂ :=
  (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.sqrt (absDiscr F : ℝ) : ℂ) *
      ∑' n : ℕ, (if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
        Complex.steenLog (etaSteenParamsF F) ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F *
          (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u)) -
    ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) * Complex.exp u /
        (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
      (laurentLeadZero F : ℂ) * dedekindZetaC F 2

/-- Function-level unfolding equation for `guinandEtaSeriesLog`. -/
theorem guinandEtaSeriesLog_def :
    guinandEtaSeriesLog F = fun u ↦
      (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.sqrt (absDiscr F : ℝ) : ℂ) *
          ∑' n : ℕ, (if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
            Complex.steenLog (etaSteenParamsF F) ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F *
              (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u)) -
        ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) * Complex.exp u /
            (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
          (laurentLeadZero F : ℂ) * dedekindZetaC F 2 := by rfl

/-- Pointwise evaluation equation for `guinandEtaSeriesLog`. -/
@[simp]
theorem guinandEtaSeriesLog_apply (u : ℂ) :
    guinandEtaSeriesLog F u =
      (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.sqrt (absDiscr F : ℝ) : ℂ) *
          ∑' n : ℕ, (if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
            Complex.steenLog (etaSteenParamsF F) ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F *
              (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u)) -
        ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) * Complex.exp u /
            (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
          (laurentLeadZero F : ℂ) * dedekindZetaC F 2 := by rfl

/-- Principal-branch $z = 1$ functional $\mathcal{L}_{\mathbb{F}}(x)$
(Eq. `\label{IFx}`). -/
noncomputable def guinandEtaSeries (x : ℂ) : ℂ :=
  (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.sqrt (absDiscr F : ℝ) : ℂ) *
      ∑' n : ℕ, (if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
        Complex.steenV (etaSteenParamsF F)
          ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ))) -
    ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) * x /
        (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
      (laurentLeadZero F : ℂ) * dedekindZetaC F 2

/-- Function-level unfolding equation for `guinandEtaSeries`. -/
theorem guinandEtaSeries_def :
    guinandEtaSeries F = fun x ↦
      (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.sqrt (absDiscr F : ℝ) : ℂ) *
          ∑' n : ℕ, (if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
            Complex.steenV (etaSteenParamsF F)
              ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ))) -
        ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) * x /
            (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
          (laurentLeadZero F : ℂ) * dedekindZetaC F 2 := by rfl

/-- Pointwise evaluation equation for `guinandEtaSeries`. -/
@[simp]
theorem guinandEtaSeries_apply (x : ℂ) :
    guinandEtaSeries F x =
      (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.sqrt (absDiscr F : ℝ) : ℂ) *
          ∑' n : ℕ, (if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
            Complex.steenV (etaSteenParamsF F)
              ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ))) -
        ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) * x /
            (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
          (laurentLeadZero F : ℂ) * dedekindZetaC F 2 := by rfl

/-- On $\mathrm{Re}(x) > 0$, `guinandEtaSeries F x = guinandEtaSeriesLog F (Complex.log x)`. -/
theorem guinandEtaSeries_eq_guinandEtaSeriesLog {x : ℂ} (hx : 0 < x.re) :
    guinandEtaSeries F x = guinandEtaSeriesLog F (Complex.log x) := by
  have hx0 := ne_zero_of_re_pos hx
  rw [guinandEtaSeries_apply, guinandEtaSeriesLog_apply, Complex.exp_log hx0]
  congr 2; refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hc_pos : 0 < (2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) :=
      div_pos (mul_pos (pow_pos (by positivity) _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
        (Nat.cast_pos.mpr (absDiscr_pos F))
    have harg_eq : (2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ) =
        (((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) : ℝ) : ℂ) * x := by
      push_cast; ring
    have hne : (((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) : ℝ) : ℂ) *
        x ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') hx0
    rw [harg_eq, Complex.steenV_of_ne_zero _ hne, Complex.log_ofReal_mul hc_pos hx0]

private lemma fieldDivisorSum_neg_one {n : ℕ} (hn : n ≠ 0) :
    fieldDivisorSum F (-1) n = fieldDivisorSum F 1 n / (n : ℂ) := by
  have h := fieldDivisorSum_eq_cpow_mul_neg F 1 hn
  rw [Complex.cpow_one, mul_comm] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr hn)).mpr h.symm

private lemma guinandEta_term_eq (n : ℕ) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    (if n = 0 then 0 else fieldDivisorSum F (-1) n * steenVFLog F 1
        (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
          u))) =
      ((2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F - 1) *
        ((Real.pi ^ ((Module.finrank ℚ F : ℝ) / 2) : ℝ) : ℂ)) *
        (if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
          Complex.steenLog (etaSteenParamsF F)
            ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
              u)) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    let d := Module.finrank ℚ F
    have harg1 : 0 < Real.pi ^ d * (n : ℝ) / (absDiscr F : ℝ) :=
      div_pos (mul_pos (pow_pos Real.pi_pos _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
        (Nat.cast_pos.mpr (absDiscr_pos F))
    have hlog_2pi : (Real.log (Real.pi ^ d * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u +
          (d : ℂ) * (Real.log 2 : ℂ) =
        (Real.log ((2 * Real.pi) ^ d * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u := by
      have hreal : Real.log (Real.pi ^ d * (n : ℝ) / (absDiscr F : ℝ)) + (d : ℝ) * Real.log 2 =
          Real.log ((2 * Real.pi) ^ d * (n : ℝ) / (absDiscr F : ℝ)) := by
        rw [← Real.log_pow, ← Real.log_mul harg1.ne' (pow_pos two_pos d).ne']
        congr 1; rw [mul_pow]; ring
      rw [← Complex.ofReal_natCast d, ← Complex.ofReal_mul, add_right_comm, ← Complex.ofReal_add,
        hreal]
    rw [fieldDivisorSum_neg_one F hn, steenVFLog_one_two_mul F (by simpa using hu),
      ← etaSteenParamsF_def, hlog_2pi]; ring

/-- Absolute convergence of the series in `guinandEtaSeriesLog F u` for
$|\mathrm{Im}(u)| < \pi d / 2$. -/
theorem summable_guinandEtaSeriesLog {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else
      (fieldDivisorSum F 1 n / (n : ℂ)) * Complex.steenLog (etaSteenParamsF F)
        ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
          u)) := by
  let c : ℂ := (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F - 1) *
    ((Real.pi ^ ((Module.finrank ℚ F : ℝ) / 2) : ℝ) : ℂ)
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne')
  exact ((summable_fieldSteenSeriesLog F 1 hu).mul_left c⁻¹).congr fun n ↦ by
    rw [guinandEta_term_eq F n hu, inv_mul_cancel_left₀ hc0]

private lemma guinandEta_series_part_pos {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * 2 *
        fieldSteenSeriesLog F 1 u =
      (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.sqrt (absDiscr F : ℝ) : ℂ) *
        ∑' n : ℕ, (if n = 0 then 0 else
          (fieldDivisorSum F 1 n / (n : ℂ)) * Complex.steenLog (etaSteenParamsF F)
            ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
              u)) := by
  let d := Module.finrank ℚ F; let α₀ : ℝ := Real.pi ^ d / (absDiscr F : ℝ)
  have hα₀ : 0 < α₀ := div_pos (pow_pos Real.pi_pos _) (Nat.cast_pos.mpr (absDiscr_pos F))
  have hpi_d : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hpi_sqrt : Real.sqrt (Real.pi ^ d) = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
  have hpref : (α₀ : ℂ) ^ (-1 / 2 : ℂ) * ((Real.pi ^ ((d : ℝ) / 2) : ℝ) : ℂ) =
      (Real.sqrt (absDiscr F : ℝ) : ℂ) := by
    rw [ofReal_cpow_neg_half hα₀, Real.sqrt_div (pow_pos Real.pi_pos d).le, hpi_sqrt,
      Complex.ofReal_div, inv_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpi_d.ne')]
  have h2pow : 2 * (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F - 1) =
      (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) := by
    conv_rhs => rw [← Nat.sub_add_cancel (one_le_places F), pow_succ']
  rw [fieldSteenSeriesLog_apply]; simp_rw [guinandEta_term_eq F _ hu]
  rw [tsum_mul_left, ← h2pow, ← hpref]; ring

private lemma guinandEta_series_part_neg {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * 2 *
        Complex.exp (-u) * fieldSteenSeriesLog F (-1) (-u) =
      (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.sqrt (absDiscr F : ℝ) : ℂ) *
        ∑' n : ℕ, (if n = 0 then 0 else
          (fieldDivisorSum F 1 n / (n : ℂ)) * Complex.steenLog (etaSteenParamsF F)
            ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
              (-u))) := by
  let d := Module.finrank ℚ F; let α₀ : ℝ := Real.pi ^ d / (absDiscr F : ℝ)
  have hα₀ : 0 < α₀ := div_pos (pow_pos Real.pi_pos _) (Nat.cast_pos.mpr (absDiscr_pos F))
  have hα₀_ne : (α₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
  have hsum_eq : fieldSteenSeriesLog F (-1) (-u) =
      ((α₀ : ℂ)⁻¹ * Complex.exp u) * fieldSteenSeriesLog F 1 (-u) := by
    rw [fieldSteenSeriesLog_apply, fieldSteenSeriesLog_apply, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, neg_neg]
      have harg_pos : 0 < α₀ * (n : ℝ) := mul_pos hα₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have harg_eq : Real.pi ^ d * (n : ℝ) / (absDiscr F : ℝ) = α₀ * (n : ℝ) := by
        dsimp [α₀]; ring
      rw [steenVFLog_two_mul_eq F (-1) (by simpa using hu), neg_neg, neg_one_mul,
        show -((Real.log (Real.pi ^ d * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + (-u)) =
          -(Real.log (α₀ * (n : ℝ)) : ℂ) + u by rw [harg_eq]; ring,
        Complex.exp_add, Complex.exp_neg, Complex.ofReal_log harg_pos.le,
        Complex.exp_log (Complex.ofReal_ne_zero.mpr harg_pos.ne'), Complex.ofReal_mul,
        Complex.ofReal_natCast, fieldDivisorSum_neg_one F hn, mul_inv, div_eq_mul_inv]
      ring
  have hα_sqrt : (α₀ : ℂ) ^ (1 / 2 : ℂ) * (α₀ : ℂ)⁻¹ = (α₀ : ℂ) ^ (-1 / 2 : ℂ) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hα₀_ne]; congr 1; ring
  have hexp_inv : Complex.exp (-u) * Complex.exp u = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hsum_eq, ← guinandEta_series_part_pos F (by simpa using hu)]
  calc (α₀ : ℂ) ^ (1 / 2 : ℂ) * 2 * Complex.exp (-u) *
        (((α₀ : ℂ)⁻¹ * Complex.exp u) * fieldSteenSeriesLog F 1 (-u))
      = 2 * ((α₀ : ℂ) ^ (1 / 2 : ℂ) * (α₀ : ℂ)⁻¹) * (Complex.exp (-u) * Complex.exp u) *
          fieldSteenSeriesLog F 1 (-u) := by ring
    _ = (α₀ : ℂ) ^ (-1 / 2 : ℂ) * 2 * fieldSteenSeriesLog F 1 (-u) := by
        rw [hα_sqrt, hexp_inv]; ring

/-- **Theorem 2.6 (Universal cover)**: repaired `+` sign matching
Corollary 2.7 (`divisorSumExpSeries_sub_inv`). For $|\mathrm{Im}(u)| < \pi d / 2$,
$\mathcal{L}_{\mathbb{F}}(e^u) = \mathcal{L}_{\mathbb{F}}(e^{-u}) +
2^{2r_1 + 2r_2} \pi^{r_2} C_{\mathbb{F}}^2 u$. -/
theorem guinandEtaSeriesLog_eq {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    guinandEtaSeriesLog F u = guinandEtaSeriesLog F (-u) +
      (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
        (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * u := by
  let K : ℂ := (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F *
    (laurentLeadZero F : ℂ)
  have hu_neg : |(-u).im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by simpa using hu
  have hS1 : Tendsto (fun z : ℂ ↦
        ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z / 2) * 2 *
          Complex.exp (((1 - z) / 2) * u) * fieldSteenSeriesLog F z u)
      (nhdsWithin 1 ({1}ᶜ))
      (𝓝 (((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * 2 *
        fieldSteenSeriesLog F 1 u)) := by
    simpa only [sub_self, zero_div, zero_mul, Complex.exp_zero, mul_one] using
      ((continuous_guinandSeriesPart F hu).tendsto 1).mono_left nhdsWithin_le_nhds
  have hS2 : Tendsto (fun z : ℂ ↦
        ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-(-z) / 2) * 2 *
          Complex.exp (((1 - (-z)) / 2) * (-u)) * fieldSteenSeriesLog F (-z) (-u))
      (nhdsWithin 1 ({1}ᶜ))
      (𝓝 (((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * 2 *
        Complex.exp (-u) * fieldSteenSeriesLog F (-1) (-u))) := by
    simpa only [Function.comp_def, neg_neg, show ((1 - (-1 : ℂ)) / 2) * (-u) = -u by ring] using
      (((continuous_guinandSeriesPart F hu_neg).comp continuous_neg).tendsto 1).mono_left
        nhdsWithin_le_nhds
  let P1 : ℂ → ℂ := fun z ↦ K * completedZetaOmega F z *
    (Complex.exp (((z - 1) / 2) * u) - Complex.exp (((1 - z) / 2) * u))
  have hP1 : Tendsto P1 (nhdsWithin 1 ({1}ᶜ))
      (𝓝 (-((2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
        (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * u))) := by
    have hmap : Tendsto (fun z : ℂ ↦ z - 1) (nhdsWithin 1 ({1}ᶜ)) (nhdsWithin 0 ({0}ᶜ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr <| .of_forall fun z hz ↦
        mem_compl_singleton_iff.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz))⟩
      simpa only [sub_self] using ((continuous_sub_right (1 : ℂ)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    have hslope : Tendsto (fun z : ℂ ↦
          (Complex.exp (((z - 1) / 2) * u) - Complex.exp (((1 - z) / 2) * u)) / (z - 1))
        (nhdsWithin 1 ({1}ᶜ)) (𝓝 u) := by
      have ht := (tendsto_exp_sub_neg_div (u / 2)).comp hmap
      rw [show 2 * (u / 2) = u by ring] at ht
      refine ht.congr fun z ↦ ?_; dsimp only [Function.comp_apply]
      rw [show (u / 2) * (z - 1) = ((z - 1) / 2) * u by ring,
        show -(u / 2) * (z - 1) = ((1 - z) / 2) * u by ring]
    have hprod := ((tendsto_sub_one_mul_completedZetaOmega_one F).mul hslope).const_mul K
    have hlim : K * (-((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)) * u) =
        -((2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
          (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * u) := by
      have hrank := card_add_two_mul_card_eq_rank F; dsimp [K]
      rw [show 2 * nrRealPlaces F + 2 * nrComplexPlaces F =
        Module.finrank ℚ F + nrRealPlaces F by omega, pow_add]; ring
    rw [hlim] at hprod
    refine hprod.congr' (eventually_nhdsWithin_iff.mpr <| .of_forall fun z hz ↦ ?_)
    dsimp [P1]; field_simp [sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz)]
  let P2 : ℂ → ℂ := fun z ↦ K * completedZetaOmega F (-z) *
    (Complex.exp (((-z - 1) / 2) * (-u)) - Complex.exp (((1 - (-z)) / 2) * (-u)))
  have hP2 : Tendsto P2 (nhdsWithin 1 ({1}ᶜ))
      (𝓝 (K * completedZetaOmega F 2 * (Complex.exp u - Complex.exp (-u)))) := by
    have hΩ : ContinuousAt (fun z : ℂ ↦ completedZetaOmega F (-z)) 1 :=
      (analyticOnNhd_completedZetaOmega F (-1) (by simp; norm_num)).continuousAt.comp
        continuous_neg.continuousAt
    have hc : ContinuousAt P2 1 := (continuousAt_const.mul hΩ).mul (by fun_prop)
    have hP2_val : P2 1 = K * completedZetaOmega F 2 * (Complex.exp u - Complex.exp (-u)) := by
      dsimp [P2]
      rw [show ((-1 - 1 : ℂ) / 2) * (-u) = u by ring,
        show ((1 - (-1 : ℂ)) / 2) * (-u) = -u by ring,
        show (-1 : ℂ) = 1 - 2 by ring, completedZetaOmega_one_sub F 2]
    rw [← hP2_val]; exact hc.mono_left nhdsWithin_le_nhds
  have hdiff_tend : Tendsto (fun z : ℂ ↦ guinandIotaLog F z u - guinandIotaLog F (-z) (-u))
      (nhdsWithin 1 ({1}ᶜ))
      (𝓝 ((((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * 2 *
          fieldSteenSeriesLog F 1 u - (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * u) -
        (((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * 2 *
          Complex.exp (-u) * fieldSteenSeriesLog F (-1) (-u) +
          K * completedZetaOmega F 2 * (Complex.exp u - Complex.exp (-u))))) :=
    ((hS1.add hP1).sub (hS2.add hP2)).congr fun z ↦ by simp only [guinandIotaLog_apply, K, P1, P2]
  have hlim_zero := tendsto_nhds_unique hdiff_tend
    (tendsto_const_nhds.congr' (eventually_guinandIotaLog_sub_eq_zero F (Or.inr rfl) hu).symm)
  have hKΩ2 : K * completedZetaOmega F 2 =
      ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) /
          (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
        (laurentLeadZero F : ℂ) * dedekindZetaC F 2 := by
    rw [completedZetaOmega_eq_of_one_lt_re F (by norm_num : 1 < (2 : ℂ).re)]
    have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
      rw [← one_add_one_eq_two, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
    rw [show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one, hG2]
    simp only [one_pow, mul_one, Complex.cpow_one]
    have hrank := card_add_two_mul_card_eq_rank F
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2_ne : (2 : ℂ) ^ (2 * nrComplexPlaces F) ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    rw [show (4 : ℂ) ^ nrComplexPlaces F = (2 : ℂ) ^ (2 * nrComplexPlaces F) by
        rw [show (4 : ℂ) = (2 : ℂ) ^ 2 by norm_num, ← pow_mul],
      show Module.finrank ℚ F = nrRealPlaces F + 2 * nrComplexPlaces F by omega,
      pow_add (Real.pi : ℂ) (nrRealPlaces F) (2 * nrComplexPlaces F),
      show (Real.pi : ℂ) ^ (2 * nrComplexPlaces F) =
        (Real.pi : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ nrComplexPlaces F by
        rw [two_mul, pow_add],
      pow_add (Real.pi : ℂ) (nrRealPlaces F) (nrComplexPlaces F)]
    dsimp [K]; rw [show Module.finrank ℚ F = nrRealPlaces F + 2 * nrComplexPlaces F by omega,
      pow_add]; field_simp [hpi_ne, h2_ne]
  have htail (v : ℂ) : ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) * Complex.exp v /
        (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
      (laurentLeadZero F : ℂ) * dedekindZetaC F 2 =
      Complex.exp v * (K * completedZetaOmega F 2) := by
    rw [hKΩ2]; ring
  rw [guinandEtaSeriesLog_apply, guinandEtaSeriesLog_apply, ← guinandEta_series_part_pos F hu,
    ← guinandEta_series_part_neg F hu, htail u, htail (-u)]
  dsimp only [K] at hlim_zero ⊢
  linear_combination hlim_zero

/-- **Theorem 2.6 (Principal branch)**: repaired `+` sign matching
Corollary 2.7 (`divisorSumExpSeries_sub_inv`). For $\mathrm{Re}(x) > 0$,
$\mathcal{L}_{\mathbb{F}}(x) = \mathcal{L}_{\mathbb{F}}(x^{-1}) +
2^{2r_1 + 2r_2} \pi^{r_2} C_{\mathbb{F}}^2 \log(x)$. -/
theorem guinandEtaSeries_eq {x : ℂ} (hx : 0 < x.re) :
    guinandEtaSeries F x = guinandEtaSeries F x⁻¹ +
      (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
        (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * Complex.log x := by
  rw [guinandEtaSeries_eq_guinandEtaSeriesLog F hx,
    guinandEtaSeries_eq_guinandEtaSeriesLog F (inv_re_pos hx),
    Complex.log_inv x (arg_ne_pi_of_re_pos hx)]
  simpa only [mul_neg] using guinandEtaSeriesLog_eq F (abs_im_log_lt_half_pi_d F hx)

end Theorem26

/-! ### Part 5: Corollary 2.7 and Remark 2 — Ramanujan's $z = 1$ Identity and Dedekind Eta -/

section Corollary27

/-- Weighted divisor exponential series $\sum_{n = 1}^{\infty} (\sigma_1(n) / n) e^{-2\pi n x}$
from Corollary 2.7. -/
noncomputable def divisorSumExpSeries (x : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else
    (ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ) * Complex.exp (-2 * Real.pi * (n : ℂ) * x)

/-- Function-level unfolding equation for `divisorSumExpSeries`. -/
theorem divisorSumExpSeries_def :
    divisorSumExpSeries = fun x ↦ ∑' n : ℕ, if n = 0 then 0 else
      (ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ) *
        Complex.exp (-2 * Real.pi * (n : ℂ) * x) := by rfl

/-- Pointwise evaluation equation for `divisorSumExpSeries`. -/
@[simp]
theorem divisorSumExpSeries_apply (x : ℂ) :
    divisorSumExpSeries x = ∑' n : ℕ, if n = 0 then 0 else
      (ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ) *
        Complex.exp (-2 * Real.pi * (n : ℂ) * x) := by rfl

private lemma guinandEtaSeries_rat_eq {x : ℂ} (hx : 0 < x.re) :
    guinandEtaSeries ℚ x = 2 * divisorSumExpSeries x + (Real.pi / 6 : ℂ) * x := by
  have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hzeta2 : dedekindZetaC ℚ 2 = (Real.pi : ℂ) ^ 2 / 6 := by
    rw [dedekindZetaC_rat_eq_riemannZeta (by norm_num : (2 : ℂ) ≠ 1), riemannZeta_two]
  have hser : (∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum ℚ 1 n / (n : ℂ)) *
        Complex.steenV (etaSteenParamsF ℚ)
          ((2 * Real.pi : ℂ) ^ Module.finrank ℚ ℚ * (n : ℂ) * x / (absDiscr ℚ : ℂ))) =
      divisorSumExpSeries x := by
    rw [divisorSumExpSeries_apply]; refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, hrank, pow_one, absDiscr_rat, Nat.cast_one, div_one,
        fieldDivisorSum_rat, etaSteenParamsF_rat]
      rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, divisorSumC_natCast]
      have hw_re : 0 < ((2 * Real.pi : ℂ) * (n : ℂ) * x).re := by
        rw [show (2 * Real.pi : ℂ) * (n : ℂ) * x = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * x by
          push_cast; ring, Complex.re_ofReal_mul]
        exact mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hx
      rw [Complex.steenV_singleton_zero hw_re]; congr 2; ring
  rw [guinandEtaSeries_apply, hser, nrRealPlaces_rat, nrComplexPlaces_rat, absDiscr_rat,
    laurentLeadZero_rat, hzeta2]
  simp only [Nat.add_zero, pow_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring

/-- **Corollary 2.7 (`\label{Case z=1 Q}`, Eq. `\label{Id z=1 Q}`)**: for $\mathrm{Re}(x) > 0$,
$\sum_{n=1}^\infty (\sigma_1(n)/n) e^{-2\pi n x} -
\sum_{n=1}^\infty (\sigma_1(n)/n) e^{-2\pi n / x} =
\frac{\pi}{12}(x^{-1} - x) + \frac{1}{2}\log(x)$. -/
theorem divisorSumExpSeries_sub_inv {x : ℂ} (hx : 0 < x.re) :
    divisorSumExpSeries x - divisorSumExpSeries x⁻¹ =
      (Real.pi / 12 : ℂ) * (x⁻¹ - x) + (1 / 2 : ℂ) * Complex.log x := by
  have h := guinandEtaSeries_eq ℚ hx
  rw [guinandEtaSeries_rat_eq hx, guinandEtaSeries_rat_eq (inv_re_pos hx), nrRealPlaces_rat,
    nrComplexPlaces_rat, laurentLeadZero_rat] at h
  simp only [mul_one, mul_zero, add_zero, pow_zero, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] at h
  linear_combination h / 2

/-- Logarithmic $q$-series for Dedekind's $\eta$ function on the upper half-plane,
$\frac{\pi i z}{12} - \sum_{n=1}^\infty \frac{\sigma_1(n)}{n} e^{2\pi i n z}$. -/
noncomputable def etaLogSeries (z : UpperHalfPlane) : ℂ :=
  (Real.pi : ℂ) * Complex.I * (z : ℂ) / 12 - divisorSumExpSeries (-Complex.I * (z : ℂ))

/-- Function-level unfolding equation for `etaLogSeries`. -/
theorem etaLogSeries_def :
    etaLogSeries = fun z : UpperHalfPlane ↦
      (Real.pi : ℂ) * Complex.I * (z : ℂ) / 12 - divisorSumExpSeries (-Complex.I * (z : ℂ)) := by
  rfl

/-- Pointwise evaluation equation for `etaLogSeries`. -/
@[simp]
theorem etaLogSeries_apply (z : UpperHalfPlane) :
    etaLogSeries z =
      (Real.pi : ℂ) * Complex.I * (z : ℂ) / 12 - divisorSumExpSeries (-Complex.I * (z : ℂ)) := by
  rfl

private lemma summable_log_one_sub_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ Complex.log (1 - q ^ (k + 1))) := by
  have hq_pow : Summable (fun k : ℕ ↦ q ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded fun k ↦ (norm_pow q k).le
  have hgeom : Summable (fun k : ℕ ↦ -q ^ (k + 1)) := ((summable_nat_add_iff 1).mpr hq_pow).neg
  simpa only [← sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hgeom

private lemma tsum_log_one_sub_pow_eq_neg_tsum_sigma {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, Complex.log (1 - q ^ (k + 1))) =
      -(∑' n : ℕ, if n = 0 then 0 else
        (ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ) * q ^ n) := by
  let F : ℕ+ × ℕ+ → ℂ := fun p ↦ q ^ (p.1 * p.2 : ℕ) / (p.2 : ℂ)
  have hF_summ : Summable F := by
    have hnorm : Summable (fun p : ℕ+ × ℕ+ ↦ ‖q‖ ^ (p.1 * p.2 : ℕ)) := by
      simpa only [pow_zero, one_mul] using summable_prod_mul_pow (r := ‖q‖) 0 (by simpa using hq)
    refine hnorm.of_norm_bounded fun p ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_self (pow_nonneg (norm_nonneg _) _) (Nat.one_le_cast.mpr p.2.pos)
  have hlog_eq : ∀ d : ℕ+, -Complex.log (1 - q ^ (d : ℕ)) = ∑' m : ℕ+, F (d, m) := fun d ↦ by
    have hqd : ‖q ^ (d : ℕ)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq d.ne_zero
    have hhas := Complex.hasSum_taylorSeries_neg_log hqd
    rw [← hhas.tsum_eq,
      ← tsum_zero_pnat_eq_tsum_nat (f := fun m : ℕ ↦ (q ^ (d : ℕ)) ^ m / (m : ℂ))
        hhas.summable, Nat.cast_zero, div_zero, zero_add]
    exact tsum_congr fun m ↦ by simp only [F, ← pow_mul]
  have hpos_tsum : (∑' d : ℕ+, -Complex.log (1 - q ^ (d : ℕ))) =
      ∑' n : ℕ, if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ) * q ^ n := by
    calc (∑' d : ℕ+, -Complex.log (1 - q ^ (d : ℕ)))
        = ∑' d : ℕ+, ∑' m : ℕ+, F (d, m) := tsum_congr hlog_eq
      _ = ∑' p : ℕ+ × ℕ+, F p := hF_summ.tsum_prod.symm
      _ = ∑' x : Σ n : ℕ+, Nat.divisorsAntidiagonal n, F (sigmaAntidiagonalEquivProd x) :=
          (sigmaAntidiagonalEquivProd.tsum_eq F).symm
      _ = ∑' n : ℕ+, ∑' y : Nat.divisorsAntidiagonal n,
            F (divisorsAntidiagonalFactors n y) :=
          (sigmaAntidiagonalEquivProd.summable_iff.mpr hF_summ).tsum_sigma
      _ = ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ) * q ^ (n : ℕ) := by
          refine tsum_congr fun n ↦ ?_
          have hFy : ∀ y : (n : ℕ).divisorsAntidiagonal,
              F (divisorsAntidiagonalFactors n y) = q ^ (n : ℕ) / (y.1.2 : ℂ) := fun y ↦ by
            simp only [F, divisorsAntidiagonalFactors, PNat.mk_coe,
              (Nat.mem_divisorsAntidiagonal.mp y.2).1]
          simp_rw [tsum_fintype, Finset.univ_eq_attach, hFy]
          rw [(n : ℕ).divisorsAntidiagonal.sum_attach fun y ↦ q ^ (n : ℕ) / (y.2 : ℂ),
            Nat.sum_divisorsAntidiagonal fun a b ↦ q ^ (n : ℕ) / (b : ℂ),
            ArithmeticFunction.sigma_apply, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hq_ne : ((n / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
            (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
          have hmul : (d : ℂ) * ((n / d : ℕ) : ℂ) = (n : ℂ) := by
            exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          simp only [pow_one]; field_simp [Nat.cast_ne_zero.mpr n.ne_zero, hq_ne]; rw [← hmul]; ring
      _ = ∑' n : ℕ, if n = 0 then 0 else
            (ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ) * q ^ n := by
          let g : ℕ → ℂ := fun n ↦ if n = 0 then 0 else
            (ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ) * q ^ n
          have hg_summ : Summable g := by
            refine (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hq).of_norm_bounded fun n ↦ ?_
            by_cases hn : n = 0
            · simp [g, hn]
            · simp only [g, hn, ↓reduceIte, norm_mul, norm_div, Complex.norm_natCast, norm_pow,
                pow_one]
              have hsig : (ArithmeticFunction.sigma 1 n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
                have hnat : ArithmeticFunction.sigma 1 n ≤ n * n := by
                  rw [ArithmeticFunction.sigma_apply]
                  calc ∑ d ∈ n.divisors, d ^ 1
                      ≤ ∑ _ ∈ n.divisors, n :=
                        Finset.sum_le_sum fun d hd ↦ by simpa using Nat.divisor_le hd
                    _ = n.divisors.card * n := by simp
                    _ ≤ n * n := Nat.mul_le_mul_right n (Nat.card_divisors_le_self n)
                exact_mod_cast hnat
              have hdiv : (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ≤ (n : ℝ) :=
                (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr hsig
              exact mul_le_mul_of_nonneg_right hdiv (by positivity)
          rw [← tsum_zero_pnat_eq_tsum_nat hg_summ]; simp [g]
  calc (∑' k : ℕ, Complex.log (1 - q ^ (k + 1)))
      = ∑' d : ℕ+, Complex.log (1 - q ^ (d : ℕ)) :=
        (tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ Complex.log (1 - q ^ n))).symm
    _ = -(∑' d : ℕ+, -Complex.log (1 - q ^ (d : ℕ))) := by rw [← tsum_neg]; simp
    _ = -(∑' n : ℕ, if n = 0 then 0 else
          (ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ) * q ^ n) := by rw [hpos_tsum]

/-- Exponentiating `etaLogSeries z` recovers `ModularForm.eta (z : ℂ)` on the upper half-plane
(Remark 2). -/
theorem exp_etaLogSeries_eq_eta (z : UpperHalfPlane) :
    Complex.exp (etaLogSeries z) = ModularForm.eta (z : ℂ) := by
  let q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have htsum_log : (∑' k : ℕ, Complex.log (1 - q ^ (k + 1))) =
      -divisorSumExpSeries (-Complex.I * (z : ℂ)) := by
    rw [tsum_log_one_sub_pow_eq_neg_tsum_sigma hq, divisorSumExpSeries_apply]
    congr 1; refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      rw [show Complex.exp (-2 * Real.pi * (n : ℂ) * (-Complex.I * (z : ℂ))) = q ^ n by
        rw [← Complex.exp_nat_mul]; congr 1; ring]
  have hprod : Complex.exp (-divisorSumExpSeries (-Complex.I * (z : ℂ))) =
      ∏' k : ℕ, (1 - q ^ (k + 1)) := by
    rw [← htsum_log]
    exact Complex.cexp_tsum_eq_tprod (fun k ↦ by
      simpa only [ModularForm.eta_q_eq_pow] using ModularForm.one_sub_eta_q_ne_zero k z.2)
      (summable_log_one_sub_pow hq)
  have hq24 : Complex.exp ((Real.pi : ℂ) * Complex.I * (z : ℂ) / 12) =
      Function.Periodic.qParam 24 (z : ℂ) := by
    rw [Function.Periodic.qParam]; congr 1; norm_num; ring
  rw [etaLogSeries_apply, sub_eq_add_neg, Complex.exp_add, hq24, hprod, ModularForm.eta]
  simp_rw [ModularForm.eta_q_eq_pow]; rfl

private lemma etaLogSeries_transform_iff_of_eq (x : ℂ) (z : UpperHalfPlane)
    (hzx : -Complex.I * (z : ℂ) = x)
    (hzxinv : -Complex.I * ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = x⁻¹) :
    (etaLogSeries (ModularGroup.S • z) - etaLogSeries z =
      (1 / 2 : ℂ) * Complex.log (-Complex.I * (z : ℂ))) ↔
    (divisorSumExpSeries x - divisorSumExpSeries x⁻¹ =
      (Real.pi / 12 : ℂ) * (x⁻¹ - x) + (1 / 2 : ℂ) * Complex.log x) := by
  have hz_eq : (z : ℂ) = Complex.I * x := by
    rw [← hzx, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hSz_eq : ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = Complex.I * x⁻¹ := by
    rw [← hzxinv, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [etaLogSeries_apply, etaLogSeries_apply, hzx, hzxinv]
  have hlin : (Real.pi : ℂ) * Complex.I * ((ModularGroup.S • z : UpperHalfPlane) : ℂ) / 12 -
      (Real.pi : ℂ) * Complex.I * (z : ℂ) / 12 = (Real.pi / 12 : ℂ) * (x - x⁻¹) := by
    rw [hz_eq, hSz_eq]
    calc (Real.pi : ℂ) * Complex.I * (Complex.I * x⁻¹) / 12 -
          (Real.pi : ℂ) * Complex.I * (Complex.I * x) / 12
        = (Real.pi : ℂ) * (Complex.I * Complex.I) * x⁻¹ / 12 -
          (Real.pi : ℂ) * (Complex.I * Complex.I) * x / 12 := by ring
      _ = (Real.pi / 12 : ℂ) * (x - x⁻¹) := by rw [Complex.I_mul_I]; ring
  have heta : ((Real.pi : ℂ) * Complex.I * ((ModularGroup.S • z : UpperHalfPlane) : ℂ) / 12 -
        divisorSumExpSeries x⁻¹) -
      ((Real.pi : ℂ) * Complex.I * (z : ℂ) / 12 - divisorSumExpSeries x) =
      (divisorSumExpSeries x - divisorSumExpSeries x⁻¹) - (Real.pi / 12 : ℂ) * (x⁻¹ - x) := by
    linear_combination hlin
  rw [heta, sub_eq_iff_eq_add']

/-- Equivalence between Corollary 2.7 and the transformation formula for the
logarithm of Dedekind's $\eta$ function (Remark 2). -/
theorem divisorSumExpSeries_iff_etaLogSeries_transform :
    (∀ x : ℂ, 0 < x.re →
      divisorSumExpSeries x - divisorSumExpSeries x⁻¹ =
        (Real.pi / 12 : ℂ) * (x⁻¹ - x) + (1 / 2 : ℂ) * Complex.log x) ↔
    (∀ z : UpperHalfPlane,
      etaLogSeries (ModularGroup.S • z) - etaLogSeries z =
        (1 / 2 : ℂ) * Complex.log (-Complex.I * (z : ℂ))) := by
  constructor
  · intro h z
    let x : ℂ := -Complex.I * (z : ℂ)
    have hzxinv : -Complex.I * ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = x⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
      dsimp [x]; field_simp [UpperHalfPlane.ne_zero z, Complex.I_ne_zero]; rw [Complex.I_sq]
    exact (etaLogSeries_transform_iff_of_eq x z rfl hzxinv).mpr (h x (by simp [x, z.im_pos]))
  · intro h x hx
    let z : UpperHalfPlane := ⟨Complex.I * x, by simpa using hx⟩
    have hzx : -Complex.I * (z : ℂ) = x := by
      change -Complex.I * (Complex.I * x) = x
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have hzxinv : -Complex.I * ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = x⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg]
      change -Complex.I * -(Complex.I * x)⁻¹ = x⁻¹
      field_simp [ne_zero_of_re_pos hx, Complex.I_ne_zero]
    exact (etaLogSeries_transform_iff_of_eq x z hzx hzxinv).mp (h z)

/-- Modular inversion formula $\eta(-1 / z) = (-i z)^{1/2} \eta(z)$ on the upper half-plane,
derived from the `etaLogSeries` transformation via `exp_etaLogSeries_eq_eta`. -/
theorem eta_neg_inv_eq_cpow_mul_eta (z : UpperHalfPlane) :
    ModularForm.eta (-(z : ℂ)⁻¹) =
      (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * ModularForm.eta (z : ℂ) := by
  have hlog := divisorSumExpSeries_iff_etaLogSeries_transform.mp
    (fun _ hx ↦ divisorSumExpSeries_sub_inv hx) z
  have hexp := congrArg Complex.exp hlog
  have hx_ne : -Complex.I * (z : ℂ) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.zero_re, neg_neg,
      UpperHalfPlane.coe_im] at hre
    exact z.im_pos.ne' hre
  rw [Complex.exp_sub, exp_etaLogSeries_eq_eta, exp_etaLogSeries_eq_eta,
    UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, mul_comm (1 / 2 : ℂ),
    ← Complex.cpow_def_of_ne_zero hx_ne] at hexp
  exact (div_eq_iff (ModularForm.eta_ne_zero z.2)).mp hexp

end Corollary27

end Papers.arxiv_2608_07094
