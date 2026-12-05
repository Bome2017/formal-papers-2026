module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Fluctuation Scale Existence, Counterexample, and Auxiliary Local Lévy Measure Estimates

Formalizes the fluctuation-scale construction (`\label{eqn.002}`), the Example 1.2 counterexample,
and Propositions 2.1–2.6 of `arXiv:2608.11637` under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology Asymptotics

/-! ### 1. Weak Law of Large Numbers and Fluctuation Scale Construction -/

private abbrev ofR := ENNReal.ofReal
private abbrev cisSub (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I

private lemma lt_of_ceil_lt {a : ℝ} {n : ℕ} (h : ⌈a⌉₊ < n) : a < (n : ℝ) :=
  (Nat.le_ceil a).trans_lt (Nat.cast_lt.mpr h)

private lemma tendsto_enorm_zero {g : ℝ → ℝ≥0∞}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ x in atTop, g x ≤ ofR ε) : Tendsto g atTop (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
    rcases eq_or_ne ε ∞ with rfl | ht; · exact Eventually.of_forall fun _ ↦ le_top
    simpa only [ENNReal.ofReal_toReal ht] using h ε.toReal (ENNReal.toReal_pos hε.ne' ht)

section FluctuationScale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ}

/-- Weak law of large numbers: $\mathbf{P}(|X_t| / t \ge \varepsilon) \to 0$ as $t \to \infty$. -/
theorem tendsto_prob_abs_div_ge_zero (hX : IsCenteredLevyProcess P X σ ν) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦ P {ω | ε ≤ |X t ω| / t}) atTop (𝓝 0) := by
  have hP := hX.isProbabilityMeasure; rw [tendsto_iff_seq_tendsto]; intro s hs
  let s' := fun n ↦ max (s n) 1; have hs1 (n : ℕ) : 1 ≤ s' n := le_max_right _ _
  have hst : Tendsto s' atTop atTop := tendsto_atTop_mono (fun _ ↦ le_max_left _ _) hs
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨P.map (fun ω ↦ X (s' n) ω / s' n),
    (Measure.isProbabilityMeasure_map_iff ((hX.isLevyProcess.measurable_eval
      (zero_le_one.trans (hs1 n))).div_const _).aemeasurable).mpr hP⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have hweak : Tendsto μs atTop (𝓝 μ₀) := ProbabilityMeasure.tendsto_of_tendsto_charFun fun z ↦ by
    rw [show charFun (μ₀ : Measure ℝ) z = 1 by simp [μ₀, charFun_dirac]]
    let F : ℕ → ℝ → ℂ := fun n y ↦ (s' n : ℂ) * cisSub (z / s' n * y)
    have hchar (n : ℕ) : charFun (μs n : Measure ℝ) z =
        Complex.exp ((-(σ ^ 2 / 2 * z ^ 2 / s' n) : ℝ) + ∫ y, F n y ∂ν) := by
      have hp := zero_lt_one.trans_le (hs1 n)
      change charFun (P.map (fun ω ↦ X (s' n) ω / s' n)) z = _
      rw [charFun_apply_real, integral_map ((hX.isLevyProcess.measurable_eval hp.le).div_const
        (s' n)).aemeasurable (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp ((z : ℂ) * (x : ℝ) * Complex.I)).aestronglyMeasurable,
        show (fun ω ↦ Complex.exp ((z : ℂ) * (X (s' n) ω / s' n : ℝ) * Complex.I)) =
          fun ω ↦ Complex.exp (((z / s' n * X (s' n) ω : ℝ) : ℂ) * Complex.I) by
          ext ω; push_cast; ring_nf,
        hX.charFun_eval hp.le (z / s' n), mul_add, ← integral_const_mul]
      congr 2; push_cast; field_simp [hp.ne']
    have hF_le (n : ℕ) (y : ℝ) :
        ‖F n y‖ ≤ s' n * (3 * min |z / s' n * y| ((z / s' n * y) ^ 2)) := by
      have hp := zero_lt_one.trans_le (hs1 n)
      have hmin (θ : ℝ) : ‖cisSub θ‖ ≤ 3 * min |θ| (θ ^ 2) := by
        let w : ℂ := (θ : ℂ) * Complex.I; have hw : ‖w‖ = |θ| := by simp [w, Complex.norm_real]
        rcases le_or_gt |θ| 1 with hθ | hθ
        · have h1 := (Complex.norm_exp_sub_one_sub_id_le (hw ▸ hθ)).trans_eq (by rw [hw, sq_abs])
          rw [min_eq_right (by rw [← sq_abs]; nlinarith [abs_nonneg θ])]; nlinarith [sq_nonneg θ]
        · have h2 : ‖Complex.exp w - 1‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by simp [w, Complex.norm_exp_ofReal_mul_I]; norm_num)
          rw [min_eq_left (by rw [← sq_abs]; nlinarith)]
          linarith [norm_sub_le (Complex.exp w - 1) w, hw]
      dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
      exact mul_le_mul_of_nonneg_left (hmin _) hp.le
    have hF_sq (n : ℕ) (y : ℝ) : ‖F n y‖ ≤ 3 * z ^ 2 * y ^ 2 / s' n := by
      have hp := zero_lt_one.trans_le (hs1 n)
      exact (hF_le n y).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hp.le).trans_eq
        (by field_simp [hp.ne']))
    have hint : Tendsto (fun n ↦ ∫ y, F n y ∂ν) atTop (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (F := F)
        (f := fun _ ↦ (0 : ℂ)) (fun y ↦ 3 * max |z| (z ^ 2) * min |y| (y ^ 2))
        (fun n ↦ (by dsimp only [F, cisSub]; fun_prop : Continuous (F n)).aestronglyMeasurable)
        (hX.integrable_min_abs_sq.const_mul _) (fun n ↦ ae_of_all _ fun y ↦ by
          have hp := zero_lt_one.trans_le (hs1 n)
          rw [mul_min_of_nonneg _ _ (by positivity)]
          refine le_min ((hF_le n y).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (min_le_left _ _) (by positivity)) hp.le).trans ?_)) ((hF_sq n y).trans ?_)
          · rw [abs_mul, abs_div, abs_of_pos hp,
              show s' n * (3 * (|z| / s' n * |y|)) = 3 * |z| * |y| by field_simp [hp.ne']]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (abs_nonneg y)
          · rw [show 3 * z ^ 2 * y ^ 2 / s' n = 3 * (z ^ 2 / s' n) * y ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((div_le_self (sq_nonneg z) (hs1 n)).trans (le_max_right _ _)) (by positivity))
              (sq_nonneg y))
        (ae_of_all _ fun y ↦ squeeze_zero_norm (fun n ↦ hF_sq n y)
          (by simpa using (tendsto_const_nhds (x := 3 * z ^ 2 * y ^ 2)).div_atTop hst))
    have hg : Tendsto (fun n ↦ ((-(σ ^ 2 / 2 * z ^ 2 / s' n) : ℝ) : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp
        (by simpa using ((tendsto_const_nhds (x := σ ^ 2 / 2 * z ^ 2)).div_atTop hst).neg)
    simp_rw [hchar]; simpa only [Complex.exp_zero, Function.comp_def] using
      (Complex.continuous_exp.tendsto 0).comp (by simpa only [add_zero] using hg.add hint)
  let F : Set ℝ := {u : ℝ | ε ≤ |u|}
  have hFc : IsClosed F := isClosed_le continuous_const continuous_abs
  have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak hFc
  rw [show (μ₀ : Measure ℝ) F = 0 by
    simp [μ₀, Measure.dirac_apply' _ hFc.measurableSet, F, not_le.mpr hε]] at hls
  refine (tendsto_of_le_liminf_of_limsup_le zero_le hls).congr' ?_
  filter_upwards [hs.eventually_ge_atTop 1] with n hn; have hp := zero_lt_one.trans_le hn
  change (P.map (fun ω ↦ X (s' n) ω / s' n)) F = P {ω | ε ≤ |X (s n) ω| / s n}
  rw [show s' n = s n from max_eq_left hn, Measure.map_apply
    ((hX.isLevyProcess.measurable_eval hp.le).div_const _) hFc.measurableSet]
  congr 1; ext ω; simp [F, abs_div, abs_of_pos hp]

private lemma monotone_piecewise_Icc {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT : StrictMono T)
    (hunb : ∀ y : ℝ, ∃ k : ℕ, y ≤ T k) {f : ℝ → ℝ} (hneg : MonotoneOn f (Iic 0))
    (hpiece : ∀ n : ℕ, MonotoneOn f (Icc (T n) (T (n + 1)))) : Monotone f := by
  have h_upto (m : ℕ) : MonotoneOn f (Iic (T m)) := by
    induction m with
    | zero => simpa only [hT0] using hneg
    | succ n ih =>
      intro x hx y hy hxy; by_cases hx' : x ≤ T n
      · exact if hy' : y ≤ T n then ih hx' hy' hxy else (ih hx' le_rfl hx').trans
          (hpiece n ⟨le_rfl, (hT n.lt_succ_self).le⟩ ⟨le_of_not_ge hy', hy⟩ (le_of_not_ge hy'))
      · exact hpiece n ⟨le_of_not_ge hx', hxy.trans hy⟩ ⟨(le_of_not_ge hx').trans hxy, hy⟩ hxy
  intro x y hxy; obtain ⟨k, hk⟩ := hunb y; exact h_upto k (hxy.trans hk) hk hxy

/-- Every centered Lévy process admits a normalized scale $b \in \mathrm{RV}_1^\infty$ satisfying
`SatisfiesFluctuationScale` for $\alpha \in (1, 2]$. -/
theorem exists_fluctuationScale_of_centeredLevy {α : ℝ} (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) :
    ∃ b : ℝ → ℝ, IsNormalizedScale b ∧ IsRegularlyVarying b 1 ∧
      SatisfiesFluctuationScale P X α b := by
  classical
  have hP := hX.isProbabilityMeasure
  have hexR (k : ℕ) : ∃ M : ℝ, ∀ t ≥ M,
      P {ω | 1 / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ |X t ω| / t} ≤ ofR (1 / ((k + 2 : ℕ) : ℝ)) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp <| (tendsto_prob_abs_div_ge_zero hX
      (ε := 1 / ((k + 2 : ℕ) : ℝ) ^ 2) (by positivity)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (k + 2 : ℕ))))
    exact ⟨M, fun t ht ↦ (hM t ht).le⟩
  let T : ℕ → ℝ := Nat.rec 0 fun j tj ↦ if j = 0 then 1 else
    max (((j : ℝ) + 1) * tj) (max ((j + 1 : ℕ) : ℝ) (Classical.choose (hexR (j - 1))))
  have hT0 : T 0 = 0 := rfl; have hT1 : T 1 = 1 := rfl
  have hT2 (k : ℕ) : T (k + 2) = max ((((k + 1 : ℕ) : ℝ) + 1) * T (k + 1))
      (max ((k + 2 : ℕ) : ℝ) (Classical.choose (hexR k))) := ite_eq_right (Nat.succ_ne_zero k)
  have hTn : ∀ n : ℕ, (n : ℝ) ≤ T n
    | 0 => by simp [hT0] | 1 => by simp [hT1]
    | k + 2 => by rw [hT2 k]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hTr (n : ℕ) (hn : 1 ≤ n) : ((n : ℝ) + 1) * T n ≤ T (n + 1) := by
    rcases n with _ | k; · omega
    rw [hT2 k]; exact le_max_left _ _
  have hTs : StrictMono T := strictMono_nat_of_lt_succ fun n ↦ by
    rcases n with _ | k; · simp [hT0, hT1]
    have hp := (Nat.cast_pos.mpr k.succ_pos).trans_le (hTn (k + 1))
    have hr := hTr (k + 1) k.succ_pos; push_cast at hr; nlinarith
  have hTp (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : T n ≤ t) :
      P {ω | 1 / (n : ℝ) ^ 2 ≤ |X t ω| / t} ≤ ofR (1 / (n : ℝ)) := by
    rcases n with _ | _ | k; · omega
    · norm_num; exact prob_le_one
    · rw [hT2 k] at ht
      exact Classical.choose_spec (hexR k) t
        (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  have hTd (n : ℕ) : 0 < T (n + 1) - T n := sub_pos.mpr (hTs n.lt_succ_self)
  have hxi (t : ℝ) : ∃ k : ℕ, t < T (k + 1) := ⟨⌊max t 0⌋₊ + 1, by
    have h1 := (le_max_left t 0).trans_lt (Nat.lt_floor_add_one _)
    have h2 := hTn (⌊max t 0⌋₊ + 2); push_cast at h2 ⊢; linarith⟩
  let idx (t : ℝ) : ℕ := Nat.find (hxi t)
  have hilt (t : ℝ) : t < T (idx t + 1) := Nat.find_spec (hxi t)
  have hile {t : ℝ} (ht : 0 ≤ t) : T (idx t) ≤ t := by
    cases hm : idx t with
    | zero => simpa [hT0] using ht
    | succ m => exact not_lt.mp (Nat.find_min (hxi t) (by change m < idx t; omega))
  have hige {N : ℕ} {t : ℝ} (ht : T N ≤ t) : N ≤ idx t := not_lt.mp fun hlt ↦
    not_lt_of_ge ((hTs.monotone (Nat.succ_le_of_lt hlt)).trans ht) (hilt t)
  have hieq {t : ℝ} {n : ℕ} (hlo : T n ≤ t) (hhi : t < T (n + 1)) : idx t = n :=
    le_antisymm (Nat.find_min' (hxi _) hhi) (hige hlo)
  let ℓ (t : ℝ) : ℝ := (idx t : ℝ) + (t - T (idx t)) / (T (idx t + 1) - T (idx t))
  have hℓk (n : ℕ) : ℓ (T n) = n := by
    dsimp only [ℓ]; rw [hieq le_rfl (hTs n.lt_succ_self), sub_self, zero_div, add_zero]
  have hℓp {n : ℕ} {t : ℝ} (hlo : T n ≤ t) (hhi : t ≤ T (n + 1)) :
      ℓ t = (n : ℝ) + (t - T n) / (T (n + 1) - T n) := by
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · rw [hℓk (n + 1), div_self (hTd n).ne']; push_cast; ring
    · dsimp only [ℓ]; rw [hieq hlo hlt]
  have hℓb {t : ℝ} (ht : 0 ≤ t) : (idx t : ℝ) ≤ ℓ t ∧ ℓ t < (idx t : ℝ) + 1 :=
    ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hile ht)) (hTd _).le), by
      have hd := (div_lt_one (hTd (idx t))).mpr (sub_lt_sub_right (hilt t) _)
      dsimp only [ℓ]; linarith⟩
  have hℓm : Monotone ℓ := monotone_piecewise_Icc hT0 hTs (fun y ↦ ⟨idx y + 1, (hilt y).le⟩)
    (fun x hx y hy hxy ↦ by
      have hlt {z : ℝ} (hz : z < 1) : ℓ z = z := by
        have h0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hxi z) (by simpa [hT1]))
        dsimp only [ℓ]
        rw [show idx z = 0 from h0, Nat.cast_zero, zero_add, hT0, zero_add, hT1]; ring
      rwa [hlt ((mem_Iic.mp hx).trans_lt zero_lt_one), hlt ((mem_Iic.mp hy).trans_lt zero_lt_one)])
    (fun n x hx y hy hxy ↦ by
      rw [hℓp hx.1 hx.2, hℓp hy.1 hy.2]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (hTd n).le))
  have hℓg {t : ℝ} (ht : 1 ≤ t) : 1 ≤ ℓ t :=
    (by simpa [hT1] using (hℓk 1).symm : (1 : ℝ) = ℓ 1) ▸ hℓm ht
  have hℓs : IsSlowlyVarying ℓ := by
    have h_ge1 (c : ℝ) (hc : 1 ≤ c) : Tendsto (fun t ↦ ℓ (c * t) / ℓ t) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let N := max 1 (max ⌈c⌉₊ (⌈2 / ε⌉₊ + 1)); refine ⟨T N, fun t ht ↦ ?_⟩
      have ht0 := ((Nat.cast_pos.mpr (by omega : 0 < N)).trans_le (hTn N)).le.trans ht
      let n := idx t; have hN := hige ht
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_left _ _).trans hN)
      have hc_le : c ≤ (n : ℝ) + 2 := (Nat.le_ceil c).trans
        ((Nat.cast_le.mpr (le_trans (le_max_left _ _) ((le_max_right _ _).trans hN))).trans
          (by linarith))
      have hct_lt : c * t < T (n + 2) :=
        (mul_lt_mul_of_pos_left (hilt t) (zero_lt_one.trans_le hc)).trans_le <|
          (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg (n + 1) |>.trans (hTn (n + 1)))).trans
            (by have hr := hTr (n + 1) (by omega); push_cast at hr; linarith)
      have hℓct : ℓ (c * t) < (n : ℝ) + 2 := by
        have hb := (hℓb (mul_nonneg (zero_le_one.trans hc) ht0)).2
        have hci : (idx (c * t) : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.find_min' (hxi (c * t)) hct_lt
        linarith
      have hge1 := (one_le_div (hn0.trans_le (hℓb ht0).1)).mpr (hℓm (le_mul_of_one_le_left ht0 hc))
      have hle_rat := (div_le_div₀ (by positivity) hℓct.le hn0 (hℓb ht0).1).trans_eq
        (by field_simp : ((n : ℝ) + 2) / n = 1 + 2 / n)
      have h2n : 2 / (n : ℝ) < ε := (div_lt_iff₀ hn0).mpr (by
        have hc2 := lt_of_ceil_lt (a := 2 / ε) (n := n) (by dsimp [N] at hN; omega)
        linarith [(div_lt_iff₀ hε).mp hc2])
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    rw [isSlowlyVarying_iff]
    refine ⟨(eventually_ge_atTop 1).mono fun t ht ↦ zero_lt_one.trans_le (hℓg ht), fun c hc ↦ ?_⟩
    rcases le_or_gt 1 c with hc1 | hc1; · exact h_ge1 c hc1
    have hinv := ((h_ge1 c⁻¹ ((one_le_inv₀ hc).mpr hc1.le)).comp
      (tendsto_id.const_mul_atTop' hc)).inv₀ one_ne_zero
    rw [inv_one] at hinv; exact hinv.congr' ((eventually_ge_atTop 1).mono fun t _ ↦ by
      dsimp only [Function.comp_def, id_eq]; rw [inv_mul_cancel_left₀ hc.ne', inv_div])
  let b (t : ℝ) : ℝ := if t ≤ 1 then 1 else t / ℓ t
  have hb_eq {t : ℝ} (ht : 1 ≤ t) : b t = t / ℓ t := by
    dsimp only [b]; split_ifs with h
    · rw [le_antisymm h ht, show (1 : ℝ) = T 1 from hT1.symm, hℓk 1]; norm_num
    · rfl
  have hb_mono : Monotone b := monotone_piecewise_Icc hT0 hTs (fun y ↦ ⟨idx y + 1, (hilt y).le⟩)
    (fun x hx y hy _ ↦ by
      simp [b, (mem_Iic.mp hx).trans zero_le_one, (mem_Iic.mp hy).trans zero_le_one])
    (fun n x hx y hy hxy ↦ by
      cases n with
      | zero => simp [b, hT1 ▸ hx.2, hT1 ▸ hy.2]
      | succ k =>
        let m := k + 1; have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr k.succ_pos
        have hx1 := hm1.trans ((hTn m).trans hx.1)
        rw [hb_eq hx1, hb_eq (hx1.trans hxy), div_le_div_iff₀ (zero_lt_one.trans_le (hℓg hx1))
          (zero_lt_one.trans_le (hℓg (hx1.trans hxy))), hℓp hx.1 hx.2, hℓp hy.1 hy.2]
        refine le_of_mul_le_mul_right ?_ (hTd m)
        rw [mul_assoc, mul_assoc, add_mul, add_mul, div_mul_cancel₀ _ (hTd m).ne',
          div_mul_cancel₀ _ (hTd m).ne']
        have hTm : T m ≤ T (m + 1) - T m := by
          have h1 := le_mul_of_one_le_left (zero_le_one.trans (hm1.trans (hTn m))) hm1
          linarith [h1, hTr m k.succ_pos]
        nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
          (sub_nonneg.mpr (hTm.trans (le_mul_of_one_le_left (hTd m).le hm1)))])
  have hb_pos (t : ℝ) : 0 < b t := by
    rcases le_or_gt t 1 with h | h; · simp [b, h]
    rw [hb_eq h.le]; exact div_pos (zero_lt_one.trans h) (zero_lt_one.trans_le (hℓg h.le))
  have hb_rv : IsRegularlyVarying b 1 := by
    have hr := (isRegularlyVarying_rpow 1).div hℓs.isRegularlyVarying
    rw [sub_zero] at hr; exact hr.congr ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
      dsimp only; rw [Real.rpow_one, hb_eq ht.le])
  refine ⟨b, isNormalizedScale_iff.mpr ⟨by simp [b], hb_mono.monotoneOn _⟩, hb_rv,
    satisfiesFluctuationScale_iff.mpr ⟨hb_pos, ⟨0, hb_mono.monotoneOn _⟩,
      hb_rv.isORegularlyVarying, ?_, ?_, ?_⟩⟩
  · have hβ : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hα.1)).mpr hα.1)
    have htend : Tendsto (fun t : ℝ ↦ b t / t ^ (1 / α)) atTop atTop :=
      (hℓs.inv.tendsto_rpow_mul_atTop hℓm.measurable.inv hβ).congr'
        ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
          dsimp only; rw [hb_eq ht.le, Real.rpow_sub (zero_lt_one.trans ht), Real.rpow_one]; ring)
    exact lt_of_lt_of_le zero_lt_one (le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩
      ((htend.eventually_ge_atTop 1).mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx))
  · have hℓ_top : Tendsto ℓ atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
      ⟨T ⌈max B 0⌉₊, fun t ht ↦ ((le_max_left B 0).trans (Nat.le_ceil _)).trans
        ((hℓk ⌈max B 0⌉₊).symm ▸ hℓm ht)⟩
    have hbt0 : Tendsto (fun t : ℝ ↦ b t / t) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hℓ_top).congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
        have ht0 := zero_lt_one.trans_le ht; have hℓ0 := zero_lt_one.trans_le (hℓg ht)
        dsimp only [Function.comp_def]; rw [hb_eq ht]; field_simp [ht0.ne', hℓ0.ne'])
    exact ((continuous_coe_real_ereal.tendsto 0).comp hbt0).limsup_eq
  · have hprob0 (K : ℝ) (hK : 0 < K) :
        Tendsto (fun t : ℝ ↦ P {ω | K * b t ≤ |X t ω|}) atTop (𝓝 0) :=
      tendsto_enorm_zero fun ε hε ↦ by
        let N := max 2 (max (⌈2 / K⌉₊ + 1) (⌈ε⁻¹⌉₊ + 1))
        filter_upwards [eventually_ge_atTop (T N)] with t ht
        let n := idx t; have hN := hige ht
        have ht1 := ((Nat.one_le_cast.mpr (by omega : 1 ≤ N)).trans (hTn N)).trans ht
        have ht0 := zero_lt_one.trans_le ht1; have hℓ0 := zero_lt_one.trans_le (hℓg ht1)
        have hKn : 2 < K * (n : ℝ) :=
          (div_lt_iff₀' hK).mp (lt_of_ceil_lt (by dsimp [N] at hN; omega))
        have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left 2 _).trans hN)
        have hℓ_lt := (hℓb ht0.le).2
        have hsub : {ω | K * b t ≤ |X t ω|} ⊆ {ω | 1 / (n : ℝ) ^ 2 ≤ |X t ω| / t} :=
          fun ω (hω : K * b t ≤ |X t ω|) ↦ by
            change 1 / (n : ℝ) ^ 2 ≤ |X t ω| / t
            rw [hb_eq ht1, ← mul_div_assoc, div_le_iff₀ hℓ0] at hω
            exact ((div_le_div_iff₀ (by positivity) hℓ0).mpr (by nlinarith)).trans
              ((div_le_div_iff₀ hℓ0 ht0).mpr hω)
        refine ((measure_mono hsub).trans (hTp n (by omega) (hile ht0.le))).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [one_div]; exact (inv_le_comm₀ (by positivity) hε).mpr
          (lt_of_ceil_lt (a := ε⁻¹) (n := n) (by dsimp [N] at hN; omega)).le
    have hconst : (fun K : ℝ ↦ limsup (fun t ↦ P {ω | K * b t ≤ |X t ω|}) atTop) =ᶠ[atTop]
        fun _ ↦ (0 : ℝ≥0∞) := (eventually_gt_atTop (0 : ℝ)).mono fun K hK ↦ (hprob0 K hK).limsup_eq
    rw [limsup_congr hconst, limsup_const]

end FluctuationScale

/-! ### 2. Oscillating Pareto Lévy Measure Counterexample -/

/-- Piecewise-weighted Pareto density on $[1, \infty)$ oscillating on dyadic fractional parts. -/
def oscillatingParetoDensity (α ε x : ℝ) : ℝ :=
  if 1 ≤ x then (if x - Int.floor x < 1 / 2 then 1 else 2) * x ^ (-1 - α - ε) else 0
lemma oscillatingParetoDensity_def (α ε x : ℝ) :
    oscillatingParetoDensity α ε x =
      if 1 ≤ x then (if x - Int.floor x < 1 / 2 then 1 else 2) * x ^ (-1 - α - ε) else 0 := by rfl

/-- Lévy measure on $\mathbb{R}$ with Lebesgue density `oscillatingParetoDensity α ε`. -/
def oscillatingParetoLevyMeasure (α ε : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (oscillatingParetoDensity α ε x))
lemma oscillatingParetoLevyMeasure_def (α ε : ℝ) :
    oscillatingParetoLevyMeasure α ε =
      volume.withDensity (fun x ↦ ENNReal.ofReal (oscillatingParetoDensity α ε x)) := by rfl

private abbrev opD := oscillatingParetoDensity
private abbrev opM := oscillatingParetoLevyMeasure
private lemma measurable_opDensity (α ε : ℝ) : Measurable (opD α ε) :=
  Measurable.ite measurableSet_Ici ((Measurable.ite (measurableSet_lt
    (measurable_id.sub ((measurable_of_countable ((↑) : ℤ → ℝ)).comp Int.measurable_floor))
    measurable_const) measurable_const measurable_const).mul
    (measurable_id.pow_const (-1 - α - ε))) measurable_const
private lemma opDensity_bounds {α ε x : ℝ} (hx : 1 ≤ x) :
    x ^ (-1 - α - ε) ≤ opD α ε x ∧ opD α ε x ≤ 2 * x ^ (-1 - α - ε) := by
  have hp := Real.rpow_nonneg (zero_le_one.trans hx) (-1 - α - ε)
  dsimp only [opD, oscillatingParetoDensity]; rw [ite_eq_left hx]
  split_ifs <;> constructor <;> linarith
private lemma opMeasure_Ioc_bounds {α ε a b lo hi : ℝ} (hab : a ≤ b) (hlo0 : 0 ≤ lo)
    (hhi0 : 0 ≤ hi) (ha1 : 1 ≤ a) (hp : -1 - α - ε ≤ 0)
    (hbd : ∀ x ∈ Ioc a b, lo ≤ opD α ε x ∧ opD α ε x ≤ hi) :
    (b - a) * lo ≤ (opM α ε).real (Ioc a b) ∧ (opM α ε).real (Ioc a b) ≤ (b - a) * hi := by
  have htop : opM α ε (Ioc a b) ≤ ofR 2 * ofR (b - a) := by
    rw [opM, oscillatingParetoLevyMeasure_def, withDensity_apply _ measurableSet_Ioc]
    exact (setLIntegral_mono measurable_const fun x (hx : x ∈ Ioc a b) ↦
      ENNReal.ofReal_le_ofReal <| (opDensity_bounds (ha1.trans hx.1.le)).2.trans
        (mul_le_of_le_one_right zero_le_two
          (Real.rpow_le_one_of_one_le_of_nonpos (ha1.trans hx.1.le) hp))).trans_eq
      (by rw [setLIntegral_const, Real.volume_Ioc])
  have hm_ne : opM α ε (Ioc a b) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) htop
  have hle : ofR lo * ofR (b - a) ≤ opM α ε (Ioc a b) := by
    rw [opM, oscillatingParetoLevyMeasure_def, withDensity_apply _ measurableSet_Ioc]
    exact le_trans (by rw [setLIntegral_const, Real.volume_Ioc]) (setLIntegral_mono
      (measurable_opDensity α ε).ennreal_ofReal fun x hx ↦ ENNReal.ofReal_le_ofReal (hbd x hx).1)
  have hge : opM α ε (Ioc a b) ≤ ofR hi * ofR (b - a) := by
    rw [opM, oscillatingParetoLevyMeasure_def, withDensity_apply _ measurableSet_Ioc]
    exact (setLIntegral_mono measurable_const fun x hx ↦
      ENNReal.ofReal_le_ofReal (hbd x hx).2).trans_eq (by rw [setLIntegral_const, Real.volume_Ioc])
  refine ⟨?_, ?_⟩
  · simpa [measureReal_def, ENNReal.toReal_ofReal hlo0, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      mul_comm] using ENNReal.toReal_mono hm_ne hle
  · simpa [measureReal_def, ENNReal.toReal_ofReal hhi0, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      mul_comm] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hge
private lemma opMeasure_window_bounds {α ε δ x : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2) (_hε : 0 < ε)
    (_hδ : 0 < δ) (hx : max 1 δ ≤ x) :
    δ * (2 : ℝ) ^ (-1 - α - ε) * x ^ (-1 - α - ε) ≤ (opM α ε).real (Ioc x (x + δ)) ∧
      (opM α ε).real (Ioc x (x + δ)) ≤ 2 * δ * x ^ (-1 - α - ε) := by
  let p := -1 - α - ε; have hp : p < 0 := by dsimp only [p]; linarith [hα.1]
  have hx1 := (le_max_left 1 δ).trans hx; have hxδ := (le_max_right 1 δ).trans hx
  have hx0 := zero_lt_one.trans_le hx1
  have hbd := opMeasure_Ioc_bounds (α := α) (ε := ε) (a := x) (b := x + δ) (lo := (x + δ) ^ p)
    (hi := 2 * x ^ p) (by linarith) (by positivity) (by positivity) hx1 hp.le fun t ht ↦
      ⟨(Real.rpow_le_rpow_of_nonpos (hx0.trans ht.1) ht.2 hp.le).trans
          (opDensity_bounds (hx1.trans ht.1.le)).1,
        (opDensity_bounds (hx1.trans ht.1.le)).2.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0 ht.1.le hp.le) zero_le_two)⟩
  have h2x : (2 : ℝ) ^ p * x ^ p ≤ (x + δ) ^ p := (Real.mul_rpow zero_le_two hx0.le) ▸
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hp.le
  exact ⟨by dsimp only [p] at hbd h2x ⊢; nlinarith, by dsimp only [p] at hbd ⊢; linarith⟩
private lemma integrable_opMeasure {α ε : ℝ} {f : ℝ → ℝ} (hf : Measurable f) {q : ℝ} (hq : q < -1)
    (hbd : ∀ x > 1, ‖f x‖ * opD α ε x ≤ 2 * x ^ q) : Integrable f (opM α ε) := by
  have hm := (measurable_opDensity α ε).ennreal_ofReal
  rw [opM, oscillatingParetoLevyMeasure_def,
    integrable_withDensity_iff hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_Ioi_rpow_of_lt hq zero_lt_one).const_mul 2)).mono'
    (hf.mul hm.ennreal_toReal).aestronglyMeasurable ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx1
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · simp [opD, oscillatingParetoDensity, not_le.mpr hlt,
      indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from not_lt.mpr hlt.le)]
  · exact absurd rfl hx1
  · have hn : 0 ≤ opD α ε x := (Real.rpow_nonneg (zero_le_one.trans hgt.le) _).trans
      (opDensity_bounds hgt.le).1
    rw [indicator_of_mem hgt, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal hn]; exact hbd x hgt

/-- `oscillatingParetoLevyMeasure α ε` is a Lévy measure integrating $x^\alpha$ on $(1, \infty)$. -/
theorem isLevyMeasure_oscillatingParetoLevyMeasure {α ε : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2)
    (hε : 0 < ε) :
    IsLevyMeasure (oscillatingParetoLevyMeasure α ε) ∧
      IntegrableOn (fun x : ℝ ↦ x ^ α) (Ioi 1) (oscillatingParetoLevyMeasure α ε) := by
  have h0 : opM α ε {0} = 0 := by
    rw [opM, oscillatingParetoLevyMeasure_def, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hint1 : Integrable (fun x : ℝ ↦ min (‖x‖ ^ 2) 1) (opM α ε) :=
    integrable_opMeasure (by fun_prop) (q := -1 - α - ε) (by linarith [hα.1]) fun x hx ↦ by
      rw [min_eq_right (by rw [Real.norm_eq_abs, sq_abs]; nlinarith), norm_one, one_mul]
      exact (opDensity_bounds hx.le).2
  let g (x : ℝ) : ℝ := if 1 < x then x ^ α else 0
  have hg : Integrable g (opM α ε) := integrable_opMeasure
    (Measurable.ite measurableSet_Ioi (measurable_id.pow_const α) measurable_const) (q := -1 - ε)
    (by linarith) fun x hx ↦ by
      have hx0 := zero_lt_one.trans hx
      dsimp only [g]; rw [ite_eq_left hx, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le α)]
      exact (mul_le_mul_of_nonneg_left (opDensity_bounds hx.le).2
        (Real.rpow_nonneg hx0.le α)).trans_eq
        (by rw [show x ^ α * (2 * x ^ (-1 - α - ε)) = 2 * (x ^ α * x ^ (-1 - α - ε)) by ring,
          ← Real.rpow_add hx0]; ring_nf)
  exact ⟨isLevyMeasure_iff.mpr ⟨h0, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
      by positivity)).mp hint1.hasFiniteIntegral⟩,
    hg.integrableOn.congr_fun (fun x (hx : 1 < x) ↦ by simp [g, hx]) measurableSet_Ioi⟩

/-- Local mass $x \mapsto \nu((x, x + \delta])$ of this measure is almost decreasing. -/
theorem isAlmostDecreasing_oscillatingPareto_local {α ε δ : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2)
    (hε : 0 < ε) (hδ : 0 < δ) :
    IsAlmostDecreasing (fun x : ℝ ↦ (oscillatingParetoLevyMeasure α ε).real (Ioc x (x + δ))) := by
  let c₁ := δ * (2 : ℝ) ^ (-1 - α - ε); let c₂ := 2 * δ
  have hc₁ := mul_pos hδ (Real.rpow_pos_of_pos zero_lt_two (-1 - α - ε))
  have hc₂ := mul_pos zero_lt_two hδ
  refine ⟨fun _ _ ↦ measureReal_nonneg, c₁ / c₂, div_pos hc₁ hc₂, max 1 δ, by positivity,
    fun x hx y hxy ↦ ?_⟩
  have hbx := opMeasure_window_bounds hα hε hδ hx
  have hby := opMeasure_window_bounds hα hε hδ (hx.trans hxy)
  have hyx := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ((le_max_left 1 δ).trans hx))
    hxy (show -1 - α - ε ≤ 0 by linarith [hα.1])
  exact ((mul_le_mul_of_nonneg_left hby.2 (div_nonneg hc₁.le hc₂.le)).trans_eq
    (by field_simp [hδ.ne'])).trans ((mul_le_mul_of_nonneg_left hyx hc₁.le).trans hbx.1)

/-- Scaled local mass $x \mapsto x^\alpha \nu((x, x + \delta])$ is O-regularly varying. -/
theorem isORegularlyVarying_oscillatingPareto_local {α ε δ : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2)
    (hε : 0 < ε) (hδ : 0 < δ) :
    IsORegularlyVarying
      (fun x : ℝ ↦ x ^ α * (oscillatingParetoLevyMeasure α ε).real (Ioc x (x + δ))) := by
  let p := -1 - α - ε; let c₁ := δ * (2 : ℝ) ^ p; let c₂ := 2 * δ
  have hc₁ := mul_pos hδ (Real.rpow_pos_of_pos zero_lt_two p); have hc₂ := mul_pos zero_lt_two hδ
  let L (x : ℝ) : ℝ := (opM α ε).real (Ioc x (x + δ)) / x ^ p
  have hbd : ∀ᶠ x in atTop, c₁ ≤ L x ∧ L x ≤ c₂ :=
    (eventually_ge_atTop (max 1 δ)).mono fun x hx ↦ by
      have hxp := Real.rpow_pos_of_pos (zero_lt_one.trans_le ((le_max_left 1 δ).trans hx)) p
      have hb := opMeasure_window_bounds hα hε hδ hx
      exact ⟨(le_div_iff₀ hxp).mpr hb.1, (div_le_iff₀ hxp).mpr hb.2⟩
  have hL : IsORegularlyVarying L := isORegularlyVarying_iff_eventually.mpr
    ⟨hbd.mono fun _ hx ↦ hc₁.trans_le hx.1, fun lam hlam ↦ by
      have hev := hbd.and ((tendsto_id.const_mul_atTop' (zero_lt_one.trans_le hlam)).eventually hbd)
      exact ⟨⟨c₁ / c₂, div_pos hc₁ hc₂, hev.mono fun _ ⟨hx, hl⟩ ↦
          div_le_div₀ (hc₁.le.trans hl.1) hl.1 (hc₁.trans_le hx.1) hx.2⟩,
        ⟨c₂ / c₁, div_pos hc₂ hc₁, hev.mono fun _ ⟨hx, hl⟩ ↦ div_le_div₀ hc₂.le hl.2 hc₁ hx.1⟩⟩⟩
  exact ((isORegularlyVarying_rpow (α + p)).mul hL).congr
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only [L, opM]; rw [Real.rpow_add hx]; field_simp [(Real.rpow_pos_of_pos hx p).ne'])

/-- The local shift-ratio error of `oscillatingParetoLevyMeasure α ε` at $\delta = 1 / 4$ has
$\limsup \ge 1$ whenever $b(x) \to \infty$. -/
theorem limsup_oscillatingParetoLevyMeasure_ge_one {α ε : ℝ} {b : ℝ → ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hε : 0 < ε) (hb : Tendsto b atTop atTop) :
    1 ≤ limsup (fun x : ℝ ↦ ⨆ y ∈ Icc (-b x) (b x),
      ‖(oscillatingParetoLevyMeasure α ε).real (Ioc (x - y) (x - y + 1 / 4)) /
        (oscillatingParetoLevyMeasure α ε).real (Ioc x (x + 1 / 4)) - 1‖ₑ) atTop := by
  let p := -1 - α - ε; have hp : p < 0 := by dsimp only [p]; linarith [hα.1]
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hb.eventually_ge_atTop (1 / 2))
  refine le_limsup_of_frequently_le (frequently_atTop.mpr fun R ↦ ?_)
    ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩
  let n : ℕ := max 2 (⌈max R M⌉₊ + 1); let x : ℝ := n
  have hx2 : 2 ≤ x := Nat.cast_le.mpr (le_max_left 2 _)
  have hx_max : max R M ≤ x := (lt_of_ceil_lt (by dsimp only [n]; omega)).le
  have hbx := hM x ((le_max_right R M).trans hx_max)
  refine ⟨x, (le_max_left R M).trans hx_max, le_trans ?_ (le_biSup (fun y ↦ ‖(opM α ε).real
    (Ioc (x - y) (x - y + 1 / 4)) / (opM α ε).real (Ioc x (x + 1 / 4)) - 1‖ₑ)
    (show (1 / 2 : ℝ) ∈ Icc (-b x) (b x) from ⟨by linarith, hbx⟩))⟩
  have hden := (opMeasure_Ioc_bounds (α := α) (ε := ε) (a := x) (b := x + 1 / 4) (lo := 0)
    (hi := x ^ p) (by linarith) le_rfl (by positivity) (by linarith) hp.le fun t ht ↦ by
      have ht1 : 1 ≤ t := by linarith [ht.1]
      have hfl : Int.floor t = (n : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1.le, by push_cast; linarith [ht.2]⟩
      refine ⟨(Real.rpow_nonneg (by positivity) _).trans (opDensity_bounds ht1).1, ?_⟩
      dsimp only [opD, oscillatingParetoDensity]; rw [ite_eq_left ht1, hfl, Int.cast_natCast,
        ite_eq_left (show t - x < 1 / 2 by linarith [ht.2]), one_mul]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) ht.1.le hp.le).2
  have hnum := (opMeasure_Ioc_bounds (α := α) (ε := ε) (a := x - 1 / 2) (b := x - 1 / 2 + 1 / 4)
    (lo := 2 * x ^ p) (hi := 2 * (x - 1 / 2) ^ p) (by linarith) (by positivity)
    (mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith) _)) (by linarith) hp.le fun t ht ↦ by
      have ht1 : 1 ≤ t := by linarith [ht.1]
      have hfl : Int.floor t = (n : ℤ) - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
      dsimp only [opD, oscillatingParetoDensity]; rw [ite_eq_left ht1, hfl,
        Int.cast_sub, Int.cast_natCast, Int.cast_one,
        ite_eq_right (not_lt_of_ge (by linarith [ht.1]))]
      exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (by linarith [ht.1]) (by linarith [ht.2]) hp.le) zero_le_two,
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (by linarith) ht.1.le hp.le) zero_le_two⟩).1
  have hden_pos := lt_of_lt_of_le (by positivity) (opMeasure_window_bounds hα hε (by norm_num)
    (show max 1 (1 / 4) ≤ x by norm_num; linarith)).1
  have hrat : 2 ≤ (opM α ε).real (Ioc (x - 1 / 2) (x - 1 / 2 + 1 / 4)) /
      (opM α ε).real (Ioc x (x + 1 / 4)) := (le_div_iff₀ hden_pos).mpr (by linarith)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (le_trans (by linarith) (le_abs_self _))

/-- `SatisfiesLocalHeavyTail` fails for `oscillatingParetoLevyMeasure` if $b(x) \to \infty$. -/
theorem not_satisfiesLocalHeavyTail_oscillatingParetoLevyMeasure {α ε : ℝ} {b : ℝ → ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hε : 0 < ε) (hb : Tendsto b atTop atTop) :
    ¬ SatisfiesLocalHeavyTail (oscillatingParetoLevyMeasure α ε) α b := fun hloc ↦
  zero_lt_one.not_ge ((satisfiesLocalHeavyTail_iff.mp hloc (1 / 4) (by norm_num)).2.2 ▸
    limsup_oscillatingParetoLevyMeasure_ge_one hα hε hb)

/-! ### 3. Auxiliary Local Asymptotics of the Lévy Measure -/

/-- Uniform ratio bounds for a normalized O-regularly varying scale $b$ on $(0, \eta x]$. -/
theorem prop_204 {b : ℝ → ℝ} (hb_norm : IsNormalizedScale b) (hb_orv : IsORegularlyVarying b)
    {η : ℝ} (hη : 1 ≤ η) :
    ∃ C ≥ 1, ∃ x₀ ≥ 1, ∀ x ≥ x₀,
      (∀ y ∈ Ioc 0 (η * x), b y / b x ≤ C) ∧ (∀ y ∈ Icc (x / η) x, C⁻¹ ≤ b y / b x) :=
  hb_orv.exists_monotoneOn_ratio_bounds hb_norm.monotoneOn
    (by rw [hb_norm.zero_eq]; exact zero_lt_one) hη

section AuxiliaryEstimates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}

private abbrev locM (μ : Measure ℝ) (x δ : ℝ) : ℝ := μ.real (Ioc x (x + δ))
private lemma biSup_enorm_sub_tendsto {g : ℝ → ℝ → ℝ} {r : ℝ → Set ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ∈ r x, |g x y - c| < ε) :
    Tendsto (fun x ↦ ⨆ y ∈ r x, ‖g x y - c‖ₑ) atTop (𝓝 0) :=
  tendsto_enorm_zero fun _ hε ↦ (h _ hε).mono fun _ hx ↦
    iSup₂_le fun y hy ↦ Real.eNorm_eq_ofReal_abs _ ▸ ENNReal.ofReal_le_ofReal (hx y hy).le
private lemma levy_Ioc_ne_top (hν : IsLevyMeasure ν) {a c : ℝ} (ha : 0 < a) : ν (Ioc a c) ≠ ∞ :=
  ne_top_of_le_ne_top (hν.measure_norm_ge_lt_top ha).ne (measure_mono fun y hy ↦ by
    change a ≤ ‖y‖; rw [Real.norm_eq_abs, abs_of_pos (ha.trans hy.1)]; exact hy.1.le)
private lemma ratio_Ioc_sandwich (hν : IsLevyMeasure ν) {u x a₁ δ₁ b₁ a₂ δ₂ b₂ : ℝ} (hu : 0 < u)
    (hx : 0 < x) (ha₁ : a₁ ≤ δ₁) (hb₁ : δ₁ ≤ b₁) (ha₂ : a₂ ≤ δ₂) (hb₂ : δ₂ ≤ b₂)
    (hpos : 0 < locM ν x a₂) :
    locM ν u a₁ / locM ν x b₂ ≤ locM ν u δ₁ / locM ν x δ₂ ∧
      locM ν u δ₁ / locM ν x δ₂ ≤ locM ν u b₁ / locM ν x a₂ := by
  have hmono {v r s : ℝ} (hv : 0 < v) (hrs : r ≤ s) : locM ν v r ≤ locM ν v s :=
    measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hrs _)) (levy_Ioc_ne_top hν hv)
  exact ⟨div_le_div₀ measureReal_nonneg (hmono hu ha₁) (hpos.trans_le (hmono hx ha₂))
    (hmono hx hb₂), div_le_div₀ measureReal_nonneg (hmono hu hb₁) hpos (hmono hx ha₂)⟩
private lemma scale_mul_le_half (hb : SatisfiesFluctuationScale P X α b) (K : ℝ) :
    ∀ᶠ x in atTop, K * b x ≤ x / 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (hb.tendsto_div_id_zero.const_mul K).eventually (Iio_mem_nhds (by norm_num : K * 0 < 1 / 2))]
    with x hx hlt
  linarith [(div_lt_iff₀ hx).mp (by simpa [mul_div_assoc] using hlt : K * b x / x < 1 / 2)]
private lemma exists_norm_scale_step (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b) :
    ∃ (b' : ℝ → ℝ) (C₀ x₀ : ℝ), 1 ≤ C₀ ∧ 1 ≤ x₀ ∧ (b' =ᶠ[atTop] b) ∧
      SatisfiesFluctuationScale P X α b' ∧ SatisfiesLocalHeavyTail ν α b' ∧
      ∀ x ≥ x₀, ∀ u ≥ x / 2, b' x ≤ C₀ * b' u := by
  obtain ⟨b', hbn, hbe, hbf, hbl_imp⟩ :=
    exists_isNormalizedScale_eventuallyEq (ν := ν) (zero_lt_one.trans hα.1) hb
  obtain ⟨C₀, hC₀, x₀, hx₀, hbr⟩ := prop_204 hbn hbf.isORegularlyVarying (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨b', C₀, x₀, hC₀, hx₀, hbe, hbf, hbl_imp hloc, fun x hx u hu ↦ ?_⟩
  rcases le_or_gt u x with hle | hgt
  · have h1 := (hbr x hx).2 u ⟨hu, hle⟩
    rwa [inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le hC₀), mul_div_assoc',
      le_div_iff₀ (hbf.pos x), one_mul] at h1
  · have hx0 := (zero_le_one.trans hx₀).trans hx
    exact (hbn.monotoneOn hx0 (hx0.trans hgt.le) hgt.le).trans
      (le_mul_of_one_le_left (hbf.pos u).le hC₀)

/-- Eventual local shift insensitivity on $[-K b(x), K b(x)]$ for any $K \ge 0$ and $\delta > 0$. -/
theorem prop_2070_eventually_lt (hα : α ∈ Ioc (1 : ℝ) 2) (hb : SatisfiesFluctuationScale P X α b)
    (hloc : SatisfiesLocalHeavyTail ν α b) {K δ ε : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y ∈ Icc (-K * b x) (K * b x),
      |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1| < ε := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · filter_upwards [hloc.eventually_measureReal_pos hδ] with x hpos y hy
    simp only [neg_zero, zero_mul] at hy
    rw [le_antisymm hy.2 hy.1, sub_zero, div_self hpos.ne', sub_self, abs_zero]; exact hε
  obtain ⟨b', C₀, x₀, hC₀, _, hbe, hbf, hbl, hbs⟩ := exists_norm_scale_step hα hb hloc
  have hC₀_pos := zero_lt_one.trans_le hC₀
  have hwalk (k : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ x in atTop,
      ∀ y : ℝ, |y| ≤ ((k : ℝ) + 1) / C₀ * b' x → |locM ν (x - y) δ / locM ν x δ - 1| < η := by
    induction k generalizing η with
    | zero =>
      filter_upwards [hbl.eventually_insensitivity_lt hδ hη] with x hins y hy
      simp only [Nat.cast_zero, zero_add] at hy
      exact hins y (abs_le.mp (hy.trans
        (mul_le_of_le_one_left (hbf.pos x).le ((div_le_one hC₀_pos).mpr hC₀))))
    | succ k ih =>
      let m : ℝ := (k : ℝ) + 1; have hm0 : 0 ≤ m := by positivity
      have hm1 : 0 < m + 1 := by positivity
      let η₁ := min (η / 3) 1; have hη₁ : 0 < η₁ := lt_min (by positivity) zero_lt_one
      obtain ⟨z₁, hz₁⟩ := eventually_atTop.mp
        ((hbl.eventually_measureReal_pos hδ).and (hbl.eventually_insensitivity_lt hδ hη₁))
      filter_upwards [ih hη₁, scale_mul_le_half hbf (m / C₀),
        eventually_ge_atTop (max x₀ (2 * max z₁ 1))] with x hih hkb hx y hy
      let v := y / (m + 1); let y₁ := m * v
      have hv : |v| ≤ b' x / C₀ := by
        dsimp only [v]; rw [abs_div, abs_of_pos hm1, div_le_iff₀ hm1]
        exact hy.trans_eq (by dsimp only [m]; push_cast; ring)
      have hy₁ : |y₁| ≤ m / C₀ * b' x := by
        dsimp only [y₁]; rw [abs_mul, abs_of_nonneg hm0]
        exact (mul_le_mul_of_nonneg_left hv hm0).trans_eq (by ring)
      have hu_ge : x / 2 ≤ x - y₁ := by linarith [(abs_le.mp (hy₁.trans hkb)).2]
      obtain ⟨hgp, hins⟩ := hz₁ (x - y₁) ((le_max_left z₁ 1).trans
        ((by linarith [(le_max_right x₀ _).trans hx] : max z₁ 1 ≤ x / 2).trans hu_ge))
      have hA := abs_lt.mp <| hins v (abs_le.mp (hv.trans
        ((div_le_iff₀' hC₀_pos).mpr (hbs x ((le_max_left _ _).trans hx) (x - y₁) hu_ge))))
      have hB := abs_lt.mp (hih y₁ hy₁); have huv : x - y₁ - v = x - y := by
        dsimp only [y₁, v]; field_simp [hm1.ne']; ring
      have hq : locM ν (x - y) δ / locM ν x δ =
          (locM ν (x - y₁ - v) δ / locM ν (x - y₁) δ) * (locM ν (x - y₁) δ / locM ν x δ) := by
        rw [huv, div_mul_div_cancel₀ hgp.ne']
      rw [abs_lt, hq]; dsimp only [locM] at hA hB ⊢
      have h1 := min_le_left (η / 3) 1; have h2 := min_le_right (η / 3) 1
      exact ⟨by nlinarith [sq_nonneg η₁], by nlinarith [sq_nonneg η₁]⟩
  let m := ⌈C₀ * K⌉₊ - 1
  have hKm : K ≤ ((m : ℝ) + 1) / C₀ := (le_div_iff₀' hC₀_pos).mpr ((Nat.le_ceil (C₀ * K)).trans_eq
    (by exact_mod_cast (Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos hC₀_pos hK_pos))).symm))
  filter_upwards [hbe, hwalk m hε] with x hbx hm y hy; rw [← hbx] at hy
  exact hm y ((abs_le.mpr ⟨by linarith [hy.1], hy.2⟩).trans
    (mul_le_mul_of_nonneg_right hKm (hbf.pos x).le))

/-- Local shift insensitivity on $[-K b(x), K b(x)]$ in supremum form. -/
theorem prop_2070 (hα : α ∈ Ioc (1 : ℝ) 2) (hb : SatisfiesFluctuationScale P X α b)
    (hloc : SatisfiesLocalHeavyTail ν α b) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-K * b x) (K * b x),
      ‖ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0) :=
  biSup_enorm_sub_tendsto fun _ ↦ prop_2070_eventually_lt hα hb hloc hK hδ

private lemma nat_window_ratio_lt (hν : IsLevyMeasure ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {K h ε : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (k : ℕ) {l : ℕ} (hl : 1 ≤ l) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y ∈ Icc (-K * b x) (K * b x),
      |locM ν (x - y) ((k : ℝ) * h) / locM ν x ((l : ℝ) * h) - (k : ℝ) / (l : ℝ)| < ε := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let η := min (1 / 2) (ε * l / (4 * ((k : ℝ) + l)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hsum (u : ℝ) (hu : 0 < u) (m : ℕ) :
      locM ν u ((m : ℝ) * h) = ∑ j ∈ Finset.range m, locM ν (u + (j : ℝ) * h) h := by
    induction m with
    | zero => simp [locM]
    | succ m ih =>
      have hunion : Ioc u (u + (m : ℝ) * h) ∪ Ioc (u + (m : ℝ) * h) (u + (m : ℝ) * h + h) =
          Ioc u (u + ((m + 1 : ℕ) : ℝ) * h) := by
        rw [Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right (by positivity)) (by linarith)]
        push_cast; ring_nf
      dsimp only [locM] at ih ⊢
      rw [← hunion, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (levy_Ioc_ne_top hν hu) (levy_Ioc_ne_top hν (by positivity)), Finset.sum_range_succ, ih]
  filter_upwards [eventually_gt_atTop (1 : ℝ), scale_mul_le_half hb K,
    (hb.tendsto_atTop (zero_lt_one.trans hα.1)).eventually_ge_atTop (max (k : ℝ) (l : ℝ) * h),
    hloc.eventually_measureReal_pos hh,
    prop_2070_eventually_lt hα hb hloc (K := K + 1) (by linarith) hh hη_pos]
    with x _ hKb hbh hg₀ hins y hy
  let g₀ := locM ν x h; change 0 < g₀ at hg₀
  have hbd (m : ℕ) (hm : (m : ℝ) ≤ max (k : ℝ) (l : ℝ)) (z : ℝ)
      (hz : z ∈ Icc (-K * b x) (K * b x)) :
      (1 - η) * m * g₀ ≤ locM ν (x - z) ((m : ℝ) * h) ∧
        locM ν (x - z) ((m : ℝ) * h) ≤ (1 + η) * m * g₀ := by
    rw [hsum (x - z) (by linarith [hz.2]) m]
    have hcell (j : ℕ) (hj : j ∈ Finset.range m) :
        (1 - η) * g₀ ≤ locM ν (x - z + (j : ℝ) * h) h ∧
          locM ν (x - z + (j : ℝ) * h) h ≤ (1 + η) * g₀ := by
      have hjh : (j : ℝ) * h ≤ b x := (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.mem_range.mp hj).le).trans hm) hh.le).trans hbh
      have hs := abs_lt.mp (hins (z - (j : ℝ) * h)
        ⟨by linarith [hz.1, hjh], by linarith [hz.2, (by positivity : 0 ≤ (j : ℝ) * h)]⟩)
      rw [show x - (z - (j : ℝ) * h) = x - z + (j : ℝ) * h by ring] at hs
      exact ⟨((lt_div_iff₀ hg₀).mp (by dsimp only [g₀, locM] at hs ⊢; linarith [hs.1])).le,
        ((div_lt_iff₀ hg₀).mp (by dsimp only [g₀, locM] at hs ⊢; linarith [hs.2])).le⟩
    exact ⟨(by simp; ring : (1 - η) * m * g₀ = ∑ _ ∈ Finset.range m, (1 - η) * g₀).trans_le
        (Finset.sum_le_sum fun j hj ↦ (hcell j hj).1),
      (Finset.sum_le_sum fun j hj ↦ (hcell j hj).2).trans_eq (by simp; ring)⟩
  have hnum := hbd k (le_max_left _ _) y hy
  have hden := hbd l (le_max_right _ _) 0 ⟨by nlinarith [hb.pos x], mul_nonneg hK (hb.pos x).le⟩
  rw [sub_zero] at hden
  have h1m : 1 / 2 ≤ 1 - η := by linarith [min_le_left (1 / 2) (ε * l / (4 * ((k : ℝ) + l)))]
  have h4η : 4 * η * ((k : ℝ) / l) < ε := by
    rw [← mul_div_assoc]; exact (div_lt_iff₀ hl_pos).mpr (lt_of_lt_of_le
      (by nlinarith [mul_pos hη_pos hl_pos])
      ((le_div_iff₀' (by positivity : (0 : ℝ) < 4 * ((k : ℝ) + l))).mp (min_le_right _ _)))
  have hkd := div_nonneg (Nat.cast_nonneg k) hl_pos.le
  have hsimp (a c : ℝ) (hc : 0 < c) : (a * k * g₀) / (c * l * g₀) = a / c * ((k : ℝ) / l) := by
    field_simp [hl_pos.ne', hg₀.ne', hc.ne']
  have hlo := (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith)).mpr
      (by nlinarith [sq_nonneg η] : (1 - 2 * η) * (1 + η) ≤ 1 - η)) hkd).trans
    ((hsimp (1 - η) (1 + η) (by linarith)).symm.trans_le (div_le_div₀ (by positivity) hnum.1
      (lt_of_lt_of_le (mul_pos (mul_pos (by linarith) hl_pos) hg₀) hden.1) hden.2))
  have hhi := (div_le_div₀ (by positivity) hnum.2
      (mul_pos (mul_pos (by linarith) hl_pos) hg₀) hden.1).trans
    ((hsimp (1 + η) (1 - η) (by linarith)).trans_le (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by linarith)).mpr (by nlinarith : 1 + η ≤ (1 + 4 * η) * (1 - η))) hkd))
  rw [abs_lt]; exact ⟨by nlinarith, by nlinarith⟩

/-- Eventual local window-ratio asymptotics on $[-K b(x), K b(x)]$ for $\delta_1, \delta_2 > 0$. -/
theorem prop_207_eventually_lt (hν : IsLevyMeasure ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {K δ₁ δ₂ ε : ℝ} (hK : 0 ≤ K) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y ∈ Icc (-K * b x) (K * b x),
      |ν.real (Ioc (x - y) (x - y + δ₁)) / ν.real (Ioc x (x + δ₂)) - δ₁ / δ₂| < ε := by
  let M := ⌈2 / ε⌉₊ + 1; have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_inv : 1 / (M : ℝ) < ε / 2 := (div_lt_iff₀' hM_pos).mpr
    (by nlinarith [(div_lt_iff₀ hε).mp (lt_of_ceil_lt (a := 2 / ε) (n := M) (Nat.lt_succ_self _))])
  let h := δ₂ / (M : ℝ); have hh_pos : 0 < h := div_pos hδ₂ hM_pos
  have hMh : (M : ℝ) * h = δ₂ := mul_div_cancel₀ δ₂ hM_pos.ne'; let k := ⌊δ₁ / h⌋₊
  have hk_lo : (k : ℝ) * h ≤ δ₁ :=
    (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg hδ₁.le hh_pos.le))
  have hk_hi : δ₁ ≤ ((k + 1 : ℕ) : ℝ) * h := by
    push_cast; exact ((div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (δ₁ / h))).le
  have hdiv_M (m : ℕ) : ((m : ℝ) * h) / δ₂ = (m : ℝ) / (M : ℝ) := by
    rw [← hMh]; field_simp [hh_pos.ne', hM_pos.ne']
  have h1_le := (hdiv_M k).symm.trans_le (div_le_div_of_nonneg_right hk_lo hδ₂.le)
  have h2_le := (div_le_div_of_nonneg_right hk_hi hδ₂.le).trans_eq (hdiv_M (k + 1))
  filter_upwards [eventually_gt_atTop (1 : ℝ), scale_mul_le_half hb K,
    hloc.eventually_measureReal_pos hδ₂,
    nat_window_ratio_lt hν hα hb hloc hK hh_pos k hM1 (half_pos hε),
    nat_window_ratio_lt hν hα hb hloc hK hh_pos (k + 1) hM1 (half_pos hε)] with
    x hx1 _ hpos hd_lo hd_hi y hy
  rw [hMh] at hd_lo hd_hi
  have hsand := ratio_Ioc_sandwich hν (by linarith [hy.2] : 0 < x - y) (zero_lt_one.trans hx1)
    hk_lo hk_hi le_rfl le_rfl hpos
  have hl1 := hd_lo y hy; have hl2 := hd_hi y hy
  have hk1_split : ((k + 1 : ℕ) : ℝ) / (M : ℝ) = (k : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
    push_cast; exact add_div _ _ _
  rw [hk1_split] at h2_le hl2; rw [abs_lt] at hl1 hl2 ⊢
  exact ⟨by linarith [hsand.1], by linarith [hsand.2]⟩

/-- Local window-ratio asymptotics in $\mathbb{R}_{\ge 0}^\infty$ supremum form. -/
theorem prop_207 (hν : IsLevyMeasure ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {K δ₁ δ₂ : ℝ} (hK : 0 ≤ K) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-K * b x) (K * b x),
      ‖ν.real (Ioc (x - y) (x - y + δ₁)) / ν.real (Ioc x (x + δ₂)) - δ₁ / δ₂‖ₑ) atTop (𝓝 0) :=
  biSup_enorm_sub_tendsto fun _ ↦ prop_207_eventually_lt hν hα hb hloc hK hδ₁ hδ₂

/-- Eventual local shift insensitivity uniformly over $\delta \in [\delta_0, \delta_1]$. -/
theorem prop_205_insensitivity_eventually_lt (hν : IsLevyMeasure ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {K δ₀ δ₁ ε : ℝ} (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y ∈ Icc (-K * b x) (K * b x), ∀ δ ∈ Icc δ₀ δ₁,
      |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1| < ε := by
  rcases eq_or_lt_of_le hδ₀₁ with rfl | hlt
  · filter_upwards [prop_2070_eventually_lt hα hb hloc hK hδ₀ hε] with x hx y hy δ hδ
    rw [le_antisymm hδ.2 hδ.1]; exact hx y hy
  · let η := min (ε / 2) (1 / 2); have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
    let N := ⌈(δ₁ - δ₀) / (η * δ₀)⌉₊ + 1
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
    let s := (δ₁ - δ₀) / (N : ℝ); have hsp : 0 < s := div_pos (sub_pos.mpr hlt) hN
    have hsl : s < η * δ₀ :=
      (div_lt_iff₀ hN).mpr ((div_lt_iff₀' (mul_pos hη hδ₀)).mp (lt_of_ceil_lt (Nat.lt_succ_self _)))
    let r (j : ℕ) := δ₀ + (j : ℝ) * s
    have hrp (j : ℕ) : 0 < r j := by
      dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg j) hsp.le]
    filter_upwards [eventually_gt_atTop (1 : ℝ), scale_mul_le_half hb K,
      Filter.eventually_all.mpr fun j : Fin (N + 1) ↦
        (hloc.eventually_measureReal_pos (hrp j.1)).and
          ((prop_207_eventually_lt hν hα hb hloc hK (hrp j.1) (hrp (j.1 + 1)) (half_pos hε)).and
            (prop_207_eventually_lt hν hα hb hloc hK (hrp (j.1 + 1)) (hrp j.1) (half_pos hε)))]
      with x hx1 _ hall y hy δ hδ
    let k := ⌊(δ - δ₀) / s⌋₊
    have hk_le : k ≤ N := Nat.floor_le_of_le <| (div_le_iff₀ hsp).mpr
      (by dsimp only [s]; rw [mul_div_cancel₀ _ hN.ne']; linarith [hδ.2])
    let j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
    have hj_lo : r j.1 ≤ δ := by
      dsimp only [r, j, k]
      linarith [(le_div_iff₀ hsp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hδ.1) hsp.le))]
    have hj_hi : δ ≤ r (j.1 + 1) := by
      dsimp only [r, j, k]; push_cast
      linarith [(div_lt_iff₀ hsp).mp (Nat.lt_floor_add_one ((δ - δ₀) / s))]
    obtain ⟨hrp_j, hlo_j, hhi_j⟩ := hall j
    have hsand := ratio_Ioc_sandwich hν (by linarith [hy.2] : 0 < x - y) (zero_lt_one.trans hx1)
      hj_lo hj_hi hj_lo hj_hi hrp_j
    have hsr : s < η * r j.1 := hsl.trans_le (mul_le_mul_of_nonneg_left
      (by change δ₀ ≤ r j.1; dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg j.1) hsp.le])
      hη.le)
    have hrs : r (j.1 + 1) = r j.1 + s := by dsimp only [r]; push_cast; ring
    have hr_up : r (j.1 + 1) / r j.1 ≤ 1 + ε / 2 := by
      rw [hrs, add_div, div_self (hrp j.1).ne']
      linarith [(div_lt_iff₀ (hrp j.1)).mpr hsr, min_le_left (ε / 2) (1 / 2)]
    have hr_dn : 1 - ε / 2 ≤ r j.1 / r (j.1 + 1) := by
      rw [le_div_iff₀ (hrp (j.1 + 1)), hrs]
      nlinarith [hsr.le, min_le_left (ε / 2) (1 / 2), hrp j.1, hsp]
    rw [abs_lt]; exact ⟨by linarith [hsand.1, (abs_lt.mp (hlo_j y hy)).1],
      by linarith [hsand.2, (abs_lt.mp (hhi_j y hy)).2]⟩

/-- Uniform compact-window shift insensitivity in $\mathbb{R}_{\ge 0}^\infty$ supremum form. -/
theorem prop_205_insensitivity (hν : IsLevyMeasure ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {K δ₀ δ₁ : ℝ} (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-K * b x) (K * b x), ⨆ δ ∈ Icc δ₀ δ₁,
      ‖ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0) :=
  tendsto_enorm_zero fun _ hε ↦ (prop_205_insensitivity_eventually_lt hν hα hb hloc hK hδ₀ hδ₀₁
    hε).mono fun _ hx ↦ iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦
    Real.eNorm_eq_ofReal_abs _ ▸ ENNReal.ofReal_le_ofReal (hx y hy δ hδ).le

/-- Uniform almost-decreasing ratio bound on $[\delta_0, \delta_1]$. -/
theorem prop_205_ratio_bound (hν : IsLevyMeasure ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    ∃ x₀ > 0, ∃ C > 0, ∀ x ≥ x₀, ∀ y ≥ x, ∀ δ ∈ Icc δ₀ δ₁,
      ν.real (Ioc y (y + δ)) / ν.real (Ioc x (x + δ)) ≤ C := by
  have hδ₁ := hδ₀.trans_le hδ₀₁
  obtain ⟨c, hc_pos, x₁, _, had⟩ := (hloc.isAlmostDecreasing hδ₁).exists_bound
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp <| (hloc.eventually_measureReal_pos hδ₀).and
    (prop_207_eventually_lt hν hα hb hloc (K := 0) le_rfl hδ₁ hδ₀ zero_lt_one)
  let x₀ := max x₁ (max x₂ 1)
  have hx₀ := zero_lt_one.trans_le ((le_max_right x₂ 1).trans (le_max_right x₁ _))
  refine ⟨x₀, hx₀, c⁻¹ * (δ₁ / δ₀ + 1), by positivity, fun x hx y hxy δ hδ ↦ ?_⟩
  obtain ⟨hpos₀, hrat₀⟩ := hx₂ x (((le_max_left x₂ 1).trans (le_max_right _ _)).trans hx)
  have hrat := (abs_lt.mp (hrat₀ 0 (by simp))).2; rw [sub_zero] at hrat
  have hsand := (ratio_Ioc_sandwich hν ((hx₀.trans_le hx).trans_le hxy) (hx₀.trans_le hx)
    hδ.1 hδ.2 hδ.1 hδ.2 hpos₀).2
  have had_xy := (le_inv_mul_iff₀ hc_pos).mpr (had x ((le_max_left _ _).trans hx) y hxy)
  have hrat_le := ((div_lt_iff₀ hpos₀).mp
    (by linarith : locM ν x δ₁ / locM ν x δ₀ < δ₁ / δ₀ + 1)).le
  exact hsand.trans ((div_le_iff₀ hpos₀).mpr ((had_xy.trans
    (mul_le_mul_of_nonneg_left hrat_le (inv_nonneg.mpr hc_pos.le))).trans_eq (by ring)))

/-- Extended-real supremum form of `prop_205_ratio_bound` on $[\delta_0, \delta_1]$. -/
theorem prop_205_ratio_biSup_lt_top (hν : IsLevyMeasure ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    ∃ x₀ > 0, (⨆ x ≥ x₀, ⨆ y ≥ x, ⨆ δ ∈ Icc δ₀ δ₁,
      ENNReal.ofReal (ν.real (Ioc y (y + δ)) / ν.real (Ioc x (x + δ)))) < ∞ := by
  obtain ⟨x₀, hx₀, C, _, hC⟩ := prop_205_ratio_bound hν hα hb hloc hδ₀ hδ₀₁
  exact ⟨x₀, hx₀, lt_of_le_of_lt (iSup₂_le fun x hx ↦ iSup₂_le fun y hxy ↦
    iSup₂_le fun δ hδ ↦ ENNReal.ofReal_le_ofReal (hC x hx y hxy δ hδ)) ENNReal.ofReal_lt_top⟩

private lemma step_walk_ub {f : ℝ → ℝ} {A B h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    (hstep : ∀ w ∈ Icc A B, ∀ v ∈ Icc 0 h, f (w - v) ≤ R * f w) {y : ℝ} (hy : y ∈ Icc 0 (B - A)) :
    f (B - y) ≤ R ^ (⌊y / h⌋₊ + 1) * f B := by
  let N := ⌊y / h⌋₊; have hN_le := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hy.1 hh.le))
  have hN_gt : y < ((N : ℝ) + 1) * h := by
    linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (y / h))]
  have hwalk (k : ℕ) (hk : k ≤ N) : f (B - (k : ℝ) * h) ≤ R ^ k * f B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le := Nat.le_of_succ_le hk
      have hkN := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hh.le).trans hN_le
      have h1 := hstep (B - (k : ℝ) * h)
        ⟨by linarith [hy.2], by linarith [mul_nonneg (Nat.cast_nonneg k) hh.le]⟩ h ⟨hh.le, le_rfl⟩
      rw [show B - (k : ℝ) * h - h = B - ((k + 1 : ℕ) : ℝ) * h by push_cast; ring] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (ih hk_le) hR).trans_eq (by ring))
  have hrem := hstep (B - (N : ℝ) * h)
    ⟨by linarith [hy.2], by linarith [mul_nonneg (Nat.cast_nonneg N) hh.le]⟩
    (y - (N : ℝ) * h) ⟨by linarith, by linarith⟩
  rw [show B - (N : ℝ) * h - (y - (N : ℝ) * h) = B - y by ring] at hrem
  exact hrem.trans ((mul_le_mul_of_nonneg_left (hwalk N le_rfl) hR).trans_eq (by ring))

/-- Stretched-exponential lower bound $\nu(x + \varDelta_\delta) \ge e^{-C x^{1 - 1 / \alpha}}$. -/
theorem prop_202 (hν : IsLevyMeasure ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ C > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ δ : ℝ≥0∞, ENNReal.ofReal δ₀ ≤ δ →
      Real.exp (-C * x ^ (1 - 1 / α)) ≤ ν.real (localWindow x δ) := by
  let g (x : ℝ) := locM ν x δ₀; let β := 1 - 1 / α; have hα0 := zero_lt_one.trans hα.1
  have hβ0 : 0 < β := sub_pos.mpr ((div_lt_one hα0).mpr hα.1)
  obtain ⟨c₁, hc₁, hev_rpow⟩ := hb.exists_rpow_le
  obtain ⟨c_ad, hca, x_ad, _, had⟩ := (hloc.isAlmostDecreasing hδ₀).exists_bound
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hev_rpow.and <| (hloc.eventually_measureReal_pos hδ₀).and
    (prop_2070_eventually_lt hα hb hloc (K := c₁⁻¹) (inv_nonneg.mpr hc₁.le) hδ₀ zero_lt_one))
  let z₀ := max 1 (max t₀ x_ad); have hz1 : 1 ≤ z₀ := le_max_left _ _
  have hz0 := zero_lt_one.trans_le hz1; let r := (2 : ℝ) ^ β
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two hβ0
  have hg2 : 0 < g (2 * z₀) :=
    (ht₀ (2 * z₀) (by linarith [(le_max_left t₀ x_ad).trans (le_max_right 1 _)])).2.1
  let M₀ := max 0 (-Real.log (c_ad * g (2 * z₀))); let c₀ := 2 * Real.log 2
  let C := max M₀ (c₀ / (r - 1)) + 1
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_left ((le_max_left 0 _).trans (le_max_left _ _)))
  have hCr : C + c₀ ≤ C * r := by
    have h1 : c₀ / (r - 1) ≤ C := (le_max_right M₀ _).trans (le_add_of_nonneg_right zero_le_one)
    have h2 := (div_le_iff₀' (sub_pos.mpr hr1)).mp h1; linarith
  have hrec (n : ℕ) {x : ℝ} (hx : z₀ ≤ x) (hfl : ⌊x / z₀⌋₊ ≤ n) : Real.exp (-C * x ^ β) ≤ g x := by
    induction n generalizing x with
    | zero => exact absurd ((Nat.one_le_floor_iff _).mpr ((one_le_div hz0).mpr hx)) (by omega)
    | succ n ih =>
      rcases le_or_gt x (2 * z₀) with hle | hgt
      · have hx1 := Real.one_le_rpow (hz1.trans hx) hβ0.le
        have hCM : M₀ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
        have hMl : -Real.log (c_ad * g (2 * z₀)) ≤ M₀ := le_max_right _ _
        have h1 : Real.exp (-C * x ^ β) ≤ c_ad * g (2 * z₀) :=
          (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_log (mul_pos hca hg2))
        exact h1.trans (had x (((le_max_right t₀ x_ad).trans (le_max_right 1 _)).trans hx) _ hle)
      · let B := x / 2; have hBg : z₀ ≤ B := by dsimp [B]; linarith
        have hB1 := hz1.trans hBg; have hBp := zero_lt_one.trans_le hB1
        have hfl_B : ⌊B / z₀⌋₊ ≤ n := Nat.lt_succ_iff.mp
          ((Nat.floor_lt (div_nonneg hBp.le hz0.le)).mpr <| by
            have h1 : (⌊x / z₀⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hfl
            have hBeq : B / z₀ = x / z₀ / 2 := by dsimp [B]; ring
            push_cast at h1 ⊢; linarith [Nat.lt_floor_add_one (x / z₀), Nat.cast_nonneg (α := ℝ) n])
        let h := B ^ (1 / α); have hhp := Real.rpow_pos_of_pos hBp (1 / α)
        have hwalk := step_walk_ub (f := g) (A := B) (B := x) hhp zero_le_two
          (fun w hw v hv ↦ by
            obtain ⟨hrpow, hgw, hins⟩ := ht₀ w
              (((le_max_left t₀ x_ad).trans (le_max_right 1 _)).trans (hBg.trans hw.1))
            have hlt := (abs_lt.mp (hins v
              ⟨by linarith [hv.1, mul_nonneg (inv_nonneg.mpr hc₁.le) (hb.pos w).le],
               (hv.2.trans (Real.rpow_le_rpow hBp.le hw.1 (one_div_pos.mpr hα0).le)).trans
                 ((le_inv_mul_iff₀ hc₁).mpr hrpow)⟩)).2
            exact ((div_lt_iff₀ hgw).mp (by dsimp [g, locM]; linarith)).le)
          (y := B) ⟨hBp.le, by dsimp [B]; linarith⟩
        rw [show x - B = B by dsimp [B]; ring] at hwalk
        have hk_rpow : (⌊B / h⌋₊ : ℝ) ≤ B ^ β := (Nat.floor_le (div_nonneg hBp.le hhp.le)).trans_eq
          (by dsimp [h, β]; rw [Real.rpow_sub hBp, Real.rpow_one])
        have hpow_le : (2 : ℝ) ^ (⌊B / h⌋₊ + 1) ≤ Real.exp (c₀ * B ^ β) := by
          rw [← Real.rpow_natCast 2, Real.rpow_def_of_pos zero_lt_two]
          refine Real.exp_le_exp.mpr ?_; dsimp [c₀]; push_cast
          nlinarith [Real.one_le_rpow hB1 hβ0.le, Real.log_pos one_lt_two]
        refine le_of_mul_le_mul_left ?_ (Real.exp_pos (c₀ * B ^ β))
        refine ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr ?_)).trans
          ((ih hBg hfl_B).trans
            (hwalk.trans (mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg)))
        rw [show x = 2 * B by dsimp [B]; ring, Real.mul_rpow zero_le_two hBp.le]
        dsimp [r] at hCr; nlinarith [Real.rpow_pos_of_pos hBp β]
  refine ⟨C, hC0, z₀, hz0, fun x hx δ hδ ↦ (hrec ⌊x / z₀⌋₊ hx le_rfl).trans ?_⟩
  have hfin : ν (Ioi x) ≠ ∞ := ne_top_of_le_ne_top
    (hν.measure_norm_ge_lt_top (hz0.trans_le hx)).ne (measure_mono fun y hy ↦ by
      change x ≤ ‖y‖; rw [Real.norm_eq_abs, abs_of_pos ((hz0.trans_le hx).trans hy)]; exact hy.le)
  simpa only [localWindow_ofReal_of_nonneg x hδ₀.le] using measureReal_localWindow_mono hfin hδ

/-- Exponential upper bound for downward shifts up to $x / 2$ on $[\delta_0, \delta_1]$. -/
theorem prop_203 (hν : IsLevyMeasure ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {η δ₀ δ₁ : ℝ} (hη : 0 < η) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y ∈ Icc 0 (x / 2), ∀ δ ∈ Icc δ₀ δ₁,
      ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) ≤ Real.exp (η * (y / b x + 1)) := by
  obtain ⟨b', C₀, z₁, hC₀, hz₁, hbe, hbf, hbl, hbs⟩ := exists_norm_scale_step hα hb hloc
  obtain ⟨z₂, hz₂⟩ := eventually_atTop.mp <| (hbl.eventually_measureReal_pos hδ₀).and
    (prop_205_insensitivity_eventually_lt hν hα hbf hbl
      (zero_le_one.trans hC₀) hδ₀ hδ₀₁ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hη)))
  obtain ⟨z₃, hz₃⟩ := eventually_atTop.mp hbe
  let x₀ := max (2 * max z₁ z₂) z₃; have hz0 := hz₁.trans (le_max_left z₁ z₂)
  refine ⟨x₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun x hx y hy δ hδ ↦ ?_⟩
  have hpos_δ {u : ℝ} (hu : max z₁ z₂ ≤ u) : 0 < locM ν u δ :=
    (hz₂ u ((le_max_right _ _).trans hu)).1.trans_le (measureReal_mono
      (Ioc_subset_Ioc_right (add_le_add_right hδ.1 u))
      (levy_Ioc_ne_top hν ((zero_lt_one.trans_le hz0).trans_le hu)))
  have hbx_eq := hz₃ x ((le_max_right _ _).trans hx); have hx_2z := (le_max_left _ _).trans hx
  have hx_z₁ : z₁ ≤ x := (le_max_left z₁ z₂).trans (by linarith); have hbx0 := hbf.pos x
  have hwalk := step_walk_ub (f := fun z ↦ locM ν z δ) (A := x / 2) (B := x)
    hbx0 (Real.exp_pos η).le (fun w hw v hv ↦ by
      have hw_z := (by linarith : max z₁ z₂ ≤ x / 2).trans hw.1
      have hlt := (abs_lt.mp ((hz₂ w ((le_max_right _ _).trans hw_z)).2 v
        ⟨by linarith [hv.1, mul_nonneg (zero_le_one.trans hC₀) (hbf.pos w).le],
         hv.2.trans (hbs x hx_z₁ w hw.1)⟩ δ hδ)).2
      exact ((div_lt_iff₀ (hpos_δ hw_z)).mp (by dsimp [locM]; linarith)).le)
    ⟨hy.1, by linarith [hy.2]⟩
  have hden := hpos_δ (u := x) (by linarith)
  rw [div_le_iff₀ hden, ← hbx_eq]
  refine hwalk.trans (mul_le_mul_of_nonneg_right ?_ hden.le)
  rw [← Real.rpow_natCast, ← Real.exp_mul]; refine Real.exp_le_exp.mpr ?_
  have hfl_le := Nat.floor_le (div_nonneg hy.1 hbx0.le); push_cast; nlinarith

end AuxiliaryEstimates

end Papers.arxiv_2608_11637
