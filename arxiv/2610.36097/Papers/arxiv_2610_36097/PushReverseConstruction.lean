module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.Minimax

import Mathlib.Analysis.MeanInequalities

/-!
# Push-Reverse Lower-Bound Construction and Deterministic Invariants

Core finite-horizon push-reverse adversary construction (`universalN0`, `universalPi0`,
`universalSlackBound`), step weights (`prStepWeight`, `prPrefixWeight`), push/reversal slack
bounds (`push_slack_bound`, `rev_slack_bound`), and pathwise state invariants
(`prState_invariants`, `prLossSeq_unit_props`) for `arXiv:2610.36097v1`
(`olo_paper_p_dependence.tex:84-225`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Finite-Horizon Construction Parameters and Scalar Inequalities -/

section UniversalParams

/-- Coordinate support dimension $N_0 = T + \lceil (p T (T + 1))^2 \rceil$ of the push-reverse
construction. -/
def universalN0 (p : ℝ) (T : ℕ) : ℕ :=
  T + Nat.ceil ((p * (T : ℝ) * ((T : ℝ) + 1)) ^ 2)

/-- Unfolding of `universalN0`. -/
theorem universalN0_apply (p : ℝ) (T : ℕ) :
    universalN0 p T = T + Nat.ceil ((p * (T : ℝ) * ((T : ℝ) + 1)) ^ 2) := by rfl

/-- Baseline push probability $\pi_0 = 1 / (1 + N_0^{1/p})$. -/
def universalPi0 (p : ℝ) (T : ℕ) : ℝ :=
  1 / (1 + ((universalN0 p T : ℝ)) ^ (1 / p))

/-- Unfolding of `universalPi0`. -/
theorem universalPi0_apply (p : ℝ) (T : ℕ) :
    universalPi0 p T = 1 / (1 + ((universalN0 p T : ℝ)) ^ (1 / p)) := by rfl

/-- Finite-horizon expected slack upper bound $\mathcal U_p(T)$. -/
def universalSlackBound (p : ℝ) (T : ℕ) : ℝ :=
  (T : ℝ) / p * ((1 / 2 : ℝ) * Real.log (1 + 2 / universalPi0 p T) +
    (1 - universalPi0 p T) * (1 + Real.log (1 + (T : ℝ) ^ dualExp p))) + 3 / p

/-- Unfolding of `universalSlackBound`. -/
theorem universalSlackBound_apply (p : ℝ) (T : ℕ) :
    universalSlackBound p T =
      (T : ℝ) / p * ((1 / 2 : ℝ) * Real.log (1 + 2 / universalPi0 p T) +
        (1 - universalPi0 p T) * (1 + Real.log (1 + (T : ℝ) ^ dualExp p))) + 3 / p := by rfl

/-- Lower dimension and residual coordinate bounds on `universalN0 p T`. -/
theorem universalN0_bounds {p : ℝ} {T : ℕ} (hp : 2 < p) (hT : 2 ≤ T) :
    T + 1 ≤ universalN0 p T ∧
    (p * (T : ℝ) * ((T : ℝ) + 1)) ^ 2 ≤ ((universalN0 p T - T : ℕ) : ℝ) ∧
    (1 : ℝ) ≤ ((universalN0 p T - T : ℕ) : ℝ) := by
  have hT_r : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have h12 : (4 : ℝ) ≤ p * (T : ℝ) := by nlinarith
  have hpT_ge : (12 : ℝ) ≤ p * (T : ℝ) * ((T : ℝ) + 1) := by nlinarith
  have hceil : 1 ≤ Nat.ceil ((p * (T : ℝ) * ((T : ℝ) + 1)) ^ 2) :=
    Nat.one_le_ceil_iff.2 (by nlinarith)
  have hsub : universalN0 p T - T = Nat.ceil ((p * (T : ℝ) * ((T : ℝ) + 1)) ^ 2) := by
    rw [universalN0_apply, Nat.add_sub_cancel_left]
  refine ⟨by rw [universalN0_apply]; omega, ?_, ?_⟩
  · rw [hsub]; exact Nat.le_ceil _
  · rw [hsub]; exact_mod_cast hceil

/-- Baseline push probability bounds `0 < universalPi0 p T ≤ 1 / 2`. -/
theorem universalPi0_bounds {p : ℝ} {T : ℕ} (hp : 2 < p) (hT : 2 ≤ T) :
    0 < universalPi0 p T ∧ universalPi0 p T ≤ 1 / 2 := by
  have hN1 : (1 : ℝ) ≤ universalN0 p T := by
    have := (universalN0_bounds hp hT).1
    exact_mod_cast (by omega : 1 ≤ universalN0 p T)
  have hp_nn : 0 ≤ 1 / p := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ ((universalN0 p T : ℝ)) ^ (1 / p) := Real.one_le_rpow hN1 hp_nn
  rw [universalPi0_apply]
  refine ⟨div_pos zero_lt_one (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma rpow_add_ge_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [(by linarith : r ≠ 0)]
  · have ha_le : (a / (a + b)) ^ r ≤ a / (a + b) :=
      Real.rpow_le_self_of_le_one (div_nonneg ha hab.le) ((div_le_one hab).2 (by linarith)) hr
    have hb_le : (b / (a + b)) ^ r ≤ b / (a + b) :=
      Real.rpow_le_self_of_le_one (div_nonneg hb hab.le) ((div_le_one hab).2 (by linarith)) hr
    rw [Real.div_rpow ha hab.le] at ha_le
    rw [Real.div_rpow hb hab.le] at hb_le
    have hsum : (a ^ r + b ^ r) / (a + b) ^ r ≤ 1 := by
      calc (a ^ r + b ^ r) / (a + b) ^ r
          = a ^ r / (a + b) ^ r + b ^ r / (a + b) ^ r := add_div _ _ _
        _ ≤ a / (a + b) + b / (a + b) := add_le_add ha_le hb_le
        _ = 1 := by field_simp [hab.ne']
    exact (div_le_one (Real.rpow_pos_of_pos hab r)).1 hsum

private lemma push_norm_increment_ge {p : ℝ} (hp : 1 < p) {Rf Rs : ℝ} (hRf : 0 ≤ Rf)
    (hRs : 0 < Rs) :
    let r := dualExp p
    let R := (Rf ^ r + Rs ^ r) ^ (1 / r)
    R + (Rs / R) ^ (r - 1) ≤ (Rf ^ r + (Rs + 1) ^ r) ^ (1 / r) := by
  intro r R
  have hconj : r.HolderConjugate p := (dualExp_holderConjugate hp).symm
  have hconj_eq : 1 / r + 1 / p = 1 := by simpa only [one_div] using hconj.inv_add_inv_eq_one
  have hr1 : 1 < r := hconj.lt
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hp0 : 0 < p := hconj.symm.pos
  have hrp : (r - 1) * p = r := by
    field_simp [hr0.ne', hp0.ne'] at hconj_eq ⊢
    linarith
  have hR_pow : R ^ r = Rf ^ r + Rs ^ r := by
    dsimp [R]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  let w : Fin 2 → ℝ := ![Rf ^ (r - 1), Rs ^ (r - 1)]
  let v : Fin 2 → ℝ := ![Rf, Rs + 1]
  have hho := Convex.sum_mul_le_lpVecNorm_mul_lpVecNorm hconj w v
  have hsum : ∑ i : Fin 2, w i * v i = R ^ r + Rs ^ (r - 1) := by
    rw [Fin.sum_univ_two]
    dsimp [w, v]
    have h1 : Rf ^ (r - 1) * Rf = Rf ^ r := by
      rcases eq_or_lt_of_le hRf with rfl | hRf_pos
      · rw [Real.zero_rpow (sub_pos.2 hr1).ne', zero_mul, Real.zero_rpow hr0.ne']
      · nth_rw 2 [← Real.rpow_one Rf]
        rw [← Real.rpow_add hRf_pos, sub_add_cancel]
    have h2 : Rs ^ (r - 1) * Rs = Rs ^ r := by
      nth_rw 2 [← Real.rpow_one Rs]
      rw [← Real.rpow_add hRs, sub_add_cancel]
    calc Rf ^ (r - 1) * Rf + Rs ^ (r - 1) * (Rs + 1)
        = Rf ^ (r - 1) * Rf + Rs ^ (r - 1) * Rs + Rs ^ (r - 1) := by ring
      _ = Rf ^ r + Rs ^ r + Rs ^ (r - 1) := by rw [h1, h2]
      _ = R ^ r + Rs ^ (r - 1) := by rw [hR_pow]
  have hw : Convex.lpVecNorm p w = R ^ (r - 1) := by
    rw [Convex.lpVecNorm_apply, Fin.sum_univ_two]
    dsimp [w]
    have ha1 : |Rf ^ (r - 1)| ^ p = Rf ^ r := by
      rw [abs_of_nonneg (Real.rpow_nonneg hRf _), ← Real.rpow_mul hRf, hrp]
    have ha2 : |Rs ^ (r - 1)| ^ p = Rs ^ r := by
      rw [abs_of_nonneg (Real.rpow_nonneg hRs.le _), ← Real.rpow_mul hRs.le, hrp]
    rw [ha1, ha2, ← hR_pow, ← Real.rpow_mul hR_pos.le]
    congr 1
    field_simp [hr0.ne', hp0.ne'] at hconj_eq ⊢
    linarith
  have hv : Convex.lpVecNorm r v = (Rf ^ r + (Rs + 1) ^ r) ^ (1 / r) := by
    rw [Convex.lpVecNorm_apply, Fin.sum_univ_two]
    dsimp [v]
    rw [abs_of_nonneg hRf, abs_of_nonneg (by linarith)]
  rw [hsum, hw, hv] at hho
  have hRr1_pos : 0 < R ^ (r - 1) := Real.rpow_pos_of_pos hR_pos _
  have hdiv := (div_le_iff₀' hRr1_pos).2 hho
  have hR_div : R ^ r / R ^ (r - 1) = R := by
    rw [← Real.rpow_sub hR_pos, sub_sub_cancel, Real.rpow_one]
  calc R + (Rs / R) ^ (r - 1)
      = R ^ r / R ^ (r - 1) + Rs ^ (r - 1) / R ^ (r - 1) := by
        rw [hR_div, Real.div_rpow hRs.le hR_pos.le]
    _ = (R ^ r + Rs ^ (r - 1)) / R ^ (r - 1) := (add_div _ _ _).symm
    _ ≤ (Rf ^ r + (Rs + 1) ^ r) ^ (1 / r) := hdiv

/-- Push slack bound `eq:universal-push`:
`1 - ((Rf^r + (Rs + 1)^r)^{1/r} - R) ≤ (1 / p) * log (1 + Rf^r / Rs^r)`. -/
theorem push_slack_bound {p : ℝ} (hp : 2 < p) {Rf Rs : ℝ} (hRf : 0 ≤ Rf) (hRs : 0 < Rs) :
    let r := dualExp p
    let R := (Rf ^ r + Rs ^ r) ^ (1 / r)
    1 - ((Rf ^ r + (Rs + 1) ^ r) ^ (1 / r) - R) ≤ (1 / p) * Real.log (1 + Rf ^ r / Rs ^ r) := by
  intro r R
  have hp1 : 1 < p := by linarith
  have hconj := (dualExp_holderConjugate hp1).symm
  have hconj_eq : 1 / r + 1 / p = 1 := by simpa only [one_div] using hconj.inv_add_inv_eq_one
  have hr0 : 0 < r := hconj.pos
  have hp0 : 0 < p := hconj.symm.pos
  have hRs_r : 0 < Rs ^ r := Real.rpow_pos_of_pos hRs _
  have hR_pow : R ^ r = Rf ^ r + Rs ^ r := by
    dsimp [R]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hinc := push_norm_increment_ge hp1 hRf hRs
  dsimp only at hinc
  have hexp_eq : (r - 1) / r = 1 / p := by
    field_simp [hr0.ne', hp0.ne'] at hconj_eq ⊢
    linarith
  have hratio_eq : (Rs / R) ^ (r - 1) = Real.exp (-((1 / p) * Real.log (1 + Rf ^ r / Rs ^ r))) := by
    have hlog_pos : 0 < 1 + Rf ^ r / Rs ^ r := by positivity
    have hquot : (1 + Rf ^ r / Rs ^ r)⁻¹ = Rs ^ r / R ^ r := by
      rw [hR_pow]; field_simp [hRs_r.ne']; ring
    rw [show -((1 / p) * Real.log (1 + Rf ^ r / Rs ^ r)) =
        Real.log (1 + Rf ^ r / Rs ^ r) * (-(1 / p)) by ring,
      ← Real.rpow_def_of_pos hlog_pos, Real.rpow_neg hlog_pos.le, ← Real.inv_rpow hlog_pos.le,
      hquot, Real.div_rpow hRs_r.le (Real.rpow_pos_of_pos hR_pos _).le,
      ← Real.rpow_mul hRs.le, ← Real.rpow_mul hR_pos.le, ← hexp_eq,
      show r * ((r - 1) / r) = r - 1 by field_simp [hr0.ne'],
      ← Real.div_rpow hRs.le hR_pos.le]
  have hexp_le : 1 - (Rs / R) ^ (r - 1) ≤ (1 / p) * Real.log (1 + Rf ^ r / Rs ^ r) := by
    rw [hratio_eq]
    linarith [Real.one_sub_le_exp_neg ((1 / p) * Real.log (1 + Rf ^ r / Rs ^ r))]
  linarith

private lemma rev_norm_increment_ge {p : ℝ} (hp : 2 < p) {R b : ℝ} (hR : 0 ≤ R) (hb : 0 < b) :
    let r := dualExp p
    (b / r) * (R ^ r + b) ^ (-(1 / p)) ≤ (R ^ r + b) ^ (1 / r) - R := by
  intro r
  have hp1 : 1 < p := by linarith
  have hconj := (dualExp_holderConjugate hp1).symm
  have hconj_eq : 1 / r + 1 / p = 1 := by simpa only [one_div] using hconj.inv_add_inv_eq_one
  have hr0 : 0 < r := hconj.pos
  have hp0 : 0 < p := hconj.symm.pos
  have hRb_pos : 0 < R ^ r + b := by positivity
  let t : ℝ := b / (R ^ r + b)
  have ht_pos : 0 < t := div_pos hb hRb_pos
  have ht_le1 : t ≤ 1 := (div_le_one hRb_pos).2 (by linarith [Real.rpow_nonneg hR r])
  have h1mt : 1 - t = R ^ r / (R ^ r + b) := by dsimp [t]; field_simp [hRb_pos.ne']; ring
  have hyoung := Real.geom_mean_le_arith_mean2_weighted (one_div_nonneg.2 hr0.le)
    (one_div_nonneg.2 hp0.le) (sub_nonneg.2 ht_le1) zero_le_one hconj_eq
  rw [Real.one_rpow, mul_one, mul_one] at hyoung
  have h1t_le : (1 - t) ^ (1 / r) ≤ 1 - t / r := by
    linarith [show (1 / r) * (1 - t) + 1 / p = 1 - t / r by
      calc (1 / r) * (1 - t) + 1 / p = (1 / r + 1 / p) - t / r := by ring
        _ = 1 - t / r := by rw [hconj_eq]]
  have hpow_R : (1 - t) ^ (1 / r) = R / (R ^ r + b) ^ (1 / r) := by
    rw [h1mt, Real.div_rpow (Real.rpow_nonneg hR r) hRb_pos.le,
      ← Real.rpow_mul hR, mul_one_div_cancel hr0.ne', Real.rpow_one]
  rw [hpow_R] at h1t_le
  have hdiff : t / r ≤ 1 - R / (R ^ r + b) ^ (1 / r) := by linarith
  have hRb_r_pos : 0 < (R ^ r + b) ^ (1 / r) := Real.rpow_pos_of_pos hRb_pos _
  have hmul := mul_le_mul_of_nonneg_right hdiff hRb_r_pos.le
  have hlhs : (t / r) * (R ^ r + b) ^ (1 / r) = (b / r) * (R ^ r + b) ^ (-(1 / p)) := by
    have hexp_sub : 1 / r - 1 = -(1 / p) := by linarith
    have hpow_eq : (R ^ r + b) ^ (1 / r) / (R ^ r + b) = (R ^ r + b) ^ (-(1 / p)) := by
      nth_rw 2 [← Real.rpow_one (R ^ r + b)]
      rw [← Real.rpow_sub hRb_pos, hexp_sub]
    dsimp [t]
    calc (b / (R ^ r + b) / r) * (R ^ r + b) ^ (1 / r)
        = (b / r) * ((R ^ r + b) ^ (1 / r) / (R ^ r + b)) := by ring
      _ = (b / r) * (R ^ r + b) ^ (-(1 / p)) := by rw [hpow_eq]
  have hrhs : (1 - R / (R ^ r + b) ^ (1 / r)) * (R ^ r + b) ^ (1 / r) =
      (R ^ r + b) ^ (1 / r) - R := by
    field_simp [hRb_r_pos.ne']
  linarith

/-- Reversal slack bound `eq:universal-reversal`:
`1 - ((R^r + b)^{1/r} - R) ≤ (1 + log (1 + M^r)) / p + 3 * μ` for `b = (1 - μ)^r - μ^r`. -/
theorem rev_slack_bound {p : ℝ} (hp : 2 < p) {R μ M : ℝ} (hR : 0 ≤ R) (hRM : R ≤ M)
    (hμ0 : 0 ≤ μ) (hμ1 : 3 * μ < 1) :
    let r := dualExp p
    let b := (1 - μ) ^ r - μ ^ r
    1 - ((R ^ r + b) ^ (1 / r) - R) ≤ (1 + Real.log (1 + M ^ r)) / p + 3 * μ := by
  intro r b
  have hp1 : 1 < p := by linarith
  have hconj := (dualExp_holderConjugate hp1).symm
  have hconj_eq : 1 / r + 1 / p = 1 := by simpa only [one_div] using hconj.inv_add_inv_eq_one
  have hr1 : 1 < r := hconj.lt
  have hr0 : 0 < r := hconj.pos
  have hr2 : r ≤ 2 := (one_lt_dualExp_le_two hp.le).2
  have h1mμ_nn : 0 ≤ 1 - μ := by linarith
  have h1mμ_le1 : 1 - μ ≤ 1 := by linarith
  have hμ_le1 : μ ≤ 1 := by linarith
  have hlow1 : 1 - 2 * μ ≤ (1 - μ) ^ r := by
    have h2 : (1 - μ) ^ (2 : ℝ) ≤ (1 - μ) ^ r :=
      Real.rpow_le_rpow_of_exponent_ge' h1mμ_nn h1mμ_le1 hr0.le hr2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    nlinarith [sq_nonneg μ]
  have hlow2 : μ ^ r ≤ μ := Real.rpow_le_self_of_le_one hμ0 hμ_le1 hr1.le
  have hb_low : 1 - 3 * μ ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  have hb_le1 : b ≤ 1 := by
    have h1 : (1 - μ) ^ r ≤ 1 := Real.rpow_le_one h1mμ_nn h1mμ_le1 (by linarith)
    have h2 : 0 ≤ μ ^ r := Real.rpow_nonneg hμ0 r
    dsimp [b]; linarith
  have hinc := rev_norm_increment_ge hp hR hb_pos
  dsimp only at hinc
  have hpow_ge : (1 + R ^ r) ^ (-(1 / p)) ≤ (R ^ r + b) ^ (-(1 / p)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have h1r_eq : 1 / r = 1 - 1 / p := by linarith
  set x : ℝ := Real.log (1 + R ^ r) / p
  have hexp_eq : (1 + R ^ r) ^ (-(1 / p)) = Real.exp (-x) := by
    have hpos : 0 < 1 + R ^ r := by positivity
    rw [Real.rpow_def_of_pos hpos]
    congr 1; dsimp [x]; ring
  have h1R : 1 ≤ 1 + R ^ r := by linarith [Real.rpow_nonneg hR r]
  have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2
    (neg_nonpos.2 (div_nonneg (Real.log_nonneg h1R) (by linarith)))
  have hmul_low : ((1 - 3 * μ) / r) * Real.exp (-x) ≤ (R ^ r + b) ^ (1 / r) - R := by
    calc ((1 - 3 * μ) / r) * Real.exp (-x)
        = ((1 - 3 * μ) / r) * (1 + R ^ r) ^ (-(1 / p)) := by rw [hexp_eq]
      _ ≤ (b / r) * (1 + R ^ r) ^ (-(1 / p)) := by gcongr
      _ ≤ (b / r) * (R ^ r + b) ^ (-(1 / p)) := by gcongr
      _ ≤ (R ^ r + b) ^ (1 / r) - R := hinc
  have h1me : 1 - Real.exp (-x) ≤ x := by linarith [Real.one_sub_le_exp_neg x]
  have hx_le : x ≤ Real.log (1 + M ^ r) / p := by
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by linarith)
    gcongr
  have h3μ_le : 3 * μ * (Real.exp (-x) / r) ≤ 3 * μ :=
    calc 3 * μ * (Real.exp (-x) / r)
        ≤ 3 * μ * (1 / 1) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hexp_le1 zero_lt_one hr1.le)
            (by positivity)
      _ = 3 * μ := by ring
  have hdecomp : 1 - ((1 - 3 * μ) / r) * Real.exp (-x) =
      (1 - Real.exp (-x)) + (1 / p) * Real.exp (-x) + 3 * μ * (Real.exp (-x) / r) := by
    have h1 : (1 - 3 * μ) / r * Real.exp (-x) =
        (1 / r) * Real.exp (-x) - 3 * μ * (Real.exp (-x) / r) := by ring
    rw [h1, h1r_eq]; ring
  calc 1 - ((R ^ r + b) ^ (1 / r) - R)
      ≤ 1 - ((1 - 3 * μ) / r) * Real.exp (-x) := by linarith
    _ = (1 - Real.exp (-x)) + (1 / p) * Real.exp (-x) + 3 * μ * (Real.exp (-x) / r) := hdecomp
    _ ≤ x + (1 / p) * 1 + 3 * μ := by
        refine add_le_add (add_le_add h1me ?_) h3μ_le
        exact mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
    _ ≤ Real.log (1 + M ^ r) / p + 1 / p + 3 * μ := by linarith
    _ = (1 + Real.log (1 + M ^ r)) / p + 3 * μ := by ring

end UniversalParams

/-! ### 2. Push-Reverse Trajectory State, Step Weights, and Martingale Marginals -/

section PushReverseConstruction

/-- Coordinate basis vector `e_j` in `ℝ^d` for `j : Fin N₀` (`N₀ ≤ d`). -/
def coordVec (d N₀ : ℕ) (hd : N₀ ≤ d) (j : Fin N₀) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Pi.single ⟨j.1, j.2.trans_le hd⟩ (1 : ℝ))

/-- Unfolding of `coordVec`. -/
theorem coordVec_apply (d N₀ : ℕ) (hd : N₀ ≤ d) (j : Fin N₀) :
    coordVec d N₀ hd j = WithLp.toLp 2 (Pi.single ⟨j.1, j.2.trans_le hd⟩ (1 : ℝ)) := by rfl

/-- Coordinate projection `(coordVec d N₀ hd j).ofLp i`. -/
theorem coordVec_ofLp (d N₀ : ℕ) (hd : N₀ ≤ d) (j : Fin N₀) (i : Fin d) :
    (coordVec d N₀ hd j).ofLp i = if j.1 = i.1 then (1 : ℝ) else 0 := by
  rw [coordVec_apply, WithLp.ofLp_toLp, Pi.single_apply]
  by_cases hj : j.1 = i.1
  · rw [ite_eq_left_iff.2 fun hn ↦ absurd (Fin.ext hj.symm) hn,
      ite_eq_left_iff.2 fun hn ↦ absurd hj hn]
  · rw [ite_eq_right_iff.2 fun he ↦ absurd (congrArg Fin.val he).symm hj,
      ite_eq_right_iff.2 fun hn ↦ absurd hn hj]

/-- Dual norm `h(coordVec j) = 1`. -/
theorem supportFun_coordVec {d N₀ : ℕ} {hd : N₀ ≤ d} {p : ℝ} (hp : 1 < p) (j : Fin N₀) :
    supportFun p (coordVec d N₀ hd j) = 1 := by
  have hr : 0 < dualExp p := (dualExp_holderConjugate hp).symm.pos
  rw [coordVec, supportFun_apply, Convex.lpVecNorm_apply, WithLp.ofLp_toLp]
  let idx : Fin d := ⟨j.1, j.2.trans_le hd⟩
  have hsum : ∑ i : Fin d, |Pi.single (M := fun _ : Fin d ↦ ℝ) idx (1 : ℝ) i| ^ dualExp p = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
    have hi : |Pi.single (M := fun _ : Fin d ↦ ℝ) idx (1 : ℝ) idx| ^ dualExp p = 1 := by
      simp [Pi.single_eq_same]
    have hrest : ∑ i ∈ Finset.univ.erase idx,
        |Pi.single (M := fun _ : Fin d ↦ ℝ) idx (1 : ℝ) i| ^ dualExp p = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), Real.zero_rpow hr.ne']
    linarith
  rw [hsum, Real.one_rpow]

/-- Dual norm `h(∑_{j ∈ S} σ_j e_j) = |S|^{1/r}`. -/
theorem sum_signs_supportFun {d N₀ : ℕ} {hd : N₀ ≤ d} {p : ℝ} (hp : 1 < p)
    (σ : Fin N₀ → Bool) (S : Finset (Fin N₀)) :
    supportFun p (∑ j ∈ S, (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j) =
      (S.card : ℝ) ^ (1 / dualExp p) := by
  have hr : 0 < dualExp p := (dualExp_holderConjugate hp).symm.pos
  rw [supportFun_apply, Convex.lpVecNorm_apply]
  have hsum : ∑ i : Fin d, |(∑ j ∈ S,
      (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j).ofLp i| ^ dualExp p =
      (S.card : ℝ) := by
    have hof : ∀ i : Fin d, (∑ j ∈ S,
        (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j).ofLp i =
        if h : i.1 < N₀ then
          if (⟨i.1, h⟩ : Fin N₀) ∈ S then
            (if σ ⟨i.1, h⟩ then (1 : ℝ) else (-1 : ℝ))
          else 0
        else 0 := fun i ↦ by
      have hlin : (∑ j ∈ S,
          (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j).ofLp i =
          ∑ j ∈ S, (if σ j then (1 : ℝ) else (-1 : ℝ)) * (coordVec d N₀ hd j).ofLp i := by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, WithLp.ofLp_add, Pi.add_apply, Finset.sum_cons, ih,
            PiLp.smul_apply, smul_eq_mul]
      rw [hlin]
      simp_rw [coordVec_ofLp d N₀ hd _ i]
      by_cases hi : i.1 < N₀
      · simp only [hi, ↓reduceDIte]
        by_cases his : (⟨i.1, hi⟩ : Fin N₀) ∈ S
        · rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin N₀)
            (fun j _ hj ↦ by simp [show j.1 ≠ i.1 from fun h ↦ hj (Fin.ext h)])
            (fun hnm ↦ False.elim (hnm his))]
          simp [his]
        · rw [Finset.sum_eq_zero fun j hj ↦ by
            simp [show j.1 ≠ i.1 from fun h ↦ his (by convert hj using 1; ext; exact h.symm)]]
          simp [his]
      · simp only [hi, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ i.1 from fun h ↦ hi (h ▸ j.2)]
    have hpow : ∀ i : Fin d, |(∑ j ∈ S,
        (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j).ofLp i| ^ dualExp p =
        if ∃ h : i.1 < N₀, (⟨i.1, h⟩ : Fin N₀) ∈ S then (1 : ℝ) else 0 := fun i ↦ by
      rw [hof i]
      by_cases hi : i.1 < N₀
      · by_cases his : (⟨i.1, hi⟩ : Fin N₀) ∈ S
        · simp [hi, his]
          cases σ ⟨i.1, hi⟩ <;> norm_num
        · simp [hi, his, Real.zero_rpow hr.ne']
      · simp [hi, Real.zero_rpow hr.ne']
    simp_rw [hpow]
    have hbij : ∑ i : Fin d, (if ∃ h : i.1 < N₀, (⟨i.1, h⟩ : Fin N₀) ∈ S then (1 : ℝ) else 0) =
        ∑ _j ∈ S, (1 : ℝ) := by
      rw [← Finset.sum_filter (p := fun i : Fin d ↦ ∃ h : i.1 < N₀, (⟨i.1, h⟩ : Fin N₀) ∈ S)]
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.1 hi).2.1⟩)
        (fun i hi ↦ (Finset.mem_filter.1 hi).2.2)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (n := d) (by
          have := congrArg Fin.val h; exact this))
        (fun j hj ↦ ⟨⟨j.1, j.2.trans_le hd⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2, hj⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]; simp
  rw [hsum]

/-- Single transition of `(thinSet, thinAmp)` on coin outcome `(b₀, b₁, rev)`. -/
def prNextState (N₀ : ℕ) (p : ℝ) (st : Finset (Fin N₀) × ℝ)
    (c : Bool × Bool × Fin N₀) : Finset (Fin N₀) × ℝ :=
  if c.1 || c.2.1 then
    (st.1, st.2 + (st.1.card : ℝ) ^ (-(1 / dualExp p)))
  else
    (st.1.erase c.2.2, st.2)

/-- Unfolding of `prNextState`. -/
theorem prNextState_apply (N₀ : ℕ) (p : ℝ) (st : Finset (Fin N₀) × ℝ)
    (c : Bool × Bool × Fin N₀) :
    prNextState N₀ p st c =
      if c.1 || c.2.1 then (st.1, st.2 + (st.1.card : ℝ) ^ (-(1 / dualExp p)))
      else (st.1.erase c.2.2, st.2) := by rfl

/-- Prefix state `(S_k, μ_k)` after `k` steps of coins. -/
def prPrefixState (N₀ : ℕ) (p : ℝ) :
    (k : ℕ) → (Fin k → Bool × Bool × Fin N₀) → Finset (Fin N₀) × ℝ
  | 0, _ => (Finset.univ, (N₀ : ℝ) ^ (-(1 / dualExp p)))
  | k + 1, coins =>
      prNextState N₀ p (prPrefixState N₀ p k fun i ↦ coins i.castSucc) (coins (Fin.last k))

/-- Base prefix state at `k = 0`. -/
theorem prPrefixState_zero (N₀ : ℕ) (p : ℝ) (coins : Fin 0 → Bool × Bool × Fin N₀) :
    prPrefixState N₀ p 0 coins = (Finset.univ, (N₀ : ℝ) ^ (-(1 / dualExp p))) := by rfl

/-- Recursive step of `prPrefixState`. -/
theorem prPrefixState_succ (N₀ : ℕ) (p : ℝ) (k : ℕ)
    (coins : Fin (k + 1) → Bool × Bool × Fin N₀) :
    prPrefixState N₀ p (k + 1) coins =
      prNextState N₀ p (prPrefixState N₀ p k fun i ↦ coins i.castSucc)
        (coins (Fin.last k)) := by rfl

/-- Loss vector played at step `k + 1` given signs `σ`, current thin set `S`, and coin `c`. -/
def prStepLoss (d N₀ : ℕ) (hd : N₀ ≤ d) (p : ℝ) (σ : Fin N₀ → Bool)
    (S : Finset (Fin N₀)) (c : Bool × Bool × Fin N₀) : EuclideanSpace ℝ (Fin d) :=
  if c.1 || c.2.1 then
    -((S.card : ℝ) ^ (-(1 / dualExp p))) •
      ∑ j ∈ S, (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j
  else if c.2.2 ∈ S then
    (if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd c.2.2
  else 0

/-- Unfolding of `prStepLoss`. -/
theorem prStepLoss_apply (d N₀ : ℕ) (hd : N₀ ≤ d) (p : ℝ) (σ : Fin N₀ → Bool)
    (S : Finset (Fin N₀)) (c : Bool × Bool × Fin N₀) :
    prStepLoss d N₀ hd p σ S c =
      if c.1 || c.2.1 then
        -((S.card : ℝ) ^ (-(1 / dualExp p))) •
          ∑ j ∈ S, (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j
      else if c.2.2 ∈ S then
        (if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd c.2.2
      else 0 := by rfl

/-- Full push-reverse deterministic loss stream `θ(σ, coins)`. -/
def prLossSeq (d N₀ T : ℕ) (hd : N₀ ≤ d) (p : ℝ) (σ : Fin N₀ → Bool)
    (coins : Fin T → Bool × Bool × Fin N₀) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  match t with
  | 0 => -((N₀ : ℝ) ^ (-(1 / dualExp p))) •
      ∑ j : Fin N₀, (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j
  | k + 1 =>
      if hk : k < T then
        let st := prPrefixState N₀ p k fun i ↦ coins ⟨i.1, i.2.trans hk⟩
        prStepLoss d N₀ hd p σ st.1 (coins ⟨k, hk⟩)
      else 0

/-- Initial loss `prLossSeq ... 0`. -/
theorem prLossSeq_zero (d N₀ T : ℕ) (hd : N₀ ≤ d) (p : ℝ) (σ : Fin N₀ → Bool)
    (coins : Fin T → Bool × Bool × Fin N₀) :
    prLossSeq d N₀ T hd p σ coins 0 =
      -((N₀ : ℝ) ^ (-(1 / dualExp p))) •
        ∑ j : Fin N₀, (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j := by rfl

/-- Round `k + 1` loss of `prLossSeq`. -/
theorem prLossSeq_succ (d N₀ T : ℕ) (hd : N₀ ≤ d) (p : ℝ) (σ : Fin N₀ → Bool)
    (coins : Fin T → Bool × Bool × Fin N₀) (k : ℕ) :
    prLossSeq d N₀ T hd p σ coins (k + 1) =
      if hk : k < T then
        let st := prPrefixState N₀ p k fun i ↦ coins ⟨i.1, i.2.trans hk⟩
        prStepLoss d N₀ hd p σ st.1 (coins ⟨k, hk⟩)
      else 0 := by rfl

/-- Conditional push probability `π(S) = 1 / (1 + |S|^{1/p})`. -/
def prPi (N₀ : ℕ) (p : ℝ) (S : Finset (Fin N₀)) : ℝ :=
  1 / (1 + (S.card : ℝ) ^ (1 / p))

/-- Unfolding of `prPi`. -/
theorem prPi_apply (N₀ : ℕ) (p : ℝ) (S : Finset (Fin N₀)) :
    prPi N₀ p S = 1 / (1 + (S.card : ℝ) ^ (1 / p)) := by rfl

/-- Step coupling weight for coin `(b₀, b₁, rev)` given thin set `S`. -/
def prStepWeight (N₀ : ℕ) (p π₀ : ℝ) (S : Finset (Fin N₀))
    (c : Bool × Bool × Fin N₀) : ℝ :=
  if c.1 then (π₀ / 2) / (N₀ : ℝ)
  else if c.2.1 then (prPi N₀ p S - π₀) / (N₀ : ℝ)
  else if c.2.2 ∈ S then (1 - prPi N₀ p S) / (S.card : ℝ)
  else 0

/-- Unfolding of `prStepWeight`. -/
theorem prStepWeight_apply (N₀ : ℕ) (p π₀ : ℝ) (S : Finset (Fin N₀))
    (c : Bool × Bool × Fin N₀) :
    prStepWeight N₀ p π₀ S c =
      if c.1 then (π₀ / 2) / (N₀ : ℝ)
      else if c.2.1 then (prPi N₀ p S - π₀) / (N₀ : ℝ)
      else if c.2.2 ∈ S then (1 - prPi N₀ p S) / (S.card : ℝ)
      else 0 := by rfl

/-- Cumulative path coupling weight over the first `k` coin tuples. -/
def prPrefixWeight (N₀ : ℕ) (p π₀ : ℝ) :
    (k : ℕ) → (Fin k → Bool × Bool × Fin N₀) → ℝ
  | 0, _ => 1
  | k + 1, coins =>
      let sub : Fin k → Bool × Bool × Fin N₀ := fun i ↦ coins i.castSucc
      prPrefixWeight N₀ p π₀ k sub *
        prStepWeight N₀ p π₀ (prPrefixState N₀ p k sub).1 (coins (Fin.last k))

/-- Initial path weight `1` at `k = 0`. -/
theorem prPrefixWeight_zero (N₀ : ℕ) (p π₀ : ℝ) (coins : Fin 0 → Bool × Bool × Fin N₀) :
    prPrefixWeight N₀ p π₀ 0 coins = 1 := by rfl

/-- Recursive step of `prPrefixWeight`. -/
theorem prPrefixWeight_succ (N₀ : ℕ) (p π₀ : ℝ) (k : ℕ)
    (coins : Fin (k + 1) → Bool × Bool × Fin N₀) :
    prPrefixWeight N₀ p π₀ (k + 1) coins =
      let sub : Fin k → Bool × Bool × Fin N₀ := fun i ↦ coins i.castSucc
      prPrefixWeight N₀ p π₀ k sub *
        prStepWeight N₀ p π₀ (prPrefixState N₀ p k sub).1 (coins (Fin.last k)) := by rfl

/-- Equivalence peeling off the last entry of a `Fin (k + 1)` tuple. -/
def finSnocEquiv (k : ℕ) (α : Type*) :
    (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun f := (fun i ↦ f i.castSucc, f (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv p := by ext <;> simp

/-- Action of `finSnocEquiv`. -/
theorem finSnocEquiv_apply (k : ℕ) {α : Type*} (f : Fin (k + 1) → α) :
    finSnocEquiv k α f = (fun i ↦ f i.castSucc, f (Fin.last k)) := by rfl

/-- Inverse action of `finSnocEquiv`. -/
theorem finSnocEquiv_symm_apply (k : ℕ) {α : Type*} (p : (Fin k → α) × α) :
    (finSnocEquiv k α).symm p = Fin.snoc p.1 p.2 := by rfl


/-- Marginal, push/reversal mass, and probability bounds for `prStepWeight`. -/
theorem prStepWeight_props {N₀ : ℕ} {p π₀ : ℝ} (hp : 2 < p)
    (hπ₀ : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p)))
    {S : Finset (Fin N₀)} (hS_ne : S.Nonempty) (hN₀ : 1 ≤ N₀) :
    (∀ c, 0 ≤ prStepWeight N₀ p π₀ S c) ∧
    (∑ c : Bool × Bool × Fin N₀, prStepWeight N₀ p π₀ S c = 1) ∧
    (∑ b₁ : Bool, ∑ j : Fin N₀, prStepWeight N₀ p π₀ S (true, b₁, j) = π₀) ∧
    (∑ b₁ : Bool, ∑ j : Fin N₀, prStepWeight N₀ p π₀ S (false, b₁, j) = 1 - π₀) ∧
    ((∑ c : Bool × Bool × Fin N₀,
      if c.1 || c.2.1 then prStepWeight N₀ p π₀ S c else 0) = prPi N₀ p S) ∧
    ((∑ c : Bool × Bool × Fin N₀,
      if !(c.1 || c.2.1) then prStepWeight N₀ p π₀ S c else 0) = 1 - prPi N₀ p S) ∧
    (0 < prPi N₀ p S ∧ prPi N₀ p S ≤ 1 / 2 ∧ π₀ ≤ prPi N₀ p S) := by
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS_ne.card_pos
  have hS_ge1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS_ne.card_pos
  have hN_pos : (0 : ℝ) < N₀ := by positivity
  have hS_le_N : (S.card : ℝ) ≤ N₀ := by
    exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin N₀))
  have hp_pos : 0 < p := by linarith
  have hS_pow_ge1 : (1 : ℝ) ≤ (S.card : ℝ) ^ (1 / p) := Real.one_le_rpow hS_ge1 (by positivity)
  have hS_pow_le_N : (S.card : ℝ) ^ (1 / p) ≤ (N₀ : ℝ) ^ (1 / p) :=
    Real.rpow_le_rpow (by positivity) hS_le_N (by positivity)
  have hpi_pos : 0 < prPi N₀ p S := by rw [prPi]; positivity
  have hpi_le_half : prPi N₀ p S ≤ 1 / 2 := by
    rw [prPi, div_le_iff₀ (by positivity)]; linarith
  have hπ₀_le_pi : π₀ ≤ prPi N₀ p S := by
    rw [hπ₀, prPi]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hπ₀_pos : 0 < π₀ := by rw [hπ₀]; positivity
  have hnn : ∀ c : Bool × Bool × Fin N₀, 0 ≤ prStepWeight N₀ p π₀ S c := by
    rintro ⟨b₀, b₁, j⟩
    cases b₀ <;> cases b₁ <;> simp only [prStepWeight_apply, Bool.false_eq_true, ↓reduceIte]
    · by_cases hj : j ∈ S
      · rw [ite_eq_left hj]; exact div_nonneg (sub_nonneg.2 (by linarith)) hS_pos.le
      · rw [ite_eq_right hj]
    · exact div_nonneg (sub_nonneg.2 hπ₀_le_pi) hN_pos.le
    · exact div_nonneg (div_nonneg hπ₀_pos.le zero_le_two) hN_pos.le
    · exact div_nonneg (div_nonneg hπ₀_pos.le zero_le_two) hN_pos.le
  have hT_sum : ∑ b₁ : Bool, ∑ j : Fin N₀, prStepWeight N₀ p π₀ S (true, b₁, j) = π₀ := by
    rw [Fintype.sum_bool]
    simp [prStepWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
    ring
  have hF_sum : ∑ b₁ : Bool, ∑ j : Fin N₀, prStepWeight N₀ p π₀ S (false, b₁, j) = 1 - π₀ := by
    rw [Fintype.sum_bool]
    have hft : ∑ j : Fin N₀, prStepWeight N₀ p π₀ S (false, true, j) = prPi N₀ p S - π₀ := by
      simp [prStepWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    have hff : ∑ j : Fin N₀, prStepWeight N₀ p π₀ S (false, false, j) = 1 - prPi N₀ p S := by
      simp only [prStepWeight, Bool.false_eq_true, ↓reduceIte]
      rw [← Finset.sum_filter (p := fun j : Fin N₀ ↦ j ∈ S)]
      · simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS_pos.ne']
    rw [hft, hff]; ring
  have hsum_all : ∑ c : Bool × Bool × Fin N₀, prStepWeight N₀ p π₀ S c = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type,
      hT_sum, hF_sum]
    ring
  have hpush_sum : (∑ c : Bool × Bool × Fin N₀,
      if c.1 || c.2.1 then prStepWeight N₀ p π₀ S c else 0) = prPi N₀ p S := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : (∑ x : Bool, ∑ y : Fin N₀,
        if (true || x) = true then prStepWeight N₀ p π₀ S (true, x, y) else 0) = π₀ := by
      simpa using hT_sum
    have h2 : (∑ x : Bool, ∑ y : Fin N₀,
        if (false || x) = true then prStepWeight N₀ p π₀ S (false, x, y) else 0) =
        prPi N₀ p S - π₀ := by
      rw [Fintype.sum_bool]
      simp [prStepWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    rw [h1, h2]; ring
  have hrev_sum : (∑ c : Bool × Bool × Fin N₀,
      if !(c.1 || c.2.1) then prStepWeight N₀ p π₀ S c else 0) = 1 - prPi N₀ p S := by
    have hsplit : (∑ c : Bool × Bool × Fin N₀,
        if c.1 || c.2.1 then prStepWeight N₀ p π₀ S c else 0) +
        (∑ c : Bool × Bool × Fin N₀,
          if !(c.1 || c.2.1) then prStepWeight N₀ p π₀ S c else 0) =
        ∑ c : Bool × Bool × Fin N₀, prStepWeight N₀ p π₀ S c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      cases c.1 || c.2.1 <;> simp
    linarith [hsum_all, hpush_sum]
  exact ⟨hnn, hsum_all, hT_sum, hF_sum, hpush_sum, hrev_sum, hpi_pos, hpi_le_half, hπ₀_le_pi⟩

/-- Conditional mean zero of `prStepLoss` under `prStepWeight`. -/
theorem prStepLoss_mean_zero {d N₀ : ℕ} {hd : N₀ ≤ d} {p π₀ : ℝ} (hp : 2 < p)
    (hπ₀ : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p))) (σ : Fin N₀ → Bool)
    {S : Finset (Fin N₀)} (hS_ne : S.Nonempty) :
    ∑ c : Bool × Bool × Fin N₀,
      prStepWeight N₀ p π₀ S c • prStepLoss d N₀ hd p σ S c = 0 := by
  have hN₀ : 1 ≤ N₀ := Nat.one_le_of_lt (Fin.pos (hS_ne.choose))
  have hp1 : 1 < p := by linarith
  have hconj := (dualExp_holderConjugate hp1).symm
  have hconj_eq : 1 / dualExp p + 1 / p = 1 := by
    simpa only [one_div] using hconj.inv_add_inv_eq_one
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS_ne.card_pos
  have hp_pos : 0 < p := by linarith
  obtain ⟨_, _, _, _, hpush_sum, _, _, _, _⟩ := prStepWeight_props hp hπ₀ hS_ne hN₀
  let v : EuclideanSpace ℝ (Fin d) :=
    ∑ j ∈ S, (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j
  have hpush_part : ∑ c : Bool × Bool × Fin N₀,
      (if c.1 || c.2.1 then prStepWeight N₀ p π₀ S c • prStepLoss d N₀ hd p σ S c else 0) =
      -(prPi N₀ p S * (S.card : ℝ) ^ (-(1 / dualExp p))) • v := by
    have hterm : ∀ c : Bool × Bool × Fin N₀,
        (if c.1 || c.2.1 then prStepWeight N₀ p π₀ S c • prStepLoss d N₀ hd p σ S c else 0) =
        (if c.1 || c.2.1 then prStepWeight N₀ p π₀ S c else 0) •
          (-((S.card : ℝ) ^ (-(1 / dualExp p))) • v) := fun c ↦ by
      by_cases hc : (c.1 || c.2.1) = true
      · simp [hc, prStepLoss, v]
      · rw [ite_eq_right hc, ite_eq_right hc, zero_smul]
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.sum_smul, hpush_sum, smul_smul,
      mul_neg, neg_smul]
  have hrev_part : ∑ c : Bool × Bool × Fin N₀,
      (if !(c.1 || c.2.1) then prStepWeight N₀ p π₀ S c • prStepLoss d N₀ hd p σ S c else 0) =
      ((1 - prPi N₀ p S) / (S.card : ℝ)) • v := by
    rw [Fintype.sum_prod_type]
    have hT0 : ∀ b₁ : Bool, ∑ j : Fin N₀,
        (if !(true || b₁) then prStepWeight N₀ p π₀ S (true, b₁, j) •
          prStepLoss d N₀ hd p σ S (true, b₁, j) else 0) = 0 :=
      fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
    have hFT0 : ∑ j : Fin N₀,
        (if !(false || true) then prStepWeight N₀ p π₀ S (false, true, j) •
          prStepLoss d N₀ hd p σ S (false, true, j) else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool, hT0 true, hT0 false,
      add_zero, zero_add, Fintype.sum_prod_type, Fintype.sum_bool, hFT0, zero_add]
    dsimp only
    have heq : ∀ j : Fin N₀,
        (if !(false || false) then prStepWeight N₀ p π₀ S (false, false, j) •
          prStepLoss d N₀ hd p σ S (false, false, j) else 0) =
        if j ∈ S then ((1 - prPi N₀ p S) / (S.card : ℝ)) •
          ((if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j) else 0 := fun j ↦ by
      by_cases hj : j ∈ S
      · simp [prStepWeight, prStepLoss, hj]
      · simp [prStepWeight, prStepLoss, hj]
    rw [Finset.sum_congr rfl fun j _ ↦ heq j, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.smul_sum]
  have hsplit : ∑ c : Bool × Bool × Fin N₀,
      prStepWeight N₀ p π₀ S c • prStepLoss d N₀ hd p σ S c =
      (∑ c : Bool × Bool × Fin N₀,
        if c.1 || c.2.1 then prStepWeight N₀ p π₀ S c • prStepLoss d N₀ hd p σ S c else 0) +
      (∑ c : Bool × Bool × Fin N₀,
        if !(c.1 || c.2.1) then prStepWeight N₀ p π₀ S c • prStepLoss d N₀ hd p σ S c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    cases c.1 || c.2.1 <;> simp
  have hcoeff : -(prPi N₀ p S * (S.card : ℝ) ^ (-(1 / dualExp p))) +
      (1 - prPi N₀ p S) / (S.card : ℝ) = 0 := by
    have hpi : 1 - prPi N₀ p S = prPi N₀ p S * (S.card : ℝ) ^ (1 / p) := by
      rw [prPi]; field_simp [show (1 + (S.card : ℝ) ^ (1 / p)) ≠ 0 by positivity]; ring
    have hexp : 1 / p - 1 = -(1 / dualExp p) := by linarith
    have hpow : (S.card : ℝ) ^ (1 / p) / (S.card : ℝ) = (S.card : ℝ) ^ (-(1 / dualExp p)) := by
      nth_rw 2 [← Real.rpow_one (S.card : ℝ)]
      rw [← Real.rpow_sub hS_pos, hexp]
    rw [hpi, mul_div_assoc, hpow]; ring
  rw [hsplit, hpush_part, hrev_part, ← add_smul, hcoeff, zero_smul]

end PushReverseConstruction

end Papers.arxiv_2610_36097
