module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolu Wang, Jiang Hu, Hoi-To Wai,
   "Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation",
   arXiv:2608.04406, https://arxiv.org/abs/2608.04406. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04406.BasinInvariance
public import Papers.arxiv_2608_04406.AngleDependentPL

/-!
# Broad-Basin Linear Convergence of GRASSIA

Formalization of Section 3.4 and Appendix D of
`grassia-arxiv.tex` (`arXiv:2608.04406`). Iteration complexity
corollaries, sharper local convergence, shift-invariance, and non-vacuous joint witnesses live
in `IterationComplexity`, `LocalConvergence`, and `ShiftInvarianceAndWitnesses`.

## Main declarations

* `delayed_sequence_recurrence`: Lemma `\label{lem:recur}` solving delayed scalar recurrences
  `V_{t+1} ≤ a V_t - b W_t + c ∑_{s = (t - T_0)_+}^t W_s`.
* `recurrence_condition_of_stepsize`: step-size verification lemma for
  `delayed_sequence_recurrence`.
* `broad_basin_obj_linear_convergence`, `broad_basin_linear_convergence`: Theorem `\label{thm}`
  establishing linear convergence in objective gap and squared
  Grassmannian geodesic distance from broad angular initializations `dist_Gr(W^0, W*) ≤ ζ`.
* `concrete_stepsize_convergence`: Remark `\label{rem:zeta-gamma-choice}` evaluating all constants
  (`basinA`, `basinB`, `basinR`, `etaCompPos`) and convergence bounds at `ζ = π / (3 √2)`,
  `α = π / 3`.

## Source correspondence

Corresponds to `grassia-arxiv.tex`, Section 3.4 and Appendix D.1.

## Formalization Notes

None.
-/

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

public section

/-- From `0 < η ≤ 1 / (2 ν_avg)`, deduce `0 < ν_avg` and `η < 1 / ν_avg`. -/
theorem eta_half_lt_inv {η ν_avg : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * ν_avg)) :
    0 < ν_avg ∧ η < 1 / ν_avg := by
  have hν_pos : 0 < ν_avg := by
    by_contra hle
    push Not at hle
    have h1 : 1 / (2 * ν_avg) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
    linarith
  have hmul : η * (2 * ν_avg) ≤ 1 := (le_div_iff₀ (by positivity)).mp hη_le
  refine ⟨hν_pos, ?_⟩
  rw [lt_div_iff₀ hν_pos]
  nlinarith

/-! ### 1. Delayed Scalar Recurrence -/

section DelayedRecurrence

/-- **Delayed sequence recurrence** (Aytekin–Feyzmahdavian–Johansson 2016, Lemma 1;
`\label{lem:recur}`): for nonnegative sequences `{V_t}` and `{W_t}` obeying
`V_{t+1} ≤ a V_t - b W_t + c ∑_{s = (t - T_0)_+}^t W_s` with `a ∈ (0, 1)`, `b, c ≥ 0`, `T_0 ∈ ℕ`,
and `(c / (1 - a)) ((1 - a^{T_0 + 1}) / a^{T_0}) ≤ b`, one has `V_t ≤ a^t V_0` for all `t ≥ 0`. -/
theorem delayed_sequence_recurrence {V W : ℕ → ℝ} (_hV_nn : ∀ t : ℕ, 0 ≤ V t)
    (hW_nn : ∀ t : ℕ, 0 ≤ W t) {a b c : ℝ} (ha_pos : 0 < a) (ha_lt : a < 1)
    (_hb_nn : 0 ≤ b) (hc_nn : 0 ≤ c) (T₀ : ℕ)
    (hrec : ∀ t : ℕ, V (t + 1) ≤ a * V t - b * W t + c * ∑ s ∈ Finset.Icc (t - T₀) t, W s)
    (hcond : (c / (1 - a)) * ((1 - a ^ (T₀ + 1)) / a ^ T₀) ≤ b) :
    ∀ t : ℕ, V t ≤ a ^ t * V 0 := by
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
  have h1a_ne : 1 - a ≠ 0 := h1a_pos.ne'
  let w : ℕ → ℝ := fun j ↦ (c / (1 - a)) * (1 / a ^ (T₀ + 1 - j) - 1)
  have hw_nn : ∀ j : ℕ, j ≤ T₀ + 1 → 0 ≤ w j := by
    intro j hj
    dsimp only [w]
    have hpow_le : a ^ (T₀ + 1 - j) ≤ 1 := pow_le_one₀ ha_pos.le ha_lt.le
    have hpow_pos : 0 < a ^ (T₀ + 1 - j) := pow_pos ha_pos _
    have hge1 : 1 ≤ 1 / a ^ (T₀ + 1 - j) := (one_le_div hpow_pos).mpr hpow_le
    exact mul_nonneg (div_nonneg hc_nn h1a_pos.le) (sub_nonneg.mpr hge1)
  have hw_top : w (T₀ + 1) = 0 := by simp [w]
  have hw_step : ∀ j : ℕ, 1 ≤ j → j ≤ T₀ → c + w (j + 1) = a * w j := by
    intro j hj1 hjT
    dsimp only [w]
    have hexp : T₀ + 1 - j = (T₀ + 1 - (j + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp [ha_ne, h1a_ne]
    ring
  have hw_one_add_c : w 1 + c ≤ b := by
    dsimp only [w]
    have hexp : T₀ + 1 - 1 = T₀ := by omega
    rw [hexp]
    have hid : (c / (1 - a)) * (1 / a ^ T₀ - 1) + c =
        (c / (1 - a)) * ((1 - a ^ (T₀ + 1)) / a ^ T₀) := by
      rw [pow_succ]
      field_simp [ha_ne, h1a_ne]
      ring
    linarith
  let M : ℕ → ℝ := fun t ↦ V t + ∑ s ∈ Finset.Ico (t - T₀) t, w (t - s) * W s
  have hM0 : M 0 = V 0 := by simp [M]
  have hV_le_M : ∀ t : ℕ, V t ≤ M t := fun t ↦ by
    dsimp only [M]
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.Ico (t - T₀) t, w (t - s) * W s := by
      refine Finset.sum_nonneg fun s hs ↦ ?_
      simp only [Finset.mem_Ico] at hs
      exact mul_nonneg (hw_nn (t - s) (by omega)) (hW_nn s)
    linarith
  have hM_step : ∀ t : ℕ, M (t + 1) ≤ a * M t := by
    intro t
    by_cases hT₀ : T₀ = 0
    · subst hT₀
      have hM_eq : ∀ s : ℕ, M s = V s := fun s ↦ by simp [M]
      rw [hM_eq (t + 1), hM_eq t]
      have hrec_t := hrec t
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton] at hrec_t
      have hw1_zero : w 1 = 0 := by simp [w]
      have hcb : c ≤ b := by linarith
      have hWt_nonpos : (c - b) * W t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcb) (hW_nn t)
      linarith
    · dsimp only [M]
      have hIcc_split :
          ∑ s ∈ Finset.Icc (t - T₀) t, W s = W t + ∑ s ∈ Finset.Ico (t - T₀) t, W s := by
        have hsub : t - T₀ ≤ t := Nat.sub_le t T₀
        have hset : Finset.Icc (t - T₀) t = insert t (Finset.Ico (t - T₀) t) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hset, Finset.sum_insert (by simp)]
      have hIco_succ_split :
          ∑ s ∈ Finset.Ico (t + 1 - T₀) (t + 1), w (t + 1 - s) * W s =
            w 1 * W t + ∑ s ∈ Finset.Ico (t + 1 - T₀) t, w (t + 1 - s) * W s := by
        have hle : t + 1 - T₀ ≤ t := by omega
        have hset : Finset.Ico (t + 1 - T₀) (t + 1) = insert t (Finset.Ico (t + 1 - T₀) t) := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hset, Finset.sum_insert (by simp)]
        have h1 : t + 1 - t = 1 := by omega
        rw [h1]
      have hrewrite_tail :
          ∑ s ∈ Finset.Ico (t + 1 - T₀) t, w (t + 1 - s) * W s =
            ∑ s ∈ Finset.Ico (t - T₀) t,
              (if s ∈ Finset.Ico (t + 1 - T₀) t then w (t + 1 - s) else 0) * W s := by
        have hite_mul :
            ∑ s ∈ Finset.Ico (t - T₀) t,
              (if s ∈ Finset.Ico (t + 1 - T₀) t then w (t + 1 - s) else 0) * W s =
            ∑ s ∈ Finset.Ico (t - T₀) t,
              if s ∈ Finset.Ico (t + 1 - T₀) t then w (t + 1 - s) * W s else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs <;> ring
        rw [hite_mul, ← Finset.sum_filter]
        have hfilt :
            Finset.filter (fun s ↦ s ∈ Finset.Ico (t + 1 - T₀) t) (Finset.Ico (t - T₀) t) =
              Finset.Ico (t + 1 - T₀) t := by
          ext s; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hfilt]
      have htail_eq :
          c * ∑ s ∈ Finset.Ico (t - T₀) t, W s +
            ∑ s ∈ Finset.Ico (t + 1 - T₀) t, w (t + 1 - s) * W s =
            a * ∑ s ∈ Finset.Ico (t - T₀) t, w (t - s) * W s := by
        rw [hrewrite_tail, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_Ico] at hs ⊢
        by_cases hmem : t + 1 - T₀ ≤ s ∧ s < t
        · split_ifs
          · have hstep := hw_step (t - s) (by omega) (by omega)
            have hidx : t - s + 1 = t + 1 - s := by omega
            rw [hidx] at hstep
            calc
              c * W s + w (t + 1 - s) * W s = (c + w (t + 1 - s)) * W s := by ring
              _ = (a * w (t - s)) * W s := by rw [hstep]
              _ = a * (w (t - s) * W s) := by ring
          · contradiction
        · split_ifs
          · contradiction
          · have hts : t - s = T₀ := by omega
            have hstep := hw_step T₀ (by omega) le_rfl
            rw [hw_top, add_zero] at hstep
            rw [hts]
            calc
              c * W s + 0 * W s = c * W s := by ring
              _ = (a * w T₀) * W s := by rw [hstep]
              _ = a * (w T₀ * W s) := by ring
      have hrec_t := hrec t
      rw [hIcc_split] at hrec_t
      have hWt_nonpos : (w 1 + c - b) * W t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw_one_add_c) (hW_nn t)
      linarith
  have hM_bound : ∀ t : ℕ, M t ≤ a ^ t * M 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        M (t + 1) ≤ a * M t := hM_step t
        _ ≤ a * (a ^ t * M 0) := mul_le_mul_of_nonneg_left ih ha_pos.le
        _ = a ^ (t + 1) * M 0 := by rw [pow_succ']; ring
  exact fun t ↦ (hV_le_M t).trans ((hM_bound t).trans_eq (by rw [hM0]))

private lemma one_sub_mul_le_pow_of_le_one {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hprod : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    rw [pow_succ]
    push_cast
    nlinarith

/-- Stepsize verification for `delayed_sequence_recurrence` under
`η ≤ 1 / (4 r (τ + 1))` and `η ≤ 1 / (24 ν_avg (τ + 1))`. -/
theorem recurrence_condition_of_stepsize {r ν_avg η : ℝ} (τ : ℕ)
    (hr_pos : 0 < r) (_hν_avg_nn : 0 ≤ ν_avg) (hη_pos : 0 < η)
    (hη_r : η ≤ 1 / (4 * r * ((τ : ℝ) + 1)))
    (hη_tau : η ≤ 1 / (24 * ν_avg * ((τ : ℝ) + 1))) :
    0 < 1 - r * η ∧ 1 - r * η < 1 ∧
      ((144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3) / (1 - (1 - r * η))) *
        ((1 - (1 - r * η) ^ (τ + 1)) / (1 - r * η) ^ τ) ≤ (1 / 2 : ℝ) * η := by
  let a := 1 - r * η
  have h4r_pos : 0 < 4 * r * ((τ : ℝ) + 1) := by positivity
  have hrη_le : r * η ≤ 1 / (4 * ((τ : ℝ) + 1)) := by
    have h := (le_div_iff₀ h4r_pos).mp hη_r
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hrη_pos : 0 < r * η := mul_pos hr_pos hη_pos
  have hrη_lt1 : r * η < 1 := by
    have h1 : (1 : ℝ) / (4 * ((τ : ℝ) + 1)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by linarith [show (0 : ℝ) ≤ τ by positivity])
    linarith
  refine ⟨sub_pos.mpr hrη_lt1, by linarith, ?_⟩
  rcases Nat.eq_zero_or_pos τ with rfl | hτ_pos
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div]
    positivity
  · have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ_pos
    have h24_pos : 0 < 24 * ν_avg * ((τ : ℝ) + 1) := by
      by_contra hle
      push Not at hle
      have hdiv0 : 1 / (24 * ν_avg * ((τ : ℝ) + 1)) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos zero_le_one hle
      linarith
    have h24_mul : 24 * ν_avg * ((τ : ℝ) + 1) * η ≤ 1 := by
      have h := (le_div_iff₀ h24_pos).mp hη_tau
      linarith
    have ha_pow : (3 / 4 : ℝ) ≤ a ^ τ := by
      have hbern := one_sub_mul_le_pow_of_le_one hrη_lt1.le τ
      have h4τ_pos : 0 < 4 * ((τ : ℝ) + 1) := by positivity
      have hτ_prod : (τ : ℝ) * (r * η) ≤ 1 / 4 := by
        calc
          (τ : ℝ) * (r * η) ≤ (τ : ℝ) * (1 / (4 * ((τ : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hrη_le hτ_real_pos.le
          _ = (τ : ℝ) / (4 * ((τ : ℝ) + 1)) := mul_one_div _ _
          _ ≤ 1 / 4 := by
                rw [div_le_iff₀ h4τ_pos]
                linarith
      dsimp only [a]; linarith
    have hgeom : (1 - a ^ (τ + 1)) / (1 - a) ≤ (τ : ℝ) + 1 := by
      have h1a_pos : 0 < 1 - a := by dsimp only [a]; linarith
      rw [div_le_iff₀ h1a_pos]
      have hid : 1 - a ^ (τ + 1) = (1 - a) * ∑ l ∈ Finset.range (τ + 1), a ^ l := by
        have h := mul_geom_sum a (τ + 1)
        linarith
      have hsum_le : ∑ l ∈ Finset.range (τ + 1), a ^ l ≤ (τ : ℝ) + 1 := by
        calc
          ∑ l ∈ Finset.range (τ + 1), a ^ l ≤ ∑ _ ∈ Finset.range (τ + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun l _ ↦
              pow_le_one₀ (by dsimp only [a]; linarith) (by dsimp only [a]; linarith)
          _ = (τ : ℝ) + 1 := by simp [Nat.cast_add]
      rw [hid]
      have hmul := mul_le_mul_of_nonneg_left hsum_le h1a_pos.le
      linarith
    have ha_pow_pos : 0 < a ^ τ := lt_of_lt_of_le (by norm_num) ha_pow
    have hquot_le : ((1 - a ^ (τ + 1)) / (1 - a)) / a ^ τ ≤ (4 / 3 : ℝ) * ((τ : ℝ) + 1) := by
      rw [div_le_iff₀ ha_pow_pos]
      calc
        (1 - a ^ (τ + 1)) / (1 - a) ≤ (τ : ℝ) + 1 := hgeom
        _ = ((4 / 3 : ℝ) * ((τ : ℝ) + 1)) * (3 / 4) := by ring
        _ ≤ ((4 / 3 : ℝ) * ((τ : ℝ) + 1)) * a ^ τ :=
              mul_le_mul_of_nonneg_left ha_pow (by positivity)
    let c := 144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have hrearr :
        (c / (1 - a)) * ((1 - a ^ (τ + 1)) / a ^ τ) =
          c * (((1 - a ^ (τ + 1)) / (1 - a)) / a ^ τ) := by ring
    rw [hrearr]
    calc
      c * (((1 - a ^ (τ + 1)) / (1 - a)) / a ^ τ)
          ≤ c * ((4 / 3 : ℝ) * ((τ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hquot_le hc_nn
      _ = 192 * ν_avg ^ 2 * (τ : ℝ) * ((τ : ℝ) + 1) * η ^ 3 := by dsimp only [c]; ring
      _ ≤ 288 * ν_avg ^ 2 * ((τ : ℝ) + 1) ^ 2 * η ^ 3 := by
            have h1 : 192 * (τ : ℝ) ≤ 288 * ((τ : ℝ) + 1) := by linarith
            have h2 : 0 ≤ ν_avg ^ 2 * ((τ : ℝ) + 1) * η ^ 3 := by positivity
            nlinarith
      _ = ((1 / 2 : ℝ) * η) * (24 * ν_avg * ((τ : ℝ) + 1) * η) ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * η) * 1 ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h24_mul 2) (by positivity)
      _ = (1 / 2 : ℝ) * η := by ring

end DelayedRecurrence

/-! ### 2. Broad-Basin Linear Convergence -/

section BroadBasinConvergence

private lemma sin_sq_lower_of_le {θ α : ℝ} (hθ_nn : 0 ≤ θ) (hθα : θ ≤ α)
    (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2) :
    (Real.sin α ^ 2 / α ^ 2) * θ ^ 2 ≤ Real.sin θ ^ 2 := by
  rcases eq_or_lt_of_le hθ_nn with rfl | hθ_pos
  · simp
  · have hsin_α_pos : 0 < Real.sin α :=
      Real.sin_pos_of_mem_Ioo ⟨hα_pos, by linarith [hα_lt, Real.pi_pos]⟩
    have hanti : AntitoneOn (fun x : ℝ ↦ Real.sin x / x) (Set.Ioo 0 (Real.pi / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.pi / 2)) ?_ ?_ ?_
      · intro x hx
        exact (Real.continuous_sin.continuousAt.div continuousAt_id hx.1.ne').continuousWithinAt
      · rw [interior_Ioo]
        intro x hx
        exact ((Real.hasDerivAt_sin x).div (hasDerivAt_id x)
          hx.1.ne').differentiableAt.differentiableWithinAt
      · rw [interior_Ioo]
        intro x hx
        have hd : HasDerivAt (fun u : ℝ ↦ Real.sin u / u)
            ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
          (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx.1.ne'
        rw [hd.deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
        have hcos_pos : 0 < Real.cos x :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
        have htan : x ≤ Real.sin x / Real.cos x := by
          rw [← Real.tan_eq_sin_div_cos]
          exact Real.le_tan hx.1.le hx.2
        have hmul := (le_div_iff₀ hcos_pos).mp htan
        linarith
    have hsin_div : Real.sin α / α ≤ Real.sin θ / θ :=
      hanti ⟨hθ_pos, lt_of_le_of_lt hθα hα_lt⟩ ⟨hα_pos, hα_lt⟩ hθα
    have hsin_mul : (Real.sin α / α) * θ ≤ Real.sin θ := by
      have h := mul_le_mul_of_nonneg_right hsin_div hθ_pos.le
      have hθ_ne : θ ≠ 0 := hθ_pos.ne'
      calc
        (Real.sin α / α) * θ ≤ (Real.sin θ / θ) * θ := h
        _ = Real.sin θ := div_mul_cancel₀ _ hθ_ne
    have hsq :=
      pow_le_pow_left₀ (mul_nonneg (div_nonneg hsin_α_pos.le hα_pos.le) hθ_pos.le) hsin_mul 2
    simpa only [mul_pow, div_pow] using hsq

private lemma dist_sq_le_of_obj_gap_and_angle {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd hA)
    {W_star W : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) hA)
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (hangle : ∀ i : Fin k, Matrix.principalAngle W W_star i ≤ α) :
    Matrix.grassmannGeodesicDistSq W W_star ≤
      (α ^ 2 * (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA)) /
        (eigengap k hk1 hkd hA * Real.sin α ^ 2) := by
  obtain ⟨U, hU⟩ := exists_isOrderedEigenbasis hA
  let U_star := leadingEigenspaceBasis k (le_of_lt hkd) U
  have hU_star :=
    leadingEigenspaceBasis_mem_stiefelMatrixSet (le_of_lt hkd)
      ((isOrderedEigenbasis_iff _ _ _).mp hU).1
  have hP_eq := orthonormalProjMat_eq_of_totalObj_eq_optObjValue hk1 hkd hA hδ hU hW_star hmin
  obtain ⟨hchord_lo, _⟩ := totalObj_sub_optObjValue_chordal_bounds hk1 hkd hA hU hW
  have hsum_eq :
      ∑ i : Fin k, Real.sin (Matrix.principalAngle W U_star i) ^ 2 =
        ∑ i : Fin k, Real.sin (Matrix.principalAngle W W_star i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpa :=
      Matrix.principalAngle_eq_of_orthonormalProjMat_eq hW hW hW_star hU_star rfl hP_eq i.1
    simp [U_star, hpa]
  have hsin_sum :
      (Real.sin α ^ 2 / α ^ 2) * Matrix.grassmannGeodesicDistSq W W_star ≤
        ∑ i : Fin k, Real.sin (Matrix.principalAngle W W_star i) ^ 2 := by
    rw [← Fintype.sum_equiv (finCongr (Fintype.card_fin k))
      (fun i : Fin (Fintype.card (Fin k)) ↦ Real.sin (Matrix.principalAngle W W_star i) ^ 2)
      (fun i : Fin k ↦ Real.sin (Matrix.principalAngle W W_star i) ^ 2) (fun _ ↦ rfl)]
    rw [Matrix.grassmannGeodesicDistSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact sin_sq_lower_of_le (Matrix.principalAngle_nonneg _ _ i)
      (hangle ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Fintype.card_fin k)⟩) hα_pos hα_lt
  let δ := eigengap k hk1 hkd hA
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_mem_Ioo ⟨hα_pos, by linarith [hα_lt, Real.pi_pos]⟩
  have hden_pos : 0 < δ * Real.sin α ^ 2 := by positivity
  have hgap_ge :
      ((δ * Real.sin α ^ 2) / α ^ 2) * Matrix.grassmannGeodesicDistSq W W_star ≤
        totalObj A_comp W - optObjValue k (le_of_lt hkd) hA := by
    calc
      ((δ * Real.sin α ^ 2) / α ^ 2) * Matrix.grassmannGeodesicDistSq W W_star
          = δ * ((Real.sin α ^ 2 / α ^ 2) * Matrix.grassmannGeodesicDistSq W W_star) := by ring
      _ ≤ δ * ∑ i : Fin k, Real.sin (Matrix.principalAngle W W_star i) ^ 2 :=
            mul_le_mul_of_nonneg_left hsin_sum hδ.le
      _ ≤ totalObj A_comp W - optObjValue k (le_of_lt hkd) hA := by
            rw [← hsum_eq]; exact hchord_lo
  rw [le_div_iff₀ hden_pos]
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have hmul := mul_le_mul_of_nonneg_right hgap_ge hα2_pos.le
  have hα2_ne : α ^ 2 ≠ 0 := hα2_pos.ne'
  have hcancel :
      (((δ * Real.sin α ^ 2) / α ^ 2) * Matrix.grassmannGeodesicDistSq W W_star) * α ^ 2 =
        Matrix.grassmannGeodesicDistSq W W_star * (δ * Real.sin α ^ 2) := by
    field_simp [hα2_ne]
  linarith

/-- **Broad-basin objective-gap linear convergence** (Appendix D.1):
under the hypotheses of Theorem `\label{thm}`,
`F(W^t) - F* ≤ (1 - δ cos^2(α) η)^t (F(W^0) - F*)` for all `t ≥ 0`. -/
theorem broad_basin_obj_linear_convergence {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    {ζ α η : ℝ} (hζ_nn : 0 ≤ ζ) (hζ_lt : ζ < α) (hα_lt : α < Real.pi / 2)
    (hη_pos : 0 < η)
    (hη_zero : η ≤ etaZero (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp) k)
    (hη_cpo : η ≤ 1 / (4 * avgSpectralSpread (by omega) hA_comp * cPo k * Real.sqrt k))
    (hη_tau : η ≤ 1 / (24 * avgSpectralSpread (by omega) hA_comp * ((τ : ℝ) + 1)))
    (hη_pl : η ≤ 1 / (4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) *
      Real.cos α ^ 2 * ((τ : ℝ) + 1)))
    (hη_comp : AdmissibleEtaComp (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp)
      (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ ζ α η)
    (traj : GrassiaTrajectory d k n A_comp η τ)
    (hinit : Matrix.grassmannGeodesicDist (traj.W 0) W_star ≤ ζ) (t : ℕ) :
    totalObj A_comp (traj.W t) - optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp) ≤
      (1 - eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) * Real.cos α ^ 2 * η) ^ t *
        (totalObj A_comp (traj.W 0) -
          optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp)) := by
  have hd : 0 < d := by omega
  let hA := isHermitian_avgMatrix hA_comp
  let δ := eigengap k hk1 hkd hA
  let ν_avg := avgSpectralSpread hd hA_comp
  have hα_pos : 0 < α := lt_of_le_of_lt hζ_nn hζ_lt
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_pos, Real.pi_pos], hα_lt⟩
  let r := δ * Real.cos α ^ 2
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hη_pl_r : η ≤ 1 / (4 * r * ((τ : ℝ) + 1)) := by
    have h4eq : 4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) * Real.cos α ^ 2 *
        ((τ : ℝ) + 1) = 4 * r * ((τ : ℝ) + 1) := by dsimp only [r, δ, hA]; ring
    rwa [h4eq] at hη_pl
  obtain ⟨ha_pos, ha_lt, hcond⟩ :=
    recurrence_condition_of_stepsize τ hr_pos (avgSpectralSpread_nonneg hd hA_comp)
      hη_pos hη_pl_r hη_tau
  have hη_half : η ≤ 1 / (2 * ν_avg) :=
    hη_zero.trans (by rw [etaZero_def]; exact min_le_left _ _)
  obtain ⟨_, hη_lt⟩ := eta_half_lt_inv hη_pos hη_half
  have hbasin := mem_angularNeighborhood_of_basin_invariance hk1 hkd hA_comp hδ hW_star hmin
    hζ_nn hζ_lt hα_lt hη_pos hη_zero hη_cpo hη_tau hη_comp traj hinit
  let V : ℕ → ℝ := fun s ↦ totalObj A_comp (traj.W s) - optObjValue k (le_of_lt hkd) hA
  let W_seq : ℕ → ℝ := fun s ↦ ‖traj.G s‖ ^ 2
  have hV_nn : ∀ s : ℕ, 0 ≤ V s := fun s ↦
    totalObj_sub_optObjValue_nonneg hk1 hkd hA (traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt s)
  have hrec : ∀ s : ℕ,
      V (s + 1) ≤ (1 - r * η) * V s - (1 / 2 : ℝ) * η * W_seq s +
        (144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3) * ∑ u ∈ Finset.Icc (s - τ) s, W_seq u := by
    intro s
    have hWs := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt s
    have hpl := angle_dependent_gradient_dominance_of_isMin hk1 hkd hA hδ hW_star hmin hWs
    have hcos_le : Real.cos α ≤ Real.cos (Matrix.principalAngle (traj.W s) W_star (k - 1)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Matrix.principalAngle_nonneg _ _ _)
        (by linarith [hα_lt, Real.pi_pos]) (mem_angularNeighborhood_iff.mp (hbasin s)).2
    have hcos_sq :
        Real.cos α ^ 2 ≤ Real.cos (Matrix.principalAngle (traj.W s) W_star (k - 1)) ^ 2 :=
      pow_le_pow_left₀ hcos_pos.le hcos_le 2
    have hgrad_lb : 4 * r * V s ≤ ‖totalRiemGrad A_comp (traj.W s)‖ ^ 2 := by
      have h1 : r * V s ≤
          δ * Real.cos (Matrix.principalAngle (traj.W s) W_star (k - 1)) ^ 2 * V s := by
        dsimp only [r]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcos_sq hδ.le) (hV_nn s)
      dsimp only [V] at h1 ⊢
      linarith
    have hdesc := traj.one_step_descent hd hA_comp hη_pos hη_zero s
    have hIco_le_Icc :
        ∑ u ∈ Finset.Ico (s - τ) s, W_seq u ≤ ∑ u ∈ Finset.Icc (s - τ) s, W_seq u :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (fun _ _ _ ↦ sq_nonneg _)
    have hdelay_le :
        (144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3) * ∑ u ∈ Finset.Ico (s - τ) s, W_seq u ≤
          (144 * ν_avg ^ 2 * (τ : ℝ) * η ^ 3) * ∑ u ∈ Finset.Icc (s - τ) s, W_seq u :=
      mul_le_mul_of_nonneg_left hIco_le_Icc (by positivity)
    dsimp only [V, W_seq]
    nlinarith
  exact delayed_sequence_recurrence hV_nn (fun _ ↦ sq_nonneg _) ha_pos ha_lt
    (by positivity) (by positivity) τ hrec hcond t

/-- **Broad-basin linear convergence**:
under `δ > 0`, bounded staleness `τ`, initialization `dist_Gr(W^0, W*) ≤ ζ < α < π / 2`, and
admissible stepsize `η`,
`dist_Gr^2(W^t, W*) ≤ (1 - δ cos^2(α) η)^t (α^2 (F(W^0) - F*) / (δ sin^2 α))` for all `t ≥ 0`. -/
theorem broad_basin_linear_convergence {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    {ζ α η : ℝ} (hζ_nn : 0 ≤ ζ) (hζ_lt : ζ < α) (hα_lt : α < Real.pi / 2)
    (hη_pos : 0 < η)
    (hη_zero : η ≤ etaZero (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp) k)
    (hη_cpo : η ≤ 1 / (4 * avgSpectralSpread (by omega) hA_comp * cPo k * Real.sqrt k))
    (hη_tau : η ≤ 1 / (24 * avgSpectralSpread (by omega) hA_comp * ((τ : ℝ) + 1)))
    (hη_pl : η ≤ 1 / (4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) *
      Real.cos α ^ 2 * ((τ : ℝ) + 1)))
    (hη_comp : AdmissibleEtaComp (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp)
      (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ ζ α η)
    (traj : GrassiaTrajectory d k n A_comp η τ)
    (hinit : Matrix.grassmannGeodesicDist (traj.W 0) W_star ≤ ζ) (t : ℕ) :
    Matrix.grassmannGeodesicDistSq (traj.W t) W_star ≤
      (1 - eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) * Real.cos α ^ 2 * η) ^ t *
        (α ^ 2 * (totalObj A_comp (traj.W 0) -
          optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp)) /
          (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) * Real.sin α ^ 2)) := by
  have hd : 0 < d := by omega
  let hA := isHermitian_avgMatrix hA_comp
  let δ := eigengap k hk1 hkd hA
  have hα_pos : 0 < α := lt_of_le_of_lt hζ_nn hζ_lt
  have hη_half : η ≤ 1 / (2 * avgSpectralSpread hd hA_comp) :=
    hη_zero.trans (by rw [etaZero_def]; exact min_le_left _ _)
  obtain ⟨_, hη_lt⟩ := eta_half_lt_inv hη_pos hη_half
  have hWt := traj.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt t
  have hdist_t := lyapunov_basin_invariance hk1 hkd hA_comp hδ hW_star hmin hζ_nn hζ_lt hα_lt
    hη_pos hη_zero hη_cpo hη_tau hη_comp traj hinit t
  have hangle_t : ∀ i : Fin k, Matrix.principalAngle (traj.W t) W_star i ≤ α := fun i ↦ by
    have hnn : 0 ≤ Matrix.principalAngle (traj.W t) W_star i := Matrix.principalAngle_nonneg _ _ i
    have hsum :
        ∑ j : Fin (Fintype.card (Fin k)), Matrix.principalAngle (traj.W t) W_star j ^ 2 =
          ∑ j : Fin k, Matrix.principalAngle (traj.W t) W_star j ^ 2 :=
      Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun _ ↦ rfl
    have hsq : Matrix.principalAngle (traj.W t) W_star i ^ 2 ≤ α ^ 2 := by
      calc
        Matrix.principalAngle (traj.W t) W_star i ^ 2
            ≤ Matrix.grassmannGeodesicDistSq (traj.W t) W_star := by
              rw [Matrix.grassmannGeodesicDistSq_def, hsum]
              exact Finset.single_le_sum
                (f := fun j : Fin k ↦ Matrix.principalAngle (traj.W t) W_star j ^ 2)
                (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ = Matrix.grassmannGeodesicDist (traj.W t) W_star ^ 2 :=
              (Matrix.sq_grassmannGeodesicDist _ _).symm
        _ ≤ α ^ 2 := pow_le_pow_left₀ (Matrix.grassmannGeodesicDist_nonneg _ _) hdist_t 2
    have habs : |Matrix.principalAngle (traj.W t) W_star i| ≤ |α| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hnn, abs_of_pos hα_pos] at habs
  have hdist_gap :=
    dist_sq_le_of_obj_gap_and_angle hk1 hkd hA hδ hW_star hmin hWt hα_pos hα_lt hangle_t
  have hobj_lin := broad_basin_obj_linear_convergence hk1 hkd hA_comp hδ hW_star hmin
    hζ_nn hζ_lt hα_lt hη_pos hη_zero hη_cpo hη_tau hη_pl hη_comp traj hinit t
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_mem_Ioo ⟨hα_pos, by linarith [hα_lt, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_pos, Real.pi_pos], hα_lt⟩
  have h4r_pos : 0 < 4 * (δ * Real.cos α ^ 2) * ((τ : ℝ) + 1) := by positivity
  have hrη_le : δ * Real.cos α ^ 2 * η ≤ 1 := by
    have h4eq : 4 * eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) * Real.cos α ^ 2 *
        ((τ : ℝ) + 1) = 4 * (δ * Real.cos α ^ 2) * ((τ : ℝ) + 1) := by dsimp only [δ, hA]; ring
    have hη_pl' : η ≤ 1 / (4 * (δ * Real.cos α ^ 2) * ((τ : ℝ) + 1)) := by rwa [h4eq] at hη_pl
    have h := (le_div_iff₀ h4r_pos).mp hη_pl'
    have h1 : 1 ≤ 4 * ((τ : ℝ) + 1) := by have : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ; linarith
    have h2 : δ * Real.cos α ^ 2 * η ≤ (δ * Real.cos α ^ 2 * η) * (4 * ((τ : ℝ) + 1)) :=
      le_mul_of_one_le_right (by positivity) h1
    linarith
  have hbase_nn : 0 ≤ (1 - δ * Real.cos α ^ 2 * η) ^ t := pow_nonneg (by linarith) t
  have hden_pos : 0 < δ * Real.sin α ^ 2 := by positivity
  calc
    Matrix.grassmannGeodesicDistSq (traj.W t) W_star
        ≤ (α ^ 2 * (totalObj A_comp (traj.W t) - optObjValue k (le_of_lt hkd) hA)) /
            (δ * Real.sin α ^ 2) := hdist_gap
    _ ≤ (α ^ 2 * ((1 - δ * Real.cos α ^ 2 * η) ^ t *
            (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA))) /
          (δ * Real.sin α ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hobj_lin (sq_nonneg α)) hden_pos.le
    _ = (1 - δ * Real.cos α ^ 2 * η) ^ t *
          (α ^ 2 * (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA) /
            (δ * Real.sin α ^ 2)) := by ring

/-- **Convergence under concrete radii `ζ = π / (3 √2)`, `α = π / 3`**: evaluates `A_{δ, π/3} =
27 √3 π / δ`,
`B_{k, π/3} = 17 / 8 + 2 C_po √k π / 3`, `R_{ζ, α} = 1 / ν`, the explicit compatibility bound
`η_comp`, and yields
`dist_Gr^2(W^t, W*) ≤ (1 - δ η / 4)^t (4 π^2 / (27 δ)) (F(W^0) - F*)`. -/
theorem concrete_stepsize_convergence {d k n τ : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp))
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_zero : η ≤ etaZero (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp) k)
    (hη_cpo : η ≤ 1 / (4 * avgSpectralSpread (by omega) hA_comp * cPo k * Real.sqrt k))
    (hη_tau : η ≤ 1 / (24 * avgSpectralSpread (by omega) hA_comp * ((τ : ℝ) + 1)))
    (hη_pl : η ≤ 1 / (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) * ((τ : ℝ) + 1)))
    (hη_comp : AdmissibleEtaComp (spectralSpread (by omega) (isHermitian_avgMatrix hA_comp))
      (avgSpectralSpread (by omega) hA_comp)
      (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) k τ
      (Real.pi / (3 * Real.sqrt 2)) (Real.pi / 3) η)
    (traj : GrassiaTrajectory d k n A_comp η τ)
    (hinit : Matrix.grassmannGeodesicDist (traj.W 0) W_star ≤ Real.pi / (3 * Real.sqrt 2)) :
    let hA := isHermitian_avgMatrix hA_comp
    let δ := eigengap k hk1 hkd hA
    let ν := spectralSpread (by omega) hA
    let ν_avg := avgSpectralSpread (by omega) hA_comp
    basinA δ (Real.pi / 3) = 27 * Real.sqrt 3 * Real.pi / δ ∧
      basinB k (Real.pi / 3) = 17 / 8 + 2 * cPo k * Real.sqrt k * Real.pi / 3 ∧
      basinR ν (Real.pi / (3 * Real.sqrt 2)) (Real.pi / 3) = 1 / ν ∧
      etaCompPos ν ν_avg δ k τ (Real.pi / (3 * Real.sqrt 2)) (Real.pi / 3) =
        (if τ = 0 then
          1 / (4 * basinB k (Real.pi / 3) * ν)
        else
          min (1 / (4 * basinB k (Real.pi / 3) * ν))
            (1 / (2 * ν_avg * (τ : ℝ) *
              Real.sqrt (144 + 27 * Real.sqrt 3 * Real.pi * ν / δ)))) ∧
      ∀ t : ℕ, Matrix.grassmannGeodesicDistSq (traj.W t) W_star ≤
        (1 - δ * η / 4) ^ t *
          ((4 * Real.pi ^ 2 / (27 * δ)) *
            (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA)) := by
  intro hA δ ν ν_avg
  have hpi_pos := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hA_eq : basinA δ (Real.pi / 3) = 27 * Real.sqrt 3 * Real.pi / δ := by
    rw [basinA_def, Real.tan_pi_div_three]
    field_simp [hpi_ne, hδ.ne']
    ring
  have hB_eq : basinB k (Real.pi / 3) = 17 / 8 + 2 * cPo k * Real.sqrt k * Real.pi / 3 := by
    rw [basinB_def]; ring
  have hR_eq : basinR ν (Real.pi / (3 * Real.sqrt 2)) (Real.pi / 3) = 1 / ν := by
    rw [basinR_def]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnum : (Real.pi / 3) ^ 2 - (Real.pi / (3 * Real.sqrt 2)) ^ 2 = Real.pi ^ 2 / 18 := by
      calc
        (Real.pi / 3) ^ 2 - (Real.pi / (3 * Real.sqrt 2)) ^ 2
            = Real.pi ^ 2 / 9 - Real.pi ^ 2 / (9 * Real.sqrt 2 ^ 2) := by ring
        _ = Real.pi ^ 2 / 9 - Real.pi ^ 2 / (9 * 2) := by rw [hsq2]
        _ = Real.pi ^ 2 / 18 := by ring
    have hden : ν * (Real.pi / (3 * Real.sqrt 2)) ^ 2 = ν * (Real.pi ^ 2 / 18) := by
      calc
        ν * (Real.pi / (3 * Real.sqrt 2)) ^ 2
            = ν * (Real.pi ^ 2 / (9 * Real.sqrt 2 ^ 2)) := by ring
        _ = ν * (Real.pi ^ 2 / (9 * 2)) := by rw [hsq2]
        _ = ν * (Real.pi ^ 2 / 18) := by ring
    rw [hnum, hden]
    have hpi2_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi_ne
    by_cases hν0 : ν = 0
    · simp [hν0]
    · field_simp [hν0, hpi2_ne]
  have hν_pos : 0 < ν := lt_of_lt_of_le hδ (eigengap_le_spectralSpread k hk1 hkd hA)
  have hη_comp_eq :
      etaCompPos ν ν_avg δ k τ (Real.pi / (3 * Real.sqrt 2)) (Real.pi / 3) =
        if τ = 0 then
          1 / (4 * basinB k (Real.pi / 3) * ν)
        else
          min (1 / (4 * basinB k (Real.pi / 3) * ν))
            (1 / (2 * ν_avg * (τ : ℝ) *
              Real.sqrt (144 + 27 * Real.sqrt 3 * Real.pi * ν / δ))) := by
    rw [etaCompPos_def, hR_eq, hA_eq]
    split_ifs with hτ
    · ring
    · have hdiv_eq :
          (1 / ν) / (4 * (27 * Real.sqrt 3 * Real.pi / δ) + 576 * (1 / ν)) =
            1 / (4 * (144 + 27 * Real.sqrt 3 * Real.pi * ν / δ)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        have hmul : ν * (4 * (27 * Real.sqrt 3 * Real.pi / δ) + 576 * (1 / ν)) =
            4 * (144 + 27 * Real.sqrt 3 * Real.pi * ν / δ) := by
          field_simp [hν_pos.ne', hδ.ne']; ring
        calc
          (1 / ν) * (4 * (144 + 27 * Real.sqrt 3 * Real.pi * ν / δ))
              = (1 / ν) * (ν * (4 * (27 * Real.sqrt 3 * Real.pi / δ) + 576 * (1 / ν))) := by
                rw [hmul]
          _ = 1 * (4 * (27 * Real.sqrt 3 * Real.pi / δ) + 576 * (1 / ν)) := by
                rw [← mul_assoc, one_div_mul_cancel hν_pos.ne']
      have hsqrt_eq :
          Real.sqrt (1 / (4 * (144 + 27 * Real.sqrt 3 * Real.pi * ν / δ))) =
            1 / (2 * Real.sqrt (144 + 27 * Real.sqrt 3 * Real.pi * ν / δ)) := by
        rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
      rw [hdiv_eq, hsqrt_eq]
      have hterm1 : (1 / ν) / (4 * basinB k (Real.pi / 3)) =
          1 / (4 * basinB k (Real.pi / 3) * ν) := by ring
      have hterm2 :
          (1 / (ν_avg * (τ : ℝ))) *
            (1 / (2 * Real.sqrt (144 + 27 * Real.sqrt 3 * Real.pi * ν / δ))) =
          1 / (2 * ν_avg * (τ : ℝ) *
            Real.sqrt (144 + 27 * Real.sqrt 3 * Real.pi * ν / δ)) := by ring
      rw [hterm1, hterm2]
  refine ⟨hA_eq, hB_eq, hR_eq, hη_comp_eq, fun t ↦ ?_⟩
  have hζ_nn : 0 ≤ Real.pi / (3 * Real.sqrt 2) := by positivity
  have hζ_lt : Real.pi / (3 * Real.sqrt 2) < Real.pi / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    nlinarith
  have hα_lt : Real.pi / 3 < Real.pi / 2 := by linarith
  have hcos_sq : Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by
    rw [Real.cos_pi_div_three]; norm_num
  have hsin_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 3 / 4 := by rw [h3]
  have hη_pl' : η ≤ 1 / (4 * δ * Real.cos (Real.pi / 3) ^ 2 * ((τ : ℝ) + 1)) := by
    have h4eq : 4 * δ * Real.cos (Real.pi / 3) ^ 2 * ((τ : ℝ) + 1) =
        eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) * ((τ : ℝ) + 1) := by
      rw [hcos_sq]; dsimp only [δ, hA]; ring
    rwa [h4eq]
  have hconv := broad_basin_linear_convergence hk1 hkd hA_comp hδ hW_star hmin
    hζ_nn hζ_lt hα_lt hη_pos hη_zero hη_cpo hη_tau hη_pl' hη_comp traj hinit t
  have hrate : 1 - eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) *
      Real.cos (Real.pi / 3) ^ 2 * η = 1 - δ * η / 4 := by
    rw [hcos_sq]; dsimp only [δ, hA]; ring
  have hconst :
      ((Real.pi / 3) ^ 2 * (totalObj A_comp (traj.W 0) -
          optObjValue k (le_of_lt hkd) (isHermitian_avgMatrix hA_comp))) /
        (eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp) * Real.sin (Real.pi / 3) ^ 2) =
      (4 * Real.pi ^ 2 / (27 * δ)) *
        (totalObj A_comp (traj.W 0) - optObjValue k (le_of_lt hkd) hA) := by
    rw [hsin_sq]; dsimp only [δ, hA]; field_simp [hδ.ne']; ring
  simpa only [hrate, hconst] using hconv

private lemma trace_stiefel1_hermitian_bounds {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian)
    {v : Matrix (Fin d) (Fin 1) ℝ} (hv : vᵀ * v = 1) :
    orderedEigenvalue hB ⟨d - 1, by omega⟩ ≤ (vᵀ * B * v).trace ∧
      (vᵀ * B * v).trace ≤ orderedEigenvalue hB ⟨0, hd⟩ := by
  obtain ⟨U, hU⟩ := exists_isOrderedEigenbasis hB
  obtain ⟨hUtU, hUUt, hB_eq⟩ := (isOrderedEigenbasis_iff _ _ _).mp hU
  let z : Matrix (Fin d) (Fin 1) ℝ := Uᵀ * v
  have hz_sum : ∑ r : Fin d, z r 0 ^ 2 = 1 := by
    have hz_gram : zᵀ * z = 1 := by
      dsimp only [z]
      calc (Uᵀ * v)ᵀ * (Uᵀ * v) = vᵀ * (U * Uᵀ) * v := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUt, Matrix.mul_one, hv]
    have h00 := congrFun (congrFun hz_gram 0) 0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h00
  have htr_eq : (vᵀ * B * v).trace = ∑ r : Fin d, orderedEigenvalue hB r * z r 0 ^ 2 := by
    conv_lhs => rw [hB_eq]
    have hmul : vᵀ * (U * Matrix.diagonal (orderedEigenvalue hB) * Uᵀ) * v =
        zᵀ * Matrix.diagonal (orderedEigenvalue hB) * z := by
      dsimp only [z]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace, Fin.sum_univ_one]
    have hsum : (∑ x : Fin d, z x 0 * (orderedEigenvalue hB x * z x 0)) =
        ∑ r : Fin d, orderedEigenvalue hB r * z r 0 ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_assoc, sq] using hsum
  rw [htr_eq]
  refine ⟨?_, ?_⟩
  · calc orderedEigenvalue hB ⟨d - 1, by omega⟩
        = ∑ r : Fin d, orderedEigenvalue hB ⟨d - 1, by omega⟩ * z r 0 ^ 2 := by
          rw [← Finset.mul_sum, hz_sum, mul_one]
      _ ≤ ∑ r : Fin d, orderedEigenvalue hB r * z r 0 ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
            (orderedEigenvalue_antitone hB (Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
  · calc ∑ r : Fin d, orderedEigenvalue hB r * z r 0 ^ 2
        ≤ ∑ r : Fin d, orderedEigenvalue hB ⟨0, hd⟩ * z r 0 ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
            (orderedEigenvalue_antitone hB (Fin.mk_le_mk.mpr (Nat.zero_le _))) (sq_nonneg _)
      _ = orderedEigenvalue hB ⟨0, hd⟩ := by rw [← Finset.mul_sum, hz_sum, mul_one]

/-- Jensen / Rayleigh-quotient upper bound `ν(avgMatrix A_comp) ≤ ν_avg`: the spectral spread of
the average symmetric matrix never exceeds the average component spectral spread. -/
theorem spectralSpread_avgMatrix_le {d n : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian) :
    spectralSpread hd (isHermitian_avgMatrix hA_comp) ≤ avgSpectralSpread hd hA_comp := by
  let hA := isHermitian_avgMatrix hA_comp
  obtain ⟨U, hU⟩ := exists_isOrderedEigenbasis hA
  obtain ⟨hUtU, _, hA_eq⟩ := (isOrderedEigenbasis_iff _ _ _).mp hU
  have hcol_unit : ∀ j : Fin d,
      (Matrix.of fun (r : Fin d) (_ : Fin 1) ↦ U r j)ᵀ *
        (Matrix.of fun (r : Fin d) (_ : Fin 1) ↦ U r j) = 1 := fun j ↦ by
    ext a b; fin_cases a; fin_cases b
    have hjj := congrFun (congrFun hUtU j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hjj
  have hcol_eig : ∀ j : Fin d,
      ((Matrix.of fun (r : Fin d) (_ : Fin 1) ↦ U r j)ᵀ * avgMatrix A_comp *
        (Matrix.of fun (r : Fin d) (_ : Fin 1) ↦ U r j)).trace = orderedEigenvalue hA j := by
    intro j
    let v : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun r _ ↦ U r j
    have hUtv : Uᵀ * v = Matrix.of fun r _ ↦ if r = j then (1 : ℝ) else 0 := by
      ext r c; fin_cases c
      have hrj := congrFun (congrFun hUtU r) j
      simpa [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hrj
    conv_lhs => rw [hA_eq]
    have hassoc : vᵀ * (U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ) * v =
        (Uᵀ * v)ᵀ * Matrix.diagonal (orderedEigenvalue hA) * (Uᵀ * v) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [hassoc, hUtv, Matrix.trace, Fin.sum_univ_one]
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  have havg_tr : ∀ v : Matrix (Fin d) (Fin 1) ℝ,
      (vᵀ * avgMatrix A_comp * v).trace =
        ((n : ℝ)⁻¹) * ∑ i : Fin n, (vᵀ * A_comp i * v).trace := fun v ↦ by
    rw [avgMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  let v₀ : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun r _ ↦ U r ⟨0, hd⟩
  let v₁ : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun r _ ↦ U r ⟨d - 1, by omega⟩
  have htop : orderedEigenvalue hA ⟨0, hd⟩ ≤
      ((n : ℝ)⁻¹) * ∑ i : Fin n, orderedEigenvalue (hA_comp i) ⟨0, hd⟩ := by
    rw [← hcol_eig ⟨0, hd⟩, havg_tr v₀]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (trace_stiefel1_hermitian_bounds hd (hA_comp i) (hcol_unit ⟨0, hd⟩)).2) (by positivity)
  have hbot : ((n : ℝ)⁻¹) * ∑ i : Fin n, orderedEigenvalue (hA_comp i) ⟨d - 1, by omega⟩ ≤
      orderedEigenvalue hA ⟨d - 1, by omega⟩ := by
    rw [← hcol_eig ⟨d - 1, by omega⟩, havg_tr v₁]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (trace_stiefel1_hermitian_bounds hd (hA_comp i) (hcol_unit ⟨d - 1, by omega⟩)).1)
      (by positivity)
  rw [spectralSpread_eq_sub_orderedEigenvalue, avgSpectralSpread_def]
  have hdiff : ((n : ℝ)⁻¹) * ∑ i : Fin n, spectralSpread hd (hA_comp i) =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, orderedEigenvalue (hA_comp i) ⟨0, hd⟩ -
        ((n : ℝ)⁻¹) * ∑ i : Fin n, orderedEigenvalue (hA_comp i) ⟨d - 1, by omega⟩ := by
    simp_rw [spectralSpread_eq_sub_orderedEigenvalue, Finset.sum_sub_distrib, mul_sub]
  linarith

/-- Positivity of `avgSpectralSpread` whenever `0 < eigengap`. -/
theorem avgSpectralSpread_pos_of_eigengap_pos {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd (isHermitian_avgMatrix hA_comp)) :
    0 < avgSpectralSpread (by omega : 0 < d) hA_comp :=
  lt_of_lt_of_le (lt_of_lt_of_le hδ (eigengap_le_spectralSpread k hk1 hkd _))
    (spectralSpread_avgMatrix_le (by omega) hA_comp)

end BroadBasinConvergence

end

end Papers.arxiv_2608_04406
