module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.SpectralTools
public import Papers.arxiv_2605_28613.LowRankIntervals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Perturbation Bounds for Low-Rank Plateau Endpoints (`arXiv:2605.28613`, Theorem 5.2)

Formalizes the perturbation bounds on the low-rank effective-rank plateau endpoints `[T_0, T_1]`
under additive symmetric noise `E` (`main.tex` Theorem 5.2, `thm:noise-ib-time`) from Wang and
Chou (2026), *Implicit Regularization in Perturbed Deep Matrix Factorization: Spectral Conditions
and Stability* (`arXiv:2605.28613`), under standard Lean axioms:
- `thm_noise_ib_time_sharp`: stronger `λ_L`-denominator bound for `|T̃_0 - T_0|` (`main.tex`
  eq. (61)–(62), strict `<`).
- `thm_noise_ib_time`: linear-in-`‖E‖` bounds evaluated at `λ_{L+1}` for both `|T̃_1 - T_1|`
  (non-strict at `E = 0` and strict for `E ≠ 0`) and `|T̃_0 - T_0|` (strict `<`) (`main.tex`
  eq. (49)–(50)).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_28613

/-! ### 1. Auxiliary Bounds for `hFun`, Thresholds, and RHS Antitonicity -/

private lemma abs_hFun_sub_le {α lam lamtilde e : ℝ} (hα : 0 < α)
    (hlb : α ^ 2 < lam - e) (hweyl : |max lamtilde 0 - lam| ≤ e) :
    |hFun α (max lamtilde 0) - hFun α lam| ≤ e / (lam - e - α ^ 2) ∧
      (0 < e → |hFun α (max lamtilde 0) - hFun α lam| < e / (lam - e - α ^ 2)) := by
  have he_nn : 0 ≤ e := le_trans (abs_nonneg _) hweyl
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hlam_gt : α ^ 2 + e < lam := by linarith
  have hmu_ge : lam - e ≤ max lamtilde 0 := by linarith [(abs_le.mp hweyl).1]
  have hmu_gt : α ^ 2 < max lamtilde 0 := lt_of_lt_of_le hlb hmu_ge
  let u := max lamtilde 0 / α ^ 2 - 1
  let v := lam / α ^ 2 - 1
  let c := (lam - e - α ^ 2) / α ^ 2
  have hc_pos : 0 < c := div_pos (by linarith) hα2_pos
  have hu_ge_c : c ≤ u := by
    dsimp only [c, u]; rw [sub_div, div_self hα2_pos.ne']; gcongr
  have hv_ge_c : c ≤ v := by
    dsimp only [c, v]; rw [sub_div, div_self hα2_pos.ne']; gcongr; linarith
  let a := min u v
  let b := max u v
  have ha_ge_c : c ≤ a := le_min hu_ge_c hv_ge_c
  have ha_pos : 0 < a := lt_of_lt_of_le hc_pos ha_ge_c
  have hab : a ≤ b := min_le_max
  have hlog_diff : |Real.log u - Real.log v| = Real.log b - Real.log a := by
    dsimp only [a, b]
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc_pos hu_ge_c) huv))]
    · rw [min_eq_right hvu, max_eq_left hvu,
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc_pos hv_ge_c) hvu))]
  have hba_eq : b - a = |u - v| := by
    dsimp only [a, b]
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    · rw [min_eq_right hvu, max_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
  have huv_eq : |u - v| = |max lamtilde 0 - lam| / α ^ 2 := by
    have : u - v = (max lamtilde 0 - lam) / α ^ 2 := by dsimp only [u, v]; ring
    rw [this, abs_div, abs_of_pos hα2_pos]
  have hrhs_eq : (1 / c) * (e / α ^ 2) = e / (lam - e - α ^ 2) := by
    dsimp only [c]; field_simp [hα2_pos.ne', (show lam - e - α ^ 2 ≠ 0 by linarith)]
  rw [hFun_def, hFun_def]
  change (|Real.log u - Real.log v| ≤ e / (lam - e - α ^ 2)) ∧
    (0 < e → |Real.log u - Real.log v| < e / (lam - e - α ^ 2))
  rw [hlog_diff]
  constructor
  · have hslope : Real.log b - Real.log a ≤ (1 / c) * (b - a) := by
      rcases eq_or_lt_of_le hab with heq | hlt
      · simp [heq]
      · have hcont : ContinuousOn Real.log (Set.Icc a b) := fun x hx ↦
          (Real.continuousAt_log (lt_of_lt_of_le ha_pos hx.1).ne').continuousWithinAt
        have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt Real.log x⁻¹ x := fun x hx ↦
          Real.hasDerivAt_log (lt_trans ha_pos hx.1).ne'
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.log (fun x ↦ x⁻¹) hlt hcont hderiv
        have hξ_mul : Real.log b - Real.log a = ξ⁻¹ * (b - a) :=
          (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
        rw [hξ_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
        rw [one_div]; exact inv_anti₀ hc_pos (le_trans ha_ge_c hξ.1.le)
    calc
      Real.log b - Real.log a ≤ (1 / c) * (b - a) := hslope
      _ = (1 / c) * (|max lamtilde 0 - lam| / α ^ 2) := by rw [hba_eq, huv_eq]
      _ ≤ (1 / c) * (e / α ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hweyl hα2_pos.le) (by positivity)
      _ = e / (lam - e - α ^ 2) := hrhs_eq
  · intro he_pos
    rcases eq_or_lt_of_le hab with heq | hlt
    · rw [heq, sub_self]
      exact div_pos he_pos (by linarith)
    · have hcont : ContinuousOn Real.log (Set.Icc a b) := fun x hx ↦
        (Real.continuousAt_log (lt_of_lt_of_le ha_pos hx.1).ne').continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt Real.log x⁻¹ x := fun x hx ↦
        Real.hasDerivAt_log (lt_trans ha_pos hx.1).ne'
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.log (fun x ↦ x⁻¹) hlt hcont hderiv
      have hξ_mul : Real.log b - Real.log a = ξ⁻¹ * (b - a) :=
        (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
      have hξ_gt : c < ξ := lt_of_le_of_lt ha_ge_c hξ.1
      have hinv_lt : ξ⁻¹ < 1 / c := by rw [one_div]; exact inv_strictAnti₀ hc_pos hξ_gt
      have h1 : Real.log b - Real.log a < (1 / c) * (b - a) := by
        rw [hξ_mul]; exact mul_lt_mul_of_pos_right hinv_lt (sub_pos.mpr hlt)
      calc
        Real.log b - Real.log a < (1 / c) * (b - a) := h1
        _ = (1 / c) * (|max lamtilde 0 - lam| / α ^ 2) := by rw [hba_eq, huv_eq]
        _ ≤ (1 / c) * (e / α ^ 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hweyl hα2_pos.le) (by positivity)
        _ = e / (lam - e - α ^ 2) := hrhs_eq

private lemma abs_t1Threshold_sub_le {α η ε' lam lamtilde e : ℝ}
    (hα : 0 < α) (hη₀ : 0 < η)
    (hlb : α ^ 2 < lam - e) (hweyl : |max lamtilde 0 - lam| ≤ e) :
    |t1Threshold (max lamtilde 0) ε' α η - t1Threshold lam ε' α η| ≤
      (e / (2 * η * (lam - e))) *
        (1 / (lam - e - α ^ 2) + |hFun α lam - Real.log (1 / ε' - 1)| / lam) ∧
    (0 < e →
      |t1Threshold (max lamtilde 0) ε' α η - t1Threshold lam ε' α η| <
        (e / (2 * η * (lam - e))) *
          (1 / (lam - e - α ^ 2) + |hFun α lam - Real.log (1 / ε' - 1)| / lam)) := by
  have he_nn : 0 ≤ e := le_trans (abs_nonneg _) hweyl
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hlam_sub_pos : 0 < lam - e := lt_trans hα2_pos hlb
  have hlam_pos : 0 < lam := by linarith
  have hmu_ge : lam - e ≤ max lamtilde 0 := by linarith [(abs_le.mp hweyl).1]
  have hmu_pos : 0 < max lamtilde 0 := lt_of_lt_of_le hlam_sub_pos hmu_ge
  let Cε' := Real.log (1 / ε' - 1)
  have hdecomp :
      t1Threshold (max lamtilde 0) ε' α η - t1Threshold lam ε' α η =
        (hFun α (max lamtilde 0) - hFun α lam) / (2 * η * max lamtilde 0) +
          ((hFun α lam - Cε') / (2 * η)) * (1 / max lamtilde 0 - 1 / lam) := by
    rw [t1Threshold_def, t1Threshold_def, hFun_def, hFun_def]
    dsimp only [Cε']
    field_simp [hη₀.ne', hmu_pos.ne', hlam_pos.ne']; ring
  have hh := abs_hFun_sub_le hα hlb hweyl
  have hI1_le :
      |(hFun α (max lamtilde 0) - hFun α lam) / (2 * η * max lamtilde 0)| ≤
        e / ((2 * η * (lam - e)) * (lam - e - α ^ 2)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * η * max lamtilde 0)]
    calc
      |hFun α (max lamtilde 0) - hFun α lam| / (2 * η * max lamtilde 0)
          ≤ (e / (lam - e - α ^ 2)) / (2 * η * (lam - e)) :=
            div_le_div₀ (by positivity) hh.1 (by positivity) (by nlinarith)
      _ = e / ((2 * η * (lam - e)) * (lam - e - α ^ 2)) := by rw [div_div, mul_comm]
  have hI1_lt : 0 < e →
      |(hFun α (max lamtilde 0) - hFun α lam) / (2 * η * max lamtilde 0)| <
        e / ((2 * η * (lam - e)) * (lam - e - α ^ 2)) := fun he_pos ↦ by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * η * max lamtilde 0)]
    calc
      |hFun α (max lamtilde 0) - hFun α lam| / (2 * η * max lamtilde 0)
          ≤ |hFun α (max lamtilde 0) - hFun α lam| / (2 * η * (lam - e)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
      _ < (e / (lam - e - α ^ 2)) / (2 * η * (lam - e)) :=
            div_lt_div_of_pos_right (hh.2 he_pos) (by positivity)
      _ = e / ((2 * η * (lam - e)) * (lam - e - α ^ 2)) := by rw [div_div, mul_comm]
  have hI2 :
      |((hFun α lam - Cε') / (2 * η)) * (1 / max lamtilde 0 - 1 / lam)| ≤
        |hFun α lam - Cε'| * e / ((2 * η * (lam - e)) * lam) := by
    have hinv_eq :
        1 / max lamtilde 0 - 1 / lam = (lam - max lamtilde 0) / (max lamtilde 0 * lam) := by
      field_simp [hmu_pos.ne', hlam_pos.ne']
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * η), hinv_eq, abs_div,
      abs_sub_comm lam (max lamtilde 0), abs_of_pos (mul_pos hmu_pos hlam_pos)]
    calc
      (|hFun α lam - Cε'| / (2 * η)) * (|max lamtilde 0 - lam| / (max lamtilde 0 * lam))
          ≤ (|hFun α lam - Cε'| / (2 * η)) * (e / ((lam - e) * lam)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ he_nn hweyl (by positivity)
                (mul_le_mul_of_nonneg_right hmu_ge hlam_pos.le))
              (by positivity)
      _ = |hFun α lam - Cε'| * e / ((2 * η * (lam - e)) * lam) := by
            field_simp [hη₀.ne', hlam_sub_pos.ne', hlam_pos.ne']
  have hsum_eq :
      e / ((2 * η * (lam - e)) * (lam - e - α ^ 2)) +
        |hFun α lam - Cε'| * e / ((2 * η * (lam - e)) * lam) =
      (e / (2 * η * (lam - e))) * (1 / (lam - e - α ^ 2) + |hFun α lam - Cε'| / lam) := by
    field_simp [hη₀.ne', hlam_sub_pos.ne', (show lam - e - α ^ 2 ≠ 0 by linarith), hlam_pos.ne']
  have htri : |t1Threshold (max lamtilde 0) ε' α η - t1Threshold lam ε' α η| ≤
      |(hFun α (max lamtilde 0) - hFun α lam) / (2 * η * max lamtilde 0)| +
        |((hFun α lam - Cε') / (2 * η)) * (1 / max lamtilde 0 - 1 / lam)| := by
    rw [hdecomp]; exact abs_add_le _ _
  refine ⟨?_, fun he_pos ↦ ?_⟩
  · linarith [hI1_le, hI2, hsum_eq, htri]
  · linarith [hI1_lt he_pos, hI2, hsum_eq, htri]

private lemma abs_tFun_sub_le {ε α η lam lamtilde e : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α) (hη₀ : 0 < η)
    (hlb : α ^ 2 < lam - e) (hub : (2 / 3 : ℝ) * η * (lam + e) < 1)
    (hweyl : |max lamtilde 0 - lam| ≤ e) :
    |tFun ε α η (max lamtilde 0) - tFun ε α η lam| <
      (e / (2 * η * (lam - e))) *
        (1 / (lam - e - α ^ 2) + |hFun α lam - Real.log 2| / lam) +
      (e / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lam - e) + Real.sqrt lam)) +
      9 * kEps ε * e / (2 * η * lam * (lam - e) * |3 - 2 * η * (lam + e)|) + 1 := by
  have he_nn : 0 ≤ e := le_trans (abs_nonneg _) hweyl
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hlam_sub_pos : 0 < lam - e := lt_trans hα2_pos hlb
  have hlam_pos : 0 < lam := by linarith
  have hmu_ge : lam - e ≤ max lamtilde 0 := by linarith [(abs_le.mp hweyl).1]
  have hmu_le : max lamtilde 0 ≤ lam + e := by linarith [(abs_le.mp hweyl).2]
  have hmu_pos : 0 < max lamtilde 0 := lt_of_lt_of_le hlam_sub_pos hmu_ge
  have hk_pos : 0 < kEps ε := kEps_pos ⟨hε₀, hε₁⟩
  -- Part A: `|aFun α η mu - aFun α η lam|`
  have hIA :
      |aFun α η (max lamtilde 0) - aFun α η lam| ≤
        (e / (2 * η * (lam - e))) *
          (1 / (lam - e - α ^ 2) + |hFun α lam - Real.log 2| / lam) := by
    have hdecomp :
        aFun α η (max lamtilde 0) - aFun α η lam =
          (hFun α (max lamtilde 0) - hFun α lam) / (2 * η * max lamtilde 0) +
            ((hFun α lam - Real.log 2) / (2 * η)) * (1 / max lamtilde 0 - 1 / lam) := by
      rw [aFun_def, aFun_def, hFun_def, hFun_def]
      field_simp [hη₀.ne', hmu_pos.ne', hlam_pos.ne']; ring
    have hI1 :
        |(hFun α (max lamtilde 0) - hFun α lam) / (2 * η * max lamtilde 0)| ≤
          e / ((2 * η * (lam - e)) * (lam - e - α ^ 2)) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * η * max lamtilde 0)]
      calc
        |hFun α (max lamtilde 0) - hFun α lam| / (2 * η * max lamtilde 0)
            ≤ (e / (lam - e - α ^ 2)) / (2 * η * (lam - e)) :=
              div_le_div₀ (by positivity) (abs_hFun_sub_le hα hlb hweyl).1 (by positivity)
                (by nlinarith)
        _ = e / ((2 * η * (lam - e)) * (lam - e - α ^ 2)) := by rw [div_div, mul_comm]
    have hI2 :
        |((hFun α lam - Real.log 2) / (2 * η)) * (1 / max lamtilde 0 - 1 / lam)| ≤
          |hFun α lam - Real.log 2| * e / ((2 * η * (lam - e)) * lam) := by
      have hinv_eq : 1 / max lamtilde 0 - 1 / lam =
          (lam - max lamtilde 0) / (max lamtilde 0 * lam) := by
        field_simp [hmu_pos.ne', hlam_pos.ne']
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * η), hinv_eq, abs_div,
        abs_sub_comm lam (max lamtilde 0), abs_of_pos (mul_pos hmu_pos hlam_pos)]
      calc
        (|hFun α lam - Real.log 2| / (2 * η)) * (|max lamtilde 0 - lam| / (max lamtilde 0 * lam))
            ≤ (|hFun α lam - Real.log 2| / (2 * η)) * (e / ((lam - e) * lam)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ he_nn hweyl (by positivity)
                  (mul_le_mul_of_nonneg_right hmu_ge hlam_pos.le))
                (by positivity)
        _ = |hFun α lam - Real.log 2| * e / ((2 * η * (lam - e)) * lam) := by
              field_simp [hη₀.ne', hlam_sub_pos.ne', hlam_pos.ne']
    rw [hdecomp]
    calc
      |(hFun α (max lamtilde 0) - hFun α lam) / (2 * η * max lamtilde 0) +
          ((hFun α lam - Real.log 2) / (2 * η)) * (1 / max lamtilde 0 - 1 / lam)|
          ≤ |(hFun α (max lamtilde 0) - hFun α lam) / (2 * η * max lamtilde 0)| +
              |((hFun α lam - Real.log 2) / (2 * η)) * (1 / max lamtilde 0 - 1 / lam)| :=
            abs_add_le _ _
      _ ≤ e / ((2 * η * (lam - e)) * (lam - e - α ^ 2)) +
            |hFun α lam - Real.log 2| * e / ((2 * η * (lam - e)) * lam) := add_le_add hI1 hI2
      _ = (e / (2 * η * (lam - e))) *
            (1 / (lam - e - α ^ 2) + |hFun α lam - Real.log 2| / lam) := by
            field_simp [hη₀.ne', hlam_sub_pos.ne', (show lam - e - α ^ 2 ≠ 0 by linarith),
              hlam_pos.ne']
  -- Part B: `|bFun α mu - bFun α lam|` (strict `<` since `x ≤ ⌈x⌉ < x + 1`)
  have hIB :
      |bFun α (max lamtilde 0) - bFun α lam| <
        (e / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lam - e) + Real.sqrt lam)) + 1 := by
    rw [bFun_def, bFun_def]
    set p := Real.sqrt (max lamtilde 0 / 3) * (1 / α)
    set q := Real.sqrt (lam / 3) * (1 / α)
    have hceil : |(⌈p⌉ : ℝ) - (⌈q⌉ : ℝ)| < |p - q| + 1 := by
      have hp1 : p ≤ (⌈p⌉ : ℝ) := Int.le_ceil p
      have hp2 : (⌈p⌉ : ℝ) < p + 1 := Int.ceil_lt_add_one p
      have hq1 : q ≤ (⌈q⌉ : ℝ) := Int.le_ceil q
      have hq2 : (⌈q⌉ : ℝ) < q + 1 := Int.ceil_lt_add_one q
      rw [abs_lt]
      rcases le_total p q with hpq | hqp
      · rw [abs_of_nonpos (sub_nonpos.mpr hpq)]; constructor <;> linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hqp)]; constructor <;> linarith
    have hsqrt_diff :
        |Real.sqrt (max lamtilde 0) - Real.sqrt lam| ≤
          e / (Real.sqrt (lam - e) + Real.sqrt lam) := by
      have hden_pos : 0 < Real.sqrt (max lamtilde 0) + Real.sqrt lam := by positivity
      have hsq_id :
          (Real.sqrt (max lamtilde 0) - Real.sqrt lam) *
            (Real.sqrt (max lamtilde 0) + Real.sqrt lam) = max lamtilde 0 - lam := by
        nlinarith [Real.sq_sqrt hmu_pos.le, Real.sq_sqrt hlam_pos.le]
      have habs_eq :
          |Real.sqrt (max lamtilde 0) - Real.sqrt lam| =
            |max lamtilde 0 - lam| / (Real.sqrt (max lamtilde 0) + Real.sqrt lam) := by
        rw [← hsq_id, abs_mul, abs_of_pos hden_pos, mul_div_cancel_right₀ _ hden_pos.ne']
      rw [habs_eq]
      exact div_le_div₀ he_nn hweyl (by positivity)
        (add_le_add (Real.sqrt_le_sqrt hmu_ge) le_rfl)
    have hpq_eq : |p - q| = |Real.sqrt (max lamtilde 0) - Real.sqrt lam| / (Real.sqrt 3 * α) := by
      have h1 : p - q = (Real.sqrt (max lamtilde 0) - Real.sqrt lam) / (Real.sqrt 3 * α) := by
        dsimp only [p, q]
        rw [Real.sqrt_div hmu_pos.le, Real.sqrt_div hlam_pos.le]
        ring
      rw [h1, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 3 * α)]
    calc
      |(⌈p⌉ : ℝ) - (⌈q⌉ : ℝ)| < |p - q| + 1 := hceil
      _ = |Real.sqrt (max lamtilde 0) - Real.sqrt lam| / (Real.sqrt 3 * α) + 1 := by rw [hpq_eq]
      _ ≤ (e / (Real.sqrt (lam - e) + Real.sqrt lam)) / (Real.sqrt 3 * α) + 1 := by gcongr
      _ = (e / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lam - e) + Real.sqrt lam)) + 1 := by
            rw [div_div, mul_comm (Real.sqrt (lam - e) + Real.sqrt lam) (Real.sqrt 3 * α),
              ← div_div, mul_one_div]
  -- Part C: `|cFun ε η mu - cFun ε η lam|`
  have hIC :
      |cFun ε η (max lamtilde 0) - cFun ε η lam| ≤
        9 * kEps ε * e / (2 * η * lam * (lam - e) * |3 - 2 * η * (lam + e)|) := by
    rw [cFun_def, cFun_def]
    let x := (2 / 3 : ℝ) * η * lam
    let y := (2 / 3 : ℝ) * η * max lamtilde 0
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hy_pos : 0 < y := by dsimp only [y]; positivity
    have hx_lt1 : x < 1 := by dsimp only [x]; nlinarith
    have hy_lt1 : y < 1 := by dsimp only [y]; nlinarith
    have h1x_pos : 0 < 1 - x := by linarith
    have h1y_pos : 0 < 1 - y := by linarith
    have hlogx_neg : Real.log (1 - x) < 0 := Real.log_neg h1x_pos (by linarith)
    have hlogy_neg : Real.log (1 - y) < 0 := Real.log_neg h1y_pos (by linarith)
    have habs_logx : x ≤ |Real.log (1 - x)| := by
      rw [abs_of_neg hlogx_neg]; linarith [Real.log_le_sub_one_of_pos h1x_pos]
    have habs_logy : y ≤ |Real.log (1 - y)| := by
      rw [abs_of_neg hlogy_neg]; linarith [Real.log_le_sub_one_of_pos h1y_pos]
    have hdiff_log : |Real.log (1 - y) - Real.log (1 - x)| ≤
        (3 / (3 - 2 * η * (lam + e))) * ((2 / 3 : ℝ) * η * e) := by
      let c0 := 1 - (2 / 3 : ℝ) * η * (lam + e)
      have hc0_pos : 0 < c0 := by dsimp only [c0]; linarith
      have hc0_le_1x : c0 ≤ 1 - x := by dsimp only [c0, x]; nlinarith
      have hc0_le_1y : c0 ≤ 1 - y := by dsimp only [c0, y]; nlinarith
      let a0 := min (1 - y) (1 - x)
      let b0 := max (1 - y) (1 - x)
      have ha0_ge : c0 ≤ a0 := le_min hc0_le_1y hc0_le_1x
      have ha0_pos : 0 < a0 := lt_of_lt_of_le hc0_pos ha0_ge
      have hab0 : a0 ≤ b0 := min_le_max
      have hld : |Real.log (1 - y) - Real.log (1 - x)| = Real.log b0 - Real.log a0 := by
        dsimp only [a0, b0]
        rcases le_total (1 - y) (1 - x) with h | h
        · rw [min_eq_left h, max_eq_right h, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc0_pos hc0_le_1y) h))]
        · rw [min_eq_right h, max_eq_left h,
            abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc0_pos hc0_le_1x) h))]
      have hba0 : b0 - a0 = |(1 - y) - (1 - x)| := by
        dsimp only [a0, b0]
        rcases le_total (1 - y) (1 - x) with h | h
        · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
        · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      have hsl : Real.log b0 - Real.log a0 ≤ (1 / c0) * (b0 - a0) := by
        rcases eq_or_lt_of_le hab0 with heq | hlt
        · simp [heq]
        · have hcont : ContinuousOn Real.log (Set.Icc a0 b0) := fun z hz ↦
            (Real.continuousAt_log (lt_of_lt_of_le ha0_pos hz.1).ne').continuousWithinAt
          have hderiv : ∀ z ∈ Set.Ioo a0 b0, HasDerivAt Real.log z⁻¹ z := fun z hz ↦
            Real.hasDerivAt_log (lt_trans ha0_pos hz.1).ne'
          obtain ⟨ξ, hξ, hξ_eq⟩ :=
            exists_hasDerivAt_eq_slope Real.log (fun z ↦ z⁻¹) hlt hcont hderiv
          have hξ_mul : Real.log b0 - Real.log a0 = ξ⁻¹ * (b0 - a0) :=
            (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
          rw [hξ_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab0)
          rw [one_div]; exact inv_anti₀ hc0_pos (le_trans ha0_ge hξ.1.le)
      have hyx_eq : |(1 - y) - (1 - x)| = (2 / 3 : ℝ) * η * |max lamtilde 0 - lam| := by
        have : (1 - y) - (1 - x) = -((2 / 3 : ℝ) * η * (max lamtilde 0 - lam)) := by
          dsimp only [x, y]; ring
        rw [this, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (2 / 3 : ℝ) * η)]
      rw [hld]
      calc
        Real.log b0 - Real.log a0 ≤ (1 / c0) * (b0 - a0) := hsl
        _ = (1 / c0) * ((2 / 3 : ℝ) * η * |max lamtilde 0 - lam|) := by rw [hba0, hyx_eq]
        _ ≤ (1 / c0) * ((2 / 3 : ℝ) * η * e) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hweyl (by positivity)) (by positivity)
        _ = (3 / (3 - 2 * η * (lam + e))) * ((2 / 3 : ℝ) * η * e) := by
              dsimp only [c0]
              field_simp [hc0_pos.ne', (show 3 - 2 * η * (lam + e) ≠ 0 by linarith)]
    have hid_c :
        kEps ε / |Real.log (1 - y)| - kEps ε / |Real.log (1 - x)| =
          kEps ε * (|Real.log (1 - x)| - |Real.log (1 - y)|) /
            (|Real.log (1 - y)| * |Real.log (1 - x)|) := by
      have hnx : |Real.log (1 - x)| ≠ 0 := (lt_of_lt_of_le hx_pos habs_logx).ne'
      have hny : |Real.log (1 - y)| ≠ 0 := (lt_of_lt_of_le hy_pos habs_logy).ne'
      field_simp [hnx, hny]
    rw [hid_c, abs_div, abs_mul, abs_of_pos hk_pos, abs_mul,
      abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)]
    have habs_sub_le : |(|Real.log (1 - x)| - |Real.log (1 - y)|)| ≤
        |Real.log (1 - y) - Real.log (1 - x)| := by
      rw [abs_sub_comm]; exact abs_abs_sub_abs_le _ _
    have hden_ge : ((2 / 3 : ℝ) * η * (lam - e)) * ((2 / 3 : ℝ) * η * lam) ≤
        |Real.log (1 - y)| * |Real.log (1 - x)| :=
      mul_le_mul (le_trans (by dsimp only [y]; nlinarith) habs_logy) habs_logx
        hx_pos.le (lt_of_lt_of_le hy_pos habs_logy).le
    have h3pos : 0 < 3 - 2 * η * (lam + e) := by linarith
    calc
      kEps ε * |(|Real.log (1 - x)| - |Real.log (1 - y)|)| /
          (|Real.log (1 - y)| * |Real.log (1 - x)|)
          ≤ (kEps ε * ((3 / (3 - 2 * η * (lam + e))) * ((2 / 3 : ℝ) * η * e))) /
              (((2 / 3 : ℝ) * η * (lam - e)) * ((2 / 3 : ℝ) * η * lam)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (le_trans habs_sub_le hdiff_log) hk_pos.le)
              (by positivity) hden_ge
      _ = 9 * kEps ε * e / (2 * η * lam * (lam - e) * |3 - 2 * η * (lam + e)|) := by
            rw [abs_of_pos h3pos]
            field_simp [hη₀.ne', hlam_pos.ne', hlam_sub_pos.ne', h3pos.ne']
            ring
  -- Combine A, B, C via `tFun = aFun + bFun + cFun`
  rw [tFun_eq_add hε₀ hmu_pos, tFun_eq_add hε₀ hlam_pos]
  have hsplit :
      (aFun α η (max lamtilde 0) + bFun α (max lamtilde 0) + cFun ε η (max lamtilde 0)) -
        (aFun α η lam + bFun α lam + cFun ε η lam) =
      (aFun α η (max lamtilde 0) - aFun α η lam) +
        (bFun α (max lamtilde 0) - bFun α lam) +
        (cFun ε η (max lamtilde 0) - cFun ε η lam) := by ring
  rw [hsplit]
  have htri1 := abs_add_le
    ((aFun α η (max lamtilde 0) - aFun α η lam) + (bFun α (max lamtilde 0) - bFun α lam))
    (cFun ε η (max lamtilde 0) - cFun ε η lam)
  have htri2 := abs_add_le
    (aFun α η (max lamtilde 0) - aFun α η lam)
    (bFun α (max lamtilde 0) - bFun α lam)
  linarith

private lemma rhs0_antitone {ε ε' α η lamNext lamL e : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 3))
    (hα : 0 < α) (hη : 0 < η) (he : 0 ≤ e)
    (hlam : lamNext ≤ lamL) (hα_upper : α ^ 2 < ε' * lamNext)
    (hE_lb : α ^ 2 < lamNext - e) (h4η_lamL : 4 * η * lamL < 1) :
    (e / (2 * η * (lamL - e))) *
        (1 / (lamL - e - α ^ 2) + |hFun α lamL - Real.log 2| / lamL) +
      (e / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lamL - e) + Real.sqrt lamL)) +
      9 * kEps ε * e / (2 * η * lamL * (lamL - e) * |3 - 2 * η * (lamL + e)|) + 1 ≤
    (e / (2 * η * (lamNext - e))) *
        (1 / (lamNext - e - α ^ 2) + |hFun α lamNext - Real.log 2| / lamNext) +
      (e / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lamNext - e) + Real.sqrt lamNext)) +
      9 * kEps ε * e /
        (2 * η * lamNext * (lamNext - e) * |3 - 2 * η * (lamNext + e)|) + 1 := by
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hlamNext_sub_pos : 0 < lamNext - e := lt_trans hα2_pos hE_lb
  have hlamNext_pos : 0 < lamNext := by linarith
  have hlamL_sub_pos : 0 < lamL - e := by linarith
  have hlamL_pos : 0 < lamL := by linarith
  have h3α2_lt : 3 * α ^ 2 < lamNext := by nlinarith [hε'.2]
  have hlog_abs : ∀ x : ℝ, lamNext ≤ x →
      |hFun α x - Real.log 2| = Real.log (x / α ^ 2 - 1) - Real.log 2 := fun x hx ↦ by
    have hgt2 : 2 < x / α ^ 2 - 1 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hα2_pos]; linarith
    rw [hFun_def]
    exact abs_of_pos (sub_pos.mpr (Real.log_lt_log zero_lt_two hgt2))
  let f : ℝ → ℝ := fun x ↦ 1 / (x - e - α ^ 2) + (Real.log (x / α ^ 2 - 1) - Real.log 2) / x
  have hf_deriv : ∀ x ∈ Set.Icc lamNext lamL,
      HasDerivAt f
        (-1 / (x - e - α ^ 2) ^ 2 +
          (1 / (x * (x - α ^ 2)) - (Real.log (x / α ^ 2 - 1) - Real.log 2) / x ^ 2)) x := by
    intro x hx
    have hx_sub_pos : 0 < x - e - α ^ 2 := by linarith [hx.1]
    have hxα_pos : 0 < x - α ^ 2 := by linarith
    have hx_pos : 0 < x := by linarith
    have hx_gt2 : 2 < x / α ^ 2 - 1 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hα2_pos]; linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 / (y - e - α ^ 2)) (-1 / (x - e - α ^ 2) ^ 2) x := by
      have hinv := (((hasDerivAt_id x).sub_const e).sub_const (α ^ 2)).inv hx_sub_pos.ne'
      convert hinv using 1
      · ext y; simp only [one_div]; rfl
      · simp only [id, neg_div]
    have h2 : HasDerivAt (fun y : ℝ ↦ (Real.log (y / α ^ 2 - 1) - Real.log 2) / y)
        (1 / (x * (x - α ^ 2)) - (Real.log (x / α ^ 2 - 1) - Real.log 2) / x ^ 2) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y / α ^ 2 - 1) (1 / α ^ 2) x := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const (α ^ 2)).sub_const 1
      have hlog := (hlin.log (by linarith : x / α ^ 2 - 1 ≠ 0)).sub_const (Real.log 2)
      have hdiv := hlog.div (hasDerivAt_id x) hx_pos.ne'
      have hval :
          (1 / α ^ 2 / (x / α ^ 2 - 1) * x - (Real.log (x / α ^ 2 - 1) - Real.log 2) * 1) /
              x ^ 2 =
            1 / (x * (x - α ^ 2)) - (Real.log (x / α ^ 2 - 1) - Real.log 2) / x ^ 2 := by
        have hxdiv : x / α ^ 2 - 1 ≠ 0 := by linarith
        field_simp [hα2_pos.ne', hx_pos.ne', hxα_pos.ne', hxdiv]
      convert hdiv using 1
      · ext y; rfl
      · dsimp only [id]; exact hval.symm
    exact h1.add h2
  have hf_anti : AntitoneOn f (Set.Icc lamNext lamL) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc lamNext lamL)
    · exact fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      have hx_sub_pos : 0 < x - e - α ^ 2 := by linarith [hx'.1]
      have hxα_pos : 0 < x - α ^ 2 := by linarith
      have hx_pos : 0 < x := by linarith
      have hx_gt2 : 2 < x / α ^ 2 - 1 := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hα2_pos]; linarith [hx'.1]
      have hlog_pos : 0 < Real.log (x / α ^ 2 - 1) - Real.log 2 :=
        sub_pos.mpr (Real.log_lt_log zero_lt_two hx_gt2)
      have hsq_lt : (x - e - α ^ 2) ^ 2 < x * (x - α ^ 2) := by
        have h1 : (x - e - α ^ 2) ^ 2 ≤ (x - α ^ 2) ^ 2 :=
          pow_le_pow_left₀ hx_sub_pos.le (by linarith) 2
        have h2 : (x - α ^ 2) ^ 2 < x * (x - α ^ 2) := by
          rw [sq]
          exact mul_lt_mul_of_pos_right (by linarith) hxα_pos
        linarith
      have hinv_lt : 1 / (x * (x - α ^ 2)) < 1 / (x - e - α ^ 2) ^ 2 :=
        one_div_lt_one_div_of_lt (sq_pos_of_pos hx_sub_pos) hsq_lt
      have hterm2_nn : 0 ≤ (Real.log (x / α ^ 2 - 1) - Real.log 2) / x ^ 2 := by positivity
      have hneg_eq : -1 / (x - e - α ^ 2) ^ 2 = -(1 / (x - e - α ^ 2) ^ 2) := by ring
      linarith
  have hf_le : f lamL ≤ f lamNext := hf_anti ⟨le_rfl, hlam⟩ ⟨hlam, le_rfl⟩ hlam
  have hfL_nn : 0 ≤ f lamL := by
    have hgt2 : 2 < lamL / α ^ 2 - 1 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hα2_pos]; linarith
    have hlog_nn : 0 ≤ Real.log (lamL / α ^ 2 - 1) - Real.log 2 :=
      sub_nonneg.mpr (Real.log_lt_log zero_lt_two hgt2).le
    have hlamL_eα : 0 < lamL - e - α ^ 2 := by linarith
    exact add_nonneg (div_nonneg zero_le_one hlamL_eα.le) (div_nonneg hlog_nn hlamL_pos.le)
  have hterm1 :
      (e / (2 * η * (lamL - e))) *
          (1 / (lamL - e - α ^ 2) + |hFun α lamL - Real.log 2| / lamL) ≤
        (e / (2 * η * (lamNext - e))) *
          (1 / (lamNext - e - α ^ 2) + |hFun α lamNext - Real.log 2| / lamNext) := by
    rw [hlog_abs lamL hlam, hlog_abs lamNext le_rfl]
    change (e / (2 * η * (lamL - e))) * f lamL ≤ (e / (2 * η * (lamNext - e))) * f lamNext
    have hpre : e / (2 * η * (lamL - e)) ≤ e / (2 * η * (lamNext - e)) :=
      div_le_div_of_nonneg_left he (by positivity) (by nlinarith)
    exact mul_le_mul hpre hf_le hfL_nn (by positivity)
  have hterm2 :
      (e / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lamL - e) + Real.sqrt lamL)) ≤
        (e / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lamNext - e) + Real.sqrt lamNext)) := by
    have hsq_sum_pos : 0 < Real.sqrt (lamNext - e) + Real.sqrt lamNext := by
      linarith [Real.sqrt_pos.mpr hlamNext_sub_pos, Real.sqrt_pos.mpr hlamNext_pos]
    have hsq_le : Real.sqrt (lamNext - e) + Real.sqrt lamNext ≤
        Real.sqrt (lamL - e) + Real.sqrt lamL :=
      add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hlam)
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hsq_sum_pos hsq_le) (by positivity)
  have hterm3 :
      9 * kEps ε * e / (2 * η * lamL * (lamL - e) * |3 - 2 * η * (lamL + e)|) ≤
        9 * kEps ε * e / (2 * η * lamNext * (lamNext - e) * |3 - 2 * η * (lamNext + e)|) := by
    let u₁ := 2 * η * lamNext
    let u₂ := 2 * η * lamL
    let v := 2 * η * e
    have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
    have hu₁_gt_v : v < u₁ := by dsimp only [u₁, v]; nlinarith
    have hu₁_le_u₂ : u₁ ≤ u₂ := by dsimp only [u₁, u₂]; nlinarith
    have hu₂_lt_half : u₂ < 1 / 2 := by dsimp only [u₂]; linarith
    have h3L_pos : 0 < 3 - 2 * η * (lamL + e) := by
      dsimp only [u₂, v] at hu₂_lt_half hv_nn; linarith
    have h3N_pos : 0 < 3 - 2 * η * (lamNext + e) := by
      dsimp only [u₁, v] at hu₁_le_u₂ hu₂_lt_half hv_nn; linarith
    rw [abs_of_pos h3L_pos, abs_of_pos h3N_pos]
    have hden_diff :
        2 * η * lamL * (lamL - e) * (3 - 2 * η * (lamL + e)) -
          2 * η * lamNext * (lamNext - e) * (3 - 2 * η * (lamNext + e)) =
        (u₂ * (u₂ - v) * (3 - u₂ - v) - u₁ * (u₁ - v) * (3 - u₁ - v)) / (2 * η) := by
      dsimp only [u₁, u₂, v]
      field_simp [hη.ne']; ring
    have hpoly_eq :
        u₂ * (u₂ - v) * (3 - u₂ - v) - u₁ * (u₁ - v) * (3 - u₁ - v) =
          (u₂ - u₁) * ((3 * u₂ - u₂ ^ 2 - u₂ * u₁ - u₁ ^ 2) + 3 * (u₁ - v) + v ^ 2) := by ring
    have hpoly_nn : 0 ≤ u₂ * (u₂ - v) * (3 - u₂ - v) - u₁ * (u₁ - v) * (3 - u₁ - v) := by
      rw [hpoly_eq]
      have hu₁_nn : 0 ≤ u₁ := by linarith
      have hu₁u₂ : u₂ * u₁ ≤ u₂ ^ 2 := by nlinarith
      have hu₁_sq : u₁ ^ 2 ≤ u₂ ^ 2 := by nlinarith
      have h3u : 0 ≤ 3 * u₂ - u₂ ^ 2 - u₂ * u₁ - u₁ ^ 2 := by nlinarith
      exact mul_nonneg (sub_nonneg.mpr hu₁_le_u₂) (by linarith [sq_nonneg v])
    have hden_le :
        2 * η * lamNext * (lamNext - e) * (3 - 2 * η * (lamNext + e)) ≤
          2 * η * lamL * (lamL - e) * (3 - 2 * η * (lamL + e)) := by
      linarith [div_nonneg hpoly_nn (by positivity : 0 ≤ 2 * η)]
    have hk_pos := kEps_pos hε
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  linarith

/-! ### 2. Perturbation Bounds for Low-Rank Plateau Endpoints (`thm:noise-ib-time`) -/

/-- Stronger `λ_L`-denominator perturbation bound for `|T̃_0 - T_0|` (`main.tex` eq. (61)–(62)
evaluated directly at `λ_L`, strict `<`). -/
theorem thm_noise_ib_time_sharp {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    {ε ε' α η : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 3))
    (hα : 0 < α) (hη : 0 < η)
    (hlam0 : 1 ≤ sortedEig hWhat ⟨0, by omega⟩)
    (hlamL_lb : 2 * (Real.exp 1 + 1) * α ^ 2 ≤ sortedEig hWhat ⟨L - 1, by omega⟩)
    (hα_upper : α ^ 2 < ε' * sortedEig hWhat ⟨L, hLn⟩)
    (hη_upper : η < 1 / (4 * max 1 (sortedEig hWhat ⟨0, by omega⟩)))
    (hgap : ∀ l : Fin (L - 1),
      (1 / kappaBound ε η (sortedEig hWhat ⟨l.1 + 1, by omega⟩)
          (sortedEig hWhat ⟨l.1, by omega⟩)) *
        (bFun α (sortedEig hWhat ⟨l.1, by omega⟩) -
          bFun α (sortedEig hWhat ⟨l.1 + 1, by omega⟩)) ≤
          sortedEig hWhat ⟨l.1, by omega⟩ - sortedEig hWhat ⟨l.1 + 1, by omega⟩)
    (hmu0 : 1 ≤ max (sortedEig hWtilde ⟨0, by omega⟩) 0)
    (hmuL_lb : 2 * (Real.exp 1 + 1) * α ^ 2 ≤ max (sortedEig hWtilde ⟨L - 1, by omega⟩) 0)
    (hα_upper_tilde : α ^ 2 < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (hη_upper_tilde : η < 1 / (4 * max 1 (max (sortedEig hWtilde ⟨0, by omega⟩) 0)))
    (hgap_tilde : ∀ l : Fin (L - 1),
      (1 / kappaBound ε η (max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0)
          (max (sortedEig hWtilde ⟨l.1, by omega⟩) 0)) *
        (bFun α (max (sortedEig hWtilde ⟨l.1, by omega⟩) 0) -
          bFun α (max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0)) ≤
          max (sortedEig hWtilde ⟨l.1, by omega⟩) 0 -
            max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0)
    (hE_lb : α ^ 2 < sortedEig hWhat ⟨L, hLn⟩ - Matrix.spectralNorm E) :
    let En := Matrix.spectralNorm E
    let lamL := sortedEig hWhat ⟨L - 1, by omega⟩
    let T0 := t0Threshold (by omega : 0 < L)
      (fun j : Fin L ↦ sortedEig hWhat (Fin.castLE (by omega) j)) ε α η
    let T0tilde := t0Threshold (by omega : 0 < L)
      (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η
    |T0tilde - T0| <
      (En / (2 * η * (lamL - En))) *
        (1 / (lamL - En - α ^ 2) + |hFun α lamL - Real.log 2| / lamL) +
      (En / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lamL - En) + Real.sqrt lamL)) +
      9 * kEps ε * En / (2 * η * lamL * (lamL - En) * |3 - 2 * η * (lamL + En)|) + 1 := by
  intro En lamL T0 T0tilde
  have hanti : Antitone (sortedEig hWhat) := sortedEig_antitone hWhat
  have hWtilde_anti : Antitone (sortedEig hWtilde) := sortedEig_antitone hWtilde
  have hweylL : |max (sortedEig hWtilde ⟨L - 1, by omega⟩) 0 - lamL| ≤ En := by
    have hw := weyl_posPart_eigenvalue_bound hWhat hE hWtilde ⟨L - 1, by omega⟩
    rwa [max_eq_left (hnonneg ⟨L - 1, by omega⟩)] at hw
  have hlamNext_le_lamL : sortedEig hWhat ⟨L, hLn⟩ ≤ lamL :=
    hanti (Fin.le_def.mpr (Nat.sub_le L 1))
  have hE_lb_L : α ^ 2 < lamL - En := lt_of_lt_of_le hE_lb (by linarith)
  have hlamL_le_max : lamL ≤ max 1 (sortedEig hWhat ⟨0, by omega⟩) :=
    le_trans (hanti (Fin.le_def.mpr (Nat.zero_le _))) (le_max_right _ _)
  have h4η_max : 4 * η * max 1 (sortedEig hWhat ⟨0, by omega⟩) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * max 1 (sortedEig hWhat ⟨0, by omega⟩))).mp
      hη_upper
    linarith
  have hub_L : (2 / 3 : ℝ) * η * (lamL + En) < 1 := by
    have hEn_le : En ≤ sortedEig hWhat ⟨L, hLn⟩ - α ^ 2 := by linarith
    have : lamL + En ≤ 2 * lamL := by linarith [sq_pos_of_pos hα]
    nlinarith
  have hT0_eq : T0 = tFun ε α η lamL :=
    lemma_suff_decay_gap (by omega : 0 < L)
      (fun j : Fin (L + 1) ↦ sortedEig hWhat (Fin.castLE (by omega) j))
      hε hε' hα hη (fun a b hab ↦ hanti hab) hlam0 hlamL_lb hα_upper hη_upper hgap
  have hT0tilde_eq : T0tilde = tFun ε α η (max (sortedEig hWtilde ⟨L - 1, by omega⟩) 0) :=
    lemma_suff_decay_gap (by omega : 0 < L)
      (fun j : Fin (L + 1) ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0)
      hε hε' hα hη (fun a b hab ↦ max_le_max_right 0 (hWtilde_anti hab))
      hmu0 hmuL_lb hα_upper_tilde hη_upper_tilde hgap_tilde
  rw [hT0tilde_eq, hT0_eq]
  exact abs_tFun_sub_le hε.1 hε.2 hα hη hE_lb_L hub_L hweylL

/-- **Perturbation bounds on the low-rank plateau endpoints** (`main.tex` Theorem 5.2,
`thm:noise-ib-time`, `N = 2`): under the spectral-gap conditions of Theorem 3.6
(`thm:spectral-time`) for both `What` and `W̃^+`, with `α^2 < λ_{L+1} - ‖E‖`, both
`|T̃_1 - T_1|` (non-strict at `E = 0` and strict whenever `E ≠ 0`) and `|T̃_0 - T_0|` (strict `<`)
satisfy the explicit linear-in-`‖E‖` bounds evaluated at `λ_{L+1}` from `main.tex` eq. (49)–(50). -/
theorem thm_noise_ib_time {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    {ε ε' α η : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 3))
    (hα : 0 < α) (hη : 0 < η)
    (hlam0 : 1 ≤ sortedEig hWhat ⟨0, by omega⟩)
    (hlamL_lb : 2 * (Real.exp 1 + 1) * α ^ 2 ≤ sortedEig hWhat ⟨L - 1, by omega⟩)
    (hα_upper : α ^ 2 < ε' * sortedEig hWhat ⟨L, hLn⟩)
    (hη_upper : η < 1 / (4 * max 1 (sortedEig hWhat ⟨0, by omega⟩)))
    (hgap : ∀ l : Fin (L - 1),
      (1 / kappaBound ε η (sortedEig hWhat ⟨l.1 + 1, by omega⟩)
          (sortedEig hWhat ⟨l.1, by omega⟩)) *
        (bFun α (sortedEig hWhat ⟨l.1, by omega⟩) -
          bFun α (sortedEig hWhat ⟨l.1 + 1, by omega⟩)) ≤
          sortedEig hWhat ⟨l.1, by omega⟩ - sortedEig hWhat ⟨l.1 + 1, by omega⟩)
    (hmu0 : 1 ≤ max (sortedEig hWtilde ⟨0, by omega⟩) 0)
    (hmuL_lb : 2 * (Real.exp 1 + 1) * α ^ 2 ≤ max (sortedEig hWtilde ⟨L - 1, by omega⟩) 0)
    (hα_upper_tilde : α ^ 2 < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (hη_upper_tilde : η < 1 / (4 * max 1 (max (sortedEig hWtilde ⟨0, by omega⟩) 0)))
    (hgap_tilde : ∀ l : Fin (L - 1),
      (1 / kappaBound ε η (max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0)
          (max (sortedEig hWtilde ⟨l.1, by omega⟩) 0)) *
        (bFun α (max (sortedEig hWtilde ⟨l.1, by omega⟩) 0) -
          bFun α (max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0)) ≤
          max (sortedEig hWtilde ⟨l.1, by omega⟩) 0 -
            max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0)
    (hE_lb : α ^ 2 < sortedEig hWhat ⟨L, hLn⟩ - Matrix.spectralNorm E) :
    let En := Matrix.spectralNorm E
    let lamNext := sortedEig hWhat ⟨L, hLn⟩
    let muNext := max (sortedEig hWtilde ⟨L, hLn⟩) 0
    let T0 := t0Threshold (by omega : 0 < L)
      (fun j : Fin L ↦ sortedEig hWhat (Fin.castLE (by omega) j)) ε α η
    let T1 := t1Threshold lamNext ε' α η
    let T0tilde := t0Threshold (by omega : 0 < L)
      (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η
    let T1tilde := t1Threshold muNext ε' α η
    (|T1tilde - T1| ≤
      (En / (2 * η * (lamNext - En))) *
        (1 / (lamNext - En - α ^ 2) + |hFun α lamNext - Real.log (1 / ε' - 1)| / lamNext)) ∧
    (E ≠ 0 →
      |T1tilde - T1| <
        (En / (2 * η * (lamNext - En))) *
          (1 / (lamNext - En - α ^ 2) + |hFun α lamNext - Real.log (1 / ε' - 1)| / lamNext)) ∧
    (|T0tilde - T0| <
      (En / (2 * η * (lamNext - En))) *
        (1 / (lamNext - En - α ^ 2) + |hFun α lamNext - Real.log 2| / lamNext) +
      (En / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lamNext - En) + Real.sqrt lamNext)) +
      9 * kEps ε * En /
        (2 * η * lamNext * (lamNext - En) * |3 - 2 * η * (lamNext + En)|) + 1) := by
  intro En lamNext muNext T0 T1 T0tilde T1tilde
  have hanti : Antitone (sortedEig hWhat) := sortedEig_antitone hWhat
  have hweylNext : |muNext - lamNext| ≤ En := by
    have hw := weyl_posPart_eigenvalue_bound hWhat hE hWtilde ⟨L, hLn⟩
    rwa [max_eq_left (hnonneg ⟨L, hLn⟩)] at hw
  have hT1 := abs_t1Threshold_sub_le (ε' := ε') hα hη hE_lb hweylNext
  have hsharp := thm_noise_ib_time_sharp hL1 hLn hWhat hE hWtilde hnonneg hε hε' hα hη
    hlam0 hlamL_lb hα_upper hη_upper hgap hmu0 hmuL_lb hα_upper_tilde hη_upper_tilde hgap_tilde
    hE_lb
  have hlamNext_le_lamL : lamNext ≤ sortedEig hWhat ⟨L - 1, by omega⟩ :=
    hanti (Fin.le_def.mpr (Nat.sub_le L 1))
  have hlamL_le_max : sortedEig hWhat ⟨L - 1, by omega⟩ ≤ max 1 (sortedEig hWhat ⟨0, by omega⟩) :=
    le_trans (hanti (Fin.le_def.mpr (Nat.zero_le _))) (le_max_right _ _)
  have h4η_max : 4 * η * max 1 (sortedEig hWhat ⟨0, by omega⟩) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * max 1 (sortedEig hWhat ⟨0, by omega⟩))).mp
      hη_upper
    linarith
  have h4η_lamL : 4 * η * sortedEig hWhat ⟨L - 1, by omega⟩ < 1 := by nlinarith
  have hmono := rhs0_antitone hε hε' hα hη (Matrix.spectralNorm_nonneg E)
    hlamNext_le_lamL hα_upper hE_lb h4η_lamL
  refine ⟨hT1.1, fun hE_ne ↦ hT1.2 ?_, lt_of_lt_of_le hsharp hmono⟩
  exact lt_of_le_of_ne (Matrix.spectralNorm_nonneg E)
    (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff E).mp hE_ne))

end Papers.arxiv_2605_28613
