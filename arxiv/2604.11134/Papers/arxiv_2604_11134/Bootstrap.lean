module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11134.BootstrapTracking
public import Papers.arxiv_2604_11134.BootstrapVariance
public import Papers.arxiv_2604_11134.LimitCycle
public import Papers.arxiv_2604_11134.Lyapunov

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bootstrap Induction Along the Limit Cycle (Theorem 3.3)

Variance contraction over one period $[t_0, t_0 + T_\alpha]$ (Step 4), full inductive stability
theorem (`\label{t.bootstrap}`, `(3.7)–(3.14)`), and global-in-time bootstrap consequences along
the deterministic limit cycle $\mathscr{C}_\alpha$ in Section 3 of Jean-Christophe Mourrat and
Loucas Pillaud-Vivien, *Oscillating solutions to the mean-field Langevin descent-ascent flow*
(`arXiv:2604.11134`, `wasserstein_gda.tex`).

## Main declarations

- `bootstrap_induction`: Theorem 3.3 (`\label{t.bootstrap}`), proving the one-period inductive
  bootstrap invariant `(3.7)–(3.9)` and trajectory tracking along $\mathscr{C}_\alpha$.
- `bootstrap_all_times`: iterated all-time centered variance, limit-cycle proximity, and
  arbitrary-window periodic limit-cycle tracking from initial conditions at $t = 0$.

## Source correspondence

- Theorem 3.3 (`\label{t.bootstrap}`, Step 4 and equations `(3.7)–(3.14)`) in Section 3 of
  `wasserstein_gda.tex`.

-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_11134

public section

/-! ### Moment Lipschitz bound and Step 4 single-component variance contraction -/

private lemma abs_sub_le_of_hasDerivWithinAt_bound {f : ℝ → ℝ} {f' : ℝ≥0 → ℝ}
    {t₀ s T K : ℝ} (ht₀ : 0 ≤ t₀) (hK : 0 ≤ K) (hs : s ∈ Set.Icc t₀ (t₀ + T))
    (hf_cont : Continuous f)
    (hderiv : ∀ u : ℝ≥0, HasDerivWithinAt f (f' u) (Set.Ici 0) u)
    (hbound : ∀ u ∈ Set.Icc t₀ (t₀ + T), |f' u.toNNReal| ≤ K) :
    |f s - f t₀| ≤ K * T := by
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ s)
    (hf_cont.sub (continuous_const.mul continuous_id)).continuousOn
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      have hu0 : 0 ≤ u := ht₀.trans hu.1.le
      have hdu := hderiv u.toNNReal
      rw [Real.coe_toNNReal u hu0] at hdu
      have hlin : HasDerivWithinAt (fun x : ℝ ↦ K * x) K (Set.Ici 0) u :=
        HasDerivAt.hasDerivWithinAt (((hasDerivAt_id u).const_mul K).congr_deriv (mul_one K))
      exact (hdu.sub hlin).mono fun x hx ↦ ht₀.trans (interior_subset hx).1)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      have hb := (abs_le.mp (hbound u ⟨hu.1.le, hu.2.le.trans hs.2⟩)).2
      linarith)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ s)
    (hf_cont.add (continuous_const.mul continuous_id)).continuousOn
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      have hu0 : 0 ≤ u := ht₀.trans hu.1.le
      have hdu := hderiv u.toNNReal
      rw [Real.coe_toNNReal u hu0] at hdu
      have hlin : HasDerivWithinAt (fun x : ℝ ↦ K * x) K (Set.Ici 0) u :=
        HasDerivAt.hasDerivWithinAt (((hasDerivAt_id u).const_mul K).congr_deriv (mul_one K))
      exact (hdu.add hlin).mono fun x hx ↦ ht₀.trans (interior_subset hx).1)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      have hb := (abs_le.mp (hbound u ⟨hu.1.le, hu.2.le.trans hs.2⟩)).1
      linarith)
  have ha1 := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
  have hm1 := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq] at ha1 hm1
  have habs : |f s - f t₀| ≤ K * (s - t₀) := abs_le.mpr ⟨by linarith, by linarith⟩
  exact habs.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hK)

private lemma step4_single_component_contract {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} {mZ : ℝ≥0 → ℝ}
    {α ε k C_r C_cross C_err T t₀ : ℝ} (hα : 1 ≤ α)
    (hα_cross : C_cross * α ^ (-(k - 3 / 2)) ≤ 1)
    (hα_err : C_err * α ^ (-(1 / 2 : ℝ)) ≤ 1)
    (hε0 : 0 ≤ ε) (hε_hi : ε ≤ α ^ (-k - 1) / (64 * Real.pi))
    (hk : 3 / 2 < k) (hC_r : 0 ≤ C_r) (hT0 : 0 < T)
    (hT_lo : 4 * Real.pi / (3 * α) ≤ T) (hT_hi : T ≤ 4 * Real.pi / α) (hT_lt1 : T / 2 ≤ 1)
    (ht₀ : 0 ≤ t₀) (hC_cross_eq : C_cross = 8 * Real.pi * C_r * bootstrapCycleConst)
    (hC_err_eq : C_err = 4 * Real.pi *
      (72 * Real.pi * (37 + 7 * C_r) + 24 * Real.pi * (39 * C_r + 36) + 1))
    (hm_cont : Continuous mZ) (hm_bd : ∀ s : ℝ≥0, |mZ s| ≤ 3)
    (hcont2 : Continuous (fun s : ℝ≥0 ↦ ∫ ω, Z s ω ^ 2 ∂P))
    (hcont3 : Continuous (fun s : ℝ≥0 ↦ ∫ ω, Z s ω ^ 3 ∂P))
    (hv2_bd : ∀ s ∈ Set.Icc t₀ (t₀ + T), ∫ ω, Z s.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k))
    (hr_bd : ∀ s ∈ Set.Icc t₀ (t₀ + T), ∀ r : ℕ, 3 ≤ r → r ≤ 5 →
      ∫ ω, |Z s.toNNReal ω| ^ r ∂P ≤ C_r * α ^ (1 / 2 - k))
    (hd2 : ∀ s : ℝ≥0, HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, Z u.toNNReal ω ^ 2 ∂P)
      (2 * (1 - mZ s ^ 2) * (∫ ω, Z s ω ^ 2 ∂P) -
        2 * mZ s * (∫ ω, Z s ω ^ 3 ∂P) -
        (2 / 3 : ℝ) * (∫ ω, Z s ω ^ 4 ∂P) + 2 * ε) (Set.Ici 0) s)
    (hd3 : ∀ s : ℝ≥0, HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, Z u.toNNReal ω ^ 3 ∂P)
      (3 * (1 - mZ s ^ 2) * (∫ ω, Z s ω ^ 3 ∂P) -
        3 * mZ s * ((∫ ω, Z s ω ^ 4 ∂P) - (∫ ω, Z s ω ^ 2 ∂P) ^ 2) -
        ((∫ ω, Z s ω ^ 5 ∂P) - (∫ ω, Z s ω ^ 2 ∂P) * (∫ ω, Z s ω ^ 3 ∂P))) (Set.Ici 0) s)
    (hm_avg : |∫ u in t₀..(t₀ + T), mZ u.toNNReal| ≤ bootstrapCycleConst * T * α ^ (1 - k))
    (hm_sq : 5 / 4 ≤ (1 / T) * ∫ u in t₀..(t₀ + T), mZ u.toNNReal ^ 2)
    (hv2_init : ∫ ω, Z t₀.toNNReal ω ^ 2 ∂P ≤ α ^ (-k)) :
    ∫ ω, Z (t₀ + T).toNNReal ω ^ 2 ∂P ≤ α ^ (-k) := by
  have hα_pos : 0 < α := by linarith
  let v₂ : ℝ → ℝ := fun u ↦ ∫ ω, Z u.toNNReal ω ^ 2 ∂P
  let v₃ : ℝ → ℝ := fun u ↦ ∫ ω, Z u.toNNReal ω ^ 3 ∂P
  let m : ℝ → ℝ := fun u ↦ mZ u.toNNReal
  have hv₂_cont : Continuous v₂ := hcont2.comp continuous_real_toNNReal
  have hv₃_cont : Continuous v₃ := hcont3.comp continuous_real_toNNReal
  have hm_cont' : Continuous m := hm_cont.comp continuous_real_toNNReal
  let M₂ : ℝ := 37 + 7 * C_r
  let M₃ : ℝ := 39 * C_r + 36
  have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hM₃_nn : 0 ≤ M₃ := by dsimp [M₃]; positivity
  have h2e_le_half : 2 * ε ≤ α ^ (-(1 / 2 : ℝ) - k) := by
    have hpow_le : α ^ (-k - 1) ≤ α ^ (-(1 / 2 : ℝ) - k) :=
      Real.rpow_le_rpow_of_exponent_le hα (by linarith)
    have hpi : 1 ≤ 32 * Real.pi := by linarith [Real.pi_gt_d2]
    calc 2 * ε ≤ 2 * (α ^ (-k - 1) / (64 * Real.pi)) := by gcongr
      _ = α ^ (-k - 1) / (32 * Real.pi) := by ring
      _ ≤ α ^ (-k - 1) / 1 :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hα_pos.le _) one_pos hpi
      _ = α ^ (-k - 1) := div_one _
      _ ≤ α ^ (-(1 / 2 : ℝ) - k) := hpow_le
  have h2e_le : 2 * ε ≤ α ^ (1 / 2 - k) :=
    h2e_le_half.trans (Real.rpow_le_rpow_of_exponent_le hα (by linarith))
  have h_abs_int3 {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + T)) :
      |v₃ s| ≤ C_r * α ^ (1 / 2 - k) := by
    refine abs_integral_le_integral_abs.trans ?_
    have heq : ∫ ω, |Z s.toNNReal ω ^ 3| ∂P = ∫ ω, |Z s.toNNReal ω| ^ 3 ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_pow])
    exact heq ▸ hr_bd s hs 3 le_rfl (by omega)
  have h_abs_int5 {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + T)) :
      |∫ ω, Z s.toNNReal ω ^ 5 ∂P| ≤ C_r * α ^ (1 / 2 - k) := by
    refine abs_integral_le_integral_abs.trans ?_
    have heq : ∫ ω, |Z s.toNNReal ω ^ 5| ∂P = ∫ ω, |Z s.toNNReal ω| ^ 5 ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_pow])
    exact heq ▸ hr_bd s hs 5 (by omega) le_rfl
  have h_int4 {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + T)) :
      ∫ ω, Z s.toNNReal ω ^ 4 ∂P ≤ C_r * α ^ (1 / 2 - k) := by
    have heq : ∫ ω, Z s.toNNReal ω ^ 4 ∂P = ∫ ω, |Z s.toNNReal ω| ^ 4 ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs])
    exact heq ▸ hr_bd s hs 4 (by omega) (by omega)
  have h_m_sq_bd (s : ℝ) : |1 - m s ^ 2| ≤ 9 := by
    have hm_s : |m s| ≤ 3 := hm_bd s.toNNReal
    have hmsq : m s ^ 2 ≤ 9 := by nlinarith [abs_le.mp hm_s]
    rw [abs_le]; constructor <;> linarith [sq_nonneg (m s)]
  have hv₂_diff_bd {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + T)) :
      |2 * (1 - m s ^ 2) * v₂ s - 2 * m s * v₃ s - (2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P) +
          2 * ε| ≤ M₂ * α ^ (1 / 2 - k) := by
    have hv2_nn : 0 ≤ v₂ s := integral_nonneg fun _ ↦ sq_nonneg _
    have h4_nn : 0 ≤ ∫ ω, Z s.toNNReal ω ^ 4 ∂P := integral_nonneg fun ω ↦ even_pow_nonneg 2 _
    have hm_s := hm_bd s.toNNReal
    have hαk_le : α ^ (-k) ≤ α ^ (1 / 2 - k) := Real.rpow_le_rpow_of_exponent_le hα (by linarith)
    have h1 : |2 * (1 - m s ^ 2) * v₂ s| ≤ 36 * α ^ (1 / 2 - k) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hv2_nn]
      calc 2 * |1 - m s ^ 2| * v₂ s
        _ ≤ 2 * 9 * (2 * α ^ (-k)) := mul_le_mul (mul_le_mul_of_nonneg_left (h_m_sq_bd s)
            (by norm_num)) (hv2_bd s hs) hv2_nn (by norm_num)
        _ = 36 * α ^ (-k) := by ring
        _ ≤ 36 * α ^ (1 / 2 - k) := by gcongr
    have h2 : |2 * m s * v₃ s| ≤ 6 * C_r * α ^ (1 / 2 - k) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |m s| * |v₃ s|
        _ ≤ 2 * 3 * (C_r * α ^ (1 / 2 - k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_s (by norm_num))
              (h_abs_int3 hs) (abs_nonneg _) (by norm_num)
        _ = 6 * C_r * α ^ (1 / 2 - k) := by ring
    have h3 : |(2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P)| ≤
        (2 / 3 : ℝ) * C_r * α ^ (1 / 2 - k) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), abs_of_nonneg h4_nn]
      exact (mul_le_mul_of_nonneg_left (h_int4 hs) (by norm_num)).trans_eq (by ring)
    have h4 : |2 * ε| ≤ 1 * α ^ (1 / 2 - k) := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have htri : |2 * (1 - m s ^ 2) * v₂ s - 2 * m s * v₃ s -
          (2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P) + 2 * ε| ≤
        |2 * (1 - m s ^ 2) * v₂ s| + |2 * m s * v₃ s| +
          |(2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P)| + |2 * ε| := by
      have t1 := abs_add_le (2 * (1 - m s ^ 2) * v₂ s - 2 * m s * v₃ s -
        (2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P)) (2 * ε)
      have t2 := abs_sub (2 * (1 - m s ^ 2) * v₂ s - 2 * m s * v₃ s)
        ((2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P))
      have t3 := abs_sub (2 * (1 - m s ^ 2) * v₂ s) (2 * m s * v₃ s)
      linarith
    have hcr_nn : 0 ≤ C_r * α ^ (1 / 2 - k) := mul_nonneg hC_r (Real.rpow_nonneg hα_pos.le _)
    dsimp [M₂]
    linarith
  have hv₃_diff_bd {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + T)) :
      |3 * (1 - m s ^ 2) * v₃ s - 3 * m s * ((∫ ω, Z s.toNNReal ω ^ 4 ∂P) - v₂ s ^ 2) -
          ((∫ ω, Z s.toNNReal ω ^ 5 ∂P) - v₂ s * v₃ s)| ≤ M₃ * α ^ (1 / 2 - k) := by
    have hv2_nn : 0 ≤ v₂ s := integral_nonneg fun _ ↦ sq_nonneg _
    have h4_nn : 0 ≤ ∫ ω, Z s.toNNReal ω ^ 4 ∂P := integral_nonneg fun ω ↦ even_pow_nonneg 2 _
    have hm_s := hm_bd s.toNNReal
    have hαk_le1 : α ^ (-k) ≤ 1 := by
      simpa using Real.rpow_le_one_of_one_le_of_nonpos hα (by linarith : -k ≤ 0)
    have hα2k_le : α ^ (-2 * k) ≤ α ^ (1 / 2 - k) :=
      Real.rpow_le_rpow_of_exponent_le hα (by linarith)
    have hv2_le2 : v₂ s ≤ 2 := by
      calc v₂ s ≤ 2 * α ^ (-k) := hv2_bd s hs
        _ ≤ 2 * 1 := by gcongr
        _ = 2 := by ring
    have hv2_sq : v₂ s ^ 2 ≤ 4 * α ^ (1 / 2 - k) := by
      have h1 : v₂ s ^ 2 ≤ (2 * α ^ (-k)) ^ 2 := pow_le_pow_left₀ hv2_nn (hv2_bd s hs) 2
      have h2 : (2 * α ^ (-k)) ^ 2 = 4 * α ^ (-2 * k) := by
        rw [mul_pow, ← Real.rpow_natCast (α ^ (-k)) 2, ← Real.rpow_mul hα_pos.le,
          show (-k * ((2 : ℕ) : ℝ)) = -2 * k by push_cast; ring, show (2 : ℝ) ^ 2 = 4 by norm_num]
      rw [h2] at h1
      exact h1.trans (by gcongr)
    have h1 : |3 * (1 - m s ^ 2) * v₃ s| ≤ 27 * C_r * α ^ (1 / 2 - k) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |1 - m s ^ 2| * |v₃ s|
        _ ≤ 3 * 9 * (C_r * α ^ (1 / 2 - k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (h_m_sq_bd s) (by norm_num))
              (h_abs_int3 hs) (abs_nonneg _) (by norm_num)
        _ = 27 * C_r * α ^ (1 / 2 - k) := by ring
    have h2 : |3 * m s * ((∫ ω, Z s.toNNReal ω ^ 4 ∂P) - v₂ s ^ 2)| ≤
        (9 * C_r + 36) * α ^ (1 / 2 - k) := by
      have hin : |(∫ ω, Z s.toNNReal ω ^ 4 ∂P) - v₂ s ^ 2| ≤ (C_r + 4) * α ^ (1 / 2 - k) := by
        have h4 : |(∫ ω, Z s.toNNReal ω ^ 4 ∂P)| ≤ C_r * α ^ (1 / 2 - k) := by
          rw [abs_of_nonneg h4_nn]; exact h_int4 hs
        have h2' : |v₂ s ^ 2| ≤ 4 * α ^ (1 / 2 - k) := by
          rw [abs_of_nonneg (sq_nonneg _)]; exact hv2_sq
        calc |(∫ ω, Z s.toNNReal ω ^ 4 ∂P) - v₂ s ^ 2|
          _ ≤ |∫ ω, Z s.toNNReal ω ^ 4 ∂P| + |v₂ s ^ 2| := abs_sub _ _
          _ ≤ (C_r + 4) * α ^ (1 / 2 - k) := by linarith
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |m s| * |(∫ ω, Z s.toNNReal ω ^ 4 ∂P) - v₂ s ^ 2|
        _ ≤ 3 * 3 * ((C_r + 4) * α ^ (1 / 2 - k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_s (by norm_num)) hin
              (abs_nonneg _) (by norm_num)
        _ = (9 * C_r + 36) * α ^ (1 / 2 - k) := by ring
    have h3 : |(∫ ω, Z s.toNNReal ω ^ 5 ∂P) - v₂ s * v₃ s| ≤ 3 * C_r * α ^ (1 / 2 - k) := by
      have hmul : |v₂ s * v₃ s| ≤ 2 * C_r * α ^ (1 / 2 - k) := by
        rw [abs_mul, abs_of_nonneg hv2_nn]
        calc v₂ s * |v₃ s| ≤ 2 * (C_r * α ^ (1 / 2 - k)) :=
              mul_le_mul hv2_le2 (h_abs_int3 hs) (abs_nonneg _) (by norm_num)
          _ = 2 * C_r * α ^ (1 / 2 - k) := by ring
      calc |(∫ ω, Z s.toNNReal ω ^ 5 ∂P) - v₂ s * v₃ s|
        _ ≤ |∫ ω, Z s.toNNReal ω ^ 5 ∂P| + |v₂ s * v₃ s| := abs_sub _ _
        _ ≤ C_r * α ^ (1 / 2 - k) + 2 * C_r * α ^ (1 / 2 - k) := add_le_add (h_abs_int5 hs) hmul
        _ = 3 * C_r * α ^ (1 / 2 - k) := by ring
    have htri : |3 * (1 - m s ^ 2) * v₃ s - 3 * m s * ((∫ ω, Z s.toNNReal ω ^ 4 ∂P) - v₂ s ^ 2) -
          ((∫ ω, Z s.toNNReal ω ^ 5 ∂P) - v₂ s * v₃ s)| ≤
        |3 * (1 - m s ^ 2) * v₃ s| +
          |3 * m s * ((∫ ω, Z s.toNNReal ω ^ 4 ∂P) - v₂ s ^ 2)| +
          |(∫ ω, Z s.toNNReal ω ^ 5 ∂P) - v₂ s * v₃ s| := by
      have t1 := abs_sub (3 * (1 - m s ^ 2) * v₃ s -
        3 * m s * ((∫ ω, Z s.toNNReal ω ^ 4 ∂P) - v₂ s ^ 2))
        ((∫ ω, Z s.toNNReal ω ^ 5 ∂P) - v₂ s * v₃ s)
      have t2 := abs_sub (3 * (1 - m s ^ 2) * v₃ s)
        (3 * m s * ((∫ ω, Z s.toNNReal ω ^ 4 ∂P) - v₂ s ^ 2))
      linarith
    dsimp [M₃]
    linarith
  have hexp_half : α ^ (1 / 2 - k) / α = α ^ (-(1 / 2 : ℝ) - k) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one α, ← Real.rpow_add hα_pos]
    congr 1; ring
  have hv₂_lip {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + T)) :
      |v₂ s - v₂ t₀| ≤ 4 * Real.pi * M₂ * α ^ (-(1 / 2 : ℝ) - k) := by
    have hb := abs_sub_le_of_hasDerivWithinAt_bound ht₀
      (mul_nonneg hM₂_nn (Real.rpow_nonneg hα_pos.le _)) hs hv₂_cont hd2
      (fun u hu ↦ by
        have hcoe : (u.toNNReal : ℝ) ∈ Set.Icc t₀ (t₀ + T) := by
          rw [Real.coe_toNNReal u (ht₀.trans hu.1)]; exact hu
        have hb' := hv₂_diff_bd hcoe
        rwa [Real.coe_toNNReal u (ht₀.trans hu.1)] at hb')
    calc |v₂ s - v₂ t₀| ≤ (M₂ * α ^ (1 / 2 - k)) * T := hb
      _ ≤ (M₂ * α ^ (1 / 2 - k)) * (4 * Real.pi / α) :=
          mul_le_mul_of_nonneg_left hT_hi (mul_nonneg hM₂_nn (Real.rpow_nonneg hα_pos.le _))
      _ = 4 * Real.pi * M₂ * (α ^ (1 / 2 - k) / α) := by ring
      _ = 4 * Real.pi * M₂ * α ^ (-(1 / 2 : ℝ) - k) := by rw [hexp_half]
  have hv₃_lip {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + T)) :
      |v₃ s - v₃ t₀| ≤ 4 * Real.pi * M₃ * α ^ (-(1 / 2 : ℝ) - k) := by
    have hb := abs_sub_le_of_hasDerivWithinAt_bound ht₀
      (mul_nonneg hM₃_nn (Real.rpow_nonneg hα_pos.le _)) hs hv₃_cont hd3
      (fun u hu ↦ by
        have hcoe : (u.toNNReal : ℝ) ∈ Set.Icc t₀ (t₀ + T) := by
          rw [Real.coe_toNNReal u (ht₀.trans hu.1)]; exact hu
        have hb' := hv₃_diff_bd hcoe
        rwa [Real.coe_toNNReal u (ht₀.trans hu.1)] at hb')
    calc |v₃ s - v₃ t₀| ≤ (M₃ * α ^ (1 / 2 - k)) * T := hb
      _ ≤ (M₃ * α ^ (1 / 2 - k)) * (4 * Real.pi / α) :=
          mul_le_mul_of_nonneg_left hT_hi (mul_nonneg hM₃_nn (Real.rpow_nonneg hα_pos.le _))
      _ = 4 * Real.pi * M₃ * (α ^ (1 / 2 - k) / α) := by ring
      _ = 4 * Real.pi * M₃ * α ^ (-(1 / 2 : ℝ) - k) := by rw [hexp_half]
  let g₀ : ℝ → ℝ := fun u ↦ 2 * (1 - m u ^ 2) * v₂ t₀ - 2 * m u * v₃ t₀
  have hg₀_cont : Continuous g₀ :=
    ((continuous_const.mul (continuous_const.sub (hm_cont'.pow 2))).mul continuous_const).sub
      ((continuous_const.mul hm_cont').mul continuous_const)
  let G : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, g₀ u
  let M_inst : ℝ := (72 * Real.pi * M₂ + 24 * Real.pi * M₃) * α ^ (-(1 / 2 : ℝ) - k) + 2 * ε
  let H : ℝ → ℝ := fun t ↦ v₂ t - G t - M_inst * t
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg₀_cont.intervalIntegrable a b) t₀
  have hH_cont : ContinuousOn H (Set.Icc t₀ (t₀ + T)) :=
    ((hv₂_cont.sub hG_cont).sub (continuous_const.mul continuous_id)).continuousOn
  have hH_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ (t₀ + T)) hH_cont
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := ht₀.trans hs.1.le
      have hdv₂ := hd2 s.toNNReal
      rw [Real.coe_toNNReal s hs0] at hdv₂
      have hdG : HasDerivWithinAt G (g₀ s) (Set.Ici 0) s :=
        (intervalIntegral.integral_hasDerivAt_right (hg₀_cont.intervalIntegrable t₀ s)
          (hg₀_cont.stronglyMeasurableAtFilter volume (𝓝 s))
          hg₀_cont.continuousAt).hasDerivWithinAt
      have hlin : HasDerivWithinAt (fun x : ℝ ↦ M_inst * x) M_inst (Set.Ici 0) s :=
        HasDerivAt.hasDerivWithinAt
          (((hasDerivAt_id s).const_mul M_inst).congr_deriv (mul_one M_inst))
      exact ((hdv₂.sub hdG).sub hlin).mono fun x hx ↦ ht₀.trans (interior_subset hx).1)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Set.Icc t₀ (t₀ + T) := ⟨hs.1.le, hs.2.le⟩
      have h4_nn : 0 ≤ ∫ ω, Z s.toNNReal ω ^ 4 ∂P := integral_nonneg fun ω ↦ even_pow_nonneg 2 _
      have h1_le : 2 * (1 - m s ^ 2) * (v₂ s - v₂ t₀) ≤
          72 * Real.pi * M₂ * α ^ (-(1 / 2 : ℝ) - k) := by
        have h1 : |2 * (1 - m s ^ 2) * (v₂ s - v₂ t₀)| ≤
            18 * (4 * Real.pi * M₂ * α ^ (-(1 / 2 : ℝ) - k)) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (h_m_sq_bd s) (by norm_num : (0 : ℝ) ≤ 2))
            (hv₂_lip hs_Icc) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        exact (le_abs_self _).trans (h1.trans_eq (by ring))
      have h2_le : -2 * m s * (v₃ s - v₃ t₀) ≤ 24 * Real.pi * M₃ * α ^ (-(1 / 2 : ℝ) - k) := by
        have h1 : |2 * m s * (v₃ s - v₃ t₀)| ≤
            6 * (4 * Real.pi * M₃ * α ^ (-(1 / 2 : ℝ) - k)) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (mul_le_mul
            (mul_le_mul_of_nonneg_left (hm_bd s.toNNReal) (by norm_num : (0 : ℝ) ≤ 2))
            (hv₃_lip hs_Icc) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        have heq : -2 * m s * (v₃ s - v₃ t₀) = -(2 * m s * (v₃ s - v₃ t₀)) := by ring
        rw [heq]
        have h1' : |-(2 * m s * (v₃ s - v₃ t₀))| ≤
            6 * (4 * Real.pi * M₃ * α ^ (-(1 / 2 : ℝ) - k)) := (abs_neg _).trans_le h1
        exact (le_abs_self _).trans (h1'.trans_eq (by ring))
      have hdiff_eq : (2 * (1 - m s ^ 2) * v₂ s - 2 * m s * v₃ s -
            (2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P) + 2 * ε) - g₀ s =
          2 * (1 - m s ^ 2) * (v₂ s - v₂ t₀) + (-2 * m s * (v₃ s - v₃ t₀)) -
            (2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P) + 2 * ε := by
        dsimp [g₀]; ring
      dsimp [v₂, m, M_inst] at hdiff_eq h1_le h2_le ⊢
      linarith)
  have hH_le := hH_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hG0 : G t₀ = 0 := by dsimp [G]; simp
  have hG_eq : G (t₀ + T) = 2 * v₂ t₀ * (∫ u in t₀..(t₀ + T), (1 - m u ^ 2)) -
      2 * v₃ t₀ * (∫ u in t₀..(t₀ + T), m u) := by
    have hi1 : IntervalIntegrable (fun u ↦ 2 * (1 - m u ^ 2) * v₂ t₀) volume t₀ (t₀ + T) :=
      ((continuous_const.mul (continuous_const.sub (hm_cont'.pow 2))).mul
        continuous_const).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u ↦ 2 * m u * v₃ t₀) volume t₀ (t₀ + T) :=
      ((continuous_const.mul hm_cont').mul continuous_const).intervalIntegrable _ _
    dsimp [G, g₀]
    rw [intervalIntegral.integral_sub hi1 hi2]
    have hmul1 : (fun u ↦ 2 * (1 - m u ^ 2) * v₂ t₀) = fun u ↦ (2 * v₂ t₀) * (1 - m u ^ 2) := by
      ext u; ring
    have hmul2 : (fun u ↦ 2 * m u * v₃ t₀) = fun u ↦ (2 * v₃ t₀) * m u := by
      ext u; ring
    rw [hmul1, hmul2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hv₂_step : v₂ (t₀ + T) ≤ v₂ t₀ * (1 + 2 * ∫ u in t₀..(t₀ + T), (1 - m u ^ 2)) -
      2 * v₃ t₀ * (∫ u in t₀..(t₀ + T), m u) + M_inst * T := by
    dsimp [H] at hH_le
    rw [hG0, hG_eq] at hH_le
    linarith
  have h1m_int : ∫ u in t₀..(t₀ + T), (1 - m u ^ 2) ≤ -(T / 4) := by
    have hi_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume t₀ (t₀ + T) :=
      intervalIntegrable_const
    have hi_msq : IntervalIntegrable (fun u ↦ m u ^ 2) volume t₀ (t₀ + T) :=
      (hm_cont'.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi_one hi_msq, intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left, mul_one]
    have hm_sq' : (5 / 4 : ℝ) * T ≤ ∫ u in t₀..(t₀ + T), m u ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hT0] at hm_sq
      exact hm_sq
    linarith
  have hv₂_t0_nn : 0 ≤ v₂ t₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hv₂_main : v₂ t₀ * (1 + 2 * ∫ u in t₀..(t₀ + T), (1 - m u ^ 2)) ≤
      α ^ (-k) - (25 / 12 : ℝ) * α ^ (-1 - k) := by
    have h1 : v₂ t₀ * (1 + 2 * ∫ u in t₀..(t₀ + T), (1 - m u ^ 2)) ≤ v₂ t₀ * (1 - T / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hv₂_t0_nn
    have h2 : v₂ t₀ * (1 - T / 2) ≤ α ^ (-k) * (1 - T / 2) :=
      mul_le_mul_of_nonneg_right hv2_init (by linarith [hT_lt1])
    have hαk_nn : 0 ≤ α ^ (-k) := Real.rpow_nonneg hα_pos.le _
    have h3 : (25 / 12 : ℝ) * α ^ (-1 - k) ≤ (T / 2) * α ^ (-k) := by
      have hpi : (25 / 12 : ℝ) ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_d2]
      have hexp : α ^ (-1 - k) = α ^ (-k) / α := by
        rw [show (-1 - k : ℝ) = -k - 1 by ring, Real.rpow_sub hα_pos, Real.rpow_one]
      have hT_half : (2 * Real.pi / 3) / α ≤ T / 2 := by
        calc (2 * Real.pi / 3) / α = (4 * Real.pi / (3 * α)) / 2 := by ring
          _ ≤ T / 2 := div_le_div_of_nonneg_right hT_lo (by norm_num)
      calc (25 / 12 : ℝ) * α ^ (-1 - k)
        _ ≤ (2 * Real.pi / 3) * α ^ (-1 - k) :=
            mul_le_mul_of_nonneg_right hpi (Real.rpow_nonneg hα_pos.le _)
        _ = ((2 * Real.pi / 3) / α) * α ^ (-k) := by rw [hexp]; ring
        _ ≤ (T / 2) * α ^ (-k) := mul_le_mul_of_nonneg_right hT_half hαk_nn
    nlinarith
  have hcross_term : -2 * v₃ t₀ * (∫ u in t₀..(t₀ + T), m u) ≤ α ^ (-1 - k) := by
    have hm_le : |∫ u in t₀..(t₀ + T), m u| ≤ 4 * Real.pi * bootstrapCycleConst * α ^ (-k) := by
      have h1 : bootstrapCycleConst * T * α ^ (1 - k) ≤
          bootstrapCycleConst * (4 * Real.pi / α) * α ^ (1 - k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hT_hi bootstrapCycleConst_pos.le)
          (Real.rpow_nonneg hα_pos.le _)
      have h2 : α ^ (1 - k) / α = α ^ (-k) := by
        rw [Real.rpow_sub hα_pos, Real.rpow_one, Real.rpow_neg hα_pos.le]
        field_simp [hα_pos.ne']
      calc |∫ u in t₀..(t₀ + T), m u|
        _ ≤ bootstrapCycleConst * T * α ^ (1 - k) := hm_avg
        _ ≤ bootstrapCycleConst * (4 * Real.pi / α) * α ^ (1 - k) := h1
        _ = 4 * Real.pi * bootstrapCycleConst * (α ^ (1 - k) / α) := by ring
        _ = 4 * Real.pi * bootstrapCycleConst * α ^ (-k) := by rw [h2]
    have ht₀_Icc : t₀ ∈ Set.Icc t₀ (t₀ + T) := ⟨le_rfl, by linarith⟩
    have hv3_t₀ : |v₃ t₀| ≤ C_r * α ^ (1 / 2 - k) := h_abs_int3 ht₀_Icc
    have hexp : α ^ (1 / 2 - k) * α ^ (-k) = α ^ (-(k - 3 / 2)) * α ^ (-1 - k) := by
      rw [← Real.rpow_add hα_pos, ← Real.rpow_add hα_pos]
      congr 1; ring
    have habs : |-2 * v₃ t₀ * (∫ u in t₀..(t₀ + T), m u)| ≤ α ^ (-1 - k) := by
      calc |-2 * v₃ t₀ * (∫ u in t₀..(t₀ + T), m u)|
        _ = 2 * |v₃ t₀| * |∫ u in t₀..(t₀ + T), m u| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (C_r * α ^ (1 / 2 - k)) * (4 * Real.pi * bootstrapCycleConst * α ^ (-k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv3_t₀ (by norm_num)) hm_le
              (abs_nonneg _) (by positivity)
        _ = C_cross * (α ^ (1 / 2 - k) * α ^ (-k)) := by rw [hC_cross_eq]; ring
        _ = (C_cross * α ^ (-(k - 3 / 2))) * α ^ (-1 - k) := by rw [hexp]; ring
        _ ≤ 1 * α ^ (-1 - k) := mul_le_mul_of_nonneg_right hα_cross (Real.rpow_nonneg hα_pos.le _)
        _ = α ^ (-1 - k) := one_mul _
    exact (le_abs_self _).trans habs
  have hM_term : M_inst * T ≤ α ^ (-1 - k) := by
    have hM_le : M_inst ≤ (72 * Real.pi * M₂ + 24 * Real.pi * M₃ + 1) * α ^ (-(1 / 2 : ℝ) - k) := by
      dsimp [M_inst]; linarith
    have hexp : α ^ (-(1 / 2 : ℝ) - k) / α = α ^ (-(1 / 2 : ℝ)) * α ^ (-1 - k) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one α, ← Real.rpow_add hα_pos, ← Real.rpow_add hα_pos]
      congr 1; ring
    calc M_inst * T
      _ ≤ ((72 * Real.pi * M₂ + 24 * Real.pi * M₃ + 1) * α ^ (-(1 / 2 : ℝ) - k)) *
          (4 * Real.pi / α) := mul_le_mul hM_le hT_hi hT0.le (by positivity)
      _ = C_err * (α ^ (-(1 / 2 : ℝ) - k) / α) := by rw [hC_err_eq]; dsimp [M₂, M₃]; ring
      _ = (C_err * α ^ (-(1 / 2 : ℝ))) * α ^ (-1 - k) := by rw [hexp]; ring
      _ ≤ 1 * α ^ (-1 - k) := mul_le_mul_of_nonneg_right hα_err (Real.rpow_nonneg hα_pos.le _)
      _ = α ^ (-1 - k) := one_mul _
  have hα_m1k_nn : 0 ≤ α ^ (-1 - k) := Real.rpow_nonneg hα_pos.le _
  dsimp [v₂] at hv₂_step hv₂_main ⊢
  linarith

/-! ### Full bootstrap theorem and all-time tracking -/

private lemma bootstrap_core_of_k {k : ℝ} (hk : 3 / 2 < k) :
    ∃ α₀ : ℝ, 1 ≤ α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
      ∃ ε₀ : ℝ, ε₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) ε₀ →
        ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
          {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : ℝ≥0 → Ω → ℝ},
          IsMFLDASolution ℱ B B' P α ε X Y →
          (∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) →
          (∀ t₀ : ℝ≥0,
            ∫ ω, centeredProcess P X t₀ ω ^ 2 ∂P ≤ α ^ (-k) →
            ∫ ω, centeredProcess P Y t₀ ω ^ 2 ∂P ≤ α ^ (-k) →
            Metric.infDist (planarPt (meanProcess P X t₀) (meanProcess P Y t₀))
              (limitCycle α) ≤ α ^ (1 - k) →
            let T := limitCyclePeriod α
            let T_nn := T.toNNReal
            let p₀ := planarPt (meanProcess P X t₀) (meanProcess P Y t₀)
            let barP₀ := Metric.nearestPointProj (limitCycle α) p₀
            let barP : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ detTrajectory α barP₀ (t - t₀)
            (∫ ω, centeredProcess P X (t₀ + T_nn) ω ^ 2 ∂P ≤ α ^ (-k) ∧
              ∫ ω, centeredProcess P Y (t₀ + T_nn) ω ^ 2 ∂P ≤ α ^ (-k) ∧
              Metric.infDist (planarPt (meanProcess P X (t₀ + T_nn))
                (meanProcess P Y (t₀ + T_nn))) (limitCycle α) ≤ α ^ (1 - k)) ∧
            p₀ ∈ Metric.unpSet (limitCycle α) ∧
            barP₀ ∈ limitCycle α ∧
            (∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T),
              ∫ ω, centeredProcess P X t.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
              ∫ ω, centeredProcess P Y t.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
              Metric.infDist (planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal))
                (limitCycle α) ≤ α ^ (1 - k) ∧
              ‖planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal) - barP t‖ ≤
                bootstrapCycleConst * α ^ (1 - k))) ∧
          (∀ t₀ : ℝ≥0,
            (∀ s ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
              ∫ ω, centeredProcess P X s.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
              ∫ ω, centeredProcess P Y s.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k)) →
            Metric.infDist (planarPt (meanProcess P X t₀) (meanProcess P Y t₀))
              (limitCycle α) ≤ α ^ (1 - k) →
            let p₀ := planarPt (meanProcess P X t₀) (meanProcess P Y t₀)
            let barP₀ := Metric.nearestPointProj (limitCycle α) p₀
            let barP : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ detTrajectory α barP₀ (t - t₀)
            p₀ ∈ Metric.unpSet (limitCycle α) ∧ barP₀ ∈ limitCycle α ∧
            ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
              ‖planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal) - barP t‖ ≤
                bootstrapCycleConst * α ^ (1 - k)) := by
  obtain ⟨α₁, hα₁1, hstep1_k⟩ := bootstrap_step1_variance k hk
  obtain ⟨δ_lyap, hδ_pos, c_lyap, hc_pos, α_lyap, hα_lyap1, hlyap⟩ :=
    lyapunov_drift_bound_of_periodicOrbit
  let m : ℕ := Nat.ceil (3 * k) + 1
  have hm3 : 3 ≤ m := by
    have hlt : 4 < 3 * k := by linarith
    have hc : 5 ≤ Nat.ceil (3 * k) := by
      by_contra! hle
      have h1 : (Nat.ceil (3 * k) : ℝ) ≤ 4 := by
        exact_mod_cast (show Nat.ceil (3 * k) ≤ 4 by omega)
      linarith [Nat.le_ceil (3 * k)]
    dsimp [m]; omega
  have hmk : 3 * k ≤ (m : ℝ) - 1 := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil (3 * k)]
  obtain ⟨C_m, hCm⟩ := centered_even_moment_bounds (k := 2 * m) (even_two_mul m)
    (by omega) (2 * (8 : ℝ) ^ m)
  let C_r : ℝ := 2 * (max C_m 0 + 1)
  let C_R : ℝ := Real.sqrt 2 * (6 + C_r / 3)
  let C_cross : ℝ := 8 * Real.pi * C_r * bootstrapCycleConst
  let C_err : ℝ := 4 * Real.pi *
    (72 * Real.pi * (37 + 7 * C_r) + 24 * Real.pi * (39 * C_r + 36) + 1)
  have hC_r_nn : 0 ≤ C_r := by positivity
  have hC_R_nn : 0 ≤ C_R := by positivity
  have hC_cross_nn : 0 ≤ C_cross := by
    have := bootstrapCycleConst_pos; positivity
  have hC_err_nn : 0 ≤ C_err := by positivity
  let α_cross : ℝ := (max C_cross 1) ^ (1 / (k - 3 / 2))
  let α₀ : ℝ := max (max α₁ α_lyap) (max (max (2 / δ_lyap) (4 * C_R ^ 2 / c_lyap ^ 2))
    (max (max (C_R ^ 2) ((24 * bootstrapCycleConst) ^ 2))
      (max (2 * Real.pi) (max α_cross (C_err ^ 2)))))
  have hα₀1 : 1 ≤ α₀ := hα₁1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨α₀, hα₀1, fun α hα ↦ ?_⟩
  have hα₁ : α₁ ≤ α := (le_max_left _ _).trans ((le_max_left _ _).trans hα)
  have hα_lyap : α_lyap ≤ α := (le_max_right _ _).trans ((le_max_left _ _).trans hα)
  have hα1 : 1 ≤ α := hα₀1.trans hα
  have hα_pos : 0 < α := by linarith
  have hα_δ : 2 / δ_lyap ≤ α :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hα))
  have hα_aff : 4 * C_R ^ 2 / c_lyap ^ 2 ≤ α :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hα))
  have hα_CR : C_R ^ 2 ≤ α :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _) |>.trans
      ((le_max_right _ _).trans hα)))
  have hα_sm : (24 * bootstrapCycleConst) ^ 2 ≤ α :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _) |>.trans
      ((le_max_right _ _).trans hα)))
  have hα_2pi : 2 * Real.pi ≤ α :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _) |>.trans
      ((le_max_right _ _).trans hα)))
  have hα_cross' : α_cross ≤ α :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _) |>.trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hα))))
  have hα_err' : C_err ^ 2 ≤ α :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _) |>.trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hα))))
  obtain ⟨ε₁, hε₁_mem, hstep1_α⟩ := hstep1_k α hα₁
  let ε₀ : ℝ := min ε₁ (α ^ (-k - 1) / (64 * Real.pi))
  have hε₀_pos : 0 < ε₀ :=
    lt_min hε₁_mem.1 (div_pos (Real.rpow_pos_of_pos hα_pos _) (by positivity))
  refine ⟨ε₀, ⟨hε₀_pos, (min_le_left _ _).trans hε₁_mem.2⟩,
    fun ε hε Ω mΩ ℱ B B' P _ X Y hsol hinit ↦ ?_⟩
  have hε_1 : ε ∈ Set.Ioc (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_hi : ε ≤ α ^ (-k - 1) / (64 * Real.pi) := hε.2.trans (min_le_right _ _)
  have hε1 : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε.1, hε_1.2.trans hε₁_mem.2⟩
  have hα_pos_dist : α ^ (2 - 2 * k) ≤ δ_lyap / 2 := by
    have hexp : α ^ (2 - 2 * k) ≤ α ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hα1 (by linarith)
    have hinv : α ^ (-1 : ℝ) ≤ δ_lyap / 2 := by
      rw [Real.rpow_neg_one, inv_eq_one_div, div_le_iff₀ hα_pos]
      rw [div_le_iff₀ hδ_pos] at hα_δ
      linarith
    exact hexp.trans hinv
  have hCR_le : C_R * α ^ (1 / 2 - k) ≤ α ^ (1 - k) := by
    have hsq : C_R ≤ Real.sqrt α := by
      rw [← Real.sqrt_sq hC_R_nn]; exact Real.sqrt_le_sqrt hα_CR
    rw [Real.sqrt_eq_rpow] at hsq
    calc C_R * α ^ (1 / 2 - k)
      _ ≤ α ^ (1 / 2 : ℝ) * α ^ (1 / 2 - k) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hα_pos.le _)
      _ = α ^ ((1 / 2 : ℝ) + (1 / 2 - k)) := (Real.rpow_add hα_pos _ _).symm
      _ = α ^ (1 - k) := by ring_nf
  have hsmall : 6 * bootstrapCycleConst * α ^ (1 - k) ≤ 1 / 4 := by
    have h24 : 0 ≤ 24 * bootstrapCycleConst := by
      have := bootstrapCycleConst_pos; positivity
    have hsq : 24 * bootstrapCycleConst ≤ Real.sqrt α := by
      rw [← Real.sqrt_sq h24]
      exact Real.sqrt_le_sqrt hα_sm
    have hexp : α ^ (1 - k) ≤ (Real.sqrt α)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hα_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hα1 (by linarith)
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    calc 6 * bootstrapCycleConst * α ^ (1 - k)
      _ ≤ (Real.sqrt α / 4) * (Real.sqrt α)⁻¹ :=
          mul_le_mul (by linarith) hexp (Real.rpow_nonneg hα_pos.le _) (by positivity)
      _ = 1 / 4 := by field_simp [hsqrt_pos.ne']
  have hC_cross_bound : C_cross * α ^ (-(k - 3 / 2)) ≤ 1 := by
    have hp : 0 < k - 3 / 2 := by linarith
    have h1 : (max C_cross 1) ^ ((1 / (k - 3 / 2)) * (k - 3 / 2)) ≤ α ^ (k - 3 / 2) := by
      rw [Real.rpow_mul (le_trans zero_le_one (le_max_right _ _))]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hα_cross' hp.le
    rw [one_div_mul_cancel hp.ne', Real.rpow_one] at h1
    have hC_le : C_cross ≤ α ^ (k - 3 / 2) := (le_max_left _ _).trans h1
    have hp_pos : 0 < α ^ (k - 3 / 2) := Real.rpow_pos_of_pos hα_pos _
    calc C_cross * α ^ (-(k - 3 / 2))
      _ ≤ α ^ (k - 3 / 2) * α ^ (-(k - 3 / 2)) :=
          mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hα_pos.le _)
      _ = 1 := by rw [← Real.rpow_add hα_pos, add_neg_cancel, Real.rpow_zero]
  have hC_err_bound : C_err * α ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have hsq : C_err ≤ Real.sqrt α := by
      rw [← Real.sqrt_sq hC_err_nn]; exact Real.sqrt_le_sqrt hα_err'
    rw [Real.sqrt_eq_rpow] at hsq
    calc C_err * α ^ (-(1 / 2 : ℝ))
      _ ≤ α ^ (1 / 2 : ℝ) * α ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hα_pos.le _)
      _ = 1 := by rw [← Real.rpow_add hα_pos, add_neg_cancel, Real.rpow_zero]
  have hT_pos : 0 < limitCyclePeriod α := limitCyclePeriod_pos hα1
  have hT_bds := limitCyclePeriod_bounds hα1
  have hT_lo : 4 * Real.pi / (3 * α) ≤ limitCyclePeriod α := by
    refine le_trans ?_ hT_bds.1
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hT_hi_2a : limitCyclePeriod α ≤ 4 * Real.pi / (2 * α - 1) := hT_bds.2
  have hT_hi : limitCyclePeriod α ≤ 4 * Real.pi / α :=
    hT_hi_2a.trans (div_le_div_of_nonneg_left (by positivity) hα_pos (by linarith))
  have hT_lt1 : limitCyclePeriod α / 2 ≤ 1 := by
    have h2 : 4 * Real.pi / α ≤ 2 := by rw [div_le_iff₀ hα_pos]; linarith
    linarith
  have hint2m_init := ae_init_even_moment_bound hsol hinit m
  have hmoment_r :
      ∀ s : ℝ≥0,
        ∫ ω, centeredProcess P X s ω ^ 2 ∂P ≤ 2 * α ^ (-k) →
        ∫ ω, centeredProcess P Y s ω ^ 2 ∂P ≤ 2 * α ^ (-k) →
        (∀ r : ℕ, 3 ≤ r → r ≤ 5 →
          ∫ ω, |centeredProcess P X s ω| ^ r ∂P ≤ C_r * α ^ (1 / 2 - k) ∧
          ∫ ω, |centeredProcess P Y s ω| ^ r ∂P ≤ C_r * α ^ (1 / 2 - k)) := by
    intro s hx2 hy2 r hr3 hr5
    have hcm := hCm hα_pos.le hε1 hsol hint2m_init.1 hint2m_init.2 s
    have hmeasX : AEStronglyMeasurable (centeredProcess P X s) P :=
      (aestronglyMeasurable_X hsol s).sub aestronglyMeasurable_const
    have hmeasY : AEStronglyMeasurable (centeredProcess P Y s) P :=
      (aestronglyMeasurable_Y hsol s).sub aestronglyMeasurable_const
    obtain ⟨hX2m, hY2m⟩ := integrable_left_of_sum_even hmeasX hmeasY hcm.1
    have hX2m_le : ∫ ω, centeredProcess P X s ω ^ (2 * m) ∂P ≤ C_m := by
      have hnn : 0 ≤ ∫ ω, centeredProcess P Y s ω ^ (2 * m) ∂P :=
        integral_nonneg fun ω ↦ even_pow_nonneg m _
      have hadd := hcm.2
      rw [integral_add hX2m hY2m] at hadd
      linarith
    have hY2m_le : ∫ ω, centeredProcess P Y s ω ^ (2 * m) ∂P ≤ C_m := by
      have hnn : 0 ≤ ∫ ω, centeredProcess P X s ω ^ (2 * m) ∂P :=
        integral_nonneg fun ω ↦ even_pow_nonneg m _
      have hadd := hcm.2
      rw [integral_add hX2m hY2m] at hadd
      linarith
    exact ⟨(integral_abs_pow_le_rpow_of_even hm3 hr3 hr5 hmeasX hX2m hX2m_le
        hα1 (by linarith) hmk hx2).2,
      (integral_abs_pow_le_rpow_of_even hm3 hr3 hr5 hmeasY hY2m hY2m_le
        hα1 (by linarith) hmk hy2).2⟩
  have htrack_gen :
      ∀ t₀ : ℝ≥0,
        (∀ s ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
          ∫ ω, centeredProcess P X s.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
          ∫ ω, centeredProcess P Y s.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k)) →
        Metric.infDist (planarPt (meanProcess P X t₀) (meanProcess P Y t₀))
          (limitCycle α) ≤ α ^ (1 - k) →
        let p₀ := planarPt (meanProcess P X t₀) (meanProcess P Y t₀)
        let barP₀ := Metric.nearestPointProj (limitCycle α) p₀
        let barP : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ detTrajectory α barP₀ (t - t₀)
        p₀ ∈ Metric.unpSet (limitCycle α) ∧ barP₀ ∈ limitCycle α ∧
        ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
          ‖planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal) - barP t‖ ≤
            bootstrapCycleConst * α ^ (1 - k) := by
    intro t₀ hv2_bd hp₀_dist p₀ barP₀ barP
    have hp₀_sq : Metric.infDist p₀ (limitCycle α) ^ 2 ≤ δ_lyap := by
      have hpow : (α ^ (1 - k)) ^ 2 = α ^ (2 - 2 * k) := by
        rw [← Real.rpow_natCast (α ^ (1 - k)) 2, ← Real.rpow_mul hα_pos.le]
        congr 1; push_cast; ring
      have hp1 : Metric.infDist p₀ (limitCycle α) ^ 2 ≤ (α ^ (1 - k)) ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hp₀_dist 2
      linarith
    have hp₀_unp : p₀ ∈ Metric.unpSet (limitCycle α) :=
      (hlyap α hα_lyap (limitCycle α) (isPeriodicOrbit_limitCycle hα1)
        (limitCycle_subset_annulus hα1) p₀ hp₀_sq).1
    have hbarP₀_mem : barP₀ ∈ limitCycle α := Metric.nearestPointProj_mem_of_mem_unpSet hp₀_unp
    have hR_bd : ∀ s : ℝ≥0, (s : ℝ) ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α) →
        ‖meanRemainder P X Y s‖ ≤ C_R * α ^ (1 / 2 - k) := by
      intro s hs
      have hv := hv2_bd s hs
      rw [Real.toNNReal_coe] at hv
      have hr3 := hmoment_r s hv.1 hv.2 3 le_rfl (by omega)
      exact norm_meanRemainder_le hα1 hε1 hsol hinit s hv.1 hv.2 hr3.1 hr3.2
    refine ⟨hp₀_unp, hbarP₀_mem, ?_⟩
    exact bootstrap_step3_cycle_tracking hα1 hε1 hCR_le hsol hinit hT_hi_2a hp₀_dist hp₀_unp
      hR_bd
  refine ⟨fun t₀ hx0 hy0 hp₀_dist ↦ ?_, htrack_gen⟩
  intro T T_nn p₀ barP₀ barP
  have hstep1 : ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T),
      ∫ ω, centeredProcess P X t.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
      ∫ ω, centeredProcess P Y t.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) :=
    hstep1_α ε hε_1 hsol hinit t₀ hx0 hy0
  have hR_bd : ∀ s : ℝ≥0, (s : ℝ) ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T) →
      ‖meanRemainder P X Y s‖ ≤ C_R * α ^ (1 / 2 - k) := by
    intro s hs
    have hv := hstep1 s hs
    rw [Real.toNNReal_coe] at hv
    have hr3 := hmoment_r s hv.1 hv.2 3 le_rfl (by omega)
    exact norm_meanRemainder_le hα1 hε1 hsol hinit s hv.1 hv.2 hr3.1 hr3.2
  have hstep2 : ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T),
      Metric.infDist (planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal))
        (limitCycle α) ≤ α ^ (1 - k) :=
    bootstrap_step2_dist hc_pos hα_lyap1 (hlyap α hα_lyap) hα_lyap hα_pos_dist hα_aff hε1
      hsol hinit hR_bd hp₀_dist
  obtain ⟨hp₀_unp, hbarP₀_mem, hstep3⟩ := htrack_gen t₀ hstep1 hp₀_dist
  let p_fun : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦
    planarPt (meanProcess P X u.toNNReal) (meanProcess P Y u.toNNReal)
  have hp_cont : Continuous p_fun := by
    have hX := hsol.continuous_mean_X.comp continuous_real_toNNReal
    have hY := hsol.continuous_mean_Y.comp continuous_real_toNNReal
    have hp_eq : p_fun = fun u ↦ meanProcess P X u.toNNReal • planarPt 1 0 +
        meanProcess P Y u.toNNReal • planarPt 0 1 := by
      ext u i
      fin_cases i <;> simp [p_fun]
    rw [hp_eq]
    exact (hX.smul continuous_const).add (hY.smul continuous_const)
  have hp_norm : ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T), ‖p_fun t‖ ≤ Real.sqrt 8 := by
    intro t _
    have hm := (mean_abs_le_three_of_init hα_pos.le hε1 hsol hinit t.toNNReal).1
    dsimp [p_fun]
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planarPt]
    exact Real.sqrt_le_sqrt hm
  have hper_X := period_shifted_mean_and_sq_bounds hα1 hp_cont hbarP₀_mem hstep3 hsmall hp_norm 0
  have hper_Y := period_shifted_mean_and_sq_bounds hα1 hp_cont hbarP₀_mem hstep3 hsmall hp_norm 1
  obtain ⟨hcontX2, hcontY2, hcontX3, hcontY3⟩ := centered_moment_continuity hε.1.le hsol hinit
  have hint4 := (ae_init_even_moment_bound hsol hinit 2).1
  have hint6 := (ae_init_even_moment_bound hsol hinit 3).1
  have hm_bd (s : ℝ≥0) := mean_abs_le_three_of_init hα_pos.le hε1 hsol hinit s
  have hd2X (s : ℝ≥0) :
      HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, centeredProcess P X u.toNNReal ω ^ 2 ∂P)
        (2 * (1 - meanProcess P X s ^ 2) * (∫ ω, centeredProcess P X s ω ^ 2 ∂P) -
          2 * meanProcess P X s * (∫ ω, centeredProcess P X s ω ^ 3 ∂P) -
          (2 / 3 : ℝ) * (∫ ω, centeredProcess P X s ω ^ 4 ∂P) + 2 * ε) (Set.Ici 0) s := by
    obtain ⟨hcX, -, -, -, hcXm, -⟩ := centered_process_integrable_up_to_six hε.1.le hsol hinit s
    refine (hasDerivWithinAt_centered_sq_X hε.1.le hsol (by simpa using hint4) s).congr_deriv ?_
    exact centered_sq_deriv_eq hcXm (by simpa only [pow_one] using hcX 1 (by omega))
      (hcX 2 (by omega)) (hcX 3 (by omega)) (hcX 4 (by omega))
  have hd2Y (s : ℝ≥0) :
      HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, centeredProcess P Y u.toNNReal ω ^ 2 ∂P)
        (2 * (1 - meanProcess P Y s ^ 2) * (∫ ω, centeredProcess P Y s ω ^ 2 ∂P) -
          2 * meanProcess P Y s * (∫ ω, centeredProcess P Y s ω ^ 3 ∂P) -
          (2 / 3 : ℝ) * (∫ ω, centeredProcess P Y s ω ^ 4 ∂P) + 2 * ε) (Set.Ici 0) s := by
    obtain ⟨-, hcY, -, -, -, hcYm⟩ := centered_process_integrable_up_to_six hε.1.le hsol hinit s
    refine (hasDerivWithinAt_centered_sq_Y hε.1.le hsol (by simpa using hint4) s).congr_deriv ?_
    exact centered_sq_deriv_eq hcYm (by simpa only [pow_one] using hcY 1 (by omega))
      (hcY 2 (by omega)) (hcY 3 (by omega)) (hcY 4 (by omega))
  have hd3X (s : ℝ≥0) :
      HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, centeredProcess P X u.toNNReal ω ^ 3 ∂P)
        (3 * (1 - meanProcess P X s ^ 2) * (∫ ω, centeredProcess P X s ω ^ 3 ∂P) -
          3 * meanProcess P X s *
            ((∫ ω, centeredProcess P X s ω ^ 4 ∂P) - (∫ ω, centeredProcess P X s ω ^ 2 ∂P) ^ 2) -
          ((∫ ω, centeredProcess P X s ω ^ 5 ∂P) -
            (∫ ω, centeredProcess P X s ω ^ 2 ∂P) * (∫ ω, centeredProcess P X s ω ^ 3 ∂P)))
        (Set.Ici 0) s := by
    obtain ⟨hcX, -, -, -, hcXm, -⟩ := centered_process_integrable_up_to_six hε.1.le hsol hinit s
    refine (hasDerivWithinAt_centered_cube_X hε.1.le hsol (by simpa using hint6) s).congr_deriv ?_
    exact centered_cube_deriv_eq hcXm (hcX 2 (by omega)) (hcX 3 (by omega))
      (hcX 4 (by omega)) (hcX 5 (by omega))
  have hd3Y (s : ℝ≥0) :
      HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, centeredProcess P Y u.toNNReal ω ^ 3 ∂P)
        (3 * (1 - meanProcess P Y s ^ 2) * (∫ ω, centeredProcess P Y s ω ^ 3 ∂P) -
          3 * meanProcess P Y s *
            ((∫ ω, centeredProcess P Y s ω ^ 4 ∂P) - (∫ ω, centeredProcess P Y s ω ^ 2 ∂P) ^ 2) -
          ((∫ ω, centeredProcess P Y s ω ^ 5 ∂P) -
            (∫ ω, centeredProcess P Y s ω ^ 2 ∂P) * (∫ ω, centeredProcess P Y s ω ^ 3 ∂P)))
        (Set.Ici 0) s := by
    obtain ⟨-, hcY, -, -, -, hcYm⟩ := centered_process_integrable_up_to_six hε.1.le hsol hinit s
    refine (hasDerivWithinAt_centered_cube_Y hε.1.le hsol (by simpa using hint6) s).congr_deriv ?_
    exact centered_cube_deriv_eq hcYm (hcY 2 (by omega)) (hcY 3 (by omega))
      (hcY 4 (by omega)) (hcY 5 (by omega))
  have hx_next := step4_single_component_contract hα1 hC_cross_bound hC_err_bound hε.1.le hε_hi
    hk hC_r_nn hT_pos hT_lo hT_hi hT_lt1 t₀.coe_nonneg rfl rfl hsol.continuous_mean_X
    (fun s ↦ (hm_bd s).2.1) hcontX2 hcontX3 (fun s hs ↦ (hstep1 s hs).1)
    (fun s hs r hr3 hr5 ↦ by
      have hv := hstep1 s hs
      have := hmoment_r s.toNNReal hv.1 hv.2 r hr3 hr5
      exact this.1)
    hd2X hd3X hper_X.1 hper_X.2 (by simpa using hx0)
  have hy_next := step4_single_component_contract hα1 hC_cross_bound hC_err_bound hε.1.le hε_hi
    hk hC_r_nn hT_pos hT_lo hT_hi hT_lt1 t₀.coe_nonneg rfl rfl hsol.continuous_mean_Y
    (fun s ↦ (hm_bd s).2.2) hcontY2 hcontY3 (fun s hs ↦ (hstep1 s hs).2)
    (fun s hs r hr3 hr5 ↦ by
      have hv := hstep1 s hs
      have := hmoment_r s.toNNReal hv.1 hv.2 r hr3 hr5
      exact this.2)
    hd2Y hd3Y hper_Y.1 hper_Y.2 (by simpa using hy0)
  have hcoe_sum : ((t₀ : ℝ) + T).toNNReal = t₀ + T_nn := by
    ext
    rw [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg t₀.coe_nonneg hT_pos.le),
      Real.coe_toNNReal _ hT_pos.le]
  rw [hcoe_sum] at hx_next hy_next
  have hp_next := hstep2 ((t₀ : ℝ) + T) ⟨by linarith, le_rfl⟩
  rw [hcoe_sum] at hp_next
  refine ⟨⟨hx_next, hy_next, hp_next⟩, hp₀_unp, hbarP₀_mem, fun t ht ↦ ?_⟩
  exact ⟨(hstep1 t ht).1, (hstep1 t ht).2, hstep2 t ht, hstep3 t ht⟩

/-- Inductive bootstrap along a single period of the deterministic limit cycle: for every
exponent $k > 3/2$, sufficiently large $\alpha \ge 1$, sufficiently small $\varepsilon > 0$,
and a.s. initial bound $X_0^2 + Y_0^2 \le 8$, if both centered variances are at most
$\alpha^{-k}$ and $\mathrm{dist}(p_{t_0}, \mathscr{C}_\alpha) \le \alpha^{1-k}$ at $t_0 \ge 0$,
then the same bounds hold at $t_0 + T_\alpha$, and $p_t$ stays within
$C \alpha^{1-k}$ of the deterministic cycle trajectory $\bar p_t$ started at the nearest point
$\bar p_{t_0} = \pi_{\mathscr{C}_\alpha}(p_{t_0})$ throughout $[t_0, t_0 + T_\alpha]$. -/
theorem bootstrap_induction :
    ∃ C > 0, ∀ k : ℝ, 3 / 2 < k →
      ∃ α₀ : ℝ, 1 ≤ α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
        ∃ ε₀ : ℝ, ε₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) ε₀ →
          ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
            {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
            {X Y : ℝ≥0 → Ω → ℝ},
            IsMFLDASolution ℱ B B' P α ε X Y →
            (∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) →
            ∀ t₀ : ℝ≥0,
              ∫ ω, centeredProcess P X t₀ ω ^ 2 ∂P ≤ α ^ (-k) →
              ∫ ω, centeredProcess P Y t₀ ω ^ 2 ∂P ≤ α ^ (-k) →
              Metric.infDist (planarPt (meanProcess P X t₀) (meanProcess P Y t₀))
                (limitCycle α) ≤ α ^ (1 - k) →
              let T := limitCyclePeriod α
              let T_nn := T.toNNReal
              let p₀ := planarPt (meanProcess P X t₀) (meanProcess P Y t₀)
              let barP₀ := Metric.nearestPointProj (limitCycle α) p₀
              let barP : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ detTrajectory α barP₀ (t - t₀)
              (∫ ω, centeredProcess P X (t₀ + T_nn) ω ^ 2 ∂P ≤ α ^ (-k) ∧
                ∫ ω, centeredProcess P Y (t₀ + T_nn) ω ^ 2 ∂P ≤ α ^ (-k) ∧
                Metric.infDist (planarPt (meanProcess P X (t₀ + T_nn))
                  (meanProcess P Y (t₀ + T_nn))) (limitCycle α) ≤ α ^ (1 - k)) ∧
              p₀ ∈ Metric.unpSet (limitCycle α) ∧
              barP₀ ∈ limitCycle α ∧
              (∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T),
                ∫ ω, centeredProcess P X t.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
                ∫ ω, centeredProcess P Y t.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
                Metric.infDist (planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal))
                  (limitCycle α) ≤ α ^ (1 - k) ∧
                ‖planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal) - barP t‖ ≤
                  C * α ^ (1 - k)) := by
  refine ⟨bootstrapCycleConst, bootstrapCycleConst_pos, fun k hk ↦ ?_⟩
  obtain ⟨α₀, hα₀1, hα⟩ := bootstrap_core_of_k hk
  refine ⟨α₀, hα₀1, fun α hα_le ↦ ?_⟩
  obtain ⟨ε₀, hε₀_mem, hε⟩ := hα α hα_le
  exact ⟨ε₀, hε₀_mem, fun ε hε_mem {Ω mΩ ℱ B B' P} _ {X Y} hsol hinit t₀ hx0 hy0 hp0 ↦
    (hε ε hε_mem hsol hinit).1 t₀ hx0 hy0 hp0⟩

/-- Global-in-time bootstrap consequence: under initial variance and cycle-proximity assumptions at
$t = 0$, the centered variances stay at most $2 \alpha^{-k}$ and the mean trajectory stays within
$\alpha^{1-k}$ of $\mathscr{C}_\alpha$ for all $t \ge 0$, and over every window
$[t_0, t_0 + T_\alpha]$ ($t_0 \ge 0$) there is a periodic limit-cycle trajectory $\gamma$ tracing
$\mathscr{C}_\alpha$ within $\mathrm{bootstrapCycleConst} \cdot \alpha^{1-k}$. -/
theorem bootstrap_all_times (k : ℝ) (hk : 3 / 2 < k) :
    ∃ α₀ : ℝ, 1 ≤ α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
      ∃ ε₀ : ℝ, ε₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) ε₀ →
        ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
          {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : ℝ≥0 → Ω → ℝ},
          IsMFLDASolution ℱ B B' P α ε X Y →
          (∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) →
          ∫ ω, centeredProcess P X 0 ω ^ 2 ∂P ≤ α ^ (-k) →
          ∫ ω, centeredProcess P Y 0 ω ^ 2 ∂P ≤ α ^ (-k) →
          Metric.infDist (planarPt (meanProcess P X 0) (meanProcess P Y 0))
            (limitCycle α) ≤ α ^ (1 - k) →
          (∀ t : ℝ≥0,
            ∫ ω, centeredProcess P X t ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
            ∫ ω, centeredProcess P Y t ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
            Metric.infDist (planarPt (meanProcess P X t) (meanProcess P Y t))
              (limitCycle α) ≤ α ^ (1 - k)) ∧
          (∀ t₀ : ℝ≥0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
            IsDetTrajectory α γ ∧ Set.range γ = limitCycle α ∧
            Function.Periodic γ (limitCyclePeriod α) ∧
            ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
              ‖planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal) - γ t‖ ≤
                bootstrapCycleConst * α ^ (1 - k)) := by
  obtain ⟨α₀, hα₀1, hcore_α⟩ := bootstrap_core_of_k hk
  refine ⟨α₀, hα₀1, fun α hα ↦ ?_⟩
  obtain ⟨ε₀, hε₀_mem, hcore_ε⟩ := hcore_α α hα
  refine ⟨ε₀, hε₀_mem, fun ε hε {Ω mΩ ℱ B B' P} _ {X Y} hsol hinit hx0 hy0 hp0 ↦ ?_⟩
  have hα1 : 1 ≤ α := hα₀1.trans hα
  have hT_pos : 0 < limitCyclePeriod α := limitCyclePeriod_pos hα1
  obtain ⟨hone, htrack_gen⟩ := hcore_ε ε hε hsol hinit
  set T := limitCyclePeriod α
  set T_nn := T.toNNReal
  have hgrid : ∀ j : ℕ,
      ∫ ω, centeredProcess P X (j • T_nn) ω ^ 2 ∂P ≤ α ^ (-k) ∧
      ∫ ω, centeredProcess P Y (j • T_nn) ω ^ 2 ∂P ≤ α ^ (-k) ∧
      Metric.infDist (planarPt (meanProcess P X (j • T_nn)) (meanProcess P Y (j • T_nn)))
        (limitCycle α) ≤ α ^ (1 - k) := by
    intro j
    induction j with
    | zero => simp only [zero_smul]; exact ⟨hx0, hy0, hp0⟩
    | succ j ih =>
      have hsuc : (j + 1) • T_nn = j • T_nn + T_nn := by rw [add_nsmul, one_nsmul]
      rw [hsuc]
      exact (hone (j • T_nn) ih.1 ih.2.1 ih.2.2).1
  have hall : ∀ t : ℝ≥0,
      ∫ ω, centeredProcess P X t ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
      ∫ ω, centeredProcess P Y t ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
      Metric.infDist (planarPt (meanProcess P X t) (meanProcess P Y t))
        (limitCycle α) ≤ α ^ (1 - k) := by
    intro t
    let j : ℕ := Nat.floor ((t : ℝ) / T)
    have hlo : ((j • T_nn : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
      have hf := Nat.floor_le (div_nonneg t.coe_nonneg hT_pos.le)
      have hmul := (le_div_iff₀ hT_pos).mp hf
      simpa [nsmul_eq_mul, T_nn, Real.coe_toNNReal _ hT_pos.le] using hmul
    have hhi : (t : ℝ) ≤ ((j • T_nn : ℝ≥0) : ℝ) + T := by
      have hf := Nat.lt_floor_add_one ((t : ℝ) / T)
      have hmul := (div_lt_iff₀ hT_pos).mp hf
      have hle : (t : ℝ) ≤ ((j : ℝ) + 1) * T := hmul.le
      have heq : ((j • T_nn : ℝ≥0) : ℝ) + T = ((j : ℝ) + 1) * T := by
        simp [nsmul_eq_mul, T_nn, Real.coe_toNNReal _ hT_pos.le]; ring
      linarith
    have hj := hgrid j
    have hwin := (hone (j • T_nn) hj.1 hj.2.1 hj.2.2).2.2.2 (t : ℝ) ⟨hlo, hhi⟩
    simp only [Real.toNNReal_coe] at hwin
    exact ⟨hwin.1, hwin.2.1, hwin.2.2.1⟩
  refine ⟨hall, fun t₀ ↦ ?_⟩
  have hv_win : ∀ s ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T),
      ∫ ω, centeredProcess P X s.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
      ∫ ω, centeredProcess P Y s.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) := fun s _ ↦
    ⟨(hall s.toNNReal).1, (hall s.toNNReal).2.1⟩
  obtain ⟨-, hbarP₀_mem, htrack⟩ := htrack_gen t₀ hv_win (hall t₀).2.2
  set p₀ := planarPt (meanProcess P X t₀) (meanProcess P Y t₀)
  set barP₀ := Metric.nearestPointProj (limitCycle α) p₀
  rw [limitCycle_eq_image_Icc hα1] at hbarP₀_mem
  obtain ⟨τ₀, -, hτ₀⟩ := hbarP₀_mem
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ limitCycleTrajectory α (t + (τ₀ - t₀))
  have hγ_traj : IsDetTrajectory α γ := (isDetTrajectory_limitCycleTrajectory hα1).shift (τ₀ - t₀)
  have hγ_per : Function.Periodic γ T := fun t ↦ by
    dsimp [γ]
    rw [show t + T + (τ₀ - t₀) = (t + (τ₀ - t₀)) + T by ring]
    exact periodic_limitCycleTrajectory hα1 (t + (τ₀ - t₀))
  have hγ_range : Set.range γ = limitCycle α := by
    apply limitCycle_unique hα1
    refine ⟨γ, T, hT_pos, hγ_traj, hγ_per, fun t ↦ ?_, rfl⟩
    have hmem := limitCycleTrajectory_mem_annulus hα1 (t + (τ₀ - t₀))
    intro h0
    change γ t ∈ annulus at hmem
    rw [mem_annulus_iff, h0, norm_zero] at hmem
    norm_num at hmem
  have hγ_eq_det : ∀ t ≥ (t₀ : ℝ), γ t = detTrajectory α barP₀ (t - t₀) := by
    intro t ht
    have hfwd : IsForwardDetTrajectory α (fun s ↦ γ (s + t₀)) :=
      (isForwardDetTrajectory_iff α _).mpr fun s _ ↦ (hγ_traj.shift t₀ s).hasDerivWithinAt
    have h0 : γ (0 + t₀) = barP₀ := by
      dsimp [γ]; rw [show (0 : ℝ) + t₀ + (τ₀ - t₀) = τ₀ by ring]; exact hτ₀
    have heq := eqOn_detTrajectory_of_isForwardDetTrajectory h0 hfwd (sub_nonneg.mpr ht)
    rwa [sub_add_cancel] at heq
  refine ⟨γ, hγ_traj, hγ_range, hγ_per, fun t ht ↦ ?_⟩
  rw [hγ_eq_det t ht.1]
  exact htrack t ht

end

end Papers.arxiv_2604_11134
