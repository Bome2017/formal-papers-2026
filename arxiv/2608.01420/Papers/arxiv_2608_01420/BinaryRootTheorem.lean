module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01420.BinaryDerivative

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Balancing Root Selection and Binary Expansion Theorem

Formalizes Lemma `\label{lem:root}` and Theorem `\label{thm:binary}` (Section 4, lines 200–345,
and Appendix A.2, lines 858–1002) of Ratan Bahadur Thapa, "Local Second-Order Bounds for
Aggregation-Order Variation in Density Fusion" (`arXiv:2608.01420`).

## Main declarations

- `lem_root`: existence, local uniqueness on `(t_0 - η, t_0 + η)`, and convergence `t_ε → t_0`
  of the local balancing root.
- `thm_binary`: asymptotic root expansion `t_ε = t_0 + ε τ(a, b; u_A, u_B) + o(ε)` and fused
  segment density expansion `(1 - t_ε) r^ε + t_ε s^ε = p + ε H_{AB} + ε^2 B_{AB} + o(ε^2)`
  in `‖·‖_{p,∞}`.

## Source correspondence

- `\label{lem:root}` (Section 4, lines 202–238; Appendix A.2, lines 858–961): `lem_root`.
- `\label{thm:binary}` (Section 4, lines 242–344; Appendix A.2, lines 962–1002): `thm_binary`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics

public section

/-! ### Lemma: Existence, Local Uniqueness, and Convergence of Root -/

/-- Lemma: Under `J > 0`, there exist `η > 0` and a punctured neighborhood
of `ε = 0` on which the balancing equation `a D_f(r^ε ‖ p_t^ε) = b D_f(s^ε ‖ p_t^ε)` has a
unique solution `t_ε ∈ (t_0 - η, t_0 + η)`, and every such local branch satisfies `t_ε → t_0`. -/
theorem lem_root {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℝ → ℝ}
    {p hA BA hB BB : Ω → ℝ} {r s : ℝ → Ω → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hr : LocalChartPerturbation μ p hA BA r)
    (hs : LocalChartPerturbation μ p hB BB s)
    (hJ : 0 < quadraticMoment μ p hA hB) :
    ∃ η > 0, η < min (leadingRoot a b) (1 - leadingRoot a b) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        ∃! t ∈ Ioo (leadingRoot a b - η) (leadingRoot a b + η),
          balancingResidual μ f r s a b ε t = 0) ∧
      (∀ t_eps : ℝ → ℝ,
        (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
          t_eps ε ∈ Ioo (leadingRoot a b - η) (leadingRoot a b + η) ∧
            balancingResidual μ f r s a b ε (t_eps ε) = 0) →
        Tendsto t_eps (𝓝[≠] (0 : ℝ)) (𝓝 (leadingRoot a b))) := by
  have hA2 : 0 < coeffA2 f := by
    have h := ((smoothDivergenceGen_iff f).mp hf).2.2.2.2
    rw [coeffA2_def, secondDerivAtOne_def]; linarith
  set t0 := leadingRoot a b
  have ht0_pos : 0 < t0 := leadingRoot_pos ha hb
  have ht0_lt1 : t0 < 1 := leadingRoot_lt_one ha hb
  set m_min := min a b
  have hm_pos : 0 < m_min := lt_min ha hb
  set c := coeffA2 f * quadraticMoment μ p hA hB * m_min
  have hc : 0 < c := by positivity
  have hphi2_deriv_pos : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * c ≤ quadBalancePhi2Deriv μ f p hA hB a b t := by
    intro t ht
    rw [quadBalancePhi2Deriv_def]
    have hlin : m_min ≤ a * t + b * (1 - t) := by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      calc m_min = m_min * t + m_min * (1 - t) := by ring
        _ ≤ a * t + b * (1 - t) :=
            add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1)
              (mul_le_mul_of_nonneg_right (min_le_right _ _) h1t)
    calc 2 * c = (2 * coeffA2 f * quadraticMoment μ p hA hB) * m_min := by dsimp only [c]; ring
      _ ≤ (2 * coeffA2 f * quadraticMoment μ p hA hB) * (a * t + b * (1 - t)) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
  have hphi2_sign : ∀ δ ∈ Ioo (0 : ℝ) (min t0 (1 - t0)),
      quadBalancePhi2 μ f p hA hB a b (t0 - δ) < 0 ∧
        0 < quadBalancePhi2 μ f p hA hB a b (t0 + δ) := by
    intro δ hδ
    have hδ_t0 : δ < t0 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_1t0 : δ < 1 - t0 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hfac : ∀ t : ℝ,
        a * t ^ 2 - b * (1 - t) ^ 2 =
          (t - t0) * (a * (t + t0) + b * (2 - t - t0)) := by
      intro t
      have hsq := leadingRoot_sq_eq ha hb
      change a * t0 ^ 2 = b * (1 - t0) ^ 2 at hsq
      linear_combination hsq
    have hlin_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < a * (t + t0) + b * (2 - t - t0) := by
      intro t ht
      have h1 : 0 < a * t + b * (1 - t) := by
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        calc 0 < min a b := lt_min ha hb
          _ = min a b * t + min a b * (1 - t) := by ring
          _ ≤ a * t + b * (1 - t) :=
              add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1)
                (mul_le_mul_of_nonneg_right (min_le_right _ _) h1t)
      have h2 : 0 < a * t0 + b * (1 - t0) := by
        linarith [mul_pos ha ht0_pos, mul_pos hb (sub_pos.mpr ht0_lt1)]
      linarith
    rw [quadBalancePhi2_def, quadBalancePhi2_def, hfac (t0 - δ), hfac (t0 + δ)]
    have hm_mem : t0 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hδ.1, hδ_t0], by linarith [hδ.1, ht0_lt1]⟩
    have hp_mem : t0 + δ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hδ.1, ht0_pos], by linarith [hδ.1, hδ_1t0]⟩
    constructor
    · refine mul_neg_of_pos_of_neg (by positivity) ?_
      exact mul_neg_of_neg_of_pos (by linarith [hδ.1]) (hlin_pos _ hm_mem)
    · refine mul_pos (by positivity) ?_
      exact mul_pos (by linarith [hδ.1]) (hlin_pos _ hp_mem)
  set η := (1 / 2 : ℝ) * min t0 (1 - t0)
  have hmin_pos : 0 < min t0 (1 - t0) := lt_min ht0_pos (sub_pos.mpr ht0_lt1)
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < min t0 (1 - t0) := by dsimp only [η]; linarith
  have hex_uniq_on : ∀ δ ∈ Ioo (0 : ℝ) (min t0 (1 - t0)),
      ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        ∃! t ∈ Ioo (t0 - δ) (t0 + δ), balancingResidual μ f r s a b ε t = 0 := by
    intro δ hδ
    have hδ_t0 : δ < t0 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_1t0 : δ < 1 - t0 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    obtain ⟨hneg_p2, hpos_p2⟩ := hphi2_sign δ hδ
    set v_lo := -quadBalancePhi2 μ f p hA hB a b (t0 - δ)
    set v_hi := quadBalancePhi2 μ f p hA hB a b (t0 + δ)
    have hv_lo : 0 < v_lo := neg_pos.mpr hneg_p2
    have hv_hi : 0 < v_hi := hpos_p2
    set B3 := |cubicBalancePhi3 μ f p hA hB BA BB a b (t0 - δ)| +
      |cubicBalancePhi3 μ f p hA hB BA BB a b (t0 + δ)| + 1
    have hB3 : 0 < B3 := by positivity
    set η_res := (1 / 2 : ℝ) * min v_lo v_hi
    have hη_res : 0 < η_res := by positivity
    have hε_small : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ min 1 (η_res / (2 * B3)) := by
      have h := Metric.ball_mem_nhds (0 : ℝ)
        (lt_min zero_lt_one (by positivity : 0 < η_res / (2 * B3)))
      filter_upwards [h] with ε hε
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
      exact le_of_lt hε
    have hev_nhds : ∀ᶠ ε in 𝓝 (0 : ℝ),
        (∀ t ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (balancingResidual μ f r s a b ε)
            (balancingResidualDeriv μ f r s a b ε t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          |balancingResidualDeriv μ f r s a b ε t -
            ε ^ 2 * quadBalancePhi2Deriv μ f p hA hB a b t| ≤ c * |ε| ^ 2) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          |balancingResidual μ f r s a b ε t -
            (ε ^ 2 * quadBalancePhi2 μ f p hA hB a b t +
              ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b t)| ≤ (η_res / 2) * |ε| ^ 3) ∧
        |ε| ≤ min 1 (η_res / (2 * B3)) :=
      (hasDerivAt_balancingResidual a b hp hf hr hs).and
        ((deriv_balancingResidual_asymptotic a b hp hf hr hs c hc).and
          ((balancingResidual_asymptotic a b hp hf hr hs (η_res / 2) (half_pos hη_res)).and
            hε_small))
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hev_nhds] with ε ⟨hder, hder_asymp, hres_asymp, hε_le⟩ hε_ne
    have hε_pos : 0 < |ε| := abs_pos.mpr hε_ne
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε_ne
    have hε1 : |ε| ≤ 1 := hε_le.trans (min_le_left _ _)
    have hε_B3 : |ε| ≤ η_res / (2 * B3) := hε_le.trans (min_le_right _ _)
    have hsub_Ioo : Icc (t0 - δ) (t0 + δ) ⊆ Ioo (0 : ℝ) 1 := by
      intro t ht; constructor <;> linarith [ht.1, ht.2]
    have hsub_Icc : Icc (t0 - δ) (t0 + δ) ⊆ Icc (0 : ℝ) 1 :=
      hsub_Ioo.trans Ioo_subset_Icc_self
    have hcont : ContinuousOn (balancingResidual μ f r s a b ε) (Icc (t0 - δ) (t0 + δ)) := by
      intro t ht
      exact (hder t (hsub_Ioo ht)).continuousAt.continuousWithinAt
    have hderiv_pos_on : ∀ t ∈ Icc (t0 - δ) (t0 + δ),
        0 < balancingResidualDeriv μ f r s a b ε t := by
      intro t ht
      have h1 := (abs_le.mp (hder_asymp t (hsub_Icc ht))).1
      have h2 := hphi2_deriv_pos t (hsub_Icc ht)
      rw [sq_abs] at h1
      nlinarith [hε2_pos]
    have hlo_mem : t0 - δ ∈ Icc (0 : ℝ) 1 := hsub_Icc (left_mem_Icc.mpr (by linarith [hδ.1]))
    have hhi_mem : t0 + δ ∈ Icc (0 : ℝ) 1 := hsub_Icc (right_mem_Icc.mpr (by linarith [hδ.1]))
    have hval_lo : balancingResidual μ f r s a b ε (t0 - δ) < 0 := by
      have h1 := (abs_le.mp (hres_asymp (t0 - δ) hlo_mem)).2
      have h3 : |ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t0 - δ)| ≤
          (η_res / 2) * ε ^ 2 := by
        rw [abs_mul, abs_pow, ← sq_abs]
        calc |ε| ^ 3 * |cubicBalancePhi3 μ f p hA hB BA BB a b (t0 - δ)|
            = |ε| ^ 2 * (|ε| * |cubicBalancePhi3 μ f p hA hB BA BB a b (t0 - δ)|) := by ring
          _ ≤ |ε| ^ 2 * ((η_res / (2 * B3)) * B3) := by
              gcongr
              dsimp only [B3]
              linarith [abs_nonneg (cubicBalancePhi3 μ f p hA hB BA BB a b (t0 + δ))]
          _ = (η_res / 2) * |ε| ^ 2 := by field_simp [ne_of_gt hB3]
      have h3' : ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t0 - δ) ≤
          (ε ^ 2 * η_res) / 2 := by
        linarith [(abs_le.mp h3).2, show (η_res / 2) * ε ^ 2 = (ε ^ 2 * η_res) / 2 by ring]
      have hrem : (η_res / 2) * |ε| ^ 3 ≤ (ε ^ 2 * η_res) / 2 := by
        calc (η_res / 2) * |ε| ^ 3 = (η_res / 2) * (|ε| ^ 2 * |ε|) := by ring
          _ ≤ (η_res / 2) * (|ε| ^ 2 * 1) := by gcongr
          _ = (ε ^ 2 * η_res) / 2 := by rw [sq_abs]; ring
      have hv : η_res < v_lo := by
        dsimp only [η_res]; linarith [min_le_left v_lo v_hi]
      have hv_eps : ε ^ 2 * η_res < ε ^ 2 * v_lo :=
        mul_lt_mul_of_pos_left hv hε2_pos
      have hp2_eq : quadBalancePhi2 μ f p hA hB a b (t0 - δ) = -v_lo := by
        dsimp only [v_lo]; ring
      rw [hp2_eq] at h1
      have h1' : balancingResidual μ f r s a b ε (t0 - δ) + ε ^ 2 * v_lo -
          ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t0 - δ) ≤
          (ε ^ 2 * η_res) / 2 := by
        linarith [show ε ^ 2 * -v_lo = -(ε ^ 2 * v_lo) by ring]
      linarith
    have hval_hi : 0 < balancingResidual μ f r s a b ε (t0 + δ) := by
      have h1 := (abs_le.mp (hres_asymp (t0 + δ) hhi_mem)).1
      have h3 : |ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t0 + δ)| ≤
          (η_res / 2) * ε ^ 2 := by
        rw [abs_mul, abs_pow, ← sq_abs]
        calc |ε| ^ 3 * |cubicBalancePhi3 μ f p hA hB BA BB a b (t0 + δ)|
            = |ε| ^ 2 * (|ε| * |cubicBalancePhi3 μ f p hA hB BA BB a b (t0 + δ)|) := by ring
          _ ≤ |ε| ^ 2 * ((η_res / (2 * B3)) * B3) := by
              gcongr
              dsimp only [B3]
              linarith [abs_nonneg (cubicBalancePhi3 μ f p hA hB BA BB a b (t0 - δ))]
          _ = (η_res / 2) * |ε| ^ 2 := by field_simp [ne_of_gt hB3]
      have h3' : -((ε ^ 2 * η_res) / 2) ≤
          ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t0 + δ) := by
        linarith [(abs_le.mp h3).1, show (η_res / 2) * ε ^ 2 = (ε ^ 2 * η_res) / 2 by ring]
      have hrem : (η_res / 2) * |ε| ^ 3 ≤ (ε ^ 2 * η_res) / 2 := by
        calc (η_res / 2) * |ε| ^ 3 = (η_res / 2) * (|ε| ^ 2 * |ε|) := by ring
          _ ≤ (η_res / 2) * (|ε| ^ 2 * 1) := by gcongr
          _ = (ε ^ 2 * η_res) / 2 := by rw [sq_abs]; ring
      have hv : η_res < v_hi := by
        dsimp only [η_res]; linarith [min_le_right v_lo v_hi]
      have hv_eps : ε ^ 2 * η_res < ε ^ 2 * v_hi :=
        mul_lt_mul_of_pos_left hv hε2_pos
      have hp2_eq : quadBalancePhi2 μ f p hA hB a b (t0 + δ) = v_hi := rfl
      rw [hp2_eq] at h1
      have h1' : -((ε ^ 2 * η_res) / 2) ≤ balancingResidual μ f r s a b ε (t0 + δ) -
          ε ^ 2 * v_hi - ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t0 + δ) := by
        linarith
      linarith
    have hivt := intermediate_value_Icc (by linarith [hδ.1] : t0 - δ ≤ t0 + δ) hcont
    have hzero_mem : (0 : ℝ) ∈ Icc (balancingResidual μ f r s a b ε (t0 - δ))
        (balancingResidual μ f r s a b ε (t0 + δ)) := ⟨le_of_lt hval_lo, le_of_lt hval_hi⟩
    obtain ⟨t_star, ht_mem, ht_eq⟩ := hivt hzero_mem
    have ht_Ioo : t_star ∈ Ioo (t0 - δ) (t0 + δ) := by
      refine ⟨lt_of_le_of_ne ht_mem.1 ?_, lt_of_le_of_ne ht_mem.2 ?_⟩
      · intro h; subst h; linarith
      · intro h; subst h; linarith
    have huniq_pair : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (t0 - δ) (t0 + δ) → t₂ ∈ Ioo (t0 - δ) (t0 + δ) →
        t₁ < t₂ → balancingResidual μ f r s a b ε t₁ = 0 →
        balancingResidual μ f r s a b ε t₂ = 0 → False := by
      intro t₁ t₂ ht₁ ht₂ hlt h01 h02
      have hsub12 : Icc t₁ t₂ ⊆ Icc (t0 - δ) (t0 + δ) :=
        Icc_subset_Icc (le_of_lt ht₁.1) (le_of_lt ht₂.2)
      set M_sup := ε ^ 2 * (2 * coeffA2 f * quadraticMoment μ p hA hB * (a + b) + c) + 1
      have hM_sup : 0 < M_sup := by positivity
      have hderiv_bounds : ∀ x ∈ Icc t₁ t₂,
          c * ε ^ 2 ≤ balancingResidualDeriv μ f r s a b ε x ∧
            balancingResidualDeriv μ f r s a b ε x ≤ M_sup := by
        intro x hx
        have hx_sub := hsub_Icc (hsub12 hx)
        have h1 := abs_le.mp (hder_asymp x hx_sub)
        have h2 := hphi2_deriv_pos x hx_sub
        rw [sq_abs] at h1
        have hphi2_ub : quadBalancePhi2Deriv μ f p hA hB a b x ≤
            2 * coeffA2 f * quadraticMoment μ p hA hB * (a + b) := by
          rw [quadBalancePhi2Deriv_def]
          have hlin_ub : a * x + b * (1 - x) ≤ a + b := by
            have ha_x : a * x ≤ a * 1 := mul_le_mul_of_nonneg_left hx_sub.2 (le_of_lt ha)
            have hb_x : b * (1 - x) ≤ b * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [hx_sub.1]) (le_of_lt hb)
            linarith
          exact mul_le_mul_of_nonneg_left hlin_ub (by positivity)
        constructor
        · nlinarith [hε2_pos]
        · dsimp only [M_sup]; nlinarith [hε2_pos]
      let h_fn : ℝ → ℝ := fun x ↦ x - M_sup⁻¹ * balancingResidual μ f r s a b ε x
      have hh_deriv : ∀ x ∈ Icc t₁ t₂,
          HasDerivWithinAt h_fn (1 - M_sup⁻¹ * balancingResidualDeriv μ f r s a b ε x)
            (Icc t₁ t₂) x := by
        intro x hx
        have hd := (hder x (hsub_Ioo (hsub12 hx))).hasDerivWithinAt (s := Icc t₁ t₂)
        exact (hasDerivWithinAt_id x (Icc t₁ t₂)).sub (hd.const_mul M_sup⁻¹)
      have hh_norm : ∀ x ∈ Icc t₁ t₂,
          ‖1 - M_sup⁻¹ * balancingResidualDeriv μ f r s a b ε x‖ ≤ 1 - M_sup⁻¹ * (c * ε ^ 2) := by
        intro x hx
        obtain ⟨hlo, hhi⟩ := hderiv_bounds x hx
        rw [Real.norm_eq_abs, abs_le]
        have hle1 : M_sup⁻¹ * balancingResidualDeriv μ f r s a b ε x ≤ 1 := by
          have hmul := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr (le_of_lt hM_sup))
          rwa [inv_mul_cancel₀ (ne_of_gt hM_sup)] at hmul
        have hlo1 : M_sup⁻¹ * (c * ε ^ 2) ≤ M_sup⁻¹ * balancingResidualDeriv μ f r s a b ε x :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (le_of_lt hM_sup))
        have hle2 : M_sup⁻¹ * (c * ε ^ 2) ≤ 1 := hlo1.trans hle1
        constructor <;> linarith
      have hmvt := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
        hh_deriv hh_norm (left_mem_Icc.mpr (le_of_lt hlt)) (right_mem_Icc.mpr (le_of_lt hlt))
      have hh1 : h_fn t₁ = t₁ := by simp [h_fn, h01]
      have hh2 : h_fn t₂ = t₂ := by simp [h_fn, h02]
      rw [hh1, hh2, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] at hmvt
      have hpos_step : 0 < M_sup⁻¹ * (c * ε ^ 2) * (t₂ - t₁) := by
        have h1 : 0 < M_sup⁻¹ * (c * ε ^ 2) := by positivity
        exact mul_pos h1 (sub_pos.mpr hlt)
      nlinarith
    refine ⟨t_star, ⟨ht_Ioo, ht_eq⟩, ?_⟩
    intro t' ⟨ht'_Ioo, ht'_eq⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact huniq_pair t' t_star ht'_Ioo ht_Ioo hlt ht'_eq ht_eq
    · exact huniq_pair t_star t' ht_Ioo ht'_Ioo hgt ht_eq ht'_eq
  refine ⟨η, hη_pos, hη_lt, hex_uniq_on η ⟨hη_pos, hη_lt⟩, ?_⟩
  intro t_eps ht_root
  rw [Metric.tendsto_nhds]
  intro r_tol hr_tol
  set δ := min (r_tol / 2) (η / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_tol) (half_pos hη_pos)
  have hδ_lt_η : δ < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
  have hδ_mem : δ ∈ Ioo (0 : ℝ) (min t0 (1 - t0)) := ⟨hδ_pos, lt_trans hδ_lt_η hη_lt⟩
  filter_upwards [ht_root, hex_uniq_on η ⟨hη_pos, hη_lt⟩, hex_uniq_on δ hδ_mem] with
    ε ⟨ht_in_η, ht_eq_0⟩ ⟨t_η, _, ht_η_uniq⟩ ⟨t_δ, ⟨ht_δ_in, ht_δ_eq⟩, _⟩
  have ht_δ_in_η : t_δ ∈ Ioo (t0 - η) (t0 + η) :=
    ⟨by linarith [ht_δ_in.1], by linarith [ht_δ_in.2]⟩
  have h1 : t_eps ε = t_η := ht_η_uniq (t_eps ε) ⟨ht_in_η, ht_eq_0⟩
  have h2 : t_δ = t_η := ht_η_uniq t_δ ⟨ht_δ_in_η, ht_δ_eq⟩
  have ht_in_δ : t_eps ε ∈ Ioo (t0 - δ) (t0 + δ) := by rwa [h1, ← h2]
  rw [Real.dist_eq, abs_lt]
  have hδ_r : δ < r_tol := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_tol)
  constructor <;> linarith [ht_in_δ.1, ht_in_δ.2]

/-! ### Theorem: Root Expansion and Fused Segment Expansion -/

/-- Theorem: For endpoint weights `a, b > 0` and nondegenerate quadratic
contrast `J > 0`, the local balancing root satisfies `t_ε = t_0 + ε τ(a, b; u_A, u_B) + o(ε)`
and the fused segment density satisfies
`(1 - t_ε) r^ε + t_ε s^ε = p + ε H_{AB} + ε^2 B_{AB} + o(ε^2)` in `‖·‖_{p,∞}`. -/
theorem thm_binary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℝ → ℝ}
    {p hA BA hB BB : Ω → ℝ} {r s : ℝ → Ω → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hr : LocalChartPerturbation μ p hA BA r)
    (hs : LocalChartPerturbation μ p hB BB s)
    (hJ : 0 < quadraticMoment μ p hA hB)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < min (leadingRoot a b) (1 - leadingRoot a b))
    {t_eps : ℝ → ℝ}
    (ht_root : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      t_eps ε ∈ Ioo (leadingRoot a b - η) (leadingRoot a b + η) ∧
        balancingResidual μ f r s a b ε (t_eps ε) = 0)
    (ht_tendsto : Tendsto t_eps (𝓝[≠] (0 : ℝ)) (𝓝 (leadingRoot a b))) :
    ((fun ε ↦ t_eps ε - (leadingRoot a b + ε * tauCoeff μ f p a b hA hB)) =o[𝓝[≠] (0 : ℝ)]
      (fun ε ↦ ε)) ∧
    ((∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      PInfBounded μ p (fun ω ↦ segmentDensity (r ε) (s ε) (t_eps ε) ω -
        (p ω + ε * firstOrderMerge a b hA hB ω +
          ε ^ 2 * secondOrderMerge μ f p a b hA hB BA BB ω))) ∧
     (fun ε ↦ pInfNorm μ p (fun ω ↦ segmentDensity (r ε) (s ε) (t_eps ε) ω -
        (p ω + ε * firstOrderMerge a b hA hB ω +
          ε ^ 2 * secondOrderMerge μ f p a b hA hB BA BB ω))) =o[𝓝[≠] (0 : ℝ)]
      (fun ε ↦ ε ^ 2)) := by
  have hA2 : 0 < coeffA2 f := by
    have h := ((smoothDivergenceGen_iff f).mp hf).2.2.2.2
    rw [coeffA2_def, secondDerivAtOne_def]; linarith
  set t0 := leadingRoot a b
  have ht0_pos : 0 < t0 := leadingRoot_pos ha hb
  have ht0_lt1 : t0 < 1 := leadingRoot_lt_one ha hb
  set m_min := min a b
  have hm_pos : 0 < m_min := lt_min ha hb
  set c0 := 2 * coeffA2 f * quadraticMoment μ p hA hB * m_min
  have hc0 : 0 < c0 := by positivity
  set d0 := quadBalancePhi2Deriv μ f p hA hB a b t0
  have hd0 : 0 < d0 := by
    dsimp only [d0]
    rw [quadBalancePhi2Deriv_def]
    have hlin : 0 < a * t0 + b * (1 - t0) := by
      linarith [mul_pos ha ht0_pos, mul_pos hb (sub_pos.mpr ht0_lt1)]
    positivity
  have hphi2_lb : ∀ t ∈ Icc (0 : ℝ) 1,
      c0 * |t - t0| ≤ |quadBalancePhi2 μ f p hA hB a b t| := by
    intro t ht
    have hfac : a * t ^ 2 - b * (1 - t) ^ 2 =
        (t - t0) * (a * (t + t0) + b * (2 - t - t0)) := by
      have hsq := leadingRoot_sq_eq ha hb
      change a * t0 ^ 2 = b * (1 - t0) ^ 2 at hsq
      linear_combination hsq
    have hlin : 2 * m_min ≤ a * (t + t0) + b * (2 - t - t0) := by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have h1t0 : 0 ≤ 1 - t0 := sub_nonneg.mpr (le_of_lt ht0_lt1)
      have ha1 : m_min * t ≤ a * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1
      have hb1 : m_min * (1 - t) ≤ b * (1 - t) := mul_le_mul_of_nonneg_right (min_le_right _ _) h1t
      have ha2 : m_min * t0 ≤ a * t0 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt ht0_pos)
      have hb2 : m_min * (1 - t0) ≤ b * (1 - t0) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) h1t0
      linarith
    rw [quadBalancePhi2_def, hfac, abs_mul,
      abs_of_pos (by positivity : 0 < coeffA2 f * quadraticMoment μ p hA hB),
      abs_mul, abs_of_pos (by linarith : 0 < a * (t + t0) + b * (2 - t - t0))]
    calc c0 * |t - t0| = (coeffA2 f * quadraticMoment μ p hA hB * (2 * m_min)) * |t - t0| := by
          dsimp only [c0]; ring
      _ ≤ (coeffA2 f * quadraticMoment μ p hA hB *
            (a * (t + t0) + b * (2 - t - t0))) * |t - t0| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlin (by positivity)) (abs_nonneg _)
      _ = coeffA2 f * quadraticMoment μ p hA hB *
            (|t - t0| * (a * (t + t0) + b * (2 - t - t0))) := by ring
  have hphi2_quad : ∀ t : ℝ,
      |quadBalancePhi2 μ f p hA hB a b t - d0 * (t - t0)| ≤
        coeffA2 f * quadraticMoment μ p hA hB * (|a| + |b|) * (t - t0) ^ 2 := by
    intro t
    have hfac : a * t ^ 2 - b * (1 - t) ^ 2 - 2 * (a * t0 + b * (1 - t0)) * (t - t0) =
        (a - b) * (t - t0) ^ 2 := by
      have hsq := leadingRoot_sq_eq ha hb
      change a * t0 ^ 2 = b * (1 - t0) ^ 2 at hsq
      linear_combination hsq
    have heq : quadBalancePhi2 μ f p hA hB a b t - d0 * (t - t0) =
        coeffA2 f * quadraticMoment μ p hA hB * ((a - b) * (t - t0) ^ 2) := by
      rw [quadBalancePhi2_def]; dsimp only [d0]; rw [quadBalancePhi2Deriv_def]
      linear_combination (coeffA2 f * quadraticMoment μ p hA hB) * hfac
    rw [heq, abs_mul,
      abs_of_pos (by positivity : 0 < coeffA2 f * quadraticMoment μ p hA hB),
      abs_mul, abs_pow]
    calc coeffA2 f * quadraticMoment μ p hA hB * (|a - b| * |t - t0| ^ 2)
        ≤ coeffA2 f * quadraticMoment μ p hA hB * ((|a| + |b|) * |t - t0| ^ 2) := by
          gcongr; exact abs_sub _ _
      _ = coeffA2 f * quadraticMoment μ p hA hB * (|a| + |b|) * (t - t0) ^ 2 := by
          rw [sq_abs]; ring
  set C3 := |cubicBalancePhi3 μ f p hA hB BA BB a b t0| + 2
  have hC3 : 0 < C3 := by positivity
  set C_root := C3 / c0
  have hC_root : 0 < C_root := by positivity
  have hcont_phi3 : Continuous (cubicBalancePhi3 μ f p hA hB BA BB a b) := by
    have hr' := hr; have hs' := hs
    rw [localChartPerturbation_iff] at hr' hs'
    exact continuous_cubicBalancePhi3 f BA BB a b hp hr'.1 hs'.1
  have hphi3_near : ∀ δ > 0, ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      |cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε) -
        cubicBalancePhi3 μ f p hA hB BA BB a b t0| ≤ δ := by
    intro δ hδ
    have h1 := (hcont_phi3.continuousAt.tendsto.comp ht_tendsto).eventually
      (Metric.ball_mem_nhds _ hδ)
    filter_upwards [h1] with ε hε
    rw [Function.comp_apply, Real.dist_eq] at hε
    exact le_of_lt hε
  have h_bigO : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |t_eps ε - t0| ≤ C_root * |ε| := by
    rw [eventually_nhdsWithin_iff] at ht_root ⊢
    filter_upwards [ht_root, balancingResidual_asymptotic a b hp hf hr hs 1 zero_lt_one,
      eventually_nhdsWithin_iff.mp (hphi3_near 1 zero_lt_one)] with
      ε hroot hres hphi3 hε_ne
    obtain ⟨ht_in, ht_eq⟩ := hroot hε_ne
    have hphi3' := hphi3 hε_ne
    have hη_t0 : η < t0 := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hη_1t0 : η < 1 - t0 := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have ht_Icc : t_eps ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩
    have h1 := hres (t_eps ε) ht_Icc
    rw [ht_eq, zero_sub, abs_neg, one_mul] at h1
    have hphi3_bd : |cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε)| ≤ C3 - 1 := by
      have := abs_sub_abs_le_abs_sub
        (cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε))
        (cubicBalancePhi3 μ f p hA hB BA BB a b t0)
      dsimp only [C3]; linarith
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε_ne
    have h2 : ε ^ 2 * |quadBalancePhi2 μ f p hA hB a b (t_eps ε)| ≤ ε ^ 2 * (C3 * |ε|) := by
      have htri : |ε ^ 2 * quadBalancePhi2 μ f p hA hB a b (t_eps ε)| ≤
          |ε ^ 2 * quadBalancePhi2 μ f p hA hB a b (t_eps ε) +
            ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε)| +
          |ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε)| := by
        calc |ε ^ 2 * quadBalancePhi2 μ f p hA hB a b (t_eps ε)|
            = |(ε ^ 2 * quadBalancePhi2 μ f p hA hB a b (t_eps ε) +
                ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε)) -
                ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      rw [abs_mul, abs_pow, sq_abs, abs_mul, abs_pow] at htri
      have h3 : |ε| ^ 3 = ε ^ 2 * |ε| := by rw [← sq_abs]; ring
      rw [h3] at h1 htri
      calc ε ^ 2 * |quadBalancePhi2 μ f p hA hB a b (t_eps ε)|
          ≤ ε ^ 2 * |ε| + ε ^ 2 * |ε| * |cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε)| := by
            linarith
        _ ≤ ε ^ 2 * |ε| + ε ^ 2 * |ε| * (C3 - 1) := by gcongr
        _ = ε ^ 2 * (C3 * |ε|) := by ring
    have h3 : |quadBalancePhi2 μ f p hA hB a b (t_eps ε)| ≤ C3 * |ε| :=
      le_of_mul_le_mul_left h2 hε2_pos
    have h4 : c0 * |t_eps ε - t0| ≤ C3 * |ε| := (hphi2_lb (t_eps ε) ht_Icc).trans h3
    dsimp only [C_root]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    linarith
  have htau_eq : tauCoeff μ f p a b hA hB =
      -cubicBalancePhi3 μ f p hA hB BA BB a b t0 / d0 := by
    rw [cubicBalancePhi3_leadingRoot μ f p hA hB BA BB ha hb, tauCoeff_def]
    dsimp only [d0, t0]
    rw [quadBalancePhi2Deriv_def]
    ring
  have hroot_o : (fun ε ↦ t_eps ε - (t0 + ε * tauCoeff μ f p a b hA hB)) =o[𝓝[≠] (0 : ℝ)]
      (fun ε ↦ ε) := by
    rw [Asymptotics.isLittleO_iff]
    intro c_tol hc_tol
    rw [htau_eq]
    set C_q := coeffA2 f * quadraticMoment μ p hA hB * (|a| + |b|) * C_root ^ 2 + 1
    have hC_q : 0 < C_q := by positivity
    set η_1 := min (c_tol * d0 / 3) 1
    have hη_1 : 0 < η_1 := lt_min (by positivity) zero_lt_one
    set η_3 := c_tol * d0 / 3
    have hη_3 : 0 < η_3 := by positivity
    have hε_small : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ (c_tol * d0 / 3) / C_q := by
      have h := Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < (c_tol * d0 / 3) / C_q)
      filter_upwards [h] with ε hε
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
      exact le_of_lt hε
    rw [eventually_nhdsWithin_iff] at ht_root h_bigO ⊢
    filter_upwards [ht_root, h_bigO,
      balancingResidual_asymptotic a b hp hf hr hs η_1 hη_1,
      eventually_nhdsWithin_iff.mp (hphi3_near η_3 hη_3), hε_small] with
      ε hroot hbig hres hphi3 hε_le hε_ne
    obtain ⟨ht_in, ht_eq⟩ := hroot hε_ne
    have hbig' := hbig hε_ne
    have hphi3' := hphi3 hε_ne
    have hη_t0 : η < t0 := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hη_1t0 : η < 1 - t0 := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have ht_Icc : t_eps ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩
    have h1 := hres (t_eps ε) ht_Icc
    rw [ht_eq, zero_sub, abs_neg] at h1
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε_ne
    have hd0_ne : d0 ≠ 0 := ne_of_gt hd0
    have hmul_id : d0 * ε ^ 2 *
        (t_eps ε - (t0 + ε * (-cubicBalancePhi3 μ f p hA hB BA BB a b t0 / d0))) =
        ε ^ 2 * (d0 * (t_eps ε - t0) - quadBalancePhi2 μ f p hA hB a b (t_eps ε)) +
        (ε ^ 2 * quadBalancePhi2 μ f p hA hB a b (t_eps ε) +
          ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε)) -
        ε ^ 3 * (cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε) -
          cubicBalancePhi3 μ f p hA hB BA BB a b t0) := by
      field_simp [hd0_ne]; ring
    have hb1 : |ε ^ 2 * (d0 * (t_eps ε - t0) - quadBalancePhi2 μ f p hA hB a b (t_eps ε))| ≤
        (c_tol * d0 / 3) * (ε ^ 2 * |ε|) := by
      rw [abs_mul, abs_pow, sq_abs, abs_sub_comm]
      have hq := (hphi2_quad (t_eps ε)).trans (by
        have hsq : (t_eps ε - t0) ^ 2 ≤ (C_root * |ε|) ^ 2 := by
          rw [← sq_abs (t_eps ε - t0)]; gcongr
        calc coeffA2 f * quadraticMoment μ p hA hB * (|a| + |b|) * (t_eps ε - t0) ^ 2
            ≤ coeffA2 f * quadraticMoment μ p hA hB * (|a| + |b|) * (C_root * |ε|) ^ 2 := by
              gcongr
          _ = (coeffA2 f * quadraticMoment μ p hA hB * (|a| + |b|) * C_root ^ 2) * ε ^ 2 := by
              rw [mul_pow, sq_abs]; ring
          _ ≤ C_q * ε ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              dsimp only [C_q]; linarith)
      calc ε ^ 2 * |quadBalancePhi2 μ f p hA hB a b (t_eps ε) - d0 * (t_eps ε - t0)|
          ≤ ε ^ 2 * (C_q * ε ^ 2) := by gcongr
        _ = ε ^ 2 * (C_q * |ε| * |ε|) := by rw [← sq_abs]; ring
        _ ≤ ε ^ 2 * (C_q * ((c_tol * d0 / 3) / C_q) * |ε|) := by gcongr
        _ = (c_tol * d0 / 3) * (ε ^ 2 * |ε|) := by field_simp [ne_of_gt hC_q]
    have hb2 : |ε ^ 2 * quadBalancePhi2 μ f p hA hB a b (t_eps ε) +
        ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε)| ≤
        (c_tol * d0 / 3) * (ε ^ 2 * |ε|) := by
      have h3 : |ε| ^ 3 = ε ^ 2 * |ε| := by rw [← sq_abs]; ring
      rw [h3] at h1
      calc _ ≤ η_1 * (ε ^ 2 * |ε|) := h1
        _ ≤ (c_tol * d0 / 3) * (ε ^ 2 * |ε|) := by gcongr; exact min_le_left _ _
    have hb3 : |ε ^ 3 * (cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε) -
        cubicBalancePhi3 μ f p hA hB BA BB a b t0)| ≤
        (c_tol * d0 / 3) * (ε ^ 2 * |ε|) := by
      rw [abs_mul, abs_pow, show |ε| ^ 3 = ε ^ 2 * |ε| by rw [← sq_abs]; ring]
      calc ε ^ 2 * |ε| * |cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε) -
            cubicBalancePhi3 μ f p hA hB BA BB a b t0|
          ≤ ε ^ 2 * |ε| * η_3 := by gcongr
        _ = (c_tol * d0 / 3) * (ε ^ 2 * |ε|) := by simp [η_3]; ring
    have htot : |d0 * ε ^ 2 *
        (t_eps ε - (t0 + ε * (-cubicBalancePhi3 μ f p hA hB BA BB a b t0 / d0)))| ≤
        (d0 * ε ^ 2) * (c_tol * |ε|) := by
      rw [hmul_id]
      calc _ ≤ |ε ^ 2 * (d0 * (t_eps ε - t0) - quadBalancePhi2 μ f p hA hB a b (t_eps ε)) +
              (ε ^ 2 * quadBalancePhi2 μ f p hA hB a b (t_eps ε) +
                ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε))| +
            |ε ^ 3 * (cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε) -
              cubicBalancePhi3 μ f p hA hB BA BB a b t0)| := abs_sub _ _
        _ ≤ |ε ^ 2 * (d0 * (t_eps ε - t0) - quadBalancePhi2 μ f p hA hB a b (t_eps ε))| +
            |ε ^ 2 * quadBalancePhi2 μ f p hA hB a b (t_eps ε) +
              ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε)| +
            |ε ^ 3 * (cubicBalancePhi3 μ f p hA hB BA BB a b (t_eps ε) -
              cubicBalancePhi3 μ f p hA hB BA BB a b t0)| := by gcongr; exact abs_add_le _ _
        _ ≤ (c_tol * d0 / 3) * (ε ^ 2 * |ε|) + (c_tol * d0 / 3) * (ε ^ 2 * |ε|) +
              (c_tol * d0 / 3) * (ε ^ 2 * |ε|) := by linarith
        _ = (d0 * ε ^ 2) * (c_tol * |ε|) := by ring
    rw [abs_mul, abs_of_pos (by positivity : 0 < d0 * ε ^ 2)] at htot
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_of_mul_le_mul_left htot (by positivity)
  refine ⟨hroot_o, ?_⟩
  let rem : ℝ → Ω → ℝ := fun ε ω ↦
    segmentDensity (r ε) (s ε) (t_eps ε) ω -
      (p ω + ε * firstOrderMerge a b hA hB ω +
        ε ^ 2 * secondOrderMerge μ f p a b hA hB BA BB ω)
  have hrem_decomp : ∀ ε ω, rem ε ω =
      (1 - t_eps ε) * (r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)) +
      t_eps ε * (s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω)) +
      ε * (t_eps ε - (t0 + ε * tauCoeff μ f p a b hA hB)) * (hB ω - hA ω) +
      ε ^ 2 * (t_eps ε - t0) * (BB ω - BA ω) := by
    intro ε ω
    simp only [rem, segmentDensity_apply, firstOrderMerge_apply, secondOrderMerge_apply, t0]
    ring
  have hr' := hr; have hs' := hs; have hp' := hp
  rw [localChartPerturbation_iff, pInfLittleO2_iff] at hr' hs'
  rw [probDensity_iff] at hp'
  obtain ⟨hhA_b, hBA_b, _, _, hr_meas, hr_rem_b, hr_rem_o⟩ := hr'
  obtain ⟨hhB_b, hBB_b, _, _, hs_meas, hs_rem_b, hs_rem_o⟩ := hs'
  have hhA := hhA_b; have hBA := hBA_b; have hhB := hhB_b; have hBB := hBB_b
  rw [pInfBounded_iff] at hhA hBA hhB hBB
  have hrem_meas : ∀ ε, Measurable (rem ε) := by
    intro ε
    have heq : rem ε = fun ω ↦
        (1 - t_eps ε) * r ε ω + t_eps ε * s ε ω -
          (p ω + ε * ((1 - leadingRoot a b) * hA ω + leadingRoot a b * hB ω) +
            ε ^ 2 * ((1 - leadingRoot a b) * BA ω + leadingRoot a b * BB ω +
              tauCoeff μ f p a b hA hB * (hB ω - hA ω))) := by
      ext ω; simp only [rem, segmentDensity_apply, firstOrderMerge_apply, secondOrderMerge_apply]
    rw [heq]
    exact ((measurable_const.mul (hr_meas ε)).add (measurable_const.mul (hs_meas ε))).sub
      ((hp'.1.add (measurable_const.mul ((measurable_const.mul hhA.1).add
        (measurable_const.mul hhB.1)))).add (measurable_const.mul
          (((measurable_const.mul hBA.1).add (measurable_const.mul hBB.1)).add
            (measurable_const.mul (hhB.1.sub hhA.1)))))
  set M_h := pInfNorm μ p hB + pInfNorm μ p hA + 1
  have hM_h : 0 < M_h := by linarith [pInfNorm_nonneg μ p hB, pInfNorm_nonneg μ p hA]
  set M_B := pInfNorm μ p BB + pInfNorm μ p BA + 1
  have hM_B : 0 < M_B := by linarith [pInfNorm_nonneg μ p BB, pInfNorm_nonneg μ p BA]
  have hrem_bound : ∀ δ > 0, ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      PInfBounded μ p (rem ε) ∧ pInfNorm μ p (rem ε) ≤ δ * ε ^ 2 := by
    intro δ hδ
    have hη_t0 : η < t0 := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hη_1t0 : η < 1 - t0 := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hε_small : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ (δ / 4) / (C_root * M_B) := by
      have h := Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < (δ / 4) / (C_root * M_B))
      filter_upwards [h] with ε hε
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
      exact le_of_lt hε
    rw [eventually_nhdsWithin_iff] at ht_root h_bigO ⊢
    filter_upwards [ht_root, h_bigO, hr_rem_b, hr_rem_o.bound (by positivity : 0 < δ / 4),
      hs_rem_b, hs_rem_o.bound (by positivity : 0 < δ / 4),
      eventually_nhdsWithin_iff.mp (hroot_o.bound (by positivity : 0 < (δ / 4) / M_h)),
      hε_small] with ε hroot hbig hrb hro hsb hso hto hε_le hε_ne
    obtain ⟨ht_in, _⟩ := hroot hε_ne
    have hbig' := hbig hε_ne
    have hto' := hto hε_ne
    rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _), Real.norm_eq_abs, abs_sq] at hro hso
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hto'
    have ht_nonneg : 0 ≤ t_eps ε := by linarith [ht_in.1]
    have ht_le1 : t_eps ε ≤ 1 := by linarith [ht_in.2]
    have h1t_nonneg : 0 ≤ 1 - t_eps ε := sub_nonneg.mpr ht_le1
    have h1t_le1 : 1 - t_eps ε ≤ 1 := sub_le_self 1 ht_nonneg
    have hae : ∀ᵐ ω ∂μ, |rem ε ω| ≤ (δ * ε ^ 2) * p ω := by
      filter_upwards [hrb.ae_le hp, hsb.ae_le hp, hhA_b.ae_le hp, hhB_b.ae_le hp,
        hBA_b.ae_le hp, hBB_b.ae_le hp] with ω hωr hωs hωhA hωhB hωBA hωBB
      have hpω : 0 < p ω := hp'.2.1 ω
      have hh_diff : |hB ω - hA ω| ≤ M_h * p ω := by
        have hsum : (pInfNorm μ p hB + pInfNorm μ p hA) * p ω ≤ M_h * p ω :=
          mul_le_mul_of_nonneg_right (by dsimp only [M_h]; linarith) (le_of_lt hpω)
        calc |hB ω - hA ω| ≤ |hB ω| + |hA ω| := abs_sub _ _
          _ ≤ pInfNorm μ p hB * p ω + pInfNorm μ p hA * p ω := add_le_add hωhB hωhA
          _ ≤ M_h * p ω := by linarith
      have hB_diff : |BB ω - BA ω| ≤ M_B * p ω := by
        have hsum : (pInfNorm μ p BB + pInfNorm μ p BA) * p ω ≤ M_B * p ω :=
          mul_le_mul_of_nonneg_right (by dsimp only [M_B]; linarith) (le_of_lt hpω)
        calc |BB ω - BA ω| ≤ |BB ω| + |BA ω| := abs_sub _ _
          _ ≤ pInfNorm μ p BB * p ω + pInfNorm μ p BA * p ω := add_le_add hωBB hωBA
          _ ≤ M_B * p ω := by linarith
      rw [hrem_decomp]
      have ht1 : |(1 - t_eps ε) * (r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω))| ≤
          (δ / 4) * ε ^ 2 * p ω := by
        rw [abs_mul, abs_of_nonneg h1t_nonneg]
        calc (1 - t_eps ε) * |r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)|
            ≤ 1 * (pInfNorm μ p (fun ω' ↦ r ε ω' - (p ω' + ε * hA ω' + ε ^ 2 * BA ω')) * p ω) :=
              mul_le_mul h1t_le1 hωr (abs_nonneg _) zero_le_one
          _ ≤ 1 * ((δ / 4) * ε ^ 2 * p ω) := by gcongr
          _ = (δ / 4) * ε ^ 2 * p ω := one_mul _
      have ht2 : |t_eps ε * (s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω))| ≤
          (δ / 4) * ε ^ 2 * p ω := by
        rw [abs_mul, abs_of_nonneg ht_nonneg]
        calc t_eps ε * |s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω)|
            ≤ 1 * (pInfNorm μ p (fun ω' ↦ s ε ω' - (p ω' + ε * hB ω' + ε ^ 2 * BB ω')) * p ω) :=
              mul_le_mul ht_le1 hωs (abs_nonneg _) zero_le_one
          _ ≤ 1 * ((δ / 4) * ε ^ 2 * p ω) := by gcongr
          _ = (δ / 4) * ε ^ 2 * p ω := one_mul _
      have ht3 : |ε * (t_eps ε - (t0 + ε * tauCoeff μ f p a b hA hB)) * (hB ω - hA ω)| ≤
          (δ / 4) * ε ^ 2 * p ω := by
        rw [abs_mul, abs_mul]
        calc |ε| * |t_eps ε - (t0 + ε * tauCoeff μ f p a b hA hB)| * |hB ω - hA ω|
            ≤ |ε| * (((δ / 4) / M_h) * |ε|) * (M_h * p ω) := by gcongr
          _ = (δ / 4) * |ε| ^ 2 * p ω := by field_simp [ne_of_gt hM_h]
          _ = (δ / 4) * ε ^ 2 * p ω := by rw [sq_abs]
      have ht4 : |ε ^ 2 * (t_eps ε - t0) * (BB ω - BA ω)| ≤ (δ / 4) * ε ^ 2 * p ω := by
        rw [abs_mul, abs_mul, abs_pow, sq_abs]
        calc ε ^ 2 * |t_eps ε - t0| * |BB ω - BA ω|
            ≤ ε ^ 2 * (C_root * |ε|) * (M_B * p ω) := by gcongr
          _ = ε ^ 2 * (C_root * M_B * |ε|) * p ω := by ring
          _ ≤ ε ^ 2 * (C_root * M_B * ((δ / 4) / (C_root * M_B))) * p ω := by gcongr
          _ = (δ / 4) * ε ^ 2 * p ω := by field_simp [ne_of_gt hC_root, ne_of_gt hM_B]
      calc _ ≤ |(1 - t_eps ε) * (r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)) +
              t_eps ε * (s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω)) +
              ε * (t_eps ε - (t0 + ε * tauCoeff μ f p a b hA hB)) * (hB ω - hA ω)| +
            |ε ^ 2 * (t_eps ε - t0) * (BB ω - BA ω)| := abs_add_le _ _
        _ ≤ |(1 - t_eps ε) * (r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)) +
              t_eps ε * (s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω))| +
            |ε * (t_eps ε - (t0 + ε * tauCoeff μ f p a b hA hB)) * (hB ω - hA ω)| +
            |ε ^ 2 * (t_eps ε - t0) * (BB ω - BA ω)| := by gcongr; exact abs_add_le _ _
        _ ≤ |(1 - t_eps ε) * (r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω))| +
            |t_eps ε * (s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω))| +
            |ε * (t_eps ε - (t0 + ε * tauCoeff μ f p a b hA hB)) * (hB ω - hA ω)| +
            |ε ^ 2 * (t_eps ε - t0) * (BB ω - BA ω)| := by gcongr; exact abs_add_le _ _
        _ ≤ (δ / 4) * ε ^ 2 * p ω + (δ / 4) * ε ^ 2 * p ω +
              (δ / 4) * ε ^ 2 * p ω + (δ / 4) * ε ^ 2 * p ω := by linarith
        _ = (δ * ε ^ 2) * p ω := by ring
    exact ⟨PInfBounded.of_ae_le hp (hrem_meas ε) hae,
      pInfNorm_le_of_ae_le hp (hrem_meas ε) (by positivity) hae⟩
  refine ⟨(hrem_bound 1 zero_lt_one).mono fun _ h ↦ h.1, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  filter_upwards [hrem_bound δ hδ] with ε ⟨_, hnorm⟩
  rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _), Real.norm_eq_abs, abs_sq]
  exact hnorm

end

end Papers.arxiv_2608_01420
