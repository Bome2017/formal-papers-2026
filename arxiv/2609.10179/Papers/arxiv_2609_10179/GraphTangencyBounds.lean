module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_10179.AuxiliaryTangency
public import Papers.arxiv_2609_10179.SupportingLines

import Mathlib.Analysis.Convex.Function

/-!
# Global Graph-Tangency Bounds (`prop:all-points` and Table 1 Boundary/Graph Cases)

Formalization of Proposition `prop:all-points` and the remaining Table 1 (`tab:tangents`)
uniqueness bounds via `SupportingLines` (`lem:aux-lemma`) and `AuxiliaryTangency`.

## Main declarations

- `tangentLines_ncard_le_two`: general upper bound `≤ 2` for every `q ∈ ℝ²` (`prop:all-points`).
- `tangentLines_ncard_le_one_of_y_zero`: sharp bound `≤ 1` when `q_y = 0` and either `q_x ≤ b₀`
  (for finite `b₀`) or `a < q_x` (`prop:all-points`).
- `tangentLines_ncard_le_one_of_bot_y_nonpos`: sharp bound `≤ 1` when `b = ⊥` and `q_y ≤ 0`.
- `tangentLines_ncard_le_one_of_x_eq_a_ge`: sharp bound `≤ 1` at `q = (a, q_y)` with `f(a⁻) ≤ q_y`
  (Table 1 `A₁ ∩ A₅` and right endpoint).
- `tangentLines_eq_singleton_on_graph`, `tangentLines_ncard_eq_one_on_graph`: exact uniqueness
  on the open graph (Table 1 `A₁ ∩ A₂`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179):
- Section 3.1 (`\label{prop:all-points}`, Table 1 `\label{tab:tangents}`).
- Appendix A (proof of `\label{prop:all-points}`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2609_10179

private lemma convexExtension_ge_tangent_everywhere {b₀ a x₀ x : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph (b₀ : WithBot ℝ) a f) (hx₀ : x₀ ∈ Set.Ioo b₀ a) (hx : x < a) :
    f x₀ + deriv f x₀ * (x - x₀) ≤ convexExtension b₀ f x := by
  by_cases hxb₀ : x ≤ b₀
  · rw [convexExtension_of_le f hxb₀]
    have hlt := finite_left_tangent_lt_zero hf hx₀
    have hd : 0 < deriv f x₀ := hf.deriv_pos (by simpa using hx₀)
    nlinarith
  · push Not at hxb₀
    rw [convexExtension_of_lt f hxb₀]
    by_cases hxeq : x = x₀
    · subst hxeq; simp
    · exact (tangent_strict_ineq hf (by simpa using hx₀) (by simp [hxb₀, hx])
        (Ne.symm hxeq)).le

/-- Proposition 3.6 (`prop:all-points`), general bound: at most two tangent lines to the graph
of `f` pass through any point `q ∈ ℝ²`. -/
theorem tangentLines_ncard_le_two {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hf : IsTangencyGraph b a f) :
    (tangentLinesThrough b a f q).ncard ≤ 2 := by
  let F : ℝ → ℝ := evalExt b f
  let E : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 < a ∧ F (p 0) ≤ p 1}
  let C : Set (EuclideanSpace ℝ (Fin 2)) := closure E
  have hE_ne : E.Nonempty := by
    cases b with
    | bot =>
      refine ⟨vec2 (a - 1) (f (a - 1)), ?_⟩
      simp only [E, F, evalExt_bot, Set.mem_ofPred_eq, vec2_zero, vec2_one]
      exact ⟨by linarith, le_rfl⟩
    | coe b₀ =>
      obtain ⟨x₀, hbx, hxa⟩ := exists_between (WithBot.coe_lt_coe.mp hf.lt)
      refine ⟨vec2 x₀ (f x₀), ?_⟩
      simp only [E, F, evalExt_coe, Set.mem_ofPred_eq, vec2_zero, vec2_one,
        convexExtension_of_lt f hbx]
      exact ⟨hxa, le_rfl⟩
  have hE_conv : Convex ℝ E := by
    have hF_conv : ConvexOn ℝ (Set.Iio a) F := by
      cases b with
      | bot =>
        rw [show F = f from funext (evalExt_bot f), ← openInterval_bot a]
        exact hf.strictConvexOn.convexOn
      | coe b₀ =>
        rw [show F = convexExtension b₀ f from funext (evalExt_coe b₀ f)]
        exact convexOn_convexExtension hf
    have hepi := hF_conv.convex_epigraph
    intro p hp r hr u v hu hv huv
    have hp' : (p 0, p 1) ∈ {z : ℝ × ℝ | z.1 ∈ Set.Iio a ∧ F z.1 ≤ z.2} := hp
    have hr' : (r 0, r 1) ∈ {z : ℝ × ℝ | z.1 ∈ Set.Iio a ∧ F z.1 ≤ z.2} := hr
    simpa [E, PiLp.add_apply, PiLp.smul_apply] using hepi hp' hr' hu hv huv
  have hC_ne : C.Nonempty := hE_ne.closure
  have hC_closed : IsClosed C := isClosed_closure
  have hC_conv : Convex ℝ C := hE_conv.closure
  have htan_sub_supp : ∀ L ∈ tangentLinesThrough b a f q, IsSupportingLineThrough C q L := by
    intro L hL
    rw [mem_tangentLinesThrough_iff] at hL
    rcases hL with ⟨hq, (⟨hb, rfl⟩ | rfl | ⟨x₀, hx₀, rfl⟩)⟩
    · rw [isSupportingLineThrough_def]
      rw [mem_horizTangentLine_iff] at hq
      have hcl : C ⊆ {x | 0 ≤ ⟪vec2 0 1, x - q⟫_ℝ} := by
        refine closure_minimal (fun p (hp : p ∈ E) ↦ ?_)
          (isClosed_le continuous_const
            (continuous_const.inner (continuous_id.sub continuous_const)))
        change 0 ≤ ⟪vec2 0 1, p - q⟫_ℝ
        rw [← vec2_eta p, ← vec2_eta q, vec2_sub, inner_vec2, hq]
        have hF_nn : 0 ≤ F (p 0) := by
          cases b with
          | bot => exact (hb rfl).elim
          | coe b₀ =>
            by_cases hle : p 0 ≤ b₀
            · simp [F, hle]
            · simp only [F, evalExt_coe, convexExtension_of_lt f (lt_of_not_ge hle)]
              exact (hf.pos (by simp [lt_of_not_ge hle, hp.1])).le
        have hp2 : F (p 0) ≤ p 1 := hp.2
        linarith
      refine ⟨vec2 0 1, by rw [norm_vec2]; norm_num, ?_, fun x hx ↦ hcl hx, ?_⟩
      · ext p
        rw [mem_horizTangentLine_iff, Set.mem_ofPred_eq, ← vec2_eta p, ← vec2_eta q, vec2_sub,
          inner_vec2, hq]
        simp
      · intro ε hε
        cases b with
        | bot => exact (hb rfl).elim
        | coe b₀ =>
          refine ⟨vec2 b₀ 0, subset_closure ?_, ?_⟩
          · simp only [E, F, evalExt_coe, Set.mem_ofPred_eq, vec2_zero, vec2_one,
              convexExtension_of_le f le_rfl]
            exact ⟨WithBot.coe_lt_coe.mp hf.lt, le_rfl⟩
          · rw [← vec2_eta q, vec2_sub, inner_vec2, hq]
            simp only [zero_mul, sub_self, mul_zero, add_zero, hε]
    · rw [isSupportingLineThrough_def]
      rw [mem_vertTangentLine_iff] at hq
      have hcl : C ⊆ {x | 0 ≤ ⟪vec2 (-1) 0, x - q⟫_ℝ} := by
        refine closure_minimal (fun p (hp : p ∈ E) ↦ ?_)
          (isClosed_le continuous_const
            (continuous_const.inner (continuous_id.sub continuous_const)))
        change 0 ≤ ⟪vec2 (-1) 0, p - q⟫_ℝ
        rw [← vec2_eta p, ← vec2_eta q, vec2_sub, inner_vec2, hq]
        have hp1 : p 0 < a := hp.1
        linarith
      refine ⟨vec2 (-1) 0, by rw [norm_vec2]; norm_num, ?_, fun x hx ↦ hcl hx, ?_⟩
      · ext p
        rw [mem_vertTangentLine_iff, Set.mem_ofPred_eq]
        conv_rhs => rw [← vec2_eta p, ← vec2_eta q, vec2_sub, inner_vec2, hq]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · intro ε hε
        obtain ⟨x, hbx, hxa⟩ : ∃ x ∈ openInterval b a, a - ε < x := by
          cases b with
          | bot =>
            exact ⟨a - ε / 2, by simp [half_pos hε], by linarith⟩
          | coe b₀ =>
            have hba : b₀ < a := WithBot.coe_lt_coe.mp hf.lt
            refine ⟨max ((b₀ + a) / 2) (a - ε / 2), ?_,
              by linarith [le_max_right ((b₀ + a) / 2) (a - ε / 2)]⟩
            rw [openInterval_coe, mem_Ioo, lt_max_iff, max_lt_iff]
            exact ⟨Or.inl (by linarith), by linarith, by linarith⟩
        have hxE : vec2 x (f x) ∈ E := by
          simp only [E, F, Set.mem_ofPred_eq, vec2_zero, vec2_one]
          refine ⟨(mem_openInterval_iff.mp hbx).2, ?_⟩
          cases b with
          | bot => simp
          | coe b₀ =>
            have hbx' : b₀ < x := WithBot.coe_lt_coe.mp (mem_openInterval_iff.mp hbx).1
            simp [convexExtension_of_lt f hbx']
        refine ⟨vec2 x (f x), subset_closure hxE, ?_⟩
        rw [← vec2_eta q, vec2_sub, inner_vec2, hq]
        linarith
    · let m : ℝ := deriv f x₀
      let r : ℝ := √(1 + m ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      let n : EuclideanSpace ℝ (Fin 2) := r⁻¹ • vec2 (-m) 1
      have hn_norm : ‖n‖ = 1 := by
        have hsq : ‖n‖ ^ 2 = 1 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
            norm_sq_vec2, inv_pow, show r ^ 2 = 1 + m ^ 2 from Real.sq_sqrt (by positivity)]
          field_simp
          ring
        nlinarith [norm_nonneg n]
      have hq_eq : q 1 = f x₀ + m * (q 0 - x₀) := mem_graphTangentLine_iff.mp hq
      have hinner_n : ∀ p : EuclideanSpace ℝ (Fin 2),
          ⟪n, p - q⟫_ℝ = r⁻¹ * (p 1 - (f x₀ + m * (p 0 - x₀))) := fun p ↦ by
        rw [← vec2_eta p, ← vec2_eta q, vec2_sub]
        simp only [n, real_inner_smul_left, inner_vec2, vec2_zero, vec2_one]
        rw [hq_eq]; ring
      have hcl : C ⊆ {x | 0 ≤ ⟪n, x - q⟫_ℝ} := by
        refine closure_minimal (fun p (hp : p ∈ E) ↦ ?_)
          (isClosed_le continuous_const
            (continuous_const.inner (continuous_id.sub continuous_const)))
        change 0 ≤ ⟪n, p - q⟫_ℝ
        rw [hinner_n]
        refine mul_nonneg (inv_nonneg.mpr hr_pos.le) ?_
        have hge : f x₀ + m * (p 0 - x₀) ≤ F (p 0) := by
          cases b with
          | bot =>
            simp only [F, evalExt_bot]
            by_cases hpx : p 0 = x₀
            · rw [hpx, sub_self, mul_zero, add_zero]
            · exact (tangent_strict_ineq hf hx₀ (by simpa using hp.1) (Ne.symm hpx)).le
          | coe b₀ =>
            simp only [F, evalExt_coe]
            exact convexExtension_ge_tangent_everywhere hf (by simpa using hx₀) hp.1
        linarith [hp.2]
      rw [isSupportingLineThrough_def]
      refine ⟨n, hn_norm, ?_, fun x hx ↦ hcl hx, ?_⟩
      · ext p
        simp only [mem_graphTangentLine_iff, Set.mem_ofPred_eq, hinner_n, mul_eq_zero,
          or_iff_right (inv_ne_zero hr_pos.ne'), sub_eq_zero]
        rfl
      · intro ε hε
        have hxE : vec2 x₀ (f x₀) ∈ E := by
          simp only [E, F, Set.mem_ofPred_eq, vec2_zero, vec2_one]
          refine ⟨(mem_openInterval_iff.mp hx₀).2, ?_⟩
          cases b with
          | bot => simp
          | coe b₀ =>
            have hbx : b₀ < x₀ := WithBot.coe_lt_coe.mp (mem_openInterval_iff.mp hx₀).1
            simp [convexExtension_of_lt f hbx]
        refine ⟨vec2 x₀ (f x₀), subset_closure hxE, ?_⟩
        rw [hinner_n, vec2_zero, vec2_one, sub_self, mul_zero, add_zero, sub_self, mul_zero]
        exact hε
  by_cases hqC : q ∈ C
  · have hsub : (tangentLinesThrough b a f q).Subsingleton := by
      have hq_le_a : q 0 ≤ a :=
        closure_minimal (fun (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ E) ↦ hp.1.le)
          (isClosed_le
            (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
            continuous_const)
          hqC
      rcases eq_or_lt_of_le hq_le_a with hqa | hqa
      · intro L₁ hL₁ L₂ hL₂
        have hnot_horiz : ∀ L ∈ tangentLinesThrough b a f q, L ≠ horizTangentLine := by
          intro L hL heq
          rw [mem_tangentLinesThrough_iff] at hL
          rcases hL with ⟨hqL, (⟨hb, rfl⟩ | rfl | ⟨x₀, hx₀, rfl⟩)⟩
          · simp only [mem_horizTangentLine_iff] at hqL
            cases b with
            | bot => exact hb rfl
            | coe b₀ =>
              obtain ⟨m, hm1, hm2⟩ := exists_between (WithBot.coe_lt_coe.mp hf.lt)
              have hm' : m ∈ openInterval (b₀ : WithBot ℝ) a := by simp [hm1, hm2]
              have hfm := hf.pos hm'
              obtain ⟨p, hpE, hpB⟩ := Metric.mem_closure_iff.mp hqC (min (a - m) (f m))
                (lt_min (sub_pos.mpr hm2) hfm)
              rw [dist_comm, dist_eq_norm] at hpB
              have hdist0 : |p 0 - q 0| < a - m :=
                ((PiLp.norm_apply_le (p - q) 0).trans_lt hpB).trans_le (min_le_left _ _)
              have hdist1 : |p 1 - q 1| < f m :=
                ((PiLp.norm_apply_le (p - q) 1).trans_lt hpB).trans_le (min_le_right _ _)
              rw [hqa] at hdist0
              rw [hqL] at hdist1
              have hmp : m < p 0 := by linarith [(abs_lt.mp hdist0).1]
              have hp_mem : p 0 ∈ openInterval (b₀ : WithBot ℝ) a :=
                by simp [hm1.trans hmp, hpE.1]
              have hfp : f m ≤ p 1 := by
                have h1 := (hf.strictMonoOn hm' hp_mem hmp).le
                have h2 : f (p 0) ≤ p 1 := by
                  simpa [F, evalExt_coe, convexExtension_of_lt f (hm1.trans hmp)] using hpE.2
                exact h1.trans h2
              linarith [(abs_lt.mp hdist1).2]
          · exact horiz_ne_vert a heq.symm
          · exact graphTangentLine_ne_horiz hf hx₀ heq
        have hnot_int : ∀ x₀ ∈ openInterval b a, q ∉ graphTangentLine f x₀ := by
          intro x₀ hx₀ hqL
          simp only [mem_graphTangentLine_iff, hqa] at hqL
          have hx₀_hi : x₀ < a := (mem_openInterval_iff.mp hx₀).2
          have hx₀_lo : b < (x₀ : WithBot ℝ) := (mem_openInterval_iff.mp hx₀).1
          obtain ⟨m₀, hm₀1, hm₀2⟩ := exists_between hx₀_hi
          have hm₀_mem : m₀ ∈ openInterval b a :=
            mem_openInterval_iff.mpr ⟨hx₀_lo.trans (WithBot.coe_lt_coe.mpr hm₀1), hm₀2⟩
          have hfm₀_gt : f x₀ + deriv f x₀ * (m₀ - x₀) < f m₀ :=
            tangent_strict_ineq hf hx₀ hm₀_mem hm₀1.ne
          have hd_lt : deriv f x₀ < deriv f m₀ := hf.strictMonoOn_deriv hx₀ hm₀_mem hm₀1
          have hd_m₀ : 0 < deriv f m₀ := hf.deriv_pos hm₀_mem
          let L₁ : ℝ := f m₀ + deriv f m₀ * (a - m₀)
          have hq_lt_L₁ : q 1 < L₁ := by
            have hmul : deriv f x₀ * (a - m₀) < deriv f m₀ * (a - m₀) :=
              mul_lt_mul_of_pos_right hd_lt (sub_pos.mpr hm₀2)
            dsimp only [L₁]; linarith
          set gap : ℝ := L₁ - q 1
          have hgap_pos : 0 < gap := sub_pos.mpr hq_lt_L₁
          set r : ℝ := min (a - m₀) (min (gap / 3) (gap / (3 * deriv f m₀)))
          have hr_pos : 0 < r :=
            lt_min (sub_pos.mpr hm₀2) (lt_min (by positivity) (by positivity))
          obtain ⟨p, hpE, hpB⟩ := Metric.mem_closure_iff.mp hqC r hr_pos
          rw [dist_comm, dist_eq_norm] at hpB
          have hdist0 : |p 0 - a| < r := by
            simpa [Real.norm_eq_abs, PiLp.sub_apply, hqa] using
              (PiLp.norm_apply_le (p - q) 0).trans_lt hpB
          have hdist1 : |p 1 - q 1| < r := by
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using
              (PiLp.norm_apply_le (p - q) 1).trans_lt hpB
          have hmp : m₀ < p 0 := by
            have : |p 0 - a| < a - m₀ := hdist0.trans_le (min_le_left _ _)
            linarith [(abs_lt.mp this).1]
          have hp_mem : p 0 ∈ openInterval b a :=
            mem_openInterval_iff.mpr
              ⟨(mem_openInterval_iff.mp hm₀_mem).1.trans (WithBot.coe_lt_coe.mpr hmp), hpE.1⟩
          have hfp_gt : f m₀ + deriv f m₀ * (p 0 - m₀) < f (p 0) :=
            tangent_strict_ineq hf hm₀_mem hp_mem hmp.ne
          have hfp_le : f (p 0) ≤ p 1 := by
            have h2 : F (p 0) ≤ p 1 := hpE.2
            cases b with
            | bot => simpa [F, evalExt_bot] using h2
            | coe b₀ =>
              have hbp : b₀ < p 0 := WithBot.coe_lt_coe.mp (mem_openInterval_iff.mp hp_mem).1
              simpa [F, convexExtension_of_lt f hbp] using h2
          have hslope : deriv f m₀ * (a - p 0) < gap / 3 := by
            have hr_le : r ≤ gap / (3 * deriv f m₀) :=
              (min_le_right _ _).trans (min_le_right _ _)
            have ha_p : a - p 0 < gap / (3 * deriv f m₀) := by
              linarith [(abs_lt.mp hdist0).1]
            have hlt_mul := mul_lt_mul_of_pos_left ha_p hd_m₀
            have heq : deriv f m₀ * (gap / (3 * deriv f m₀)) = gap / 3 := by
              field_simp [hd_m₀.ne']
            linarith
          have hp1_lt : p 1 - q 1 < gap / 3 :=
            (abs_lt.mp hdist1).2.trans_le
              ((min_le_right _ _).trans (min_le_left _ _))
          dsimp only [L₁, gap] at hslope hp1_lt
          linarith
        rw [mem_tangentLinesThrough_iff] at hL₁ hL₂
        rcases hL₁ with ⟨hq₁, (⟨hb₁, rfl⟩ | rfl | ⟨x₁, hx₁, rfl⟩)⟩
        · exact absurd rfl (hnot_horiz horizTangentLine (by simp [hq₁, hb₁]))
        · rcases hL₂ with ⟨hq₂, (⟨hb₂, rfl⟩ | rfl | ⟨x₂, hx₂, rfl⟩)⟩
          · exact absurd rfl (hnot_horiz horizTangentLine (by simp [hq₂, hb₂]))
          · rfl
          · exact absurd hq₂ (hnot_int x₂ hx₂)
        · exact absurd hq₁ (hnot_int x₁ hx₁)
      · have hFq_le : F (q 0) ≤ q 1 := by
          have hF_cont : ContinuousOn F (Set.Iio a) := by
            cases b with
            | bot =>
              rw [show F = f from funext (evalExt_bot f), ← openInterval_bot a]
              exact hf.continuousOn
            | coe b₀ =>
              rw [show F = convexExtension b₀ f from funext (evalExt_coe b₀ f)]
              exact fun x hx ↦ (hasDerivAt_convexExtension hf hx).continuousAt.continuousWithinAt
          by_contra! hlt
          have hcont_at : ContinuousAt F (q 0) :=
            (hF_cont (q 0) hqa).continuousAt (isOpen_Iio.mem_nhds hqa)
          obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
            (Metric.tendsto_nhds.mp hcont_at.tendsto ((F (q 0) - q 1) / 2)
              (half_pos (sub_pos.mpr hlt)))
          obtain ⟨p, hpE, hpB⟩ := Metric.mem_closure_iff.mp hqC
            (min δ ((F (q 0) - q 1) / 2)) (lt_min hδ (half_pos (sub_pos.mpr hlt)))
          rw [dist_comm, dist_eq_norm] at hpB
          have hdp0 : dist (p 0) (q 0) < δ :=
            ((PiLp.norm_apply_le (p - q) 0).trans_lt hpB).trans_le (min_le_left _ _)
          have hdp1 : |p 1 - q 1| < (F (q 0) - q 1) / 2 :=
            ((PiLp.norm_apply_le (p - q) 1).trans_lt hpB).trans_le (min_le_right _ _)
          have hdF : |F (p 0) - F (q 0)| < (F (q 0) - q 1) / 2 := by
            simpa [Real.dist_eq] using hδ_prop hdp0
          linarith [hpE.2, (abs_lt.mp hdp1).2, (abs_lt.mp hdF).1]
        rcases eq_or_lt_of_le hFq_le with hFq_eq | hFq_lt
        · intro L₁ hL₁ L₂ hL₂
          have hmem_unique : ∀ L ∈ tangentLinesThrough b a f q,
              (b = ⊥ → ∃ x₀ ∈ openInterval ⊥ a, x₀ = q 0 ∧ L = graphTangentLine f x₀) ∧
              (∀ b₀ : ℝ, b = (b₀ : WithBot ℝ) →
                (q 0 ≤ b₀ → L = horizTangentLine) ∧
                (b₀ < q 0 → L = graphTangentLine f (q 0))) := by
            intro L hL
            rw [mem_tangentLinesThrough_iff] at hL
            rcases hL with ⟨hqL, (⟨hb, rfl⟩ | rfl | ⟨x₀, hx₀, rfl⟩)⟩
            · constructor
              · intro hbot; exact absurd hbot hb
              · intro b₀ hb₀
                subst hb₀
                constructor
                · intro _; rfl
                · intro hgt
                  simp only [mem_horizTangentLine_iff] at hqL
                  have hF0 : 0 < F (q 0) := by
                    simpa [F, convexExtension_of_lt f hgt] using hf.pos (by simp [hgt, hqa])
                  linarith
            · simp only [mem_vertTangentLine_iff] at hqL; linarith
            · simp only [mem_graphTangentLine_iff] at hqL
              constructor
              · intro hbot; subst hbot
                have hq_mem : q 0 ∈ openInterval ⊥ a := by simpa using hqa
                by_cases hxeq : q 0 = x₀
                · exact ⟨x₀, hx₀, hxeq.symm, rfl⟩
                · exfalso; have := tangent_strict_ineq hf hx₀ hq_mem (Ne.symm hxeq)
                  simp only [F, evalExt_bot] at hFq_eq; linarith
              · intro b₀ hb₀; subst hb₀
                constructor
                · intro hqb₀
                  exfalso
                  simp only [F, evalExt_coe, convexExtension_of_le f hqb₀] at hFq_eq
                  have hlt := finite_left_tangent_lt_zero hf (by simpa using hx₀)
                  have hd : 0 < deriv f x₀ := hf.deriv_pos hx₀
                  nlinarith
                · intro hgt
                  have hq_mem : q 0 ∈ openInterval (b₀ : WithBot ℝ) a := by simp [hgt, hqa]
                  have hxeq : q 0 = x₀ := by
                    by_contra hne
                    have := tangent_strict_ineq hf hx₀ hq_mem (Ne.symm hne)
                    simp only [F, evalExt_coe, convexExtension_of_lt f hgt] at hFq_eq
                    linarith
                  subst hxeq; rfl
          cases b with
          | bot =>
            obtain ⟨_, _, h0, h1⟩ := (hmem_unique L₁ hL₁).1 rfl
            obtain ⟨_, _, h2, h3⟩ := (hmem_unique L₂ hL₂).1 rfl
            rw [h1, h3, h0, h2]
          | coe b₀ =>
            rcases le_or_gt (q 0) b₀ with hle | hgt
            · rw [((hmem_unique L₁ hL₁).2 b₀ rfl).1 hle, ((hmem_unique L₂ hL₂).2 b₀ rfl).1 hle]
            · rw [((hmem_unique L₁ hL₁).2 b₀ rfl).2 hgt, ((hmem_unique L₂ hL₂).2 b₀ rfl).2 hgt]
        · have hemp : tangentLinesThrough b a f q = ∅ := by
            cases b with
            | bot => exact tangentLines_eq_empty_of_above_graph hf bot_le hqa hFq_lt
            | coe b₀ =>
              rw [show F = convexExtension b₀ f from funext (evalExt_coe b₀ f)] at hFq_lt
              exact tangentLines_eq_empty_of_lt_a_above_ext hf hqa hFq_lt
          rw [hemp]; intro L₁ h₁; exact False.elim (Set.notMem_empty L₁ h₁)
    exact ((Set.ncard_le_one hsub.finite).mpr hsub).trans (by norm_num)
  · exact (Set.ncard_le_ncard
      (show tangentLinesThrough b a f q ⊆ {L | IsSupportingLineThrough C q L} from htan_sub_supp)
      (supportingLines_finite hC_ne hC_closed hC_conv hqC)).trans
        (supportingLines_ncard_le_two hC_ne hC_closed hC_conv hqC)

/-- Proposition 3.6 (`prop:all-points`), special case `q_y = 0`: if `q_y = 0` and either
`b = b₀` with `q_x ≤ b₀` or `a < q_x`, at most one tangent line passes through `q`. -/
theorem tangentLines_ncard_le_one_of_y_zero {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hf : IsTangencyGraph b a f) (hqy : q 1 = 0)
    (hqx : (∃ b₀ : ℝ, b = (b₀ : WithBot ℝ) ∧ q 0 ≤ b₀) ∨ a < q 0) :
    (tangentLinesThrough b a f q).ncard ≤ 1 := by
  have hsub : (tangentLinesThrough b a f q).Subsingleton := by
    have honly : ∀ L ∈ tangentLinesThrough b a f q, L = horizTangentLine := by
      intro L hL
      rw [mem_tangentLinesThrough_iff] at hL
      rcases hL with ⟨hqL, (⟨_, rfl⟩ | rfl | ⟨x₀, hx₀, rfl⟩)⟩
      · rfl
      · simp only [mem_vertTangentLine_iff] at hqL
        rcases hqx with ⟨b₀, rfl, hqb⟩ | haq
        · have hba : b₀ < a := WithBot.coe_lt_coe.mp hf.lt; linarith
        · linarith
      · simp only [mem_graphTangentLine_iff, hqy] at hqL
        rcases hqx with ⟨b₀, rfl, hqb⟩ | haq
        · have hlt := finite_left_tangent_lt_zero hf (by simpa using hx₀)
          have hd : 0 < deriv f x₀ := hf.deriv_pos hx₀
          have hx_ge : q 0 < x₀ :=
            hqb.trans_lt (WithBot.coe_lt_coe.mp (mem_openInterval_iff.mp hx₀).1)
          nlinarith
        · have hd : 0 < deriv f x₀ := hf.deriv_pos hx₀
          have hpos : 0 < f x₀ + deriv f x₀ * (q 0 - x₀) :=
            add_pos (hf.pos hx₀) (mul_pos hd
              (sub_pos.mpr ((mem_openInterval_iff.mp hx₀).2.trans haq)))
          linarith
    intro L₁ h₁ L₂ h₂
    rw [honly L₁ h₁, honly L₂ h₂]
  exact (Set.ncard_le_one hsub.finite).mpr hsub

/-- When `b = ⊥` and `q_y ≤ 0`, at most one tangent line of `f` (excluding the nonexistent left
horizontal tangent) passes through `q`. -/
theorem tangentLines_ncard_le_one_of_bot_y_nonpos {a : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hf : IsTangencyGraph ⊥ a f) (hqy : q 1 ≤ 0) :
    (tangentLinesThrough ⊥ a f q).ncard ≤ 1 := by
  have hsub : (tangentLinesThrough ⊥ a f q).Subsingleton := by
    intro L₁ hL₁ L₂ hL₂
    rw [mem_tangentLinesThrough_iff] at hL₁ hL₂
    rcases hL₁ with ⟨hq₁, (⟨hb, rfl⟩ | rfl | ⟨x₁, hx₁, rfl⟩)⟩
    · exact False.elim (hb rfl)
    · rcases hL₂ with ⟨hq₂, (⟨hb, rfl⟩ | rfl | ⟨x₂, hx₂, rfl⟩)⟩
      · exact False.elim (hb rfl)
      · rfl
      · simp only [mem_vertTangentLine_iff] at hq₁
        simp only [mem_graphTangentLine_iff, hq₁] at hq₂
        have hpos : 0 < f x₂ + deriv f x₂ * (a - x₂) :=
          add_pos (hf.pos hx₂) (mul_pos (hf.deriv_pos hx₂)
            (sub_pos.mpr (mem_openInterval_iff.mp hx₂).2))
        linarith
    · rcases hL₂ with ⟨hq₂, (⟨hb, rfl⟩ | rfl | ⟨x₂, hx₂, rfl⟩)⟩
      · exact False.elim (hb rfl)
      · simp only [mem_vertTangentLine_iff] at hq₂
        simp only [mem_graphTangentLine_iff, hq₂] at hq₁
        have hpos : 0 < f x₁ + deriv f x₁ * (a - x₁) :=
          add_pos (hf.pos hx₁) (mul_pos (hf.deriv_pos hx₁)
            (sub_pos.mpr (mem_openInterval_iff.mp hx₁).2))
        linarith
      · suffices h_eq : x₁ = x₂ by subst h_eq; rfl
        by_contra hne
        wlog hlt : x₁ < x₂ generalizing x₁ x₂
        · exact this x₂ hx₂ hq₂ x₁ hx₁ hq₁ (Ne.symm hne)
            ((lt_or_gt_of_ne hne).resolve_left hlt)
        simp only [mem_graphTangentLine_iff] at hq₁ hq₂
        have h1 : f x₁ + deriv f x₁ * (x₂ - x₁) < f x₂ := tangent_strict_ineq hf hx₁ hx₂ hlt.ne
        have h2 : f x₂ + deriv f x₂ * (x₁ - x₂) < f x₁ := tangent_strict_ineq hf hx₂ hx₁ hlt.ne'
        have hd1 : 0 < deriv f x₁ := hf.deriv_pos hx₁
        have hdiff_d : 0 < deriv f x₂ - deriv f x₁ :=
          sub_pos.mpr (hf.strictMonoOn_deriv hx₁ hx₂ hlt)
        have hmul : (deriv f x₂ - deriv f x₁) * q 1 =
            deriv f x₁ * (deriv f x₂ * (x₂ - x₁) - (f x₂ - f x₁)) +
              (deriv f x₂ - deriv f x₁) * f x₁ := by
          linear_combination deriv f x₂ * hq₁ - deriv f x₁ * hq₂
        have hrhs : 0 < deriv f x₁ * (deriv f x₂ * (x₂ - x₁) - (f x₂ - f x₁)) +
            (deriv f x₂ - deriv f x₁) * f x₁ :=
          add_pos (mul_pos hd1 (by linarith)) (mul_pos hdiff_d (hf.pos hx₁))
        have hlhs : (deriv f x₂ - deriv f x₁) * q 1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hdiff_d.le hqy
        linarith
  exact (Set.ncard_le_one hsub.finite).mpr hsub

/-- When `f` extends continuously to `fa` as `x → a⁻`, at most one tangent line passes through
any point `q = (a, q_y)` with `fa ≤ q_y` (covering `A₁ ∩ A₅` and the endpoint `(a, fa)`). -/
theorem tangentLines_ncard_le_one_of_x_eq_a_ge {b : WithBot ℝ} {a fa : ℝ} {f : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hf : IsTangencyGraph b a f)
    (hlim : Tendsto f (𝓝[<] a) (𝓝 fa)) (hqx : q 0 = a) (hqy : fa ≤ q 1) :
    (tangentLinesThrough b a f q).ncard ≤ 1 := by
  have hfa_pos : 0 < fa := by
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m ∈ openInterval b a := by
      cases b with
      | bot => exact ⟨a - 1, by simp⟩
      | coe b₀ =>
        obtain ⟨m, hm1, hm2⟩ := exists_between (WithBot.coe_lt_coe.mp hf.lt)
        exact ⟨m, mem_openInterval_iff.mpr ⟨WithBot.coe_lt_coe.mpr hm1, hm2⟩⟩
    have hm_lo : b < (m : WithBot ℝ) := (mem_openInterval_iff.mp hm).1
    have hma : m < a := (mem_openInterval_iff.mp hm).2
    have hle : f m ≤ fa := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
      filter_upwards [eventually_nhdsWithin_iff.mpr
        (Metric.eventually_nhds_iff.mpr ⟨a - m, sub_pos.mpr hma, fun (t : ℝ) ht hta ↦ by
          rw [Real.dist_eq, abs_lt] at ht; exact (by linarith : m < t)⟩),
        self_mem_nhdsWithin] with t hmt hta
      exact (hf.strictMonoOn hm
        (mem_openInterval_iff.mpr ⟨hm_lo.trans (WithBot.coe_lt_coe.mpr hmt), hta⟩) hmt).le
    exact (hf.pos hm).trans_le hle
  have hsub : (tangentLinesThrough b a f q).Subsingleton := by
    have honly : ∀ L ∈ tangentLinesThrough b a f q, L = vertTangentLine a := by
      intro L hL
      rw [mem_tangentLinesThrough_iff] at hL
      rcases hL with ⟨hqL, (⟨_, rfl⟩ | rfl | ⟨x₀, hx₀, rfl⟩)⟩
      · simp only [mem_horizTangentLine_iff] at hqL; linarith
      · rfl
      · simp only [mem_graphTangentLine_iff, hqx] at hqL
        have hx₀_lo : b < (x₀ : WithBot ℝ) := (mem_openInterval_iff.mp hx₀).1
        have hx₀_hi : x₀ < a := (mem_openInterval_iff.mp hx₀).2
        obtain ⟨m, hxm, hma⟩ := exists_between hx₀_hi
        have hm_mem : m ∈ openInterval b a :=
          mem_openInterval_iff.mpr ⟨hx₀_lo.trans (WithBot.coe_lt_coe.mpr hxm), hma⟩
        have h1 : f x₀ + deriv f x₀ * (m - x₀) < f m :=
          tangent_strict_ineq hf hx₀ hm_mem hxm.ne
        have h2 : f m + deriv f m * (a - m) ≤ fa := by
          have hlim' : Tendsto (fun t ↦ f m + deriv f m * (t - m)) (𝓝[<] a)
              (𝓝 (f m + deriv f m * (a - m))) :=
            ((continuous_const.add (continuous_const.mul
              (continuous_id.sub continuous_const))).continuousAt.tendsto).mono_left
              nhdsWithin_le_nhds
          refine le_of_tendsto_of_tendsto hlim' hlim ?_
          filter_upwards [eventually_nhdsWithin_iff.mpr
            (Metric.eventually_nhds_iff.mpr ⟨a - m, sub_pos.mpr hma, fun (t : ℝ) ht hta ↦ by
              rw [Real.dist_eq, abs_lt] at ht; exact (by linarith : m < t)⟩),
            self_mem_nhdsWithin] with t hmt hta
          exact (tangent_strict_ineq hf hm_mem
            (mem_openInterval_iff.mpr
              ⟨(mem_openInterval_iff.mp hm_mem).1.trans (WithBot.coe_lt_coe.mpr hmt), hta⟩)
            hmt.ne).le
        have hd_lt : deriv f x₀ < deriv f m := hf.strictMonoOn_deriv hx₀ hm_mem hxm
        have h3 : f x₀ + deriv f x₀ * (a - x₀) < fa := by
          have hmul : deriv f x₀ * (a - m) < deriv f m * (a - m) :=
            mul_lt_mul_of_pos_right hd_lt (sub_pos.mpr hma)
          linarith
        linarith
    intro L₁ h₁ L₂ h₂
    rw [honly L₁ h₁, honly L₂ h₂]
  exact (Set.ncard_le_one hsub.finite).mpr hsub

/-- Table 1 (`A₁ ∩ A₂`, graph of `f`): at any interior graph point `(x₀, f x₀)`, the unique
tangent line passing through it is `graphTangentLine f x₀`. -/
theorem tangentLines_eq_singleton_on_graph {b : WithBot ℝ} {a x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) (hx₀ : x₀ ∈ openInterval b a) :
    tangentLinesThrough b a f (vec2 x₀ (f x₀)) = {graphTangentLine f x₀} := by
  ext L
  simp only [Set.mem_singleton_iff, mem_tangentLinesThrough_iff]
  constructor
  · rintro ⟨hqL, (⟨_, rfl⟩ | rfl | ⟨x₁, hx₁, rfl⟩)⟩
    · simp only [mem_horizTangentLine_iff, vec2_one] at hqL
      exact False.elim ((hf.pos hx₀).ne' hqL)
    · simp only [mem_vertTangentLine_iff, vec2_zero] at hqL
      exact False.elim ((mem_openInterval_iff.mp hx₀).2.ne hqL)
    · simp only [mem_graphTangentLine_iff, vec2_zero, vec2_one] at hqL
      by_cases hxeq : x₁ = x₀
      · subst hxeq; rfl
      · exact False.elim ((tangent_strict_ineq hf hx₁ hx₀ hxeq).ne hqL.symm)
  · rintro rfl
    exact ⟨by simp, Or.inr (Or.inr ⟨x₀, hx₀, rfl⟩)⟩

/-- Table 1 (`A₁ ∩ A₂`, graph of `f`): `ncard` at any interior graph point equals `1`. -/
theorem tangentLines_ncard_eq_one_on_graph {b : WithBot ℝ} {a x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IsTangencyGraph b a f) (hx₀ : x₀ ∈ openInterval b a) :
    (tangentLinesThrough b a f (vec2 x₀ (f x₀))).ncard = 1 := by
  rw [tangentLines_eq_singleton_on_graph hf hx₀, Set.ncard_singleton]

end Papers.arxiv_2609_10179
