module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Santos, Kurios Iuri Pinheiro de
   Melo Queiroz, Samaherni Morais Dias, Tiago Roux Oliveira, "Multi-Observer Output Feedback
   Stabilization of a Class of Uncertain Nonminimum-Phase Systems", arXiv:2608.15468 (v1),
   https://arxiv.org/abs/2608.15468v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15468.MultiObserver
public import Papers.arxiv_2608_15468.NormalForm
public import Papers.arxiv_2608_15468.OutputFeedbackExistence
public import Papers.arxiv_2608_15468.OutputFeedbackReaching
public import Papers.arxiv_2608_15468.OutputFeedbackStability
public import Papers.arxiv_2608_15468.StateFeedbackSMC

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.DifferentialInclusion
import PaperLib.Analysis.ODE.HurwitzISS
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Singular-Perturbation Output-Feedback Stabilization

Formalization of the global absorbing-ball small-gain argument, the Section 4.4 global
multi-observer output-feedback singular-perturbation stabilization theorem, and its Section 2
plant-coordinate consequence of:

Roberto Santos, Kurios Iuri Pinheiro de Melo Queiroz, Samaherni Morais Dias, and
Tiago Roux Oliveira, *"Multi-Observer Output Feedback Stabilization of a Class of Uncertain
Nonminimum-Phase Systems"*, `arXiv:2608.15468v1` (2026), under standard Lean axioms.

## Main declarations

* `outputFeedback_stabilization`: main global singular-perturbation stabilization theorem proving
  existence of `ε₀ > 0` independent of initial states `(η(t₀), y(t₀), yHat(t₀), Z(t₀))` and
  uncertainties `(ΔA₁, ΔB₁) ∈ Ω` such that for every `ε ∈ (0, ε₀)`, every closed-loop Filippov
  trajectory is uniformly bounded on `[t₀, ∞)`, reaches `slidingVar K (ηHat t) (y t) = 0` in
  finite time, and satisfies `s(t) → 0`, `η(t) → 0`, `y(t) → 0`, `ηHat(t) → 0`, and
  `δ(η(t), y(t), t) - d(t) → 0` as `t → ∞`.
* `outputFeedback_plant_stabilization`: Section 2 plant-coordinate corollary proving
  `matCLM T (x t) → 0` (eq. `(7)`) and `x t → 0` under invertible normal-form coordinate matrix `T`
  (`IsUnit T.det`).

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 2, equation `(7)`:
  `outputFeedback_plant_stabilization`.
- Section 4.4 (`Stability Analysis`, `nonMinimum.tex:420-551`), main `Theorem` and proof:
  `outputFeedback_stabilization`.

## Formalization Notes

See `README.md#formalization-notes` for the distinction between the ideal reduced-order
observer used in the Section 4.4 Lyapunov derivation (`IsOutputFeedbackFilippovSol`) and the
substituted reduced-order observer written in eq. `(33)` (`nonMinimum.tex:364-367`,
`IsSubstitutedOutputFeedbackFilippovSol`, refuted in closed loop by
`substitutedObserver_closedLoop_counterexample`), and the uniform Lipschitz regularity on `d`.
-/

public section

namespace Papers.arxiv_2608_15468

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Section 4.4: Global Absorbing Ball via Small-Gain Analysis -/

section GlobalStabilization

private abbrev OGJoint (m : ℕ) :=
  (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))

private noncomputable def ogScToEuclid : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := scalarToEuclid
  map_add' := scalarToEuclid_add
  map_smul' := scalarToEuclid_smul
  cont := continuous_scalarToEuclid

private noncomputable def ogProjEta (m : ℕ) : OGJoint m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def ogProjY (m : ℕ) : OGJoint m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def ogProjYHat (m : ℕ) : OGJoint m →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def ogProjZ (m : ℕ) : OGJoint m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private lemma ac_interval_exp_bound {z g : ℝ → ℝ} {ε a b M_g : ℝ} (hε : 0 < ε) (hab : a ≤ b)
    (_hMg : 0 ≤ M_g)
    (hz_ac : ODE.IsAbsolutelyContinuousOn z a b)
    (hz_ae : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt z (g s - z s / ε) s)
    (hg_int : IntervalIntegrable g volume a b)
    (hg_bdd : ∀ᵐ s ∂volume.restrict (Icc a b), |g s| ≤ M_g) :
    |z b| ≤ |z a| * Real.exp (-(b - a) / ε) + ε * M_g * (1 - Real.exp (-(b - a) / ε)) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have hF_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ Real.exp (s / ε) * z s) a b := by
    have hz_ac_int : AbsolutelyContinuousOnInterval z a b :=
      hz_ac.absolutelyContinuousOnInterval hab
    have hexp_cd : ContDiffOn ℝ 1 (fun s : ℝ ↦ Real.exp (s / ε)) (uIcc a b) :=
      (Real.contDiff_exp.comp (contDiff_id.div_const ε)).contDiffOn
    have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (s / ε)) a b :=
      hexp_cd.absolutelyContinuousOnInterval
    exact ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
      (hexp_ac.mul hz_ac_int)
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (s / ε)) := by fun_prop
  have hh_int : IntervalIntegrable (fun s ↦ Real.exp (s / ε) * g s) volume a b :=
    hg_int.continuousOn_mul hexp_cont.continuousOn
  have hF_deriv : ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt (fun r ↦ Real.exp (r / ε) * z r) (Real.exp (s / ε) * g s) s := by
    filter_upwards [hz_ae] with s hzs
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (r / ε)) (Real.exp (s / ε) * (1 / ε)) s := by
      simpa using ((hasDerivAt_id s).div_const ε).exp
    refine (hexp_d.mul hzs).congr_deriv ?_; field_simp [hε.ne']; ring
  obtain ⟨vF, hvF_int, hF_rep⟩ := hF_ac
  have hF_ae_v := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hvF_int hF_rep
  have hF_eq : Real.exp (b / ε) * z b - Real.exp (a / ε) * z a =
      ∫ y in a..b, Real.exp (y / ε) * g y := by
    have hv_eq : ∀ᵐ s ∂volume.restrict (Icc a b), vF s = Real.exp (s / ε) * g s := by
      filter_upwards [hF_ae_v, hF_deriv] with s hd1 hd2
      exact hd1.unique hd2
    have hv_uIoc : ∀ᵐ s ∂volume, s ∈ uIoc a b → vF s = Real.exp (s / ε) * g s := by
      rw [uIoc_of_le hab]
      exact (ae_restrict_iff' measurableSet_Ioc).mp
        (MeasureTheory.ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hv_eq)
    have hrep_b := hF_rep b ⟨hab, le_rfl⟩
    rw [intervalIntegral.integral_congr_ae hv_uIoc] at hrep_b
    linarith
  have hmul := congrArg (fun x : ℝ ↦ Real.exp (-b / ε) * x) hF_eq.symm
  rw [← intervalIntegral.integral_const_mul] at hmul
  have hint_congr : (∫ τ in a..b, Real.exp (-b / ε) * (Real.exp (τ / ε) * g τ)) =
      ∫ τ in a..b, Real.exp (-(b - τ) / ε) * g τ :=
    intervalIntegral.integral_congr fun τ _ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlhs : Real.exp (-b / ε) * (Real.exp (b / ε) * z b - Real.exp (a / ε) * z a) =
      z b - z a * Real.exp (-(b - a) / ε) := by
    rw [mul_sub]; congr 1
    · rw [← mul_assoc, ← Real.exp_add, ← add_div, neg_add_cancel, zero_div, Real.exp_zero, one_mul]
    · rw [mul_comm (Real.exp (a / ε)) (z a), ← mul_assoc, mul_comm (Real.exp (-b / ε)) (z a),
        mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hint_congr, hlhs] at hmul
  have hvoc : z b = z a * Real.exp (-(b - a) / ε) + ∫ τ in a..b, Real.exp (-(b - τ) / ε) * g τ := by
    linarith
  have hexp_b_cont : Continuous (fun τ : ℝ ↦ Real.exp (-(b - τ) / ε)) := by fun_prop
  have hint_prod : IntervalIntegrable (fun τ ↦ Real.exp (-(b - τ) / ε) * g τ) volume a b :=
    hg_int.continuousOn_mul hexp_b_cont.continuousOn
  have hdom : IntervalIntegrable (fun τ ↦ Real.exp (-(b - τ) / ε) * M_g) volume a b :=
    (hexp_b_cont.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc hab
  have hae_le : (fun τ ↦ |Real.exp (-(b - τ) / ε) * g τ|) ≤ᵐ[volume.restrict (Icc a b)]
      fun τ ↦ Real.exp (-(b - τ) / ε) * M_g := by
    filter_upwards [hg_bdd] with τ hτ
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hτ (Real.exp_pos _).le
  have hint_abs : |∫ τ in a..b, Real.exp (-(b - τ) / ε) * g τ| ≤
      ε * M_g * (1 - Real.exp (-(b - a) / ε)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine (intervalIntegral.integral_mono_ae_restrict hab hint_prod.abs hdom hae_le).trans_eq ?_
    rw [intervalIntegral.integral_mul_const]
    have hF : ∀ τ ∈ uIcc a b,
        HasDerivAt (fun r : ℝ ↦ ε * Real.exp (-(b - r) / ε)) (Real.exp (-(b - τ) / ε)) τ :=
      fun τ _ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ -(b - r) / ε) (1 / ε) τ :=
          ((hasDerivAt_const τ b).fun_sub (hasDerivAt_id τ)).neg.div_const ε |>.congr_deriv
            (by ring)
        refine (hlin.exp.const_mul ε).congr_deriv ?_
        rw [mul_left_comm, mul_one_div_cancel hε.ne', mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hexp_b_cont.intervalIntegrable a b), sub_self, neg_zero, zero_div, Real.exp_zero]
    ring
  rw [hvoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ hint_abs)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma abs_sub_le_of_interval_dissipation {σ_fn w_fn e_norm : ℝ → ℝ}
    {a b μ_σ C_e : ℝ} (hab : a ≤ b) (hμσ : 0 < μ_σ) (hCe : C_e ≤ μ_σ / 2)
    (hσ_ac : ODE.IsAbsolutelyContinuousOn σ_fn a b)
    (hσ_cont : ContinuousOn σ_fn (Icc a b))
    (he_le : ∀ s ∈ Icc a b, e_norm s ≤ C_e)
    (hderiv_pos : ∀ᵐ s ∂volume.restrict (Icc a b),
      0 < σ_fn s → w_fn s < σ_fn s → deriv σ_fn s ≤ -μ_σ + e_norm s)
    (hderiv_neg : ∀ᵐ s ∂volume.restrict (Icc a b),
      σ_fn s < 0 → w_fn s < -σ_fn s → μ_σ - e_norm s ≤ deriv σ_fn s)
    {W_b : ℝ} (hW : ∀ s ∈ Icc a b, w_fn s ≤ W_b) (hW_nn : 0 ≤ W_b) :
    |σ_fn b| ≤ max (|σ_fn a| - (μ_σ / 2) * (b - a)) W_b := by
  by_contra hlt; push Not at hlt
  have hgt_W : W_b < |σ_fn b| := (le_max_right _ _).trans_lt hlt
  have hgt_lin : |σ_fn a| - (μ_σ / 2) * (b - a) < |σ_fn b| := (le_max_left _ _).trans_lt hlt
  have ha_lt_b : a < b := by
    refine lt_of_le_of_ne hab fun heq ↦ ?_
    subst heq; simp only [sub_self, mul_zero, sub_zero] at hgt_lin; exact hgt_lin.false
  let S : Set ℝ := Icc a b ∩ {s | |σ_fn s| ≤ W_b}
  have hW_lt_or_mem : ∃ a' ∈ Icc a b, (∀ s ∈ Ioc a' b, W_b < |σ_fn s|) ∧
      ((a' = a ∧ W_b < |σ_fn a|) ∨ |σ_fn a'| = W_b) := by
    by_cases hS_ne : S.Nonempty
    · have hS_closed : IsClosed S :=
        hσ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_bdd : BddAbove S := ⟨b, fun s hs ↦ hs.1.2⟩
      have ha'_mem := hS_closed.csSup_mem hS_ne hS_bdd
      have ha'_lt_b : sSup S < b := by
        refine lt_of_le_of_ne ha'_mem.1.2 fun heq ↦ ?_
        have hbS : |σ_fn b| ≤ W_b := by simpa [heq] using ha'_mem.2
        linarith
      have hgt_on : ∀ s ∈ Ioc (sSup S) b, W_b < |σ_fn s| := fun s hs ↦ by
        by_contra hle; push Not at hle
        have hsS : s ∈ S := ⟨⟨ha'_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩
        exact notMem_of_csSup_lt hs.1 hS_bdd hsS
      have ha'_eq : |σ_fn (sSup S)| = W_b := by
        refine le_antisymm ha'_mem.2 ?_
        by_contra hlt'
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
          (hσ_cont.norm (sSup S) ha'_mem.1) ((W_b - |σ_fn (sSup S)|) / 2) (by linarith)
        let s' := min b (sSup S + δ / 2)
        have hs'_gt : sSup S < s' := lt_min ha'_lt_b (by linarith)
        have hs'_le : s' ≤ b := min_le_left _ _
        have hs'_in : s' ∈ Icc a b := ⟨ha'_mem.1.1.trans hs'_gt.le, hs'_le⟩
        have hdist : dist |σ_fn s'| |σ_fn (sSup S)| < (W_b - |σ_fn (sSup S)|) / 2 :=
          hball hs'_in (by
            have h0 : 0 ≤ s' - sSup S := sub_nonneg.mpr hs'_gt.le
            rw [Real.dist_eq, abs_of_nonneg h0]
            exact (sub_le_sub_right (min_le_right _ _) _).trans_lt (by linarith))
        have hgt' := hgt_on s' ⟨hs'_gt, hs'_le⟩
        rw [Real.dist_eq] at hdist
        linarith [le_abs_self (|σ_fn s'| - |σ_fn (sSup S)|)]
      exact ⟨sSup S, ha'_mem.1, hgt_on, Or.inr ha'_eq⟩
    · refine ⟨a, left_mem_Icc.mpr hab, fun s hs ↦ ?_, Or.inl ⟨rfl, ?_⟩⟩
      · exact lt_of_not_ge fun hle ↦ hS_ne ⟨s, ⟨hs.1.le, hs.2⟩, hle⟩
      · exact lt_of_not_ge fun hle ↦ hS_ne ⟨a, left_mem_Icc.mpr hab, hle⟩
  obtain ⟨a', ha'_mem, hgt_Ioc, ha'_case⟩ := hW_lt_or_mem
  have ha'_lt_b : a' < b := by
    refine lt_of_le_of_ne ha'_mem.2 fun heq ↦ ?_
    rcases ha'_case with ⟨rfl, _⟩ | ha'_eq
    · linarith
    · subst heq; linarith
  have hnonzero : ∀ s ∈ Ioc a' b, σ_fn s ≠ 0 := fun s hs h0 ↦ by
    have := hgt_Ioc s hs; rw [h0, abs_zero] at this; linarith
  have hcont_sub : ContinuousOn σ_fn (Icc a' b) :=
    hσ_cont.mono (Icc_subset_Icc_left ha'_mem.1)
  obtain ⟨vσ, hvσ_int, hσ_rep⟩ := hσ_ac
  have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hvσ_int hσ_rep
  have hsub_u : uIcc a' b ⊆ uIcc a b := by
    rw [uIcc_of_le ha'_lt_b.le, uIcc_of_le hab]; exact Icc_subset_Icc_left ha'_mem.1
  have hsub_a : uIcc a a' ⊆ uIcc a b := by
    rw [uIcc_of_le ha'_mem.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ha'_mem.2
  have hvσ_sub := hvσ_int.mono_set hsub_u
  have hσ_diff_eq : σ_fn b - σ_fn a' = ∫ s in a'..b, vσ s := by
    have h1 := hσ_rep b ⟨hab, le_rfl⟩
    have h2 := hσ_rep a' ha'_mem
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hvσ_int.mono_set hsub_a) hvσ_sub
    linarith
  have hae_v_eq : ∀ᵐ s ∂volume.restrict (Icc a' b), vσ s = deriv σ_fn s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ha'_mem.1) hae_d]
      with s hs
    exact hs.deriv.symm
  have hsub_icc : Icc a' b ⊆ Icc a b := Icc_subset_Icc_left ha'_mem.1
  have ha'_gt_abs : |σ_fn a'| - (μ_σ / 2) * (b - a') < |σ_fn b| := by
    rcases ha'_case with ⟨rfl, _⟩ | ha'_eq
    · exact hgt_lin
    · rw [ha'_eq]
      have : 0 ≤ (μ_σ / 2) * (b - a') := by positivity
      linarith
  have hnhds_Ioi_Icc : 𝓝[>] a' ≤ 𝓝[Icc a' b] a' :=
    nhdsWithin_le_iff.mpr
      (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ha'_lt_b, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩)
  rcases lt_or_gt_of_ne (hnonzero b ⟨ha'_lt_b, le_rfl⟩) with hb_neg | hb_pos
  · have hneg_Ioc : ∀ s ∈ Ioc a' b, σ_fn s < 0 := fun s hs ↦ by
      by_contra hge; push Not at hge
      have hs_pos : 0 < σ_fn s := lt_of_le_of_ne hge (hnonzero s hs).symm
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.2
        (hσ_cont.mono (Icc_subset_Icc (ha'_mem.1.trans hs.1.le) le_rfl)) ⟨hb_neg.le, hs_pos.le⟩
      exact hnonzero r ⟨hs.1.trans_le hr.1, hr.2⟩ hr0
    have ha'_nonpos : σ_fn a' ≤ 0 := by
      have htend : Tendsto σ_fn (𝓝[>] a') (𝓝 (σ_fn a')) :=
        (hcont_sub.continuousWithinAt (left_mem_Icc.mpr ha'_lt_b.le)).mono_left hnhds_Ioi_Icc
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT ha'_lt_b] with s hs
      exact (hneg_Ioc s ⟨hs.1, hs.2.le⟩).le
    have hae_ge : ∀ᵐ s ∂volume.restrict (Icc a' b), μ_σ / 2 ≤ vσ s := by
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
      filter_upwards
        [MeasureTheory.ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_v_eq,
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans hsub_icc) hderiv_neg,
        ae_restrict_mem measurableSet_Ioo] with s hveq hneg hs_mem
      have hneg_s : σ_fn s < 0 := hneg_Ioc s ⟨hs_mem.1, hs_mem.2.le⟩
      have hgt_s : W_b < -σ_fn s := by
        simpa [abs_of_neg hneg_s] using hgt_Ioc s ⟨hs_mem.1, hs_mem.2.le⟩
      have hw_lt : w_fn s < -σ_fn s := (hW s (hsub_icc (Ioo_subset_Icc_self hs_mem))).trans_lt hgt_s
      have he_s : e_norm s ≤ C_e := he_le s (hsub_icc (Ioo_subset_Icc_self hs_mem))
      have hd_ge := hneg hneg_s hw_lt
      linarith [hveq]
    have hint_ge : (μ_σ / 2) * (b - a') ≤ ∫ s in a'..b, vσ s := by
      have hconst : ∫ _ in a'..b, μ_σ / 2 = (μ_σ / 2) * (b - a') := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_ae_restrict ha'_lt_b.le intervalIntegrable_const
        hvσ_sub hae_ge
    rw [abs_of_neg hb_neg, abs_of_nonpos ha'_nonpos] at ha'_gt_abs
    linarith
  · have hpos_Ioc : ∀ s ∈ Ioc a' b, 0 < σ_fn s := fun s hs ↦ by
      by_contra hle; push Not at hle
      have hs_neg : σ_fn s < 0 := lt_of_le_of_ne hle (hnonzero s hs)
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs.2
        (hσ_cont.mono (Icc_subset_Icc (ha'_mem.1.trans hs.1.le) le_rfl)) ⟨hs_neg.le, hb_pos.le⟩
      exact hnonzero r ⟨hs.1.trans_le hr.1, hr.2⟩ hr0
    have ha'_nonneg : 0 ≤ σ_fn a' := by
      have htend : Tendsto σ_fn (𝓝[>] a') (𝓝 (σ_fn a')) :=
        (hcont_sub.continuousWithinAt (left_mem_Icc.mpr ha'_lt_b.le)).mono_left hnhds_Ioi_Icc
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT ha'_lt_b] with s hs
      exact (hpos_Ioc s ⟨hs.1, hs.2.le⟩).le
    have hae_le : ∀ᵐ s ∂volume.restrict (Icc a' b), vσ s ≤ -(μ_σ / 2) := by
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
      filter_upwards
        [MeasureTheory.ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_v_eq,
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans hsub_icc) hderiv_pos,
        ae_restrict_mem measurableSet_Ioo] with s hveq hpos hs_mem
      have hpos_s : 0 < σ_fn s := hpos_Ioc s ⟨hs_mem.1, hs_mem.2.le⟩
      have hgt_s : W_b < σ_fn s := by
        simpa [abs_of_pos hpos_s] using hgt_Ioc s ⟨hs_mem.1, hs_mem.2.le⟩
      have hw_lt : w_fn s < σ_fn s := (hW s (hsub_icc (Ioo_subset_Icc_self hs_mem))).trans_lt hgt_s
      have he_s : e_norm s ≤ C_e := he_le s (hsub_icc (Ioo_subset_Icc_self hs_mem))
      have hd_le := hpos hpos_s hw_lt
      linarith [hveq]
    have hint_le : ∫ s in a'..b, vσ s ≤ -(μ_σ / 2) * (b - a') := by
      have hconst : ∫ _ in a'..b, -(μ_σ / 2) = -(μ_σ / 2) * (b - a') := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_ae_restrict ha'_lt_b.le hvσ_sub
        intervalIntegrable_const hae_le
    rw [abs_of_pos hb_pos, abs_of_nonneg ha'_nonneg] at ha'_gt_abs
    linarith

private lemma global_small_gain_interval_bounds {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ ΔB₁ k_p c : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {d : ℝ → ℝ} {ε t₀ T₁ : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    {M_d M_Δ C_e K_K α_K T : ℝ}
    (hk_p : k_p ≠ 0) (hc : 0 < c) (hε : 0 < ε) (hMd : 0 ≤ M_d) (hMΔ : 0 ≤ M_Δ)
    (hCe_nn : 0 ≤ C_e) (hKK : 0 < K_K) (hαK : 0 < α_K)
    (ht₀T₁ : t₀ ≤ T₁) (hT₁T : T₁ ≤ T)
    (hd_le : ∀ t ≥ t₀, |d t| ≤ M_d) (hΔA : ‖ΔA₁‖ ≤ M_Δ) (hΔB : |ΔB₁| ≤ M_Δ)
    (he_le : ∀ t ≥ T₁, ‖η t - ηHat t‖ ≤ C_e)
    (hCe_small : ‖K * L * Abar₁‖ * C_e ≤ (|k_p| * c) / 2)
    (hdecay : ∀ r : ℝ, 0 ≤ r →
      ‖NormedSpace.exp (r • matCLM (A₀ + B₀ * K))‖ ≤ K_K * Real.exp (-α_K * r))
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
      (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
      yHat y η Z ηHat)
    {M_η M_y M_σ W_b : ℝ}
    (hM_η : 0 ≤ M_η) (hM_y : 0 ≤ M_y) (hM_σ : 0 ≤ M_σ) (hW_b : 0 ≤ W_b)
    (h_η : ∀ s ∈ Icc T₁ T, ‖η s‖ ≤ M_η)
    (h_y : ∀ s ∈ Icc T₁ T, |y s| ≤ M_y)
    (h_σ : ∀ s ∈ Icc T₁ T, |yHat s - (matCLM K (ηHat s)) 0| ≤ M_σ)
    (h_w : ∀ s ∈ Icc T₁ T, |yHat s - y s| ≤ W_b) :
    let w₀ : ℝ := |yHat T₁ - y T₁|
    let σ₀ : ℝ := |yHat T₁ - (matCLM K (ηHat T₁)) 0|
    let η₀ : ℝ := ‖η T₁‖
    let g_w_b : ℝ := ‖Abar₁‖ * C_e + |k_p| * M_d + M_Δ * M_η + M_Δ * M_y
    |yHat T - y T| ≤ w₀ * Real.exp (-(T - T₁) / ε) + ε * g_w_b ∧
    |yHat T - (matCLM K (ηHat T)) 0| ≤ max (σ₀ - (|k_p| * c / 2) * (T - T₁)) W_b ∧
    ‖η T‖ ≤ K_K * Real.exp (-α_K * (T - T₁)) * η₀ +
      (K_K / α_K) * (‖B₀‖ * (M_σ + W_b) + ‖B₀ * K‖ * C_e) ∧
    |y T| ≤ ‖K‖ * (‖η T‖ + C_e) + M_σ + W_b := by
  intro w₀ σ₀ η₀ g_w_b
  have hk_pos : 0 < |k_p| := abs_pos.mpr hk_p
  have hgwb_nn : 0 ≤ g_w_b := by dsimp only [g_w_b]; positivity
  obtain ⟨hηHat_eq, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  have hw_T : |yHat T - y T| ≤ w₀ * Real.exp (-(T - T₁) / ε) + ε * g_w_b := by
    rcases eq_or_lt_of_le hT₁T with rfl | hT₁T_lt
    · simp only [sub_self, zero_div, neg_zero, Real.exp_zero, mul_one, w₀]
      exact le_add_of_nonneg_right (mul_nonneg hε.le hgwb_nn)
    have ht₀T_lt : t₀ < T := ht₀T₁.trans_lt hT₁T_lt
    obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 T ht₀T_lt
    let γ : ℝ → OGJoint m := fun s ↦ ((η s, y s), (yHat s, Z s))
    let P_w : OGJoint m →L[ℝ] ℝ := ogProjYHat m - ogProjY m
    have hv_w : IntervalIntegrable (fun s ↦ P_w (v s)) volume t₀ T :=
      ⟨P_w.integrable_comp hv_int.1, P_w.integrable_comp hv_int.2⟩
    have hw_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ yHat s - y s) T₁ T := by
      have hsub : uIcc T₁ T ⊆ uIcc t₀ T := by
        rw [uIcc_of_le hT₁T_lt.le, uIcc_of_le ht₀T_lt.le]; exact Icc_subset_Icc_left ht₀T₁
      refine ⟨fun s ↦ P_w (v s), hv_w.mono_set hsub, fun s hs ↦ ?_⟩
      have hsub_s : uIcc t₀ s ⊆ uIcc t₀ T :=
        uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le (ht₀T₁.trans hs.1) hs.2)
      have hsub_t1 : uIcc t₀ T₁ ⊆ uIcc t₀ T :=
        uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht₀T₁ hT₁T)
      have h1 := congrArg P_w (hrep s ⟨ht₀T₁.trans hs.1, hs.2⟩)
      have h2 := congrArg P_w (hrep T₁ ⟨ht₀T₁, hT₁T⟩)
      change yHat s - y s = P_w (γ t₀ + ∫ r in t₀..s, v r) at h1
      change yHat T₁ - y T₁ = P_w (γ t₀ + ∫ r in t₀..T₁, v r) at h2
      dsimp only
      rw [h1, h2, map_add, map_add,
        ← P_w.intervalIntegral_comp_comm (hv_int.mono_set hsub_s),
        ← P_w.intervalIntegral_comp_comm (hv_int.mono_set hsub_t1)]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hv_w.mono_set hsub_t1) (hv_w.mono_set (uIcc_subset_uIcc
          (mem_uIcc_of_le ht₀T₁ hT₁T) (mem_uIcc_of_le (ht₀T₁.trans hs.1) hs.2)))
      linarith
    have hae_sub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀T₁) hae
    let g_w : ℝ → ℝ := fun s ↦ -(matCLM Abar₁ (η s - ηHat s)) 0 -
      (k_p * d s + ((matCLM ΔA₁ (η s)) 0 + ΔB₁ * y s))
    have hw_ae : ∀ᵐ s ∂volume.restrict (Icc T₁ T),
        HasDerivAt (fun r ↦ yHat r - y r) (g_w s - (yHat s - y s) / ε) s := by
      have hae_orig := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T_lt.le hv_int hrep
      have hae_orig_sub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀T₁) hae_orig
      filter_upwards [hae_orig_sub, hae_sub, ae_restrict_mem measurableSet_Icc] with s hdv hmem hs
      rcases hmem with ⟨u, _, hveq⟩
      have hderiv_pw : HasDerivAt (fun r ↦ yHat r - y r) (P_w (v s)) s :=
        P_w.hasFDerivAt.comp_hasDerivAt s hdv
      have hηHat_s : Z s + matCLM L (scalarToEuclid (y s)) = ηHat s :=
        (hηHat_eq s (ht₀T₁.trans hs.1)).symm
      refine hderiv_pw.congr_deriv ?_
      rw [hveq]
      dsimp only [P_w, ogProjYHat, ogProjY, g_w]
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hηHat_s, matCLM_add,
        add_apply, PiLp.add_apply, map_sub, PiLp.sub_apply]
      ring
    have hη_c : ContinuousOn η (Icc T₁ T) :=
      ((ogProjEta m).continuous.comp_continuousOn hinc.1).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀T₁))
    have hy_c : ContinuousOn y (Icc T₁ T) :=
      ((ogProjY m).continuous.comp_continuousOn hinc.1).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀T₁))
    have hZ_c : ContinuousOn Z (Icc T₁ T) :=
      ((ogProjZ m).continuous.comp_continuousOn hinc.1).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀T₁))
    have hgw_bdd : ∀ᵐ s ∂volume.restrict (Icc T₁ T), |g_w s| ≤ g_w_b := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have h1 : |(matCLM Abar₁ (η s - ηHat s)) 0| ≤ ‖Abar₁‖ * C_e :=
        (abs_rowMul_le Abar₁ _).trans (mul_le_mul_of_nonneg_left (he_le s hs.1) (norm_nonneg _))
      have h2 : |k_p * d s| ≤ |k_p| * M_d := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd_le s (ht₀T₁.trans hs.1)) hk_pos.le
      have h3 : |(matCLM ΔA₁ (η s)) 0| ≤ M_Δ * M_η :=
        (abs_rowMul_le ΔA₁ (η s)).trans (mul_le_mul hΔA (h_η s hs) (norm_nonneg _) hMΔ)
      have h4 : |ΔB₁ * y s| ≤ M_Δ * M_y := by
        rw [abs_mul]; exact mul_le_mul hΔB (h_y s hs) (abs_nonneg _) hMΔ
      dsimp only [g_w, g_w_b]
      calc |-(matCLM Abar₁ (η s - ηHat s)) 0 -
            (k_p * d s + ((matCLM ΔA₁ (η s)) 0 + ΔB₁ * y s))|
          ≤ |-(matCLM Abar₁ (η s - ηHat s)) 0| +
              |k_p * d s + ((matCLM ΔA₁ (η s)) 0 + ΔB₁ * y s)| := abs_sub _ _
        _ ≤ |(matCLM Abar₁ (η s - ηHat s)) 0| +
              (|k_p * d s| + (|(matCLM ΔA₁ (η s)) 0| + |ΔB₁ * y s|)) :=
            add_le_add (abs_neg _).le
              ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)))
        _ ≤ ‖Abar₁‖ * C_e + |k_p| * M_d + M_Δ * M_η + M_Δ * M_y := by linarith
    have hgw_int : IntervalIntegrable g_w volume T₁ T := by
      have hae_gw_meas : AEStronglyMeasurable g_w (volume.restrict (Icc T₁ T)) := by
        have hv_diff_meas : AEStronglyMeasurable (fun s ↦ P_w (v s) + (yHat s - y s) / ε)
            (volume.restrict (Icc T₁ T)) := by
          have hv_m : AEStronglyMeasurable (fun s ↦ P_w (v s)) (volume.restrict (Icc T₁ T)) := by
            rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
            exact (hv_w.mono_set (by
              rw [uIcc_of_le hT₁T_lt.le, uIcc_of_le ht₀T_lt.le]
              exact Icc_subset_Icc_left ht₀T₁)).1.aestronglyMeasurable
          have hyHat_c : ContinuousOn yHat (Icc T₁ T) :=
            ((ogProjYHat m).continuous.comp_continuousOn hinc.1).mono
              (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀T₁))
          exact hv_m.add (((hyHat_c.sub hy_c).div_const ε).aestronglyMeasurable measurableSet_Icc)
        refine hv_diff_meas.congr ?_
        filter_upwards [hae_sub, ae_restrict_mem measurableSet_Icc] with s hmem hs
        rcases hmem with ⟨u, _, hveq⟩
        rw [hveq]
        have hηHat_s : Z s + matCLM L (scalarToEuclid (y s)) = ηHat s :=
          (hηHat_eq s (ht₀T₁.trans hs.1)).symm
        dsimp only [P_w, ogProjYHat, ogProjY, g_w]
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hηHat_s, matCLM_add,
          add_apply, PiLp.add_apply, map_sub, PiLp.sub_apply]
        ring
      have hae_gw_bdd : ∀ᵐ s ∂volume.restrict (Icc T₁ T), ‖g_w s‖ ≤ g_w_b :=
        hgw_bdd.mono fun _ h ↦ by rwa [Real.norm_eq_abs]
      exact intervalIntegrable_iff_integrableOn_Icc_of_le hT₁T_lt.le |>.mpr
        (IntegrableOn.of_bound (measure_Icc_lt_top) hae_gw_meas g_w_b hae_gw_bdd)
    have hbound := ac_interval_exp_bound hε hT₁T_lt.le hgwb_nn hw_ac hw_ae hgw_int hgw_bdd
    have h1sub : 1 - Real.exp (-(T - T₁) / ε) ≤ 1 := by
      linarith [Real.exp_pos (-(T - T₁) / ε)]
    exact hbound.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left h1sub (mul_nonneg hε.le hgwb_nn)).trans_eq (mul_one _)))
  have hσ_T : |yHat T - (matCLM K (ηHat T)) 0| ≤ max (σ₀ - (|k_p| * c / 2) * (T - T₁)) W_b := by
    rcases eq_or_lt_of_le hT₁T with rfl | hT₁T_lt
    · simp only [sub_self, mul_zero, sub_zero, σ₀]; exact le_max_left _ _
    have ht₀T_lt : t₀ < T := ht₀T₁.trans_lt hT₁T_lt
    obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 T ht₀T_lt
    let γ : ℝ → OGJoint m := fun s ↦ ((η s, y s), (yHat s, Z s))
    let P_σ : OGJoint m →L[ℝ] ℝ :=
      ogProjYHat m -
        ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (matCLM K)).comp
          (ogProjZ m + ((matCLM L).comp ogScToEuclid).comp (ogProjY m))
    have hP_apply : ∀ s ≥ t₀, P_σ (γ s) = yHat s - (matCLM K (ηHat s)) 0 := fun s hs ↦ by
      dsimp only [P_σ, ogProjYHat, ogProjZ, ogProjY, ogScToEuclid, γ]
      simp only [sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, PiLp.proj_apply]
      rw [hηHat_eq s hs]
    have hv_σ : IntervalIntegrable (fun s ↦ P_σ (v s)) volume t₀ T :=
      ⟨P_σ.integrable_comp hv_int.1, P_σ.integrable_comp hv_int.2⟩
    have hσ_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ yHat s - (matCLM K (ηHat s)) 0) T₁ T := by
      have hsub : uIcc T₁ T ⊆ uIcc t₀ T := by
        rw [uIcc_of_le hT₁T_lt.le, uIcc_of_le ht₀T_lt.le]; exact Icc_subset_Icc_left ht₀T₁
      refine ⟨fun s ↦ P_σ (v s), hv_σ.mono_set hsub, fun s hs ↦ ?_⟩
      have hsub_s : uIcc t₀ s ⊆ uIcc t₀ T :=
        uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le (ht₀T₁.trans hs.1) hs.2)
      have hsub_t1 : uIcc t₀ T₁ ⊆ uIcc t₀ T :=
        uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht₀T₁ hT₁T)
      have h1 := congrArg P_σ (hrep s ⟨ht₀T₁.trans hs.1, hs.2⟩)
      have h2 := congrArg P_σ (hrep T₁ ⟨ht₀T₁, hT₁T⟩)
      rw [hP_apply s (ht₀T₁.trans hs.1)] at h1
      rw [hP_apply T₁ ht₀T₁] at h2
      change yHat s - (matCLM K (ηHat s)) 0 = P_σ (γ t₀ + ∫ r in t₀..s, v r) at h1
      change yHat T₁ - (matCLM K (ηHat T₁)) 0 = P_σ (γ t₀ + ∫ r in t₀..T₁, v r) at h2
      dsimp only
      rw [h1, h2, map_add, map_add,
        ← P_σ.intervalIntegral_comp_comm (hv_int.mono_set hsub_s),
        ← P_σ.intervalIntegral_comp_comm (hv_int.mono_set hsub_t1)]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hv_σ.mono_set hsub_t1) (hv_σ.mono_set (uIcc_subset_uIcc
          (mem_uIcc_of_le ht₀T₁ hT₁T) (mem_uIcc_of_le (ht₀T₁.trans hs.1) hs.2)))
      linarith
    have hσ_cont : ContinuousOn (fun s ↦ yHat s - (matCLM K (ηHat s)) 0) (Icc T₁ T) := by
      have hP_c : ContinuousOn (fun s ↦ P_σ (γ s)) (Icc T₁ T) :=
        (P_σ.continuous.comp_continuousOn hinc.1).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀T₁))
      exact hP_c.congr fun s hs ↦ (hP_apply s (ht₀T₁.trans hs.1)).symm
    have hae_orig := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T_lt.le hv_int hrep
    have hae_orig_sub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀T₁) hae_orig
    have hae_sub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀T₁) hae
    have hae_diff : ∀ᵐ s ∂volume.restrict (Icc T₁ T),
        deriv (fun r ↦ yHat r - (matCLM K (ηHat r)) 0) s = P_σ (v s) := by
      have hae_interior : ∀ᵐ s ∂volume.restrict (Ioo T₁ T),
          deriv (fun r ↦ yHat r - (matCLM K (ηHat r)) 0) s = P_σ (v s) := by
        filter_upwards
          [MeasureTheory.ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae_orig_sub,
          ae_restrict_mem measurableSet_Ioo] with s hdv hs_mem
        have hderiv_p : HasDerivAt (fun r ↦ P_σ (γ r)) (P_σ (v s)) s :=
          P_σ.hasFDerivAt.comp_hasDerivAt s hdv
        have hev_eq : (fun r ↦ yHat r - (matCLM K (ηHat r)) 0) =ᶠ[𝓝 s] fun r ↦ P_σ (γ r) := by
          have hs_gt : t₀ < s := ht₀T₁.trans_lt hs_mem.1
          filter_upwards [Ici_mem_nhds hs_gt] with r hr; exact (hP_apply r hr).symm
        exact (hderiv_p.congr_of_eventuallyEq hev_eq).deriv
      rwa [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    have hderiv_both : ∀ᵐ s ∂volume.restrict (Icc T₁ T),
        (0 < yHat s - (matCLM K (ηHat s)) 0 →
          |yHat s - y s| < yHat s - (matCLM K (ηHat s)) 0 →
          deriv (fun r ↦ yHat r - (matCLM K (ηHat r)) 0) s ≤
            -(|k_p| * c) + ‖K * L * Abar₁‖ * ‖η s - ηHat s‖) ∧
        (yHat s - (matCLM K (ηHat s)) 0 < 0 →
          |yHat s - y s| < -(yHat s - (matCLM K (ηHat s)) 0) →
          |k_p| * c - ‖K * L * Abar₁‖ * ‖η s - ηHat s‖ ≤
            deriv (fun r ↦ yHat r - (matCLM K (ηHat r)) 0) s) := by
      filter_upwards [hae_diff, hae_sub, ae_restrict_mem measurableSet_Icc] with
          s hdeq hmem hs
      rcases hmem with ⟨u, hu_mem, hveq⟩
      obtain ⟨w, hw_mem, hu_eq⟩ := mem_stateFeedbackSetValuedControl_iff.mp hu_mem
      have hηHat_s : Z s + matCLM L (scalarToEuclid (y s)) = ηHat s :=
        (hηHat_eq s (ht₀T₁.trans hs.1)).symm
      rw [hηHat_s] at hu_eq hw_mem
      let ls : ℝ := auxFilterVar ε (yHat s) (y s)
      let σs : ℝ := yHat s - (matCLM K (ηHat s)) 0
      let ss : ℝ := slidingVar K (ηHat s) (y s)
      have hP_rhs : P_σ (v s) =
          (matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s - ls -
          (matCLM (K * A₀) (ηHat s)) 0 - (matCLM (K * B₀) (scalarToEuclid (y s))) 0 +
          k_p * u - (matCLM (K * L * Abar₁) (η s - ηHat s)) 0 := by
        rw [hveq]
        dsimp only [P_σ, ogProjYHat, ogProjZ, ogProjY, ogScToEuclid, ls]
        simp only [sub_apply, add_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, PiLp.proj_apply, hηHat_s]
        have hδs : ((matCLM (Abar₁ + ΔA₁) (η s)) 0 + (Bbar₁ + ΔB₁) * y s + k_p * (u + d s)) -
            k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s) =
            (matCLM Abar₁ (η s)) 0 + Bbar₁ * y s := by
          rw [lumpedUncertainty_apply, matCLM_add, add_apply, PiLp.add_apply]
          rw [mul_add k_p u _, mul_add k_p u _, mul_add k_p (d s) _, mul_div_cancel₀ _ hk_p]
          ring
        have hKL_sub : (matCLM K (matCLM (A₀ - L * Abar₁) (ηHat s) +
            matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y s)) -
            matCLM L (scalarToEuclid (k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s))) +
            matCLM L (scalarToEuclid ((matCLM (Abar₁ + ΔA₁) (η s)) 0 +
              (Bbar₁ + ΔB₁) * y s + k_p * (u + d s))))) 0 =
            (matCLM (K * A₀) (ηHat s)) 0 + (matCLM (K * B₀) (scalarToEuclid (y s))) 0 +
            (matCLM (K * L * Abar₁) (η s - ηHat s)) 0 := by
          have hlin_L : -(matCLM L (scalarToEuclid
              (k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s)))) +
              matCLM L (scalarToEuclid ((matCLM (Abar₁ + ΔA₁) (η s)) 0 +
                (Bbar₁ + ΔB₁) * y s + k_p * (u + d s))) =
              matCLM L (scalarToEuclid ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s)) := by
            have h1 := congrArg (fun r ↦ matCLM L (scalarToEuclid r)) hδs
            rw [scalarToEuclid_sub, map_sub] at h1
            calc -(matCLM L (scalarToEuclid
                  (k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s)))) +
                  matCLM L (scalarToEuclid ((matCLM (Abar₁ + ΔA₁) (η s)) 0 +
                    (Bbar₁ + ΔB₁) * y s + k_p * (u + d s)))
                = matCLM L (scalarToEuclid ((matCLM (Abar₁ + ΔA₁) (η s)) 0 +
                    (Bbar₁ + ΔB₁) * y s + k_p * (u + d s))) -
                  matCLM L (scalarToEuclid
                    (k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s))) := by abel
              _ = matCLM L (scalarToEuclid ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s)) := h1
          have harg_eq : matCLM (A₀ - L * Abar₁) (ηHat s) +
              matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y s)) -
              matCLM L (scalarToEuclid
                (k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s))) +
              matCLM L (scalarToEuclid ((matCLM (Abar₁ + ΔA₁) (η s)) 0 +
                (Bbar₁ + ΔB₁) * y s + k_p * (u + d s))) =
              matCLM (A₀ - L * Abar₁) (ηHat s) +
              matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y s)) +
              matCLM L (scalarToEuclid ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s)) := by
            calc matCLM (A₀ - L * Abar₁) (ηHat s) +
                  matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y s)) -
                  matCLM L (scalarToEuclid
                    (k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s))) +
                  matCLM L (scalarToEuclid ((matCLM (Abar₁ + ΔA₁) (η s)) 0 +
                    (Bbar₁ + ΔB₁) * y s + k_p * (u + d s)))
                = (matCLM (A₀ - L * Abar₁) (ηHat s) +
                    matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y s))) +
                  (-(matCLM L (scalarToEuclid
                    (k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s)))) +
                    matCLM L (scalarToEuclid ((matCLM (Abar₁ + ΔA₁) (η s)) 0 +
                      (Bbar₁ + ΔB₁) * y s + k_p * (u + d s)))) := by
                    simp only [sub_eq_add_neg, add_assoc]
              _ = matCLM (A₀ - L * Abar₁) (ηHat s) +
                    matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y s)) +
                    matCLM L (scalarToEuclid ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s)) := by
                    rw [hlin_L]
          rw [harg_eq, matCLM_sub, matCLM_sub, sub_apply, sub_apply,
            matCLM_mul_apply, matCLM_mul_apply, matCLM_smul, smul_apply]
          simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]
          have hL_add : (matCLM K (matCLM L
              (scalarToEuclid ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s)))) 0 =
              (matCLM (K * L * Abar₁) (η s)) 0 +
              Bbar₁ * (matCLM K (matCLM L (scalarToEuclid (y s)))) 0 := by
            have hAbar_sc : scalarToEuclid ((matCLM Abar₁ (η s)) 0) = matCLM Abar₁ (η s) := by
              refine PiLp.ext fun i ↦ ?_; fin_cases i; simp [scalarToEuclid_apply]
            rw [scalarToEuclid_add, map_add, map_add, PiLp.add_apply,
              scalarToEuclid_smul Bbar₁ (y s), map_smul, map_smul, PiLp.smul_apply, smul_eq_mul,
              hAbar_sc, ← matCLM_mul_apply, ← matCLM_mul_apply, Matrix.mul_assoc]
          have hKL_ηHat : (matCLM K (matCLM L (matCLM Abar₁ (ηHat s)))) 0 =
              (matCLM (K * L * Abar₁) (ηHat s)) 0 := by
            rw [← matCLM_mul_apply, ← matCLM_mul_apply, Matrix.mul_assoc]
          have hK_mul_B : (matCLM K (matCLM B₀ (scalarToEuclid (y s)))) 0 =
              (matCLM (K * B₀) (scalarToEuclid (y s))) 0 := by
            rw [← matCLM_mul_apply]
          have hK_mul_A : (matCLM K (matCLM A₀ (ηHat s))) 0 = (matCLM (K * A₀) (ηHat s)) 0 := by
            rw [← matCLM_mul_apply]
          rw [hL_add, hKL_ηHat, hK_mul_B, hK_mul_A]
          ring
        rw [hKL_sub, auxFilterVar_apply]
        ring
      have hnon_u : |(matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s - ls -
            (matCLM (K * A₀) (ηHat s)) 0 - (matCLM (K * B₀) (scalarToEuclid (y s))) 0| ≤
          (‖Abar₁‖ + ‖K * A₀‖) * ‖ηHat s‖ + (|Bbar₁| + ‖K * B₀‖) * |y s| + |ls| := by
        have h1 := abs_rowMul_le Abar₁ (ηHat s)
        have h2 : |Bbar₁ * y s| = |Bbar₁| * |y s| := abs_mul _ _
        have h3 := abs_rowMul_le (K * A₀) (ηHat s)
        have h4 := abs_scalarMatMul_le (K * B₀) (y s)
        have ht1 := abs_sub ((matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s - ls -
          (matCLM (K * A₀) (ηHat s)) 0) ((matCLM (K * B₀) (scalarToEuclid (y s))) 0)
        have ht2 := abs_sub ((matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s - ls)
          ((matCLM (K * A₀) (ηHat s)) 0)
        have ht3 := abs_sub ((matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s) ls
        have ht4 := abs_add_le ((matCLM Abar₁ (ηHat s)) 0) (Bbar₁ * y s)
        linarith
      have hKL_err : |(matCLM (K * L * Abar₁) (η s - ηHat s)) 0| ≤
          ‖K * L * Abar₁‖ * ‖η s - ηHat s‖ := abs_rowMul_le _ _
      have hkp_mod : |k_p| * canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s
            (ηHat s) (y s) ls =
          (‖Abar₁‖ + ‖K * A₀‖) * ‖ηHat s‖ + (|Bbar₁| + ‖K * B₀‖) * |y s| + |ls| + |k_p| * c := by
        rw [canonicalOutputFeedbackModulation_apply, mul_add, mul_div_cancel₀ _ hk_pos.ne']
        ring
      have hss_eq : ss = σs - (yHat s - y s) := by
        dsimp only [ss, σs]; rw [slidingVar_apply]; ring
      change w ∈ ODE.setValuedSgn ss at hw_mem
      refine ⟨fun hσ_pos hw_lt ↦ ?_, fun hσ_neg hw_lt ↦ ?_⟩
      · have hss_pos : 0 < ss := by
          have hle := le_abs_self (yHat s - y s)
          linarith [hss_eq]
        have hw_one : w = 1 := by
          rw [ODE.setValuedSgn_of_pos hss_pos] at hw_mem
          exact hw_mem
        have hku_eq : k_p * u = -(|k_p| *
            canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s (ηHat s) (y s) ls) := by
          rw [hu_eq, hw_one, mul_one]
          calc k_p * (-ODE.scalarSgn k_p *
                canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s (ηHat s) (y s) ls)
              = -(k_p * ODE.scalarSgn k_p *
                  canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s
                    (ηHat s) (y s) ls) := by ring
            _ = -(|k_p| *
                  canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s
                    (ηHat s) (y s) ls) := by rw [ODE.mul_scalarSgn_eq_abs]
        rw [hdeq, hP_rhs, hku_eq, hkp_mod]
        have hlin1 : (matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s - ls -
            (matCLM (K * A₀) (ηHat s)) 0 - (matCLM (K * B₀) (scalarToEuclid (y s))) 0 ≤
            (‖Abar₁‖ + ‖K * A₀‖) * ‖ηHat s‖ + (|Bbar₁| + ‖K * B₀‖) * |y s| + |ls| :=
          (le_abs_self _).trans hnon_u
        have hlin2 : -(matCLM (K * L * Abar₁) (η s - ηHat s)) 0 ≤
            ‖K * L * Abar₁‖ * ‖η s - ηHat s‖ := (neg_le_abs _).trans hKL_err
        linarith
      · have hss_neg : ss < 0 := by
          have hle := neg_le_abs (yHat s - y s)
          linarith [hss_eq]
        have hw_neg : w = -1 := by
          rw [ODE.setValuedSgn_of_neg hss_neg] at hw_mem
          exact hw_mem
        have hku_eq : k_p * u = |k_p| *
            canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s (ηHat s) (y s) ls := by
          rw [hu_eq, hw_neg, mul_neg_one]
          calc k_p * -(-ODE.scalarSgn k_p *
                canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s (ηHat s) (y s) ls)
              = (k_p * ODE.scalarSgn k_p) *
                  canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s
                    (ηHat s) (y s) ls := by ring
            _ = |k_p| *
                  canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s
                    (ηHat s) (y s) ls := by rw [ODE.mul_scalarSgn_eq_abs]
        rw [hdeq, hP_rhs, hku_eq, hkp_mod]
        have hlin1 : -((‖Abar₁‖ + ‖K * A₀‖) * ‖ηHat s‖ + (|Bbar₁| + ‖K * B₀‖) * |y s| + |ls|) ≤
            (matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s - ls -
            (matCLM (K * A₀) (ηHat s)) 0 - (matCLM (K * B₀) (scalarToEuclid (y s))) 0 := by
          have := neg_le_abs ((matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s - ls -
            (matCLM (K * A₀) (ηHat s)) 0 - (matCLM (K * B₀) (scalarToEuclid (y s))) 0)
          linarith
        have hlin2 : -(‖K * L * Abar₁‖ * ‖η s - ηHat s‖) ≤
            -(matCLM (K * L * Abar₁) (η s - ηHat s)) 0 :=
          neg_le_neg ((le_abs_self _).trans hKL_err)
        linarith
    have hderiv_pos : ∀ᵐ s ∂volume.restrict (Icc T₁ T),
        0 < yHat s - (matCLM K (ηHat s)) 0 →
        |yHat s - y s| < yHat s - (matCLM K (ηHat s)) 0 →
        deriv (fun r ↦ yHat r - (matCLM K (ηHat r)) 0) s ≤
          -(|k_p| * c) + ‖K * L * Abar₁‖ * ‖η s - ηHat s‖ :=
      hderiv_both.mono fun _ h ↦ h.1
    have hderiv_neg : ∀ᵐ s ∂volume.restrict (Icc T₁ T),
        yHat s - (matCLM K (ηHat s)) 0 < 0 →
        |yHat s - y s| < -(yHat s - (matCLM K (ηHat s)) 0) →
        |k_p| * c - ‖K * L * Abar₁‖ * ‖η s - ηHat s‖ ≤
          deriv (fun r ↦ yHat r - (matCLM K (ηHat r)) 0) s :=
      hderiv_both.mono fun _ h ↦ h.2
    have he_scaled : ∀ s ∈ Icc T₁ T, ‖K * L * Abar₁‖ * ‖η s - ηHat s‖ ≤ (|k_p| * c) / 2 :=
      fun s hs ↦ (mul_le_mul_of_nonneg_left (he_le s hs.1) (norm_nonneg _)).trans hCe_small
    exact abs_sub_le_of_interval_dissipation hT₁T (mul_pos hk_pos hc) le_rfl hσ_ac hσ_cont
      he_scaled hderiv_pos hderiv_neg h_w hW_b
  have hη_T : ‖η T‖ ≤ K_K * Real.exp (-α_K * (T - T₁)) * η₀ +
      (K_K / α_K) * (‖B₀‖ * (M_σ + W_b) + ‖B₀ * K‖ * C_e) := by
    let g_η : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦
      matCLM B₀ (scalarToEuclid ((yHat s - (matCLM K (ηHat s)) 0) - (yHat s - y s))) -
      matCLM (B₀ * K) (η s - ηHat s)
    have hlin_g : ODE.IsLinearCaratheodorySolFrom (matCLM (A₀ + B₀ * K)) g_η T₁ η := by
      have hlin_η := hsol.isLinearCaratheodorySolFrom_eta ht₀T₁
      have heq : (fun s ↦ matCLM B₀ (scalarToEuclid (slidingVar K (ηHat s) (y s))) -
          matCLM (B₀ * K) (η s - ηHat s)) = g_η := funext fun s ↦ by
        dsimp only [g_η]; rw [slidingVar_apply]; congr 3; ring
      rwa [heq] at hlin_η
    have hg_ae : ∀ᵐ s ∂volume.restrict (Icc T₁ T),
        ‖g_η s‖ ≤ ‖B₀‖ * (M_σ + W_b) + ‖B₀ * K‖ * C_e := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have h1 : ‖matCLM B₀ (scalarToEuclid ((yHat s - (matCLM K (ηHat s)) 0) - (yHat s - y s)))‖ ≤
          ‖B₀‖ * (M_σ + W_b) := by
        refine (norm_colMulScalar_le B₀ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (abs_sub _ _).trans (add_le_add (h_σ s hs) (h_w s hs))
      have h2 : ‖matCLM (B₀ * K) (η s - ηHat s)‖ ≤ ‖B₀ * K‖ * C_e :=
        (norm_matCLM_le (B₀ * K) _).trans (mul_le_mul_of_nonneg_left (he_le s hs.1) (norm_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hM_nn : 0 ≤ ‖B₀‖ * (M_σ + W_b) + ‖B₀ * K‖ * C_e := by positivity
    exact ODE.norm_le_iss_of_exp_decay hKK.le hαK hdecay hlin_g hT₁T hM_nn hg_ae
  have hy_T : |y T| ≤ ‖K‖ * (‖η T‖ + C_e) + M_σ + W_b := by
    have hy_decomp : y T = (matCLM K (ηHat T)) 0 + (yHat T - (matCLM K (ηHat T)) 0) -
        (yHat T - y T) := by ring
    have hηHat_norm : ‖ηHat T‖ ≤ ‖η T‖ + C_e := by
      have hsub : ‖ηHat T‖ = ‖η T - (η T - ηHat T)‖ := congrArg norm (sub_sub_cancel _ _).symm
      rw [hsub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (he_le T hT₁T))
    have hK_le : |(matCLM K (ηHat T)) 0| ≤ ‖K‖ * (‖η T‖ + C_e) :=
      (abs_rowMul_le K (ηHat T)).trans (mul_le_mul_of_nonneg_left hηHat_norm (norm_nonneg K))
    have hσ_end := h_σ T ⟨hT₁T, le_rfl⟩
    have hw_end := h_w T ⟨hT₁T, le_rfl⟩
    have ht1 := abs_sub ((matCLM K (ηHat T)) 0 + (yHat T - (matCLM K (ηHat T)) 0)) (yHat T - y T)
    have ht2 := abs_add_le ((matCLM K (ηHat T)) 0) (yHat T - (matCLM K (ηHat T)) 0)
    rw [hy_decomp]
    linarith
  exact ⟨hw_T, hσ_T, hη_T, hy_T⟩

private lemma small_gain_forall_Ici_lt {t₀ : ℝ} {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ici t₀)) (hφ₀ : φ t₀ < 0)
    (hboot : ∀ T ≥ t₀, (∀ s ∈ Icc t₀ T, φ s ≤ 0) → φ T < 0) :
    ∀ t ≥ t₀, φ t < 0 := by
  have hall : ∀ t ≥ t₀, φ t ≤ 0 := by
    intro t ht; by_contra hgt; push Not at hgt
    obtain ⟨u, hu_mem, hφu⟩ := intermediate_value_Icc ht
      (hφ_cont.mono Icc_subset_Ici_self) ⟨hφ₀.le, hgt.le⟩
    let S : Set ℝ := Icc t₀ t ∩ φ ⁻¹' {0}
    have hS_closed : IsClosed S :=
      (hφ_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton
    have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
    have hT_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨u, hu_mem, hφu⟩ hS_bdd
    have hle_on_T : ∀ r ∈ Icc t₀ (sInf S), φ r ≤ 0 := fun r hr ↦ by
      rcases hr.2.eq_or_lt with rfl | hrT
      · exact hT_mem.2.le
      · by_contra hpos; push Not at hpos
        obtain ⟨w, hw_mem, hφw⟩ := intermediate_value_Icc hr.1
          (hφ_cont.mono Icc_subset_Ici_self) ⟨hφ₀.le, hpos.le⟩
        exact notMem_of_lt_csInf (hw_mem.2.trans_lt hrT) hS_bdd
          ⟨⟨hw_mem.1, hw_mem.2.trans (hrT.le.trans hT_mem.1.2)⟩, hφw⟩
    exact (hboot (sInf S) hT_mem.1.1 hle_on_T).ne hT_mem.2
  exact fun t ht ↦ hboot t ht fun s hs ↦ hall s hs.1

private lemma outputFeedback_global_absorbing_ball {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p c t₀ : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {d : ℝ → ℝ} {Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)}
    (hk_p : k_p ≠ 0) (hc : 0 < c)
    (hA2 : IsUniformlyBoundedFrom t₀ d)
    (hA3 : IsCompactUncertaintySet Ω)
    (hHK : Matrix.IsHurwitzStable (A₀ + B₀ * K))
    (hHL : Matrix.IsHurwitzStable (A₀ - L * Abar₁)) :
    ∃ ε₁ > 0, ∃ R_star ≥ 0, ∃ L_star ≥ 0, ∀ ε ∈ Ioo 0 ε₁,
      ∀ ΔA₁ ΔB₁, (ΔA₁, ΔB₁) ∈ Ω →
      ∀ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)),
        IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
          (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
          yHat y η Z ηHat →
        ∃ T_star ≥ t₀,
          ‖η T_star‖ ≤ R_star ∧ |y T_star| ≤ R_star ∧ ‖ηHat T_star‖ ≤ R_star ∧
          |auxFilterVar ε (yHat T_star) (y T_star)| ≤ L_star := by
  have hk_pos : 0 < |k_p| := abs_pos.mpr hk_p
  obtain ⟨M_d, hM_d, hd_le⟩ := (isUniformlyBoundedFrom_iff t₀ d).mp hA2
  obtain ⟨M_Δ, hM_Δ, hΩ_le⟩ := exists_uncertainty_bound_of_isCompact hA3
  obtain ⟨K_L, α_e, hKL, hαe, hunif_L⟩ := exists_uniform_exp_decay_observer hHL
  have hCLM_K : (matCLM (A₀ + B₀ * K)).IsHurwitzStable := by
    rw [matCLM_def]
    exact (Matrix.isHurwitzStable_toEuclideanCLM_iff (A₀ + B₀ * K)).mpr hHK
  obtain ⟨K_K, α_K, hKK, hαK, hdecay_K⟩ := hCLM_K.exists_exp_decay
  let C_e : ℝ := (|k_p| * c) / (2 * (‖K * L * Abar₁‖ + 1))
  have hCe_pos : 0 < C_e := by dsimp only [C_e]; positivity
  have hCe_small : ‖K * L * Abar₁‖ * C_e ≤ (|k_p| * c) / 2 := by
    dsimp only [C_e]
    have hden1 : ‖K * L * Abar₁‖ + 1 ≠ 0 := by positivity
    have hden2 : 2 * (‖K * L * Abar₁‖ + 1) ≠ 0 := by positivity
    calc ‖K * L * Abar₁‖ * ((|k_p| * c) / (2 * (‖K * L * Abar₁‖ + 1)))
        = (|k_p| * c / 2) * (‖K * L * Abar₁‖ / (‖K * L * Abar₁‖ + 1)) := by
            field_simp [hden1, hden2]
      _ ≤ (|k_p| * c / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr ?_) (by positivity)
          linarith [norm_nonneg (K * L * Abar₁)]
      _ = (|k_p| * c) / 2 := mul_one _
  -- Choose linear small-gain weights so that the fixed-point offsets `B_star` satisfy
  -- `M_Δ * M_η(W_b) + M_Δ * M_y(W_b) = A_gain * W_b + B_gain` with `ε₁ * A_gain < 1 / 2`.
  let κ_η : ℝ := (K_K / α_K) * ‖B₀‖
  let A_η : ℝ := κ_η * 2
  let B_η_off : ℝ := (K_K / α_K) * (‖B₀ * K‖ * C_e) + 1
  let A_y : ℝ := ‖K‖ * A_η + 2
  let B_y_off : ℝ := ‖K‖ * (B_η_off + C_e) + 2
  obtain ⟨A_g, hA_g_def⟩ : ∃ x : ℝ, x = M_Δ * (A_η + A_y) := ⟨_, rfl⟩
  let B_g_off : ℝ := ‖Abar₁‖ * C_e + |k_p| * M_d + M_Δ * (B_η_off + B_y_off)
  have hAg_nn : 0 ≤ A_g := by rw [hA_g_def]; dsimp only [A_y, A_η, κ_η]; positivity
  have hBg_nn : 0 ≤ B_g_off := by dsimp only [B_g_off, B_y_off, B_η_off]; positivity
  obtain ⟨ε₁, hε₁_def⟩ : ∃ x : ℝ, x = 1 / (4 * (A_g + 1)) := ⟨_, rfl⟩
  have hε₁_pos : 0 < ε₁ := by rw [hε₁_def]; positivity
  obtain ⟨W_fixed, hW_fixed_def⟩ : ∃ x : ℝ, x = 2 * ε₁ * B_g_off + 2 := ⟨_, rfl⟩
  have hW_fixed_pos : 0 < W_fixed := by rw [hW_fixed_def]; positivity
  let R_η_star : ℝ := A_η * W_fixed + B_η_off
  let R_y_star : ℝ := A_y * W_fixed + B_y_off
  let R_star : ℝ := max R_η_star R_y_star + C_e
  let L_star : ℝ := ‖Abar₁‖ * C_e + |k_p| * M_d + M_Δ * R_η_star + M_Δ * R_y_star + 1
  have hR_η_nn : 0 ≤ R_η_star := by dsimp only [R_η_star, A_η, κ_η, B_η_off]; positivity
  have hR_y_nn : 0 ≤ R_y_star := by
    dsimp only [R_y_star, A_y, A_η, κ_η, B_y_off, B_η_off]; positivity
  have hR_star_nn : 0 ≤ R_star := by dsimp only [R_star]; positivity
  have hL_star_nn : 0 ≤ L_star := by dsimp only [L_star]; positivity
  refine ⟨ε₁, hε₁_pos, R_star, hR_star_nn, L_star, hL_star_nn,
    fun ε ⟨hε_pos, hε_lt⟩ ΔA₁ ΔB₁ hΩ_mem yHat y η Z ηHat hsol ↦ ?_⟩
  obtain ⟨hΔA, hΔB⟩ := hΩ_le ΔA₁ ΔB₁ hΩ_mem
  have hεAg : ε * A_g ≤ 1 / 4 := by
    have hε_lt' : ε < 1 / (4 * (A_g + 1)) := hε₁_def ▸ hε_lt
    have hlt2 : ε * (4 * (A_g + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hε_lt'
    have hmul : 4 * (ε * A_g) + 4 * ε < 1 := by
      calc 4 * (ε * A_g) + 4 * ε = ε * (4 * (A_g + 1)) := by ring
        _ < 1 := hlt2
    have h4ε : 0 < 4 * ε := by positivity
    linarith [hmul, h4ε]
  obtain ⟨herr_raw, _⟩ := hunif_L hk_p hsol
  -- Step 1: Pick `T₁ ≥ t₀` such that `‖η t - ηHat t‖ ≤ C_e` for all `t ≥ T₁`.
  let E₀ : ℝ := ‖η t₀ - ηHat t₀‖
  let T₁ : ℝ := t₀ + max 0 (Real.log (max 1 (K_L * E₀) / C_e) / α_e)
  have ht₀T₁ : t₀ ≤ T₁ := by
    dsimp only [T₁]
    linarith [le_max_left (0 : ℝ) (Real.log (max 1 (K_L * E₀) / C_e) / α_e)]
  have he_after_T₁ : ∀ t ≥ T₁, ‖η t - ηHat t‖ ≤ C_e := fun t ht ↦ by
    have h1 : K_L * Real.exp (-α_e * (t - t₀)) * E₀ ≤
        max 1 (K_L * E₀) * Real.exp (-α_e * (t - t₀)) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 (K_L * E₀)) (Real.exp_pos _).le
    have hmax1 : 0 < max 1 (K_L * E₀) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hlog_le : Real.log (max 1 (K_L * E₀) / C_e) / α_e ≤ t - t₀ :=
      (le_max_right 0 _).trans (by dsimp only [T₁] at ht; linarith)
    have hmul : Real.log (max 1 (K_L * E₀) / C_e) ≤ α_e * (t - t₀) :=
      (div_le_iff₀' hαe).mp hlog_le
    have hneg : -α_e * (t - t₀) ≤ Real.log (C_e / max 1 (K_L * E₀)) := by
      rw [Real.log_div hCe_pos.ne' hmax1.ne']
      rw [Real.log_div hmax1.ne' hCe_pos.ne'] at hmul
      linarith
    have hexp_le : max 1 (K_L * E₀) * Real.exp (-α_e * (t - t₀)) ≤ C_e := by
      calc max 1 (K_L * E₀) * Real.exp (-α_e * (t - t₀))
          ≤ max 1 (K_L * E₀) * Real.exp (Real.log (C_e / max 1 (K_L * E₀))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hmax1.le
        _ = max 1 (K_L * E₀) * (C_e / max 1 (K_L * E₀)) := by
            rw [Real.exp_log (div_pos hCe_pos hmax1)]
        _ = C_e := mul_div_cancel₀ C_e hmax1.ne'
    exact (herr_raw t (ht₀T₁.trans ht)).trans (h1.trans hexp_le)
  -- Step 2: Bootstrap uniform boundedness of `(w, σ, η, y)` on `[T₁, ∞)` via linear small gain.
  let w₀ : ℝ := |yHat T₁ - y T₁|
  let σ₀ : ℝ := |yHat T₁ - (matCLM K (ηHat T₁)) 0|
  let η₀ : ℝ := ‖η T₁‖
  let y₀ : ℝ := |y T₁|
  obtain ⟨C_off, hC_off_def⟩ : ∃ x : ℝ, x = ‖Abar₁‖ * C_e + |k_p| * M_d +
      M_Δ * (K_K * η₀ + κ_η * (σ₀ + 2) + B_η_off) +
      M_Δ * (‖K‖ * (K_K * η₀ + κ_η * (σ₀ + 2) + B_η_off + C_e) + (σ₀ + 2) + 1) := ⟨_, rfl⟩
  have hCoff_nn : 0 ≤ C_off := by rw [hC_off_def]; dsimp only [κ_η, B_η_off]; positivity
  obtain ⟨W_box, hW_box_def⟩ : ∃ x : ℝ, x = 2 * (w₀ + ε₁ * C_off + 2) := ⟨_, rfl⟩
  obtain ⟨S_box, hS_box_def⟩ : ∃ x : ℝ, x = W_box + σ₀ + 2 := ⟨_, rfl⟩
  obtain ⟨H_box, hH_box_def⟩ : ∃ x : ℝ, x = K_K * η₀ + κ_η * (S_box + W_box) + B_η_off :=
    ⟨_, rfl⟩
  obtain ⟨Y_box, hY_box_def⟩ : ∃ x : ℝ, x = ‖K‖ * (H_box + C_e) + S_box + W_box + 1 := ⟨_, rfl⟩
  have hW_box_pos : 0 < W_box := by rw [hW_box_def]; positivity
  have hS_box_pos : 0 < S_box := by rw [hS_box_def]; positivity
  have hH_box_pos : 0 < H_box := by rw [hH_box_def]; dsimp only [κ_η, B_η_off]; positivity
  have hY_box_pos : 0 < Y_box := by rw [hY_box_def]; positivity
  have hw₀_lt : w₀ < W_box := by
    rw [hW_box_def]
    linarith [mul_nonneg hε₁_pos.le hCoff_nn, abs_nonneg (yHat T₁ - y T₁)]
  have hσ₀_lt : σ₀ < S_box := by rw [hS_box_def]; linarith [hW_box_pos]
  have hη₀_lt : η₀ < H_box := by
    have h2 : η₀ ≤ K_K * η₀ := by
      rcases eq_or_ne m 0 with rfl | hm
      · have hη_z : η T₁ = 0 := Subsingleton.elim _ _
        simp [η₀, hη_z]
      · have h1 : ‖NormedSpace.exp ((0 : ℝ) • matCLM (A₀ + B₀ * K))‖ ≤ K_K * Real.exp (-α_K * 0) :=
          hdecay_K 0 le_rfl
        have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
        have hid : ‖(1 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ = 1 :=
          ContinuousLinearMap.norm_id
        rw [zero_smul ℝ _, NormedSpace.exp_zero, mul_zero, Real.exp_zero, mul_one, hid] at h1
        exact le_mul_of_one_le_left (norm_nonneg _) h1
    have h3 : 0 < κ_η * (S_box + W_box) + B_η_off := by
      have hκ_nn : 0 ≤ κ_η * (S_box + W_box) := by
        clear hsol
        refine mul_nonneg ?_ (add_pos hS_box_pos hW_box_pos).le
        dsimp only [κ_η]
        exact mul_nonneg (div_nonneg hKK.le hαK.le) (norm_nonneg _)
      have hB_pos : 0 < B_η_off := by
        clear hsol
        dsimp only [B_η_off]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (div_nonneg hKK.le hαK.le) (mul_nonneg (norm_nonneg _) hCe_pos.le)) one_pos
      exact add_pos_of_nonneg_of_pos hκ_nn hB_pos
    clear hsol
    rw [hH_box_def]
    linarith
  have hy₀_lt : y₀ < Y_box := by
    have hsub : y T₁ = (matCLM K (ηHat T₁)) 0 + (yHat T₁ - (matCLM K (ηHat T₁)) 0) -
        (yHat T₁ - y T₁) := by ring
    have hηHat_norm : ‖ηHat T₁‖ ≤ η₀ + C_e := by
      have hs : ‖ηHat T₁‖ = ‖η T₁ - (η T₁ - ηHat T₁)‖ := congrArg norm (sub_sub_cancel _ _).symm
      rw [hs]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (he_after_T₁ T₁ le_rfl))
    have hK_le : |(matCLM K (ηHat T₁)) 0| ≤ ‖K‖ * (η₀ + C_e) :=
      (abs_rowMul_le K (ηHat T₁)).trans (mul_le_mul_of_nonneg_left hηHat_norm (norm_nonneg K))
    have hK_mul : ‖K‖ * (η₀ + C_e) ≤ ‖K‖ * (H_box + C_e) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hη₀_lt.le C_e) (norm_nonneg K)
    have habs_y : y₀ ≤ ‖K‖ * (H_box + C_e) + σ₀ + w₀ := by
      calc y₀ = |((matCLM K (ηHat T₁)) 0 + (yHat T₁ - (matCLM K (ηHat T₁)) 0)) -
            (yHat T₁ - y T₁)| := congrArg abs hsub
        _ ≤ |(matCLM K (ηHat T₁)) 0 + (yHat T₁ - (matCLM K (ηHat T₁)) 0)| +
              |yHat T₁ - y T₁| := abs_sub _ _
        _ ≤ |(matCLM K (ηHat T₁)) 0| + σ₀ + w₀ :=
            add_le_add_left (abs_add_le _ _) _
        _ ≤ ‖K‖ * (η₀ + C_e) + σ₀ + w₀ :=
            add_le_add_left (add_le_add_left hK_le _) _
        _ ≤ ‖K‖ * (H_box + C_e) + σ₀ + w₀ :=
            add_le_add_left (add_le_add_left hK_mul _) _
    clear hsol
    rw [hY_box_def]
    linarith [habs_y, hσ₀_lt, hw₀_lt]
  let φ : ℝ → ℝ := fun s ↦ max (max (|yHat s - y s| - W_box)
      (|yHat s - (matCLM K (ηHat s)) 0| - S_box))
    (max (‖η s‖ - H_box) (|y s| - Y_box))
  have hφ_cont : ContinuousOn φ (Ici T₁) := by
    obtain ⟨hηHat_eq, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
    have hinc1 : ContinuousOn (fun t ↦ ((η t, y t), (yHat t, Z t))) (Ici T₁) :=
      hinc.1.mono (Ici_subset_Ici.mpr ht₀T₁)
    have hη_c : ContinuousOn η (Ici T₁) := (ogProjEta m).continuous.comp_continuousOn hinc1
    have hy_c : ContinuousOn y (Ici T₁) := (ogProjY m).continuous.comp_continuousOn hinc1
    have hyHat_c : ContinuousOn yHat (Ici T₁) := (ogProjYHat m).continuous.comp_continuousOn hinc1
    have hZ_c : ContinuousOn Z (Ici T₁) := (ogProjZ m).continuous.comp_continuousOn hinc1
    have hηHat_c : ContinuousOn ηHat (Ici T₁) :=
      (hZ_c.add ((matCLM L).continuous.comp_continuousOn
        (ogScToEuclid.continuous.comp_continuousOn hy_c))).congr fun s hs ↦
          hηHat_eq s (ht₀T₁.trans hs)
    have hK_c : ContinuousOn (fun s ↦ (matCLM K (ηHat s)) 0) (Ici T₁) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
        ((matCLM K).continuous.comp_continuousOn hηHat_c)
    exact (((hyHat_c.sub hy_c).abs.sub continuousOn_const).sup
        (((hyHat_c.sub hK_c).abs.sub continuousOn_const))).sup
      ((hη_c.norm.sub continuousOn_const).sup (hy_c.abs.sub continuousOn_const))
  have hφ₀ : φ T₁ < 0 :=
    max_lt (max_lt (sub_neg.mpr hw₀_lt) (sub_neg.mpr hσ₀_lt))
      (max_lt (sub_neg.mpr hη₀_lt) (sub_neg.mpr hy₀_lt))
  have hall_lt : ∀ t ≥ T₁, φ t < 0 := small_gain_forall_Ici_lt hφ_cont hφ₀ fun T hT hle ↦ by
    have hw_on : ∀ s ∈ Icc T₁ T, |yHat s - y s| ≤ W_box := fun s hs ↦
      sub_nonpos.mp ((le_max_left _ _).trans ((le_max_left _ _).trans (hle s hs)))
    have hσ_on : ∀ s ∈ Icc T₁ T, |yHat s - (matCLM K (ηHat s)) 0| ≤ S_box := fun s hs ↦
      sub_nonpos.mp ((le_max_right _ _).trans ((le_max_left _ _).trans (hle s hs)))
    have hη_on : ∀ s ∈ Icc T₁ T, ‖η s‖ ≤ H_box := fun s hs ↦
      sub_nonpos.mp ((le_max_left _ _).trans ((le_max_right _ _).trans (hle s hs)))
    have hy_on : ∀ s ∈ Icc T₁ T, |y s| ≤ Y_box := fun s hs ↦
      sub_nonpos.mp ((le_max_right _ _).trans ((le_max_right _ _).trans (hle s hs)))
    obtain ⟨hw_T, hσ_T, hη_T, hy_T⟩ := global_small_gain_interval_bounds hk_p hc hε_pos hM_d hM_Δ
      hCe_pos.le hKK hαK ht₀T₁ hT hd_le hΔA hΔB he_after_T₁ hCe_small hdecay_K hsol
      hH_box_pos.le hY_box_pos.le hS_box_pos.le hW_box_pos.le hη_on hy_on hσ_on hw_on
    clear hsol
    have h1sub : Real.exp (-(T - T₁) / ε) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr hT)) hε_pos.le)
    have hKexp : Real.exp (-α_K * (T - T₁)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hαK.le) (sub_nonneg.mpr hT))
    have hw_strict : |yHat T - y T| < W_box := by
      have hg_decomp : ‖Abar₁‖ * C_e + |k_p| * M_d + M_Δ * H_box + M_Δ * Y_box =
          C_off + A_g * W_box := by
        rw [hY_box_def, hH_box_def, hS_box_def, hC_off_def, hA_g_def]
        dsimp only [A_y, A_η]; ring
      have hwb1 : w₀ * Real.exp (-(T - T₁) / ε) ≤ w₀ :=
        (mul_le_mul_of_nonneg_left h1sub (abs_nonneg _)).trans_eq (mul_one _)
      have hwb2 : ε * C_off ≤ ε₁ * C_off := mul_le_mul_of_nonneg_right hε_lt.le hCoff_nn
      have hwb3 : ε * (A_g * W_box) ≤ (1 / 4) * W_box := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hεAg hW_box_pos.le
      have hwb4 : |yHat T - y T| ≤ w₀ + ε₁ * C_off + (1 / 4) * W_box := by
        calc |yHat T - y T|
            ≤ w₀ * Real.exp (-(T - T₁) / ε) +
                ε * (‖Abar₁‖ * C_e + |k_p| * M_d + M_Δ * H_box + M_Δ * Y_box) := hw_T
          _ = w₀ * Real.exp (-(T - T₁) / ε) + (ε * C_off + ε * (A_g * W_box)) := by
                rw [hg_decomp, mul_add]
          _ ≤ w₀ + (ε₁ * C_off + (1 / 4) * W_box) :=
                add_le_add hwb1 (add_le_add hwb2 hwb3)
          _ = w₀ + ε₁ * C_off + (1 / 4) * W_box := by ring
      have hwb5 : w₀ + ε₁ * C_off + (1 / 4) * W_box < W_box := by
        have hnn : 0 ≤ w₀ + ε₁ * C_off := add_nonneg (abs_nonneg _) (mul_nonneg hε₁_pos.le hCoff_nn)
        rw [hW_box_def]; linarith [hnn]
      exact hwb4.trans_lt hwb5
    have hσ_strict : |yHat T - (matCLM K (ηHat T)) 0| < S_box := by
      have hnonneg : 0 ≤ (|k_p| * c / 2) * (T - T₁) := by positivity
      have hmax : max (σ₀ - (|k_p| * c / 2) * (T - T₁)) W_box ≤ max σ₀ W_box :=
        max_le_max_right W_box (by linarith)
      have hlt : max σ₀ W_box < S_box := by
        rw [hS_box_def]
        exact max_lt (by linarith [hW_box_pos])
          (by linarith [abs_nonneg (yHat T₁ - (matCLM K (ηHat T₁)) 0)])
      dsimp only [σ₀] at hmax
      exact hσ_T.trans_lt (hmax.trans_lt hlt)
    have hη_strict : ‖η T‖ < H_box := by
      have h1 : K_K * Real.exp (-α_K * (T - T₁)) * η₀ ≤ K_K * η₀ := by
        rw [mul_right_comm]
        exact (mul_le_mul_of_nonneg_left hKexp (mul_nonneg hKK.le (norm_nonneg _))).trans_eq
          (mul_one _)
      have h2 : (K_K / α_K) * (‖B₀‖ * (S_box + W_box) + ‖B₀ * K‖ * C_e) =
          κ_η * (S_box + W_box) + (B_η_off - 1) := by
        dsimp only [κ_η, B_η_off]; ring
      have hη1 : ‖η T‖ ≤ K_K * η₀ + (κ_η * (S_box + W_box) + (B_η_off - 1)) := by
        dsimp only [η₀] at h1
        rw [← h2]; exact hη_T.trans (add_le_add_left h1 _)
      have hη2 : K_K * η₀ + (κ_η * (S_box + W_box) + (B_η_off - 1)) = H_box - 1 := by
        rw [hH_box_def]; ring
      linarith [hη1, hη2]
    have hy_strict : |y T| < Y_box := by
      have h1 : ‖K‖ * (‖η T‖ + C_e) ≤ ‖K‖ * (H_box + C_e) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hη_strict.le C_e) (norm_nonneg K)
      have hy1 : |y T| ≤ ‖K‖ * (H_box + C_e) + S_box + W_box := by
        exact hy_T.trans (add_le_add_left (add_le_add_left h1 S_box) W_box)
      have hy2 : ‖K‖ * (H_box + C_e) + S_box + W_box = Y_box - 1 := by
        rw [hY_box_def]; ring
      linarith [hy1, hy2]
    exact max_lt (max_lt (sub_neg.mpr hw_strict) (sub_neg.mpr hσ_strict))
      (max_lt (sub_neg.mpr hη_strict) (sub_neg.mpr hy_strict))
  have hw_unif : ∀ t ≥ T₁, |yHat t - y t| ≤ W_box := fun t ht ↦
    sub_nonpos.mp ((le_max_left _ _).trans ((le_max_left _ _).trans (hall_lt t ht).le))
  have hσ_unif : ∀ t ≥ T₁, |yHat t - (matCLM K (ηHat t)) 0| ≤ S_box := fun t ht ↦
    sub_nonpos.mp ((le_max_right _ _).trans ((le_max_left _ _).trans (hall_lt t ht).le))
  have hη_unif : ∀ t ≥ T₁, ‖η t‖ ≤ H_box := fun t ht ↦
    sub_nonpos.mp ((le_max_left _ _).trans ((le_max_right _ _).trans (hall_lt t ht).le))
  have hy_unif : ∀ t ≥ T₁, |y t| ≤ Y_box := fun t ht ↦
    sub_nonpos.mp ((le_max_right _ _).trans ((le_max_right _ _).trans (hall_lt t ht).le))
  -- Step 3: Geometric tail contraction via `global_small_gain_interval_bounds`.
  have hstep_tail : ∀ (M_w M_σ M_η M_y : ℝ) (t_s : ℝ),
      1 ≤ M_w → 0 ≤ M_σ → 0 ≤ M_η → 0 ≤ M_y → T₁ ≤ t_s →
      (∀ t ≥ t_s, |yHat t - y t| ≤ M_w) →
      (∀ t ≥ t_s, |yHat t - (matCLM K (ηHat t)) 0| ≤ M_σ) →
      (∀ t ≥ t_s, ‖η t‖ ≤ M_η) →
      (∀ t ≥ t_s, |y t| ≤ M_y) →
      ∃ t_next ≥ t_s,
        (∀ t ≥ t_next, |yHat t - y t| ≤ W_fixed / 2 + (1 / 4) * M_w) ∧
        (∀ t ≥ t_next, |yHat t - (matCLM K (ηHat t)) 0| ≤ M_w) ∧
        (∀ t ≥ t_next, ‖η t‖ ≤ A_η * M_w + B_η_off) ∧
        (∀ t ≥ t_next, |y t| ≤ A_y * M_w + B_y_off) := by
    intro M_w M_σ M_η M_y t_s hMw1 hMσ0 hMη0 hMy0 hT₁_ts hw_ts hσ_ts hη_ts hy_ts
    let μ_σ : ℝ := |k_p| * c / 2
    have hμσ_pos : 0 < μ_σ := by dsimp only [μ_σ]; positivity
    let s₁ : ℝ := t_s + M_σ / μ_σ
    have hts_s₁ : t_s ≤ s₁ := by dsimp only [s₁]; linarith [div_nonneg hMσ0 hμσ_pos.le]
    have hσ_s₁ : ∀ t ≥ s₁, |yHat t - (matCLM K (ηHat t)) 0| ≤ M_w := fun t ht ↦ by
      have hts_t : t_s ≤ t := hts_s₁.trans ht
      have h1 := (global_small_gain_interval_bounds hk_p hc hε_pos hM_d hM_Δ hCe_pos.le hKK hαK
        (ht₀T₁.trans hT₁_ts) hts_t hd_le hΔA hΔB
        (fun s hs ↦ he_after_T₁ s (hT₁_ts.trans hs)) hCe_small hdecay_K hsol
        hMη0 hMy0 hMσ0 (zero_le_one.trans hMw1)
        (fun s hs ↦ hη_ts s hs.1) (fun s hs ↦ hy_ts s hs.1)
        (fun s hs ↦ hσ_ts s hs.1) (fun s hs ↦ hw_ts s hs.1)).2.1
      have hsub : |yHat t_s - (matCLM K (ηHat t_s)) 0| - (|k_p| * c / 2) * (t - t_s) ≤ M_w := by
        have h0 := hσ_ts t_s le_rfl
        have hdiff : M_σ / μ_σ ≤ t - t_s := by dsimp only [s₁] at ht; linarith
        have hmul : M_σ ≤ μ_σ * (t - t_s) := (div_le_iff₀' hμσ_pos).mp hdiff
        dsimp only [μ_σ] at hmul
        linarith [zero_le_one.trans hMw1]
      exact h1.trans (max_le hsub le_rfl)
    let M_η' : ℝ := A_η * M_w + B_η_off
    have hMη'_nn : 0 ≤ M_η' := by dsimp only [M_η', A_η, κ_η, B_η_off]; positivity
    let s₂ : ℝ := s₁ + max 0 (Real.log (max 1 (K_K * M_η) / 1) / α_K)
    have hs₁_s₂ : s₁ ≤ s₂ := by
      dsimp only [s₂]
      linarith [le_max_left (0 : ℝ) (Real.log (max 1 (K_K * M_η) / 1) / α_K)]
    have hη_s₂ : ∀ t ≥ s₂, ‖η t‖ ≤ M_η' := fun t ht ↦ by
      have hs₁_t : s₁ ≤ t := hs₁_s₂.trans ht
      have h2 := (global_small_gain_interval_bounds hk_p hc hε_pos hM_d hM_Δ hCe_pos.le hKK hαK
        (ht₀T₁.trans (hT₁_ts.trans hts_s₁)) hs₁_t hd_le hΔA hΔB
        (fun s hs ↦ he_after_T₁ s ((hT₁_ts.trans hts_s₁).trans hs)) hCe_small hdecay_K hsol
        hMη0 hMy0 (zero_le_one.trans hMw1) (zero_le_one.trans hMw1)
        (fun s hs ↦ hη_ts s (hts_s₁.trans hs.1)) (fun s hs ↦ hy_ts s (hts_s₁.trans hs.1))
        (fun s hs ↦ hσ_s₁ s hs.1) (fun s hs ↦ hw_ts s (hts_s₁.trans hs.1))).2.2.1
      have hη_s₁ : ‖η s₁‖ ≤ M_η := hη_ts s₁ hts_s₁
      have hexp_tail : K_K * Real.exp (-α_K * (t - s₁)) * ‖η s₁‖ ≤ 1 := by
        have h1 : K_K * Real.exp (-α_K * (t - s₁)) * ‖η s₁‖ ≤
            max 1 (K_K * M_η) * Real.exp (-α_K * (t - s₁)) := by
          rw [mul_right_comm]
          have hle1 : K_K * ‖η s₁‖ ≤ max 1 (K_K * M_η) :=
            (mul_le_mul_of_nonneg_left hη_s₁ hKK.le).trans (le_max_right 1 _)
          exact mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
        have hmpos : 0 < max 1 (K_K * M_η) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
        have hlog : Real.log (max 1 (K_K * M_η) / 1) / α_K ≤ t - s₁ :=
          (le_max_right 0 _).trans (by dsimp only [s₂] at ht; linarith)
        have hmul := (div_le_iff₀' hαK).mp hlog
        have hneg : -α_K * (t - s₁) ≤ Real.log (1 / max 1 (K_K * M_η)) := by
          rw [Real.log_div one_ne_zero hmpos.ne']
          rw [Real.log_div hmpos.ne' one_ne_zero] at hmul
          linarith
        calc K_K * Real.exp (-α_K * (t - s₁)) * ‖η s₁‖
            ≤ max 1 (K_K * M_η) * Real.exp (-α_K * (t - s₁)) := h1
          _ ≤ max 1 (K_K * M_η) * Real.exp (Real.log (1 / max 1 (K_K * M_η))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hmpos.le
          _ = max 1 (K_K * M_η) * (1 / max 1 (K_K * M_η)) := by
              rw [Real.exp_log (div_pos zero_lt_one hmpos)]
          _ = 1 := mul_div_cancel₀ 1 hmpos.ne'
      have hκ_eq : (K_K / α_K) * (‖B₀‖ * (M_w + M_w) + ‖B₀ * K‖ * C_e) =
          A_η * M_w + (B_η_off - 1) := by dsimp only [A_η, κ_η, B_η_off]; ring
      dsimp only [M_η']
      linarith
    let M_y' : ℝ := A_y * M_w + B_y_off
    have hMy'_nn : 0 ≤ M_y' := by
      dsimp only [M_y', A_y, A_η, κ_η, B_y_off, B_η_off]; positivity
    have hy_s₂ : ∀ t ≥ s₂, |y t| ≤ M_y' := fun t ht ↦ by
      have hs₂_t : s₂ ≤ t := ht
      have h3 := (global_small_gain_interval_bounds hk_p hc hε_pos hM_d hM_Δ hCe_pos.le hKK hαK
        (ht₀T₁.trans (hT₁_ts.trans (hts_s₁.trans hs₁_s₂))) hs₂_t hd_le hΔA hΔB
        (fun s hs ↦ he_after_T₁ s ((hT₁_ts.trans (hts_s₁.trans hs₁_s₂)).trans hs))
        hCe_small hdecay_K hsol hMη'_nn hMy0 (zero_le_one.trans hMw1) (zero_le_one.trans hMw1)
        (fun s hs ↦ hη_s₂ s hs.1) (fun s hs ↦ hy_ts s (hts_s₁.trans (hs₁_s₂.trans hs.1)))
        (fun s hs ↦ hσ_s₁ s (hs₁_s₂.trans hs.1))
        (fun s hs ↦ hw_ts s (hts_s₁.trans (hs₁_s₂.trans hs.1)))).2.2.2
      have hη_t : ‖η t‖ ≤ M_η' := hη_s₂ t hs₂_t
      have hK_mul := mul_le_mul_of_nonneg_left (add_le_add_right hη_t C_e) (norm_nonneg K)
      dsimp only [M_y', M_η', A_y, B_y_off] at hK_mul h3 ⊢
      linarith
    let s₃ : ℝ := s₂ + max 0 (ε * Real.log (max 1 M_w / 1))
    have hs₂_s₃ : s₂ ≤ s₃ := by
      dsimp only [s₃]; linarith [le_max_left (0 : ℝ) (ε * Real.log (max 1 M_w / 1))]
    have hw_s₃ : ∀ t ≥ s₃, |yHat t - y t| ≤ W_fixed / 2 + (1 / 4) * M_w := fun t ht ↦ by
      have hs₂_t : s₂ ≤ t := hs₂_s₃.trans ht
      have hw1 := (global_small_gain_interval_bounds hk_p hc hε_pos hM_d hM_Δ hCe_pos.le hKK hαK
        (ht₀T₁.trans (hT₁_ts.trans (hts_s₁.trans hs₁_s₂))) hs₂_t hd_le hΔA hΔB
        (fun s hs ↦ he_after_T₁ s ((hT₁_ts.trans (hts_s₁.trans hs₁_s₂)).trans hs))
        hCe_small hdecay_K hsol hMη'_nn hMy'_nn (zero_le_one.trans hMw1) (zero_le_one.trans hMw1)
        (fun s hs ↦ hη_s₂ s hs.1) (fun s hs ↦ hy_s₂ s hs.1)
        (fun s hs ↦ hσ_s₁ s (hs₁_s₂.trans hs.1))
        (fun s hs ↦ hw_ts s (hts_s₁.trans (hs₁_s₂.trans hs.1)))).1
      have hw_s₂ : |yHat s₂ - y s₂| ≤ M_w := hw_ts s₂ (hts_s₁.trans hs₁_s₂)
      have hexp_w : |yHat s₂ - y s₂| * Real.exp (-(t - s₂) / ε) ≤ 1 := by
        have h1 : |yHat s₂ - y s₂| * Real.exp (-(t - s₂) / ε) ≤
            max 1 M_w * Real.exp (-(t - s₂) / ε) :=
          mul_le_mul_of_nonneg_right (hw_s₂.trans (le_max_right 1 _)) (Real.exp_pos _).le
        have hmpos : 0 < max 1 M_w := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
        have hlog : ε * Real.log (max 1 M_w / 1) ≤ t - s₂ :=
          (le_max_right 0 _).trans (by dsimp only [s₃] at ht; linarith)
        have hdiv : Real.log (max 1 M_w / 1) ≤ (t - s₂) / ε := (le_div_iff₀' hε_pos).mpr hlog
        have hneg : -(t - s₂) / ε ≤ Real.log (1 / max 1 M_w) := by
          rw [Real.log_div one_ne_zero hmpos.ne', neg_div]
          rw [Real.log_div hmpos.ne' one_ne_zero] at hdiv
          linarith
        calc |yHat s₂ - y s₂| * Real.exp (-(t - s₂) / ε)
            ≤ max 1 M_w * Real.exp (-(t - s₂) / ε) := h1
          _ ≤ max 1 M_w * Real.exp (Real.log (1 / max 1 M_w)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hmpos.le
          _ = max 1 M_w * (1 / max 1 M_w) := by rw [Real.exp_log (div_pos zero_lt_one hmpos)]
          _ = 1 := mul_div_cancel₀ 1 hmpos.ne'
      have hdecomp : ‖Abar₁‖ * C_e + |k_p| * M_d + M_Δ * M_η' + M_Δ * M_y' =
          B_g_off + A_g * M_w := by
        rw [hA_g_def]; dsimp only [B_g_off, M_η', M_y']; ring
      have hεBg : ε * B_g_off ≤ ε₁ * B_g_off := mul_le_mul_of_nonneg_right hε_lt.le hBg_nn
      have hεAM : ε * (A_g * M_w) ≤ (1 / 4) * M_w := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hεAg (zero_le_one.trans hMw1)
      rw [hdecomp, mul_add] at hw1
      rw [hW_fixed_def]
      linarith
    refine ⟨s₃, hts_s₁.trans (hs₁_s₂.trans hs₂_s₃), hw_s₃,
      fun t ht ↦ hσ_s₁ t (hs₁_s₂.trans (hs₂_s₃.trans ht)),
      fun t ht ↦ hη_s₂ t (hs₂_s₃.trans ht),
      fun t ht ↦ hy_s₂ t (hs₂_s₃.trans ht)⟩
  -- Run `n` contraction steps until `(1 / 4)^n * W_box ≤ 1 / 4 * W_fixed`:
  -- Note `W_n := (2 / 3) * W_fixed + (1 / 4)^n * W_box` satisfies:
  -- `W_fixed / 2 + (1 / 4) * W_n = (2 / 3) * W_fixed + (1 / 4)^(n + 1) * W_box = W_{n+1}`!
  have hcontract : ∀ n : ℕ, ∃ (t_n : ℝ), T₁ ≤ t_n ∧
      ∃ (M_σn M_ηn M_yn : ℝ), 0 ≤ M_σn ∧ 0 ≤ M_ηn ∧ 0 ≤ M_yn ∧
      (∀ t ≥ t_n, |yHat t - y t| ≤ (2 / 3) * W_fixed + (1 / 4 : ℝ) ^ n * W_box) ∧
      (∀ t ≥ t_n, |yHat t - (matCLM K (ηHat t)) 0| ≤ M_σn) ∧
      (∀ t ≥ t_n, ‖η t‖ ≤ M_ηn) ∧
      (∀ t ≥ t_n, |y t| ≤ M_yn) := by
    intro n; induction n with
    | zero =>
      refine ⟨T₁, le_rfl, S_box, H_box, Y_box, hS_box_pos.le, hH_box_pos.le, hY_box_pos.le,
        fun t ht ↦ (hw_unif t ht).trans
          (by rw [pow_zero, one_mul]; exact le_add_of_nonneg_left (by positivity)),
        hσ_unif, hη_unif, hy_unif⟩
    | succ k ih =>
      obtain ⟨t_k, hTk, M_σk, M_ηk, M_yk, hσk0, hηk0, hyk0, hwk, hσk, hηk, hyk⟩ := ih
      let M_wk : ℝ := (2 / 3) * W_fixed + (1 / 4 : ℝ) ^ k * W_box
      have hMwk1 : 1 ≤ M_wk := by
        have hWf : 2 ≤ W_fixed := by
          rw [hW_fixed_def]; linarith [mul_nonneg hε₁_pos.le hBg_nn]
        have : 0 ≤ (1 / 4 : ℝ) ^ k * W_box := by positivity
        dsimp only [M_wk]; linarith
      obtain ⟨t_next, hkt, hwn, hσn, hηn, hyn⟩ :=
        hstep_tail M_wk M_σk M_ηk M_yk t_k hMwk1 hσk0 hηk0 hyk0 hTk hwk hσk hηk hyk
      have hwn' : ∀ t ≥ t_next,
          |yHat t - y t| ≤ (2 / 3) * W_fixed + (1 / 4 : ℝ) ^ (k + 1) * W_box := fun t ht ↦
        (hwn t ht).trans_eq (by dsimp only [M_wk]; rw [pow_succ']; ring)
      exact ⟨t_next, hTk.trans hkt, M_wk, A_η * M_wk + B_η_off, A_y * M_wk + B_y_off,
        zero_le_one.trans hMwk1, by dsimp only [A_η, κ_η, B_η_off]; positivity,
        by dsimp only [A_y, A_η, κ_η, B_y_off, B_η_off]; positivity, hwn', hσn, hηn, hyn⟩
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 3 * W_fixed / max 1 W_box by positivity)
      (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨t_N, hTN, M_σN, M_ηN, M_yN, hσN0, hηN0, hyN0, hwN, hσN, hηN, hyN⟩ := hcontract N
  have hWN_le : (2 / 3) * W_fixed + (1 / 4 : ℝ) ^ N * W_box ≤ W_fixed := by
    have hm1 : 0 < max 1 W_box := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hmul : (1 / 4 : ℝ) ^ N * max 1 W_box < (1 / 3) * W_fixed := (lt_div_iff₀ hm1).mp hN
    have hpow : (1 / 4 : ℝ) ^ N * W_box ≤ (1 / 4 : ℝ) ^ N * max 1 W_box :=
      mul_le_mul_of_nonneg_left (le_max_right 1 W_box) (by positivity)
    linarith
  have h1_le_Wf : 1 ≤ W_fixed := by rw [hW_fixed_def]; linarith [mul_nonneg hε₁_pos.le hBg_nn]
  obtain ⟨T_drop, hTN_drop, _, hσ_drop, hη_drop, hy_drop⟩ :=
    hstep_tail W_fixed M_σN M_ηN M_yN t_N h1_le_Wf hσN0 hηN0 hyN0 hTN
      (fun t ht ↦ (hwN t ht).trans hWN_le) hσN hηN hyN
  let T_star : ℝ := T_drop + max 0 (ε * Real.log (max 1 W_fixed / ε))
  have hTdrop_star : T_drop ≤ T_star := by
    dsimp only [T_star]
    linarith [le_max_left (0 : ℝ) (ε * Real.log (max 1 W_fixed / ε))]
  have hT_ge : t₀ ≤ T_star := ht₀T₁.trans (hTN.trans (hTN_drop.trans hTdrop_star))
  have hη_Ts : ‖η T_star‖ ≤ R_star := by
    have h1 := hη_drop T_star hTdrop_star
    have h2 : R_η_star ≤ R_star := (le_max_left _ _).trans (le_add_of_nonneg_right hCe_pos.le)
    exact h1.trans h2
  have hy_Ts : |y T_star| ≤ R_star := by
    have h1 := hy_drop T_star hTdrop_star
    have h2 : R_y_star ≤ R_star := (le_max_right _ _).trans (le_add_of_nonneg_right hCe_pos.le)
    exact h1.trans h2
  have hηHat_Ts : ‖ηHat T_star‖ ≤ R_star := by
    have hsub : ‖ηHat T_star‖ = ‖η T_star - (η T_star - ηHat T_star)‖ :=
      congrArg norm (sub_sub_cancel _ _).symm
    rw [hsub]
    have h1 := hη_drop T_star hTdrop_star
    have h2 := he_after_T₁ T_star (hTN.trans (hTN_drop.trans hTdrop_star))
    have h3 : R_η_star ≤ max R_η_star R_y_star := le_max_left _ _
    exact (norm_sub_le _ _).trans (by dsimp only [R_star]; linarith)
  have hl_Ts : |auxFilterVar ε (yHat T_star) (y T_star)| ≤ L_star := by
    have hbd := (global_small_gain_interval_bounds hk_p hc hε_pos hM_d hM_Δ hCe_pos.le hKK hαK
      (ht₀T₁.trans (hTN.trans hTN_drop)) hTdrop_star hd_le hΔA hΔB
      (fun s hs ↦ he_after_T₁ s ((hTN.trans hTN_drop).trans hs)) hCe_small hdecay_K hsol
      hR_η_nn hR_y_nn (zero_le_one.trans h1_le_Wf) (zero_le_one.trans h1_le_Wf)
      (fun s hs ↦ hη_drop s hs.1) (fun s hs ↦ hy_drop s hs.1)
      (fun s hs ↦ hσ_drop s hs.1)
      (fun s hs ↦ (hwN s (hTN_drop.trans hs.1)).trans hWN_le)).1
    have hw_drop : |yHat T_drop - y T_drop| ≤ W_fixed :=
      (hwN T_drop hTN_drop).trans hWN_le
    have hexp_w : |yHat T_drop - y T_drop| * Real.exp (-(T_star - T_drop) / ε) ≤ ε := by
      have h1 : |yHat T_drop - y T_drop| * Real.exp (-(T_star - T_drop) / ε) ≤
          max 1 W_fixed * Real.exp (-(T_star - T_drop) / ε) :=
        mul_le_mul_of_nonneg_right (hw_drop.trans (le_max_right 1 _)) (Real.exp_pos _).le
      have hmpos : 0 < max 1 W_fixed := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have hlog : ε * Real.log (max 1 W_fixed / ε) ≤ T_star - T_drop :=
        (le_max_right 0 _).trans (by dsimp only [T_star]; linarith)
      have hdiv : Real.log (max 1 W_fixed / ε) ≤ (T_star - T_drop) / ε :=
        (le_div_iff₀' hε_pos).mpr hlog
      have hneg : -(T_star - T_drop) / ε ≤ Real.log (ε / max 1 W_fixed) := by
        rw [Real.log_div hε_pos.ne' hmpos.ne', neg_div]
        rw [Real.log_div hmpos.ne' hε_pos.ne'] at hdiv
        linarith
      calc |yHat T_drop - y T_drop| * Real.exp (-(T_star - T_drop) / ε)
          ≤ max 1 W_fixed * Real.exp (-(T_star - T_drop) / ε) := h1
        _ ≤ max 1 W_fixed * Real.exp (Real.log (ε / max 1 W_fixed)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hmpos.le
        _ = max 1 W_fixed * (ε / max 1 W_fixed) := by rw [Real.exp_log (div_pos hε_pos hmpos)]
        _ = ε := mul_div_cancel₀ ε hmpos.ne'
    have hw_le_εL : |yHat T_star - y T_star| ≤ ε * L_star := by
      have : |yHat T_star - y T_star| ≤ ε * (1 + (‖Abar₁‖ * C_e + |k_p| * M_d +
          M_Δ * R_η_star + M_Δ * R_y_star)) := by linarith
      exact this.trans_eq (by dsimp only [L_star]; ring)
    rw [auxFilterVar_apply, abs_div, abs_of_pos hε_pos]
    exact (div_le_iff₀' hε_pos).mpr hw_le_εL
  exact ⟨T_star, hT_ge, hη_Ts, hy_Ts, hηHat_Ts, hl_Ts⟩

/-- **Section 4.4, Theorem 4.1 (`nonMinimum.tex:420-456`, eq. `(38)`): Global multi-observer
output-feedback singular-perturbation stabilization.** Under `k_p ≠ 0`, `c > 0`, uniformly bounded
and uniformly Lipschitz disturbance `d` (Assumption `(A2)` strengthened with uniform Lipschitz
regularity), compact parametric uncertainty set `Ω` (Assumption `(A3)`), and Hurwitz gain matrices
`A₀ + B₀ * K` and `A₀ - L * Abar₁`, there exists `ε₀ > 0` uniform across all uncertainties
`(ΔA₁, ΔB₁) ∈ Ω` and all initial states `(η(t₀), y(t₀), yHat(t₀), Z(t₀))` such that for every
`ε ∈ (0, ε₀)`, every closed-loop Filippov trajectory using the ideal reduced-order observer
(`IsOutputFeedbackFilippovSol`, eq. `(32)`, matching the Section 4.4 Lyapunov proof at
`nonMinimum.tex:468-484`) is uniformly bounded on `[t₀, ∞)`, reaches
`slidingVar K (ηHat t) (y t) = 0` in finite time, and satisfies global attractivity `s(t) → 0`,
`η(t) → 0`, `y(t) → 0`, `ηHat(t) → 0`, and `δ(η(t), y(t), t) - d(t) → 0` as `t → ∞` (matching eq.
`(7)` and `nonMinimum.tex:549`, whereas fixed-`ε` Lyapunov stability of `(0, 0)` fails when
`c < |d(t₀)|`). -/
theorem outputFeedback_stabilization {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p c t₀ : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {d : ℝ → ℝ} {Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)}
    (hk_p : k_p ≠ 0) (hc : 0 < c)
    (hA2 : IsUniformlyBoundedFrom t₀ d)
    (hd_lip : ∃ L_d ≥ 0, ∀ s ≥ t₀, ∀ t ≥ t₀, |d s - d t| ≤ L_d * |s - t|)
    (hA3 : IsCompactUncertaintySet Ω)
    (hHK : Matrix.IsHurwitzStable (A₀ + B₀ * K))
    (hHL : Matrix.IsHurwitzStable (A₀ - L * Abar₁)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ ΔA₁ ΔB₁, (ΔA₁, ΔB₁) ∈ Ω →
      ∀ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)),
        IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
          (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
          yHat y η Z ηHat →
        (∃ M_xy ≥ 0, ∀ t ≥ t₀, ‖η t‖ ≤ M_xy ∧ |y t| ≤ M_xy) ∧
        (∃ T_r ≥ t₀, ∀ t ≥ T_r, slidingVar K (ηHat t) (y t) = 0) ∧
        Tendsto (fun t ↦ slidingVar K (ηHat t) (y t)) atTop (𝓝 0) ∧
        Tendsto η atTop (𝓝 0) ∧
        Tendsto y atTop (𝓝 0) ∧
        Tendsto ηHat atTop (𝓝 0) ∧
        Tendsto (fun t ↦ lumpedUncertainty k_p ΔA₁ ΔB₁ d (η t) (y t) t - d t) atTop (𝓝 0) := by
  obtain ⟨ε₁, hε₁, R_star, _, L_star, _, habsorb⟩ :=
    outputFeedback_global_absorbing_ball (Bbar₁ := Bbar₁) hk_p hc hA2 hA3 hHK hHL
  obtain ⟨M_d, hM_d, hd_le⟩ := (isUniformlyBoundedFrom_iff t₀ d).mp hA2
  obtain ⟨L_d, hL_d, hd_lip_le⟩ := hd_lip
  obtain ⟨ε₂, hε₂, hball⟩ :=
    outputFeedback_stabilization_from_ball_of_bounds (A₀ := A₀) (B₀ := B₀) (Abar₁ := Abar₁)
      (Bbar₁ := Bbar₁) (k_p := k_p) (c := c) (R₀ := R_star) (L₀ := L_star)
      (M_d := M_d) (L_d := L_d) (L := L) (K := K) (Ω := Ω) hk_p hc hM_d hL_d hA3 hHK hHL
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε ⟨hε_pos, hε_lt⟩ ΔA₁ ΔB₁ hΩ yHat y η Z ηHat hsol ↦ ?_⟩
  obtain ⟨T_star, hT_ge, hη_Ts, hy_Ts, hηHat_Ts, hl_Ts⟩ :=
    habsorb ε ⟨hε_pos, hε_lt.trans_le (min_le_left _ _)⟩ ΔA₁ ΔB₁ hΩ yHat y η Z ηHat hsol
  have hsol_Ts := hsol.mono hT_ge
  have hd_le_Ts : ∀ t ≥ T_star, |d t| ≤ M_d := fun t ht ↦ hd_le t (hT_ge.trans ht)
  have hd_lip_Ts : ∀ s ≥ T_star, ∀ t ≥ T_star, |d s - d t| ≤ L_d * |s - t| :=
    fun s hs t ht ↦ hd_lip_le s (hT_ge.trans hs) t (hT_ge.trans ht)
  obtain ⟨⟨M_tail, hMtail_nn, htail⟩, ⟨T_r, hTr_ge, hreach⟩,
      hs_z, hη_z, hy_z, hηHat_z, hδ_z⟩ :=
    hball ε ⟨hε_pos, hε_lt.trans_le (min_le_right _ _)⟩ ΔA₁ ΔB₁ hΩ d T_star
      hd_le_Ts hd_lip_Ts yHat y η Z ηHat hsol_Ts hη_Ts hy_Ts hηHat_Ts hl_Ts
  have hinit_bdd : ∃ M_init ≥ 0, ∀ t ∈ Icc t₀ T_star, ‖η t‖ ≤ M_init ∧ |y t| ≤ M_init := by
    obtain ⟨_, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
    have hη_c : ContinuousOn η (Icc t₀ T_star) :=
      ((ogProjEta m).continuous.comp_continuousOn hinc.1).mono Icc_subset_Ici_self
    have hy_c : ContinuousOn y (Icc t₀ T_star) :=
      ((ogProjY m).continuous.comp_continuousOn hinc.1).mono Icc_subset_Ici_self
    have hnorm_c : ContinuousOn (fun t ↦ max ‖η t‖ |y t|) (Icc t₀ T_star) :=
      hη_c.norm.sup hy_c.abs
    obtain ⟨M_init, hMinit⟩ :=
      (isCompact_Icc.image_of_continuousOn hnorm_c).bddAbove
    refine ⟨max M_init 0, le_max_right _ _, fun t ht ↦ ?_⟩
    have hle : max ‖η t‖ |y t| ≤ M_init := hMinit ⟨t, ht, rfl⟩
    exact ⟨(le_max_left _ _).trans (hle.trans (le_max_left _ _)),
      (le_max_right _ _).trans (hle.trans (le_max_left _ _))⟩
  obtain ⟨M_init, hMinit_nn, hinit⟩ := hinit_bdd
  refine ⟨⟨max M_init M_tail, le_max_of_le_left hMinit_nn, fun t ht ↦ ?_⟩,
    ⟨T_r, hT_ge.trans hTr_ge, hreach⟩, hs_z, hη_z, hy_z, hηHat_z, hδ_z⟩
  rcases le_or_gt t T_star with ht_le | ht_gt
  · obtain ⟨h1, h2⟩ := hinit t ⟨ht, ht_le⟩
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
  · obtain ⟨h1, h2⟩ := htail t ht_gt.le
    exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _)⟩

/-- Plant-coordinate stabilization (`matCLM T (x t) → 0`) and state convergence `x(t) → 0` under
invertible normal-form coordinate transformation `T` (`IsUnit T.det`) for the closed-loop
multi-observer output-feedback Filippov system from arbitrary initial conditions. -/
theorem outputFeedback_plant_stabilization {m : ℕ}
    {T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p c t₀ : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {d : ℝ → ℝ} {Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)}
    (hT : IsUnit T.det) (hk_p : k_p ≠ 0) (hc : 0 < c)
    (hA2 : IsUniformlyBoundedFrom t₀ d)
    (hd_lip : ∃ L_d ≥ 0, ∀ s ≥ t₀, ∀ t ≥ t₀, |d s - d t| ≤ L_d * |s - t|)
    (hA3 : IsCompactUncertaintySet Ω)
    (hHK : Matrix.IsHurwitzStable (A₀ + B₀ * K))
    (hHL : Matrix.IsHurwitzStable (A₀ - L * Abar₁)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ ΔA₁ ΔB₁, (ΔA₁, ΔB₁) ∈ Ω →
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin (m + 1)))
        (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)),
        (∀ t ≥ t₀, splitLastCLE m (matCLM T (x t)) = (η t, y t)) →
        IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
          (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
          yHat y η Z ηHat →
        Tendsto (fun t ↦ matCLM T (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨ε₀, hε₀, hstab⟩ :=
    outputFeedback_stabilization hk_p hc hA2 hd_lip hA3 hHK hHL
  refine ⟨ε₀, hε₀, fun ε hε ΔA₁ ΔB₁ hΩ x yHat y η Z ηHat hx hsol ↦ ?_⟩
  obtain ⟨_, _, _, hη_zero, hy_zero, _, _⟩ :=
    hstab ε hε ΔA₁ ΔB₁ hΩ yHat y η Z ηHat hsol
  have hpair : Tendsto (fun t ↦ (η t, y t)) atTop (𝓝 0) := by
    rw [nhds_prod_eq]; exact hη_zero.prodMk hy_zero
  have hTx : Tendsto (fun t ↦ matCLM T (x t)) atTop (𝓝 0) := by
    have hsymm := (splitLastCLE m).symm.continuous.tendsto 0
    rw [map_zero] at hsymm
    refine (hsymm.comp hpair).congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    change (splitLastCLE m).symm (η t, y t) = matCLM T (x t)
    rw [← hx t ht, ContinuousLinearEquiv.symm_apply_apply]
  have hx_zero : Tendsto x atTop (𝓝 0) := by
    have hinv := (matCLM T⁻¹).continuous.tendsto 0
    rw [map_zero] at hinv
    refine (hinv.comp hTx).congr fun t ↦ ?_
    change matCLM T⁻¹ (matCLM T (x t)) = x t
    rw [← matCLM_mul_apply, Matrix.nonsing_inv_mul T hT, matCLM_one, ContinuousLinearMap.id_apply]
  exact ⟨hTx, hx_zero⟩

end GlobalStabilization

end Papers.arxiv_2608_15468
