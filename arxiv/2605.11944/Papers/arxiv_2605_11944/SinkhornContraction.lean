module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.MarginalRegularity
public import Papers.arxiv_2605_11944.VariationalEnergy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Birkhoff--Hilbert Oscillation Contraction and Continuous Sinkhorn Fixed-Point Potentials

This module formalizes in Lean with standard Lean axioms the continuous-space Birkhoff--Hilbert
oscillation contraction for strictly positive integral kernels and constructs the canonical
continuous Sinkhorn (relative Schrödinger) potential pair `(relPotPhi, relPotPsi)` in the
`∫ exp(ψ_t) ν_t = 1` gauge for `arXiv:2605.11944` (Appendix F.1).

## Main declarations

- `Papers.«arxiv-2605.11944».oscOn`, `Papers.«arxiv-2605.11944».abs_log_integral_sub_le`,
  `Papers.«arxiv-2605.11944».supNormOn_sub_le_oscOn_of_gauge_eq_one`.
- `Papers.«arxiv-2605.11944».integral_ratio_osc_contraction`.
- `Papers.«arxiv-2605.11944».sinkhornContractRate`, `Papers.«arxiv-2605.11944».clamp01`,
  `Papers.«arxiv-2605.11944».sinkhornStepA`, `Papers.«arxiv-2605.11944».sinkhornStepB`,
  `Papers.«arxiv-2605.11944».sinkhornOp`,
  `Papers.«arxiv-2605.11944».oscOn_sinkhornOp_contraction`.
- `Papers.«arxiv-2605.11944».relPotPsi`, `Papers.«arxiv-2605.11944».relPotPhi`,
  `Papers.«arxiv-2605.11944».relPotPhi_sinkhorn`, `Papers.«arxiv-2605.11944».relPotPsi_sinkhorn`,
  `Papers.«arxiv-2605.11944».relPotPsi_gauge`.

## Source correspondence

- `main.tex`: Appendix F.1 (`\label{lem:phi_psi_regularity}`,
  `\eqref{eq:phipsi_sinkhorn}`, `\label{prop:pot_Lip_time_Linfty}`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11944

private lemma projCarrier_eq_self_aux {d : ℕ} (Ω : CompactStateSpace d) {x : Euclid d}
    (hx : x ∈ Ω.carrier) : (projCarrier Ω x : Euclid d) = x := by
  have hspec := (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex Ω.nonempty Ω.isCompact.isComplete Ω.convex x)).2
  have hle : (⨅ w : Ω.carrier, ‖x - w‖) ≤ 0 := by
    have : Nonempty Ω.carrier := Ω.nonempty.to_subtype
    exact (ciInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨x, hx⟩).trans_eq (by simp)
  have h0 : ‖x - (projCarrier Ω x : Euclid d)‖ = 0 :=
    le_antisymm (hspec.trans_le hle) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

private lemma continuous_projCarrier {d : ℕ} (Ω : CompactStateSpace d) :
    Continuous (fun x ↦ (projCarrier Ω x : Euclid d)) :=
  (lipschitzWith_projCarrier Ω).continuous

/-! ### 1. Oscillation seminorm, Log-Sum-Exp stability, and gauge comparison -/

/-- Oscillation seminorm `sSup (f '' X) - sInf (f '' X)` of a scalar function `f` on `X`. -/
def oscOn {d : ℕ} (X : Set (Euclid d)) (f : Euclid d → ℝ) : ℝ :=
  sSup (f '' X) - sInf (f '' X)

/-- Unfolding identity for `oscOn`. -/
theorem oscOn_def {d : ℕ} (X : Set (Euclid d)) (f : Euclid d → ℝ) :
    oscOn X f = sSup (f '' X) - sInf (f '' X) := by rfl

private lemma continuousOn_proj {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) :
    Continuous (fun x ↦ f (projCarrier Ω x)) :=
  hf.comp_continuous (continuous_projCarrier Ω) fun x ↦ (projCarrier Ω x).2

private lemma image_bdd_of_continuousOn {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) :
    (f '' Ω.carrier).Nonempty ∧ BddAbove (f '' Ω.carrier) ∧ BddBelow (f '' Ω.carrier) :=
  let hK := Ω.isCompact.image_of_continuousOn hf
  ⟨Ω.nonempty.image f, hK.bddAbove, hK.bddBelow⟩

/-- Nonnegativity of `oscOn Ω.carrier f` for continuous `f`. -/
theorem oscOn_nonneg {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) : 0 ≤ oscOn Ω.carrier f := by
  obtain ⟨⟨y, hy⟩, hba, hbb⟩ := image_bdd_of_continuousOn Ω hf
  exact sub_nonneg.mpr ((csInf_le hbb hy).trans (le_csSup hba hy))

/-- Difference bound `f x - f y ≤ oscOn Ω.carrier f` on `Ω.carrier`. -/
theorem sub_le_oscOn {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) {x y : Euclid d}
    (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    f x - f y ≤ oscOn Ω.carrier f := by
  obtain ⟨_, hba, hbb⟩ := image_bdd_of_continuousOn Ω hf
  exact sub_le_sub (le_csSup hba ⟨x, hx, rfl⟩) (csInf_le hbb ⟨y, hy, rfl⟩)

/-- Absolute difference bound `|f x - f y| ≤ oscOn Ω.carrier f` on `Ω.carrier`. -/
theorem abs_sub_le_oscOn {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) {x y : Euclid d}
    (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    |f x - f y| ≤ oscOn Ω.carrier f :=
  abs_sub_le_iff.mpr ⟨sub_le_oscOn Ω hf hx hy, sub_le_oscOn Ω hf hy hx⟩

/-- Upper bound for `oscOn Ω.carrier f` from pointwise differences `f x - f y ≤ M`. -/
theorem oscOn_le_of_forall_sub_le {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) {M : ℝ}
    (hM : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier, f x - f y ≤ M) :
    oscOn Ω.carrier f ≤ M := by
  obtain ⟨x_max, hx_max, hmax⟩ := Ω.isCompact.exists_isMaxOn Ω.nonempty hf
  obtain ⟨x_min, hx_min, hmin⟩ := Ω.isCompact.exists_isMinOn Ω.nonempty hf
  have h1 : sSup (f '' Ω.carrier) ≤ f x_max := csSup_le (Ω.nonempty.image f) fun _ ⟨x, hx, hr⟩ ↦
    hr ▸ hmax hx
  have h2 : f x_min ≤ sInf (f '' Ω.carrier) := le_csInf (Ω.nonempty.image f) fun _ ⟨x, hx, hr⟩ ↦
    hr ▸ hmin hx
  exact (sub_le_sub h1 h2).trans (hM x_max hx_max x_min hx_min)

/-- Congruence of `oscOn Ω.carrier` under pointwise equality on `Ω.carrier`. -/
theorem oscOn_congr {d : ℕ} (Ω : CompactStateSpace d) {f g : Euclid d → ℝ}
    (h : ∀ x ∈ Ω.carrier, f x = g x) : oscOn Ω.carrier f = oscOn Ω.carrier g := by
  simp only [oscOn, Set.image_congr h]

/-- Translation invariance of `oscOn Ω.carrier` under subtracting a constant. -/
theorem oscOn_sub_const {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) (c : ℝ) :
    oscOn Ω.carrier (fun x ↦ f x - c) = oscOn Ω.carrier f := by
  refine le_antisymm ?_ ?_
  · refine oscOn_le_of_forall_sub_le Ω (hf.sub continuousOn_const) fun x hx y hy ↦ ?_
    have h := sub_le_oscOn Ω hf hx hy
    dsimp only [Pi.sub_apply]; linarith
  · refine oscOn_le_of_forall_sub_le Ω hf fun x hx y hy ↦ ?_
    have h := sub_le_oscOn Ω (hf.sub (continuousOn_const : ContinuousOn (fun _ ↦ c) _)) hx hy
    change f x - c - (f y - c) ≤ oscOn Ω.carrier (fun x ↦ f x - c) at h
    linarith

/-- Triangle inequality for `oscOn Ω.carrier`. -/
theorem oscOn_add_le {d : ℕ} (Ω : CompactStateSpace d) {f g : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) (hg : ContinuousOn g Ω.carrier) :
    oscOn Ω.carrier (fun x ↦ f x + g x) ≤ oscOn Ω.carrier f + oscOn Ω.carrier g :=
  oscOn_le_of_forall_sub_le Ω (hf.add hg) fun x hx y hy ↦ by
    have h1 := sub_le_oscOn Ω hf hx hy
    have h2 := sub_le_oscOn Ω hg hx hy
    dsimp only [Pi.add_apply]; linarith

/-- Negation invariance of `oscOn Ω.carrier`. -/
theorem oscOn_neg {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) : oscOn Ω.carrier (fun x ↦ -f x) = oscOn Ω.carrier f :=
  le_antisymm
    (oscOn_le_of_forall_sub_le Ω hf.neg fun x hx y hy ↦ by
      have h := sub_le_oscOn Ω hf hy hx
      dsimp only [Pi.neg_apply]; linarith)
    (oscOn_le_of_forall_sub_le Ω hf fun x hx y hy ↦ by
      have h := sub_le_oscOn Ω hf.neg hy hx
      change -f y - -f x ≤ oscOn Ω.carrier (fun x ↦ -f x) at h
      linarith)

/-- Oscillation bound `oscOn Ω.carrier f ≤ 2 * supNormOn Ω.carrier f`. -/
theorem oscOn_le_two_mul_supNormOn {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) : oscOn Ω.carrier f ≤ 2 * supNormOn Ω.carrier f :=
  oscOn_le_of_forall_sub_le Ω hf fun x hx y hy ↦ by
    have hx' : |f x| ≤ supNormOn Ω.carrier f := by
      simpa [Real.norm_eq_abs] using norm_le_supNormOn_of_continuousOn Ω.isCompact hf hx
    have hy' : |f y| ≤ supNormOn Ω.carrier f := by
      simpa [Real.norm_eq_abs] using norm_le_supNormOn_of_continuousOn Ω.isCompact hf hy
    linarith [(abs_le.mp hx').2, (abs_le.mp hy').1]

/-- Strict positivity of the set integral of a strictly positive continuous function on `Ω`. -/
theorem integral_pos_of_continuousOn_pos {d : ℕ} (Ω : CompactStateSpace d)
    {g : Euclid d → ℝ} (hg : ContinuousOn g Ω.carrier) (hg_pos : ∀ y ∈ Ω.carrier, 0 < g y) :
    0 < ∫ y in Ω.carrier, g y := by
  obtain ⟨y₀, hy₀, hmin⟩ := Ω.isCompact.exists_isMinOn Ω.nonempty hg
  have h1 : g y₀ * Ω.vol.real Set.univ ≤ ∫ y in Ω.carrier, g y := by
    have hV : Ω.vol.real Set.univ = volume.real Ω.carrier := by
      simp [CompactStateSpace.vol_def, Measure.real]
    rw [hV, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const Ω.volume_lt_top.ne)
      (hg.integrableOn_compact Ω.isCompact) Ω.measurableSet fun y hy ↦ hmin hy
  exact lt_of_lt_of_le (mul_pos (hg_pos y₀ hy₀) Ω.vol_univ_pos) h1

/-- 1-Lipschitz stability of `f ↦ log ∫_Ω k(y) exp(f(y)) dy` in `supNormOn Ω.carrier`. -/
theorem abs_log_integral_sub_le {d : ℕ} (Ω : CompactStateSpace d) {k f g : Euclid d → ℝ}
    (hk : ContinuousOn k Ω.carrier) (hk_pos : ∀ y ∈ Ω.carrier, 0 < k y)
    (hf : ContinuousOn f Ω.carrier) (hg : ContinuousOn g Ω.carrier) :
    |Real.log (∫ y in Ω.carrier, k y * Real.exp (f y)) -
      Real.log (∫ y in Ω.carrier, k y * Real.exp (g y))| ≤ supNormOn Ω.carrier (f - g) := by
  set M := supNormOn Ω.carrier (f - g)
  have hkf : ContinuousOn (fun y ↦ k y * Real.exp (f y)) Ω.carrier :=
    hk.mul (Real.continuous_exp.comp_continuousOn hf)
  have hkg : ContinuousOn (fun y ↦ k y * Real.exp (g y)) Ω.carrier :=
    hk.mul (Real.continuous_exp.comp_continuousOn hg)
  have hint_f : IntegrableOn (fun y ↦ k y * Real.exp (f y)) Ω.carrier volume :=
    hkf.integrableOn_compact Ω.isCompact
  have hint_g : IntegrableOn (fun y ↦ k y * Real.exp (g y)) Ω.carrier volume :=
    hkg.integrableOn_compact Ω.isCompact
  have hIf_pos : 0 < ∫ y in Ω.carrier, k y * Real.exp (f y) :=
    integral_pos_of_continuousOn_pos Ω hkf fun y hy ↦ mul_pos (hk_pos y hy) (Real.exp_pos _)
  have hIg_pos : 0 < ∫ y in Ω.carrier, k y * Real.exp (g y) :=
    integral_pos_of_continuousOn_pos Ω hkg fun y hy ↦ mul_pos (hk_pos y hy) (Real.exp_pos _)
  have hle_fg : ∫ y in Ω.carrier, k y * Real.exp (f y) ≤
      Real.exp M * ∫ y in Ω.carrier, k y * Real.exp (g y) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_f (hint_g.const_mul _) Ω.measurableSet fun y hy ↦ ?_
    have hdiff : |f y - g y| ≤ M := by
      simpa [Real.norm_eq_abs] using norm_le_supNormOn_of_continuousOn Ω.isCompact (hf.sub hg) hy
    have hfy : f y ≤ g y + M := by linarith [(abs_le.mp hdiff).2]
    calc k y * Real.exp (f y) ≤ k y * Real.exp (g y + M) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfy) (hk_pos y hy).le
      _ = Real.exp M * (k y * Real.exp (g y)) := by rw [Real.exp_add]; ring
  have hle_gf : ∫ y in Ω.carrier, k y * Real.exp (g y) ≤
      Real.exp M * ∫ y in Ω.carrier, k y * Real.exp (f y) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_g (hint_f.const_mul _) Ω.measurableSet fun y hy ↦ ?_
    have hdiff : |f y - g y| ≤ M := by
      simpa [Real.norm_eq_abs] using norm_le_supNormOn_of_continuousOn Ω.isCompact (hf.sub hg) hy
    have hgy : g y ≤ f y + M := by linarith [(abs_le.mp hdiff).1]
    calc k y * Real.exp (g y) ≤ k y * Real.exp (f y + M) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgy) (hk_pos y hy).le
      _ = Real.exp M * (k y * Real.exp (f y)) := by rw [Real.exp_add]; ring
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hlog := Real.log_le_log hIg_pos hle_gf
    rw [Real.log_mul (Real.exp_pos M).ne' hIf_pos.ne', Real.log_exp] at hlog
    linarith
  · have hlog := Real.log_le_log hIf_pos hle_fg
    rw [Real.log_mul (Real.exp_pos M).ne' hIg_pos.ne', Real.log_exp] at hlog
    linarith

private lemma exists_sub_le_of_exp_gauge {d : ℕ} (Ω : CompactStateSpace d)
    {w₁ w₂ g₁ g₂ : Euclid d → ℝ} {δ : ℝ}
    (hw₁ : ContinuousOn w₁ Ω.carrier) (hw₂ : ContinuousOn w₂ Ω.carrier)
    (hw₁_pos : ∀ y ∈ Ω.carrier, 0 < w₁ y) (hw₂_pos : ∀ y ∈ Ω.carrier, 0 < w₂ y)
    (hg₁ : ContinuousOn g₁ Ω.carrier) (hg₂ : ContinuousOn g₂ Ω.carrier)
    (hdiff : ∀ y ∈ Ω.carrier, |Real.log (w₁ y) - Real.log (w₂ y)| ≤ δ)
    (h1 : ∫ y in Ω.carrier, Real.exp (g₁ y) * w₁ y = 1)
    (h2 : ∫ y in Ω.carrier, Real.exp (g₂ y) * w₂ y = 1) :
    ∃ y₀ ∈ Ω.carrier, g₁ y₀ - g₂ y₀ ≤ δ := by
  by_contra hnone; push Not at hnone
  have hint1 : IntegrableOn (fun y ↦ Real.exp (g₁ y) * w₁ y) Ω.carrier volume :=
    ((Real.continuous_exp.comp_continuousOn hg₁).mul hw₁).integrableOn_compact Ω.isCompact
  have hint2 : IntegrableOn (fun y ↦ Real.exp (g₂ y) * w₂ y) Ω.carrier volume :=
    ((Real.continuous_exp.comp_continuousOn hg₂).mul hw₂).integrableOn_compact Ω.isCompact
  set D : Euclid d → ℝ := fun y ↦ Real.exp (g₁ y) * w₁ y - Real.exp (g₂ y) * w₂ y
  have hD_cont : ContinuousOn D Ω.carrier :=
    ((Real.continuous_exp.comp_continuousOn hg₁).mul hw₁).sub
      ((Real.continuous_exp.comp_continuousOn hg₂).mul hw₂)
  have hD_pos : ∀ y ∈ Ω.carrier, 0 < D y := fun y hy ↦ by
    have hlog_w : Real.log (w₂ y) - δ ≤ Real.log (w₁ y) := by
      linarith [(abs_le.mp (hdiff y hy)).1]
    have hlt : g₂ y + Real.log (w₂ y) < g₁ y + Real.log (w₁ y) := by linarith [hnone y hy]
    have hexp : Real.exp (g₂ y + Real.log (w₂ y)) < Real.exp (g₁ y + Real.log (w₁ y)) :=
      Real.exp_lt_exp.mpr hlt
    rw [Real.exp_add, Real.exp_add, Real.exp_log (hw₁_pos y hy), Real.exp_log (hw₂_pos y hy)]
      at hexp
    exact sub_pos.mpr hexp
  have hD_int : ∫ y in Ω.carrier, D y = 0 := by
    rw [integral_sub hint1 hint2, h1, h2, sub_self]
  have hD_zero := eqOn_zero_of_setIntegral_nonpos Ω.isCompact Ω.convex Ω.interior_nonempty hD_cont
    (fun y hy ↦ (hD_pos y hy).le) hD_int.le
  obtain ⟨y₀, hy₀⟩ := Ω.nonempty
  exact (hD_pos y₀ hy₀).ne' (hD_zero y₀ hy₀)

/-- Gauge comparison lemma: if `∫ exp(g₁) w₁ = 1`, `∫ exp(g₂) w₂ = 1`, and
`|log w₁ - log w₂| ≤ δ` on `Ω.carrier`, then `‖g₁ - g₂‖_∞ ≤ δ + oscOn Ω.carrier (g₁ - g₂)`. -/
theorem supNormOn_sub_le_oscOn_of_gauge_eq_one {d : ℕ} (Ω : CompactStateSpace d)
    {w₁ w₂ g₁ g₂ : Euclid d → ℝ} {δ : ℝ}
    (hw₁ : ContinuousOn w₁ Ω.carrier) (hw₂ : ContinuousOn w₂ Ω.carrier)
    (hw₁_pos : ∀ y ∈ Ω.carrier, 0 < w₁ y) (hw₂_pos : ∀ y ∈ Ω.carrier, 0 < w₂ y)
    (hg₁ : ContinuousOn g₁ Ω.carrier) (hg₂ : ContinuousOn g₂ Ω.carrier)
    (hdiff : ∀ y ∈ Ω.carrier, |Real.log (w₁ y) - Real.log (w₂ y)| ≤ δ)
    (h1 : ∫ y in Ω.carrier, Real.exp (g₁ y) * w₁ y = 1)
    (h2 : ∫ y in Ω.carrier, Real.exp (g₂ y) * w₂ y = 1) :
    supNormOn Ω.carrier (g₁ - g₂) ≤ δ + oscOn Ω.carrier (g₁ - g₂) := by
  obtain ⟨y₁, hy₁, hle₁⟩ := exists_sub_le_of_exp_gauge Ω hw₁ hw₂ hw₁_pos hw₂_pos hg₁ hg₂ hdiff h1 h2
  obtain ⟨y₂, hy₂, hle₂⟩ := exists_sub_le_of_exp_gauge Ω hw₂ hw₁ hw₂_pos hw₁_pos hg₂ hg₁
    (fun y hy ↦ by rw [abs_sub_comm]; exact hdiff y hy) h2 h1
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hdiff y₁ hy₁)
  have hosc0 : 0 ≤ oscOn Ω.carrier (g₁ - g₂) := oscOn_nonneg Ω (hg₁.sub hg₂)
  refine supNormOn_le_of_forall_le (add_nonneg hδ0 hosc0) fun y hy ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  have hup : (g₁ - g₂) y - (g₁ - g₂) y₁ ≤ oscOn Ω.carrier (g₁ - g₂) :=
    sub_le_oscOn Ω (hg₁.sub hg₂) hy hy₁
  have hlo : (g₁ - g₂) y₂ - (g₁ - g₂) y ≤ oscOn Ω.carrier (g₁ - g₂) :=
    sub_le_oscOn Ω (hg₁.sub hg₂) hy₂ hy
  exact abs_le.mpr ⟨by dsimp only [Pi.sub_apply] at hlo ⊢; linarith,
    by dsimp only [Pi.sub_apply] at hup ⊢; linarith⟩

/-! ### 2. Birkhoff--Hilbert oscillation contraction for strictly positive integral kernels -/

private lemma hilbert_log_kernel_ratio_le {Λ E A B : ℝ} (hΛ : 1 ≤ Λ) (hE : 1 ≤ E)
    (hB0 : 0 ≤ B) (hAB : A ≤ Λ * B) (hBA : 1 - B ≤ Λ * (1 - A)) :
    (A * E + (1 - A)) / (B * E + (1 - B)) ≤ (Λ * E + 1) / (E + Λ) := by
  have hden1 : 0 < B * E + (1 - B) := by nlinarith
  have hden2 : 0 < E + Λ := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hid : (B * E + (1 - B)) * (Λ * E + 1) - (A * E + (1 - A)) * (E + Λ) =
      (E - 1) * ((Λ * B - A) * E + (Λ * (1 - A) - (1 - B))) := by ring
  have hnonneg : 0 ≤ (E - 1) * ((Λ * B - A) * E + (Λ * (1 - A) - (1 - B))) :=
    mul_nonneg (sub_nonneg.mpr hE) (add_nonneg (mul_nonneg (sub_nonneg.mpr hAB) (by linarith))
      (sub_nonneg.mpr hBA))
  linarith

private lemma hilbert_log_func_le {Λ s : ℝ} (hΛ : 1 ≤ Λ) (hs : 0 ≤ s) :
    Real.log ((Λ * Real.exp s + 1) / (Real.exp s + Λ)) ≤ ((Λ - 1) / (Λ + 1)) * s := by
  let h : ℝ → ℝ := fun u ↦ Real.log ((Λ * Real.exp u + 1) / (Real.exp u + Λ))
  let h' : ℝ → ℝ := fun u ↦
    (Λ ^ 2 - 1) * Real.exp u / ((Λ * Real.exp u + 1) * (Real.exp u + Λ))
  have hden1 (u : ℝ) : 0 < Λ * Real.exp u + 1 := by positivity
  have hden2 (u : ℝ) : 0 < Real.exp u + Λ := by positivity
  have hderiv (u : ℝ) : HasDerivAt h (h' u) u := by
    have hd1 : HasDerivAt (fun x ↦ Λ * Real.exp x + 1) (Λ * Real.exp u) u := by
      simpa using ((Real.hasDerivAt_exp u).const_mul Λ).add_const 1
    have hd2 : HasDerivAt (fun x ↦ Real.exp x + Λ) (Real.exp u) u :=
      (Real.hasDerivAt_exp u).add_const Λ
    have hdiv := hd1.div hd2 (hden2 u).ne'
    have hlog := hdiv.log (div_pos (hden1 u) (hden2 u)).ne'
    refine hlog.congr_deriv ?_
    dsimp only [h', Pi.div_apply]
    field_simp [(hden1 u).ne', (hden2 u).ne']
    ring
  have hderiv_le (u : ℝ) : h' u ≤ (Λ - 1) / (Λ + 1) := by
    dsimp only [h']
    have hcosh : 2 * Real.exp u ≤ Real.exp u * Real.exp u + 1 := by
      have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
      linarith
    have hden_lb : (Λ + 1) ^ 2 * Real.exp u ≤ (Λ * Real.exp u + 1) * (Real.exp u + Λ) := by
      have hid : (Λ * Real.exp u + 1) * (Real.exp u + Λ) - (Λ + 1) ^ 2 * Real.exp u =
          Λ * (Real.exp u * Real.exp u + 1 - 2 * Real.exp u) := by ring
      have hrhs : 0 ≤ Λ * (Real.exp u * Real.exp u + 1 - 2 * Real.exp u) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hcosh)
      linarith
    have hnum_nn : 0 ≤ (Λ ^ 2 - 1) * Real.exp u :=
      mul_nonneg (by nlinarith) (Real.exp_pos u).le
    calc (Λ ^ 2 - 1) * Real.exp u / ((Λ * Real.exp u + 1) * (Real.exp u + Λ))
        ≤ ((Λ ^ 2 - 1) * Real.exp u) / ((Λ + 1) ^ 2 * Real.exp u) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hden_lb
      _ = (Λ - 1) / (Λ + 1) := by
          have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
          have hΛ1 : Λ + 1 ≠ 0 := by linarith
          field_simp [hexp, hΛ1]; ring
  have hnorm_le (u : ℝ) : |h' u| ≤ (Λ - 1) / (Λ + 1) := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by nlinarith) (Real.exp_pos u).le)
      (mul_pos (hden1 u) (hden2 u)).le)]
    exact hderiv_le u
  have hmvt := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hderiv u).hasDerivWithinAt) (fun u _ ↦ by simpa [Real.norm_eq_abs] using hnorm_le u)
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  have hh0 : h 0 = 0 := by
    simp only [h, Real.exp_zero, mul_one, add_comm Λ 1, div_self (by linarith : 1 + Λ ≠ 0),
      Real.log_one]
  rw [hh0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at hmvt
  exact (le_abs_self _).trans hmvt

/-- **Birkhoff--Hilbert oscillation contraction** for the nonlinear kernel log-sum-exp map
`g ↦ (x ↦ log ∫_Ω K(x, y) exp(g(y)) dy)` when `m ≤ K(x, y) ≤ Λ₀ m`. -/
theorem integral_ratio_osc_contraction {d : ℕ} (Ω : CompactStateSpace d)
    {K : Euclid d × Euclid d → ℝ} {m Λ₀ : ℝ} (hm : 0 < m) (hΛ₀ : 1 ≤ Λ₀)
    (hK_cont : ContinuousOn K (Ω.carrier ×ˢ Ω.carrier))
    (hK_bnds : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier, m ≤ K (x, y) ∧ K (x, y) ≤ Λ₀ * m)
    {g₁ g₂ : Euclid d → ℝ} (hg₁ : ContinuousOn g₁ Ω.carrier) (hg₂ : ContinuousOn g₂ Ω.carrier) :
    let F := fun (g : Euclid d → ℝ) (x : Euclid d) ↦
      Real.log (∫ y in Ω.carrier, K (x, y) * Real.exp (g y))
    oscOn Ω.carrier (fun x ↦ F g₁ x - F g₂ x) ≤
      ((Λ₀ ^ 2 - 1) / (Λ₀ ^ 2 + 1)) * oscOn Ω.carrier (g₁ - g₂) := by
  intro F
  set Λ := Λ₀ ^ 2
  have hΛ : 1 ≤ Λ := one_le_pow₀ hΛ₀
  have hK_pos : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier, 0 < K (x, y) := fun x hx y hy ↦
    lt_of_lt_of_le hm (hK_bnds x hx y hy).1
  have hK_slice (x : Euclid d) (hx : x ∈ Ω.carrier) :
      ContinuousOn (fun y ↦ K (x, y)) Ω.carrier :=
    hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩
  have hI_pos (g : Euclid d → ℝ) (hg : ContinuousOn g Ω.carrier) {x : Euclid d}
      (hx : x ∈ Ω.carrier) : 0 < ∫ y in Ω.carrier, K (x, y) * Real.exp (g y) :=
    integral_pos_of_continuousOn_pos Ω
      ((hK_slice x hx).mul (Real.continuous_exp.comp_continuousOn hg))
      fun y hy ↦ mul_pos (hK_pos x hx y hy) (Real.exp_pos _)
  have hF_cont (g : Euclid d → ℝ) (hg : ContinuousOn g Ω.carrier) :
      ContinuousOn (F g) Ω.carrier := by
    obtain ⟨M_K, hMK⟩ := (Ω.isCompact.prod Ω.isCompact).exists_bound_of_continuousOn hK_cont
    obtain ⟨M_g, hMg⟩ :=
      Ω.isCompact.exists_bound_of_continuousOn (Real.continuous_exp.comp_continuousOn hg)
    have hcont_int :
        ContinuousOn (fun x ↦ ∫ y in Ω.carrier, K (x, y) * Real.exp (g y)) Ω.carrier := by
      intro x₀ hx₀
      change Tendsto (fun x ↦ ∫ y, K (x, y) * Real.exp (g y) ∂Ω.vol) (𝓝[Ω.carrier] x₀)
        (𝓝 (∫ y, K (x₀, y) * Real.exp (g y) ∂Ω.vol))
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M_K 0 * max M_g 0) ?_ ?_
        (integrable_const _) ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact ((hK_slice x hx).mul (Real.continuous_exp.comp_continuousOn hg)).aestronglyMeasurable
          Ω.measurableSet
      · filter_upwards [self_mem_nhdsWithin] with x hx
        filter_upwards [ae_restrict_mem Ω.measurableSet] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hMK (x, y) ⟨hx, hy⟩)
          (le_max_left _ _)) (le_trans (by simpa [Real.norm_eq_abs] using hMg y hy)
          (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
      · filter_upwards [ae_restrict_mem Ω.measurableSet] with y hy
        exact ((hK_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hy⟩) x₀ hx₀).mul tendsto_const_nhds
    exact hcont_int.log fun x hx ↦ (hI_pos g hg hx).ne'
  set s := oscOn Ω.carrier (g₁ - g₂)
  have hs0 : 0 ≤ s := oscOn_nonneg Ω (hg₁.sub hg₂)
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have hconst : ∀ y ∈ Ω.carrier, ∃ c, ∀ z ∈ Ω.carrier, g₁ z - g₂ z = c := fun y hy ↦ by
      refine ⟨g₁ y - g₂ y, fun z hz ↦ ?_⟩
      have h := abs_sub_le_oscOn Ω (hg₁.sub hg₂) hz hy
      change |(g₁ z - g₂ z) - (g₁ y - g₂ y)| ≤ s at h
      rw [← hs_zero, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    obtain ⟨y₀, hy₀⟩ := Ω.nonempty
    obtain ⟨c, hc⟩ := hconst y₀ hy₀
    have hF_const : ∀ x ∈ Ω.carrier, F g₁ x - F g₂ x = c := fun x hx ↦ by
      have hint_eq : ∫ y in Ω.carrier, K (x, y) * Real.exp (g₁ y) =
          Real.exp c * ∫ y in Ω.carrier, K (x, y) * Real.exp (g₂ y) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun Ω.measurableSet fun y hy ↦ ?_
        have hgy : g₁ y = g₂ y + c := by linarith [hc y hy]
        rw [hgy, Real.exp_add]; ring
      dsimp only [F]
      rw [hint_eq, Real.log_mul (Real.exp_pos c).ne' (hI_pos g₂ hg₂ hx).ne', Real.log_exp]
      ring
    refine oscOn_le_of_forall_sub_le Ω ((hF_cont g₁ hg₁).sub (hF_cont g₂ hg₂))
      fun x₁ hx₁ x₂ hx₂ ↦ ?_
    dsimp only [Pi.sub_apply]
    rw [hF_const x₁ hx₁, hF_const x₂ hx₂, sub_self, ← hs_zero, mul_zero]
  · set m_mid := (sSup ((g₁ - g₂) '' Ω.carrier) + sInf ((g₁ - g₂) '' Ω.carrier)) / 2
    set R := s / 2
    let h : Euclid d → ℝ := fun y ↦ (g₁ y - g₂ y) - m_mid
    have hh_cont : ContinuousOn h Ω.carrier := (hg₁.sub hg₂).sub continuousOn_const
    have hh_bnd : ∀ y ∈ Ω.carrier, -R ≤ h y ∧ h y ≤ R := fun y hy ↦ by
      obtain ⟨_, hba, hbb⟩ := image_bdd_of_continuousOn Ω (hg₁.sub hg₂)
      have h1 : (g₁ - g₂) y ≤ sSup ((g₁ - g₂) '' Ω.carrier) := le_csSup hba ⟨y, hy, rfl⟩
      have h2 : sInf ((g₁ - g₂) '' Ω.carrier) ≤ (g₁ - g₂) y := csInf_le hbb ⟨y, hy, rfl⟩
      dsimp only [h, R, m_mid, s, oscOn, Pi.sub_apply] at h1 h2 ⊢
      constructor <;> linarith
    let E : ℝ := Real.exp s
    have hE_gt : 1 < E := Real.one_lt_exp_iff.mpr hs_pos
    have hexp_R : Real.exp R - Real.exp (-R) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_exp.mpr (by dsimp only [R]; linarith))).ne'
    let lam : Euclid d → ℝ := fun y ↦
      (Real.exp (h y) - Real.exp (-R)) / (Real.exp R - Real.exp (-R))
    have hlam_cont : ContinuousOn lam Ω.carrier :=
      ((Real.continuous_exp.comp_continuousOn hh_cont).sub continuousOn_const).div_const _
    have hlam_bnds : ∀ y ∈ Ω.carrier, 0 ≤ lam y ∧ lam y ≤ 1 := fun y hy ↦ by
      have hlo : Real.exp (-R) ≤ Real.exp (h y) := Real.exp_le_exp.mpr (hh_bnd y hy).1
      have hhi : Real.exp (h y) ≤ Real.exp R := Real.exp_le_exp.mpr (hh_bnd y hy).2
      have hden_pos : 0 < Real.exp R - Real.exp (-R) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by dsimp only [R]; linarith))
      exact ⟨div_nonneg (sub_nonneg.mpr hlo) hden_pos.le,
        (div_le_one hden_pos).mpr (sub_le_sub_right hhi _)⟩
    have hlam_rep (y : Euclid d) :
        Real.exp (h y) = Real.exp (-R) * (lam y * E + (1 - lam y)) := by
      have h2R : E = Real.exp R / Real.exp (-R) := by
        dsimp only [E, R]; rw [← Real.exp_sub]; congr 1; ring
      rw [h2R]
      dsimp only [lam]
      have hR0 : Real.exp (-R) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp_R, hR0]; ring
    refine oscOn_le_of_forall_sub_le Ω ((hF_cont g₁ hg₁).sub (hF_cont g₂ hg₂))
      fun x₁ hx₁ x₂ hx₂ ↦ ?_
    let Z₁ := ∫ y in Ω.carrier, K (x₁, y) * Real.exp (g₂ y)
    let Z₂ := ∫ y in Ω.carrier, K (x₂, y) * Real.exp (g₂ y)
    have hZ₁_pos : 0 < Z₁ := hI_pos g₂ hg₂ hx₁
    have hZ₂_pos : 0 < Z₂ := hI_pos g₂ hg₂ hx₂
    let w₁ : Euclid d → ℝ := fun y ↦ (K (x₁, y) * Real.exp (g₂ y)) / Z₁
    let w₂ : Euclid d → ℝ := fun y ↦ (K (x₂, y) * Real.exp (g₂ y)) / Z₂
    have hw₁_cont : ContinuousOn w₁ Ω.carrier :=
      ((hK_slice x₁ hx₁).mul (Real.continuous_exp.comp_continuousOn hg₂)).div_const _
    have hw₂_cont : ContinuousOn w₂ Ω.carrier :=
      ((hK_slice x₂ hx₂).mul (Real.continuous_exp.comp_continuousOn hg₂)).div_const _
    have hw₁_nn : ∀ y ∈ Ω.carrier, 0 ≤ w₁ y := fun y hy ↦
      div_nonneg (mul_nonneg (hK_pos x₁ hx₁ y hy).le (Real.exp_pos _).le) hZ₁_pos.le
    have hw₂_nn : ∀ y ∈ Ω.carrier, 0 ≤ w₂ y := fun y hy ↦
      div_nonneg (mul_nonneg (hK_pos x₂ hx₂ y hy).le (Real.exp_pos _).le) hZ₂_pos.le
    have hw₁_mass : ∫ y in Ω.carrier, w₁ y = 1 := by
      simp only [w₁, div_eq_mul_inv, integral_mul_const]
      exact mul_inv_cancel₀ hZ₁_pos.ne'
    have hw₂_mass : ∫ y in Ω.carrier, w₂ y = 1 := by
      simp only [w₂, div_eq_mul_inv, integral_mul_const]
      exact mul_inv_cancel₀ hZ₂_pos.ne'
    have hZ_ratio (u v : Euclid d) (hu : u ∈ Ω.carrier) (hv : v ∈ Ω.carrier) :
        ∫ y in Ω.carrier, K (u, y) * Real.exp (g₂ y) ≤
          Λ₀ * ∫ y in Ω.carrier, K (v, y) * Real.exp (g₂ y) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (((hK_slice u hu).mul (Real.continuous_exp.comp_continuousOn hg₂)).integrableOn_compact
          Ω.isCompact)
        ((((hK_slice v hv).mul (Real.continuous_exp.comp_continuousOn hg₂)).integrableOn_compact
          Ω.isCompact).const_mul Λ₀) Ω.measurableSet fun y hy ↦ ?_
      have hKu := (hK_bnds u hu y hy).2
      have hKv := (hK_bnds v hv y hy).1
      calc K (u, y) * Real.exp (g₂ y) ≤ (Λ₀ * m) * Real.exp (g₂ y) :=
            mul_le_mul_of_nonneg_right hKu (Real.exp_pos _).le
        _ ≤ (Λ₀ * K (v, y)) * Real.exp (g₂ y) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKv (by linarith))
              (Real.exp_pos _).le
        _ = Λ₀ * (K (v, y) * Real.exp (g₂ y)) := by ring
    have hw_ratio (u v : Euclid d) (hu : u ∈ Ω.carrier) (hv : v ∈ Ω.carrier)
        (y : Euclid d) (hy : y ∈ Ω.carrier) :
        (K (u, y) * Real.exp (g₂ y)) / (∫ z in Ω.carrier, K (u, z) * Real.exp (g₂ z)) ≤
          Λ * ((K (v, y) * Real.exp (g₂ y)) / (∫ z in Ω.carrier, K (v, z) * Real.exp (g₂ z))) := by
      have hKu_pos := hI_pos g₂ hg₂ hu
      have hKv_pos := hI_pos g₂ hg₂ hv
      have hKu_b := (hK_bnds u hu y hy).2
      have hKv_b := (hK_bnds v hv y hy).1
      have hZv := hZ_ratio v u hv hu
      have hK_div : K (u, y) / K (v, y) ≤ Λ₀ :=
        (div_le_iff₀ (hK_pos v hv y hy)).mpr (hKu_b.trans (mul_le_mul_of_nonneg_left hKv_b
          (by linarith)))
      rw [div_le_iff₀ hKu_pos]
      calc K (u, y) * Real.exp (g₂ y)
          = (K (u, y) / K (v, y)) * (K (v, y) * Real.exp (g₂ y)) := by
            field_simp [(hK_pos v hv y hy).ne']
        _ ≤ Λ₀ * (K (v, y) * Real.exp (g₂ y)) :=
            mul_le_mul_of_nonneg_right hK_div (mul_nonneg (hK_pos v hv y hy).le (Real.exp_pos _).le)
        _ = Λ₀ * (((K (v, y) * Real.exp (g₂ y)) /
              ∫ z in Ω.carrier, K (v, z) * Real.exp (g₂ z)) *
              ∫ z in Ω.carrier, K (v, z) * Real.exp (g₂ z)) := by
            field_simp [hKv_pos.ne']
        _ ≤ Λ₀ * (((K (v, y) * Real.exp (g₂ y)) /
              ∫ z in Ω.carrier, K (v, z) * Real.exp (g₂ z)) *
              (Λ₀ * ∫ z in Ω.carrier, K (u, z) * Real.exp (g₂ z))) := by
            gcongr
            · exact div_nonneg (mul_nonneg (hK_pos v hv y hy).le (Real.exp_pos _).le) hKv_pos.le
        _ = Λ * ((K (v, y) * Real.exp (g₂ y)) /
              ∫ z in Ω.carrier, K (v, z) * Real.exp (g₂ z)) *
              ∫ z in Ω.carrier, K (u, z) * Real.exp (g₂ z) := by
            dsimp only [Λ]; ring
    let A := ∫ y in Ω.carrier, w₁ y * lam y
    let B := ∫ y in Ω.carrier, w₂ y * lam y
    have hB0 : 0 ≤ B := setIntegral_nonneg Ω.measurableSet fun y hy ↦
      mul_nonneg (hw₂_nn y hy) (hlam_bnds y hy).1
    have hAB : A ≤ Λ * B := by
      rw [show Λ * B = ∫ y in Ω.carrier, Λ * (w₂ y * lam y) by rw [integral_const_mul]]
      exact setIntegral_mono_on ((hw₁_cont.mul hlam_cont).integrableOn_compact Ω.isCompact)
        (((hw₂_cont.mul hlam_cont).integrableOn_compact Ω.isCompact).const_mul Λ) Ω.measurableSet
        fun y hy ↦ (mul_le_mul_of_nonneg_right (hw_ratio x₁ x₂ hx₁ hx₂ y hy)
          (hlam_bnds y hy).1).trans_eq (by ring)
    have hBA : 1 - B ≤ Λ * (1 - A) := by
      have hint_w2 : IntegrableOn w₂ Ω.carrier volume := hw₂_cont.integrableOn_compact Ω.isCompact
      have hint_wl2 : IntegrableOn (fun y ↦ w₂ y * lam y) Ω.carrier volume :=
        (hw₂_cont.mul hlam_cont).integrableOn_compact Ω.isCompact
      have hint_w1 : IntegrableOn w₁ Ω.carrier volume := hw₁_cont.integrableOn_compact Ω.isCompact
      have hint_wl1 : IntegrableOn (fun y ↦ w₁ y * lam y) Ω.carrier volume :=
        (hw₁_cont.mul hlam_cont).integrableOn_compact Ω.isCompact
      have h1B : 1 - B = ∫ y in Ω.carrier, w₂ y * (1 - lam y) := by
        have hsub_int : ∫ y in Ω.carrier, (w₂ y - w₂ y * lam y) =
            (∫ y in Ω.carrier, w₂ y) - ∫ y in Ω.carrier, w₂ y * lam y :=
          integral_sub hint_w2 hint_wl2
        rw [setIntegral_congr_fun Ω.measurableSet (fun y _ ↦ by ring :
          ∀ y ∈ Ω.carrier, w₂ y * (1 - lam y) = w₂ y - w₂ y * lam y), hsub_int, hw₂_mass]
      have h1A : Λ * (1 - A) = ∫ y in Ω.carrier, Λ * (w₁ y * (1 - lam y)) := by
        have hsub_int : ∫ y in Ω.carrier, (w₁ y - w₁ y * lam y) =
            (∫ y in Ω.carrier, w₁ y) - ∫ y in Ω.carrier, w₁ y * lam y :=
          integral_sub hint_w1 hint_wl1
        rw [integral_const_mul, setIntegral_congr_fun Ω.measurableSet (fun y _ ↦ by ring :
          ∀ y ∈ Ω.carrier, w₁ y * (1 - lam y) = w₁ y - w₁ y * lam y), hsub_int, hw₁_mass]
      rw [h1B, h1A]
      exact setIntegral_mono_on
        ((hw₂_cont.mul (continuousOn_const.sub hlam_cont)).integrableOn_compact Ω.isCompact)
        (((hw₁_cont.mul (continuousOn_const.sub hlam_cont)).integrableOn_compact
          Ω.isCompact).const_mul Λ)
        Ω.measurableSet fun y hy ↦
          (mul_le_mul_of_nonneg_right (hw_ratio x₂ x₁ hx₂ hx₁ y hy)
            (sub_nonneg.mpr (hlam_bnds y hy).2)).trans_eq (by ring)
    have hF_repr (x : Euclid d) (hx : x ∈ Ω.carrier)
        (w : Euclid d → ℝ) (hw : w = fun y ↦ (K (x, y) * Real.exp (g₂ y)) /
          (∫ z in Ω.carrier, K (x, z) * Real.exp (g₂ z)))
        (hw_cont : ContinuousOn w Ω.carrier) (hw_mass : ∫ y in Ω.carrier, w y = 1) :
        F g₁ x - F g₂ x = m_mid - R +
          Real.log ((∫ y in Ω.carrier, w y * lam y) * E + (1 - ∫ y in Ω.carrier, w y * lam y)) := by
      set Z := ∫ z in Ω.carrier, K (x, z) * Real.exp (g₂ z)
      have hZ_pos : 0 < Z := hI_pos g₂ hg₂ hx
      set C := ∫ y in Ω.carrier, w y * lam y
      have hI1_eq : ∫ y in Ω.carrier, K (x, y) * Real.exp (g₁ y) =
          (Z * Real.exp (m_mid - R)) * (C * E + (1 - C)) := by
        have hid : ∫ y in Ω.carrier, w y * (lam y * E + (1 - lam y)) = C * E + (1 - C) := by
          have hint_wl : IntegrableOn (fun y ↦ w y * lam y) Ω.carrier volume :=
            (hw_cont.mul hlam_cont).integrableOn_compact Ω.isCompact
          have hint_w : IntegrableOn w Ω.carrier volume := hw_cont.integrableOn_compact Ω.isCompact
          have hadd_int : ∫ y in Ω.carrier, ((w y * lam y) * E + (w y - w y * lam y)) =
              (∫ y in Ω.carrier, (w y * lam y) * E) + ∫ y in Ω.carrier, (w y - w y * lam y) :=
            integral_add (hint_wl.mul_const E) (hint_w.sub hint_wl)
          have hsub_int : ∫ y in Ω.carrier, (w y - w y * lam y) =
              (∫ y in Ω.carrier, w y) - ∫ y in Ω.carrier, w y * lam y :=
            integral_sub hint_w hint_wl
          rw [setIntegral_congr_fun Ω.measurableSet (fun y _ ↦ by ring :
            ∀ y ∈ Ω.carrier, w y * (lam y * E + (1 - lam y)) =
              (w y * lam y) * E + (w y - w y * lam y)),
            hadd_int, integral_mul_const, hsub_int, hw_mass]
        rw [← hid, ← integral_const_mul]
        refine setIntegral_congr_fun Ω.measurableSet fun y _ ↦ ?_
        have hg₁_eq : g₁ y = m_mid + g₂ y + h y := by dsimp only [h]; ring
        rw [hg₁_eq, Real.exp_add, Real.exp_add, hlam_rep y, hw]
        dsimp only
        rw [Real.exp_sub, Real.exp_neg]
        field_simp [hZ_pos.ne', (Real.exp_pos R).ne']
      have hCE_pos : 0 < C * E + (1 - C) := by
        have hC0 : 0 ≤ C := setIntegral_nonneg Ω.measurableSet fun y hy ↦ by
          rw [hw]; exact mul_nonneg (div_nonneg (mul_nonneg (hK_pos x hx y hy).le
            (Real.exp_pos _).le) hZ_pos.le) (hlam_bnds y hy).1
        have hC1 : C ≤ 1 := calc
          C ≤ ∫ y in Ω.carrier, w y := setIntegral_mono_on
              ((hw_cont.mul hlam_cont).integrableOn_compact Ω.isCompact)
              (hw_cont.integrableOn_compact Ω.isCompact) Ω.measurableSet fun y hy ↦ by
                refine mul_le_of_le_one_right ?_ (hlam_bnds y hy).2
                rw [hw]; exact div_nonneg (mul_nonneg (hK_pos x hx y hy).le (Real.exp_pos _).le)
                  hZ_pos.le
          _ = 1 := hw_mass
        nlinarith
      dsimp only [F]
      rw [hI1_eq, Real.log_mul (mul_pos hZ_pos (Real.exp_pos _)).ne' hCE_pos.ne',
        Real.log_mul hZ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      change Real.log Z + (m_mid - R) + Real.log (C * E + (1 - C)) - Real.log Z = _
      ring
    dsimp only [Pi.sub_apply]
    rw [hF_repr x₁ hx₁ w₁ rfl hw₁_cont hw₁_mass, hF_repr x₂ hx₂ w₂ rfl hw₂_cont hw₂_mass]
    have hA0 : 0 ≤ A := setIntegral_nonneg Ω.measurableSet fun y hy ↦
      mul_nonneg (hw₁_nn y hy) (hlam_bnds y hy).1
    have hA1 : A ≤ 1 := by
      calc A ≤ ∫ y in Ω.carrier, w₁ y := setIntegral_mono_on
            ((hw₁_cont.mul hlam_cont).integrableOn_compact Ω.isCompact)
            (hw₁_cont.integrableOn_compact Ω.isCompact) Ω.measurableSet fun y hy ↦
              mul_le_of_le_one_right (hw₁_nn y hy) (hlam_bnds y hy).2
        _ = 1 := hw₁_mass
    have hB1 : B ≤ 1 := by
      calc B ≤ ∫ y in Ω.carrier, w₂ y := setIntegral_mono_on
            ((hw₂_cont.mul hlam_cont).integrableOn_compact Ω.isCompact)
            (hw₂_cont.integrableOn_compact Ω.isCompact) Ω.measurableSet fun y hy ↦
              mul_le_of_le_one_right (hw₂_nn y hy) (hlam_bnds y hy).2
        _ = 1 := hw₂_mass
    have hAE_pos : 0 < A * E + (1 - A) := by nlinarith
    have hBE_pos : 0 < B * E + (1 - B) := by nlinarith
    have hsub_log : (m_mid - R + Real.log (A * E + (1 - A))) -
        (m_mid - R + Real.log (B * E + (1 - B))) =
        Real.log ((A * E + (1 - A)) / (B * E + (1 - B))) := by
      rw [Real.log_div hAE_pos.ne' hBE_pos.ne']; ring
    rw [hsub_log]
    have hlog1 := Real.log_le_log (div_pos hAE_pos hBE_pos)
      (hilbert_log_kernel_ratio_le hΛ hE_gt.le hB0 hAB hBA)
    exact hlog1.trans (hilbert_log_func_le hΛ hs0)

/-! ### 3. Continuous Sinkhorn operators, existence, and relative potentials -/

/-- One-step Birkhoff contraction rate `(exp(4 C_OT) - 1) / (exp(4 C_OT) + 1)`. -/
def halfContractRate (C_OT : ℝ) : ℝ :=
  (Real.exp (4 * C_OT) - 1) / (Real.exp (4 * C_OT) + 1)

/-- Full-cycle Sinkhorn contraction rate `(halfContractRate C_OT)^2`. -/
def sinkhornContractRate (C_OT : ℝ) : ℝ := (halfContractRate C_OT) ^ 2

/-- Unfolding identity for `halfContractRate`. -/
theorem halfContractRate_def (C_OT : ℝ) :
    halfContractRate C_OT = (Real.exp (4 * C_OT) - 1) / (Real.exp (4 * C_OT) + 1) := by rfl

/-- Unfolding identity for `sinkhornContractRate`. -/
theorem sinkhornContractRate_def (C_OT : ℝ) :
    sinkhornContractRate C_OT = (halfContractRate C_OT) ^ 2 := by rfl

/-- Nonnegativity of `halfContractRate C_OT` for `0 ≤ C_OT`. -/
theorem halfContractRate_nonneg {C_OT : ℝ} (hC : 0 ≤ C_OT) :
    0 ≤ halfContractRate C_OT := by
  rw [halfContractRate_def]
  have h1 : 1 ≤ Real.exp (4 * C_OT) := Real.one_le_exp (by positivity)
  exact div_nonneg (sub_nonneg.mpr h1) (by linarith)

/-- Strict upper bound `halfContractRate C_OT < 1`. -/
theorem halfContractRate_lt_one (C_OT : ℝ) : halfContractRate C_OT < 1 := by
  rw [halfContractRate_def]
  have hp : 0 < Real.exp (4 * C_OT) := Real.exp_pos _
  rw [div_lt_one (by linarith)]; linarith

/-- Strict upper bound `sinkhornContractRate C_OT < 1` for `0 ≤ C_OT`. -/
theorem sinkhornContractRate_lt_one {C_OT : ℝ} (hC : 0 ≤ C_OT) :
    sinkhornContractRate C_OT < 1 := by
  have h0 := halfContractRate_nonneg hC
  have h1 := halfContractRate_lt_one C_OT
  rw [sinkhornContractRate_def]
  nlinarith

/-- Nonnegativity of `sinkhornContractRate C_OT`. -/
theorem sinkhornContractRate_nonneg (C_OT : ℝ) : 0 ≤ sinkhornContractRate C_OT := by
  rw [sinkhornContractRate_def]; exact sq_nonneg _

/-- Metric projection / clamping of `t : ℝ` onto `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)

/-- Unfolding identity for `clamp01`. -/
theorem clamp01_def (t : ℝ) :
    clamp01 t = (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) := by rfl

/-- `clamp01 t ∈ [0, 1]` for every `t : ℝ`. -/
theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one t).2

/-- `clamp01 t = t` whenever `t ∈ [0, 1]`. -/
theorem clamp01_eq_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  rw [clamp01_def, Set.projIcc_of_mem zero_le_one ht]

/-- 1-Lipschitzness of `clamp01`. -/
theorem abs_clamp01_sub_le (r t : ℝ) : |clamp01 r - clamp01 t| ≤ |r - t| := by
  have h : ∀ u : ℝ, clamp01 u = max (0 : ℝ) (min (1 : ℝ) u) := fun u ↦ by
    rw [clamp01_def]; rfl
  have hmin : |min (1 : ℝ) r - min (1 : ℝ) t| ≤ |r - t| := by
    have h1 := le_abs_self (r - t)
    have h2 := neg_abs_le (r - t)
    rcases le_total r 1 with hr | hr <;> rcases le_total t 1 with ht | ht
    · rw [min_eq_right hr, min_eq_right ht]
    · rw [min_eq_right hr, min_eq_left ht]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [min_eq_left hr, min_eq_right ht]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [min_eq_left hr, min_eq_left ht, sub_self, abs_zero]; exact abs_nonneg _
  have hmax (a b : ℝ) : |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := by
    have h1 := le_abs_self (a - b)
    have h2 := neg_abs_le (a - b)
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [max_eq_left ha, max_eq_right hb]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  rw [h r, h t]
  exact (hmax _ _).trans hmin

/-- First Sinkhorn update operator `ψ ↦ log μ_t - log ∫_Ω π'(·, y) exp(ψ(y)) dy`. -/
def sinkhornStepA {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (ψ : Euclid d → ℝ)
    (x : Euclid d) : ℝ :=
  logμDensity A (clamp01 t) (projCarrier A.Ω x) -
    Real.log (∫ y in A.Ω.carrier,
      A.ref.π0Density (projCarrier A.Ω x, y) * Real.exp (ψ (projCarrier A.Ω y)))

/-- Unfolding identity for `sinkhornStepA`. -/
theorem sinkhornStepA_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (ψ : Euclid d → ℝ)
    (x : Euclid d) :
    sinkhornStepA A t ψ x =
      logμDensity A (clamp01 t) (projCarrier A.Ω x) -
        Real.log (∫ y in A.Ω.carrier,
          A.ref.π0Density (projCarrier A.Ω x, y) * Real.exp (ψ (projCarrier A.Ω y))) := by rfl

/-- Second Sinkhorn update operator `φ ↦ log ν_t - log ∫_Ω π'(x, ·) exp(φ(x)) dx`. -/
def sinkhornStepB {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (φ : Euclid d → ℝ)
    (y : Euclid d) : ℝ :=
  logνDensity A (clamp01 t) (projCarrier A.Ω y) -
    Real.log (∫ x in A.Ω.carrier,
      A.ref.π0Density (x, projCarrier A.Ω y) * Real.exp (φ (projCarrier A.Ω x)))

/-- Unfolding identity for `sinkhornStepB`. -/
theorem sinkhornStepB_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (φ : Euclid d → ℝ)
    (y : Euclid d) :
    sinkhornStepB A t φ y =
      logνDensity A (clamp01 t) (projCarrier A.Ω y) -
        Real.log (∫ x in A.Ω.carrier,
          A.ref.π0Density (x, projCarrier A.Ω y) * Real.exp (φ (projCarrier A.Ω x))) := by rfl

/-- Full-cycle Sinkhorn operator `ψ ↦ sinkhornStepB A t (sinkhornStepA A t ψ)`. -/
def sinkhornOp {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (ψ : Euclid d → ℝ)
    (y : Euclid d) : ℝ :=
  sinkhornStepB A t (sinkhornStepA A t ψ) y

/-- Unfolding identity for `sinkhornOp`. -/
theorem sinkhornOp_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (ψ : Euclid d → ℝ)
    (y : Euclid d) :
    sinkhornOp A t ψ y = sinkhornStepB A t (sinkhornStepA A t ψ) y := by rfl

private lemma continuous_sinkhorn_log_int {d : ℕ} (A : TransferAssumptions d)
    {K : Euclid d × Euclid d → ℝ} (hK_cont : ContinuousOn K (A.Ω.carrier ×ˢ A.Ω.carrier))
    (hK_pos : ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier, 0 < K (x, y))
    (hK_max : ∀ z ∈ A.Ω.carrier ×ˢ A.Ω.carrier, |K z| ≤ Real.exp A.ref.C_OT)
    {g : Euclid d → ℝ} (hg : ContinuousOn g A.Ω.carrier) :
    Continuous fun x ↦ Real.log (∫ y in A.Ω.carrier,
      K (projCarrier A.Ω x, y) * Real.exp (g (projCarrier A.Ω y))) := by
  have hproj := continuous_projCarrier A.Ω
  have hg_ext : Continuous (fun y ↦ Real.exp (g (projCarrier A.Ω y))) :=
    Real.continuous_exp.comp (continuousOn_proj A.Ω hg)
  obtain ⟨Mg, hMg⟩ := A.Ω.isCompact.exists_bound_of_continuousOn hg_ext.continuousOn
  have hI_cont : Continuous (fun x ↦ ∫ y in A.Ω.carrier,
      K (projCarrier A.Ω x, y) * Real.exp (g (projCarrier A.Ω y))) := by
    rw [continuous_iff_continuousAt]; intro x₀
    change Tendsto (fun x ↦ ∫ y, K (projCarrier A.Ω x, y) *
        Real.exp (g (projCarrier A.Ω y)) ∂A.Ω.vol)
      (𝓝 x₀) (𝓝 (∫ y, K (projCarrier A.Ω x₀, y) *
        Real.exp (g (projCarrier A.Ω y)) ∂A.Ω.vol))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.exp A.ref.C_OT * max Mg 0) ?_ ?_ (integrable_const (μ := A.Ω.vol) _) ?_
    · filter_upwards with x
      have hpx := (projCarrier A.Ω x).2
      have hslice : ContinuousOn (fun y ↦ K (projCarrier A.Ω x, y)) A.Ω.carrier :=
        hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hpx, hy⟩
      exact (hslice.mul hg_ext.continuousOn).aestronglyMeasurable A.Ω.measurableSet
    · filter_upwards with x
      filter_upwards [ae_restrict_mem A.Ω.measurableSet] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK_max _ ⟨(projCarrier A.Ω x).2, hy⟩)
        (le_trans (by simpa [Real.norm_eq_abs] using hMg y hy) (le_max_left _ _))
        (abs_nonneg _) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem A.Ω.measurableSet] with y hy
      have hc : Continuous (fun x ↦ K (projCarrier A.Ω x, y)) :=
        hK_cont.comp_continuous (hproj.prodMk continuous_const) fun x ↦ ⟨(projCarrier A.Ω x).2, hy⟩
      exact (hc.continuousAt (x := x₀)).mul tendsto_const_nhds
  refine hI_cont.log fun x ↦ (integral_pos_of_continuousOn_pos A.Ω ?_ fun y hy ↦
    mul_pos (hK_pos _ (projCarrier A.Ω x).2 y hy) (Real.exp_pos _)).ne'
  exact (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hy ↦ ⟨(projCarrier A.Ω x).2, hy⟩).mul hg_ext.continuousOn

/-- Continuity of `sinkhornStepA A t ψ` on `Euclid d`. -/
theorem continuous_sinkhornStepA {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    {ψ : Euclid d → ℝ} (hψ : ContinuousOn ψ A.Ω.carrier) :
    Continuous (sinkhornStepA A t ψ) := by
  have hlogμ : Continuous (fun x ↦ logμDensity A (clamp01 t) (projCarrier A.Ω x)) :=
    (contDiff_one_logμDensity A (clamp01_mem t)).continuous.comp (continuous_projCarrier A.Ω)
  have hπ_max : ∀ z ∈ A.Ω.carrier ×ˢ A.Ω.carrier, |A.ref.π0Density z| ≤ Real.exp A.ref.C_OT :=
    fun z hz ↦ by
      rw [abs_of_pos (A.ref.π0_pos z.1 hz.1 z.2 hz.2)]
      exact (A.ref.exp_neg_le_π0_and_le_exp hz.1 hz.2).2
  exact hlogμ.sub (continuous_sinkhorn_log_int A A.ref.continuousOn_π0 A.ref.π0_pos hπ_max hψ)

/-- Continuity of `sinkhornStepB A t φ` on `Euclid d`. -/
theorem continuous_sinkhornStepB {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    {φ : Euclid d → ℝ} (hφ : ContinuousOn φ A.Ω.carrier) :
    Continuous (sinkhornStepB A t φ) := by
  have hlogν : Continuous (fun y ↦ logνDensity A (clamp01 t) (projCarrier A.Ω y)) :=
    (contDiff_one_logνDensity A (clamp01_mem t)).continuous.comp (continuous_projCarrier A.Ω)
  have hswap_cont : ContinuousOn (fun z : Euclid d × Euclid d ↦ A.ref.π0Density z.swap)
      (A.Ω.carrier ×ˢ A.Ω.carrier) :=
    A.ref.continuousOn_π0.comp continuous_swap.continuousOn fun _ hz ↦ ⟨hz.2, hz.1⟩
  have hswap_max : ∀ z ∈ A.Ω.carrier ×ˢ A.Ω.carrier,
      |A.ref.π0Density z.swap| ≤ Real.exp A.ref.C_OT := fun z hz ↦ by
    rcases z with ⟨x, y⟩
    dsimp only [Prod.swap]
    rw [abs_of_pos (A.ref.π0_pos y hz.2 x hz.1)]
    exact (A.ref.exp_neg_le_π0_and_le_exp hz.2 hz.1).2
  exact hlogν.sub (continuous_sinkhorn_log_int A hswap_cont
    (fun y hy x hx ↦ A.ref.π0_pos x hx y hy) hswap_max hφ)

/-- Continuity of `sinkhornOp A t ψ` on `Euclid d`. -/
theorem continuous_sinkhornOp {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    {ψ : Euclid d → ℝ} (hψ : ContinuousOn ψ A.Ω.carrier) :
    Continuous (sinkhornOp A t ψ) :=
  continuous_sinkhornStepB A t (continuous_sinkhornStepA A t hψ).continuousOn

/-- Perturbation bound for `sinkhornStepA`. -/
theorem supNormOn_sinkhornStepA_sub_le {d : ℕ} (A : TransferAssumptions d) (r t : ℝ)
    {ψ₁ ψ₂ : Euclid d → ℝ} (hψ₁ : ContinuousOn ψ₁ A.Ω.carrier)
    (hψ₂ : ContinuousOn ψ₂ A.Ω.carrier) :
    supNormOn A.Ω.carrier (fun x ↦ sinkhornStepA A r ψ₁ x - sinkhornStepA A t ψ₂ x) ≤
      supNormOn A.Ω.carrier (fun x ↦ logμDensity A (clamp01 r) x - logμDensity A (clamp01 t) x) +
        supNormOn A.Ω.carrier (ψ₁ - ψ₂) := by
  have h0 : 0 ≤ supNormOn A.Ω.carrier
      (fun x ↦ logμDensity A (clamp01 r) x - logμDensity A (clamp01 t) x) +
      supNormOn A.Ω.carrier (ψ₁ - ψ₂) :=
    add_nonneg (supNormOn_nonneg _ _) (supNormOn_nonneg _ _)
  refine supNormOn_le_of_forall_le h0 fun x hx ↦ ?_
  have hpx : (projCarrier A.Ω x : Euclid d) = x := projCarrier_eq_self_aux A.Ω hx
  have hk_cont : ContinuousOn (fun y ↦ A.ref.π0Density (x, y)) A.Ω.carrier :=
    A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩
  have hk_pos : ∀ y ∈ A.Ω.carrier, 0 < A.ref.π0Density (x, y) := fun y hy ↦ A.ref.π0_pos x hx y hy
  have h1 : |logμDensity A (clamp01 r) x - logμDensity A (clamp01 t) x| ≤
      supNormOn A.Ω.carrier
        (fun z ↦ logμDensity A (clamp01 r) z - logμDensity A (clamp01 t) z) := by
    change |(logμDensity A (clamp01 r) - logμDensity A (clamp01 t)) x| ≤
      supNormOn A.Ω.carrier (logμDensity A (clamp01 r) - logμDensity A (clamp01 t))
    simpa [Real.norm_eq_abs] using norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      (((contDiff_one_logμDensity A (clamp01_mem r)).continuous.sub
        (contDiff_one_logμDensity A (clamp01_mem t)).continuous).continuousOn) hx
  have h2 := abs_log_integral_sub_le A.Ω hk_cont hk_pos hψ₁ hψ₂
  have heq1 : ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₁ (projCarrier A.Ω y)) =
      ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₁ y) :=
    setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by rw [projCarrier_eq_self_aux A.Ω hy]
  have heq2 : ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₂ (projCarrier A.Ω y)) =
      ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₂ y) :=
    setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by rw [projCarrier_eq_self_aux A.Ω hy]
  rw [sinkhornStepA_def, sinkhornStepA_def, hpx, heq1, heq2, Real.norm_eq_abs]
  have hsub : (logμDensity A (clamp01 r) x -
        Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₁ y))) -
      (logμDensity A (clamp01 t) x -
        Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₂ y))) =
      (logμDensity A (clamp01 r) x - logμDensity A (clamp01 t) x) -
        (Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₁ y)) -
          Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₂ y))) := by ring
  rw [hsub]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Perturbation bound for `sinkhornStepB`. -/
theorem supNormOn_sinkhornStepB_sub_le {d : ℕ} (A : TransferAssumptions d) (r t : ℝ)
    {φ₁ φ₂ : Euclid d → ℝ} (hφ₁ : ContinuousOn φ₁ A.Ω.carrier)
    (hφ₂ : ContinuousOn φ₂ A.Ω.carrier) :
    supNormOn A.Ω.carrier (fun y ↦ sinkhornStepB A r φ₁ y - sinkhornStepB A t φ₂ y) ≤
      supNormOn A.Ω.carrier (fun y ↦ logνDensity A (clamp01 r) y - logνDensity A (clamp01 t) y) +
        supNormOn A.Ω.carrier (φ₁ - φ₂) := by
  have h0 : 0 ≤ supNormOn A.Ω.carrier
      (fun y ↦ logνDensity A (clamp01 r) y - logνDensity A (clamp01 t) y) +
      supNormOn A.Ω.carrier (φ₁ - φ₂) :=
    add_nonneg (supNormOn_nonneg _ _) (supNormOn_nonneg _ _)
  refine supNormOn_le_of_forall_le h0 fun y hy ↦ ?_
  have hpy : (projCarrier A.Ω y : Euclid d) = y := projCarrier_eq_self_aux A.Ω hy
  have hk_cont : ContinuousOn (fun x ↦ A.ref.π0Density (x, y)) A.Ω.carrier :=
    A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy⟩
  have hk_pos : ∀ x ∈ A.Ω.carrier, 0 < A.ref.π0Density (x, y) := fun x hx ↦ A.ref.π0_pos x hx y hy
  have h1 : |logνDensity A (clamp01 r) y - logνDensity A (clamp01 t) y| ≤
      supNormOn A.Ω.carrier
        (fun z ↦ logνDensity A (clamp01 r) z - logνDensity A (clamp01 t) z) := by
    change |(logνDensity A (clamp01 r) - logνDensity A (clamp01 t)) y| ≤
      supNormOn A.Ω.carrier (logνDensity A (clamp01 r) - logνDensity A (clamp01 t))
    simpa [Real.norm_eq_abs] using norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      (((contDiff_one_logνDensity A (clamp01_mem r)).continuous.sub
        (contDiff_one_logνDensity A (clamp01_mem t)).continuous).continuousOn) hy
  have h2 := abs_log_integral_sub_le A.Ω hk_cont hk_pos hφ₁ hφ₂
  have heq1 : ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ₁ (projCarrier A.Ω x)) =
      ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ₁ x) :=
    setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by rw [projCarrier_eq_self_aux A.Ω hx]
  have heq2 : ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ₂ (projCarrier A.Ω x)) =
      ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ₂ x) :=
    setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by rw [projCarrier_eq_self_aux A.Ω hx]
  rw [sinkhornStepB_def, sinkhornStepB_def, hpy, heq1, heq2, Real.norm_eq_abs]
  have hsub : (logνDensity A (clamp01 r) y -
        Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ₁ x))) -
      (logνDensity A (clamp01 t) y -
        Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ₂ x))) =
      (logνDensity A (clamp01 r) y - logνDensity A (clamp01 t) y) -
        (Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ₁ x)) -
          Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ₂ x))) := by ring
  rw [hsub]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Time-perturbation bound for `sinkhornOp A · ψ`. -/
theorem supNormOn_sinkhornOp_time_sub_le {d : ℕ} (A : TransferAssumptions d) (r t : ℝ)
    {ψ : Euclid d → ℝ} (hψ : ContinuousOn ψ A.Ω.carrier) :
    supNormOn A.Ω.carrier (fun y ↦ sinkhornOp A r ψ y - sinkhornOp A t ψ y) ≤
      logTimeLipConst A * |clamp01 r - clamp01 t| := by
  have hA := supNormOn_sinkhornStepA_sub_le A r t hψ hψ
  have h0_sup : supNormOn A.Ω.carrier (ψ - ψ) = 0 := by
    rw [sub_self]
    exact le_antisymm (supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp)
      (supNormOn_nonneg _ _)
  rw [h0_sup, add_zero] at hA
  have hB := supNormOn_sinkhornStepB_sub_le A r t (continuous_sinkhornStepA A r hψ).continuousOn
    (continuous_sinkhornStepA A t hψ).continuousOn
  have hlog := temporal_log_density_lipschitz A (clamp01_mem r) (clamp01_mem t)
  change supNormOn A.Ω.carrier (fun y ↦ sinkhornOp A r ψ y - sinkhornOp A t ψ y) ≤ _ at hB
  exact hB.trans ((add_le_add le_rfl hA).trans (by linarith))

/-- Strict oscillation contraction for `sinkhornOp A t` with factor `sinkhornContractRate C_OT < 1`.
-/
theorem oscOn_sinkhornOp_contraction {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    {ψ₁ ψ₂ : Euclid d → ℝ} (hψ₁ : ContinuousOn ψ₁ A.Ω.carrier)
    (hψ₂ : ContinuousOn ψ₂ A.Ω.carrier) :
    oscOn A.Ω.carrier (fun y ↦ sinkhornOp A t ψ₁ y - sinkhornOp A t ψ₂ y) ≤
      sinkhornContractRate A.ref.C_OT * oscOn A.Ω.carrier (ψ₁ - ψ₂) := by
  set m := Real.exp (-A.ref.C_OT)
  set Λ₀ := Real.exp (2 * A.ref.C_OT)
  have hm_pos : 0 < m := Real.exp_pos _
  have hΛ₀_ge : 1 ≤ Λ₀ := Real.one_le_exp (by linarith [A.ref.hC_OT_nonneg])
  have hΛ₀_sq : Λ₀ ^ 2 = Real.exp (4 * A.ref.C_OT) := by
    dsimp only [Λ₀]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hK_bnds : ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier,
      m ≤ A.ref.π0Density (x, y) ∧ A.ref.π0Density (x, y) ≤ Λ₀ * m := fun x hx y hy ↦ by
    have hb := A.ref.exp_neg_le_π0_and_le_exp hx hy
    refine ⟨hb.1, hb.2.trans_eq ?_⟩
    dsimp only [Λ₀, m]; rw [← Real.exp_add]; congr 1; ring
  have hK_swap_cont : ContinuousOn (fun z : Euclid d × Euclid d ↦ A.ref.π0Density z.swap)
      (A.Ω.carrier ×ˢ A.Ω.carrier) :=
    A.ref.continuousOn_π0.comp continuous_swap.continuousOn fun _ hz ↦ ⟨hz.2, hz.1⟩
  have hK_swap_bnds : ∀ y ∈ A.Ω.carrier, ∀ x ∈ A.Ω.carrier,
      m ≤ A.ref.π0Density (x, y) ∧ A.ref.π0Density (x, y) ≤ Λ₀ * m := fun y hy x hx ↦
    hK_bnds x hx y hy
  have hstepA : oscOn A.Ω.carrier (fun x ↦ sinkhornStepA A t ψ₁ x - sinkhornStepA A t ψ₂ x) ≤
      halfContractRate A.ref.C_OT * oscOn A.Ω.carrier (ψ₁ - ψ₂) := by
    have hcon := integral_ratio_osc_contraction A.Ω hm_pos hΛ₀_ge A.ref.continuousOn_π0 hK_bnds
      hψ₁ hψ₂
    rw [hΛ₀_sq] at hcon
    have heq_neg : ∀ x ∈ A.Ω.carrier, sinkhornStepA A t ψ₁ x - sinkhornStepA A t ψ₂ x =
        -(Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₁ y)) -
          Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₂ y))) := fun x hx ↦ by
      rw [sinkhornStepA_def, sinkhornStepA_def, projCarrier_eq_self_aux A.Ω hx]
      have h1 : ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₁ (projCarrier A.Ω y)) =
          ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₁ y) :=
        setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by rw [projCarrier_eq_self_aux A.Ω hy]
      have h2 : ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₂ (projCarrier A.Ω y)) =
          ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₂ y) :=
        setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by rw [projCarrier_eq_self_aux A.Ω hy]
      rw [h1, h2]; ring
    have hF_cont : ContinuousOn (fun x ↦
        Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₁ y)) -
        Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ₂ y))) A.Ω.carrier :=
      ((continuous_sinkhornStepA A t hψ₁).continuousOn.sub
        (continuous_sinkhornStepA A t hψ₂).continuousOn).neg.congr fun x hx ↦ by
          simp only [Pi.neg_apply, Pi.sub_apply, heq_neg x hx]; ring
    rw [oscOn_congr A.Ω heq_neg, oscOn_neg A.Ω hF_cont]
    exact hcon.trans_eq (by rw [halfContractRate_def])
  have hφ₁ : ContinuousOn (sinkhornStepA A t ψ₁) A.Ω.carrier :=
    (continuous_sinkhornStepA A t hψ₁).continuousOn
  have hφ₂ : ContinuousOn (sinkhornStepA A t ψ₂) A.Ω.carrier :=
    (continuous_sinkhornStepA A t hψ₂).continuousOn
  have hstepB : oscOn A.Ω.carrier (fun y ↦ sinkhornOp A t ψ₁ y - sinkhornOp A t ψ₂ y) ≤
      halfContractRate A.ref.C_OT *
        oscOn A.Ω.carrier (fun x ↦ sinkhornStepA A t ψ₁ x - sinkhornStepA A t ψ₂ x) := by
    have hcon := integral_ratio_osc_contraction A.Ω hm_pos hΛ₀_ge hK_swap_cont hK_swap_bnds hφ₁ hφ₂
    rw [hΛ₀_sq] at hcon
    have heq_neg : ∀ y ∈ A.Ω.carrier, sinkhornOp A t ψ₁ y - sinkhornOp A t ψ₂ y =
        -(Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) *
            Real.exp (sinkhornStepA A t ψ₁ x)) -
          Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) *
            Real.exp (sinkhornStepA A t ψ₂ x))) := fun y hy ↦ by
      rw [sinkhornOp_def, sinkhornOp_def, sinkhornStepB_def, sinkhornStepB_def,
        projCarrier_eq_self_aux A.Ω hy]
      have h1 : ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) *
            Real.exp (sinkhornStepA A t ψ₁ (projCarrier A.Ω x)) =
          ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (sinkhornStepA A t ψ₁ x) :=
        setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by rw [projCarrier_eq_self_aux A.Ω hx]
      have h2 : ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) *
            Real.exp (sinkhornStepA A t ψ₂ (projCarrier A.Ω x)) =
          ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (sinkhornStepA A t ψ₂ x) :=
        setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by rw [projCarrier_eq_self_aux A.Ω hx]
      rw [h1, h2]; ring
    have hF_cont : ContinuousOn (fun y ↦
        Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) *
          Real.exp (sinkhornStepA A t ψ₁ x)) -
        Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) *
          Real.exp (sinkhornStepA A t ψ₂ x))) A.Ω.carrier :=
      ((continuous_sinkhornOp A t hψ₁).continuousOn.sub
        (continuous_sinkhornOp A t hψ₂).continuousOn).neg.congr fun y hy ↦ by
          simp only [Pi.neg_apply, Pi.sub_apply, heq_neg y hy]; ring
    rw [oscOn_congr A.Ω heq_neg, oscOn_neg A.Ω hF_cont]
    exact hcon.trans_eq (by rw [halfContractRate_def]; rfl)
  calc oscOn A.Ω.carrier (fun y ↦ sinkhornOp A t ψ₁ y - sinkhornOp A t ψ₂ y)
      ≤ halfContractRate A.ref.C_OT *
          oscOn A.Ω.carrier (fun x ↦ sinkhornStepA A t ψ₁ x - sinkhornStepA A t ψ₂ x) := hstepB
    _ ≤ halfContractRate A.ref.C_OT *
          (halfContractRate A.ref.C_OT * oscOn A.Ω.carrier (ψ₁ - ψ₂)) :=
        mul_le_mul_of_nonneg_left hstepA (halfContractRate_nonneg A.ref.hC_OT_nonneg)
    _ = sinkhornContractRate A.ref.C_OT * oscOn A.Ω.carrier (ψ₁ - ψ₂) := by
        rw [sinkhornContractRate_def]; ring

private def normSinkhornC {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    (ψ : C(A.Ω.carrier, ℝ)) : C(A.Ω.carrier, ℝ) :=
  let ψ_ext : Euclid d → ℝ := fun y ↦ ψ (projCarrier A.Ω y)
  let raw : Euclid d → ℝ := sinkhornOp A t ψ_ext
  have hψ_cont : ContinuousOn ψ_ext A.Ω.carrier :=
    (ψ.continuous.comp (continuous_induced_rng.mpr (continuous_projCarrier A.Ω))).continuousOn
  have hraw_cont : Continuous raw := continuous_sinkhornOp A t hψ_cont
  let c : ℝ := Real.log (∫ y in A.Ω.carrier, Real.exp (raw y) * νDensity A (clamp01 t) y)
  ⟨fun y : A.Ω.carrier ↦ raw y - c,
    (hraw_cont.sub continuous_const).comp continuous_subtype_val⟩

private lemma normSinkhornC_apply {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    (ψ : C(A.Ω.carrier, ℝ)) (y : A.Ω.carrier) :
    normSinkhornC A t ψ y =
      sinkhornOp A t (fun z ↦ ψ (projCarrier A.Ω z)) y -
        Real.log (∫ z in A.Ω.carrier,
          Real.exp (sinkhornOp A t (fun w ↦ ψ (projCarrier A.Ω w)) z) *
            νDensity A (clamp01 t) z) := rfl

private lemma normSinkhornC_gauge {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    (ψ : C(A.Ω.carrier, ℝ)) :
    ∫ y in A.Ω.carrier, Real.exp (normSinkhornC A t ψ (projCarrier A.Ω y)) *
      νDensity A (clamp01 t) y = 1 := by
  let ψ_ext : Euclid d → ℝ := fun z ↦ ψ (projCarrier A.Ω z)
  let raw : Euclid d → ℝ := sinkhornOp A t ψ_ext
  have hψ_cont : ContinuousOn ψ_ext A.Ω.carrier :=
    (ψ.continuous.comp (continuous_induced_rng.mpr (continuous_projCarrier A.Ω))).continuousOn
  have hraw_cont : Continuous raw := continuous_sinkhornOp A t hψ_cont
  have hν_cont : Continuous (νDensity A (clamp01 t)) :=
    (contDiff_one_νDensity A (clamp01_mem t)).continuous
  set Z := ∫ z in A.Ω.carrier, Real.exp (raw z) * νDensity A (clamp01 t) z
  have hZ_pos : 0 < Z := integral_pos_of_continuousOn_pos A.Ω
    ((Real.continuous_exp.comp hraw_cont).mul hν_cont).continuousOn
    fun z _ ↦ mul_pos (Real.exp_pos _) (νDensity_pos A (clamp01 t) z)
  have heq : ∀ y ∈ A.Ω.carrier,
      Real.exp (normSinkhornC A t ψ (projCarrier A.Ω y)) * νDensity A (clamp01 t) y =
        Z⁻¹ * (Real.exp (raw y) * νDensity A (clamp01 t) y) := fun y hy ↦ by
    have hp : projCarrier A.Ω y = ⟨y, hy⟩ := Subtype.ext (projCarrier_eq_self_aux A.Ω hy)
    rw [hp, normSinkhornC_apply]
    change Real.exp (raw y - Real.log Z) * νDensity A (clamp01 t) y = _
    rw [Real.exp_sub, Real.exp_log hZ_pos]; ring
  rw [setIntegral_congr_fun A.Ω.measurableSet heq, integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']

private lemma continuous_normSinkhornC {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    let : CompactSpace A.Ω.carrier := isCompact_iff_compactSpace.mp A.Ω.isCompact
    Continuous (normSinkhornC A t) := by
  let : CompactSpace A.Ω.carrier := isCompact_iff_compactSpace.mp A.Ω.isCompact
  refine Metric.continuous_iff.mpr fun ψ₀ ε hε ↦ ⟨ε / 3, by positivity, fun ψ hdist ↦ ?_⟩
  let f₀ : Euclid d → ℝ := fun z ↦ ψ₀ (projCarrier A.Ω z)
  let f : Euclid d → ℝ := fun z ↦ ψ (projCarrier A.Ω z)
  have hf₀ : Continuous f₀ :=
    ψ₀.continuous.comp (continuous_induced_rng.mpr (continuous_projCarrier A.Ω))
  have hf : Continuous f :=
    ψ.continuous.comp (continuous_induced_rng.mpr (continuous_projCarrier A.Ω))
  have hsup_f : supNormOn A.Ω.carrier (f - f₀) ≤ dist ψ ψ₀ := by
    refine supNormOn_le_of_forall_le dist_nonneg fun z hz ↦ ?_
    have hp : projCarrier A.Ω z = ⟨z, hz⟩ := Subtype.ext (projCarrier_eq_self_aux A.Ω hz)
    change |f z - f₀ z| ≤ dist ψ ψ₀
    dsimp only [f, f₀]; rw [hp, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := ψ) (g := ψ₀) ⟨z, hz⟩
  have hA := supNormOn_sinkhornStepA_sub_le A t t hf.continuousOn hf₀.continuousOn
  have h0_sup : supNormOn A.Ω.carrier
      (fun x ↦ logμDensity A (clamp01 t) x - logμDensity A (clamp01 t) x) = 0 := by
    simp_rw [sub_self]
    exact le_antisymm (supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp)
      (supNormOn_nonneg _ _)
  rw [h0_sup, zero_add] at hA
  have hB := supNormOn_sinkhornStepB_sub_le A t t
    (continuous_sinkhornStepA A t hf.continuousOn).continuousOn
    (continuous_sinkhornStepA A t hf₀.continuousOn).continuousOn
  have h0_supB : supNormOn A.Ω.carrier
      (fun y ↦ logνDensity A (clamp01 t) y - logνDensity A (clamp01 t) y) = 0 := by
    simp_rw [sub_self]
    exact le_antisymm (supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp)
      (supNormOn_nonneg _ _)
  rw [h0_supB, zero_add] at hB
  have hraw : supNormOn A.Ω.carrier (fun y ↦ sinkhornOp A t f y - sinkhornOp A t f₀ y) ≤
      dist ψ ψ₀ := hB.trans (hA.trans hsup_f)
  have hraw_f_cont : ContinuousOn (sinkhornOp A t f) A.Ω.carrier :=
    (continuous_sinkhornOp A t hf.continuousOn).continuousOn
  have hraw_f₀_cont : ContinuousOn (sinkhornOp A t f₀) A.Ω.carrier :=
    (continuous_sinkhornOp A t hf₀.continuousOn).continuousOn
  have hν_cont : ContinuousOn (νDensity A (clamp01 t)) A.Ω.carrier :=
    (contDiff_one_νDensity A (clamp01_mem t)).continuous.continuousOn
  have hc_le : |Real.log (∫ z in A.Ω.carrier, Real.exp (sinkhornOp A t f z) *
        νDensity A (clamp01 t) z) -
      Real.log (∫ z in A.Ω.carrier, Real.exp (sinkhornOp A t f₀ z) *
        νDensity A (clamp01 t) z)| ≤ dist ψ ψ₀ := by
    have hlog := abs_log_integral_sub_le A.Ω hν_cont (fun z _ ↦ νDensity_pos A _ z)
      hraw_f_cont hraw_f₀_cont
    have heq1 : ∫ z in A.Ω.carrier, Real.exp (sinkhornOp A t f z) * νDensity A (clamp01 t) z =
        ∫ z in A.Ω.carrier, νDensity A (clamp01 t) z * Real.exp (sinkhornOp A t f z) :=
      setIntegral_congr_fun A.Ω.measurableSet fun z _ ↦ mul_comm _ _
    have heq2 : ∫ z in A.Ω.carrier, Real.exp (sinkhornOp A t f₀ z) * νDensity A (clamp01 t) z =
        ∫ z in A.Ω.carrier, νDensity A (clamp01 t) z * Real.exp (sinkhornOp A t f₀ z) :=
      setIntegral_congr_fun A.Ω.measurableSet fun z _ ↦ mul_comm _ _
    rw [heq1, heq2]
    exact hlog.trans hraw
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ 2 * (ε / 3))).mpr fun y ↦ ?_)
    (by linarith)
  rw [Real.dist_eq, normSinkhornC_apply, normSinkhornC_apply]
  have h1 : |sinkhornOp A t f y.1 - sinkhornOp A t f₀ y.1| ≤ dist ψ ψ₀ := by
    have hnm := norm_le_supNormOn_of_continuousOn A.Ω.isCompact (hraw_f_cont.sub hraw_f₀_cont) y.2
    rw [Real.norm_eq_abs] at hnm
    exact hnm.trans hraw
  have htri : |(sinkhornOp A t f y.1 - Real.log (∫ z in A.Ω.carrier,
        Real.exp (sinkhornOp A t f z) * νDensity A (clamp01 t) z)) -
      (sinkhornOp A t f₀ y.1 - Real.log (∫ z in A.Ω.carrier,
        Real.exp (sinkhornOp A t f₀ z) * νDensity A (clamp01 t) z))| ≤
      |sinkhornOp A t f y.1 - sinkhornOp A t f₀ y.1| +
      |Real.log (∫ z in A.Ω.carrier, Real.exp (sinkhornOp A t f z) * νDensity A (clamp01 t) z) -
        Real.log (∫ z in A.Ω.carrier, Real.exp (sinkhornOp A t f₀ z) *
          νDensity A (clamp01 t) z)| := by
    have hsplit : (sinkhornOp A t f y.1 - Real.log (∫ z in A.Ω.carrier,
          Real.exp (sinkhornOp A t f z) * νDensity A (clamp01 t) z)) -
        (sinkhornOp A t f₀ y.1 - Real.log (∫ z in A.Ω.carrier,
          Real.exp (sinkhornOp A t f₀ z) * νDensity A (clamp01 t) z)) =
        (sinkhornOp A t f y.1 - sinkhornOp A t f₀ y.1) -
        (Real.log (∫ z in A.Ω.carrier, Real.exp (sinkhornOp A t f z) * νDensity A (clamp01 t) z) -
          Real.log (∫ z in A.Ω.carrier, Real.exp (sinkhornOp A t f₀ z) *
            νDensity A (clamp01 t) z)) := by ring
    rw [hsplit]; exact abs_sub _ _
  linarith

private lemma exists_sinkhorn_fixedPt {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    ∃ ψ : C(A.Ω.carrier, ℝ),
      (∀ (y : Euclid d) (hy : y ∈ A.Ω.carrier),
        sinkhornOp A t (fun z ↦ ψ (projCarrier A.Ω z)) y = ψ ⟨y, hy⟩) ∧
      (∫ y in A.Ω.carrier, Real.exp (ψ (projCarrier A.Ω y)) * νDensity A (clamp01 t) y = 1) := by
  let : CompactSpace A.Ω.carrier := isCompact_iff_compactSpace.mp A.Ω.isCompact
  let : Nonempty A.Ω.carrier := A.Ω.nonempty.to_subtype
  let f : ℕ → C(A.Ω.carrier, ℝ) := fun n ↦ (normSinkhornC A t)^[n] 0
  let f_ext : ℕ → Euclid d → ℝ := fun n y ↦ f n (projCarrier A.Ω y)
  have hf_ext_cont (n : ℕ) : Continuous (f_ext n) :=
    (f n).continuous.comp (continuous_induced_rng.mpr (continuous_projCarrier A.Ω))
  set ρ := sinkhornContractRate A.ref.C_OT
  have hρ0 : 0 ≤ ρ := sinkhornContractRate_nonneg A.ref.C_OT
  have hρ1 : ρ < 1 := sinkhornContractRate_lt_one A.ref.hC_OT_nonneg
  have hosc_ind (n : ℕ) :
      oscOn A.Ω.carrier (fun y ↦ f_ext (n + 1) y - f_ext n y) ≤
        ρ ^ n * oscOn A.Ω.carrier (fun y ↦ f_ext 1 y - f_ext 0 y) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hsucc (m : ℕ) : f (m + 1) = normSinkhornC A t (f m) := by
        simp only [f, Function.iterate_succ', Function.comp_apply]
      let c (m : ℕ) : ℝ :=
        Real.log (∫ z in A.Ω.carrier,
          Real.exp (sinkhornOp A t (f_ext m) z) * νDensity A (clamp01 t) z)
      have hnorm_eq (m : ℕ) {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
          f_ext (m + 1) y = sinkhornOp A t (f_ext m) y - c m := by
        have hp : projCarrier A.Ω y = ⟨y, hy⟩ := Subtype.ext (projCarrier_eq_self_aux A.Ω hy)
        dsimp only [f_ext, c]
        rw [hp, hsucc m, normSinkhornC_apply]
      have hcon : oscOn A.Ω.carrier (fun y ↦ f_ext (k + 2) y - f_ext (k + 1) y) =
          oscOn A.Ω.carrier (fun y ↦ sinkhornOp A t (f_ext (k + 1)) y -
            sinkhornOp A t (f_ext k) y) := by
        have heq_sub : ∀ y ∈ A.Ω.carrier, f_ext (k + 2) y - f_ext (k + 1) y =
            (sinkhornOp A t (f_ext (k + 1)) y - sinkhornOp A t (f_ext k) y) -
              (c (k + 1) - c k) := fun y hy ↦ by
          rw [hnorm_eq (k + 1) hy, hnorm_eq k hy]; ring
        rw [oscOn_congr A.Ω heq_sub]
        exact oscOn_sub_const A.Ω ((continuous_sinkhornOp A t
          (hf_ext_cont (k + 1)).continuousOn).sub
            (continuous_sinkhornOp A t (hf_ext_cont k).continuousOn)).continuousOn
          (c (k + 1) - c k)
      have hcon_rhs := oscOn_sinkhornOp_contraction A t (hf_ext_cont (k + 1)).continuousOn
        (hf_ext_cont k).continuousOn
      rw [hcon]
      calc oscOn A.Ω.carrier (fun y ↦ sinkhornOp A t (f_ext (k + 1)) y -
              sinkhornOp A t (f_ext k) y)
          ≤ ρ * oscOn A.Ω.carrier (fun y ↦ f_ext (k + 1) y - f_ext k y) := hcon_rhs
        _ ≤ ρ * (ρ ^ k * oscOn A.Ω.carrier (fun y ↦ f_ext 1 y - f_ext 0 y)) :=
            mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * oscOn A.Ω.carrier (fun y ↦ f_ext 1 y - f_ext 0 y) := by ring
  set C₀ := max (dist (f 1) (f 0)) (oscOn A.Ω.carrier (fun y ↦ f_ext 1 y - f_ext 0 y))
  have hdist_le (n : ℕ) : dist (f n) (f (n + 1)) ≤ C₀ * ρ ^ n := by
    rw [dist_comm]
    rcases n with _ | k
    · simp [C₀]
    · have hsucc (m : ℕ) : f (m + 1) = normSinkhornC A t (f m) := by
        simp only [f, Function.iterate_succ', Function.comp_apply]
      have hg1 : ∫ y in A.Ω.carrier,
          Real.exp (f_ext (k + 2) y) * νDensity A (clamp01 t) y = 1 := by
        dsimp only [f_ext]; rw [hsucc (k + 1)]; exact normSinkhornC_gauge A t (f (k + 1))
      have hg2 : ∫ y in A.Ω.carrier,
          Real.exp (f_ext (k + 1) y) * νDensity A (clamp01 t) y = 1 := by
        dsimp only [f_ext]; rw [hsucc k]; exact normSinkhornC_gauge A t (f k)
      have hν_cont : ContinuousOn (νDensity A (clamp01 t)) A.Ω.carrier :=
        (contDiff_one_νDensity A (clamp01_mem t)).continuous.continuousOn
      have hsup := supNormOn_sub_le_oscOn_of_gauge_eq_one A.Ω (δ := 0) hν_cont hν_cont
        (fun y _ ↦ νDensity_pos A _ y) (fun y _ ↦ νDensity_pos A _ y)
        (hf_ext_cont (k + 2)).continuousOn (hf_ext_cont (k + 1)).continuousOn
        (fun y _ ↦ by simp) hg1 hg2
      rw [zero_add] at hsup
      have hdist_sup : dist (f (k + 2)) (f (k + 1)) ≤
          supNormOn A.Ω.carrier (f_ext (k + 2) - f_ext (k + 1)) := by
        refine (ContinuousMap.dist_le (supNormOn_nonneg _ _)).mpr fun y ↦ ?_
        have hp : projCarrier A.Ω y.1 = y := Subtype.ext (projCarrier_eq_self_aux A.Ω y.2)
        have hnm := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
          ((hf_ext_cont (k + 2)).sub (hf_ext_cont (k + 1))).continuousOn y.2
        simpa [f_ext, hp, Real.dist_eq, Real.norm_eq_abs] using hnm
      calc dist (f (k + 2)) (f (k + 1))
          ≤ oscOn A.Ω.carrier (fun y ↦ f_ext (k + 2) y - f_ext (k + 1) y) := hdist_sup.trans hsup
        _ ≤ ρ ^ (k + 1) * oscOn A.Ω.carrier (fun y ↦ f_ext 1 y - f_ext 0 y) := hosc_ind (k + 1)
        _ ≤ C₀ * ρ ^ (k + 1) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0 _)
  have hcauchy : CauchySeq f := cauchySeq_of_le_geometric ρ C₀ hρ1 hdist_le
  obtain ⟨ψ, hψ_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hψ_step : Tendsto (fun n ↦ normSinkhornC A t (f n)) atTop (𝓝 (normSinkhornC A t ψ)) :=
    (continuous_normSinkhornC A t).continuousAt.tendsto.comp hψ_lim
  have hshift : Tendsto (fun n ↦ f (n + 1)) atTop (𝓝 ψ) := hψ_lim.comp (tendsto_add_atTop_nat 1)
  have hsucc (n : ℕ) : f (n + 1) = normSinkhornC A t (f n) := by
    simp only [f, Function.iterate_succ', Function.comp_apply]
  have hψ_step' : Tendsto (fun n ↦ f (n + 1)) atTop (𝓝 (normSinkhornC A t ψ)) := by
    simpa only [← hsucc] using hψ_step
  have hfp : normSinkhornC A t ψ = ψ := tendsto_nhds_unique hψ_step' hshift
  have hgauge : ∫ y in A.Ω.carrier, Real.exp (ψ (projCarrier A.Ω y)) *
      νDensity A (clamp01 t) y = 1 := by
    have h1 := normSinkhornC_gauge A t ψ
    rwa [hfp] at h1
  let ψ_ext : Euclid d → ℝ := fun z ↦ ψ (projCarrier A.Ω z)
  have hψ_ext_cont : Continuous ψ_ext :=
    ψ.continuous.comp (continuous_induced_rng.mpr (continuous_projCarrier A.Ω))
  let φ : Euclid d → ℝ := sinkhornStepA A t ψ_ext
  have hφ_cont : Continuous φ := continuous_sinkhornStepA A t hψ_ext_cont.continuousOn
  let raw : Euclid d → ℝ := sinkhornOp A t ψ_ext
  set c := Real.log (∫ z in A.Ω.carrier, Real.exp (raw z) * νDensity A (clamp01 t) z)
  have hraw_eq : ∀ (y : Euclid d) (hy : y ∈ A.Ω.carrier), raw y = ψ ⟨y, hy⟩ + c := fun y hy ↦ by
    have hv := congrArg (fun g : C(A.Ω.carrier, ℝ) ↦ g ⟨y, hy⟩) hfp
    rw [normSinkhornC_apply] at hv
    change raw y - c = ψ ⟨y, hy⟩ at hv
    linarith
  have hc_zero : c = 0 := by
    have hF_cont : ContinuousOn (fun p : Euclid d × Euclid d ↦
        A.ref.π0Density p * Real.exp (φ p.1 + ψ_ext p.2)) (A.Ω.carrier ×ˢ A.Ω.carrier) :=
      A.ref.continuousOn_π0.mul (Real.continuous_exp.comp_continuousOn
        ((hφ_cont.comp continuous_fst).add (hψ_ext_cont.comp continuous_snd)).continuousOn)
    have hF_int : Integrable (fun p : Euclid d × Euclid d ↦
        A.ref.π0Density p * Real.exp (φ p.1 + ψ_ext p.2)) (A.Ω.vol.prod A.Ω.vol) := by
      rw [← volume_restrict_prod_eq]
      exact hF_cont.integrableOn_compact (A.Ω.isCompact.prod A.Ω.isCompact)
    have hlhs : ∫ p in A.Ω.carrier ×ˢ A.Ω.carrier,
        A.ref.π0Density p * Real.exp (φ p.1 + ψ_ext p.2) = 1 := by
      rw [volume_restrict_prod_eq, integral_prod _ hF_int]
      have hinner : ∀ x ∈ A.Ω.carrier,
          ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x + ψ_ext y) =
            μDensity A (clamp01 t) x := fun x hx ↦ by
        have hI : 0 < ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ_ext y) :=
          integral_pos_of_continuousOn_pos A.Ω
            ((A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
              fun _ hy ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp hψ_ext_cont).continuousOn)
            fun y hy ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
        have hφ_eq : φ x = logμDensity A (clamp01 t) x -
            Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ_ext y)) := by
          dsimp only [φ]; rw [sinkhornStepA_def, projCarrier_eq_self_aux A.Ω hx]
          congr 2; exact setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by
            rw [projCarrier_eq_self_aux A.Ω hy]
        have hmul_eq : ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x + ψ_ext y) =
            Real.exp (φ x) * ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ_ext y) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun A.Ω.measurableSet fun y _ ↦ by rw [Real.exp_add]; ring
        rw [hmul_eq, hφ_eq, Real.exp_sub, Real.exp_log hI, ← μDensity_def]
        exact div_mul_cancel₀ _ hI.ne'
      change (∫ x in A.Ω.carrier, ∫ y in A.Ω.carrier,
        A.ref.π0Density (x, y) * Real.exp (φ x + ψ_ext y)) = 1
      rw [setIntegral_congr_fun A.Ω.measurableSet hinner]
      exact μDensity_mass_one A (clamp01_mem t)
    have hrhs : ∫ p in A.Ω.carrier ×ˢ A.Ω.carrier,
        A.ref.π0Density p * Real.exp (φ p.1 + ψ_ext p.2) = Real.exp (-c) := by
      rw [volume_restrict_prod_eq, integral_prod_symm _ hF_int]
      have hinner : ∀ y ∈ A.Ω.carrier,
          ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x + ψ_ext y) =
            Real.exp (-c) * νDensity A (clamp01 t) y := fun y hy ↦ by
        have hI : 0 < ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x) :=
          integral_pos_of_continuousOn_pos A.Ω
            ((A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
              fun _ hx ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp hφ_cont).continuousOn)
            fun x hx ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
        have hraw_y : raw y = logνDensity A (clamp01 t) y -
            Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x)) := by
          dsimp only [raw]; rw [sinkhornOp_def, sinkhornStepB_def, projCarrier_eq_self_aux A.Ω hy]
          congr 2; exact setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by
            rw [projCarrier_eq_self_aux A.Ω hx]
        have hp : projCarrier A.Ω y = ⟨y, hy⟩ := Subtype.ext (projCarrier_eq_self_aux A.Ω hy)
        have hψ_eq : ψ_ext y = raw y - c := by
          dsimp only [ψ_ext]; rw [hp]; linarith [hraw_eq y hy]
        have hmul_eq : ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x + ψ_ext y) =
            Real.exp (ψ_ext y) * ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun A.Ω.measurableSet fun x _ ↦ by rw [Real.exp_add]; ring
        rw [hmul_eq, hψ_eq, hraw_y,
          show logνDensity A (clamp01 t) y - Real.log (∫ x in A.Ω.carrier,
            A.ref.π0Density (x, y) * Real.exp (φ x)) - c =
            -c + (logνDensity A (clamp01 t) y - Real.log (∫ x in A.Ω.carrier,
              A.ref.π0Density (x, y) * Real.exp (φ x))) by ring,
          Real.exp_add, Real.exp_sub, Real.exp_log hI, ← νDensity_def, mul_assoc,
          div_mul_cancel₀ _ hI.ne']
      change (∫ y in A.Ω.carrier, ∫ x in A.Ω.carrier,
        A.ref.π0Density (x, y) * Real.exp (φ x + ψ_ext y)) = Real.exp (-c)
      rw [setIntegral_congr_fun A.Ω.measurableSet hinner, integral_const_mul,
        νDensity_mass_one A (clamp01_mem t), mul_one]
    have hexp : Real.exp (-c) = 1 := hrhs.symm.trans hlhs
    have hneg : -c = 0 := by simpa only [Real.log_exp, Real.log_one] using congrArg Real.log hexp
    linarith
  refine ⟨ψ, fun y hy ↦ ?_, hgauge⟩
  have h := hraw_eq y hy
  rw [hc_zero, add_zero] at h
  exact h

private def relPotPsiMap {d : ℕ} (A : TransferAssumptions d) (t : ℝ) : C(A.Ω.carrier, ℝ) :=
  Classical.choose (exists_sinkhorn_fixedPt A t)

private lemma relPotPsiMap_spec {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    (∀ (y : Euclid d) (hy : y ∈ A.Ω.carrier),
      sinkhornOp A t (fun z ↦ relPotPsiMap A t (projCarrier A.Ω z)) y =
        relPotPsiMap A t ⟨y, hy⟩) ∧
    (∫ y in A.Ω.carrier, Real.exp (relPotPsiMap A t (projCarrier A.Ω y)) *
      νDensity A (clamp01 t) y = 1) :=
  Classical.choose_spec (exists_sinkhorn_fixedPt A t)

/-- Relative dual potential `ψ_t(y)` solving the Sinkhorn equations with gauge `∫ exp(ψ_t) ν_t = 1`
(clamped in `t` to `[0, 1]` and projected spatially via `projCarrier A.Ω`). -/
def relPotPsi {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) : ℝ :=
  relPotPsiMap A (clamp01 t) (projCarrier A.Ω y)

/-- Relative dual potential `φ_t(x)` paired with `relPotPsi A t` solving the Sinkhorn equations
(clamped in `t` to `[0, 1]` and projected spatially via `projCarrier A.Ω`). -/
def relPotPhi {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (x : Euclid d) : ℝ :=
  sinkhornStepA A (clamp01 t) (relPotPsi A t) x

/-- Unfolding identity for `relPotPhi` in terms of `sinkhornStepA` and `relPotPsi`. -/
theorem relPotPhi_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (x : Euclid d) :
    relPotPhi A t x = sinkhornStepA A (clamp01 t) (relPotPsi A t) x := by rfl

/-- Spatial continuity of `relPotPsi A t` on `Euclid d`. -/
theorem continuous_relPotPsi {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    Continuous (relPotPsi A t) :=
  (relPotPsiMap A (clamp01 t)).continuous.comp
    (continuous_induced_rng.mpr (continuous_projCarrier A.Ω))

/-- Spatial continuity of `relPotPhi A t` on `Euclid d`. -/
theorem continuous_relPotPhi {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    Continuous (relPotPhi A t) :=
  continuous_sinkhornStepA A (clamp01 t) (continuous_relPotPsi A t).continuousOn

/-- Projection invariance of `relPotPsi A t`: `relPotPsi A t (projCarrier A.Ω y) = relPotPsi A t y`.
-/
theorem relPotPsi_projCarrier {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) :
    relPotPsi A t (projCarrier A.Ω y) = relPotPsi A t y := by
  dsimp only [relPotPsi]
  rw [Subtype.ext (projCarrier_eq_self_aux A.Ω (projCarrier A.Ω y).2)]

/-- Projection invariance of `relPotPhi A t`: `relPotPhi A t (projCarrier A.Ω x) = relPotPhi A t x`.
-/
theorem relPotPhi_projCarrier {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (x : Euclid d) :
    relPotPhi A t (projCarrier A.Ω x) = relPotPhi A t x := by
  rw [relPotPhi_def, relPotPhi_def]
  simp_rw [sinkhornStepA_def]
  rw [projCarrier_eq_self_aux A.Ω (projCarrier A.Ω x).2]

/-- Time-clamping identity `relPotPsi A t = relPotPsi A (clamp01 t)`. -/
theorem relPotPsi_clamp {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    relPotPsi A t = relPotPsi A (clamp01 t) := by
  ext y; dsimp only [relPotPsi, clamp01]
  have h : Set.projIcc (0 : ℝ) 1 zero_le_one (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) =
      Set.projIcc (0 : ℝ) 1 zero_le_one t :=
    Set.projIcc_of_mem zero_le_one (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
  rw [congrArg Subtype.val h]

/-- Time-clamping identity `relPotPhi A t = relPotPhi A (clamp01 t)`. -/
theorem relPotPhi_clamp {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    relPotPhi A t = relPotPhi A (clamp01 t) := by
  ext x; rw [relPotPhi_def, relPotPhi_def]
  have hc : clamp01 (clamp01 t) = clamp01 t := by
    dsimp only [clamp01]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.projIcc 0 1 zero_le_one t).2)
  rw [hc, ← relPotPsi_clamp A t]

/-- Fixed-point equation `relPotPsi A t y = sinkhornOp A (clamp01 t) (relPotPsi A t) y` on
`A.Ω.carrier`. -/
theorem relPotPsi_sinkhornOp_eq {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
    relPotPsi A t y = sinkhornOp A (clamp01 t) (relPotPsi A t) y := by
  have hp : projCarrier A.Ω y = ⟨y, hy⟩ := Subtype.ext (projCarrier_eq_self_aux A.Ω hy)
  have hfp := (relPotPsiMap_spec A (clamp01 t)).1 y hy
  have heq : (fun z ↦ relPotPsiMap A (clamp01 t) (projCarrier A.Ω z)) = relPotPsi A t := rfl
  dsimp only [relPotPsi]
  rw [hp, ← hfp, heq]

/-- **First Sinkhorn equation** (`\eqref{eq:phipsi_sinkhorn}`): for `t ∈ [0, 1]` and
`x ∈ Ω.carrier`, `φ_t(x) = log μ_t(x) - log ∫_Ω π'(x, y) exp(ψ_t(y)) dy`. -/
theorem relPotPhi_sinkhorn {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ A.Ω.carrier) :
    relPotPhi A t x = logμDensity A t x -
      Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y)) := by
  rw [relPotPhi_def, sinkhornStepA_def]
  simp_rw [clamp01_eq_self ht]
  rw [projCarrier_eq_self_aux A.Ω hx]
  have hcongr : ∫ y in A.Ω.carrier,
        A.ref.π0Density (x, y) * Real.exp (relPotPsi A t (projCarrier A.Ω y)) =
      ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) :=
    setIntegral_congr_fun A.Ω.measurableSet fun y _ ↦ by rw [relPotPsi_projCarrier]
  rw [hcongr]

/-- **Second Sinkhorn equation** (`\eqref{eq:phipsi_sinkhorn}`): for `t ∈ [0, 1]` and
`y ∈ Ω.carrier`, `ψ_t(y) = log ν_t(y) - log ∫_Ω π'(x, y) exp(φ_t(x)) dx`. -/
theorem relPotPsi_sinkhorn {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
    relPotPsi A t y = logνDensity A t y -
      Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A t x)) := by
  rw [relPotPsi_sinkhornOp_eq A t hy, sinkhornOp_def, sinkhornStepB_def]
  simp_rw [clamp01_eq_self ht]
  rw [projCarrier_eq_self_aux A.Ω hy]
  have hpt : ∀ x, sinkhornStepA A t (relPotPsi A t) (projCarrier A.Ω x) = relPotPhi A t x := by
    intro x
    rw [← relPotPhi_projCarrier A t x, relPotPhi_def, clamp01_eq_self ht]
  have hcongr : ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) *
        Real.exp (sinkhornStepA A t (relPotPsi A t) (projCarrier A.Ω x)) =
      ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A t x) :=
    setIntegral_congr_fun A.Ω.measurableSet fun x _ ↦ by rw [hpt x]
  rw [hcongr]

/-- **Gauge normalization** (`lem:phi_psi_regularity`): `∫_Ω exp(ψ_t(y)) ν_t(y) dy = 1` for all
`t ∈ [0, 1]`. -/
theorem relPotPsi_gauge {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in A.Ω.carrier, Real.exp (relPotPsi A t y) * νDensity A t y = 1 := by
  have hc : clamp01 (clamp01 t) = clamp01 t := by
    dsimp only [clamp01]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.projIcc 0 1 zero_le_one t).2)
  have h : ∫ y in A.Ω.carrier, Real.exp (relPotPsi A t y) * νDensity A (clamp01 t) y = 1 := by
    have h0 := (relPotPsiMap_spec A (clamp01 t)).2
    rw [hc] at h0
    exact h0
  rwa [clamp01_eq_self ht] at h

end Papers.arxiv_2605_11944
