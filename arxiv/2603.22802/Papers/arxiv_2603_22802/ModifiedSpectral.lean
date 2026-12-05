module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, "Equivalence of Finite- and
   Fixed-time Stability to Asymptotic Stability", arXiv:2603.22802,
   https://arxiv.org/abs/2603.22802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22802.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Modified Dynamical Systems, Symmetric Jacobian Spectral Bounds, and Potential Calculus

Section IV analytical foundations of Kunal Garg, *"Equivalence of Finite- and Fixed-time Stability
to Asymptotic Stability"* (`arXiv:2603.22802`), built on `Papers.arxiv_2603_22802.Defs` under
standard Lean axioms (including `witness_isUniformSecondEigOrthogonalKernel` and
`contDiff_lineIntegralPotential`).
-/

@[expose] public section

namespace Papers.arxiv_2603_22802

open scoped InnerProductSpace Matrix Topology
open Set Filter

/-! ### 1. Modified Norm-Normalized Dynamical Systems -/

theorem piecewiseNormField_of_one_lt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf0 : f 0 = 0)
    (α β c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hfx : 1 < ‖f x‖) :
    piecewiseNormField f α β c x = (c * (‖f x‖ ^ β)⁻¹) • f x :=
  piecewiseNormField_of_ne_of_one_lt f α β c
    (fun h ↦ by subst h; rw [hf0, norm_zero] at hfx; linarith) hfx

theorem piecewiseExponentP_mem_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < piecewiseExponentP α ∧ piecewiseExponentP α < 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith : 0 < 2 - α)).mpr (by linarith)⟩

theorem one_lt_piecewiseExponentQ {β : ℝ} (hβ : β < 0) : 1 < piecewiseExponentQ β :=
  (one_lt_div (by linarith : 0 < 2 - β)).mpr (by linarith)

theorem piecewiseMatchConst_pos {α β : ℝ} (hα1 : α < 1) (hβ : β < 0) :
    0 < piecewiseMatchConst α β :=
  Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

theorem piecewiseMatchConst_lt_one {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : β < 0) :
    piecewiseMatchConst α β < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg ((one_lt_div (by linarith)).mpr (by linarith))
    (div_neg_of_pos_of_neg zero_lt_one
      (by linarith [(piecewiseExponentP_mem_Ioo hα0 hα1).2, one_lt_piecewiseExponentQ hβ]))

theorem piecewiseMatchConst_match_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : β < 0) :
    (piecewiseMatchConst α β) ^ (2 - piecewiseExponentP α) * (2 - β) =
      (piecewiseMatchConst α β) ^ (2 - piecewiseExponentQ β) * (2 - α) := by
  set p := piecewiseExponentP α; set q := piecewiseExponentQ β; set b := (2 - β) / (2 - α)
  have hb : 0 < b := div_pos (by linarith) (by linarith)
  have hpq : p - q ≠ 0 := by
    linarith [(piecewiseExponentP_mem_Ioo hα0 hα1).2, one_lt_piecewiseExponentQ hβ]
  have hpow : (piecewiseMatchConst α β) ^ (q - p) = b⁻¹ := by
    rw [piecewiseMatchConst_def, ← Real.rpow_mul hb.le,
      show 1 / (p - q) * (q - p) = -1 by field_simp; ring, Real.rpow_neg_one]
  rw [show (2 - p : ℝ) = (2 - q) + (q - p) by ring,
    Real.rpow_add (piecewiseMatchConst_pos hα1 hβ), hpow]
  have hα_ne : 2 - α ≠ 0 := by linarith
  have hβ_ne : 2 - β ≠ 0 := by linarith
  dsimp [b]; field_simp

/-! ### 2. Continuity and Away-From-Origin Regularity -/

section
variable {n : ℕ}

private lemma norm_rpow_inv_smul (v : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r < 1) :
    ‖(‖v‖ ^ r)⁻¹ • v‖ = ‖v‖ ^ (1 - r) := by
  by_cases hv : v = 0
  · subst hv; simp [Real.zero_rpow (show 1 - r ≠ 0 by linarith)]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hnv r)),
      ← Real.rpow_neg hnv.le]
    nth_rw 2 [← Real.rpow_one ‖v‖]
    rw [← Real.rpow_add hnv, sub_eq_neg_add]

private lemma tendsto_norm_rpow_zero {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContinuousAt f x) (hfx : f x = 0)
    {r : ℝ} (hr : r < 1) : Tendsto (fun y ↦ ‖f y‖ ^ (1 - r)) (𝓝 x) (𝓝 0) := by
  have h : Tendsto (fun y ↦ ‖f y‖ ^ (1 - r)) (𝓝 x) (𝓝 (‖f x‖ ^ (1 - r))) :=
    hf.norm.rpow_const (Or.inr (by linarith))
  simpa [hfx, Real.zero_rpow (show 1 - r ≠ 0 by linarith)] using h

private lemma continuousAt_inv_norm_rpow {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContinuousAt f x) (hfx : f x ≠ 0) (r : ℝ) :
    ContinuousAt (fun y ↦ (‖f y‖ ^ r)⁻¹) x :=
  (hf.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hfx))).inv₀
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfx) r).ne'

/-- Global continuity of the two-power modified vector field `normPowerField f p q`. -/
theorem continuous_normPowerField {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p q : ℝ} (hf : Continuous f) (hf0 : f 0 = 0) (hp1 : p < 1) (hq : q < 0) :
    Continuous (normPowerField f p q) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hfx : f x = 0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero,
      show normPowerField f p q x = 0 by by_cases hx : x = 0 <;> simp [hx, hfx]]
    simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) (by
      simpa only [add_zero] using (tendsto_norm_rpow_zero hf.continuousAt hfx hp1).add
        (tendsto_norm_rpow_zero hf.continuousAt hfx (by linarith)))
    by_cases hy : y = 0
    · rw [hy, normPowerField_zero, norm_zero]; positivity
    · rw [normPowerField_of_ne f p q hy, add_smul,
        ← norm_rpow_inv_smul (f y) hp1, ← norm_rpow_inv_smul (f y) (by linarith)]
      exact norm_add_le _ _
  · refine (((continuousAt_inv_norm_rpow hf.continuousAt hfx p).add
      (continuousAt_inv_norm_rpow hf.continuousAt hfx q)).smul hf.continuousAt).congr ?_
    filter_upwards [eventually_ne_nhds (fun h ↦ hfx (h ▸ hf0) : x ≠ 0)] with y hy
    exact (normPowerField_of_ne f p q hy).symm

/-- Global continuity of the piecewise norm-normalized vector field `piecewiseNormField f α β c`. -/
theorem continuous_piecewiseNormField {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α β c : ℝ} (hf : Continuous f) (hf0 : f 0 = 0) (hα1 : α < 1) (hβ : β < 0) :
    Continuous (piecewiseNormField f α β c) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hfx : f x = 0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero,
      show piecewiseNormField f α β c x = 0 by by_cases hx : x = 0 <;> simp [hx, hfx]]
    simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) (by
      simpa only [add_zero, mul_zero] using Tendsto.const_mul |c|
        ((tendsto_norm_rpow_zero hf.continuousAt hfx hα1).add
          (tendsto_norm_rpow_zero hf.continuousAt hfx (by linarith))))
    by_cases hy : y = 0
    · rw [hy, piecewiseNormField_zero, norm_zero]; positivity
    · by_cases hfy : ‖f y‖ ≤ 1
      · rw [piecewiseNormField_of_ne_of_le_one f α β c hy hfy, mul_smul, norm_smul,
          Real.norm_eq_abs, norm_rpow_inv_smul (f y) hα1]
        gcongr; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [piecewiseNormField_of_ne_of_one_lt f α β c hy (lt_of_not_ge hfy), mul_smul,
          norm_smul, Real.norm_eq_abs, norm_rpow_inv_smul (f y) (by linarith)]
        gcongr; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
  · set g₁ := fun y ↦ (c * (‖f y‖ ^ α)⁻¹) • f y
    set g₂ := fun y ↦ (c * (‖f y‖ ^ β)⁻¹) • f y
    have h1 : ContinuousAt g₁ x := (continuousAt_const.mul
      (continuousAt_inv_norm_rpow hf.continuousAt hfx α)).smul hf.continuousAt
    have h2 : ContinuousAt g₂ x := (continuousAt_const.mul
      (continuousAt_inv_norm_rpow hf.continuousAt hfx β)).smul hf.continuousAt
    have h_if : ContinuousAt (fun y ↦ if ‖f y‖ ≤ 1 then g₁ y else g₂ y) x := by
      rcases lt_trichotomy ‖f x‖ 1 with hlt | heq | hgt
      · exact h1.congr <| mem_of_superset ((isOpen_lt hf.norm continuous_const).mem_nhds hlt)
          fun y hy ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hy.le h).symm
      · have h2' : Tendsto g₂ (𝓝 x) (𝓝 (g₁ x)) := by
          rw [show g₁ x = g₂ x by simp [g₁, g₂, heq]]; exact h2
        rw [ContinuousAt, ite_eq_left_iff.mpr (fun h ↦ absurd heq.le h), Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp h1 ε hε,
          Metric.tendsto_nhds.mp h2' ε hε] with y hy1 hy2
        split_ifs <;> assumption
      · exact h2.congr <| mem_of_superset ((isOpen_lt continuous_const hf.norm).mem_nhds hgt)
          fun y hy ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)).symm
    refine h_if.congr ?_
    filter_upwards [eventually_ne_nhds (fun h ↦ hfx (h ▸ hf0) : x ≠ 0)] with y hy
    split_ifs with hfy
    · exact (piecewiseNormField_of_ne_of_le_one f α β c hy hfy).symm
    · exact (piecewiseNormField_of_ne_of_one_lt f α β c hy (lt_of_not_ge hfy)).symm

private lemma contDiffAt_inv_norm_rpow_of_ne
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) {x : EuclideanSpace ℝ (Fin n)} (hfx : f x ≠ 0) (r : ℝ) :
    ContDiffAt ℝ 1 (fun y ↦ (‖f y‖ ^ r)⁻¹) x := by
  have hpos : 0 < inner ℝ (f x) (f x) := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hfx)
  refine ((Real.contDiffAt_rpow_const_of_ne (x := inner ℝ (f x) (f x)) (p := -r / 2)
    hpos.ne').comp x (hf.contDiffAt.inner (𝕜 := ℝ) hf.contDiffAt)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖f y‖ 2,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  congr 1; ring

/-- Away from the origin, `normPowerField f p q` is continuously differentiable when `f` is `C¹`
and nonvanishing on `{0}ᶜ`. -/
theorem differentiableAt_normPowerField_of_ne
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    (hfne : ∀ x ≠ 0, f x ≠ 0) (p q : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (normPowerField f p q) x := by
  have hc1 : ContDiffAt ℝ 1 (fun y ↦ ((‖f y‖ ^ p)⁻¹ + (‖f y‖ ^ q)⁻¹) • f y) x :=
    ((contDiffAt_inv_norm_rpow_of_ne hf (hfne x hx) p).add
      (contDiffAt_inv_norm_rpow_of_ne hf (hfne x hx) q)).smul hf.contDiffAt
  refine (hc1.differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact normPowerField_of_ne f p q hy

private lemma locallyLipschitzAt_scaled_branch
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) {x : EuclideanSpace ℝ (Fin n)} (hfx : f x ≠ 0) (c r : ℝ) :
    ∃ K : NNReal, ∃ t ∈ 𝓝 x, LipschitzOnWith K (fun y ↦ (c * (‖f y‖ ^ r)⁻¹) • f y) t := by
  obtain ⟨u, hu, hgu⟩ :=
    ((contDiffAt_const.mul (contDiffAt_inv_norm_rpow_of_ne hf hfx r)).smul
      hf.contDiffAt).contDiffOn le_rfl (by decide)
  obtain ⟨v, hvu, hv_open, hxv⟩ := mem_nhds_iff.mp hu
  obtain ⟨K, t, ht, hlip⟩ := convex_univ.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt
    (by rw [nhdsWithin_univ]
        exact mem_of_superset (hv_open.mem_nhds hxv) fun y hy ↦
          (((hgu.mono hvu).differentiableOn one_ne_zero y hy).differentiableAt
            (hv_open.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt)
    (((hgu.mono hvu).continuousOn_fderiv_of_isOpen hv_open le_rfl).continuousAt
      (hv_open.mem_nhds hxv)).continuousWithinAt
  exact ⟨K, t, by rwa [nhdsWithin_univ] at ht, hlip⟩

/-- Away from the origin, `normPowerField f p q` is locally Lipschitz when `f` is `C¹` and
nonvanishing on `{0}ᶜ`. -/
theorem locallyLipschitzOn_normPowerField_compl_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hfne : ∀ x ≠ 0, f x ≠ 0) (p q : ℝ) :
    LocallyLipschitzOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) (normPowerField f p q) := by
  intro x hx
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := locallyLipschitzAt_scaled_branch hf (hfne x hx) 1 p
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := locallyLipschitzAt_scaled_branch hf (hfne x hx) 1 q
  refine ⟨K₁ + K₂, {0}ᶜ ∩ (t₁ ∩ t₂),
    inter_mem_nhdsWithin _ (Filter.inter_mem ht₁ ht₂), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro y hy z hz
  rw [normPowerField_of_ne f p q hy.1, normPowerField_of_ne f p q hz.1, add_smul, add_smul]
  have h1 := hL₁.dist_le_mul y hy.2.1 z hz.2.1
  have h2 := hL₂.dist_le_mul y hy.2.2 z hz.2.2
  simp only [one_mul, NNReal.coe_add] at h1 h2 ⊢
  calc dist ((‖f y‖ ^ p)⁻¹ • f y + (‖f y‖ ^ q)⁻¹ • f y)
          ((‖f z‖ ^ p)⁻¹ • f z + (‖f z‖ ^ q)⁻¹ • f z)
      ≤ dist ((‖f y‖ ^ p)⁻¹ • f y) ((‖f z‖ ^ p)⁻¹ • f z) +
          dist ((‖f y‖ ^ q)⁻¹ • f y) ((‖f z‖ ^ q)⁻¹ • f z) := dist_add_add_le _ _ _ _
    _ ≤ (K₁ : ℝ) * dist y z + (K₂ : ℝ) * dist y z := add_le_add h1 h2
    _ = ((K₁ : ℝ) + (K₂ : ℝ)) * dist y z := by ring

/-- Away from the origin, `piecewiseNormField f α β c` is locally Lipschitz when `f` is `C¹`
and nonvanishing on `{0}ᶜ`. -/
theorem locallyLipschitzOn_piecewiseNormField_compl_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hfne : ∀ x ≠ 0, f x ≠ 0) (α β c : ℝ) :
    LocallyLipschitzOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) (piecewiseNormField f α β c) := by
  intro x hx
  set g₁ := fun y ↦ (c * (‖f y‖ ^ α)⁻¹) • f y
  set g₂ := fun y ↦ (c * (‖f y‖ ^ β)⁻¹) • f y
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := locallyLipschitzAt_scaled_branch hf (hfne x hx) c α
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := locallyLipschitzAt_scaled_branch hf (hfne x hx) c β
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem (isOpen_ne.mem_nhds hx) (Filter.inter_mem ht₁ ht₂))
  refine ⟨max K₁ K₂, {0}ᶜ ∩ Metric.ball x r,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr_pos), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro y hy z hz
  have hL₁_ball : LipschitzOnWith (max K₁ K₂) g₁ (Metric.ball x r) :=
    (hL₁.mono <| hr_sub.trans <| Set.inter_subset_right.trans Set.inter_subset_left).weaken
      (le_max_left K₁ K₂)
  have hL₂_ball : LipschitzOnWith (max K₁ K₂) g₂ (Metric.ball x r) :=
    (hL₂.mono <| hr_sub.trans <| Set.inter_subset_right.trans Set.inter_subset_right).weaken
      (le_max_right K₁ K₂)
  have hbridge : ∀ u ∈ Metric.ball x r, ∀ v ∈ Metric.ball x r, ‖f u‖ ≤ 1 → 1 < ‖f v‖ →
      dist (piecewiseNormField f α β c u) (piecewiseNormField f α β c v) ≤
        ↑(max K₁ K₂) * dist u v := by
    intro u huB v hvB hu1 hv1
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • u + t • v
    have hγ_cont : Continuous (fun t ↦ ‖f (γ t)‖) := hf.continuous.norm.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc zero_le_one hγ_cont.continuousOn
      ⟨by simpa [γ] using hu1, by simpa [γ] using hv1.le⟩
    have hwB : γ t₀ ∈ Metric.ball x r :=
      (convex_ball x r) huB hvB (sub_nonneg.mpr ht₀.2) ht₀.1 (sub_add_cancel 1 t₀)
    have hseg : dist u (γ t₀) + dist (γ t₀) v = dist u v := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show u - γ t₀ = t₀ • (u - v) by dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel,
        show γ t₀ - v = (1 - t₀) • (u - v) by
          dsimp [γ]; rw [sub_smul, sub_smul, one_smul, one_smul, smul_sub]; abel,
        norm_smul, norm_smul, Real.norm_of_nonneg ht₀.1,
        Real.norm_of_nonneg (sub_nonneg.mpr ht₀.2), ← add_mul, add_sub_cancel, one_mul]
    rw [piecewiseNormField_of_ne_of_le_one f α β c (hr_sub huB).1 hu1,
      piecewiseNormField_of_ne_of_one_lt f α β c (hr_sub hvB).1 hv1]
    calc dist (g₁ u) (g₂ v)
        ≤ dist (g₁ u) (g₁ (γ t₀)) + dist (g₂ (γ t₀)) (g₂ v) := by
          rw [show g₁ (γ t₀) = g₂ (γ t₀) by simp [g₁, g₂, ht₀_eq]]; exact dist_triangle _ _ _
      _ ≤ ↑(max K₁ K₂) * dist u v := by
          rw [← hseg, mul_add]
          exact add_le_add (hL₁_ball.dist_le_mul u huB (γ t₀) hwB)
            (hL₂_ball.dist_le_mul (γ t₀) hwB v hvB)
  by_cases hy1 : ‖f y‖ ≤ 1 <;> by_cases hz1 : ‖f z‖ ≤ 1
  · simpa only [piecewiseNormField_of_ne_of_le_one f α β c hy.1 hy1,
      piecewiseNormField_of_ne_of_le_one f α β c hz.1 hz1] using hL₁_ball.dist_le_mul y hy.2 z hz.2
  · exact hbridge y hy.2 z hz.2 hy1 (lt_of_not_ge hz1)
  · rw [dist_comm, dist_comm y z]; exact hbridge z hz.2 y hy.2 hz1 (lt_of_not_ge hy1)
  · simpa only [piecewiseNormField_of_ne_of_one_lt f α β c hy.1 (lt_of_not_ge hy1),
      piecewiseNormField_of_ne_of_one_lt f α β c hz.1 (lt_of_not_ge hz1)] using
      hL₂_ball.dist_le_mul y hy.2 z hz.2

/-- Away from `0`, `normPowerField f p q` is Lipschitz on an open ball around each `x ≠ 0`. -/
theorem exists_ball_lipschitzOnWith_normPowerField
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hfne : ∀ x ≠ 0, f x ≠ 0) (p q : ℝ) :
    ∀ x ≠ 0, ∃ r > 0, ∃ K : NNReal,
      LipschitzOnWith K (normPowerField f p q) (Metric.ball x r) := by
  intro x hx
  obtain ⟨K, t, ht, hlip⟩ := locallyLipschitzOn_normPowerField_compl_zero hf hfne p q hx
  rw [nhdsWithin_eq_nhds.mpr (isClosed_singleton.isOpen_compl.mem_nhds hx)] at ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨r, hr, K, hlip.mono hball⟩

/-- Away from `0`, `piecewiseNormField f α β c` is Lipschitz on an open ball around each `x ≠ 0`. -/
theorem exists_ball_lipschitzOnWith_piecewiseNormField
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hfne : ∀ x ≠ 0, f x ≠ 0) (α β c : ℝ) :
    ∀ x ≠ 0, ∃ r > 0, ∃ K : NNReal,
      LipschitzOnWith K (piecewiseNormField f α β c) (Metric.ball x r) := by
  intro x hx
  obtain ⟨K, t, ht, hlip⟩ := locallyLipschitzOn_piecewiseNormField_compl_zero hf hfne α β c hx
  rw [nhdsWithin_eq_nhds.mpr (isClosed_singleton.isOpen_compl.mem_nhds hx)] at ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨r, hr, K, hlip.mono hball⟩

end

/-! ### 3. Symmetric Jacobian Matrix `H(x)` and Spectral Quadratic Lower Bounds -/

section
variable {n : ℕ}

@[simp]
theorem toEuclideanLin_jacobianMatrix
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (jacobianMatrix f x) =
      (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_jacobianMatrix]

theorem toEuclideanLin_jacobianMatrix_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (jacobianMatrix f x) v = fderiv ℝ f x v := by
  rw [toEuclideanLin_jacobianMatrix]; rfl

theorem isHermitian_symNegJacobian
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (symNegJacobian f x).IsHermitian := by
  rw [symNegJacobian_def]
  simp [Matrix.IsHermitian, add_comm]

theorem isHermitian_halfSymNegJacobian
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (halfSymNegJacobian f x).IsHermitian := by
  rw [halfSymNegJacobian_def]
  simp [Matrix.IsHermitian, add_comm]

private lemma inner_toEuclideanLin_transpose_apply
    (A : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin Aᵀ v) = inner ℝ (Matrix.toEuclideanLin A u) v := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem inner_toEuclideanLin_symNegJacobian
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin (symNegJacobian f x) u) =
      -2 * inner ℝ u (fderiv ℝ f x u) := by
  rw [symNegJacobian_def]
  simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply,
    inner_neg_right, inner_add_right, inner_toEuclideanLin_transpose_apply,
    toEuclideanLin_jacobianMatrix_apply, real_inner_comm (fderiv ℝ f x u) u]
  ring

theorem inner_toEuclideanLin_halfSymNegJacobian
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin (halfSymNegJacobian f x) u) =
      -inner ℝ u (fderiv ℝ f x u) := by
  rw [halfSymNegJacobian_def]
  simp only [map_neg, map_smul, map_add, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.add_apply, inner_neg_right, real_inner_smul_right,
    inner_add_right, inner_toEuclideanLin_transpose_apply, toEuclideanLin_jacobianMatrix_apply,
    real_inner_comm (fderiv ℝ f x u) u]
  ring

/-- **Uniform spectral quadratic lower bound** (Theorems 4 and 5): if `f 0 = 0` and `H` satisfies
either spectral condition `(i)` (`IsUniformPosDefSpectral H lam₀`) or spectral condition `(ii)`
(`IsUniformSecondEigOrthogonalKernel H f lam₀`), then `lam₀ * ‖f x‖ ^ 2 ≤ ⟪f x, H(x) f x⟫_ℝ`
for all `x : EuclideanSpace ℝ (Fin n)`. -/
theorem inner_toEuclideanLin_ge_of_spectral
    {H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {lam₀ : ℝ} (hf0 : f 0 = 0)
    (hspec : IsUniformPosDefSpectral H lam₀ ∨ IsUniformSecondEigOrthogonalKernel H f lam₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    lam₀ * ‖f x‖ ^ 2 ≤ inner ℝ (f x) (Matrix.toEuclideanLin (H x) (f x)) := by
  by_cases hx : x = 0
  · subst hx; simp [hf0]
  rcases hspec with ⟨hn1, _, hpos⟩ | ⟨hn2, _, hHermAll, hpsdAll, ⟨m, hm1, hmult⟩, horth, heig2⟩
  · obtain ⟨hH, heig⟩ := hpos x hx
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact (mul_le_mul_of_nonneg_right heig (sq_nonneg _)).trans
      (hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (f x))
  · have hH : (H x).IsHermitian := hHermAll x
    have hpsd : (H x).PosSemidef := hpsdAll x hx
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    have hparseval : ∑ k : Fin (Fintype.card (Fin n)), ‖b.repr (f x) k‖ ^ 2 = ‖f x‖ ^ 2 := by
      simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right (f x)
    have hdiag : inner ℝ (f x) (Matrix.toEuclideanLin (H x) (f x)) =
        ∑ k : Fin (Fintype.card (Fin n)), hH.eigenvalues₀ k * ‖b.repr (f x) k‖ ^ 2 := by
      rw [real_inner_comm]
      simpa only [RCLike.re_to_real, Matrix.IsHermitian.eigenvalues₀] using
        hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace (f x)
    rw [hdiag, ← hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k.val ≤ Fintype.card (Fin n) - 2
    · exact mul_le_mul_of_nonneg_right
        ((heig2 x hH).trans (hH.eigenvalues₀_antitone (Fin.le_def.mpr hk))) (sq_nonneg _)
    · have hlast : k = ⟨Fintype.card (Fin n) - 1, by simp; omega⟩ := by
        ext; have := k.isLt; simp only [Fintype.card_fin] at this hk ⊢; omega
      obtain ⟨⟨j₀, hj₀⟩⟩ := Fintype.card_pos_iff.mp (by rw [hmult x hH]; omega :
        0 < Fintype.card {j : Fin (Fintype.card (Fin n)) // hH.eigenvalues₀ j = 0})
      have hjk : j₀ ≤ k := by
        rw [Fin.le_def, hlast]; have := j₀.isLt; simp only [Fintype.card_fin] at this ⊢; omega
      have heigk_zero : hH.eigenvalues₀ k = 0 := le_antisymm
        (by simpa [hj₀] using hH.eigenvalues₀_antitone hjk)
        (hpsd.eigenvalues₀_nonneg k)
      have hker : Matrix.toEuclideanLin (H x) (b k) = 0 := by
        rw [hT.apply_eigenvectorBasis finrank_euclideanSpace k, smul_eq_zero]
        exact Or.inl heigk_zero
      simp [show b.repr (f x) k = 0 by
        rw [b.repr_apply_apply, real_inner_comm]; exact horth x (b k) hker]

end

/-- Non-vacuity witness for spectral condition `(ii)` (`IsUniformSecondEigOrthogonalKernel`)
on `EuclideanSpace ℝ (Fin 2)` with `H(x) = diag(2, 0)`, `f(x) = (x₁, 0)`, and `λ₀ = 2`. -/
theorem witness_isUniformSecondEigOrthogonalKernel :
    let H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ !![(2 : ℝ), 0; 0, 0]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x 0, 0]
    IsUniformSecondEigOrthogonalKernel H f 2 := by
  dsimp only
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 0]
  have hHD : !![(2 : ℝ), 0; 0, 0] = D := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hHerm : D.IsHermitian := Matrix.isHermitian_diagonal ![(2 : ℝ), 0]
  set M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![Real.sqrt 2, 0]]
  have hPsd : D.PosSemidef :=
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [M, D, Matrix.mul_apply] :
      Mᵀ * M = D) ▸ Matrix.posSemidef_transpose_mul_self M
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have heig0 : hHerm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 := le_antisymm
    (Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ by fin_cases i <;> norm_num)
    (by have h := hHerm.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
        rw [show inner ℝ e₀ (Matrix.toEuclideanLin D e₀) = 2 by
          simp [D, e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply],
          show ‖e₀‖ = 1 by simp [e₀]] at h; linarith)
  have heig1 : hHerm.eigenvalues₀ ⟨1, by decide⟩ = 0 := le_antisymm
    (by have h := hHerm.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₁
        rw [show (⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
          Fin (Fintype.card (Fin 2))) = ⟨1, by decide⟩ from rfl,
          show inner ℝ e₁ (Matrix.toEuclideanLin D e₁) = 0 by
            simp [D, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply],
          show ‖e₁‖ = 1 by simp [e₁]] at h; linarith)
    (hPsd.eigenvalues₀_nonneg ⟨1, by decide⟩)
  have heig_eq : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian),
      A = D → hA.eigenvalues₀ = hHerm.eigenvalues₀ := by rintro A hA rfl; rfl
  refine ⟨le_rfl, by norm_num, fun _ ↦ hHD ▸ hHerm, fun _ _ ↦ hHD ▸ hPsd,
    ⟨1, le_rfl, fun _ hH ↦ Fintype.card_congr
      ⟨fun _ ↦ (), fun _ ↦ ⟨⟨1, by decide⟩, by rw [heig_eq hH hHD, heig1]⟩,
        fun ⟨k, hk⟩ ↦ by
          ext; fin_cases k
          · rw [heig_eq hH hHD, heig0] at hk; norm_num at hk
          · rfl,
        fun _ ↦ rfl⟩⟩,
    fun x v hv ↦ ?_, fun _ hH ↦ ?_⟩
  · have hv0 : v 0 = 0 := by
      have h0 := congr_fun (congr_arg WithLp.ofLp hv) 0
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct] at h0; linarith
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hv0]
  · rw [show (⟨Fintype.card (Fin 2) - 2, by simp⟩ : Fin (Fintype.card (Fin 2))) =
      ⟨0, Fintype.card_pos⟩ from rfl, heig_eq hH hHD, heig0]

/-! ### 4. Lie Derivative Identities and Gradient-Field Potential Calculus -/

section
variable {n : ℕ}

@[simp]
theorem smoothLieDeriv_fderiv
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothLieDeriv g V x = fderiv ℝ V x (g x) := by
  rw [smoothLieDeriv_def]; unfold gradient; exact InnerProductSpace.toDual_symm_apply

private lemma hasFDerivAt_smoothLieDeriv
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hV : HasFDerivAt V V' x) : smoothLieDeriv g V x = V' (g x) := by
  rw [smoothLieDeriv_fderiv, hV.fderiv]

private lemma hasGradientAt_smoothLieDeriv
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradV x : EuclideanSpace ℝ (Fin n)} (hV : HasGradientAt V gradV x) :
    smoothLieDeriv g V x = inner ℝ gradV (g x) := by
  rw [hasFDerivAt_smoothLieDeriv hV.hasFDerivAt, InnerProductSpace.toDual_apply_apply]

/-- Derivative of `V(x) = ‖f(x)‖ ^ 2` along a trajectory `x` of `ẋ = f(x)` (Theorem 4):
`d/dt ‖f(x(t))‖ ^ 2 = -⟪f(x(t)), (-(∇f(x(t)) + ∇f(x(t))ᵀ)) f(x(t))⟫_ℝ`. -/
theorem hasDerivAt_norm_sq_along_ode
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (hx : HasDerivAt x (f (x t)) t) (hf : DifferentiableAt ℝ f (x t)) :
    HasDerivAt (fun s ↦ ‖f (x s)‖ ^ 2)
      (-inner ℝ (f (x t)) (Matrix.toEuclideanLin (symNegJacobian f (x t)) (f (x t)))) t := by
  have hfx : HasDerivAt (fun s ↦ f (x s)) (fderiv ℝ f (x t) (f (x t))) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hx
  rw [show (fun s ↦ ‖f (x s)‖ ^ 2) = (fun s ↦ inner ℝ (f (x s)) (f (x s))) from
    funext fun s ↦ (real_inner_self_eq_norm_sq _).symm]
  convert hfx.inner (𝕜 := ℝ) hfx using 1
  rw [inner_toEuclideanLin_symNegJacobian, real_inner_comm (fderiv ℝ f (x t) (f (x t))) (f (x t))]
  ring

/-- By the Fundamental Theorem of Calculus along radial segments `s ↦ s • x`, if `f` is a
continuous gradient field then `lineIntegralPotential f` has gradient `-f(x)` everywhere. -/
theorem hasGradientAt_lineIntegralPotential
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : Continuous f) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (lineIntegralPotential f) (-f x) x := by
  obtain ⟨U, hU⟩ := hgrad
  suffices lineIntegralPotential f = fun y ↦ U y - U 0 from this ▸ (hU x).sub_const (U 0)
  ext y
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ U (t • y)) (inner ℝ (-f (s • y)) y) s := fun s _ ↦ by
    have hcomp := (hU (s • y)).hasFDerivAt.comp_hasDerivAt s
      (by simpa using (hasDerivAt_id s).smul_const y)
    change HasDerivAt (fun t : ℝ ↦ U (t • y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-f (s • y)) y) s at hcomp
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hf.neg.comp (continuous_id.smul continuous_const)).inner continuous_const
      |>.intervalIntegrable (a := 0) (b := 1))
  rw [show (1 : ℝ) • y = y from one_smul ℝ y, show (0 : ℝ) • y = 0 from zero_smul ℝ y] at hftc
  rw [lineIntegralPotential_def]
  simp_rw [inner_neg_left, intervalIntegral.integral_neg] at hftc
  linarith

/-- If `f` is a `C¹` negative gradient field, then `lineIntegralPotential f` is `C¹`. -/
theorem contDiff_lineIntegralPotential
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (lineIntegralPotential f) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦
    (hasGradientAt_lineIntegralPotential hgrad hf.continuous x).hasFDerivAt.differentiableAt, ?_⟩
  have : fderiv ℝ (lineIntegralPotential f) =
      fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-f x) := by
    ext x : 1
    exact (hasGradientAt_lineIntegralPotential hgrad hf.continuous x).hasFDerivAt.fderiv
  rw [this]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp hf.continuous.neg

private lemma smoothLieDeriv_lineIntegralPotential_branch
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : Continuous f) {x : EuclideanSpace ℝ (Fin n)}
    (hfx0 : f x ≠ 0) (c r : ℝ) (hgx : g x = (c * (‖f x‖ ^ r)⁻¹) • f x) :
    smoothLieDeriv g (lineIntegralPotential f) x = -c * ‖f x‖ ^ (2 - r) := by
  rw [hasGradientAt_smoothLieDeriv (hasGradientAt_lineIntegralPotential hgrad hf x),
    hgx, inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnfx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx0
  rw [show -(c * (‖f x‖ ^ r)⁻¹ * ‖f x‖ ^ 2) = -c * ((‖f x‖ ^ r)⁻¹ * ‖f x‖ ^ 2) by ring,
    ← Real.rpow_neg hnfx.le, ← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_add hnfx]
  congr 2; ring

/-- First Lie derivative of `V = lineIntegralPotential f` along `g = piecewiseNormField f α β c`
on `{x ≠ 0 | ‖f x‖ ≤ 1}`: `L_g V(x) = -c * ‖f x‖ ^ (2 - α)`. -/
theorem smoothLieDeriv_lineIntegralPotential_of_le_one
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : Continuous f) (α β c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hfx0 : f x ≠ 0) (hfx1 : ‖f x‖ ≤ 1) :
    smoothLieDeriv (piecewiseNormField f α β c) (lineIntegralPotential f) x =
      -c * ‖f x‖ ^ (2 - α) :=
  smoothLieDeriv_lineIntegralPotential_branch hgrad hf hfx0 c α
    (piecewiseNormField_of_ne_of_le_one f α β c hx hfx1)

/-- First Lie derivative of `V = lineIntegralPotential f` along `g = piecewiseNormField f α β c`
on `{x ≠ 0 | 1 < ‖f x‖}`: `L_g V(x) = -c * ‖f x‖ ^ (2 - β)`. -/
theorem smoothLieDeriv_lineIntegralPotential_of_one_lt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : Continuous f) (α β c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hfx1 : 1 < ‖f x‖) :
    smoothLieDeriv (piecewiseNormField f α β c) (lineIntegralPotential f) x =
      -c * ‖f x‖ ^ (2 - β) :=
  smoothLieDeriv_lineIntegralPotential_branch hgrad hf
    (fun h0 ↦ by rw [h0, norm_zero] at hfx1; linarith) c β
    (piecewiseNormField_of_ne_of_one_lt f α β c hx hfx1)

private lemma hasFDerivAt_neg_mul_norm_rpow
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) (c r : ℝ) :
    HasFDerivAt (fun y ↦ -c * ‖f y‖ ^ r)
      ((-c * r * ‖f x‖ ^ (r - 2)) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (f x)).comp (fderiv ℝ f x)) x := by
  have hu_pos : 0 < inner ℝ (f x) (f x) := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hfx)
  have hcomp := ((Real.hasDerivAt_rpow_const (p := r / 2) (Or.inl hu_pos.ne')).comp_hasFDerivAt x
    (hf.hasFDerivAt.inner (𝕜 := ℝ) hf.hasFDerivAt)).const_mul (-c)
  rw [show (fun y ↦ -c * ‖f y‖ ^ r) = (fun y ↦ -c * (inner ℝ (f y) (f y)) ^ (r / 2)) from
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖f y‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]; congr 2; ring]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    smul_eq_mul]
  rw [show (inner ℝ (f x) (f x)) ^ (r / 2 - 1) = ‖f x‖ ^ (r - 2) from by
    rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖f x‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring,
    real_inner_comm (fderiv ℝ f x v) (f x)]
  ring

private lemma smoothLieDeriv_branch_aux
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) {x : EuclideanSpace ℝ (Fin n)} (hfx0 : f x ≠ 0) (c r : ℝ)
    (hgx : g x = (c * (‖f x‖ ^ r)⁻¹) • f x) :
    smoothLieDeriv g (fun y ↦ -c * ‖f y‖ ^ (2 - r)) x =
      c ^ 2 * (2 - r) *
        inner ℝ (f x) (Matrix.toEuclideanLin (halfSymNegJacobian f x) (f x)) *
          ‖f x‖ ^ (-2 * r) := by
  have hd := hasFDerivAt_neg_mul_norm_rpow (hf.differentiable one_ne_zero x) hfx0 c (2 - r)
  rw [hasFDerivAt_smoothLieDeriv hd, hgx]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, map_smul]
  rw [inner_toEuclideanLin_halfSymNegJacobian]
  have hnfx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx0
  rw [show c * (‖f x‖ ^ r)⁻¹ *
        (-c * (2 - r) * ‖f x‖ ^ (2 - r - 2) * inner ℝ (f x) (fderiv ℝ f x (f x))) =
      c ^ 2 * (2 - r) * (-inner ℝ (f x) (fderiv ℝ f x (f x))) *
        (‖f x‖ ^ (2 - r - 2) * (‖f x‖ ^ r)⁻¹) by ring,
    ← Real.rpow_neg hnfx.le, ← Real.rpow_add hnfx]
  congr 2; ring

/-- Branch Lie derivative of `y ↦ -c * ‖f y‖ ^ (2 - α)` along `piecewiseNormField f α β c`
for `x ≠ 0` and `0 < ‖f x‖ ≤ 1` (including the switching boundary `‖f x‖ = 1`). -/
theorem smoothLieDeriv_branch_of_le_one
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (α β c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hfx0 : f x ≠ 0) (hfx1 : ‖f x‖ ≤ 1) :
    smoothLieDeriv (piecewiseNormField f α β c) (fun y ↦ -c * ‖f y‖ ^ (2 - α)) x =
      c ^ 2 * (2 - α) *
        inner ℝ (f x) (Matrix.toEuclideanLin (halfSymNegJacobian f x) (f x)) *
          ‖f x‖ ^ (-2 * α) :=
  smoothLieDeriv_branch_aux hf hfx0 c α (piecewiseNormField_of_ne_of_le_one f α β c hx hfx1)

private lemma smoothLieDeriv_second_aux
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : ContDiff ℝ 1 f) (α β c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (r : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hxU : x ∈ U)
    (hf0 : ∀ y ∈ U, f y ≠ 0)
    (hbranch : ∀ y ∈ U, piecewiseNormField f α β c y = (c * (‖f y‖ ^ r)⁻¹) • f y) :
    smoothLieDeriv (piecewiseNormField f α β c)
        (smoothLieDeriv (piecewiseNormField f α β c) (lineIntegralPotential f)) x =
      c ^ 2 * (2 - r) *
        inner ℝ (f x) (Matrix.toEuclideanLin (halfSymNegJacobian f x) (f x)) *
          ‖f x‖ ^ (-2 * r) := by
  have heq : smoothLieDeriv (piecewiseNormField f α β c) (lineIntegralPotential f) =ᶠ[𝓝 x]
      fun y ↦ -c * ‖f y‖ ^ (2 - r) :=
    mem_of_superset (hU.mem_nhds hxU) fun y hy ↦
      smoothLieDeriv_lineIntegralPotential_branch hgrad hf.continuous (hf0 y hy) c r (hbranch y hy)
  rw [smoothLieDeriv_fderiv, heq.fderiv_eq, ← smoothLieDeriv_fderiv]
  exact smoothLieDeriv_branch_aux hf (hf0 x hxU) c r (hbranch x hxU)

/-- Second Lie derivative of `V = lineIntegralPotential f` along `g = piecewiseNormField f α β c`
on `{x ≠ 0 | 0 < ‖f x‖ < 1}`:
`L_g(L_g V)(x) = c ^ 2 * (2 - α) * ⟪f x, H(x) f x⟫_ℝ * ‖f x‖ ^ (-2α)`. -/
theorem smoothLieDeriv_second_lineIntegralPotential_of_lt_one
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : ContDiff ℝ 1 f) (α β c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hfx0 : f x ≠ 0) (hfx1 : ‖f x‖ < 1) :
    smoothLieDeriv (piecewiseNormField f α β c)
        (smoothLieDeriv (piecewiseNormField f α β c) (lineIntegralPotential f)) x =
      c ^ 2 * (2 - α) *
        inner ℝ (f x) (Matrix.toEuclideanLin (halfSymNegJacobian f x) (f x)) *
          ‖f x‖ ^ (-2 * α) :=
  smoothLieDeriv_second_aux hgrad hf α β c α
    {y : EuclideanSpace ℝ (Fin n) | y ≠ 0 ∧ f y ≠ 0 ∧ ‖f y‖ < 1}
    (isOpen_ne.inter ((isOpen_ne.preimage hf.continuous).inter
      (isOpen_lt hf.continuous.norm continuous_const)))
    ⟨hx, hfx0, hfx1⟩ (fun _ hy ↦ hy.2.1)
    (fun _ hy ↦ piecewiseNormField_of_ne_of_le_one f α β c hy.1 hy.2.2.le)

/-- Second Lie derivative of `V = lineIntegralPotential f` along `g = piecewiseNormField f α β c`
on `{x ≠ 0 | 1 < ‖f x‖}`:
`L_g(L_g V)(x) = c ^ 2 * (2 - β) * ⟪f x, H(x) f x⟫_ℝ * ‖f x‖ ^ (-2β)`. -/
theorem smoothLieDeriv_second_lineIntegralPotential_of_one_lt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : ContDiff ℝ 1 f) (α β c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hfx1 : 1 < ‖f x‖) :
    smoothLieDeriv (piecewiseNormField f α β c)
        (smoothLieDeriv (piecewiseNormField f α β c) (lineIntegralPotential f)) x =
      c ^ 2 * (2 - β) *
        inner ℝ (f x) (Matrix.toEuclideanLin (halfSymNegJacobian f x) (f x)) *
          ‖f x‖ ^ (-2 * β) :=
  smoothLieDeriv_second_aux hgrad hf α β c β
    {y : EuclideanSpace ℝ (Fin n) | y ≠ 0 ∧ 1 < ‖f y‖}
    (isOpen_ne.inter (isOpen_lt continuous_const hf.continuous.norm))
    ⟨hx, hfx1⟩ (fun _ hy h0 ↦ by have h1 := hy.2; rw [h0, norm_zero] at h1; linarith)
    (fun _ hy ↦ piecewiseNormField_of_ne_of_one_lt f α β c hy.1 hy.2)

end

end Papers.arxiv_2603_22802
