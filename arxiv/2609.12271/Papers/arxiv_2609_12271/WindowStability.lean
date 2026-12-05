module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12271.Assumptions

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Papers.arxiv_2609_12271.LogDetGap
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Window Continuity, Boundary Energy, and Sequential Stability of QML Objectives

Modulus of continuity for empirical block second moments, vanishing energy in short and boundary
windows, ridge-regularized endpoint `log det` vanishing, prefix and suffix spectral floor
persistence, sequential stability of the empirical QML objective, and macroscopic endpoint block
stability under standard Lean axioms, following Subsection 4.1 of Hubeyb Gurdogan and Georg Menz,
*A Sharp Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation*
(`arXiv:2609.12271`).

## Main declarations

- `limsup_spectralNorm_empSecondMoment_left_sub_le`,
  `limsup_spectralNorm_empSecondMoment_right_sub_le`
- `windowEnergy`, `windowEnergy_def`, `windowEnergy_eq_div_card_mul_trace`, `boundaryEnergy`,
  `boundaryEnergy_def`, `limsup_windowEnergy_le`, `tendsto_boundaryEnergy_limsup_zero`,
  `tendsto_windowEnergy_of_tendsto`, `tendsto_boundaryEnergy_sequential`
- `psd_add_ridge_log_det_bounds`, `tendsto_mul_abs_log_det_left_zero`,
  `tendsto_one_sub_mul_abs_log_det_right_zero`
- `liminf_minEigenvalue_empSecondMoment_zero_ge`, `liminf_minEigenvalue_empSecondMoment_one_ge`,
  `tendsto_spectralNorm_empSecondMoment_right_moving`,
  `tendsto_spectralNorm_empSecondMoment_left_moving`,
  `tendsto_spectralNorm_empSecondMoment_zero_sub`,
  `tendsto_spectralNorm_empSecondMoment_one_sub`, `pos_toReal_floor_add_ridge`,
  `eventually_ridge_sandwich_zero_and_one`, `posDef_and_log_det_abs_le_of_eig_sandwich`,
  `spectralNorm_inv_segment_le_of_minEigenvalue`, `tendsto_log_det_add_ridge_sub_of_tendsto`,
  `tendsto_qmlObj_sub_of_tendsto`
- `tendsto_spectralNorm_empSecondMoment_theta_right_one`,
  `tendsto_spectralNorm_empSecondMoment_left_zero_theta`,
  `abs_log_det_empSecondMoment_add_ridge_le`,
  `tendsto_abs_log_det_empSecondMoment_theta_right_one`,
  `tendsto_abs_log_det_empSecondMoment_left_zero_theta`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`lem:modcont_cov`, `eq:modcont_left`, `eq:modcont_right`, `lem:boundary_energy`,
`eq:local_energy`, `eq:boundary_energy`, `eq:boundary_energy_sequential`, `lem:boundary_logdet`,
`lem:seq_continuity_J`, `lem:endpoint_large_block`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_12271

section WindowStabilitySection

variable {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)

/-! ### 1. Modulus of Continuity for Empirical Second Moments (`lem:modcont_cov`) -/

private lemma limsup_modcont_aux {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1) (ha₂ : 0 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {r : ℕ → ℝ} (hr_nonneg : ∀ᶠ n in Filter.atTop, 0 ≤ r n)
    (hr_tend : Filter.Tendsto r Filter.atTop (nhds r₀)) {D : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hD : ∀ᶠ n in Filter.atTop, Matrix.spectralNorm (D n) ≤ r n *
      (Matrix.spectralNorm (empSecondMoment y n a₁ b₁) +
        Matrix.spectralNorm (empSecondMoment y n a₂ b₂))) :
    Filter.limsup (fun n ↦ (Matrix.spectralNorm (D n) : EReal)) Filter.atTop ≤
      ((2 * r₀ : ℝ) : EReal) * (withinSeparation y θ + spectralCeiling y θ) := by
  have hpt : ∀ᶠ n in Filter.atTop, (Matrix.spectralNorm (D n) : EReal) ≤
      (r n : EReal) * ((Matrix.spectralNorm (empSecondMoment y n a₁ b₁) : EReal) +
        (Matrix.spectralNorm (empSecondMoment y n a₂ b₂) : EReal)) :=
    hD.mono fun _ hn ↦ by rwa [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have hmul := limsup_ereal_coe_mul_le hr_nonneg hr₀ hr_tend (Filter.Eventually.of_forall fun n ↦
    add_nonneg (EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg (empSecondMoment y n a₁ b₁)))
      (EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg (empSecondMoment y n a₂ b₂))))
  have hsum : Filter.limsup (fun n ↦
        (Matrix.spectralNorm (empSecondMoment y n a₁ b₁) : EReal) +
          (Matrix.spectralNorm (empSecondMoment y n a₂ b₂) : EReal)) Filter.atTop ≤
      ((2 : ℝ) : EReal) * (withinSeparation y θ + spectralCeiling y θ) := by
    have ha := limsup_ereal_add_le_of_nonneg
      (fun n ↦ EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg (empSecondMoment y n a₁ b₁)))
      (fun n ↦ EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg (empSecondMoment y n a₂ b₂)))
    refine ha.trans ((add_le_add (limsup_spectralNorm_empSecondMoment_le y hθ ha₁ h₁ hb₁)
      (limsup_spectralNorm_empSecondMoment_le y hθ ha₂ h₂ hb₂)).trans_eq ?_)
    rw [show ((2 : ℝ) : EReal) = (1 : EReal) + (1 : EReal) by norm_cast,
      EReal.right_distrib_of_nonneg zero_le_one zero_le_one, one_mul]
  refine ((Filter.limsup_le_limsup hpt).trans hmul).trans ?_
  calc (r₀ : EReal) * Filter.limsup (fun n ↦
          (Matrix.spectralNorm (empSecondMoment y n a₁ b₁) : EReal) +
            (Matrix.spectralNorm (empSecondMoment y n a₂ b₂) : EReal)) Filter.atTop
      ≤ (r₀ : EReal) * (((2 : ℝ) : EReal) * (withinSeparation y θ + spectralCeiling y θ)) :=
        mul_le_mul_of_nonneg_left hsum (EReal.coe_nonneg.mpr hr₀.le)
    _ = ((2 * r₀ : ℝ) : EReal) * (withinSeparation y θ + spectralCeiling y θ) := by
        rw [← mul_assoc, ← EReal.coe_mul, mul_comm r₀ 2]

private lemma tendsto_macroBlock_ratio {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (h₁ : a₁ ≤ b₁)
    (hb₁ : b₁ ≤ 1) (ha₂ : 0 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((macroBlock n a₁ b₁).card : ℝ) / (macroBlock n a₂ b₂).card)
      Filter.atTop (nhds ((b₁ - a₁) / (b₂ - a₂))) := by
  have hdiv : ∀ᶠ n : ℕ in Filter.atTop,
      ((macroBlock n a₁ b₁).card : ℝ) / (macroBlock n a₂ b₂).card =
        (((macroBlock n a₁ b₁).card : ℝ) / n) / (((macroBlock n a₂ b₂).card : ℝ) / n) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hnp]⟩
  exact ((tendsto_card_macroBlock_div ha₁ h₁ hb₁).div
    (tendsto_card_macroBlock_div ha₂ h₂.le hb₂) (sub_pos.mpr h₂).ne').congr'
    (Filter.EventuallyEq.symm hdiv)

/-- Left prefix modulus of continuity for empirical second moments on `(0, ν₁)` and `(0, ν₂)`. -/
theorem limsup_spectralNorm_empSecondMoment_left_sub_le {θ ν₁ ν₂ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (h0 : 0 < ν₁) (h12 : ν₁ < ν₂) (h2 : ν₂ < 1) :
    Filter.limsup (fun n ↦
        (Matrix.spectralNorm (empSecondMoment y n 0 ν₂ - empSecondMoment y n 0 ν₁) : EReal))
      Filter.atTop ≤
      ((2 / ν₂ * |ν₂ - ν₁| : ℝ) : EReal) * (withinSeparation y θ + spectralCeiling y θ) := by
  have hD : ∀ᶠ n in Filter.atTop,
      Matrix.spectralNorm (empSecondMoment y n 0 ν₂ - empSecondMoment y n 0 ν₁) ≤
        (((macroBlock n ν₁ ν₂).card : ℝ) / (macroBlock n 0 ν₂).card) *
          (Matrix.spectralNorm (empSecondMoment y n ν₁ ν₂) +
            Matrix.spectralNorm (empSecondMoment y n 0 ν₁)) := by
    filter_upwards [macroBlock_nonempty_eventually le_rfl h0 (h12.trans h2).le,
      macroBlock_nonempty_eventually h0.le h12 h2.le] with n hn1 hn2
    have hle := spectralNorm_sampleSecondMoment_union_sub_left (y n)
      (macroBlock_disjoint n le_rfl) hn1 hn2
    rw [sampleSecondMoment_finset_congr (y n) (macroBlock_union n h0.le h12.le),
      macroBlock_union n h0.le h12.le] at hle
    simpa only [empSecondMoment_def] using hle
  have hm := limsup_modcont_aux y hθ h0.le h12 h2.le le_rfl h0 (h12.trans h2).le
    (div_pos (sub_pos.mpr h12) (h0.trans h12))
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by simpa only [sub_zero] using
      tendsto_macroBlock_ratio h0.le h12.le h2.le le_rfl (h0.trans h12) h2.le) hD
  refine hm.trans_eq ?_
  rw [abs_of_pos (sub_pos.mpr h12), show 2 * ((ν₂ - ν₁) / ν₂) = 2 / ν₂ * (ν₂ - ν₁) by ring]

/-- Right suffix modulus of continuity for empirical second moments on `(ν₁, 1)` and `(ν₂, 1)`. -/
theorem limsup_spectralNorm_empSecondMoment_right_sub_le {θ ν₁ ν₂ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (h0 : 0 < ν₁) (h12 : ν₁ < ν₂) (h2 : ν₂ < 1) :
    Filter.limsup (fun n ↦
        (Matrix.spectralNorm (empSecondMoment y n ν₂ 1 - empSecondMoment y n ν₁ 1) : EReal))
      Filter.atTop ≤
      ((2 / (1 - ν₁) * |ν₂ - ν₁| : ℝ) : EReal) *
        (withinSeparation y θ + spectralCeiling y θ) := by
  have hD : ∀ᶠ n in Filter.atTop,
      Matrix.spectralNorm (empSecondMoment y n ν₂ 1 - empSecondMoment y n ν₁ 1) ≤
        (((macroBlock n ν₁ ν₂).card : ℝ) / (macroBlock n ν₁ 1).card) *
          (Matrix.spectralNorm (empSecondMoment y n ν₁ ν₂) +
            Matrix.spectralNorm (empSecondMoment y n ν₂ 1)) := by
    filter_upwards [macroBlock_nonempty_eventually h0.le h12 h2.le,
      macroBlock_nonempty_eventually (h0.trans h12).le h2 le_rfl] with n hn1 hn2
    have hu : macroBlock n ν₂ 1 ∪ macroBlock n ν₁ ν₂ = macroBlock n ν₁ 1 := by
      rw [Finset.union_comm, macroBlock_union n h12.le h2.le]
    have hle := spectralNorm_sampleSecondMoment_union_sub_left (y n)
      (macroBlock_disjoint n le_rfl).symm hn2 hn1
    rw [sampleSecondMoment_finset_congr (y n) hu, hu] at hle
    rw [Matrix.spectralNorm_sub_rev]
    simpa only [empSecondMoment_def] using hle
  have hm := limsup_modcont_aux y hθ h0.le h12 h2.le (h0.trans h12).le h2 le_rfl
    (div_pos (sub_pos.mpr h12) (sub_pos.mpr (h12.trans h2)))
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (tendsto_macroBlock_ratio h0.le h12.le h2.le h0.le (h12.trans h2) le_rfl) hD
  refine hm.trans_eq ?_
  rw [abs_of_pos (sub_pos.mpr h12),
    show 2 * ((ν₂ - ν₁) / (1 - ν₁)) = 2 / (1 - ν₁) * (ν₂ - ν₁) by ring]

/-! ### 2. Vanishing Energy in Short Windows (`lem:boundary_energy`) -/

/-- Normalized Euclidean energy `(n : ℝ)⁻¹ * ∑ t ∈ macroBlock n a b, ‖y n t‖²` on `(a, b)`. -/
def windowEnergy (n : ℕ) (a b : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ macroBlock n a b, ‖WithLp.toLp 2 (y n t)‖ ^ 2

theorem windowEnergy_def (n : ℕ) (a b : ℝ) : windowEnergy y n a b =
    (n : ℝ)⁻¹ * ∑ t ∈ macroBlock n a b, ‖WithLp.toLp 2 (y n t)‖ ^ 2 := by rfl

/-- Normalized two-sided boundary energy on the first `k` and last `l` sample indices. -/
def boundaryEnergy (n k l : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ((∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < k),
      ‖WithLp.toLp 2 (y n t)‖ ^ 2) +
    (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ n - l ≤ (t : ℕ)),
      ‖WithLp.toLp 2 (y n t)‖ ^ 2))

theorem boundaryEnergy_def (n k l : ℕ) : boundaryEnergy y n k l =
    (n : ℝ)⁻¹ * ((∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < k),
        ‖WithLp.toLp 2 (y n t)‖ ^ 2) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ n - l ≤ (t : ℕ)),
        ‖WithLp.toLp 2 (y n t)‖ ^ 2)) := by rfl

private lemma sum_norm_sq_macroBlock_eq (n : ℕ) (a b : ℝ) :
    ∑ t ∈ macroBlock n a b, ‖WithLp.toLp 2 (y n t)‖ ^ 2 =
      ((macroBlock n a b).card : ℝ) * (empSecondMoment y n a b).trace := by
  have htr : (empSecondMoment y n a b).trace = ((macroBlock n a b).card : ℝ)⁻¹ *
      ∑ t ∈ macroBlock n a b, ‖WithLp.toLp 2 (y n t)‖ ^ 2 := by
    rw [empSecondMoment_eq_inv_card_smul_sum, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.trace_vecMulVec, EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rcases (macroBlock n a b).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · rw [htr, mul_inv_cancel_left₀ (by exact_mod_cast hne.card_pos.ne')]

/-- Identity relating `windowEnergy y n a b` to the relative block size times `trace Σ̂_{a:b}`. -/
theorem windowEnergy_eq_div_card_mul_trace (n : ℕ) (a b : ℝ) :
    windowEnergy y n a b =
      (((macroBlock n a b).card : ℝ) / (n : ℝ)) * (empSecondMoment y n a b).trace := by
  rw [windowEnergy_def, sum_norm_sq_macroBlock_eq, div_eq_inv_mul, mul_assoc]

private lemma windowEnergy_nonneg (n : ℕ) (a b : ℝ) : 0 ≤ windowEnergy y n a b :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma windowEnergy_eventually_le {θ ν_bar ρ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hν : ν_bar ∈ Set.Icc 0 1) (hρ : ρ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ)
    (hW : withinSeparation y θ < ⊤) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in Filter.atTop,
      windowEnergy y n (max (ν_bar - ρ) 0) (min (ν_bar + ρ) 1) ≤
        2 * ρ * (q : ℝ) * ((spectralCeiling y θ).toReal + (withinSeparation y θ).toReal) + δ := by
  have hMc : spectralCeiling y θ < ⊤ := (hasBoundedSecondMoment_def y θ).mp hM
  set a := max (ν_bar - ρ) 0; set b := min (ν_bar + ρ) 1
  have ha : 0 ≤ a := le_max_right _ _; have hb : b ≤ 1 := min_le_right _ _
  have hab : a < b := lt_min (max_lt (by linarith [hρ.1]) (by linarith [hν.1, hρ.1]))
    (max_lt (by linarith [hν.2, hρ.1]) zero_lt_one)
  have hba : b - a ≤ 2 * ρ := by linarith [le_max_left (ν_bar - ρ) 0, min_le_left (ν_bar + ρ) 1]
  set S := (spectralCeiling y θ).toReal + (withinSeparation y θ).toReal
  have hS : 0 ≤ S := add_nonneg (EReal.toReal_nonneg (spectralCeiling_nonneg y hθ))
    (EReal.toReal_nonneg (withinSeparation_nonneg y hθ))
  have hop_real : Filter.limsup (fun n ↦ (Matrix.spectralNorm (empSecondMoment y n a b) : EReal))
      Filter.atTop ≤ (S : EReal) :=
    (limsup_spectralNorm_empSecondMoment_le y hθ ha hab hb).trans_eq (by
      rw [ereal_eq_toReal_of_nonneg_lt_top (withinSeparation_nonneg y hθ) hW,
        ereal_eq_toReal_of_nonneg_lt_top (spectralCeiling_nonneg y hθ) hMc, ← EReal.coe_add,
        add_comm])
  rcases eq_or_ne q 0 with rfl | hq
  · exact Filter.Eventually.of_forall fun n ↦ by
      simp [windowEnergy_def, EuclideanSpace.norm_sq_eq, hδ.le]
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hρ0 : 0 ≤ ρ := hρ.1.le
    have hden_pos : 0 < 2 * ρ * q + q * S + q + 1 :=
      add_pos_of_nonneg_of_pos (by positivity) one_pos
    set η := min 1 (δ / (2 * ρ * q + q * S + q + 1))
    have hη_pos : 0 < η := lt_min one_pos (div_pos hδ hden_pos)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hηd : η * (2 * ρ * q + q * S + q + 1) ≤ δ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le).trans_eq
        (div_mul_cancel₀ δ hden_pos.ne')
    have hev_op : ∀ᶠ n : ℕ in Filter.atTop,
        Matrix.spectralNorm (empSecondMoment y n a b) < S + η :=
      (Filter.eventually_lt_of_limsup_lt (hop_real.trans_lt
        (EReal.coe_lt_coe_iff.mpr (by linarith)))).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
    have hev_card := (tendsto_card_macroBlock_div ha hab.le hb).eventually
      (gt_mem_nhds (by linarith : b - a < (b - a) + η))
    filter_upwards [hev_op, hev_card] with n hn_op hn_card
    have htr_le : (empSecondMoment y n a b).trace ≤
        (q : ℝ) * Matrix.spectralNorm (empSecondMoment y n a b) := by
      open scoped Matrix.Norms.L2Operator in
      have h := Matrix.norm_trace_le_card_mul_l2_opNorm (empSecondMoment y n a b)
      rw [Fintype.card_fin, Real.norm_eq_abs, ← Matrix.spectralNorm_eq_l2OpNorm] at h
      exact (le_abs_self _).trans h
    rw [windowEnergy_eq_div_card_mul_trace]
    calc (((macroBlock n a b).card : ℝ) / (n : ℝ)) * (empSecondMoment y n a b).trace
        ≤ (2 * ρ + η) * ((q : ℝ) * (S + η)) :=
          mul_le_mul (by linarith) (htr_le.trans (mul_le_mul_of_nonneg_left hn_op.le hq_pos.le))
            (posSemidef_empSecondMoment y n a b).trace_nonneg (by positivity)
      _ ≤ 2 * ρ * q * S + δ := by nlinarith

/-- Asymptotic upper bound on normalized signal energy in radius-`ρ` windows around `ν_bar`. -/
theorem limsup_windowEnergy_le {θ ν_bar ρ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hν : ν_bar ∈ Set.Icc 0 1) (hρ : ρ ∈ Set.Ioo 0 1) :
    Filter.limsup (fun n : ℕ ↦
        (windowEnergy y n (max (ν_bar - ρ) 0) (min (ν_bar + ρ) 1) : EReal)) Filter.atTop ≤
      ((2 * ρ * (q : ℝ) *
        ((spectralCeiling y θ).toReal + (withinSeparation y θ).toReal) : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hz
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [windowEnergy_eventually_le y hθ hν hρ hM hW (sub_pos.mpr hz)] with n hn
  exact EReal.coe_le_coe_iff.mpr (hn.trans_eq (by ring))

private lemma filter_ge_sub_floor_subset_macroBlock (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Finset.univ.filter (fun t : Fin n ↦ n - Nat.floor (ρ * (n : ℝ)) ≤ (t : ℕ)) ⊆
      macroBlock n (1 - ρ) 1 := by
  intro t ht; rw [Finset.mem_filter] at ht; rw [mem_macroBlock_iff, one_mul, Nat.floor_natCast]
  refine ⟨le_trans (Nat.floor_le_of_le ?_) ht.2, t.2⟩
  have hfl := Nat.floor_le (mul_nonneg hρ0 (Nat.cast_nonneg n))
  have hfl_n : Nat.floor (ρ * (n : ℝ)) ≤ n := (Nat.floor_mono (by
    simpa only [one_mul] using mul_le_of_le_one_left (Nat.cast_nonneg n) hρ1)).trans_eq
    (Nat.floor_natCast n)
  rw [Nat.cast_sub hfl_n]; linarith

/-- Two-sided `⌊ρ n⌋` boundary energy vanishes in the `limsup` sense as `ρ ↓ 0`. -/
theorem tendsto_boundaryEnergy_limsup_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤) :
    Filter.Tendsto (fun ρ : ℝ ↦ Filter.limsup (fun n : ℕ ↦
        (boundaryEnergy y n (Nat.floor (ρ * (n : ℝ))) (Nat.floor (ρ * (n : ℝ))) : EReal))
      Filter.atTop) (𝓝[>] 0) (nhds (0 : EReal)) := by
  set S := (spectralCeiling y θ).toReal + (withinSeparation y θ).toReal
  have hC : Filter.Tendsto (fun ρ : ℝ ↦ ((4 * (q : ℝ) * S * ρ : ℝ) : EReal))
      (𝓝[>] 0) (nhds (0 : EReal)) := by
    have h0 : Filter.Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (nhds 0) := nhdsWithin_le_nhds
    simpa using EReal.tendsto_coe.mpr ((tendsto_const_nhds (x := 4 * (q : ℝ) * S)).mul h0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ _
    exact (liminf_coe_nonneg fun n ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans Filter.liminf_le_limsup
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
    refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hz
    have hδ : 0 < (z - 4 * (q : ℝ) * S * ρ) / 2 := half_pos (sub_pos.mpr hz)
    have hL := windowEnergy_eventually_le y hθ ⟨le_rfl, zero_le_one⟩ hρ hM hW hδ
    have hR := windowEnergy_eventually_le y hθ ⟨zero_le_one, le_rfl⟩ hρ hM hW hδ
    rw [show max (0 - ρ) 0 = 0 from max_eq_right (by linarith [hρ.1]),
      show min (0 + ρ) 1 = ρ by rw [zero_add]; exact min_eq_left hρ.2.le] at hL
    rw [show max (1 - ρ) 0 = 1 - ρ from max_eq_left (by linarith [hρ.2]),
      show min (1 + ρ) 1 = 1 from min_eq_right (by linarith [hρ.1])] at hR
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hL, hR] with n hnL hnR
    rw [EReal.coe_le_coe_iff, boundaryEnergy_def, mul_add]
    have hs1 : Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < Nat.floor (ρ * (n : ℝ))) =
        macroBlock n 0 ρ := by ext t; simp
    have hs2 := Finset.sum_le_sum_of_subset_of_nonneg
      (filter_ge_sub_floor_subset_macroBlock n hρ.1.le hρ.2.le) (fun t _ _ ↦
        sq_nonneg ‖WithLp.toLp 2 (y n t)‖)
    have h1 : (n : ℝ)⁻¹ * ∑ t ∈ Finset.univ.filter
        (fun t : Fin n ↦ (t : ℕ) < Nat.floor (ρ * (n : ℝ))), ‖WithLp.toLp 2 (y n t)‖ ^ 2 ≤
        2 * ρ * (q : ℝ) * S + (z - 4 * (q : ℝ) * S * ρ) / 2 := by
      simpa only [hs1, windowEnergy_def] using hnL
    have h2 := (mul_le_mul_of_nonneg_left hs2 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hnR
    rw [windowEnergy_def] at hnR; linarith

/-- Sequential vanishing of `windowEnergy` along shrinking windows `a n, b n → ν_bar ∈ [0, 1]`. -/
theorem tendsto_windowEnergy_of_tendsto {θ ν_bar : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hν : ν_bar ∈ Set.Icc 0 1) {a b : ℕ → ℝ}
    (ha0 : ∀ᶠ n in Filter.atTop, 0 ≤ a n) (hb1 : ∀ᶠ n in Filter.atTop, b n ≤ 1)
    (ha : Filter.Tendsto a Filter.atTop (nhds ν_bar))
    (hb : Filter.Tendsto b Filter.atTop (nhds ν_bar)) :
    Filter.Tendsto (fun n ↦ windowEnergy y n (a n) (b n)) Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  set S := (spectralCeiling y θ).toReal + (withinSeparation y θ).toReal
  have hS : 0 ≤ S := add_nonneg (EReal.toReal_nonneg (spectralCeiling_nonneg y hθ))
    (EReal.toReal_nonneg (withinSeparation_nonneg y hθ))
  have hden : 0 < 8 * (q : ℝ) * S + 1 := add_pos_of_nonneg_of_pos (by positivity) one_pos
  set ρ := min (1 / 2 : ℝ) (ε / (8 * (q : ℝ) * S + 1))
  have hρ : ρ ∈ Set.Ioo 0 1 := ⟨lt_min (by norm_num) (div_pos hε hden),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have h2ρ : 2 * ρ * (q : ℝ) * S < ε / 2 := by
    have h1 : 2 * ρ * (q : ℝ) * S ≤ 2 * (ε / (8 * (q : ℝ) * S + 1)) * (q : ℝ) * S := by
      gcongr; exact min_le_right _ _
    have h2 : 2 * (q : ℝ) * S / (8 * (q : ℝ) * S + 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden two_pos]; nlinarith [mul_nonneg (Nat.cast_nonneg q) hS]
    nlinarith [show 2 * (ε / (8 * (q : ℝ) * S + 1)) * (q : ℝ) * S =
      ε * (2 * (q : ℝ) * S / (8 * (q : ℝ) * S + 1)) by ring]
  have hev := windowEnergy_eventually_le y hθ hν hρ hM hW (half_pos hε)
  obtain ⟨M, hM_ev⟩ := Filter.eventually_atTop.mp (by
    filter_upwards [ha0, hb1, ha.eventually (lt_mem_nhds (by linarith [hρ.1] : ν_bar - ρ < ν_bar)),
      hb.eventually (gt_mem_nhds (by linarith [hρ.1] : ν_bar < ν_bar + ρ)), hev] with
      n han0 hbn1 han hbn hwin
    have hsub : macroBlock n (a n) (b n) ⊆ macroBlock n (max (ν_bar - ρ) 0) (min (ν_bar + ρ) 1) :=
      fun t ht ↦ by
        obtain ⟨ht1, ht2⟩ := (mem_macroBlock_iff n (a n) (b n) t).mp ht
        refine (mem_macroBlock_iff n _ _ t).mpr ⟨?_, ?_⟩
        · exact (Nat.floor_mono (mul_le_mul_of_nonneg_right (max_le han.le han0)
            (Nat.cast_nonneg n))).trans ht1
        · exact ht2.trans_le (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_min hbn.le hbn1)
            (Nat.cast_nonneg n)))
    have hle := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ ↦ sq_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hwin
    rw [windowEnergy_def] at hwin ⊢
    exact lt_of_le_of_lt hle (by linarith) :
    ∀ᶠ n in Filter.atTop, windowEnergy y n (a n) (b n) < ε)
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (windowEnergy_nonneg y n (a n) (b n))]
  exact hM_ev n hn

/-- Sequential vanishing of two-sided boundary energy when `k n / n → 0` and `l n / n → 0`. -/
theorem tendsto_boundaryEnergy_sequential {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤) {k l : ℕ → ℕ}
    (hk : ∀ n, k n ≤ n) (hl : ∀ n, l n ≤ n)
    (hk0 : Filter.Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
    (hl0 : Filter.Tendsto (fun n ↦ (l n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ boundaryEnergy y n (k n) (l n)) Filter.atTop (nhds 0) := by
  have ha_tend : Filter.Tendsto (fun n : ℕ ↦ ((n - l n : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    have heq : ∀ᶠ n : ℕ in Filter.atTop,
        ((n - l n : ℕ) : ℝ) / (n : ℝ) = 1 - (l n : ℝ) / (n : ℝ) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [Nat.cast_sub (hl n), sub_div, div_self hn0]⟩
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hl0).congr' (Filter.EventuallyEq.symm heq)
  have hL := tendsto_windowEnergy_of_tendsto y hθ hM hW ⟨le_rfl, zero_le_one⟩
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (Filter.Eventually.of_forall fun n ↦
      div_le_one_of_le₀ (Nat.cast_le.mpr (hk n)) (Nat.cast_nonneg n))
    tendsto_const_nhds hk0
  have hR := tendsto_windowEnergy_of_tendsto y hθ hM hW ⟨zero_le_one, le_rfl⟩
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) ha_tend tendsto_const_nhds
  have heq : ∀ᶠ n : ℕ in Filter.atTop, boundaryEnergy y n (k n) (l n) =
      windowEnergy y n 0 ((k n : ℝ) / (n : ℝ)) +
        windowEnergy y n (((n - l n : ℕ) : ℝ) / (n : ℝ)) 1 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hs1 : Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < k n) =
        macroBlock n 0 ((k n : ℝ) / (n : ℝ)) := by
      ext t; simp [mem_macroBlock_iff, div_mul_cancel₀ _ hn0]
    have hs2 : Finset.univ.filter (fun t : Fin n ↦ n - l n ≤ (t : ℕ)) =
        macroBlock n (((n - l n : ℕ) : ℝ) / (n : ℝ)) 1 := by
      ext t; simp [mem_macroBlock_iff, div_mul_cancel₀ _ hn0, t.2]
    rw [boundaryEnergy_def, windowEnergy_def, windowEnergy_def, hs1, hs2, mul_add]
  simpa only [add_zero] using (hL.add hR).congr' (Filter.EventuallyEq.symm heq)

/-! ### 3. Short Endpoint Windows Under Ridge Regularization (`lem:boundary_logdet`) -/

private lemma quad_sandwich_eigenvalues_and_log_det {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hlo : ∀ z : Fin q → ℝ, μMin * (z ⬝ᵥ z) ≤ z ⬝ᵥ M *ᵥ z)
    (hup : ∀ z : Fin q → ℝ, z ⬝ᵥ M *ᵥ z ≤ μMax * (z ⬝ᵥ z)) :
    M.PosDef ∧ Matrix.spectralNorm M⁻¹ ≤ μMin⁻¹ ∧
      (q : ℝ) * Real.log μMin ≤ Real.log M.det ∧ Real.log M.det ≤ (q : ℝ) * Real.log μMax := by
  have hpd : M.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hM fun z hz ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact (mul_pos hμMin (Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)).trans_le (hlo z)
  have heig : ∀ i : Fin q, μMin ≤ hM.eigenvalues i ∧ hM.eigenvalues i ≤ μMax := fun i ↦ by
    set u := (hM.eigenvectorBasis i).ofLp
    have hu : u ⬝ᵥ u = 1 := by
      have h := congrArg (· ^ 2) (hM.eigenvectorBasis.orthonormal.1 i)
      rw [one_pow, ← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h
      simp_rw [dotProduct, ← sq]; simpa [RCLike.inner_apply, conj_trivial] using h
    have hv : hM.eigenvalues i = u ⬝ᵥ M *ᵥ u := by
      simpa [RCLike.re_to_real, star_trivial] using hM.eigenvalues_eq i
    exact ⟨by simpa [hu, ← hv] using hlo u, by simpa [hu, ← hv] using hup u⟩
  have hinv : Matrix.spectralNorm M⁻¹ ≤ μMin⁻¹ := by
    rcases eq_or_ne q 0 with rfl | hq
    · rw [Matrix.spectralNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hμMin.le) fun x ↦ by
        simp [Subsingleton.elim x 0]
    · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hq)
      open scoped Matrix.Norms.L2Operator in
      rw [Matrix.spectralNorm_eq_l2OpNorm, hpd.l2_opNorm_inv_eq_inv_minEigenvalue]
      obtain ⟨i₀, hi₀⟩ := hpd.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      exact inv_anti₀ hμMin (hi₀ ▸ (heig i₀).1)
  have hdet_eq : M.det = ∏ i : Fin q, hM.eigenvalues i := by simpa using hM.det_eq_prod_eigenvalues
  have hdet_lo : μMin ^ q ≤ M.det := calc
    μMin ^ q = ∏ _ : Fin q, μMin := by simp
    _ ≤ ∏ i : Fin q, hM.eigenvalues i := Finset.prod_le_prod₀ (fun _ _ ↦ hμMin.le) fun i _ ↦
      (heig i).1
    _ = M.det := hdet_eq.symm
  have hdet_up : M.det ≤ μMax ^ q := calc
    M.det = ∏ i : Fin q, hM.eigenvalues i := hdet_eq
    _ ≤ ∏ _ : Fin q, μMax := Finset.prod_le_prod₀ (fun i _ ↦ hμMin.le.trans (heig i).1) fun i _ ↦
      (heig i).2
    _ = μMax ^ q := by simp
  exact ⟨hpd, hinv, by simpa [Real.log_pow] using Real.log_le_log (pow_pos hμMin q) hdet_lo,
    by simpa [Real.log_pow] using Real.log_le_log hpd.det_pos hdet_up⟩

private lemma spectralNorm_le_trace_of_posSemidef {P : Matrix (Fin q) (Fin q) ℝ}
    (hP : P.PosSemidef) : Matrix.spectralNorm P ≤ P.trace := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [Matrix.spectralNorm_def, Matrix.trace]
    exact ContinuousLinearMap.opNorm_le_bound _ (by simp) fun x ↦ by simp [Subsingleton.elim x 0]
  · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hq)
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, hP.l2_opNorm_eq_maxEigenvalue,
      hP.isHermitian.maxEigenvalue_def]
    exact hP.eigenvalues₀_zero_le_trace

/-- Two-sided `log det` bounds for `P + ε • 1` when `P` is positive semidefinite and `0 < ε`. -/
theorem psd_add_ridge_log_det_bounds {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    (q : ℝ) * Real.log ε ≤ Real.log (P + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det ∧
      Real.log (P + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det ≤
        (q : ℝ) * (Real.log ε + P.trace / ε) := by
  have hP_up : ∀ z : Fin q → ℝ, z ⬝ᵥ P *ᵥ z ≤ P.trace * (z ⬝ᵥ z) := fun z ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [Subsingleton.elim z 0]
    · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hq)
      have hm : hP.isHermitian.maxEigenvalue ≤ P.trace := by
        rw [hP.isHermitian.maxEigenvalue_def]; exact hP.eigenvalues₀_zero_le_trace
      exact (hP.isHermitian.dotProduct_le_maxEigenvalue_mul z).trans
        (mul_le_mul_of_nonneg_right hm (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)))
  have hM : (P + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).IsHermitian :=
    hP.isHermitian.add (Matrix.isHermitian_one.smul (star_trivial ε))
  obtain ⟨_, _, hlo, hup⟩ := quad_sandwich_eigenvalues_and_log_det (μMax := ε + P.trace) hM hε
    (fun z ↦ by
      have hPz : 0 ≤ z ⬝ᵥ P *ᵥ z := by simpa using hP.dotProduct_mulVec_nonneg z
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      linarith) (fun z ↦ by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      linarith [hP_up z])
  refine ⟨hlo, hup.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))⟩
  have h1p : 0 < 1 + P.trace / ε := add_pos_of_pos_of_nonneg one_pos (div_nonneg hP.trace_nonneg
    hε.le)
  have heq : ε + P.trace = ε * (1 + P.trace / ε) := by field_simp [hε.ne']
  rw [heq, Real.log_mul hε.ne' h1p.ne']
  linarith [Real.log_le_sub_one_of_pos h1p]

private lemma tendsto_weight_mul_abs_log_det_add_ridge {ε : ℝ} (hε : 0 < ε)
    {w : ℕ → ℝ} {P : ℕ → Matrix (Fin q) (Fin q) ℝ} (hP : ∀ n, (P n).PosSemidef)
    (hw_pos : ∀ᶠ n in Filter.atTop, 0 < w n)
    (hw0 : Filter.Tendsto w Filter.atTop (nhds 0))
    (htr0 : Filter.Tendsto (fun n ↦ w n * (P n).trace) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ w n * |Real.log (P n + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det|)
      Filter.atTop (nhds 0) := by
  have hlo_lim : Filter.Tendsto (fun n ↦ w n * ((q : ℝ) * Real.log ε))
      Filter.atTop (nhds 0) := by simpa using hw0.mul_const ((q : ℝ) * Real.log ε)
  have hup_lim : Filter.Tendsto (fun n ↦ w n * ((q : ℝ) * Real.log ε) +
      (q : ℝ) * ((w n * (P n).trace) / ε)) Filter.atTop (nhds 0) := by
    simpa using hlo_lim.add ((htr0.div_const ε).const_mul (q : ℝ))
  have hsigned : Filter.Tendsto (fun n ↦
      w n * Real.log (P n + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim ?_ ?_
    · filter_upwards [hw_pos] with n hn
      exact mul_le_mul_of_nonneg_left (psd_add_ridge_log_det_bounds (hP n) hε).1 hn.le
    · filter_upwards [hw_pos] with n hn
      exact (mul_le_mul_of_nonneg_left (psd_add_ridge_log_det_bounds (hP n) hε).2 hn.le).trans_eq
        (by ring)
  refine (hsigned.abs.congr' ?_).trans_eq (by simp)
  filter_upwards [hw_pos] with n hn; rw [abs_mul, abs_of_pos hn]

/-- Left endpoint ridge-regularized `log det` term vanishes as `fullGrid n ∋ ν n → 0`. -/
theorem tendsto_mul_abs_log_det_left_zero {θ ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤) (hε : 0 < ε)
    {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦
        ν n * |Real.log (empSecondMoment y n 0 (ν n) + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det|)
      Filter.atTop (nhds 0) := by
  have hIoo : ∀ᶠ n in Filter.atTop, ν n ∈ Set.Ioo 0 1 := hgrid.mono fun n hn ↦
    fullGrid_subset_Ioo n hn
  have hwin := tendsto_windowEnergy_of_tendsto y hθ hM hW ⟨le_rfl, zero_le_one⟩
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) (hIoo.mono fun _ h ↦ h.2.le)
    tendsto_const_nhds hν
  refine tendsto_weight_mul_abs_log_det_add_ridge hε
    (fun n ↦ posSemidef_empSecondMoment y n 0 (ν n)) (hIoo.mono fun _ h ↦ h.1) hν
    (hwin.congr' ?_)
  filter_upwards [hgrid] with n hn
  rw [fullGrid_def] at hn
  obtain ⟨k, hk1, hk2, hνn⟩ := hn
  rw [hνn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [windowEnergy_eq_div_card_mul_trace,
    card_macroBlock (div_le_one_of_le₀ (by exact_mod_cast (by omega : k ≤ n)) hn_pos.le),
    zero_mul, Nat.floor_zero, Nat.sub_zero, div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast]

/-- Right endpoint ridge-regularized `log det` term vanishes as `fullGrid n ∋ ν n → 1`. -/
theorem tendsto_one_sub_mul_abs_log_det_right_zero {θ ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤) (hε : 0 < ε)
    {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n ↦ (1 - ν n) *
        |Real.log (empSecondMoment y n (ν n) 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det|)
      Filter.atTop (nhds 0) := by
  have hIoo : ∀ᶠ n in Filter.atTop, ν n ∈ Set.Ioo 0 1 := hgrid.mono fun n hn ↦
    fullGrid_subset_Ioo n hn
  have h1ν : Filter.Tendsto (fun n ↦ 1 - ν n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hν
  have hwin := tendsto_windowEnergy_of_tendsto y hθ hM hW ⟨zero_le_one, le_rfl⟩
    (hIoo.mono fun _ h ↦ h.1.le) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    hν tendsto_const_nhds
  refine tendsto_weight_mul_abs_log_det_add_ridge hε
    (fun n ↦ posSemidef_empSecondMoment y n (ν n) 1) (hIoo.mono fun _ h ↦ sub_pos.mpr h.2) h1ν
    (hwin.congr' ?_)
  filter_upwards [hgrid] with n hn
  rw [fullGrid_def] at hn
  obtain ⟨k, hk1, hk2, hνn⟩ := hn
  rw [hνn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_le : k ≤ n := by omega
  rw [windowEnergy_eq_div_card_mul_trace, card_macroBlock le_rfl, one_mul, Nat.floor_natCast,
    div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast, Nat.cast_sub hk_le, sub_div,
    div_self hn_pos.ne']

/-! ### 4. Spectral Floor Persistence & Sequential Stability (`lem:seq_continuity_J`) -/

private lemma minEigenvalue_convex_ge_min [NeZero q] {A B C : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) (hC_eq : C = w₁ • A + w₂ • B) :
    min hA.minEigenvalue hB.minEigenvalue ≤ hC.minEigenvalue := by
  obtain ⟨i₀, hi₀⟩ := hC.isLeast_range_eigenvalues_minEigenvalue.1
  set u := (hC.eigenvectorBasis i₀).ofLp
  have hu : u ⬝ᵥ u = 1 := by
    have h := congrArg (· ^ 2) (hC.eigenvectorBasis.orthonormal.1 i₀)
    rw [one_pow, ← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h
    simp_rw [dotProduct, ← sq]; simpa [RCLike.inner_apply, conj_trivial] using h
  have hv : hC.minEigenvalue = u ⬝ᵥ C *ᵥ u := by
    rw [← hi₀]; simpa [RCLike.re_to_real, star_trivial] using hC.eigenvalues_eq i₀
  rw [hv, hC_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := hA.minEigenvalue_mul_dotProduct_le u
  have h2 := hB.minEigenvalue_mul_dotProduct_le u
  rw [hu, mul_one] at h1 h2
  have hm1 := mul_le_mul_of_nonneg_left
    ((min_le_left hA.minEigenvalue hB.minEigenvalue).trans h1) hw₁
  have hm2 := mul_le_mul_of_nonneg_left
    ((min_le_right hA.minEigenvalue hB.minEigenvalue).trans h2) hw₂
  calc min hA.minEigenvalue hB.minEigenvalue
      = (w₁ + w₂) * min hA.minEigenvalue hB.minEigenvalue := by rw [hsum, one_mul]
    _ ≤ w₁ * (u ⬝ᵥ A *ᵥ u) + w₂ * (u ⬝ᵥ B *ᵥ u) := by linarith

/-- Prefix empirical second moments `Σ̂_{0:ν}` satisfy `liminf λ_min ≥ m` for `ν ∈ (0, 1)`. -/
theorem liminf_minEigenvalue_empSecondMoment_zero_ge [NeZero q] {θ ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1) :
    spectralFloor y θ ≤ Filter.liminf
      (fun n ↦ ((isHermitian_empSecondMoment y n 0 ν).minEigenvalue : EReal)) Filter.atTop := by
  rcases lt_trichotomy ν θ with hlt | rfl | hgt
  · exact spectralFloor_le y (isRegimeCut_iff.mpr (Or.inr (Or.inl ⟨rfl, hν.1, hlt⟩)))
  · exact spectralFloor_le y (isBreakAnchored_zero_left hθ.1).isRegimeCut
  · have hev : ∀ᶠ n in Filter.atTop,
        min ((isHermitian_empSecondMoment y n 0 θ).minEigenvalue : EReal)
          ((isHermitian_empSecondMoment y n θ ν).minEigenvalue : EReal) ≤
        ((isHermitian_empSecondMoment y n 0 ν).minEigenvalue : EReal) := by
      filter_upwards [macroBlock_nonempty_eventually le_rfl hθ.1 hθ.2.le,
        macroBlock_nonempty_eventually hθ.1.le hgt hν.2.le] with n hnL hnR
      rw [min_le_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, ← min_le_iff]
      set cL := ((macroBlock n 0 θ).card : ℝ); set cR := ((macroBlock n θ ν).card : ℝ)
      have hc_pos : 0 < cL + cR :=
        add_pos (Nat.cast_pos.mpr hnL.card_pos) (Nat.cast_pos.mpr hnR.card_pos)
      exact minEigenvalue_convex_ge_min (isHermitian_empSecondMoment y n 0 θ)
        (isHermitian_empSecondMoment y n θ ν) (isHermitian_empSecondMoment y n 0 ν)
        (div_nonneg (Nat.cast_nonneg _) hc_pos.le) (div_nonneg (Nat.cast_nonneg _) hc_pos.le)
        (by rw [← add_div, div_self hc_pos.ne']) (empSecondMoment_union y n hθ.1.le hgt.le hnL hnR)
    refine (le_min (spectralFloor_le y (isBreakAnchored_zero_left hθ.1).isRegimeCut)
      (spectralFloor_le y (isBreakAnchored_iff.mpr (Or.inr ⟨rfl, hgt, hν.2.le⟩)).isRegimeCut)).trans
      ((_root_.liminf_min).symm.trans_le (Filter.liminf_le_liminf hev))

/-- Suffix empirical second moments `Σ̂_{ν:1}` satisfy `liminf λ_min ≥ m` for `ν ∈ (0, 1)`. -/
theorem liminf_minEigenvalue_empSecondMoment_one_ge [NeZero q] {θ ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1) :
    spectralFloor y θ ≤ Filter.liminf
      (fun n ↦ ((isHermitian_empSecondMoment y n ν 1).minEigenvalue : EReal)) Filter.atTop := by
  rcases lt_trichotomy ν θ with hlt | rfl | hgt
  · have hev : ∀ᶠ n in Filter.atTop,
        min ((isHermitian_empSecondMoment y n ν θ).minEigenvalue : EReal)
          ((isHermitian_empSecondMoment y n θ 1).minEigenvalue : EReal) ≤
        ((isHermitian_empSecondMoment y n ν 1).minEigenvalue : EReal) := by
      filter_upwards [macroBlock_nonempty_eventually hν.1.le hlt hθ.2.le,
        macroBlock_nonempty_eventually hθ.1.le hθ.2 le_rfl] with n hnL hnR
      rw [min_le_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, ← min_le_iff]
      set cL := ((macroBlock n ν θ).card : ℝ); set cR := ((macroBlock n θ 1).card : ℝ)
      have hc_pos : 0 < cL + cR :=
        add_pos (Nat.cast_pos.mpr hnL.card_pos) (Nat.cast_pos.mpr hnR.card_pos)
      exact minEigenvalue_convex_ge_min (isHermitian_empSecondMoment y n ν θ)
        (isHermitian_empSecondMoment y n θ 1) (isHermitian_empSecondMoment y n ν 1)
        (div_nonneg (Nat.cast_nonneg _) hc_pos.le) (div_nonneg (Nat.cast_nonneg _) hc_pos.le)
        (by rw [← add_div, div_self hc_pos.ne']) (empSecondMoment_union y n hlt.le hθ.2.le hnL hnR)
    refine (le_min (spectralFloor_le y (isBreakAnchored_iff.mpr
      (Or.inl ⟨hν.1.le, hlt, rfl⟩)).isRegimeCut)
      (spectralFloor_le y (isBreakAnchored_right_one hθ.2).isRegimeCut)).trans
      ((_root_.liminf_min).symm.trans_le (Filter.liminf_le_liminf hev))
  · exact spectralFloor_le y (isBreakAnchored_right_one hθ.2).isRegimeCut
  · exact spectralFloor_le y (isRegimeCut_iff.mpr (Or.inr (Or.inr ⟨hgt, hν.2, rfl⟩)))

private lemma tendsto_floor_mul_div_of_tendsto {u : ℕ → ℝ} {u₀ : ℝ}
    (hu0 : ∀ᶠ n in Filter.atTop, 0 ≤ u n) (hu : Filter.Tendsto u Filter.atTop (nhds u₀)) :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.floor (u n * (n : ℝ)) : ℝ) / (n : ℝ))
      Filter.atTop (nhds u₀) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (by
    filter_upwards [Filter.eventually_ge_atTop (N + 1), hu0,
      hu.eventually (Metric.ball_mem_nhds u₀ (half_pos hε))] with n hn hun0 hun
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hinv : (n : ℝ)⁻¹ < ε / 2 := by
      have h1 := (div_lt_iff₀' hε).mp (hN.trans ((Nat.cast_lt (α := ℝ)).mpr (by omega : N < n)))
      rw [inv_lt_iff_one_lt_mul₀ hn_pos]; linarith
    rw [Real.dist_eq, abs_lt] at hun
    have h1 := div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg hun0 hn_pos.le)) hn_pos.le
    rw [mul_div_cancel_right₀ _ hn_pos.ne'] at h1
    have h2 := div_lt_div_of_pos_right
      (by linarith [Nat.lt_floor_add_one (u n * (n : ℝ))] :
        u n * (n : ℝ) - 1 < Nat.floor (u n * (n : ℝ))) hn_pos
    rw [show (u n * (n : ℝ) - 1) / (n : ℝ) = u n - (n : ℝ)⁻¹ by field_simp [hn_pos.ne']] at h2
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩ :
    ∀ᶠ n : ℕ in Filter.atTop, dist ((Nat.floor (u n * (n : ℝ)) : ℝ) / (n : ℝ)) u₀ < ε)
  exact ⟨M, hM⟩

private lemma spectralNorm_sampleSecondMoment_pair_le {n : ℕ} (hn1 : 1 ≤ n)
    {I J A B : Finset (Fin n)} (hdisj : Disjoint I J) (hI : I.Nonempty)
    (hA : A = I ∨ A = I ∪ J) (hB : B = I ∨ B = I ∪ J) :
    Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun t : A ↦ y n t.1) -
        TauCeti.sampleSecondMoment (fun t : B ↦ y n t.1)) ≤
      (((J.card : ℝ) / (n : ℝ)) / ((I.card : ℝ) / (n : ℝ))) *
        Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun t : B ↦ y n t.1)) +
      (((n : ℝ)⁻¹ * ∑ t ∈ J, ‖WithLp.toLp 2 (y n t)‖ ^ 2) / ((I.card : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set cI := (I.card : ℝ); set cJ := (J.card : ℝ)
  have hI_pos : 0 < cI := Nat.cast_pos.mpr hI.card_pos
  have hc1 : (cJ / (n : ℝ)) / (cI / (n : ℝ)) = cJ / cI := by field_simp [hn_pos.ne', hI_pos.ne']
  have hc2 : ((n : ℝ)⁻¹ * ∑ t ∈ J, ‖WithLp.toLp 2 (y n t)‖ ^ 2) / (cI / (n : ℝ)) =
      cI⁻¹ * ∑ t ∈ J, ‖WithLp.toLp 2 (y n t)‖ ^ 2 := by field_simp [hn_pos.ne', hI_pos.ne']
  rw [hc1, hc2]
  have hrhs0 : 0 ≤ (cJ / cI) * Matrix.spectralNorm
      (TauCeti.sampleSecondMoment (fun t : B ↦ y n t.1)) +
      cI⁻¹ * ∑ t ∈ J, ‖WithLp.toLp 2 (y n t)‖ ^ 2 :=
    add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hI_pos.le)
      (Matrix.spectralNorm_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hI_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  by_cases hAB : A = B
  · subst hAB; simpa [sub_self] using hrhs0
  rcases J.eq_empty_or_nonempty with hJ_emp | hJ_ne
  · simp [hJ_emp] at hA hB; exact absurd (hA.trans hB.symm) hAB
  · have hcIJ : 0 < cI + cJ := add_pos hI_pos (Nat.cast_pos.mpr hJ_ne.card_pos)
    have hunion : (cI + cJ) • TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ y n t.1) =
        cI • TauCeti.sampleSecondMoment (fun t : I ↦ y n t.1) +
          cJ • TauCeti.sampleSecondMoment (fun t : J ↦ y n t.1) := by
      rw [sampleSecondMoment_union (y n) hdisj hI hJ_ne, smul_add, smul_smul, smul_smul]
      dsimp only [cI, cJ]
      rw [mul_div_cancel₀ _ hcIJ.ne', mul_div_cancel₀ _ hcIJ.ne']
    have hSJ : cJ • TauCeti.sampleSecondMoment (fun t : J ↦ y n t.1) =
        ∑ t ∈ J, Matrix.vecMulVec (y n t) (y n t) := by
      rw [sampleSecondMoment_finset_eq, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hJ_ne.card_pos.ne'), one_smul]
    have hSJ_norm : Matrix.spectralNorm (cJ • TauCeti.sampleSecondMoment (fun t : J ↦ y n t.1)) ≤
        ∑ t ∈ J, ‖WithLp.toLp 2 (y n t)‖ ^ 2 := by
      have hpsd : (TauCeti.sampleSecondMoment (fun t : J ↦ y n t.1)).PosSemidef :=
        TauCeti.posSemidef_sampleSecondMoment _
      rw [Matrix.spectralNorm_smul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (spectralNorm_le_trace_of_posSemidef hpsd)
        (Nat.cast_nonneg _)).trans_eq ?_
      rw [← smul_eq_mul, ← Matrix.trace_smul, hSJ, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.trace_vecMulVec, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rcases hA with hAI | hAIJ <;> rcases hB with hBI | hBIJ
    · exact absurd (hAI.trans hBI.symm) hAB
    · rw [hAI, hBIJ]
      have hsub : TauCeti.sampleSecondMoment (fun t : I ↦ y n t.1) -
          TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ y n t.1) =
          (cJ / cI) • TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ y n t.1) -
            cI⁻¹ • (cJ • TauCeti.sampleSecondMoment (fun t : J ↦ y n t.1)) := by
        apply smul_right_injective (M := Matrix (Fin q) (Fin q) ℝ) hI_pos.ne'
        dsimp only
        rw [smul_sub, smul_sub, smul_smul, mul_div_cancel₀ _ hI_pos.ne',
          ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hI_pos.ne', one_smul,
          eq_sub_of_add_eq hunion.symm]
        module
      rw [hsub]; refine (Matrix.spectralNorm_sub_le _ _).trans ?_
      rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hI_pos.le),
        abs_of_nonneg (inv_nonneg.mpr hI_pos.le)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hSJ_norm (inv_nonneg.mpr hI_pos.le))
    · rw [hAIJ, hBI]
      have hsub : TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ y n t.1) -
          TauCeti.sampleSecondMoment (fun t : I ↦ y n t.1) =
          -(cJ / (cI + cJ)) • TauCeti.sampleSecondMoment (fun t : I ↦ y n t.1) +
            (cI + cJ)⁻¹ • (cJ • TauCeti.sampleSecondMoment (fun t : J ↦ y n t.1)) := by
        apply smul_right_injective (M := Matrix (Fin q) (Fin q) ℝ) hcIJ.ne'
        dsimp only
        rw [smul_sub, smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ hcIJ.ne',
          ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hcIJ.ne', one_smul, hunion]
        module
      rw [hsub]; refine (Matrix.spectralNorm_add_le _ _).trans ?_
      rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul, abs_neg,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hcIJ.le),
        abs_of_nonneg (inv_nonneg.mpr hcIJ.le)]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hI_pos
          (le_add_of_nonneg_right (Nat.cast_nonneg J.card)))
        (Matrix.spectralNorm_nonneg _))
        (mul_le_mul (inv_anti₀ hI_pos (le_add_of_nonneg_right (Nat.cast_nonneg J.card))) hSJ_norm
          (Matrix.spectralNorm_nonneg _) (inv_nonneg.mpr hI_pos.le))
    · exact absurd (hAIJ.trans hBIJ.symm) hAB

/-- Stability of `empSecondMoment y n a₀ (ν n)` as `ν n → b₀` with `0 ≤ a₀ < b₀ ≤ 1`. -/
theorem tendsto_spectralNorm_empSecondMoment_right_moving {θ a₀ b₀ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (hb₀ : b₀ ≤ 1) {ν : ℕ → ℝ}
    (hν1 : ∀ᶠ n in Filter.atTop, ν n ≤ 1) (hν : Filter.Tendsto ν Filter.atTop (nhds b₀)) :
    Filter.Tendsto
      (fun n ↦ Matrix.spectralNorm (empSecondMoment y n a₀ (ν n) - empSecondMoment y n a₀ b₀))
      Filter.atTop (nhds 0) := by
  have hMc : spectralCeiling y θ < ⊤ := (hasBoundedSecondMoment_def y θ).mp hM
  set a := fun n ↦ min (ν n) b₀; set b := fun n ↦ max (ν n) b₀
  have ha_tend : Filter.Tendsto a Filter.atTop (nhds b₀) := by
    simpa using hν.min (tendsto_const_nhds (x := b₀))
  have hb_tend : Filter.Tendsto b Filter.atTop (nhds b₀) := by
    simpa using hν.max (tendsto_const_nhds (x := b₀))
  have ha_gt : ∀ᶠ n in Filter.atTop, (a₀ + b₀) / 2 < a n :=
    ha_tend.eventually (lt_mem_nhds (by linarith))
  have hb_le1 : ∀ᶠ n in Filter.atTop, b n ≤ 1 := hν1.mono fun n hn ↦ max_le hn hb₀
  have hr_tend : Filter.Tendsto (fun n : ℕ ↦ ((macroBlock n a₀ (a n)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (b₀ - a₀)) := by
    refine ((tendsto_floor_mul_div_of_tendsto (ha_gt.mono fun _ h ↦ by linarith) ha_tend).sub
      (tendsto_floor_mul_div ha₀)).congr' ?_
    filter_upwards [ha_gt, hb_le1] with n _ hbn
    rw [card_macroBlock (min_le_max.trans hbn), Nat.cast_sub (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))), sub_div]
  have hd_tend : Filter.Tendsto (fun n : ℕ ↦ ((macroBlock n (a n) (b n)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using ((tendsto_floor_mul_div_of_tendsto
      (ha_gt.mono fun _ h ↦ (by linarith : 0 ≤ a _).trans min_le_max) hb_tend).sub
      (tendsto_floor_mul_div_of_tendsto (ha_gt.mono fun _ h ↦ by linarith) ha_tend)).congr' (by
      filter_upwards [ha_gt, hb_le1] with n _ hbn
      rw [card_macroBlock hbn, Nat.cast_sub (Nat.floor_mono
        (mul_le_mul_of_nonneg_right min_le_max (Nat.cast_nonneg n))), sub_div])
  set K := (withinSeparation y θ).toReal + (spectralCeiling y θ).toReal + 1
  have hop_ev : ∀ᶠ n in Filter.atTop, Matrix.spectralNorm (empSecondMoment y n a₀ b₀) ≤ K := by
    have hlim := (limsup_spectralNorm_empSecondMoment_le y hθ ha₀ hab₀ hb₀).trans_eq (by
      rw [ereal_eq_toReal_of_nonneg_lt_top (withinSeparation_nonneg y hθ) hW,
        ereal_eq_toReal_of_nonneg_lt_top (spectralCeiling_nonneg y hθ) hMc, ← EReal.coe_add])
    exact (Filter.eventually_lt_of_limsup_lt (hlim.trans_lt (EReal.coe_lt_coe_iff.mpr
      (by dsimp [K]; linarith)))).mono fun _ h ↦ (EReal.coe_lt_coe_iff.mp h).le
  have hwin := tendsto_windowEnergy_of_tendsto y hθ hM hW ⟨ha₀.trans hab₀.le, hb₀⟩
    (ha_gt.mono fun _ h ↦ by linarith) hb_le1 ha_tend hb_tend
  have hup_tend : Filter.Tendsto (fun n ↦
      (((macroBlock n (a n) (b n)).card : ℝ) / (n : ℝ)) /
          (((macroBlock n a₀ (a n)).card : ℝ) / (n : ℝ)) * K +
        windowEnergy y n (a n) (b n) / (((macroBlock n a₀ (a n)).card : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa [(sub_pos.mpr hab₀).ne'] using
      ((hd_tend.div hr_tend (sub_pos.mpr hab₀).ne').mul_const K).add
        (hwin.div hr_tend (sub_pos.mpr hab₀).ne')
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Matrix.spectralNorm_nonneg _) ?_
    hup_tend
  filter_upwards [Filter.eventually_ge_atTop 1, ha_gt, hop_ev,
    hr_tend.eventually (lt_mem_nhds (half_lt_self (sub_pos.mpr hab₀)))] with n hn1 han hop hr_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hI_pos : 0 < ((macroBlock n a₀ (a n)).card : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp
    ((half_pos (sub_pos.mpr hab₀)).trans hr_pos)
  have hI_ne : (macroBlock n a₀ (a n)).Nonempty := Finset.card_pos.mp (by exact_mod_cast hI_pos)
  have hu := (macroBlock_union n (by linarith : a₀ ≤ a n) min_le_max).symm
  have hA : macroBlock n a₀ (ν n) = macroBlock n a₀ (a n) ∨
      macroBlock n a₀ (ν n) = macroBlock n a₀ (a n) ∪ macroBlock n (a n) (b n) := by
    rcases le_total (ν n) b₀ with h | h
    · exact Or.inl (by simp [a, min_eq_left h])
    · exact Or.inr ((congrArg (macroBlock n a₀) (max_eq_left h).symm).trans hu)
  have hB : macroBlock n a₀ b₀ = macroBlock n a₀ (a n) ∨
      macroBlock n a₀ b₀ = macroBlock n a₀ (a n) ∪ macroBlock n (a n) (b n) := by
    rcases le_total (ν n) b₀ with h | h
    · exact Or.inr ((congrArg (macroBlock n a₀) (max_eq_right h).symm).trans hu)
    · exact Or.inl (by simp [a, min_eq_right h])
  rw [empSecondMoment_def, empSecondMoment_def]
  exact (spectralNorm_sampleSecondMoment_pair_le y hn1 (macroBlock_disjoint n le_rfl) hI_ne hA
    hB).trans (add_le_add (mul_le_mul_of_nonneg_left (by rwa [← empSecondMoment_def])
      (div_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        (div_nonneg hI_pos.le hn_pos.le))) (by rw [windowEnergy_def]))

/-- Stability of `empSecondMoment y n (ν n) b₀` as `ν n → a₀` with `0 ≤ a₀ < b₀ ≤ 1`. -/
theorem tendsto_spectralNorm_empSecondMoment_left_moving {θ a₀ b₀ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (hb₀ : b₀ ≤ 1) {ν : ℕ → ℝ}
    (hν0 : ∀ᶠ n in Filter.atTop, 0 ≤ ν n) (hν : Filter.Tendsto ν Filter.atTop (nhds a₀)) :
    Filter.Tendsto
      (fun n ↦ Matrix.spectralNorm (empSecondMoment y n (ν n) b₀ - empSecondMoment y n a₀ b₀))
      Filter.atTop (nhds 0) := by
  have hMc : spectralCeiling y θ < ⊤ := (hasBoundedSecondMoment_def y θ).mp hM
  set a := fun n ↦ min (ν n) a₀; set b := fun n ↦ max (ν n) a₀
  have ha_tend : Filter.Tendsto a Filter.atTop (nhds a₀) := by
    simpa using hν.min (tendsto_const_nhds (x := a₀))
  have hb_tend : Filter.Tendsto b Filter.atTop (nhds a₀) := by
    simpa using hν.max (tendsto_const_nhds (x := a₀))
  have hb_lt : ∀ᶠ n in Filter.atTop, b n < (a₀ + b₀) / 2 :=
    hb_tend.eventually (gt_mem_nhds (by linarith))
  have ha_ge0 : ∀ᶠ n in Filter.atTop, 0 ≤ a n := hν0.mono fun n hn ↦ le_min hn ha₀
  have hr_tend : Filter.Tendsto (fun n : ℕ ↦ ((macroBlock n (b n) b₀).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (b₀ - a₀)) := by
    refine ((tendsto_floor_mul_div (ha₀.trans hab₀.le)).sub
      (tendsto_floor_mul_div_of_tendsto (ha_ge0.mono fun _ h ↦ h.trans min_le_max) hb_tend)).congr'
      ?_
    filter_upwards [hb_lt] with n hbn
    rw [card_macroBlock hb₀, Nat.cast_sub (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))), sub_div]
  have hd_tend : Filter.Tendsto (fun n : ℕ ↦ ((macroBlock n (a n) (b n)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using ((tendsto_floor_mul_div_of_tendsto
      (ha_ge0.mono fun _ h ↦ h.trans min_le_max) hb_tend).sub
      (tendsto_floor_mul_div_of_tendsto ha_ge0 ha_tend)).congr' (by
      filter_upwards [hb_lt] with n hbn
      rw [card_macroBlock (by linarith), Nat.cast_sub (Nat.floor_mono
        (mul_le_mul_of_nonneg_right min_le_max (Nat.cast_nonneg n))), sub_div])
  set K := (withinSeparation y θ).toReal + (spectralCeiling y θ).toReal + 1
  have hop_ev : ∀ᶠ n in Filter.atTop, Matrix.spectralNorm (empSecondMoment y n a₀ b₀) ≤ K := by
    have hlim := (limsup_spectralNorm_empSecondMoment_le y hθ ha₀ hab₀ hb₀).trans_eq (by
      rw [ereal_eq_toReal_of_nonneg_lt_top (withinSeparation_nonneg y hθ) hW,
        ereal_eq_toReal_of_nonneg_lt_top (spectralCeiling_nonneg y hθ) hMc, ← EReal.coe_add])
    exact (Filter.eventually_lt_of_limsup_lt (hlim.trans_lt (EReal.coe_lt_coe_iff.mpr
      (by dsimp [K]; linarith)))).mono fun _ h ↦ (EReal.coe_lt_coe_iff.mp h).le
  have hwin := tendsto_windowEnergy_of_tendsto y hθ hM hW ⟨ha₀, hab₀.le.trans hb₀⟩
    ha_ge0 (hb_lt.mono fun _ h ↦ by linarith) ha_tend hb_tend
  have hup_tend : Filter.Tendsto (fun n ↦
      (((macroBlock n (a n) (b n)).card : ℝ) / (n : ℝ)) /
          (((macroBlock n (b n) b₀).card : ℝ) / (n : ℝ)) * K +
        windowEnergy y n (a n) (b n) / (((macroBlock n (b n) b₀).card : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa [(sub_pos.mpr hab₀).ne'] using
      ((hd_tend.div hr_tend (sub_pos.mpr hab₀).ne').mul_const K).add
        (hwin.div hr_tend (sub_pos.mpr hab₀).ne')
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Matrix.spectralNorm_nonneg _) ?_
    hup_tend
  filter_upwards [Filter.eventually_ge_atTop 1, hb_lt, hop_ev,
    hr_tend.eventually (lt_mem_nhds (half_lt_self (sub_pos.mpr hab₀)))] with n hn1 hbn hop hr_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hI_pos : 0 < ((macroBlock n (b n) b₀).card : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp
    ((half_pos (sub_pos.mpr hab₀)).trans hr_pos)
  have hI_ne : (macroBlock n (b n) b₀).Nonempty := Finset.card_pos.mp (by exact_mod_cast hI_pos)
  have hu : macroBlock n (a n) b₀ = macroBlock n (b n) b₀ ∪ macroBlock n (a n) (b n) := by
    rw [Finset.union_comm, macroBlock_union n min_le_max (by linarith : b n ≤ b₀)]
  have hA : macroBlock n (ν n) b₀ = macroBlock n (b n) b₀ ∨
      macroBlock n (ν n) b₀ = macroBlock n (b n) b₀ ∪ macroBlock n (a n) (b n) := by
    rcases le_total (ν n) a₀ with h | h
    · exact Or.inr ((congrArg (fun x ↦ macroBlock n x b₀) (min_eq_left h).symm).trans hu)
    · exact Or.inl (by simp [b, max_eq_left h])
  have hB : macroBlock n a₀ b₀ = macroBlock n (b n) b₀ ∨
      macroBlock n a₀ b₀ = macroBlock n (b n) b₀ ∪ macroBlock n (a n) (b n) := by
    rcases le_total (ν n) a₀ with h | h
    · exact Or.inl (by simp [b, max_eq_right h])
    · exact Or.inr ((congrArg (fun x ↦ macroBlock n x b₀) (min_eq_right h).symm).trans hu)
  rw [empSecondMoment_def, empSecondMoment_def]
  exact (spectralNorm_sampleSecondMoment_pair_le y hn1 (macroBlock_disjoint n le_rfl).symm hI_ne hA
    hB).trans (add_le_add (mul_le_mul_of_nonneg_left (by rwa [← empSecondMoment_def])
      (div_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        (div_nonneg hI_pos.le hn_pos.le))) (by rw [windowEnergy_def]))

/-- Prefix empirical second-moment stability `‖Σ̂_{0:ν n} - Σ̂_{0:ν_bar}‖ → 0` as
`ν n → ν_bar ∈ (0, 1)`. -/
theorem tendsto_spectralNorm_empSecondMoment_zero_sub {θ ν_bar : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hν_bar : ν_bar ∈ Set.Ioo 0 1) {ν : ℕ → ℝ}
    (hν : Filter.Tendsto ν Filter.atTop (nhds ν_bar)) :
    Filter.Tendsto
      (fun n ↦ Matrix.spectralNorm (empSecondMoment y n 0 (ν n) - empSecondMoment y n 0 ν_bar))
      Filter.atTop (nhds 0) :=
  tendsto_spectralNorm_empSecondMoment_right_moving y hθ hM hW le_rfl hν_bar.1 hν_bar.2.le
    ((hν.eventually (gt_mem_nhds hν_bar.2)).mono fun _ h ↦ h.le) hν

/-- Suffix empirical second-moment stability `‖Σ̂_{ν n:1} - Σ̂_{ν_bar:1}‖ → 0` as
`ν n → ν_bar ∈ (0, 1)`. -/
theorem tendsto_spectralNorm_empSecondMoment_one_sub {θ ν_bar : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hν_bar : ν_bar ∈ Set.Ioo 0 1) {ν : ℕ → ℝ}
    (hν : Filter.Tendsto ν Filter.atTop (nhds ν_bar)) :
    Filter.Tendsto
      (fun n ↦ Matrix.spectralNorm (empSecondMoment y n (ν n) 1 - empSecondMoment y n ν_bar 1))
      Filter.atTop (nhds 0) :=
  tendsto_spectralNorm_empSecondMoment_left_moving y hθ hM hW hν_bar.1.le hν_bar.2 le_rfl
    ((hν.eventually (lt_mem_nhds hν_bar.1)).mono fun _ h ↦ h.le) hν

/-- Positivity of `(spectralFloor y θ).toReal + ε` when either `0 < ε` or `HasPosDefSecondMoment`
holds. -/
theorem pos_toReal_floor_add_ridge [NeZero q] {θ ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) : 0 < (spectralFloor y θ).toReal + ε := by
  have hMc : spectralCeiling y θ < ⊤ := (hasBoundedSecondMoment_def y θ).mp hM
  have hm0 : 0 ≤ (spectralFloor y θ).toReal := EReal.toReal_nonneg (spectralFloor_nonneg y θ)
  rcases hreg with hε_pos | hpd
  · linarith
  · have hm_pos : 0 < (spectralFloor y θ).toReal := EReal.toReal_pos
      (hasPosDefSecondMoment_iff y θ |>.mp hpd) (spectralFloor_lt_top y hθ hMc).ne
    linarith

/-- Eventual minimum-eigenvalue lower bounds and spectral-norm upper bounds for the regularized
prefix and suffix empirical second moments at an interior split `ν_bar ∈ (0, 1)`. -/
theorem eventually_ridge_sandwich_zero_and_one [NeZero q] {θ ε ν_bar : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hν_bar : ν_bar ∈ Set.Ioo 0 1) :
    let m := (spectralFloor y θ).toReal
    let M := (spectralCeiling y θ).toReal
    let W := (withinSeparation y θ).toReal
    ∀ᶠ n : ℕ in Filter.atTop,
      ((m + ε) / 2 ≤ (isHermitian_empSecondMoment y n 0 ν_bar).minEigenvalue + ε ∧
        Matrix.spectralNorm (empSecondMoment y n 0 ν_bar) + ε < 2 * (M + W + ε)) ∧
      ((m + ε) / 2 ≤ (isHermitian_empSecondMoment y n ν_bar 1).minEigenvalue + ε ∧
        Matrix.spectralNorm (empSecondMoment y n ν_bar 1) + ε < 2 * (M + W + ε)) := by
  have hMc : spectralCeiling y θ < ⊤ := (hasBoundedSecondMoment_def y θ).mp hM
  intro m M W
  have hmε : 0 < m + ε := pos_toReal_floor_add_ridge y hθ hM hε hreg
  have hm_eq : spectralFloor y θ = (m : EReal) :=
    ereal_eq_toReal_of_nonneg_lt_top (spectralFloor_nonneg y θ) (spectralFloor_lt_top y hθ hMc)
  have hM_eq : spectralCeiling y θ = (M : EReal) :=
    ereal_eq_toReal_of_nonneg_lt_top (spectralCeiling_nonneg y hθ) hMc
  have hm_le_M : m ≤ M := EReal.coe_le_coe_iff.mp
    (hm_eq ▸ hM_eq ▸ spectralFloor_le_spectralCeiling y hθ)
  have hW0 : 0 ≤ W := EReal.toReal_nonneg (withinSeparation_nonneg y hθ)
  have hMW_eq : withinSeparation y θ + spectralCeiling y θ = ((M + W : ℝ) : EReal) := by
    rw [ereal_eq_toReal_of_nonneg_lt_top (withinSeparation_nonneg y hθ) hW, hM_eq, ← EReal.coe_add,
      add_comm]
  have hMW_lt : withinSeparation y θ + spectralCeiling y θ <
      ((2 * (M + W) + ε : ℝ) : EReal) := by
    rw [hMW_eq, EReal.coe_lt_coe_iff]; linarith
  have hlo0 := Filter.eventually_lt_of_lt_liminf
    ((show ((m - (m + ε) / 2 : ℝ) : EReal) < spectralFloor y θ by
      rw [hm_eq, EReal.coe_lt_coe_iff]; linarith).trans_le
      (liminf_minEigenvalue_empSecondMoment_zero_ge y hθ hν_bar))
  have hlo1 := Filter.eventually_lt_of_lt_liminf
    ((show ((m - (m + ε) / 2 : ℝ) : EReal) < spectralFloor y θ by
      rw [hm_eq, EReal.coe_lt_coe_iff]; linarith).trans_le
      (liminf_minEigenvalue_empSecondMoment_one_ge y hθ hν_bar))
  have hup0 := Filter.eventually_lt_of_limsup_lt
    ((limsup_spectralNorm_empSecondMoment_le y hθ le_rfl hν_bar.1 hν_bar.2.le).trans_lt hMW_lt)
  have hup1 := Filter.eventually_lt_of_limsup_lt
    ((limsup_spectralNorm_empSecondMoment_le y hθ hν_bar.1.le hν_bar.2 le_rfl).trans_lt hMW_lt)
  filter_upwards [hlo0, hlo1, hup0, hup1] with n hn_lo0 hn_lo1 hn_up0 hn_up1
  rw [EReal.coe_lt_coe_iff] at hn_lo0 hn_lo1 hn_up0 hn_up1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Positive definiteness, inverse spectral-norm bound, and `|log det|` bound for `P + ε • 1`
from eigenvalue and spectral-norm bounds on a positive-semidefinite matrix `P`. -/
theorem posDef_and_log_det_abs_le_of_eig_sandwich [NeZero q]
    {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef) {ε μMin μMax : ℝ}
    (hμMin : 0 < μMin) (hlo : μMin ≤ hP.isHermitian.minEigenvalue + ε)
    (hup : Matrix.spectralNorm P + ε ≤ μMax) :
    (P + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef ∧
      Matrix.spectralNorm (P + ε • (1 : Matrix (Fin q) (Fin q) ℝ))⁻¹ ≤ μMin⁻¹ ∧
      |Real.log (P + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det| ≤
        (q : ℝ) * max |Real.log μMax| |Real.log μMin| := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne q))
  have hmax_le : hP.isHermitian.maxEigenvalue + ε ≤ μMax := by
    open scoped Matrix.Norms.L2Operator in
    rwa [Matrix.spectralNorm_eq_l2OpNorm, hP.l2_opNorm_eq_maxEigenvalue] at hup
  have hM : (P + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).IsHermitian :=
    hP.isHermitian.add (Matrix.isHermitian_one.smul (star_trivial ε))
  obtain ⟨hpd, hinv, hlog_lo, hlog_up⟩ :=
    quad_sandwich_eigenvalues_and_log_det (μMax := μMax) hM hμMin
    (fun z ↦ by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
      nlinarith [hP.isHermitian.minEigenvalue_mul_dotProduct_le z])
    (fun z ↦ by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
      nlinarith [hP.isHermitian.dotProduct_le_maxEigenvalue_mul z])
  refine ⟨hpd, hinv, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := neg_abs_le (Real.log μMin)
    have := le_max_right |Real.log μMax| |Real.log μMin|
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  · have := le_abs_self (Real.log μMax)
    have := le_max_left |Real.log μMax| |Real.log μMin|
    nlinarith [Nat.cast_nonneg (α := ℝ) q]

/-- Uniform inverse spectral-norm bound along the affine segment between `P₁ + ε • 1` and
`P₂ + ε • 1` from minimum-eigenvalue lower bounds on positive-semidefinite `P₁` and `P₂`. -/
theorem spectralNorm_inv_segment_le_of_minEigenvalue [NeZero q]
    {P₁ P₂ : Matrix (Fin q) (Fin q) ℝ} (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef)
    {ε μMin : ℝ} (hμMin : 0 < μMin)
    (hlo₁ : μMin ≤ hP₁.isHermitian.minEigenvalue + ε)
    (hlo₂ : μMin ≤ hP₂.isHermitian.minEigenvalue + ε) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Matrix.spectralNorm ((1 - t) • (P₁ + ε • 1) + t • (P₂ + ε • 1))⁻¹ ≤ μMin⁻¹ := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne q))
  intro t ht
  set C := (1 - t) • (P₁ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) +
    t • (P₂ + ε • (1 : Matrix (Fin q) (Fin q) ℝ))
  have hC_herm : C.IsHermitian := ((hP₁.isHermitian.add
    (Matrix.isHermitian_one.smul (star_trivial ε))).smul (star_trivial (1 - t))).add
    ((hP₂.isHermitian.add (Matrix.isHermitian_one.smul (star_trivial ε))).smul (star_trivial t))
  set μMax := max hP₁.isHermitian.maxEigenvalue hP₂.isHermitian.maxEigenvalue + ε
  exact (quad_sandwich_eigenvalues_and_log_det (μMax := μMax) hC_herm hμMin
    (fun z ↦ by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
      have hz1 : μMin * (z ⬝ᵥ z) ≤ z ⬝ᵥ (P₁ + ε • 1) *ᵥ z := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        nlinarith [hP₁.isHermitian.minEigenvalue_mul_dotProduct_le z]
      have hz2 : μMin * (z ⬝ᵥ z) ≤ z ⬝ᵥ (P₂ + ε • 1) *ᵥ z := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        nlinarith [hP₂.isHermitian.minEigenvalue_mul_dotProduct_le z]
      have hm1 := mul_le_mul_of_nonneg_left hz1 h1t
      have hm2 := mul_le_mul_of_nonneg_left hz2 ht.1
      dsimp [C]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; linarith)
    (fun z ↦ by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
      have hz1 : z ⬝ᵥ (P₁ + ε • 1) *ᵥ z ≤ μMax * (z ⬝ᵥ z) := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        nlinarith [hP₁.isHermitian.dotProduct_le_maxEigenvalue_mul z,
          le_max_left hP₁.isHermitian.maxEigenvalue hP₂.isHermitian.maxEigenvalue]
      have hz2 : z ⬝ᵥ (P₂ + ε • 1) *ᵥ z ≤ μMax * (z ⬝ᵥ z) := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        nlinarith [hP₂.isHermitian.dotProduct_le_maxEigenvalue_mul z,
          le_max_right hP₁.isHermitian.maxEigenvalue hP₂.isHermitian.maxEigenvalue]
      have hm1 := mul_le_mul_of_nonneg_left hz1 h1t
      have hm2 := mul_le_mul_of_nonneg_left hz2 ht.1
      dsimp [C]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; linarith)).2.1

/-- Convergence to zero of `log det (P n + ε • 1) - log det (Pbar n + ε • 1)` from spectral-norm
convergence `‖P n - Pbar n‖ → 0` and an eventual eigenvalue floor on `Pbar n + ε • 1`. -/
theorem tendsto_log_det_add_ridge_sub_of_tendsto [NeZero q] {ε μ : ℝ} (hμ : 0 < μ)
    {P Pbar : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hP : ∀ n, (P n).PosSemidef) (hPbar : ∀ n, (Pbar n).PosSemidef)
    (hbar : ∀ᶠ n in Filter.atTop, μ ≤ (hPbar n).isHermitian.minEigenvalue + ε)
    (hd : Filter.Tendsto (fun n ↦ Matrix.spectralNorm (P n - Pbar n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ Real.log (P n + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
      Real.log (Pbar n + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det) Filter.atTop (nhds 0) := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hd.const_mul ((q : ℝ) * (μ / 2)⁻¹))
  filter_upwards [hbar, hd.eventually (gt_mem_nhds (half_pos hμ))] with n hlo_bar hn_d
  rw [sub_zero, Real.norm_eq_abs]
  have hlo_P : μ / 2 ≤ (hP n).isHermitian.minEigenvalue + ε := by
    open scoped Matrix.Norms.L2Operator in
    have hw := (hP n).isHermitian.abs_minEigenvalue_sub_le_l2_opNorm (hPbar n).isHermitian
    rw [← Matrix.spectralNorm_eq_l2OpNorm] at hw
    linarith [(abs_le.mp hw).1]
  have hpd_P := (posDef_and_log_det_abs_le_of_eig_sandwich (hP n) (half_pos hμ) hlo_P
    (μMax := Matrix.spectralNorm (P n) + ε) le_rfl).1
  have hpd_bar := (posDef_and_log_det_abs_le_of_eig_sandwich (hPbar n) (half_pos hμ)
    (by linarith) (μMax := Matrix.spectralNorm (Pbar n) + ε) le_rfl).1
  simpa [add_sub_add_right_eq_sub] using abs_log_det_sub_le_spectralNorm hpd_P hpd_bar
    (spectralNorm_inv_segment_le_of_minEigenvalue (hP n) (hPbar n) (half_pos hμ) hlo_P
      (by linarith))

/-- Sequential stability of the empirical QML objective `qmlObj` at interior splits in `(0, 1)`. -/
theorem tendsto_qmlObj_sub_of_tendsto [NeZero q] {θ ε ν_bar : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hν_bar : ν_bar ∈ Set.Ioo 0 1) {ν : ℕ → ℝ}
    (hν : Filter.Tendsto ν Filter.atTop (nhds ν_bar)) :
    Filter.Tendsto (fun n ↦ qmlObj y ε n (ν n) - qmlObj y ε n ν_bar) Filter.atTop (nhds 0) := by
  set m := (spectralFloor y θ).toReal
  set M := (spectralCeiling y θ).toReal
  set W := (withinSeparation y θ).toReal
  have hmε : 0 < m + ε := pos_toReal_floor_add_ridge y hθ hM hε hreg
  have hev_bar := eventually_ridge_sandwich_zero_and_one y hθ hM hW hε hreg hν_bar
  have hlogA := tendsto_log_det_add_ridge_sub_of_tendsto (half_pos hmε)
    (fun n ↦ posSemidef_empSecondMoment y n 0 (ν n))
    (fun n ↦ posSemidef_empSecondMoment y n 0 ν_bar) (hev_bar.mono fun _ h ↦ h.1.1)
    (tendsto_spectralNorm_empSecondMoment_zero_sub y hθ hM hW hν_bar hν)
  have hlogB := tendsto_log_det_add_ridge_sub_of_tendsto (half_pos hmε)
    (fun n ↦ posSemidef_empSecondMoment y n (ν n) 1)
    (fun n ↦ posSemidef_empSecondMoment y n ν_bar 1) (hev_bar.mono fun _ h ↦ h.2.1)
    (tendsto_spectralNorm_empSecondMoment_one_sub y hθ hM hW hν_bar hν)
  set Clog := (q : ℝ) * max |Real.log (2 * (M + W + ε))| |Real.log ((m + ε) / 2)|
  have hthird : Filter.Tendsto (fun n ↦ (ν n - ν_bar) *
      (Real.log (empSecondMoment y n 0 ν_bar + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
        Real.log (empSecondMoment y n ν_bar 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det))
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hν0 : Filter.Tendsto (fun n ↦ |ν n - ν_bar| * (2 * Clog)) Filter.atTop (nhds 0) := by
      simpa using ((hν.sub (tendsto_const_nhds (x := ν_bar))).abs).mul_const (2 * Clog)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hν0
    filter_upwards [hev_bar] with n hbar
    rw [sub_zero, Real.norm_eq_abs, abs_mul]
    have hbA := (posDef_and_log_det_abs_le_of_eig_sandwich
      (posSemidef_empSecondMoment y n 0 ν_bar) (half_pos hmε) hbar.1.1 hbar.1.2.le).2.2
    have hbB := (posDef_and_log_det_abs_le_of_eig_sandwich
      (posSemidef_empSecondMoment y n ν_bar 1) (half_pos hmε) hbar.2.1 hbar.2.2.le).2.2
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by dsimp [Clog]; linarith))
      (abs_nonneg _)
  have hsum : Filter.Tendsto (fun n ↦
      ν n * (Real.log (empSecondMoment y n 0 (ν n) + ε • 1).det -
        Real.log (empSecondMoment y n 0 ν_bar + ε • 1).det) +
      (1 - ν n) * (Real.log (empSecondMoment y n (ν n) 1 + ε • 1).det -
        Real.log (empSecondMoment y n ν_bar 1 + ε • 1).det) +
      (ν n - ν_bar) * (Real.log (empSecondMoment y n 0 ν_bar + ε • 1).det -
        Real.log (empSecondMoment y n ν_bar 1 + ε • 1).det)) Filter.atTop (nhds 0) := by
    simpa using
      ((hν.mul hlogA).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hν).mul hlogB)).add hthird
  exact hsum.congr fun n ↦ by rw [qmlObj_def, qmlObj_def]; ring

/-! ### 5. Macroscopic Block Stability Near the Endpoints (`lem:endpoint_large_block`) -/

/-- Stability of the break-anchored right block `Σ̂_{θ:ν n}` as `fullGrid n ∋ ν n → 1`. -/
theorem tendsto_spectralNorm_empSecondMoment_theta_right_one {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n ↦ Matrix.spectralNorm (empSecondMoment y n θ (ν n) - empSecondMoment y n θ 1))
      Filter.atTop (nhds 0) :=
  tendsto_spectralNorm_empSecondMoment_right_moving y hθ hM hW hθ.1.le hθ.2 le_rfl
    (hgrid.mono fun n hn ↦ (fullGrid_subset_Ioo n hn).2.le) hν

/-- Stability of the break-anchored left block `Σ̂_{ν n:θ}` as `fullGrid n ∋ ν n → 0`. -/
theorem tendsto_spectralNorm_empSecondMoment_left_zero_theta {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ Matrix.spectralNorm (empSecondMoment y n (ν n) θ - empSecondMoment y n 0 θ))
      Filter.atTop (nhds 0) :=
  tendsto_spectralNorm_empSecondMoment_left_moving y hθ hM hW le_rfl hθ.1 hθ.2.le
    (hgrid.mono fun n hn ↦ (fullGrid_subset_Ioo n hn).1.le) hν

/-- Quantitative spectral-norm Lipschitz bound for `log det (Σ̂_{a:b} + ε • 1)` when `0 < ε`. -/
theorem abs_log_det_empSecondMoment_add_ridge_le (n : ℕ) (a₁ b₁ a₂ b₂ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    |Real.log (empSecondMoment y n a₁ b₁ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
        Real.log (empSecondMoment y n a₂ b₂ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det| ≤
      (q : ℝ) / ε *
        Matrix.spectralNorm (empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [Subsingleton.elim (empSecondMoment y n a₁ b₁) (empSecondMoment y n a₂ b₂)]
  · have : NeZero q := ⟨hq⟩
    have hP₁ := posSemidef_empSecondMoment y n a₁ b₁
    have hP₂ := posSemidef_empSecondMoment y n a₂ b₂
    have hlo₁ : ε ≤ hP₁.isHermitian.minEigenvalue + ε := by
      linarith [hP₁.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hP₁]
    have hlo₂ : ε ≤ hP₂.isHermitian.minEigenvalue + ε := by
      linarith [hP₂.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hP₂]
    have hbound := abs_log_det_sub_le_spectralNorm
      (empSecondMoment_add_ridge_posDef y n a₁ b₁ hε)
      (empSecondMoment_add_ridge_posDef y n a₂ b₂ hε)
      (spectralNorm_inv_segment_le_of_minEigenvalue hP₁ hP₂ hε hlo₁ hlo₂)
    simpa [div_eq_mul_inv, add_sub_add_right_eq_sub] using hbound

/-- Endpoint `log det` stability `|log det (Σ̂_{θ:ν n} + ε I) - log det (Σ̂_{θ:1} + ε I)| → 0`
as `fullGrid n ∋ ν n → 1` for `0 < ε`. -/
theorem tendsto_abs_log_det_empSecondMoment_theta_right_one {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 < ε) {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n ↦
        |Real.log (empSecondMoment y n θ (ν n) + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
          Real.log (empSecondMoment y n θ 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det|)
      Filter.atTop (nhds 0) := by
  have hup : Filter.Tendsto (fun n ↦ (q : ℝ) / ε *
      Matrix.spectralNorm (empSecondMoment y n θ (ν n) - empSecondMoment y n θ 1))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_spectralNorm_empSecondMoment_theta_right_one y hθ hM hW hgrid
      hν).const_mul ((q : ℝ) / ε)
  exact squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun n ↦ abs_log_det_empSecondMoment_add_ridge_le y n θ (ν n) θ 1 hε) hup

/-- Endpoint `log det` stability `|log det (Σ̂_{ν n:θ} + ε I) - log det (Σ̂_{0:θ} + ε I)| → 0`
as `fullGrid n ∋ ν n → 0` for `0 < ε`. -/
theorem tendsto_abs_log_det_empSecondMoment_left_zero_theta {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 < ε) {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦
        |Real.log (empSecondMoment y n (ν n) θ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
          Real.log (empSecondMoment y n 0 θ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det|)
      Filter.atTop (nhds 0) := by
  have hup : Filter.Tendsto (fun n ↦ (q : ℝ) / ε *
      Matrix.spectralNorm (empSecondMoment y n (ν n) θ - empSecondMoment y n 0 θ))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_spectralNorm_empSecondMoment_left_zero_theta y hθ hM hW hgrid
      hν).const_mul ((q : ℝ) / ε)
  exact squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun n ↦ abs_log_det_empSecondMoment_add_ridge_le y n (ν n) θ 0 θ hε) hup

end WindowStabilitySection

end Papers.arxiv_2609_12271
