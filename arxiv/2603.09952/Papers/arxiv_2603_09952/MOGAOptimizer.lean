module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihan Xu, Jiajin Li, Yiping Lu, "On the
   Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization
   and Hyperparameter Transfer", arXiv:2603.09952 (v1), https://arxiv.org/abs/2603.09952.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09952.RowColNorm
public import Papers.arxiv_2603_09952.WidthLipschitz

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# MOGA Optimizer, Width-Aware Scaling, and Rank-One Spectral Separation (`arXiv:2603.09952v1`)

Formalization of Section 2.4 (`\label{subsection:scaling}`, `template.tex` lines 2625–3005) of
`arXiv:2603.09952v1` under standard Lean axioms:

- **Mean-normalized operator-norm scaling**:
  exact identity `meanOpNorm p q D = (dIn ^ (1 / p) / dOut ^ (1 / q)) * opNorm p q D` across all
  `1 ≤ p, q ≤ ∞` (`meanOpNorm_eq_rpow_mul_opNorm`), specialized to `(1, mean) → (q, mean)`,
  `(p, mean) → ∞`, `(1, mean) → ∞` (Adam/SignSGD), and `(2, mean) → (2, mean)` (Muon), together
  with MOGA-scaled steepest-ascent and steepest-descent matrix operators (`mogaColDir`,
  `mogaRowDir`, `mogaSignDir`, `mogaMuonDir`).
- **Matrix-Operator-Geometry-Aware steepest descent**:
  polymorphic exponential moving average (`mogaEMA`) and Nesterov lookahead momentum
  (`mogaLookahead`), single-layer MOGA weight and bias updates (`mogaColWeightStep`,
  `mogaRowWeightStep`, `mogaBiasSignStep`, `meanVecDir`), and full-network iterative MOGA
  trajectories (`netSteepestRowDir`, `mogaRowNetStep`, `mogaRowTrajectory`).
- **Spectral condition vs. MOGA rank-one separation**:
  automatic satisfaction of the `(2, mean) → (2, mean)` spectral condition by `(1, mean) → ∞`
  SignSGD/Adam updates (`mogaSignDir_satisfies_spectral_condition`), contrasted with the explicit
  rank-one matrix family `rankOneRow3 d` satisfying `‖D‖_{(3, mean) → ∞} = 1` while
  `‖D‖_{(2, mean) → (2, mean)} = d ^ (1 / 6) → ∞` as `d → ∞`.

## Main declarations

- `meanOpNorm_eq_rpow_mul_opNorm`, `meanOpNorm_one_q_eq`, `meanOpNorm_p_top_eq`,
  `meanOpNorm_one_top_eq`, `meanOpNorm_two_two_eq`: Fact `\label{fact:mogascaling}`.
- `mogaColDir`, `mogaRowDir`, `mogaSignDir`, `mogaMuonDir`, `mogaMuonDir_square_eq_polarFactor`,
  `mogaColDir_steepest_ascent`, `neg_mogaColDir_steepest_descent`, `mogaRowDir_steepest_ascent`,
  `neg_mogaRowDir_steepest_descent`, `neg_mogaSignDir_steepest_descent`,
  `neg_mogaMuonDir_steepest_descent`, `muon_heuristic_lr_square_eq`: MOGA steepest-descent
  directions and learning-rate scaling rules.
- `mogaEMA`, `mogaLookahead`, `mogaColWeightStep`, `mogaRowWeightStep`, `mogaBiasSignStep`,
  `meanVecDir`, `netSteepestRowDir`, `mogaRowNetStep`, `mogaRowTrajectory`: Algorithm
  `\label{alg:scaled_normalization}`.
- `mogaSignDir_satisfies_spectral_condition`, `rankOneRow3`, `meanOpNorm_three_top_rankOneRow3`,
  `meanOpNorm_two_two_rankOneRow3`, `tendsto_meanOpNorm_two_two_rankOneRow3`,
  `exists_rankOneRow3_spectral_violation`: spectral-condition comparison and rank-one separation.

## Source correspondence

- `\label{fact:mogascaling}`: `meanOpNorm_eq_rpow_mul_opNorm`, `meanOpNorm_one_q_eq`,
  `meanOpNorm_p_top_eq`, `meanOpNorm_one_top_eq`, `meanOpNorm_two_two_eq`, `mogaColDir`,
  `mogaRowDir`, `mogaSignDir`, `mogaMuonDir`, `mogaColDir_steepest_ascent`,
  `neg_mogaColDir_steepest_descent`, `mogaRowDir_steepest_ascent`,
  `neg_mogaRowDir_steepest_descent`
- `\label{alg:scaled_normalization}`: `mogaEMA`, `mogaLookahead`, `mogaColWeightStep`,
  `mogaRowWeightStep`, `mogaBiasSignStep`, `meanVecDir`, `neg_meanVecDir_steepest_descent`,
  `netSteepestRowDir`, `norm_netSteepestRowDir_le`, `mogaRowNetStep`, `mogaRowTrajectory`
- `\label{subsection:scaling}` (spectral condition and rank-one example):
  `mogaSignDir_satisfies_spectral_condition`, `rankOneRow3`, `meanOpNorm_three_top_rankOneRow3`,
  `meanOpNorm_two_two_rankOneRow3`, `tendsto_meanOpNorm_two_two_rankOneRow3`,
  `exists_rankOneRow3_spectral_violation`, `muon_heuristic_lr_square_eq`

## Formalization Notes

By `meanOpNorm_two_two_eq`,
`‖D‖_{(2, mean) → (2, mean)} = √(dIn / dOut) * ‖D‖_{2 → 2}`, so normalizing a unit `2 → 2` polar
factor `G.polarFactor` to unit `(2, mean) → (2, mean)` norm multiplies by the reciprocal
`√(dOut / dIn)` (`mogaMuonDir`), matching `√(dOut / dIn) = 1` on square hidden layers `dOut = dIn`
(`mogaMuonDir_square_eq_polarFactor`) while `errata_inverted_muon_scaling_not_unit_ball` shows
`√(dIn / dOut) • G.polarFactor` has `(2, mean) → (2, mean)` norm `2 > 1` on `1 × 2` layers
(`template.tex` lines 2833, 2916, 2948). See `README.md#formalization-notes` and
`Papers/arxiv_2603_09952/Errata.lean`
for the reversed inequality display in `template.tex` line 2841.
-/

public section

open Filter Finset Matrix
open PaperLib.Matrix (polarFactor)
open scoped ENNReal Topology

namespace Papers.arxiv_2603_09952

/-! ### Mean-normalized operator-norm scaling -/

section MOGAScaling

private theorem opNorm_neg_eq (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) : opNorm p q (-D) = opNorm p q D := by
  rw [opNorm_def, toLpCLM_neg, norm_neg, ← opNorm_def]

private theorem opNorm_smul_of_nonneg (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (D : Matrix (Fin m) (Fin n) ℝ) :
    opNorm p q (c • D) = c * opNorm p q D := by
  rw [opNorm_def, toLpCLM_smul, norm_smul, Real.norm_of_nonneg hc, ← opNorm_def]

private theorem meanOpNorm_neg_eq (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) : meanOpNorm p q (-D) = meanOpNorm p q D := by
  rw [meanOpNorm_def, toMeanCLM_neg, norm_neg, ← meanOpNorm_def]

private theorem meanOpNorm_smul_of_nonneg (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (D : Matrix (Fin m) (Fin n) ℝ) :
    meanOpNorm p q (c • D) = c * meanOpNorm p q D := by
  rw [meanOpNorm_def, toMeanCLM_smul, norm_smul, Real.norm_of_nonneg hc, ← meanOpNorm_def]

/-- Exact width-scaling identity between the `(p, mean) → (q, mean)` and classical `p → q` matrix
operator norms for `1 ≤ p, q ≤ ∞` and positive layer dimensions `dOut, dIn`:
`‖D‖_{(p, mean) → (q, mean)} = (dIn ^ (1 / p) / dOut ^ (1 / q)) * ‖D‖_{p → q}`. -/
theorem meanOpNorm_eq_rpow_mul_opNorm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn] (D : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm p q D =
      ((dIn : ℝ) ^ (1 / p.toReal) / (dOut : ℝ) ^ (1 / q.toReal)) * opNorm p q D := by
  have hdOut : (0 : ℝ) < dOut := Nat.cast_pos.mpr (NeZero.pos dOut)
  have hdIn : (0 : ℝ) < dIn := Nat.cast_pos.mpr (NeZero.pos dIn)
  set a : ℝ := (dIn : ℝ) ^ (1 / p.toReal)
  set b : ℝ := (dOut : ℝ) ^ (1 / q.toReal)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hdIn _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hdOut _
  have hdiv_pos : 0 < a / b := div_pos ha_pos hb_pos
  have hb_inv : (dOut : ℝ) ^ (-(q.toReal)⁻¹) = b⁻¹ := by
    simp only [b, one_div, Real.rpow_neg hdOut.le]
  have ha_inv : (dIn : ℝ) ^ (-(p.toReal)⁻¹) = a⁻¹ := by
    simp only [a, one_div, Real.rpow_neg hdIn.le]
  apply le_antisymm
  · refine meanOpNorm_le_of_forall p q D
      (mul_nonneg hdiv_pos.le (opNorm_nonneg p q D)) fun x ↦ ?_
    rw [norm_toMeanLp_eq_mul_piLp, hb_inv]
    calc b⁻¹ * ‖WithLp.toLp q (D *ᵥ x)‖
        ≤ b⁻¹ * (opNorm p q D * ‖WithLp.toLp p x‖) :=
          mul_le_mul_of_nonneg_left (opNorm_mul_vec_le p q D x) (inv_nonneg.mpr hb_pos.le)
      _ = b⁻¹ * (opNorm p q D * (a * ‖toMeanLp p x‖)) := by
          rw [norm_piLp_eq_rpow_mul_meanLp (p := p) x]
      _ = a / b * opNorm p q D * ‖toMeanLp p x‖ := by ring
  · rw [← le_div_iff₀' hdiv_pos]
    refine opNorm_le_of_forall p q D
      (div_nonneg (meanOpNorm_nonneg p q D) hdiv_pos.le) fun x ↦ ?_
    rw [norm_piLp_eq_rpow_mul_meanLp (p := q) (D *ᵥ x)]
    calc b * ‖toMeanLp q (D *ᵥ x)‖
        ≤ b * (meanOpNorm p q D * ‖toMeanLp p x‖) :=
          mul_le_mul_of_nonneg_left (meanOpNorm_mul_vec_le p q D x) hb_pos.le
      _ = b * (meanOpNorm p q D * (a⁻¹ * ‖WithLp.toLp p x‖)) := by
          rw [norm_toMeanLp_eq_mul_piLp, ha_inv]
      _ = meanOpNorm p q D / (a / b) * ‖WithLp.toLp p x‖ := by
          field_simp [ha_pos.ne', hb_pos.ne']

/-- Specialization of mean-normalized operator-norm scaling to `(1, mean) → (q, mean)`:
`‖D‖_{(1, mean) → (q, mean)} = (dIn / dOut ^ (1 / q)) * ‖D‖_{1 → q}`. -/
theorem meanOpNorm_one_q_eq (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn] (D : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm 1 q D = ((dIn : ℝ) / (dOut : ℝ) ^ (1 / q.toReal)) * opNorm 1 q D := by
  rw [meanOpNorm_eq_rpow_mul_opNorm]
  simp

/-- Specialization of mean-normalized operator-norm scaling to `(p, mean) → ∞`:
`‖D‖_{(p, mean) → ∞} = dIn ^ (1 / p) * ‖D‖_{p → ∞}`. -/
theorem meanOpNorm_p_top_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {dOut dIn : ℕ} [NeZero dIn] (D : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm p ⊤ D = (dIn : ℝ) ^ (1 / p.toReal) * opNorm p ⊤ D := by
  rcases eq_or_ne dOut 0 with rfl | hdOut
  · have h1 : toMeanCLM p ⊤ D = 0 := by ext x i; exact Fin.elim0 i
    have h2 : toLpCLM p ⊤ D = 0 := by ext x i; exact Fin.elim0 i
    rw [meanOpNorm_def, opNorm_def, h1, h2, norm_zero, norm_zero, mul_zero]
  · have : NeZero dOut := ⟨hdOut⟩
    rw [meanOpNorm_eq_rpow_mul_opNorm]
    simp

/-- Specialization of mean-normalized operator-norm scaling to `(1, mean) → ∞` (Adam/SignSGD):
`‖D‖_{(1, mean) → ∞} = dIn * ‖D‖_{1 → ∞}`. -/
theorem meanOpNorm_one_top_eq {dOut dIn : ℕ} [NeZero dIn]
    (D : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm 1 ⊤ D = (dIn : ℝ) * opNorm 1 ⊤ D := by
  rw [meanOpNorm_p_top_eq]
  simp

/-- Specialization of mean-normalized operator-norm scaling to `(2, mean) → (2, mean)` (Muon):
`‖D‖_{(2, mean) → (2, mean)} = √(dIn / dOut) * ‖D‖_{2 → 2}`. -/
theorem meanOpNorm_two_two_eq {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn]
    (D : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm 2 2 D = Real.sqrt ((dIn : ℝ) / (dOut : ℝ)) * opNorm 2 2 D := by
  rw [meanOpNorm_eq_rpow_mul_opNorm]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_div (Nat.cast_nonneg dIn)]

/-- Unit-ball equivalence between `(2, mean) → (2, mean)` and classical spectral norm `2 → 2`:
`‖D‖_{(2, mean) → (2, mean)} ≤ 1` if and only if `‖D‖_{2 → 2} ≤ √(dOut / dIn)`. -/
theorem meanOpNorm_two_two_le_one_iff {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn]
    (D : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm 2 2 D ≤ 1 ↔ opNorm 2 2 D ≤ Real.sqrt ((dOut : ℝ) / (dIn : ℝ)) := by
  have hdOut : (0 : ℝ) < dOut := Nat.cast_pos.mpr (NeZero.pos dOut)
  have hdIn : (0 : ℝ) < dIn := Nat.cast_pos.mpr (NeZero.pos dIn)
  have hs_pos : 0 < Real.sqrt ((dIn : ℝ) / (dOut : ℝ)) := Real.sqrt_pos.mpr (div_pos hdIn hdOut)
  have hinv : (Real.sqrt ((dIn : ℝ) / (dOut : ℝ)))⁻¹ = Real.sqrt ((dOut : ℝ) / (dIn : ℝ)) := by
    rw [Real.sqrt_div hdIn.le, Real.sqrt_div hdOut.le, inv_div]
  rw [meanOpNorm_two_two_eq, ← le_div_iff₀' hs_pos, one_div, hinv]

private theorem rescaled_meanOpNorm_le_one {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {m n : ℕ} {α c : ℝ} (hc : 0 ≤ c) (hcancel : c * α = 1)
    (hscale : ∀ A : Matrix (Fin m) (Fin n) ℝ, meanOpNorm p q A = α * opNorm p q A)
    {U : Matrix (Fin m) (Fin n) ℝ} (hU : opNorm p q U ≤ 1) :
    meanOpNorm p q (c • U) ≤ 1 := by
  rw [meanOpNorm_smul_of_nonneg p q hc, hscale U, ← mul_assoc, hcancel, one_mul]
  exact hU

private theorem rescaled_steepest_ascent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {m n : ℕ} {α c : ℝ} (hα : 0 < α) (hc : c = α⁻¹)
    (hscale : ∀ A : Matrix (Fin m) (Fin n) ℝ, meanOpNorm p q A = α * opNorm p q A)
    {G U D : Matrix (Fin m) (Fin n) ℝ}
    (hasc : ∀ B : Matrix (Fin m) (Fin n) ℝ,
      opNorm p q B ≤ 1 → Matrix.frobInner G B ≤ Matrix.frobInner G U)
    (hD : meanOpNorm p q D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (c • U) := by
  have hαD : opNorm p q (α • D) ≤ 1 := by
    rw [opNorm_smul_of_nonneg p q hα.le, ← hscale D]
    exact hD
  have h1 := hasc (α • D) hαD
  rw [Matrix.frobInner_smul_right] at h1
  rw [hc, Matrix.frobInner_smul_right]
  calc Matrix.frobInner G D
      = α⁻¹ * (α * Matrix.frobInner G D) := by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    _ ≤ α⁻¹ * Matrix.frobInner G U := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα.le)

/-- MOGA-scaled column-wise steepest-ascent matrix operator
`(dOut ^ (1 / q) / dIn) • colnorm q G` for the `(1, mean) → (q, mean)` geometry. -/
noncomputable def mogaColDir (q : ℝ) {dOut dIn : ℕ}
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) : Matrix (Fin dOut) (Fin dIn) ℝ :=
  ((dOut : ℝ) ^ (1 / q) / (dIn : ℝ)) • colnorm q G

theorem mogaColDir_def (q : ℝ) {dOut dIn : ℕ} (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    mogaColDir q G = ((dOut : ℝ) ^ (1 / q) / (dIn : ℝ)) • colnorm q G := by rfl

@[simp]
theorem mogaColDir_apply (q : ℝ) {dOut dIn : ℕ} (G : Matrix (Fin dOut) (Fin dIn) ℝ)
    (i : Fin dOut) (j : Fin dIn) :
    mogaColDir q G i j = ((dOut : ℝ) ^ (1 / q) / (dIn : ℝ)) * colnorm q G i j := by rfl

/-- Unit-ball membership of `mogaColDir q G` under `‖·‖_{(1, mean) → (q, mean)}` for `1 < q`. -/
theorem meanOpNorm_one_q_mogaColDir_le {q : ℝ} (hq : 1 < q)
    {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn] (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    meanOpNorm 1 (ENNReal.ofReal q) (mogaColDir q G) ≤ 1 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  have hdOut : (0 : ℝ) < dOut := Nat.cast_pos.mpr (NeZero.pos dOut)
  have hdIn : (0 : ℝ) < dIn := Nat.cast_pos.mpr (NeZero.pos dIn)
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal (zero_le_one.trans hq.le)
  rw [mogaColDir_def]
  exact rescaled_meanOpNorm_le_one (α := (dIn : ℝ) / (dOut : ℝ) ^ (1 / q))
    (div_nonneg (Real.rpow_nonneg hdOut.le _) hdIn.le)
    (by field_simp [hdIn.ne', (Real.rpow_pos_of_pos hdOut (1 / q)).ne'])
    (fun A ↦ by rw [meanOpNorm_one_q_eq, hq_real]) (opNorm_one_q_colnorm_le hq G)

theorem meanOpNorm_one_q_neg_mogaColDir_le {q : ℝ} (hq : 1 < q)
    {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn] (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    meanOpNorm 1 (ENNReal.ofReal q) (-mogaColDir q G) ≤ 1 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  dsimp only
  rw [meanOpNorm_neg_eq]
  exact meanOpNorm_one_q_mogaColDir_le hq G

/-- Steepest-ascent optimality of `mogaColDir q G` over the unit `(1, mean) → (q, mean)` ball for
`1 < q`. -/
theorem mogaColDir_steepest_ascent (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn] (G D : Matrix (Fin dOut) (Fin dIn) ℝ)
    (hD : meanOpNorm 1 (ENNReal.ofReal q) D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (mogaColDir q G) := by
  have hdOut : (0 : ℝ) < dOut := Nat.cast_pos.mpr (NeZero.pos dOut)
  have hdIn : (0 : ℝ) < dIn := Nat.cast_pos.mpr (NeZero.pos dIn)
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal (zero_le_one.trans hq.le)
  rw [mogaColDir_def]
  exact rescaled_steepest_ascent (div_pos hdIn (Real.rpow_pos_of_pos hdOut _)) (inv_div _ _).symm
    (fun A ↦ by rw [meanOpNorm_one_q_eq, hq_real]) (colnorm_steepest_ascent q hq G) hD

/-- Steepest-descent optimality of `-mogaColDir q G` over the unit `(1, mean) → (q, mean)` ball
for `1 < q`. -/
theorem neg_mogaColDir_steepest_descent (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn] (G D : Matrix (Fin dOut) (Fin dIn) ℝ)
    (hD : meanOpNorm 1 (ENNReal.ofReal q) D ≤ 1) :
    Matrix.frobInner G (-mogaColDir q G) ≤ Matrix.frobInner G D := by
  have h1 := mogaColDir_steepest_ascent q hq G (-D) (by rwa [meanOpNorm_neg_eq])
  rw [Matrix.frobInner_neg_right] at h1 ⊢
  linarith

/-- MOGA-scaled row-wise steepest-ascent matrix operator `(1 / dIn ^ (1 / p)) • rownorm p G` for
the `(p, mean) → ∞` geometry. -/
noncomputable def mogaRowDir (p : ℝ) {dOut dIn : ℕ}
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) : Matrix (Fin dOut) (Fin dIn) ℝ :=
  (1 / (dIn : ℝ) ^ (1 / p)) • rownorm p G

theorem mogaRowDir_def (p : ℝ) {dOut dIn : ℕ} (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    mogaRowDir p G = (1 / (dIn : ℝ) ^ (1 / p)) • rownorm p G := by rfl

@[simp]
theorem mogaRowDir_apply (p : ℝ) {dOut dIn : ℕ} (G : Matrix (Fin dOut) (Fin dIn) ℝ)
    (i : Fin dOut) (j : Fin dIn) :
    mogaRowDir p G i j = (1 / (dIn : ℝ) ^ (1 / p)) * rownorm p G i j := by rfl

/-- Unit-ball membership of `mogaRowDir p G` under `‖·‖_{(p, mean) → ∞}` for `1 ≤ p`. -/
theorem meanOpNorm_p_top_mogaRowDir_le {p : ℝ} (hp : 1 ≤ p)
    {dOut dIn : ℕ} [NeZero dIn] (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    meanOpNorm (ENNReal.ofReal p) ⊤ (mogaRowDir p G) ≤ 1 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hdIn : (0 : ℝ) < dIn := Nat.cast_pos.mpr (NeZero.pos dIn)
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  have hr_pos : 0 < (dIn : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hdIn _
  rw [mogaRowDir_def]
  exact rescaled_meanOpNorm_le_one (one_div_nonneg.mpr hr_pos.le) (one_div_mul_cancel hr_pos.ne')
    (fun A ↦ by rw [meanOpNorm_p_top_eq, hp_real]) (opNorm_p_top_rownorm_le hp G)

theorem meanOpNorm_p_top_neg_mogaRowDir_le {p : ℝ} (hp : 1 ≤ p)
    {dOut dIn : ℕ} [NeZero dIn] (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    meanOpNorm (ENNReal.ofReal p) ⊤ (-mogaRowDir p G) ≤ 1 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  dsimp only
  rw [meanOpNorm_neg_eq]
  exact meanOpNorm_p_top_mogaRowDir_le hp G

/-- Steepest-ascent optimality of `mogaRowDir p G` over the unit `(p, mean) → ∞` ball for
`1 ≤ p`. -/
theorem mogaRowDir_steepest_ascent (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {dOut dIn : ℕ} [NeZero dIn] (G D : Matrix (Fin dOut) (Fin dIn) ℝ)
    (hD : meanOpNorm (ENNReal.ofReal p) ⊤ D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (mogaRowDir p G) := by
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mp Fact.out
  have hdIn : (0 : ℝ) < dIn := Nat.cast_pos.mpr (NeZero.pos dIn)
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  rw [mogaRowDir_def]
  exact rescaled_steepest_ascent (Real.rpow_pos_of_pos hdIn _) (one_div _)
    (fun A ↦ by rw [meanOpNorm_p_top_eq, hp_real]) (rownorm_steepest_ascent p G) hD

/-- Steepest-descent optimality of `-mogaRowDir p G` over the unit `(p, mean) → ∞` ball for
`1 ≤ p`. -/
theorem neg_mogaRowDir_steepest_descent (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {dOut dIn : ℕ} [NeZero dIn] (G D : Matrix (Fin dOut) (Fin dIn) ℝ)
    (hD : meanOpNorm (ENNReal.ofReal p) ⊤ D ≤ 1) :
    Matrix.frobInner G (-mogaRowDir p G) ≤ Matrix.frobInner G D := by
  have h1 := mogaRowDir_steepest_ascent p G (-D) (by rwa [meanOpNorm_neg_eq])
  rw [Matrix.frobInner_neg_right] at h1 ⊢
  linarith

/-- MOGA-scaled SignSGD / Adam matrix direction `(1 / dIn) • signEntrywise G` for the
`(1, mean) → ∞` geometry, recovering the `1 / dIn` width scaling. -/
noncomputable def mogaSignDir {dOut dIn : ℕ}
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) : Matrix (Fin dOut) (Fin dIn) ℝ :=
  (1 / (dIn : ℝ)) • signEntrywise G

theorem mogaSignDir_def {dOut dIn : ℕ} (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    mogaSignDir G = (1 / (dIn : ℝ)) • signEntrywise G := by rfl

@[simp]
theorem mogaSignDir_apply {dOut dIn : ℕ} (G : Matrix (Fin dOut) (Fin dIn) ℝ)
    (i : Fin dOut) (j : Fin dIn) :
    mogaSignDir G i j = (1 / (dIn : ℝ)) * Real.sign (G i j) := by
  simp [mogaSignDir_def]

/-- At `p = 1`, row-normalized MOGA coincides identically with `mogaSignDir`. -/
theorem mogaRowDir_one_eq_mogaSignDir {dOut dIn : ℕ} (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    mogaRowDir 1 G = mogaSignDir G := by
  ext i j
  rw [mogaRowDir_apply, mogaSignDir_apply, rownorm_apply]
  simp

/-- Unit-ball membership of `-mogaSignDir G` under `‖·‖_{(1, mean) → ∞}`. -/
theorem meanOpNorm_one_top_neg_mogaSignDir_le {dOut dIn : ℕ} [NeZero dIn]
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm 1 ⊤ (-mogaSignDir G) ≤ 1 := by
  have hdIn : (0 : ℝ) < dIn := Nat.cast_pos.mpr (NeZero.pos dIn)
  rw [meanOpNorm_neg_eq, mogaSignDir_def]
  exact rescaled_meanOpNorm_le_one (one_div_nonneg.mpr hdIn.le) (one_div_mul_cancel hdIn.ne')
    meanOpNorm_one_top_eq (by rw [← opNorm_neg_eq]; exact opNorm_one_top_neg_signEntrywise_le G)

theorem meanOpNorm_one_top_mogaSignDir_le {dOut dIn : ℕ} [NeZero dIn]
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm 1 ⊤ (mogaSignDir G) ≤ 1 := by
  rw [← meanOpNorm_neg_eq]
  exact meanOpNorm_one_top_neg_mogaSignDir_le G

/-- Steepest-descent optimality of `-mogaSignDir G` over the unit `(1, mean) → ∞` ball. -/
theorem neg_mogaSignDir_steepest_descent {dOut dIn : ℕ} [NeZero dIn]
    (G D : Matrix (Fin dOut) (Fin dIn) ℝ) (hD : meanOpNorm 1 ⊤ D ≤ 1) :
    Matrix.frobInner G (-mogaSignDir G) ≤ Matrix.frobInner G D := by
  have h1 : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 1) := ⟨by simp⟩
  have hD' : meanOpNorm (ENNReal.ofReal 1) ⊤ D ≤ 1 := by simpa using hD
  simpa [mogaRowDir_one_eq_mogaSignDir] using neg_mogaRowDir_steepest_descent 1 G D hD'

/-- Steepest-ascent optimality of `mogaSignDir G` over the unit `(1, mean) → ∞` ball. -/
theorem mogaSignDir_steepest_ascent {dOut dIn : ℕ} [NeZero dIn]
    (G D : Matrix (Fin dOut) (Fin dIn) ℝ) (hD : meanOpNorm 1 ⊤ D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (mogaSignDir G) := by
  have h1 := neg_mogaSignDir_steepest_descent G (-D) (by rwa [meanOpNorm_neg_eq])
  rw [Matrix.frobInner_neg_right, Matrix.frobInner_neg_right] at h1
  linarith

/-- MOGA-scaled spectral Muon matrix direction `√(dOut / dIn) • G.polarFactor` for the
`(2, mean) → (2, mean)` geometry. -/
noncomputable def mogaMuonDir {dOut dIn : ℕ}
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) : Matrix (Fin dOut) (Fin dIn) ℝ :=
  Real.sqrt ((dOut : ℝ) / (dIn : ℝ)) • polarFactor G

theorem mogaMuonDir_def {dOut dIn : ℕ} (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    mogaMuonDir G = Real.sqrt ((dOut : ℝ) / (dIn : ℝ)) • polarFactor G := by rfl

@[simp]
theorem mogaMuonDir_apply {dOut dIn : ℕ} (G : Matrix (Fin dOut) (Fin dIn) ℝ)
    (i : Fin dOut) (j : Fin dIn) :
    mogaMuonDir G i j = Real.sqrt ((dOut : ℝ) / (dIn : ℝ)) * polarFactor G i j := by rfl

/-- On square hidden layers `dOut = dIn = w`, `mogaMuonDir G` equals `G.polarFactor`. -/
theorem mogaMuonDir_square_eq_polarFactor {w : ℕ} [NeZero w]
    (G : Matrix (Fin w) (Fin w) ℝ) :
    mogaMuonDir G = polarFactor G := by
  have hw : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne w)
  rw [mogaMuonDir_def, div_self hw, Real.sqrt_one, one_smul]

/-- Unit-ball membership of `-mogaMuonDir G` under `‖·‖_{(2, mean) → (2, mean)}`. -/
theorem meanOpNorm_two_two_neg_mogaMuonDir_le {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn]
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm 2 2 (-mogaMuonDir G) ≤ 1 := by
  rw [meanOpNorm_neg_eq, meanOpNorm_two_two_le_one_iff, mogaMuonDir_def,
    opNorm_smul_of_nonneg _ _ (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (opNorm_two_two_polarFactor_le G)

theorem meanOpNorm_two_two_mogaMuonDir_le {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn]
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm 2 2 (mogaMuonDir G) ≤ 1 := by
  rw [← meanOpNorm_neg_eq]
  exact meanOpNorm_two_two_neg_mogaMuonDir_le G

/-- Steepest-ascent optimality of `mogaMuonDir G` over the unit `(2, mean) → (2, mean)` ball. -/
theorem mogaMuonDir_steepest_ascent {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn]
    (G D : Matrix (Fin dOut) (Fin dIn) ℝ) (hD : meanOpNorm 2 2 D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (mogaMuonDir G) := by
  have hdOut : (0 : ℝ) < dOut := Nat.cast_pos.mpr (NeZero.pos dOut)
  have hdIn : (0 : ℝ) < dIn := Nat.cast_pos.mpr (NeZero.pos dIn)
  rw [mogaMuonDir_def]
  exact rescaled_steepest_ascent (Real.sqrt_pos.mpr (div_pos hdIn hdOut))
    (by rw [Real.sqrt_div hdIn.le, Real.sqrt_div hdOut.le, inv_div])
    meanOpNorm_two_two_eq (polarFactor_steepest_ascent G) hD

/-- Steepest-descent optimality of `-mogaMuonDir G` over the unit `(2, mean) → (2, mean)` ball. -/
theorem neg_mogaMuonDir_steepest_descent {dOut dIn : ℕ} [NeZero dOut] [NeZero dIn]
    (G D : Matrix (Fin dOut) (Fin dIn) ℝ) (hD : meanOpNorm 2 2 D ≤ 1) :
    Matrix.frobInner G (-mogaMuonDir G) ≤ Matrix.frobInner G D := by
  have h1 := mogaMuonDir_steepest_ascent G (-D) (by rwa [meanOpNorm_neg_eq])
  rw [Matrix.frobInner_neg_right] at h1 ⊢
  linarith

/-- Concrete non-square witness (`dOut = 1`, `dIn = 2`) showing that multiplying `G.polarFactor`
by `√(dIn / dOut)` rather than the reciprocal `√(dOut / dIn)` yields `(2, mean) → (2, mean)` norm
`2 > 1`. -/
theorem errata_inverted_muon_scaling_not_unit_ball :
    ∃ G : Matrix (Fin 1) (Fin 2) ℝ,
      meanOpNorm 2 2 (Real.sqrt ((2 : ℝ) / (1 : ℝ)) • polarFactor G) = 2 ∧
      ¬ (meanOpNorm 2 2 (Real.sqrt ((2 : ℝ) / (1 : ℝ)) • polarFactor G) ≤ 1) := by
  let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
  have hG_op : opNorm 2 2 G ≤ 1 := by
    refine opNorm_le_of_forall 2 2 G zero_le_one fun x ↦ ?_
    rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    have h0 : (G *ᵥ x) 0 = x 0 := by simp [G, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, h0]
    linarith [sq_nonneg |x 1|]
  have hasc : 1 ≤ Matrix.frobInner G (polarFactor G) := by
    have h := polarFactor_steepest_ascent G G hG_op
    rw [Matrix.frobInner_eq_sum] at h
    simpa [G] using h
  have hS_op : opNorm 2 2 (polarFactor G) = 1 := by
    apply le_antisymm (opNorm_two_two_polarFactor_le G)
    have hx := opNorm_mul_vec_le 2 2 (polarFactor G) (Pi.single 0 (1 : ℝ))
    have hp1 : ‖WithLp.toLp 2 (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp
    have hp2 : |(polarFactor G *ᵥ Pi.single 0 (1 : ℝ)) 0| ≤
        ‖WithLp.toLp 2 (polarFactor G *ᵥ Pi.single 0 (1 : ℝ))‖ := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
    have hfS : Matrix.frobInner G (polarFactor G) = polarFactor G 0 0 := by
      rw [Matrix.frobInner_eq_sum]; simp [G]
    have hmul0 : (polarFactor G *ᵥ Pi.single 0 (1 : ℝ)) 0 = polarFactor G 0 0 := by
      simp [Matrix.mulVec_single]
    rw [hp1, mul_one] at hx
    rw [hmul0, ← hfS] at hp2
    exact hasc.trans ((le_abs_self _).trans (hp2.trans hx))
  have heq : meanOpNorm 2 2 (Real.sqrt ((2 : ℝ) / (1 : ℝ)) • polarFactor G) = 2 := by
    rw [meanOpNorm_smul_of_nonneg _ _ (Real.sqrt_nonneg _), meanOpNorm_two_two_eq]
    simp only [Nat.cast_ofNat, Nat.cast_one, hS_op, mul_one]
    rw [← Real.sqrt_mul (by norm_num), show (2 / 1 * (2 / 1) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact ⟨G, heq, by linarith⟩

/-- On a square hidden layer of width `w > 0`, multiplying a `c / w` AdamW step size by
`√(max w w)` yields `c / √w`. -/
theorem muon_heuristic_lr_square_eq {w : ℕ} [NeZero w] (c : ℝ) :
    Real.sqrt (max (w : ℝ) (w : ℝ)) * (c / (w : ℝ)) = c / Real.sqrt (w : ℝ) := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (NeZero.pos w)
  have hsqrt_ne : Real.sqrt (w : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
  rw [max_self]
  calc Real.sqrt (w : ℝ) * (c / (w : ℝ))
      = Real.sqrt (w : ℝ) * (c / (Real.sqrt (w : ℝ) * Real.sqrt (w : ℝ))) := by
        rw [Real.mul_self_sqrt hw_pos.le]
    _ = c / Real.sqrt (w : ℝ) := by field_simp [hsqrt_ne]

end MOGAScaling

/-! ### MOGA momentum, block updates, and trajectory -/

section MOGAAlgorithm

/-- Exponential moving average momentum update `β₁ • M + (1 - β₁) • G`. -/
def mogaEMA {E : Type*} [AddCommGroup E] [Module ℝ E] (β₁ : ℝ) (M G : E) : E :=
  β₁ • M + (1 - β₁) • G

theorem mogaEMA_def {E : Type*} [AddCommGroup E] [Module ℝ E] (β₁ : ℝ) :
    mogaEMA (E := E) β₁ = fun M G ↦ β₁ • M + (1 - β₁) • G := by rfl

@[simp]
theorem mogaEMA_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (β₁ : ℝ) (M G : E) :
    mogaEMA β₁ M G = β₁ • M + (1 - β₁) • G := by rfl

/-- Convex-combination norm bound for `mogaEMA` when `0 ≤ β₁ ≤ 1`. -/
theorem norm_mogaEMA_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {β₁ : ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ ≤ 1) (M G : E) :
    ‖mogaEMA β₁ M G‖ ≤ β₁ * ‖M‖ + (1 - β₁) * ‖G‖ := by
  rw [mogaEMA_apply]
  calc ‖β₁ • M + (1 - β₁) • G‖
      ≤ ‖β₁ • M‖ + ‖(1 - β₁) • G‖ := norm_add_le _ _
    _ = β₁ * ‖M‖ + (1 - β₁) * ‖G‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₀,
          Real.norm_of_nonneg (sub_nonneg.mpr hβ₁)]

/-- Lookahead (Nesterov-type) momentum update `β₂ • M + (1 - β₂) • G`. -/
def mogaLookahead {E : Type*} [AddCommGroup E] [Module ℝ E] (β₂ : ℝ) (M G : E) : E :=
  β₂ • M + (1 - β₂) • G

theorem mogaLookahead_def {E : Type*} [AddCommGroup E] [Module ℝ E] (β₂ : ℝ) :
    mogaLookahead (E := E) β₂ = fun M G ↦ β₂ • M + (1 - β₂) • G := by rfl

@[simp]
theorem mogaLookahead_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (β₂ : ℝ) (M G : E) :
    mogaLookahead β₂ M G = β₂ • M + (1 - β₂) • G := by rfl

/-- Convex-combination norm bound for `mogaLookahead` when `0 ≤ β₂ ≤ 1`. -/
theorem norm_mogaLookahead_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {β₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (M G : E) :
    ‖mogaLookahead β₂ M G‖ ≤ β₂ * ‖M‖ + (1 - β₂) * ‖G‖ := by
  simpa using norm_mogaEMA_le hβ₀ hβ₁ M G

/-- Single-layer MOGA column-normalized weight step `W - η • mogaColDir q Mtilde` under
`(1, mean) → (q, mean)` geometry. -/
noncomputable def mogaColWeightStep (η q : ℝ) {dOut dIn : ℕ}
    (W Mtilde : Matrix (Fin dOut) (Fin dIn) ℝ) : Matrix (Fin dOut) (Fin dIn) ℝ :=
  W - η • mogaColDir q Mtilde

theorem mogaColWeightStep_def (η q : ℝ) {dOut dIn : ℕ}
    (W Mtilde : Matrix (Fin dOut) (Fin dIn) ℝ) :
    mogaColWeightStep η q W Mtilde = W - η • mogaColDir q Mtilde := by rfl

@[simp]
theorem mogaColWeightStep_apply (η q : ℝ) {dOut dIn : ℕ}
    (W Mtilde : Matrix (Fin dOut) (Fin dIn) ℝ) (i : Fin dOut) (j : Fin dIn) :
    mogaColWeightStep η q W Mtilde i j = W i j - η * mogaColDir q Mtilde i j := by rfl

/-- Single-layer MOGA row-normalized weight step `W - η • mogaRowDir p Mtilde` under
`(p, mean) → ∞` geometry. -/
noncomputable def mogaRowWeightStep (η p : ℝ) {dOut dIn : ℕ}
    (W Mtilde : Matrix (Fin dOut) (Fin dIn) ℝ) : Matrix (Fin dOut) (Fin dIn) ℝ :=
  W - η • mogaRowDir p Mtilde

theorem mogaRowWeightStep_def (η p : ℝ) {dOut dIn : ℕ}
    (W Mtilde : Matrix (Fin dOut) (Fin dIn) ℝ) :
    mogaRowWeightStep η p W Mtilde = W - η • mogaRowDir p Mtilde := by rfl

@[simp]
theorem mogaRowWeightStep_apply (η p : ℝ) {dOut dIn : ℕ}
    (W Mtilde : Matrix (Fin dOut) (Fin dIn) ℝ) (i : Fin dOut) (j : Fin dIn) :
    mogaRowWeightStep η p W Mtilde i j = W i j - η * mogaRowDir p Mtilde i j := by rfl

/-- Single-layer MOGA coordinatewise-sign bias step `b - η • signVec mtilde` under `‖·‖_∞`. -/
noncomputable def mogaBiasSignStep (η : ℝ) {n : ℕ} (b mtilde : Fin n → ℝ) : Fin n → ℝ :=
  b - η • signVec mtilde

theorem mogaBiasSignStep_def (η : ℝ) {n : ℕ} (b mtilde : Fin n → ℝ) :
    mogaBiasSignStep η b mtilde = b - η • signVec mtilde := by rfl

@[simp]
theorem mogaBiasSignStep_apply (η : ℝ) {n : ℕ} (b mtilde : Fin n → ℝ) (i : Fin n) :
    mogaBiasSignStep η b mtilde i = b i - η * Real.sign (mtilde i) := by
  simp [mogaBiasSignStep_def]

private theorem mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos, abs_of_pos hpos]

private theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos]

/-- Unit `ℓ_∞`-ball membership of `-signVec g`. -/
theorem norm_neg_signVec_top_le {n : ℕ} (g : Fin n → ℝ) :
    ‖WithLp.toLp ⊤ (-signVec g)‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : (WithLp.toLp (p := ⊤) (-signVec g) : PiLp ⊤ (fun _ : Fin 0 ↦ ℝ)) = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact zero_le_one
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    simpa [signVec_apply] using abs_sign_le_one (g i)

/-- Steepest-descent optimality of `-signVec g` over the unit `ℓ_∞` ball. -/
theorem neg_signVec_steepest_descent {n : ℕ} (g v : Fin n → ℝ)
    (hv : ‖WithLp.toLp ⊤ v‖ ≤ 1) :
    dotProduct g (-signVec g) ≤ dotProduct g v := by
  simp only [dotProduct, Pi.neg_apply, signVec_apply, mul_neg, Finset.sum_neg_distrib]
  rw [neg_le_iff_add_nonneg, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hle : |v i| ≤ ‖WithLp.toLp (p := ⊤) v‖ := by
    simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) v) i
  have hvi : |v i| ≤ 1 := hle.trans hv
  have h1 : -(g i * v i) ≤ |g i| := by
    calc -(g i * v i)
        ≤ |g i * v i| := neg_le_abs _
      _ = |g i| * |v i| := abs_mul _ _
      _ ≤ |g i| * 1 := mul_le_mul_of_nonneg_left hvi (abs_nonneg _)
      _ = |g i| := mul_one _
  rw [mul_sign_self]
  linarith

/-- Steepest-ascent vector operator under the `(q, mean)` norm (`1 < q`):
`(meanVecDir q g)_i = sign(g_i) |g_i| ^ (q* - 1) / ‖g‖_{(q*, mean)} ^ (q* - 1)` where
`q* = q / (q - 1)`. -/
noncomputable def meanVecDir (q : ℝ) {n : ℕ} (g : Fin n → ℝ) : Fin n → ℝ :=
  let qStar := q / (q - 1)
  fun i ↦
    Real.sign (g i) * |g i| ^ (qStar - 1) /
      ‖toMeanLp (ENNReal.ofReal qStar) g‖ ^ (qStar - 1)

theorem meanVecDir_def (q : ℝ) {n : ℕ} (g : Fin n → ℝ) :
    meanVecDir q g =
      fun i ↦
        Real.sign (g i) * |g i| ^ (q / (q - 1) - 1) /
          ‖toMeanLp (ENNReal.ofReal (q / (q - 1))) g‖ ^ (q / (q - 1) - 1) := by rfl

@[simp]
theorem meanVecDir_apply (q : ℝ) {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    meanVecDir q g i =
      Real.sign (g i) * |g i| ^ (q / (q - 1) - 1) /
        ‖toMeanLp (ENNReal.ofReal (q / (q - 1))) g‖ ^ (q / (q - 1) - 1) := by rfl

private theorem sum_abs_rpow_eq_mul_meanLp {r : ℝ} (hr : 1 < r) {n : ℕ} [NeZero n]
    (g : Fin n → ℝ) :
    ∑ i : Fin n, |g i| ^ r = (n : ℝ) * ‖toMeanLp (ENNReal.ofReal r) g‖ ^ r := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr.le
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal r) := ⟨hr_ge⟩
  have hr_real : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr_pos.le
  set M := ‖toMeanLp (ENNReal.ofReal r) g‖
  have h1 : (n : ℝ) ^ (1 / r) * M = (∑ i : Fin n, |g i| ^ r) ^ (1 / r) := by
    dsimp [M]
    rw [norm_toMeanLp_eq_sum (zero_lt_one.trans_le hr_ge).ne' ENNReal.ofReal_ne_top, hr_real,
      ← mul_assoc, ← Real.rpow_add hn]
    simp [one_div]
  have h2 : ((n : ℝ) ^ (1 / r) * M) ^ r = ((∑ i : Fin n, |g i| ^ r) ^ (1 / r)) ^ r :=
    congrArg (fun z : ℝ ↦ z ^ r) h1
  rw [Real.mul_rpow (Real.rpow_nonneg hn.le _) (norm_nonneg _), ← Real.rpow_mul hn.le,
    one_div_mul_cancel hr_pos.ne', Real.rpow_one,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hr_pos.ne', Real.rpow_one] at h2
  exact h2.symm

/-- Unit `(q, mean)`-ball membership of `meanVecDir q g` for `1 < q` and `n > 0`. -/
theorem norm_toMeanLp_meanVecDir_le {q : ℝ} (hq : 1 < q)
    {n : ℕ} [NeZero n] (g : Fin n → ℝ) :
    ‖toMeanLp (ENNReal.ofReal q) (meanVecDir q g)‖ ≤ 1 := by
  have hq_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq_ge⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set qStar : ℝ := q / (q - 1)
  have hc : q.HolderConjugate qStar := Real.HolderConjugate.conjExponent hq
  have hqStar_gt : 1 < qStar := hc.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqStar_pos : 0 < qStar := zero_lt_one.trans hqStar_gt
  have hsub_pos : 0 < qStar - 1 := sub_pos.mpr hqStar_gt
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal qStar) := ⟨ENNReal.one_le_ofReal.mpr hqStar_gt.le⟩
  by_cases hg0 : toMeanLp (ENNReal.ofReal qStar) g = 0
  · have hzero : toMeanLp (ENNReal.ofReal q) (meanVecDir q g) = 0 := by
      ext i
      have hgi : g i = 0 := congrArg (fun v ↦ v.toFun i) hg0
      simp [meanVecDir_apply, hgi, (show q / (q - 1) - 1 ≠ 0 from hsub_pos.ne')]
    rw [hzero, norm_zero]
    exact zero_le_one
  · set M := ‖toMeanLp (ENNReal.ofReal qStar) g‖
    have hM_pos : 0 < M := norm_pos_iff.mpr hg0
    have hexp_eq : (qStar - 1) * q = qStar := by
      dsimp [qStar]; field_simp [sub_ne_zero.mpr hq.ne']; ring
    rw [norm_toMeanLp_eq_sum (zero_lt_one.trans_le hq_ge).ne'
      ENNReal.ofReal_ne_top, hq_real]
    have hterm : ∀ i : Fin n, |meanVecDir q g i| ^ q = |g i| ^ qStar / M ^ qStar := fun i ↦ by
      rw [meanVecDir_apply]
      change |Real.sign (g i) * |g i| ^ (qStar - 1) / M ^ (qStar - 1)| ^ q =
        |g i| ^ qStar / M ^ qStar
      by_cases hgi : g i = 0
      · simp [hgi, hsub_pos.ne', hq_pos.ne', hqStar_pos.ne']
      · have habs_sign : |Real.sign (g i)| = 1 := by
          rcases lt_trichotomy (g i) 0 with hneg | h0 | hpos'
          · simp [Real.sign_of_neg hneg]
          · exact absurd h0 hgi
          · simp [Real.sign_of_pos hpos']
        have hnum_nonneg : 0 ≤ |g i| ^ (qStar - 1) := Real.rpow_nonneg (abs_nonneg _) _
        have hden_nonneg : 0 ≤ M ^ (qStar - 1) := Real.rpow_nonneg hM_pos.le _
        rw [abs_div, abs_mul, habs_sign, one_mul, abs_of_nonneg hnum_nonneg,
          abs_of_nonneg hden_nonneg, Real.div_rpow hnum_nonneg hden_nonneg,
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hM_pos.le, hexp_eq]
    have hsum : ∑ i : Fin n, |g i| ^ qStar = (n : ℝ) * M ^ qStar :=
      sum_abs_rpow_eq_mul_meanLp hqStar_gt g
    simp_rw [hterm, ← Finset.sum_div, hsum,
      mul_div_cancel_right₀ (n : ℝ) (Real.rpow_pos_of_pos hM_pos _).ne']
    rw [← Real.rpow_add hn]
    simp [one_div]

/-- Steepest-ascent optimality of `meanVecDir q g` over the unit `(q, mean)` ball for `1 < q`. -/
theorem meanVecDir_steepest_ascent {q : ℝ} (hq : 1 < q)
    {n : ℕ} [NeZero n] (g v : Fin n → ℝ)
    (hv : ‖toMeanLp (ENNReal.ofReal q) v‖ ≤ 1) :
    dotProduct g v ≤ dotProduct g (meanVecDir q g) := by
  have hq_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set qStar : ℝ := q / (q - 1)
  have hc : q.HolderConjugate qStar := Real.HolderConjugate.conjExponent hq
  have hqStar_gt : 1 < qStar := hc.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqStar_pos : 0 < qStar := zero_lt_one.trans hqStar_gt
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hqStar_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal qStar := ENNReal.one_le_ofReal.mpr hqStar_gt.le
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal qStar) := ⟨hqStar_ge⟩
  have hqStar_real : (ENNReal.ofReal qStar).toReal = qStar := ENNReal.toReal_ofReal hqStar_pos.le
  have hdot_dir : dotProduct g (meanVecDir q g) =
      (n : ℝ) * ‖toMeanLp (ENNReal.ofReal qStar) g‖ := by
    by_cases hg0 : toMeanLp (ENNReal.ofReal qStar) g = 0
    · rw [hg0, norm_zero, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hgi : g i = 0 := congrArg (fun u ↦ u.toFun i) hg0
      simp [hgi]
    · set M := ‖toMeanLp (ENNReal.ofReal qStar) g‖
      have hM_pos : 0 < M := norm_pos_iff.mpr hg0
      have hsum : ∑ i : Fin n, |g i| ^ qStar = (n : ℝ) * M ^ qStar :=
        sum_abs_rpow_eq_mul_meanLp hqStar_gt g
      simp only [dotProduct]
      have hterm : ∀ i : Fin n, g i * meanVecDir q g i = |g i| ^ qStar / M ^ (qStar - 1) :=
        fun i ↦ by
          rw [meanVecDir_apply]
          change g i * (Real.sign (g i) * |g i| ^ (qStar - 1) / M ^ (qStar - 1)) =
            |g i| ^ qStar / M ^ (qStar - 1)
          by_cases hgi : g i = 0
          · simp [hgi, hqStar_pos.ne']
          · calc g i * (Real.sign (g i) * |g i| ^ (qStar - 1) / M ^ (qStar - 1))
                = (g i * Real.sign (g i)) * |g i| ^ (qStar - 1) / M ^ (qStar - 1) := by ring
              _ = |g i| ^ (1 : ℝ) * |g i| ^ (qStar - 1) / M ^ (qStar - 1) := by
                  rw [mul_sign_self, Real.rpow_one]
              _ = |g i| ^ (1 + (qStar - 1)) / M ^ (qStar - 1) := by
                  rw [← Real.rpow_add (abs_pos.mpr hgi)]
              _ = |g i| ^ qStar / M ^ (qStar - 1) := by ring_nf
      simp_rw [hterm, ← Finset.sum_div, hsum, mul_div_assoc, ← Real.rpow_sub hM_pos]
      ring_nf
      rw [Real.rpow_one]
  rw [hdot_dir]
  have hbound := abs_sum_mul_le_meanLp hqStar_ge hq_ge g v
  have hexp_one : max (1 : ℝ)
      (1 / (ENNReal.ofReal qStar).toReal + 1 / (ENNReal.ofReal q).toReal) = 1 := by
    rw [hqStar_real, hq_real]
    have hsum1 : 1 / qStar + 1 / q = 1 := by
      simpa only [one_div] using hc.symm.inv_add_inv_eq_one
    rw [hsum1, max_self]
  rw [hexp_one, Real.rpow_one] at hbound
  calc dotProduct g v
      ≤ |∑ i : Fin n, g i * v i| := le_abs_self _
    _ ≤ (n : ℝ) * ‖toMeanLp (ENNReal.ofReal qStar) g‖ * ‖toMeanLp (ENNReal.ofReal q) v‖ := hbound
    _ ≤ (n : ℝ) * ‖toMeanLp (ENNReal.ofReal qStar) g‖ * 1 :=
        mul_le_mul_of_nonneg_left hv (mul_nonneg hn.le (norm_nonneg _))
    _ = (n : ℝ) * ‖toMeanLp (ENNReal.ofReal qStar) g‖ := mul_one _

/-- Steepest-descent optimality of `-meanVecDir q g` over the unit `(q, mean)` ball
for `1 < q`. -/
theorem neg_meanVecDir_steepest_descent {q : ℝ} (hq : 1 < q)
    {n : ℕ} [NeZero n] (g v : Fin n → ℝ)
    (hv : ‖toMeanLp (ENNReal.ofReal q) v‖ ≤ 1) :
    dotProduct g (-meanVecDir q g) ≤ dotProduct g v := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  have h1 := meanVecDir_steepest_ascent hq g (-v) (by rwa [map_neg, norm_neg])
  simp only [dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 ⊢
  linarith

/-- Full-network row-normalized steepest-descent block direction in
`NetWeights (ENNReal.ofReal p) ⊤ h d w`, applying `-signEntrywise` on `W₁` (carrying the
`1 → ⊤` embedding norm), `-mogaRowDir p` on hidden and output weight matrices, `-signVec` on
vector biases, and `-Real.sign` on the scalar output bias. -/
noncomputable def netSteepestRowDir (p : ℝ) {h d w : ℕ}
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    NetWeights (ENNReal.ofReal p) ⊤ h d w :=
  NetWeights.mkRaw
    (-signEntrywise G.w₁)
    (fun i ↦ -mogaRowDir p (G.wMid i))
    (-mogaRowDir p G.wLast)
    (-signVec G.b₁)
    (fun i ↦ -signVec (G.bMid i))
    (-Real.sign G.bLast)

theorem netSteepestRowDir_def (p : ℝ) {h d w : ℕ}
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    netSteepestRowDir p G =
      NetWeights.mkRaw (-signEntrywise G.w₁) (fun i ↦ -mogaRowDir p (G.wMid i))
        (-mogaRowDir p G.wLast) (-signVec G.b₁) (fun i ↦ -signVec (G.bMid i))
        (-Real.sign G.bLast) := by rfl

@[simp]
theorem w₁_netSteepestRowDir (p : ℝ) {h d w : ℕ}
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    (netSteepestRowDir p G).w₁ = -signEntrywise G.w₁ := by simp [netSteepestRowDir_def]

@[simp]
theorem wMid_netSteepestRowDir (p : ℝ) {h d w : ℕ}
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) (i : Fin h) :
    (netSteepestRowDir p G).wMid i = -mogaRowDir p (G.wMid i) := by simp [netSteepestRowDir_def]

@[simp]
theorem wLast_netSteepestRowDir (p : ℝ) {h d w : ℕ}
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    (netSteepestRowDir p G).wLast = -mogaRowDir p G.wLast := by simp [netSteepestRowDir_def]

@[simp]
theorem b₁_netSteepestRowDir (p : ℝ) {h d w : ℕ}
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    (netSteepestRowDir p G).b₁ = -signVec G.b₁ := by simp [netSteepestRowDir_def]

@[simp]
theorem bMid_netSteepestRowDir (p : ℝ) {h d w : ℕ}
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) (i : Fin h) :
    (netSteepestRowDir p G).bMid i = -signVec (G.bMid i) := by simp [netSteepestRowDir_def]

@[simp]
theorem bLast_netSteepestRowDir (p : ℝ) {h d w : ℕ}
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    (netSteepestRowDir p G).bLast = -Real.sign G.bLast := by simp [netSteepestRowDir_def]

/-- Block-norm unit-ball bound `‖netSteepestRowDir p G‖ ≤ 1` in
`NetWeights (ENNReal.ofReal p) ⊤ h d w` for `1 ≤ p` and positive hidden width `w`. -/
theorem norm_netSteepestRowDir_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {h d w : ℕ} [NeZero w] (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    ‖netSteepestRowDir p G‖ ≤ 1 := by
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mp Fact.out
  rw [norm_netWeights_le_iff zero_le_one]
  refine ⟨?_, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_, ?_⟩
  · rw [w₁_netSteepestRowDir, lpToMeanOpNorm_eq_rpow_mul_opNorm]
    simp only [ENNReal.toReal_top, _root_.inv_zero, neg_zero, Real.rpow_zero, one_mul]
    exact opNorm_one_top_neg_signEntrywise_le G.w₁
  · rw [wMid_netSteepestRowDir]
    exact meanOpNorm_p_top_neg_mogaRowDir_le hp (G.wMid i)
  · rw [wLast_netSteepestRowDir]
    exact meanOpNorm_p_top_neg_mogaRowDir_le hp G.wLast
  · rw [b₁_netSteepestRowDir]
    exact norm_neg_signVec_top_le G.b₁
  · rw [bMid_netSteepestRowDir]
    exact norm_neg_signVec_top_le (G.bMid i)
  · rw [bLast_netSteepestRowDir, abs_neg]
    exact abs_sign_le_one G.bLast

/-- One full-network MOGA row-normalization iteration updating `(Θ, M)` via EMA momentum `β₁`,
lookahead momentum `β₂`, and step size `η`. -/
noncomputable def mogaRowNetStep (η β₁ β₂ p : ℝ) {h d w : ℕ}
    (state : NetWeights (ENNReal.ofReal p) ⊤ h d w × NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    NetWeights (ENNReal.ofReal p) ⊤ h d w × NetWeights (ENNReal.ofReal p) ⊤ h d w :=
  let Mtilde := mogaLookahead β₂ state.2 G
  (state.1 + η • netSteepestRowDir p Mtilde, mogaEMA β₁ state.2 G)

theorem mogaRowNetStep_def (η β₁ β₂ p : ℝ) {h d w : ℕ}
    (state : NetWeights (ENNReal.ofReal p) ⊤ h d w × NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    mogaRowNetStep η β₁ β₂ p state G =
      (state.1 + η • netSteepestRowDir p (mogaLookahead β₂ state.2 G),
        mogaEMA β₁ state.2 G) := by rfl

@[simp]
theorem fst_mogaRowNetStep (η β₁ β₂ p : ℝ) {h d w : ℕ}
    (state : NetWeights (ENNReal.ofReal p) ⊤ h d w × NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    (mogaRowNetStep η β₁ β₂ p state G).1 =
      state.1 + η • netSteepestRowDir p (mogaLookahead β₂ state.2 G) := by rfl

@[simp]
theorem snd_mogaRowNetStep (η β₁ β₂ p : ℝ) {h d w : ℕ}
    (state : NetWeights (ENNReal.ofReal p) ⊤ h d w × NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    (mogaRowNetStep η β₁ β₂ p state G).2 = mogaEMA β₁ state.2 G := by rfl

/-- Hidden-layer weight blocks of `mogaRowNetStep` coincide with `mogaRowWeightStep`. -/
theorem wMid_fst_mogaRowNetStep (η β₁ β₂ p : ℝ) {h d w : ℕ}
    (state : NetWeights (ENNReal.ofReal p) ⊤ h d w × NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : NetWeights (ENNReal.ofReal p) ⊤ h d w) (i : Fin h) :
    (mogaRowNetStep η β₁ β₂ p state G).1.wMid i =
      mogaRowWeightStep η p (state.1.wMid i)
        (mogaLookahead β₂ (state.2.wMid i) (G.wMid i)) := by
  ext r c
  simp [sub_eq_add_neg]

/-- Multi-step MOGA row-normalization trajectory `(Θ^t, M^t)` initialized at `(Θ₀, 0)` given
learning rates `η` and stochastic-gradient sequence `G`. -/
noncomputable def mogaRowTrajectory (η : ℕ → ℝ) (β₁ β₂ p : ℝ) {h d w : ℕ}
    (Θ₀ : NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : ℕ → NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    ℕ → NetWeights (ENNReal.ofReal p) ⊤ h d w × NetWeights (ENNReal.ofReal p) ⊤ h d w
  | 0 => (Θ₀, 0)
  | t + 1 => mogaRowNetStep (η t) β₁ β₂ p (mogaRowTrajectory η β₁ β₂ p Θ₀ G t) (G t)

@[simp]
theorem mogaRowTrajectory_zero (η : ℕ → ℝ) (β₁ β₂ p : ℝ) {h d w : ℕ}
    (Θ₀ : NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : ℕ → NetWeights (ENNReal.ofReal p) ⊤ h d w) :
    mogaRowTrajectory η β₁ β₂ p Θ₀ G 0 = (Θ₀, 0) := by rfl

@[simp]
theorem mogaRowTrajectory_succ (η : ℕ → ℝ) (β₁ β₂ p : ℝ) {h d w : ℕ}
    (Θ₀ : NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : ℕ → NetWeights (ENNReal.ofReal p) ⊤ h d w) (t : ℕ) :
    mogaRowTrajectory η β₁ β₂ p Θ₀ G (t + 1) =
      mogaRowNetStep (η t) β₁ β₂ p (mogaRowTrajectory η β₁ β₂ p Θ₀ G t) (G t) := by rfl

/-- Each MOGA trajectory step moves parameters by at most `|η t|` in block norm, uniformly across
hidden width `w`. -/
theorem norm_mogaRowTrajectory_step_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {h d w : ℕ} [NeZero w] (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (Θ₀ : NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : ℕ → NetWeights (ENNReal.ofReal p) ⊤ h d w) (t : ℕ) :
    ‖(mogaRowTrajectory η β₁ β₂ p Θ₀ G (t + 1)).1 -
      (mogaRowTrajectory η β₁ β₂ p Θ₀ G t).1‖ ≤ |η t| := by
  rw [mogaRowTrajectory_succ, fst_mogaRowNetStep, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_netSteepestRowDir_le p _)

/-- Uniform block-norm bound on the EMA momentum state `M^t` along `mogaRowTrajectory`. -/
theorem norm_mogaRowTrajectory_momentum_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {h d w : ℕ} (η : ℕ → ℝ) {β₁ : ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ ≤ 1) (β₂ : ℝ)
    (Θ₀ : NetWeights (ENNReal.ofReal p) ⊤ h d w)
    (G : ℕ → NetWeights (ENNReal.ofReal p) ⊤ h d w) {C : ℝ} (hC : 0 ≤ C) :
    ∀ t : ℕ, (∀ k < t, ‖G k‖ ≤ C) → ‖(mogaRowTrajectory η β₁ β₂ p Θ₀ G t).2‖ ≤ C
  | 0, _ => by rw [mogaRowTrajectory_zero, norm_zero]; exact hC
  | t + 1, hG => by
      rw [mogaRowTrajectory_succ, snd_mogaRowNetStep]
      have ih := norm_mogaRowTrajectory_momentum_le p η hβ₀ hβ₁ β₂ Θ₀ G hC t
        (fun k hk ↦ hG k (Nat.lt_succ_of_lt hk))
      calc ‖mogaEMA β₁ (mogaRowTrajectory η β₁ β₂ p Θ₀ G t).2 (G t)‖
          ≤ β₁ * ‖(mogaRowTrajectory η β₁ β₂ p Θ₀ G t).2‖ + (1 - β₁) * ‖G t‖ :=
            norm_mogaEMA_le hβ₀ hβ₁ _ _
        _ ≤ β₁ * C + (1 - β₁) * C :=
            add_le_add (mul_le_mul_of_nonneg_left ih hβ₀)
              (mul_le_mul_of_nonneg_left (hG t (Nat.lt_succ_self t)) (sub_nonneg.mpr hβ₁))
        _ = C := by ring

end MOGAAlgorithm

/-! ### Spectral condition vs. MOGA rank-one separation -/

section SpectralConditionSeparation

/-- Scoped `Fact` witness `1 ≤ (3 : ℝ≥0∞)` for the `(3, mean) → ∞` norm specialization. -/
scoped instance instFactOneLeThree : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- Any MOGA SignSGD / Adam update direction `-mogaSignDir G` satisfies the
`(2, mean) → (2, mean)` spectral condition `‖-mogaSignDir G‖_{(2, mean) → (2, mean)} ≤ 1`. -/
theorem mogaSignDir_satisfies_spectral_condition {dOut dIn : ℕ} [NeZero dIn]
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    meanOpNorm 2 2 (-mogaSignDir G) ≤ 1 :=
  (meanOpNorm_two_two_le_one_top (-mogaSignDir G)).trans (meanOpNorm_one_top_neg_mogaSignDir_le G)

/-- Rank-one `d × d` matrix with `d ^ (-1 / 3)` in its first column and `0` in all remaining
columns. -/
noncomputable def rankOneRow3 (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun _ j ↦ if (j : ℕ) = 0 then (d : ℝ) ^ (-(1 / 3 : ℝ)) else 0

theorem rankOneRow3_def (d : ℕ) :
    rankOneRow3 d =
      Matrix.of fun (_ j : Fin d) ↦ if (j : ℕ) = 0 then (d : ℝ) ^ (-(1 / 3 : ℝ)) else 0 := by rfl

@[simp]
theorem rankOneRow3_apply (d : ℕ) (i j : Fin d) :
    rankOneRow3 d i j = if (j : ℕ) = 0 then (d : ℝ) ^ (-(1 / 3 : ℝ)) else 0 := by rfl

private theorem rankOneRow3_mulVec {d : ℕ} [NeZero d] (x : Fin d → ℝ) :
    rankOneRow3 d *ᵥ x =
      ((d : ℝ) ^ (-(1 / 3 : ℝ)) * x ⟨0, NeZero.pos d⟩) • (fun _ : Fin d ↦ (1 : ℝ)) := by
  set j₀ : Fin d := ⟨0, NeZero.pos d⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOneRow3_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj
    have hne : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · simp

private theorem abs_apply_le_sum_rpow {d : ℕ} (x : Fin d → ℝ) (j₀ : Fin d)
    {r : ℝ} (hr : 0 < r) :
    |x j₀| ≤ (∑ j : Fin d, |x j| ^ r) ^ (1 / r) := by
  have hle : |x j₀| ^ r ≤ ∑ j : Fin d, |x j| ^ r :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ j₀)
  calc |x j₀|
      = (|x j₀| ^ r) ^ (1 / r) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
    _ ≤ (∑ j : Fin d, |x j| ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle (one_div_nonneg.mpr hr.le)

/-- For every positive width `d`, `rankOneRow3 d` has exact unit `(3, mean) → ∞` operator norm:
`‖rankOneRow3 d‖_{(3, mean) → ∞} = 1`. -/
theorem meanOpNorm_three_top_rankOneRow3 {d : ℕ} [NeZero d] :
    meanOpNorm 3 ⊤ (rankOneRow3 d) = 1 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let j₀ : Fin d := ⟨0, NeZero.pos d⟩
  set c : ℝ := (d : ℝ) ^ (-(1 / 3 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hd _
  apply le_antisymm
  · refine meanOpNorm_le_of_forall 3 ⊤ (rankOneRow3 d) zero_le_one fun x ↦ ?_
    rw [one_mul, rankOneRow3_mulVec, map_smul, norm_smul, norm_ones_toMeanLp (p := ⊤) le_top,
      mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos,
      norm_toMeanLp_eq_sum (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    have hc_eq : (d : ℝ) ^ (-(3 : ℝ)⁻¹) = c := by simp [c, one_div]
    rw [hc_eq]
    exact mul_le_mul_of_nonneg_left
      (abs_apply_le_sum_rpow x ⟨0, NeZero.pos d⟩ (r := 3) (by norm_num)) hc_pos.le
  · have hstep := meanOpNorm_mul_vec_le 3 ⊤ (rankOneRow3 d) (Pi.single j₀ (1 : ℝ))
    have hlhs : ‖toMeanLp ⊤ (rankOneRow3 d *ᵥ Pi.single j₀ (1 : ℝ))‖ = c := by
      rw [rankOneRow3_mulVec, show (⟨0, NeZero.pos d⟩ : Fin d) = j₀ from rfl, Pi.single_eq_same,
        mul_one, map_smul, norm_smul, norm_ones_toMeanLp (p := ⊤) le_top, mul_one,
        Real.norm_of_nonneg hc_pos.le]
    have hrhs : ‖toMeanLp 3 (Pi.single j₀ (1 : ℝ))‖ = c := by
      rw [norm_toMeanLp_eq_sum (by norm_num) ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat]
      have hsum : (∑ i : Fin d, |(Pi.single j₀ (1 : ℝ) : Fin d → ℝ) i| ^ (3 : ℝ)) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · simp
      rw [hsum, Real.one_rpow, mul_one]
      simp [c, one_div]
    rw [hlhs, hrhs] at hstep
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hstep) hc_pos

/-- For every positive width `d`, the `(2, mean) → (2, mean)` spectral operator norm of
`rankOneRow3 d` equals `d ^ (1 / 6)`. -/
theorem meanOpNorm_two_two_rankOneRow3 {d : ℕ} [NeZero d] :
    meanOpNorm 2 2 (rankOneRow3 d) = (d : ℝ) ^ (1 / 6 : ℝ) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let j₀ : Fin d := ⟨0, NeZero.pos d⟩
  set c : ℝ := (d : ℝ) ^ (-(1 / 3 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hd _
  have hexp : (d : ℝ) ^ (1 / 6 : ℝ) * (d : ℝ) ^ (-(2 : ℝ)⁻¹) = c := by
    rw [← Real.rpow_add hd]; dsimp [c]; congr 1; norm_num
  apply le_antisymm
  · refine meanOpNorm_le_of_forall 2 2 (rankOneRow3 d) (Real.rpow_nonneg hd.le _) fun x ↦ ?_
    rw [rankOneRow3_mulVec, map_smul, norm_smul, norm_ones_toMeanLp (p := 2) (by norm_num),
      mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos,
      norm_toMeanLp_eq_sum (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    rw [← mul_assoc, hexp]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_sum_rpow x j₀ (r := 2) (by norm_num)) hc_pos.le
  · have hstep := meanOpNorm_mul_vec_le 2 2 (rankOneRow3 d) (Pi.single j₀ (1 : ℝ))
    have hlhs : ‖toMeanLp 2 (rankOneRow3 d *ᵥ Pi.single j₀ (1 : ℝ))‖ = c := by
      rw [rankOneRow3_mulVec, show (⟨0, NeZero.pos d⟩ : Fin d) = j₀ from rfl, Pi.single_eq_same,
        mul_one, map_smul, norm_smul, norm_ones_toMeanLp (p := 2) (by norm_num), mul_one,
        Real.norm_of_nonneg hc_pos.le]
    have hrhs : ‖toMeanLp 2 (Pi.single j₀ (1 : ℝ))‖ = (d : ℝ) ^ (-(2 : ℝ)⁻¹) := by
      rw [norm_toMeanLp_eq_sum (by norm_num) ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat]
      have hsum : (∑ i : Fin d, |(Pi.single j₀ (1 : ℝ) : Fin d → ℝ) i| ^ (2 : ℝ)) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · simp
      rw [hsum, Real.one_rpow, mul_one]
    rw [hlhs, hrhs, ← hexp] at hstep
    exact le_of_mul_le_mul_right hstep (Real.rpow_pos_of_pos hd _)

/-- As width `d → ∞`, the `(2, mean) → (2, mean)` spectral norm of `rankOneRow3 (d + 1)` diverges
to `+∞`. -/
theorem tendsto_meanOpNorm_two_two_rankOneRow3 :
    Tendsto (fun d : ℕ ↦ meanOpNorm 2 2 (rankOneRow3 (d + 1))) atTop atTop := by
  have heq : (fun d : ℕ ↦ meanOpNorm 2 2 (rankOneRow3 (d + 1))) =
      fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by
    ext d
    exact meanOpNorm_two_two_rankOneRow3 (d := d + 1)
  rw [heq]
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- Unbounded separation between unit `(3, mean) → ∞` norm and `(2, mean) → (2, mean)` spectral
norm: for any candidate bound `B`, there exists a positive width `d` such that `rankOneRow3 d` has
unit `(3, mean) → ∞` norm while its `(2, mean) → (2, mean)` norm strictly exceeds `B`. -/
theorem exists_rankOneRow3_spectral_violation (B : ℝ) :
    ∃ d : ℕ, 0 < d ∧ meanOpNorm 3 ⊤ (rankOneRow3 d) = 1 ∧
      B < meanOpNorm 2 2 (rankOneRow3 d) := by
  have hlim := (tendsto_atTop.mp tendsto_meanOpNorm_two_two_rankOneRow3 (B + 1)).exists
  obtain ⟨n, hn⟩ := hlim
  refine ⟨n + 1, Nat.succ_pos n, meanOpNorm_three_top_rankOneRow3 (d := n + 1), ?_⟩
  linarith

end SpectralConditionSeparation

end Papers.arxiv_2603_09952
