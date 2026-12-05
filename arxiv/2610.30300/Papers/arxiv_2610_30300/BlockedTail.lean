module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.NNLSDirection

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sufficient Decrease, Blocked Tails, and Limit Velocity for MSD

Formalization of the minimal selection descent (MSD) sufficient-decrease estimate, blocked and
full step classification, blocking walls, blocked-tail extraction, residual growth, and limit
velocity from Section 5.1 and Appendix B.3.1–B.3.2 of Gabriel P. Langlois, Akwum Onwunta,
and Jérôme Darbon (`arXiv:2610.30300`).

## Main declarations

- Sufficient decrease (Section 5.1): `one_div_opNormMat_le_msdParabolaStep`,
  `quadFun_msdNext_le_sub_msdStep`, `quadFun_msdNext_le`, `antitone_quadFun_msdIter`,
  `msdIter_eq_self_of_slowDirection_eq_zero`, `lem_sufficient_decrease`,
  `lem_sufficient_decrease_real`, `quadFun_sub_msdNext_eq_full`.
- Blocked vs. full steps, blocking walls, and tail extraction (Appendix B.3.1):
  `IsBlockedStep`, `IsFullStep`, `IsBlockingWall`, `exists_isBlockingWall_of_isBlockedStep`,
  `activeSet_subset_equicorrelationSet_msdNext`, `IsBlockedTail`, `lem_tail_extraction`.
- Residual growth, limit velocity, and recurring-index reduction (Appendix B.3.2):
  `lem_residual_growth`, `tailBound`, `norm_slowDirection_le_tailBound`,
  `exists_tendsto_of_isBlockedTail`, `IsRecurring`, `exists_recurring_shift`,
  `tailSigma`, `eq_of_tendsto_slowDirection`, `prop_limit_velocity`.

## Source correspondence

Read against `sections/3_main-results_III.tex` (lines 12–28) and
`sections/B_appendix_proofs.tex` (lines 581–650, referencing lines 155–229 for the shared tail
reduction), in `arXiv:2610.30300`:
- `\label{lem:sufficient_decrease}`, `\label{eq:sufficient_decrease}`:
  `quadFun_msdNext_le_sub_msdStep`, `lem_sufficient_decrease`, `lem_sufficient_decrease_real`,
  `quadFun_sub_msdNext_eq_full`.
- `\label{app:descent_setup}`, `\label{eq:blocking}`: `IsBlockedStep`, `IsFullStep`,
  `IsBlockingWall`, `exists_isBlockingWall_of_isBlockedStep`,
  `activeSet_subset_equicorrelationSet_msdNext`.
- `\label{def:blocked_tail}`, `\label{lem:tail_extraction}`: `IsBlockedTail`,
  `lem_tail_extraction`.
- `\label{lem:residual_growth}`, `\label{eq:tail_dir_bound}`: `lem_residual_growth`, `tailBound`,
  `norm_slowDirection_le_tailBound`, `exists_tendsto_of_isBlockedTail`, `exists_recurring_shift`.
- `\label{prop:limit_velocity}`, `\label{eq:tail_coords}`: `prop_limit_velocity`, `tailSigma`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace Metric Set
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Private helpers -/

private lemma eq_of_tendsto_of_frequently_eq {α : Type*} [TopologicalSpace α] [T2Space α]
    {f g : ℕ → α} {a b : α} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hfreq : ∃ᶠ l in atTop, f l = g l) : a = b := by
  by_contra hne
  obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := t2_separation hne
  obtain ⟨l, hl_eq, hlU, hlV⟩ := (hfreq.and_eventually
    ((hf.eventually (hUo.mem_nhds haU)).and (hg.eventually (hVo.mem_nhds hbV)))).exists
  exact hUV.le_bot ⟨hlU, hl_eq ▸ hlV⟩

private lemma summable_nat_add_tail {f : ℕ → ℝ} (hf : Summable f) (k : ℕ) :
    Summable (fun l : ℕ ↦ f (k + l)) :=
  ((summable_nat_add_iff k).mpr hf).congr fun l ↦ by rw [add_comm l k]

private lemma tailSum_tendsto_zero {Δ : ℕ → ℝ} (hΔ : Summable Δ) :
    Tendsto (fun k ↦ ∑' l : ℕ, Δ (k + l)) atTop (𝓝 0) := by
  have heq :
      (fun k ↦ ∑' l : ℕ, Δ (k + l)) = fun k ↦ (∑' l, Δ l) - ∑ l ∈ Finset.range k, Δ l := by
    ext k; have h := hΔ.sum_add_tsum_nat_add k
    have hts : (∑' l, Δ (l + k)) = ∑' l, Δ (k + l) := tsum_congr fun l ↦ by rw [add_comm l k]
    linarith
  rw [heq]
  simpa [sub_self] using (tendsto_const_nhds (x := ∑' l, Δ l)).sub hΔ.tendsto_sum_tsum_nat

private lemma continuous_quadGrad {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : Continuous (quadGrad Q c) := by
  have h : quadGrad Q c = fun z ↦ Q.toEuclideanLin z + c := funext (quadGrad_def Q c)
  rw [h]; exact Q.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const

private lemma mulVec_add_smul_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (s : ℝ) (i : Fin m) :
    (A *ᵥ (u + s • v).ofLp) i = (A *ᵥ u.ofLp) i + s * (A *ᵥ v.ofLp) i := by
  rw [← inner_rowVec_left, inner_add_right, inner_smul_right, inner_rowVec_left,
    inner_rowVec_left]

/-! ### Sufficient decrease for MSD steps -/

section SufficientDecrease
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x x₀ : EuclideanSpace ℝ (Fin n)}

/-- Lower bound `1 / ‖Q‖ ≤ Δ_*(x)` in `ℝ≥0∞` for SPSD `Q` whenever `d(x) ≠ 0`. -/
theorem one_div_opNormMat_le_msdParabolaStep (hQ : Q.PosSemidef)
    (hd : slowDirection Q A b c x ≠ 0) :
    (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) ≤ msdParabolaStep Q A b c x := by
  set d := slowDirection Q A b c x
  have hnd2_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  have hq_nonneg : 0 ≤ ⟪d, Q.toEuclideanLin d⟫_ℝ := inner_toEuclideanLin_nonneg hQ d
  have hq_le := inner_toEuclideanLin_le_opNormMat Q d
  rw [msdParabolaStep_def]
  rcases hq_nonneg.eq_or_lt with hq0 | hq_pos
  · rw [← hq0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hnd2_pos).ne']
    exact le_top
  · have hL_pos : 0 < opNormMat Q := by nlinarith
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hq_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    have hL_ne0 : ENNReal.ofReal (opNormMat Q) ≠ 0 := (ENNReal.ofReal_pos.mpr hL_pos).ne'
    have hq_enn : ENNReal.ofReal ⟪d, Q.toEuclideanLin d⟫_ℝ ≤
        ENNReal.ofReal (opNormMat Q) * ENNReal.ofReal (‖d‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul (opNormMat_nonneg Q)]; exact ENNReal.ofReal_le_ofReal hq_le
    calc (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) * ENNReal.ofReal ⟪d, Q.toEuclideanLin d⟫_ℝ
        ≤ (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) *
            (ENNReal.ofReal (opNormMat Q) * ENNReal.ofReal (‖d‖ ^ 2)) := by gcongr
      _ = ENNReal.ofReal (‖d‖ ^ 2) := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel hL_ne0 ENNReal.ofReal_ne_top, one_mul]

/-- Objective decrease in terms of the taken MSD step size `msdStep`. -/
theorem quadFun_msdNext_le_sub_msdStep (hQ : Q.PosSemidef) (hx : x ∈ qpPolyhedron A b)
    (hd : slowDirection Q A b c x ≠ 0) (hfin : msdStep Q A b c x ≠ ⊤) :
    quadFun Q c (msdNext Q A b c x) ≤
      quadFun Q c x - (msdStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ ^ 2 / 2 := by
  set d := slowDirection Q A b c x
  set Δ := (msdStep Q A b c x).toReal
  have hnext : msdNext Q A b c x = x + Δ • d := by
    rw [msdNext_def]; split_ifs with h <;> [exact absurd h (not_or.mpr ⟨hd, hfin⟩); rfl]
  rw [hnext, quadFun_along_slowDirection (isSymm_of_posSemidef hQ) hx Δ]
  have hΔ_nonneg : 0 ≤ Δ := ENNReal.toReal_nonneg
  have hquad : Δ * ⟪d, Q.toEuclideanLin d⟫_ℝ ≤ ‖d‖ ^ 2 := by
    rcases (inner_toEuclideanLin_nonneg hQ d).eq_or_lt with hq0 | hq_pos
    · rw [← hq0, mul_zero]; exact sq_nonneg _
    · have hle : ENNReal.ofReal Δ ≤ msdParabolaStep Q A b c x := by
        rw [ENNReal.ofReal_toReal hfin, msdStep_def]; exact min_le_right _ _
      rwa [msdParabolaStep_def, ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr hq_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul hΔ_nonneg, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hle
  nlinarith [mul_le_mul_of_nonneg_left hquad hΔ_nonneg]

/-- Every MSD step does not increase `quadFun Q c` for SPSD `Q` at a feasible point. -/
theorem quadFun_msdNext_le (hQ : Q.PosSemidef) (hx : x ∈ qpPolyhedron A b) :
    quadFun Q c (msdNext Q A b c x) ≤ quadFun Q c x := by
  by_cases hstop : slowDirection Q A b c x = 0 ∨ msdStep Q A b c x = ⊤
  · rw [msdNext_def]; split_ifs; exact le_rfl
  · push Not at hstop
    have hdec := quadFun_msdNext_le_sub_msdStep hQ hx hstop.1 hstop.2
    linarith [show 0 ≤ (msdStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ ^ 2 / 2
      by positivity]

/-- Along the MSD iterate sequence from a feasible initial point, `quadFun Q c` is
antitone when `Q` is SPSD. -/
theorem antitone_quadFun_msdIter (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b) :
    Antitone (fun k ↦ quadFun Q c (msdIter Q A b c x₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [msdIter_succ]; exact quadFun_msdNext_le hQ (msdIter_mem_qpPolyhedron hx₀ k)

/-- Once the direction vanishes at step `K`, all subsequent MSD iterates remain at iterate `K`. -/
theorem msdIter_eq_self_of_slowDirection_eq_zero {K : ℕ}
    (hzero : slowDirection Q A b c (msdIter Q A b c x₀ K) = 0) :
    ∀ k ≥ K, msdIter Q A b c x₀ k = msdIter Q A b c x₀ K := by
  intro k hk; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, msdIter_succ, ih (Nat.le_add_right K r), msdNext_def]
    split_ifs with h <;> [rfl; exact absurd (Or.inl hzero) h]

/-- Sufficient-decrease estimate for MSD in extended-real step bounds, valid for all SPSD `Q`
(including `Q = 0` where `1 / 0 = ⊤` in `ℝ≥0∞`). -/
theorem lem_sufficient_decrease (hQ : Q.PosSemidef) (hx : x ∈ qpPolyhedron A b)
    (hd : slowDirection Q A b c x ≠ 0) (hfin : msdStep Q A b c x ≠ ⊤) :
    quadFun Q c (msdNext Q A b c x) ≤
      quadFun Q c x -
        (min (deltaFeas Q A b c x) ((1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q))).toReal *
          ‖slowDirection Q A b c x‖ ^ 2 / 2 := by
  have hle_step : min (deltaFeas Q A b c x) ((1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q)) ≤
      msdStep Q A b c x := by
    rw [msdStep_def]; exact min_le_min le_rfl (one_div_opNormMat_le_msdParabolaStep hQ hd)
  have htoReal := ENNReal.toReal_mono hfin hle_step
  have hdec := quadFun_msdNext_le_sub_msdStep hQ hx hd hfin
  have hmul : (min (deltaFeas Q A b c x) ((1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q))).toReal *
        ‖slowDirection Q A b c x‖ ^ 2 / 2 ≤
      (msdStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ ^ 2 / 2 := by gcongr
  linarith

/-- Real-valued sufficient-decrease inequality when `0 < opNormMat Q` (`Q ≠ 0`) and
`deltaFeas Q A b c x ≠ ⊤`. -/
theorem lem_sufficient_decrease_real (hQ : Q.PosSemidef) (hQpos : 0 < opNormMat Q)
    (hx : x ∈ qpPolyhedron A b) (hd : slowDirection Q A b c x ≠ 0)
    (hfeas : deltaFeas Q A b c x ≠ ⊤) :
    quadFun Q c (msdNext Q A b c x) ≤
      quadFun Q c x -
        min (deltaFeas Q A b c x).toReal (1 / opNormMat Q) *
          ‖slowDirection Q A b c x‖ ^ 2 / 2 := by
  have hfin : msdStep Q A b c x ≠ ⊤ := by
    rw [msdStep_def]; exact ne_top_of_le_ne_top hfeas (min_le_left _ _)
  have hdec := lem_sufficient_decrease hQ hx hd hfin
  have hinv_ne_top : (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) ≠ ⊤ := by
    rw [one_div, ENNReal.inv_ne_top]; exact (ENNReal.ofReal_pos.mpr hQpos).ne'
  rwa [ENNReal.toReal_min hfeas hinv_ne_top, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hQpos.le, ← one_div] at hdec

/-- Exact objective decrease on a finite full MSD step `Δ_* ≤ Δ_feas`. -/
theorem quadFun_sub_msdNext_eq_full (hQ : Q.IsSymm) (hx : x ∈ qpPolyhedron A b)
    (hd : slowDirection Q A b c x ≠ 0)
    (hfull : msdParabolaStep Q A b c x ≤ deltaFeas Q A b c x)
    (hfin : msdStep Q A b c x ≠ ⊤) :
    quadFun Q c x - quadFun Q c (msdNext Q A b c x) =
      (msdParabolaStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ ^ 2 / 2 := by
  set d := slowDirection Q A b c x
  have hstep_eq : msdStep Q A b c x = msdParabolaStep Q A b c x := by
    rw [msdStep_def]; exact min_eq_right hfull
  have hq_pos : 0 < ⟪d, Q.toEuclideanLin d⟫_ℝ := by
    by_contra hle; push Not at hle; apply hstep_eq ▸ hfin
    rw [msdParabolaStep_def, ENNReal.ofReal_of_nonpos hle,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd))).ne']
  have hp_val : (msdParabolaStep Q A b c x).toReal = ‖d‖ ^ 2 / ⟪d, Q.toEuclideanLin d⟫_ℝ := by
    rw [msdParabolaStep_def, ← ENNReal.ofReal_div_of_pos hq_pos,
      ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hq_pos.le)]
  have hnext : msdNext Q A b c x = x + (msdParabolaStep Q A b c x).toReal • d := by
    rw [msdNext_def]; split_ifs with h <;> [exact absurd h (not_or.mpr ⟨hd, hfin⟩); rw [hstep_eq]]
  rw [hnext, quadFun_along_slowDirection hQ hx (msdParabolaStep Q A b c x).toReal]
  have hmul : (msdParabolaStep Q A b c x).toReal * ⟪d, Q.toEuclideanLin d⟫_ℝ = ‖d‖ ^ 2 := by
    rw [hp_val]; exact div_mul_cancel₀ _ hq_pos.ne'
  linear_combination -(msdParabolaStep Q A b c x).toReal / 2 * hmul

end SufficientDecrease

/-! ### Blocked vs. full steps, blocking walls, and blocked-tail extraction -/

section BlockedStepsAndTailExtraction
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x x₀ : EuclideanSpace ℝ (Fin n)}

/-- An MSD step from `x` is blocked when `d(x) ≠ 0` and `Δ_feas(x) < Δ_*(x)`. -/
def IsBlockedStep (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) : Prop :=
  slowDirection Q A b c x ≠ 0 ∧ deltaFeas Q A b c x < msdParabolaStep Q A b c x
theorem isBlockedStep_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    IsBlockedStep Q A b c x =
      (slowDirection Q A b c x ≠ 0 ∧ deltaFeas Q A b c x < msdParabolaStep Q A b c x) := by
  rw [IsBlockedStep]
@[simp, grind =] theorem isBlockedStep_iff :
    IsBlockedStep Q A b c x ↔
      slowDirection Q A b c x ≠ 0 ∧ deltaFeas Q A b c x < msdParabolaStep Q A b c x :=
  Iff.of_eq (isBlockedStep_def Q A b c x)

/-- An MSD step from `x` is full when `d(x) ≠ 0` and `Δ_*(x) ≤ Δ_feas(x)`. -/
def IsFullStep (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) : Prop :=
  slowDirection Q A b c x ≠ 0 ∧ msdParabolaStep Q A b c x ≤ deltaFeas Q A b c x
theorem isFullStep_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    IsFullStep Q A b c x =
      (slowDirection Q A b c x ≠ 0 ∧ msdParabolaStep Q A b c x ≤ deltaFeas Q A b c x) := by
  rw [IsFullStep]
@[simp, grind =] theorem isFullStep_iff :
    IsFullStep Q A b c x ↔
      slowDirection Q A b c x ≠ 0 ∧ msdParabolaStep Q A b c x ≤ deltaFeas Q A b c x :=
  Iff.of_eq (isFullStep_def Q A b c x)

theorem isBlockedStep_or_isFullStep (hd : slowDirection Q A b c x ≠ 0) :
    IsBlockedStep Q A b c x ∨ IsFullStep Q A b c x :=
  (lt_or_ge (deltaFeas Q A b c x) (msdParabolaStep Q A b c x)).imp (⟨hd, ·⟩) (⟨hd, ·⟩)

theorem msdStep_eq_deltaFeas_of_isBlockedStep (hb : IsBlockedStep Q A b c x) :
    msdStep Q A b c x = deltaFeas Q A b c x := by rw [msdStep_def]; exact min_eq_left hb.2.le

theorem deltaFeas_ne_top_of_isBlockedStep (hb : IsBlockedStep Q A b c x) :
    deltaFeas Q A b c x ≠ ⊤ := hb.2.ne_top

theorem msdStep_ne_top_of_isBlockedStep (hb : IsBlockedStep Q A b c x) :
    msdStep Q A b c x ≠ ⊤ :=
  (msdStep_eq_deltaFeas_of_isBlockedStep hb).symm ▸ deltaFeas_ne_top_of_isBlockedStep hb

theorem msdStep_toReal_pos_of_isBlockedStep (hx : x ∈ qpPolyhedron A b)
    (hb : IsBlockedStep Q A b c x) : 0 < (msdStep Q A b c x).toReal :=
  ENNReal.toReal_pos (msdStep_pos hx hb.1).ne' (msdStep_ne_top_of_isBlockedStep hb)

theorem msdNext_eq_add_smul_of_isBlockedStep (hb : IsBlockedStep Q A b c x) :
    msdNext Q A b c x = x + (msdStep Q A b c x).toReal • slowDirection Q A b c x := by
  rw [msdNext_def]; split_ifs with h
  · exact absurd h (not_or.mpr ⟨hb.1, msdStep_ne_top_of_isBlockedStep hb⟩)
  · rfl

theorem msdStep_eq_msdParabolaStep_of_isFullStep (hf : IsFullStep Q A b c x) :
    msdStep Q A b c x = msdParabolaStep Q A b c x := by rw [msdStep_def]; exact min_eq_right hf.2

theorem one_div_opNormMat_le_msdStep_of_isFullStep (hQ : Q.PosSemidef)
    (hf : IsFullStep Q A b c x) :
    (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) ≤ msdStep Q A b c x := by
  rw [msdStep_eq_msdParabolaStep_of_isFullStep hf]
  exact one_div_opNormMat_le_msdParabolaStep hQ hf.1

/-- Constraint `i` is a blocking wall of the MSD step at `x` when `i ∉ E(x)`,
`[A d(x)]_i > 0`, and `[A msdNext(x)]_i = b_i`. -/
def IsBlockingWall (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : Prop :=
  i ∉ equicorrelationSet A b x ∧
    0 < (A *ᵥ (slowDirection Q A b c x).ofLp) i ∧ (A *ᵥ (msdNext Q A b c x).ofLp) i = b i
theorem isBlockingWall_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    IsBlockingWall Q A b c x i = (i ∉ equicorrelationSet A b x ∧
      0 < (A *ᵥ (slowDirection Q A b c x).ofLp) i ∧ (A *ᵥ (msdNext Q A b c x).ofLp) i = b i) := by
  rw [IsBlockingWall]
@[simp, grind =] theorem isBlockingWall_iff {i : Fin m} :
    IsBlockingWall Q A b c x i ↔ i ∉ equicorrelationSet A b x ∧
      0 < (A *ᵥ (slowDirection Q A b c x).ofLp) i ∧ (A *ᵥ (msdNext Q A b c x).ofLp) i = b i :=
  Iff.of_eq (isBlockingWall_def Q A b c x i)

theorem exists_isBlockingWall_of_isBlockedStep (hx : x ∈ qpPolyhedron A b)
    (hb : IsBlockedStep Q A b c x) : ∃ i : Fin m, IsBlockingWall Q A b c x i := by
  obtain ⟨i, hi_not, hAd_pos, hAx_eq, _⟩ :=
    exists_blocking_wall_of_deltaFeas_ne_top hx (deltaFeas_ne_top_of_isBlockedStep hb)
  refine ⟨i, hi_not, hAd_pos, ?_⟩
  rwa [msdNext_eq_add_smul_of_isBlockedStep hb, msdStep_eq_deltaFeas_of_isBlockedStep hb]

theorem isBlockingWall_mem_equicorrelationSet_msdNext {i : Fin m}
    (hw : IsBlockingWall Q A b c x i) : i ∈ equicorrelationSet A b (msdNext Q A b c x) :=
  mem_equicorrelationSet_iff.mpr hw.2.2

theorem lt_b_of_isBlockingWall (hx : x ∈ qpPolyhedron A b) {i : Fin m}
    (hw : IsBlockingWall Q A b c x i) : (A *ᵥ x.ofLp) i < b i :=
  lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx hw.1

/-- On every MSD step, the active multipliers at `x` remain active at `msdNext Q A b c x`. -/
theorem activeSet_subset_equicorrelationSet_msdNext (hx : x ∈ qpPolyhedron A b)
    {p : Fin m → ℝ} (hp : IsNNLSSolution Q A b c x p) :
    activeSet p ⊆ equicorrelationSet A b (msdNext Q A b c x) := by
  intro i hi; rw [mem_equicorrelationSet_iff]
  have hiE := mem_equicorrelationSet_iff.mp
    (activeSet_subset_equicorrelationSet (isNNLSSolution_iff.mp hp).1 hi)
  have hiAd := nnls_kkt_active_zero hx hp hi
  rw [msdNext_def]; split_ifs
  · exact hiE
  · rw [mulVec_add_smul_apply, hiE, hiAd, mul_zero, add_zero]

/-- Blocked tail predicate: an infinite sequence of consecutive
feasible MSD iterates where every step is blocked, `‖d(x^{(k)})‖` stays uniformly bounded away
from zero, and step lengths `Δ^{(k)}` are summable. -/
def IsBlockedTail (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  xSeq 0 ∈ qpPolyhedron A b ∧ (∀ k : ℕ, xSeq (k + 1) = msdNext Q A b c (xSeq k)) ∧
    (∀ k : ℕ, IsBlockedStep Q A b c (xSeq k)) ∧
    (∃ θ > 0, ∀ k : ℕ, θ ≤ ‖slowDirection Q A b c (xSeq k)‖) ∧
    Summable (fun k : ℕ ↦ (msdStep Q A b c (xSeq k)).toReal)
theorem isBlockedTail_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsBlockedTail Q A b c xSeq = (xSeq 0 ∈ qpPolyhedron A b ∧
      (∀ k : ℕ, xSeq (k + 1) = msdNext Q A b c (xSeq k)) ∧
      (∀ k : ℕ, IsBlockedStep Q A b c (xSeq k)) ∧
      (∃ θ > 0, ∀ k : ℕ, θ ≤ ‖slowDirection Q A b c (xSeq k)‖) ∧
      Summable (fun k : ℕ ↦ (msdStep Q A b c (xSeq k)).toReal)) := by
  rw [IsBlockedTail]
@[simp, grind =] theorem isBlockedTail_iff {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsBlockedTail Q A b c xSeq ↔ xSeq 0 ∈ qpPolyhedron A b ∧
      (∀ k : ℕ, xSeq (k + 1) = msdNext Q A b c (xSeq k)) ∧
      (∀ k : ℕ, IsBlockedStep Q A b c (xSeq k)) ∧
      (∃ θ > 0, ∀ k : ℕ, θ ≤ ‖slowDirection Q A b c (xSeq k)‖) ∧
      Summable (fun k : ℕ ↦ (msdStep Q A b c (xSeq k)).toReal) :=
  Iff.of_eq (isBlockedTail_def Q A b c xSeq)

namespace IsBlockedTail
variable {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
theorem mem_qpPolyhedron (ht : IsBlockedTail Q A b c xSeq) :
    ∀ k : ℕ, xSeq k ∈ qpPolyhedron A b
  | 0 => ht.1
  | k + 1 => ht.2.1 k ▸ msdNext_mem_qpPolyhedron (ht.mem_qpPolyhedron k)
theorem succ_eq (ht : IsBlockedTail Q A b c xSeq) (k : ℕ) :
    xSeq (k + 1) = msdNext Q A b c (xSeq k) := ht.2.1 k
theorem isBlockedStep (ht : IsBlockedTail Q A b c xSeq) (k : ℕ) :
    IsBlockedStep Q A b c (xSeq k) := ht.2.2.1 k
theorem exists_norm_ge (ht : IsBlockedTail Q A b c xSeq) :
    ∃ θ > 0, ∀ k : ℕ, θ ≤ ‖slowDirection Q A b c (xSeq k)‖ := ht.2.2.2.1
theorem summable_msdStep (ht : IsBlockedTail Q A b c xSeq) :
    Summable (fun k ↦ (msdStep Q A b c (xSeq k)).toReal) := ht.2.2.2.2
theorem msdStep_ne_top (ht : IsBlockedTail Q A b c xSeq) (k : ℕ) :
    msdStep Q A b c (xSeq k) ≠ ⊤ :=
  msdStep_ne_top_of_isBlockedStep (ht.isBlockedStep k)
theorem msdStep_toReal_pos (ht : IsBlockedTail Q A b c xSeq) (k : ℕ) :
    0 < (msdStep Q A b c (xSeq k)).toReal :=
  msdStep_toReal_pos_of_isBlockedStep (ht.mem_qpPolyhedron k) (ht.isBlockedStep k)
theorem succ_eq_add_smul (ht : IsBlockedTail Q A b c xSeq) (k : ℕ) : xSeq (k + 1) =
    xSeq k + (msdStep Q A b c (xSeq k)).toReal • slowDirection Q A b c (xSeq k) := by
  rw [ht.succ_eq k, msdNext_eq_add_smul_of_isBlockedStep (ht.isBlockedStep k)]
theorem shift (ht : IsBlockedTail Q A b c xSeq) (K : ℕ) :
    IsBlockedTail Q A b c (fun k ↦ xSeq (K + k)) := by
  refine ⟨ht.mem_qpPolyhedron K, fun k ↦ ?_, fun k ↦ ht.isBlockedStep (K + k), ?_, ?_⟩
  · dsimp only; rw [show K + (k + 1) = (K + k) + 1 by omega]; exact ht.succ_eq (K + k)
  · obtain ⟨θ, hθ, hnorm⟩ := ht.exists_norm_ge; exact ⟨θ, hθ, fun k ↦ hnorm (K + k)⟩
  · exact summable_nat_add_tail ht.summable_msdStep K
end IsBlockedTail

/-- Tail extraction: along an infinite MSD trajectory with finite
steps, directions bounded away from zero, and objective values bounded below, only finitely many
steps satisfy `1 / λ_max ≤ Δ^{(k)}`, and the tail after all such steps forms a blocked tail. -/
theorem lem_tail_extraction (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hfin : ∀ k : ℕ, msdStep Q A b c (msdIter Q A b c x₀ k) ≠ ⊤)
    (hθ : ∃ θ > 0, ∀ k : ℕ, θ ≤ ‖slowDirection Q A b c (msdIter Q A b c x₀ k)‖)
    (hbdd : BddBelow (Set.range (fun k : ℕ ↦ quadFun Q c (msdIter Q A b c x₀ k)))) :
    {k : ℕ | (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) ≤
        msdStep Q A b c (msdIter Q A b c x₀ k)}.Finite ∧
      ∃ K₀ : ℕ, IsBlockedTail Q A b c (fun k ↦ msdIter Q A b c x₀ (K₀ + k)) := by
  classical
  set x := msdIter Q A b c x₀
  set Δ : ℕ → ℝ := fun k ↦ (msdStep Q A b c (x k)).toReal
  obtain ⟨θ, hθ_pos, hnorm_ge⟩ := hθ
  obtain ⟨B, hB⟩ := hbdd
  have hdec : ∀ k : ℕ, Δ k * θ ^ 2 / 2 ≤ quadFun Q c (x k) - quadFun Q c (x (k + 1)) := fun k ↦ by
    have hd_ne := norm_ne_zero_iff.mp (lt_of_lt_of_le hθ_pos (hnorm_ge k)).ne'
    have hstep :=
      quadFun_msdNext_le_sub_msdStep hQ (msdIter_mem_qpPolyhedron hx₀ k) hd_ne (hfin k)
    have hsq := pow_le_pow_left₀ hθ_pos.le (hnorm_ge k) 2
    have hΔ0 : 0 ≤ Δ k := ENNReal.toReal_nonneg
    have hmul : Δ k * θ ^ 2 / 2 ≤ Δ k * ‖slowDirection Q A b c (x k)‖ ^ 2 / 2 := by gcongr
    rw [show x (k + 1) = msdNext Q A b c (x k) from msdIter_succ _ _ _ _ _ _]; linarith
  have hsum_bd : ∀ N : ℕ, ∑ k ∈ Finset.range N, Δ k ≤ 2 * (quadFun Q c x₀ - B) / θ ^ 2 := by
    intro N
    have htel := (Finset.sum_le_sum fun k _ ↦ hdec k).trans_eq
      (Finset.sum_range_sub' (fun k ↦ quadFun Q c (x k)) N)
    have hBN : B ≤ quadFun Q c (x N) := hB ⟨N, rfl⟩
    have hx0 : x 0 = x₀ := msdIter_zero Q A b c x₀
    have hfac : ∑ k ∈ Finset.range N, (Δ k * θ ^ 2 / 2) =
        (∑ k ∈ Finset.range N, Δ k) * (θ ^ 2 / 2) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hθ2 : 0 < θ ^ 2 / 2 := by positivity
    rw [hfac, hx0] at htel
    have hle : ∑ k ∈ Finset.range N, Δ k ≤ (quadFun Q c x₀ - B) / (θ ^ 2 / 2) :=
      (le_div_iff₀ hθ2).mpr (by linarith)
    exact hle.trans_eq (by rw [div_div_eq_mul_div, mul_comm _ 2])
  have hΔ_sum : Summable Δ := summable_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg) hsum_bd
  set S : Set ℕ :=
    {k : ℕ | (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) ≤ msdStep Q A b c (x k)}
  have hS_fin : S.Finite := by
    by_cases hQ0 : opNormMat Q = 0
    · refine Set.finite_empty.subset fun k hk ↦ ?_
      change (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) ≤ msdStep Q A b c (x k) at hk
      rw [hQ0, ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero, top_le_iff] at hk
      exact absurd hk (hfin k)
    · have hQpos : 0 < opNormMat Q := lt_of_le_of_ne (opNormMat_nonneg Q) (Ne.symm hQ0)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp hΔ_sum.tendsto_atTop_zero).2 (1 / opNormMat Q) (by positivity))
      refine (Set.finite_lt_nat K).subset fun k hk ↦ ?_
      change k < K; refine lt_of_not_ge fun hge ↦ ?_
      change (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) ≤ msdStep Q A b c (x k) at hk
      have hinv :
          (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) = ENNReal.ofReal (1 / opNormMat Q) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos hQpos]
      have hk' : ENNReal.ofReal (1 / opNormMat Q) ≤ ENNReal.ofReal (Δ k) := by
        rw [ENNReal.ofReal_toReal (hfin k), ← hinv]; exact hk
      exact (hK k hge).not_ge ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hk')
  refine ⟨hS_fin, ?_⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k ≥ K₀, k ∉ S := by
    by_cases hne : S.Nonempty
    · obtain ⟨M, hM⟩ := hS_fin.bddAbove
      exact ⟨M + 1, fun k hk hmem ↦ Nat.not_succ_le_self M (hk.trans (hM hmem))⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun k _ hmem ↦ by simp [hne] at hmem⟩
  refine ⟨K₀, msdIter_mem_qpPolyhedron hx₀ K₀, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · dsimp only; rw [show K₀ + (k + 1) = (K₀ + k) + 1 by omega]; exact msdIter_succ _ _ _ _ _ _
  · have hlt_inv : msdStep Q A b c (x (K₀ + k)) < (1 : ℝ≥0∞) / ENNReal.ofReal (opNormMat Q) :=
      lt_of_not_ge (hK₀ (K₀ + k) (Nat.le_add_right K₀ k))
    have hd_ne := norm_ne_zero_iff.mp (lt_of_lt_of_le hθ_pos (hnorm_ge (K₀ + k))).ne'
    rcases isBlockedStep_or_isFullStep hd_ne with hb | hf
    · exact hb
    · exact absurd (one_div_opNormMat_le_msdStep_of_isFullStep hQ hf) hlt_inv.not_ge
  · exact ⟨θ, hθ_pos, fun k ↦ hnorm_ge (K₀ + k)⟩
  · exact summable_nat_add_tail hΔ_sum K₀

end BlockedStepsAndTailExtraction

/-! ### Residual growth, limit velocity, and recurring-index reduction -/

section ResidualGrowthAndLimitVelocity
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x : EuclideanSpace ℝ (Fin n)}

/-- Single-step residual growth bounds: comparing `d(x')`,
`d̃ = proj_{T_C(x')}(-∇f(x))`, and `d(x)`. -/
theorem lem_residual_growth (hx : x ∈ qpPolyhedron A b)
    (hd : slowDirection Q A b c x ≠ 0) (hfin : msdStep Q A b c x ≠ ⊤) :
    let x' := msdNext Q A b c x
    let dTilde :=
      Optimization.metricProj (Optimization.bouligandTangentCone (qpPolyhedron A b) x')
        (-quadGrad Q c x)
    ‖dTilde - slowDirection Q A b c x‖ ^ 2 ≤ ‖slowDirection Q A b c x‖ ^ 2 - ‖dTilde‖ ^ 2 ∧
      ‖slowDirection Q A b c x' - dTilde‖ ≤
        opNormMat Q * (msdStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ ∧
      ‖slowDirection Q A b c x'‖ ≤
        (1 + opNormMat Q * (msdStep Q A b c x).toReal) * ‖slowDirection Q A b c x‖ := by
  intro x' dTilde
  set p := nnlsSolLI Q A b c x
  have hp : IsLINNLSSolution Q A b c x p := isLINNLSSolution_nnlsSolLI hx
  have hp' := isLINNLSSolution_iff.mp hp
  have hp₀ := (isNNLSFeasible_iff.mp (isNNLSSolution_iff.mp hp'.1).1).1
  set J := activeSet p
  set K₁ : Set (EuclideanSpace ℝ (Fin n)) := {s | ∀ j : J, (A *ᵥ s.ofLp) j.1 ≤ 0}
  set K₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    Optimization.bouligandTangentCone (qpPolyhedron A b) x'
  have hx' : x' ∈ qpPolyhedron A b := msdNext_mem_qpPolyhedron hx
  have hK₂_sub : K₂ ⊆ K₁ := fun s hs j ↦ (mem_bouligandTangentCone_qpPolyhedron_iff hx').mp hs j.1
    (activeSet_subset_equicorrelationSet_msdNext hx hp'.1 j.2)
  have hK₁_cl : IsClosed K₁ := by
    have heq : K₁ = ⋂ j : J, {s : EuclideanSpace ℝ (Fin n) | ⟪rowVec A j.1, s⟫_ℝ ≤ 0} := by
      ext s; simp [K₁]
    rw [heq]; exact isClosed_iInter fun _ ↦ isClosed_le (continuous_const.inner continuous_id)
      continuous_const
  have hK₁_cv : Convex ℝ K₁ := fun u hu v hv a b ha hb _ j ↦ by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu j))
      (mul_nonpos_of_nonneg_of_nonpos hb (hv j))
  have hK₁_cone : ∀ r : ℝ, 0 ≤ r → ∀ u ∈ K₁, r • u ∈ K₁ := fun r hr u hu j ↦ by
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hu ⊢
    exact mul_nonpos_of_nonneg_of_nonpos hr (hu j)
  have hp_nonneg : ∀ j : J, 0 ≤ lsMultiplier Q A c x J j := fun j ↦ by
    rw [← nnls_explicit_formula hx hp j]; exact hp₀ j.1
  have h1 : ‖dTilde - slowDirection Q A b c x‖ ^ 2 ≤
      ‖slowDirection Q A b c x‖ ^ 2 - ‖dTilde‖ ^ 2 := by
    rw [norm_sub_rev, slowDirection_eq_neg_nullProj_quadGrad hx hp,
      velocity_identity hp'.2 hp_nonneg]
    exact norm_sub_proj_sq_le_of_subset_cone ⟨0, fun _ ↦ by simp⟩ hK₁_cl hK₁_cv hK₁_cone
      ⟨0, Optimization.zero_mem_bouligandTangentCone hx'⟩
      (Optimization.isClosed_bouligandTangentCone (qpPolyhedron A b) x')
      (Optimization.convex_bouligandTangentCone (convex_qpPolyhedron A b) hx')
      (fun _ hr _ hu ↦ Optimization.smul_mem_bouligandTangentCone (convex_qpPolyhedron A b) hx'
        hr hu) hK₂_sub (-quadGrad Q c x)
  have h2 : ‖slowDirection Q A b c x' - dTilde‖ ≤
      opNormMat Q * (msdStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ := by
    have hlip := (Optimization.lipschitzWith_one_metricProj K₂).dist_le_mul
      (-quadGrad Q c x') (-quadGrad Q c x)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, neg_sub_neg] at hlip
    have hnext : x' = x + (msdStep Q A b c x).toReal • slowDirection Q A b c x := by
      dsimp [x']; rw [msdNext_def]; split_ifs with h
      · exact absurd h (not_or.mpr ⟨hd, hfin⟩)
      · rfl
    have hdiff : quadGrad Q c x' - quadGrad Q c x =
        (msdStep Q A b c x).toReal • Q.toEuclideanLin (slowDirection Q A b c x) := by
      rw [quadGrad_sub, hnext, add_sub_cancel_left, map_smul]
    calc ‖slowDirection Q A b c x' - dTilde‖
        ≤ ‖quadGrad Q c x - quadGrad Q c x'‖ := by rw [slowDirection_def]; exact hlip
      _ = ‖quadGrad Q c x' - quadGrad Q c x‖ := norm_sub_rev _ _
      _ = (msdStep Q A b c x).toReal * ‖Q.toEuclideanLin (slowDirection Q A b c x)‖ := by
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ opNormMat Q * (msdStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ := by
          nlinarith [norm_toEuclideanLin_le_opNormMat Q (slowDirection Q A b c x),
            ENNReal.toReal_nonneg (a := msdStep Q A b c x)]
  have h3 : ‖slowDirection Q A b c x'‖ ≤
      (1 + opNormMat Q * (msdStep Q A b c x).toReal) * ‖slowDirection Q A b c x‖ := by
    have hdTilde_le : ‖dTilde‖ ≤ ‖slowDirection Q A b c x‖ :=
      le_of_sq_le_sq (by linarith [h1, sq_nonneg ‖dTilde - slowDirection Q A b c x‖])
        (norm_nonneg _)
    calc ‖slowDirection Q A b c x'‖
        = ‖(slowDirection Q A b c x' - dTilde) + dTilde‖ := by abel_nf
      _ ≤ ‖slowDirection Q A b c x' - dTilde‖ + ‖dTilde‖ := norm_add_le _ _
      _ ≤ (1 + opNormMat Q * (msdStep Q A b c x).toReal) * ‖slowDirection Q A b c x‖ := by
          linarith
  exact ⟨h1, h2, h3⟩

/-- Uniform direction norm bound `B₀ = ‖d^{(0)}‖ exp(λ_max ∑_l Δ^{(l)})` along a blocked tail. -/
def tailBound (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖slowDirection Q A b c (xSeq 0)‖ *
    Real.exp (opNormMat Q * ∑' l : ℕ, (msdStep Q A b c (xSeq l)).toReal)
theorem tailBound_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    tailBound Q A b c xSeq = ‖slowDirection Q A b c (xSeq 0)‖ *
      Real.exp (opNormMat Q * ∑' l : ℕ, (msdStep Q A b c (xSeq l)).toReal) := by
  rw [tailBound]
theorem tailBound_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ tailBound Q A b c xSeq := by rw [tailBound_def]; positivity

/-- Equation `\label{eq:tail_dir_bound}`: along any blocked tail, `‖d^{(k)}‖ ≤ B₀` for all `k`. -/
theorem norm_slowDirection_le_tailBound
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq) (k : ℕ) :
    ‖slowDirection Q A b c (xSeq k)‖ ≤ tailBound Q A b c xSeq := by
  set Δ : ℕ → ℝ := fun l ↦ (msdStep Q A b c (xSeq l)).toReal
  have hΔ0 : ∀ l, 0 ≤ Δ l := fun _ ↦ ENNReal.toReal_nonneg
  have hprod : ∀ l : ℕ, ‖slowDirection Q A b c (xSeq l)‖ ≤
      ‖slowDirection Q A b c (xSeq 0)‖ * ∏ i ∈ Finset.range l, (1 + opNormMat Q * Δ i) := by
    intro l; induction l with
    | zero => simp
    | succ l ih =>
      have hres := (lem_residual_growth (ht.mem_qpPolyhedron l)
        (isBlockedStep_iff.mp (ht.isBlockedStep l)).1 (ht.msdStep_ne_top l)).2.2
      rw [← ht.succ_eq l] at hres
      have hnonneg : 0 ≤ 1 + opNormMat Q * Δ l := by positivity [opNormMat_nonneg Q, hΔ0 l]
      rw [Finset.prod_range_succ]
      exact hres.trans ((mul_le_mul_of_nonneg_left ih hnonneg).trans_eq (by ring))
  have hexp_prod : ∏ i ∈ Finset.range k, (1 + opNormMat Q * Δ i) ≤
      Real.exp (opNormMat Q * ∑ i ∈ Finset.range k, Δ i) :=
    (Finset.prod_le_prod₀ (fun i _ ↦ by positivity [opNormMat_nonneg Q, hΔ0 i])
      fun i _ ↦ by simpa [add_comm] using Real.add_one_le_exp (opNormMat Q * Δ i)).trans_eq
      (by rw [← Real.exp_sum, ← Finset.mul_sum])
  have hsum_le := ht.summable_msdStep.sum_le_tsum (Finset.range k) fun _ _ ↦ ENNReal.toReal_nonneg
  have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le (opNormMat_nonneg Q))
  rw [tailBound_def]
  exact (hprod k).trans (mul_le_mul_of_nonneg_left (hexp_prod.trans hexp_le) (norm_nonneg _))

/-- Any blocked tail converges to a feasible limit `xBar ∈ qpPolyhedron A b`. -/
theorem exists_tendsto_of_isBlockedTail
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq) :
    ∃ xBar ∈ qpPolyhedron A b, Tendsto xSeq atTop (𝓝 xBar) := by
  have hdist : ∀ k : ℕ, dist (xSeq k) (xSeq (k + 1)) ≤
      tailBound Q A b c xSeq * (msdStep Q A b c (xSeq k)).toReal := fun k ↦ by
    rw [dist_eq_norm, ht.succ_eq_add_smul k, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_slowDirection_le_tailBound ht k) ENNReal.toReal_nonneg
  have hcauchy := cauchySeq_of_dist_le_of_summable _ hdist
    (ht.summable_msdStep.mul_left (tailBound Q A b c xSeq))
  obtain ⟨xBar, hxBar⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨xBar, (isClosed_qpPolyhedron A b).mem_of_tendsto hxBar
    (Eventually.of_forall ht.mem_qpPolyhedron), hxBar⟩

/-- A sequence `f : ℕ → α` is recurring when every value it takes occurs infinitely often. -/
def IsRecurring {α : Type*} (f : ℕ → α) : Prop := ∀ k : ℕ, ∃ᶠ l in atTop, f l = f k
theorem isRecurring_def {α : Type*} (f : ℕ → α) :
    IsRecurring f = ∀ k : ℕ, ∃ᶠ l in atTop, f l = f k := by
  rw [IsRecurring]
@[simp, grind =] theorem isRecurring_iff {α : Type*} {f : ℕ → α} :
    IsRecurring f ↔ ∀ k : ℕ, ∃ᶠ l in atTop, f l = f k :=
  Iff.of_eq (isRecurring_def f)

private lemma exists_shift_isRecurring_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ K : ℕ, IsRecurring (fun k ↦ f (K + k)) := by
  classical
  have hall : ∀ᶠ l in atTop, ∀ a : α, (¬ ∃ᶠ r in atTop, f r = a) → f l ≠ a := by
    rw [Filter.eventually_all]; intro a; by_cases ha : ¬ ∃ᶠ r in atTop, f r = a
    · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.not_frequently.mp ha)
      exact Filter.eventually_atTop.mpr ⟨K, fun l hl _ ↦ hK l hl⟩
    · exact Eventually.of_forall fun _ h ↦ absurd h ha
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hall
  refine ⟨K, fun k ↦ ?_⟩
  have hfreq : ∃ᶠ l in atTop, f l = f (K + k) := by
    by_contra hnot; exact hK (K + k) (Nat.le_add_right K k) (f (K + k)) hnot rfl
  rw [Filter.frequently_atTop] at hfreq ⊢; intro a; obtain ⟨l, hl, hfl⟩ := hfreq (K + a)
  exact ⟨l - K, by omega, by dsimp only; rwa [Nat.add_sub_cancel' (by omega : K ≤ l)]⟩

/-- Discarding finitely many initial steps ensures both the active sets `activeSet (pSeq k)`
and the chosen blocking walls `iSeq k` recur infinitely often. -/
theorem exists_recurring_shift (pSeq : ℕ → Fin m → ℝ) (iSeq : ℕ → Fin m) :
    ∃ K_rec : ℕ, IsRecurring (fun k ↦ activeSet (pSeq (K_rec + k))) ∧
      IsRecurring (fun k ↦ iSeq (K_rec + k)) := by
  obtain ⟨K₁, hK₁⟩ := exists_shift_isRecurring_finite (fun k ↦ activeSet (pSeq k))
  obtain ⟨K₂, hK₂⟩ := exists_shift_isRecurring_finite (fun k ↦ iSeq (K₁ + k))
  refine ⟨K₁ + K₂, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk := hK₁ (K₂ + k); rw [Filter.frequently_atTop] at hk ⊢; intro a
    obtain ⟨l, hl, hfl⟩ := hk (K₂ + a)
    exact ⟨l - K₂, by omega, by simpa only [add_assoc, show K₂ + (l - K₂) = l by omega] using hfl⟩
  · simpa only [add_assoc] using hK₂ k

/-- Remaining step-length sum `σ_k = ∑_{l ≥ k} Δ^{(l)}`. -/
def tailSigma (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  ∑' l : ℕ, (msdStep Q A b c (xSeq (k + l))).toReal
theorem tailSigma_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tailSigma Q A b c xSeq k = ∑' l : ℕ, (msdStep Q A b c (xSeq (k + l))).toReal := by
  rw [tailSigma]

theorem tailSigma_summable {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    (k : ℕ) : Summable (fun l : ℕ ↦ (msdStep Q A b c (xSeq (k + l))).toReal) :=
  summable_nat_add_tail ht.summable_msdStep k

theorem tailSigma_pos {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    (k : ℕ) : 0 < tailSigma Q A b c xSeq k := by
  have hle : (msdStep Q A b c (xSeq (k + 0))).toReal ≤ tailSigma Q A b c xSeq k :=
    (tailSigma_summable ht k).le_tsum 0 fun _ _ ↦ ENNReal.toReal_nonneg
  exact lt_of_lt_of_le (ht.msdStep_toReal_pos k) (by simpa using hle)

theorem tailSigma_succ {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    (k : ℕ) : tailSigma Q A b c xSeq k =
      (msdStep Q A b c (xSeq k)).toReal + tailSigma Q A b c xSeq (k + 1) := by
  rw [tailSigma_def, (tailSigma_summable ht k).tsum_eq_zero_add, add_zero, tailSigma_def]
  congr 1; exact tsum_congr fun l ↦ by rw [show k + (l + 1) = k + 1 + l by omega]

theorem tailSigma_antitone {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (ht : IsBlockedTail Q A b c xSeq) :
    Antitone (tailSigma Q A b c xSeq) := antitone_nat_of_succ_le fun k ↦ by
  linarith [tailSigma_succ ht k, ENNReal.toReal_nonneg (a := msdStep Q A b c (xSeq k))]

theorem tailSigma_tendsto_zero {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (ht : IsBlockedTail Q A b c xSeq) : Tendsto (tailSigma Q A b c xSeq) atTop (𝓝 0) :=
  tailSum_tendsto_zero ht.summable_msdStep

/-- Along any recurring blocked tail with direction limit `vBar`, `0 < ‖vBar‖`,
`-P^⊥_J ∇f(xBar) = vBar`, and `vBar ∈ ker A_J` for every occurring active set `J`. -/
theorem eq_of_tendsto_slowDirection
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    {xBar vBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto xSeq atTop (𝓝 xBar))
    (hvBar : Tendsto (fun k ↦ slowDirection Q A b c (xSeq k)) atTop (𝓝 vBar))
    {pSeq : ℕ → Fin m → ℝ} (hp : ∀ k : ℕ, IsLINNLSSolution Q A b c (xSeq k) (pSeq k))
    (hJ_rec : IsRecurring (fun k ↦ activeSet (pSeq k))) :
    0 < ‖vBar‖ ∧
      (∀ k : ℕ, -(nullProj A (activeSet (pSeq k))).toEuclideanLin (quadGrad Q c xBar) = vBar) ∧
      (∀ k : ℕ, ∀ i ∈ activeSet (pSeq k), (A *ᵥ vBar.ofLp) i = 0) := by
  obtain ⟨θ, hθ_pos, hnorm_ge⟩ := ht.exists_norm_ge
  have hvBar_pos : 0 < ‖vBar‖ :=
    lt_of_lt_of_le hθ_pos (ge_of_tendsto hvBar.norm (Eventually.of_forall hnorm_ge))
  have hd_eq : ∀ k : ℕ,
      -(nullProj A (activeSet (pSeq k))).toEuclideanLin (quadGrad Q c xBar) = vBar := fun k ↦ by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
        -(nullProj A (activeSet (pSeq k))).toEuclideanLin (quadGrad Q c z)) :=
      ((nullProj A (activeSet (pSeq k))).toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_quadGrad Q c)).neg
    have hfreq : ∃ᶠ l in atTop,
        -(nullProj A (activeSet (pSeq k))).toEuclideanLin (quadGrad Q c (xSeq l)) =
          slowDirection Q A b c (xSeq l) :=
      (isRecurring_iff.mp hJ_rec k).mono fun l hl ↦ by
        rw [← hl, ← slowDirection_eq_neg_nullProj_quadGrad (ht.mem_qpPolyhedron l) (hp l)]
    exact eq_of_tendsto_of_frequently_eq ((hcont.tendsto xBar).comp hxBar) hvBar hfreq
  refine ⟨hvBar_pos, hd_eq, fun k i hi ↦ ?_⟩
  rw [← hd_eq k, WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply,
    mulVec_nullProj_apply_of_mem hi, neg_zero]

/-- Limit velocity: along a blocked tail with limit `xBar` and
recurring active sets `J^{(k)} = activeSet (pSeq k)`, the directions `d^{(k)}` converge to a
single nonzero limit `vBar` satisfying `-P^⊥_{J^{(k)}} ∇f(xBar) = vBar` and
`vBar ∈ ker A_{J^{(k)}}`. -/
theorem prop_limit_velocity
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto xSeq atTop (𝓝 xBar))
    {pSeq : ℕ → Fin m → ℝ} (hp : ∀ k : ℕ, IsLINNLSSolution Q A b c (xSeq k) (pSeq k))
    (hJ_rec : IsRecurring (fun k ↦ activeSet (pSeq k))) :
    ∃ vBar : EuclideanSpace ℝ (Fin n),
      0 < ‖vBar‖ ∧
      Tendsto (fun k ↦ slowDirection Q A b c (xSeq k)) atTop (𝓝 vBar) ∧
      (∀ k : ℕ, -(nullProj A (activeSet (pSeq k))).toEuclideanLin (quadGrad Q c xBar) = vBar) ∧
      (∀ k : ℕ, ∀ i ∈ activeSet (pSeq k), (A *ᵥ vBar.ofLp) i = 0) := by
  classical
  set d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ slowDirection Q A b c (xSeq k)
  set Δ : ℕ → ℝ := fun k ↦ (msdStep Q A b c (xSeq k)).toReal
  set B₀ : ℝ := tailBound Q A b c xSeq
  set σ : ℕ → ℝ := tailSigma Q A b c xSeq
  have hΔ0 : ∀ l, 0 ≤ Δ l := fun _ ↦ ENNReal.toReal_nonneg
  let dTilde : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    Optimization.metricProj
      (Optimization.bouligandTangentCone (qpPolyhedron A b) (xSeq (k + 1)))
      (-quadGrad Q c (xSeq k))
  have hd_le : ∀ k, ‖d k‖ ≤ B₀ := norm_slowDirection_le_tailBound ht
  have hres : ∀ k, ‖dTilde k - d k‖ ^ 2 ≤ ‖d k‖ ^ 2 - ‖dTilde k‖ ^ 2 ∧
      ‖d (k + 1) - dTilde k‖ ≤ opNormMat Q * Δ k * ‖d k‖ ∧
      ‖d (k + 1)‖ ≤ (1 + opNormMat Q * Δ k) * ‖d k‖ := fun k ↦ by
    have h := lem_residual_growth (ht.mem_qpPolyhedron k)
      (isBlockedStep_iff.mp (ht.isBlockedStep k)).1 (ht.msdStep_ne_top k)
    rwa [← ht.succ_eq k] at h
  have hdiff_tilde : ∀ k, ‖d (k + 1) - dTilde k‖ ≤ opNormMat Q * B₀ * Δ k := fun k ↦ by
    have hm := mul_le_mul_of_nonneg_left (hd_le k) (mul_nonneg (opNormMat_nonneg Q) (hΔ0 k))
    exact (hres k).2.1.trans (by nlinarith)
  set s : ℕ → ℝ := fun k ↦ ‖d k‖ + opNormMat Q * B₀ * σ k
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun k ↦ by
    have hm := mul_le_mul_of_nonneg_left (hd_le k) (mul_nonneg (opNormMat_nonneg Q) (hΔ0 k))
    have h1 : ‖d (k + 1)‖ ≤ ‖d k‖ + opNormMat Q * B₀ * Δ k := by nlinarith [(hres k).2.2, hm]
    have hsig : opNormMat Q * B₀ * σ k =
        opNormMat Q * B₀ * Δ k + opNormMat Q * B₀ * σ (k + 1) := by
      change opNormMat Q * B₀ * tailSigma Q A b c xSeq k = _; rw [tailSigma_succ ht k]; ring
    dsimp [s]; linarith
  obtain ⟨θ, _, hnorm_ge⟩ := ht.exists_norm_ge
  have hs_bdd : BddBelow (Set.range s) := ⟨θ, by
    rintro _ ⟨k, rfl⟩
    have h0 : 0 ≤ opNormMat Q * B₀ * σ k := mul_nonneg (mul_nonneg (opNormMat_nonneg Q)
      (tailBound_nonneg Q A b c xSeq)) (tailSigma_pos ht k).le
    linarith [hnorm_ge k]⟩
  have hnorm_lim : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 (⨅ k, s k)) := by
    have hsub := (tendsto_atTop_ciInf hs_anti hs_bdd).sub
      ((tailSigma_tendsto_zero ht).const_mul (opNormMat Q * B₀))
    simp only [mul_zero, sub_zero] at hsub; exact hsub.congr fun k ↦ by dsimp [s]; ring
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) := ht.summable_msdStep.tendsto_atTop_zero
  have hjump : ∀ k : ℕ, ‖dTilde k - d k‖ ^ 2 ≤ ‖d k‖ ^ 2 - ‖d (k + 1)‖ ^ 2 +
      2 * (opNormMat Q * B₀ ^ 2) * Δ k + (opNormMat Q * B₀ * Δ k) ^ 2 := fun k ↦ by
    have hTilde_le_B0 : ‖dTilde k‖ ≤ B₀ :=
      (le_of_sq_le_sq (by linarith [(hres k).1, sq_nonneg ‖dTilde k - d k‖])
        (norm_nonneg _)).trans (hd_le k)
    have htri : ‖d (k + 1)‖ ≤ ‖dTilde k‖ + opNormMat Q * B₀ * Δ k := by
      have := (norm_add_le (d (k + 1) - dTilde k) (dTilde k)).trans_eq' (by rw [sub_add_cancel])
      linarith [hdiff_tilde k]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hfac : 0 ≤ opNormMat Q * B₀ * Δ k :=
      mul_nonneg (mul_nonneg (opNormMat_nonneg Q) (tailBound_nonneg Q A b c xSeq)) (hΔ0 k)
    have hcross : ‖dTilde k‖ * (opNormMat Q * B₀ * Δ k) ≤ opNormMat Q * B₀ ^ 2 * Δ k := by
      nlinarith [mul_le_mul_of_nonneg_right hTilde_le_B0 hfac]
    nlinarith [(hres k).1, hsq1, hcross]
  have hrhs_lim : Tendsto (fun k ↦ ‖d k‖ ^ 2 - ‖d (k + 1)‖ ^ 2 +
      2 * (opNormMat Q * B₀ ^ 2) * Δ k + (opNormMat Q * B₀ * Δ k) ^ 2) atTop (𝓝 0) := by
    have hsub_sq := (hnorm_lim.pow 2).sub ((hnorm_lim.comp (tendsto_add_atTop_nat 1)).pow 2)
    simpa using (hsub_sq.add (hΔ_lim.const_mul (2 * (opNormMat Q * B₀ ^ 2)))).add
      ((hΔ_lim.const_mul (opNormMat Q * B₀)).pow 2)
  have hjump_lim : Tendsto (fun k ↦ ‖dTilde k - d k‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using
      (squeeze_zero (fun _ ↦ sq_nonneg _) hjump hrhs_lim).sqrt
  have hstep_diff_lim : Tendsto (fun k ↦ ‖d (k + 1) - d k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      (norm_sub_le_norm_sub_add_norm_sub _ (dTilde k) _).trans
        (add_le_add (hdiff_tilde k) le_rfl))
      (by simpa using (hΔ_lim.const_mul (opNormMat Q * B₀)).add hjump_lim)
  let dBar : Finset (Fin m) → EuclideanSpace ℝ (Fin n) := fun J ↦
    -(nullProj A J).toEuclideanLin (quadGrad Q c xBar)
  let D : Finset (EuclideanSpace ℝ (Fin n)) := (Finset.univ : Finset (Finset (Fin m))).image dBar
  let diffs : Finset ℝ :=
    ((D ×ˢ D).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ ‖p.1 - p.2‖)
  let twoRho : ℝ := if hne : diffs.Nonempty then diffs.min' hne else 2
  have htwoRho_pos : 0 < twoRho := by
    dsimp [twoRho]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; rintro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    · norm_num
  have hsep : ∀ u ∈ D, ∀ v ∈ D, ‖u - v‖ < twoRho → u = v := fun u hu v hv hlt ↦ by
    by_contra hne
    have hmem : ‖u - v‖ ∈ diffs := Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hne⟩, rfl⟩
    have hmin : twoRho ≤ ‖u - v‖ := by
      dsimp [twoRho]; split_ifs with hne'
      · exact Finset.min'_le _ _ hmem
      · exact absurd ⟨_, hmem⟩ hne'
    linarith
  have hd_err : ∀ k : ℕ, ‖d k - dBar (activeSet (pSeq k))‖ ≤ opNormMat Q * ‖xSeq k - xBar‖ :=
    fun k ↦ by
      have hdiff : d k - dBar (activeSet (pSeq k)) =
          -(nullProj A (activeSet (pSeq k))).toEuclideanLin
            (Q.toEuclideanLin (xSeq k - xBar)) := by
        dsimp [d, dBar]
        rw [slowDirection_eq_neg_nullProj_quadGrad (ht.mem_qpPolyhedron k) (hp k),
          neg_sub_neg, ← map_sub, quadGrad_sub, ← neg_sub (xSeq k) xBar, map_neg, map_neg]
      rw [hdiff, norm_neg]
      exact (norm_nullProj_apply_le A _ _).trans (norm_toEuclideanLin_le_opNormMat Q _)
  have hx_norm_lim : Tendsto (fun k ↦ ‖xSeq k - xBar‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hxBar
  have hbar_step_lim : Tendsto (fun k ↦ ‖d (k + 1) - d k‖ + opNormMat Q * ‖xSeq k - xBar‖ +
      opNormMat Q * ‖xSeq (k + 1) - xBar‖) atTop (𝓝 0) := by
    simpa using (hstep_diff_lim.add (hx_norm_lim.const_mul (opNormMat Q))).add
      ((hx_norm_lim.comp (tendsto_add_atTop_nat 1)).const_mul (opNormMat Q))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hbar_step_lim).2 twoRho htwoRho_pos)
  have hbar_const : ∀ k ≥ K, dBar (activeSet (pSeq k)) = dBar (activeSet (pSeq K)) := by
    intro k hk; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.add_succ]
      have hle_tri : ‖dBar (activeSet (pSeq (K + r + 1))) - dBar (activeSet (pSeq (K + r)))‖ ≤
          ‖d (K + r + 1) - d (K + r)‖ + opNormMat Q * ‖xSeq (K + r) - xBar‖ +
            opNormMat Q * ‖xSeq (K + r + 1) - xBar‖ := by
        have htri : dBar (activeSet (pSeq (K + r + 1))) - dBar (activeSet (pSeq (K + r))) =
            (d (K + r + 1) - d (K + r)) + (d (K + r) - dBar (activeSet (pSeq (K + r)))) -
              (d (K + r + 1) - dBar (activeSet (pSeq (K + r + 1)))) := by abel
        rw [htri]
        have h1 := (norm_sub_le ((d (K + r + 1) - d (K + r)) +
            (d (K + r) - dBar (activeSet (pSeq (K + r)))))
          (d (K + r + 1) - dBar (activeSet (pSeq (K + r + 1))))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
        linarith [hd_err (K + r), hd_err (K + r + 1)]
      exact (hsep _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (hle_tri.trans_lt (hK (K + r) (Nat.le_add_right K r)))).trans (ih (Nat.le_add_right K r))
  set vBar := dBar (activeSet (pSeq K))
  have hall_bar : ∀ k : ℕ, dBar (activeSet (pSeq k)) = vBar := fun k ↦ by
    obtain ⟨l, hl, hJl⟩ := (Filter.frequently_atTop.mp (isRecurring_iff.mp hJ_rec k)) K
    rw [← hJl, hbar_const l hl]
  have hd_tendsto : Tendsto d atTop (𝓝 vBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hx_norm_lim.const_mul (opNormMat Q))
    rw [← hall_bar k]; exact hd_err k
  obtain ⟨hvBar_pos, _, hker⟩ := eq_of_tendsto_slowDirection ht hxBar hd_tendsto hp hJ_rec
  exact ⟨vBar, hvBar_pos, hd_tendsto, hall_bar, hker⟩

end ResidualGrowthAndLimitVelocity

end Papers.arxiv_2610_30300
