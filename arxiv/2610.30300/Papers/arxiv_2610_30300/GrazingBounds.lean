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

public import Papers.arxiv_2610_30300.GrazingPiece

import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Active-Piece Sign, Positivity of Multipliers, and Breakpoint Positivity

Formalization of Step 3 of Appendix B.1: constraint signs along
`candidateCurve`, small-time strict positivity of the constructed
multipliers `grazingMultiplier`, and positivity of `grazingTauFeas`, `grazingTauJ`, and
`grazingTauStar` from Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon
(`arXiv:2610.30300`).

## Main declarations

- `eq_active_piece` (`\label{eq:active_piece}` and `0 < grazingTauFeas`).
- `grazingMultiplier_pos_small`: strict positivity of `grazingMultiplier` on `(0, δ)`.
- `grazingTauJ_pos`, `grazingTauStar_pos`: positivity of `grazingTauJ` and `grazingTauStar`.

## Source correspondence

Read against `sections/B_appendix_proofs.tex`
(lines 53–96, `arXiv:2610.30300`):
- `\label{eq:active_piece}` and `0 < τ^K_feas`: `eq_active_piece`.
- Strict positivity of `\label{eq:w_constructed}` and `0 < τ^K_J, τ^K_*`:
  `grazingMultiplier_pos_small`, `grazingTauJ_pos`, `grazingTauStar_pos`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Pointwise
open scoped RealInnerProductSpace Topology

/-! ### Private series tail, factorial, and sign helpers -/

private lemma tsum_split_Icc {α : Type*} [NormedAddCommGroup α]
    {f : ℕ → α} (hf : Summable f) (N : ℕ) :
    ∑' k : ℕ, f k = f 0 + (∑ r ∈ Finset.Icc 1 N, f r) + ∑' k : ℕ, f (k + (N + 1)) := by
  have hsplit := hf.sum_add_tsum_nat_add (N + 1)
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)] at hsplit
  rw [← hsplit, add_assoc]

private lemma real_exp_eq_tsum_div (x : ℝ) :
    Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma abs_div_factorial (x : ℝ) (k : ℕ) :
    |x / (k.factorial : ℝ)| = |x| / (k.factorial : ℝ) := by
  have hfac : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [abs_div, hfac]

private lemma eventually_neg_of_hasSum_first_neg {f : ℕ → ℝ} {F : ℝ → ℝ}
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hbound : ∀ k : ℕ, |f k| ≤ C * M ^ k)
    (hsum : ∀ τ : ℝ, HasSum (fun k : ℕ ↦ (τ ^ (k + 1) / ((k + 1).factorial : ℝ)) * f k) (F τ))
    {r : ℕ} (hzero : ∀ j < r, f j = 0) (hr_neg : f r < 0) :
    ∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ, F τ < 0 := by
  let tail : ℝ := C * M ^ (r + 1) * Real.exp M + 1
  have htail_pos : 0 < tail := by positivity
  let δ : ℝ := min 1 ((-f r) / (2 * tail))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (neg_pos.mpr hr_neg) (by positivity))
  refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
  have hτ_le1 : τ ≤ 1 := hτ.2.le.trans (min_le_left _ _)
  have hterm := hsum τ
  have hsplit := hterm.summable.sum_add_tsum_nat_add (r + 1)
  have hsum_pre : ∑ k ∈ Finset.range (r + 1),
      (τ ^ (k + 1) / ((k + 1).factorial : ℝ)) * f k =
      (τ ^ (r + 1) / ((r + 1).factorial : ℝ)) * f r := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [hzero k (Finset.mem_range.mp hk), mul_zero], zero_add]
  have hF_eq : F τ = (τ ^ (r + 1) / ((r + 1).factorial : ℝ)) * f r +
      ∑' k : ℕ, (τ ^ (k + r + 2) / ((k + r + 2).factorial : ℝ)) * f (k + (r + 1)) := by
    rw [← hterm.tsum_eq, ← hsplit, hsum_pre]
    exact congrArg _ (tsum_congr fun k ↦ by ring_nf)
  have hs_tail : Summable fun k : ℕ ↦
      (τ ^ (k + r + 2) / ((k + r + 2).factorial : ℝ)) * f (k + (r + 1)) :=
    ((summable_nat_add_iff (r + 1)).mpr hterm.summable).congr fun k ↦ by ring_nf
  have hdom : Summable fun k : ℕ ↦
      (τ ^ (r + 2) / ((r + 1).factorial : ℝ)) *
        (C * M ^ (r + 1) * (M ^ k / (k.factorial : ℝ))) :=
    ((Real.summable_pow_div_factorial M).mul_left _).mul_left _
  have hle_term : ∀ k : ℕ,
      ‖(τ ^ (k + r + 2) / ((k + r + 2).factorial : ℝ)) * f (k + (r + 1))‖ ≤
        (τ ^ (r + 2) / ((r + 1).factorial : ℝ)) *
          (C * M ^ (r + 1) * (M ^ k / (k.factorial : ℝ))) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_div_factorial, abs_of_pos (pow_pos hτ.1 _)]
    have hpow_le : τ ^ (k + r + 2) ≤ τ ^ (r + 2) := by
      rw [show k + r + 2 = (r + 2) + k by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hτ.1.le _) (pow_le_one₀ hτ.1.le hτ_le1)
    have hfac : ((r + 1).factorial : ℝ) * (k.factorial : ℝ) ≤ ((k + r + 2).factorial : ℝ) := by
      exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add (r + 1) k)).trans
        (Nat.factorial_le (by omega))
    have hdiv_le : τ ^ (k + r + 2) / ((k + r + 2).factorial : ℝ) ≤
        (τ ^ (r + 2) / ((r + 1).factorial : ℝ)) / (k.factorial : ℝ) := by
      rw [div_div]; exact div_le_div₀ (pow_nonneg hτ.1.le _) hpow_le (by positivity) hfac
    have hfk := hbound (k + (r + 1))
    rw [pow_add] at hfk
    calc (τ ^ (k + r + 2) / ((k + r + 2).factorial : ℝ)) * |f (k + (r + 1))|
        ≤ ((τ ^ (r + 2) / ((r + 1).factorial : ℝ)) / (k.factorial : ℝ)) *
            (C * (M ^ k * M ^ (r + 1))) :=
          mul_le_mul hdiv_le hfk (abs_nonneg _)
            (div_nonneg (div_nonneg (pow_nonneg hτ.1.le _) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _))
      _ = _ := by ring
  have hnorm_sum := (norm_tsum_le_tsum_norm hs_tail.norm).trans
    (hs_tail.norm.tsum_le_tsum hle_term hdom)
  rw [tsum_mul_left, tsum_mul_left, ← real_exp_eq_tsum_div M] at hnorm_sum
  have hreal_tail :
      ∑' k : ℕ, (τ ^ (k + r + 2) / ((k + r + 2).factorial : ℝ)) * f (k + (r + 1)) ≤
        (τ ^ (r + 2) / ((r + 1).factorial : ℝ)) * tail :=
    (le_abs_self _).trans (hnorm_sum.trans (mul_le_mul_of_nonneg_left
      (by dsimp [tail]; linarith) (div_nonneg (pow_nonneg hτ.1.le _) (Nat.cast_nonneg _))))
  have hτ_strict : τ * tail < -f r := by
    have h2 : τ * (2 * tail) < -f r :=
      (lt_div_iff₀ (by positivity)).mp (hτ.2.trans_le (min_le_right _ _))
    linarith [mul_nonneg hτ.1.le htail_pos.le]
  have hfac_pos : (0 : ℝ) < (τ ^ (r + 1) / ((r + 1).factorial : ℝ)) :=
    div_pos (pow_pos hτ.1 _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [hF_eq]
  calc (τ ^ (r + 1) / ((r + 1).factorial : ℝ)) * f r +
        ∑' k : ℕ, (τ ^ (k + r + 2) / ((k + r + 2).factorial : ℝ)) * f (k + (r + 1))
      ≤ (τ ^ (r + 1) / ((r + 1).factorial : ℝ)) * f r +
          (τ ^ (r + 2) / ((r + 1).factorial : ℝ)) * tail := by linarith
    _ = (τ ^ (r + 1) / ((r + 1).factorial : ℝ)) * (f r + τ * tail) := by rw [pow_succ]; ring
    _ < 0 := mul_neg_of_pos_of_neg hfac_pos (by linarith)

private lemma coeff_bound_grazingDir {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m))
    (hJG : Disjoint J G) (i : Fin m) :
    ∀ k : ℕ, |(A *ᵥ (grazingDir Q A d₀ J G k).ofLp) i| ≤
      (‖rowVec A i‖ * ‖d₀‖) * (opNormMat Q) ^ k := fun k ↦ by
  set K := grazingActiveSet Q A d₀ J G
  have hpow_le : ∀ r : ℕ,
      ‖((-(nullProj A K * Q)) ^ r).toEuclideanLin d₀‖ ≤ (opNormMat Q) ^ r * ‖d₀‖ := fun r ↦ by
    induction r with
    | zero =>
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin d₀ = d₀ := by
        apply WithLp.ofLp_injective 2; simp
      rw [pow_zero, h1, pow_zero, one_mul]
    | succ r ih =>
      have hcomp : ((-(nullProj A K * Q)) ^ (r + 1)).toEuclideanLin d₀ =
          (-(nullProj A K * Q)).toEuclideanLin
            (((-(nullProj A K * Q)) ^ r).toEuclideanLin d₀) := by
        apply WithLp.ofLp_injective 2
        rw [pow_succ', toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
          toEuclideanLin_apply_coord, Matrix.mulVec_mulVec]
      have hstep : ‖(-(nullProj A K * Q)).toEuclideanLin
            (((-(nullProj A K * Q)) ^ r).toEuclideanLin d₀)‖ ≤
          opNormMat Q * ‖((-(nullProj A K * Q)) ^ r).toEuclideanLin d₀‖ := by
        have hneg : (-(nullProj A K * Q)).toEuclideanLin
              (((-(nullProj A K * Q)) ^ r).toEuclideanLin d₀) =
            -((nullProj A K * Q).toEuclideanLin
              (((-(nullProj A K * Q)) ^ r).toEuclideanLin d₀)) := by
          apply WithLp.ofLp_injective 2; simp
        rw [hneg, norm_neg]
        exact norm_nullProj_mul_apply_le Q A K _
      rw [hcomp, pow_succ', mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih (opNormMat_nonneg Q))
  rw [← inner_rowVec_left, grazingDir_eq_pow_neg_nullProj_mul hJG k]
  calc |⟪rowVec A i, ((-(nullProj A K * Q)) ^ k).toEuclideanLin d₀⟫_ℝ|
      ≤ ‖rowVec A i‖ * ‖((-(nullProj A K * Q)) ^ k).toEuclideanLin d₀‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖rowVec A i‖ * ((opNormMat Q) ^ k * ‖d₀‖) :=
        mul_le_mul_of_nonneg_left (hpow_le k) (norm_nonneg _)
    _ = (‖rowVec A i‖ * ‖d₀‖) * (opNormMat Q) ^ k := by ring

/-! ### Active Piece, Strict Positivity of Multipliers, and Breakpoint Positivity -/

section ActivePieceAndBounds
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : Fin m → ℝ}

/-- Step 3 (constraint values): every `i ∈ R` vanishes identically along `y_K`, every
`i ∈ G \ (K ∪ R)` is strictly negative on a right neighborhood `(0, δ)`, and `0 < τ^K_feas(x₀)`.
Also establishes `\label{eq:active_piece}` on `(0, τ^K_feas(x₀))`. -/
theorem eq_active_piece (hx₀ : x₀ ∈ qpPolyhedron A b) (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) :
    let d₀ := slowDirection Q A b c x₀
    let J := activeSet p₀
    let G := grazingSet Q A b c x₀ p₀
    let K := grazingActiveSet Q A d₀ J G
    let R := grazingRidingSet Q A d₀ J G
    (∀ i ∈ R, ∀ τ : ℝ, (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i = b i) ∧
    (∀ i ∈ G \ (K ∪ R), ∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ,
      (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i < b i) ∧
    0 < grazingTauFeas Q A b c x₀ K ∧
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < grazingTauFeas Q A b c x₀ K →
      candidateCurve Q A b c x₀ K τ ∈ qpPolyhedron A b ∧
      equicorrelationSet A b (candidateCurve Q A b c x₀ K τ) = K ∪ R) := by
  intro d₀ J G K R
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  have hp₀_feas := (isNNLSSolution_iff.mp hp₀_sol).1
  have hJG : Disjoint J G := by
    rw [Finset.disjoint_right]; intro j hj; exact (mem_grazingSet_iff.mp hj).2.1
  have hJE : J ⊆ equicorrelationSet A b x₀ := activeSet_subset_equicorrelationSet hp₀_feas
  have hGE : G ⊆ equicorrelationSet A b x₀ := fun i hi ↦ (mem_grazingSet_iff.mp hi).1
  have hKE : K ⊆ equicorrelationSet A b x₀ :=
    (grazingActiveSet_subset Q A d₀ J G).trans (Finset.union_subset hJE hGE)
  have hdK : ∀ i ∈ K, (A *ᵥ d₀.ofLp) i = 0 := fun i hiK ↦ by
    rcases Finset.mem_union.mp (grazingActiveSet_subset Q A d₀ J G hiK) with hiJ | hiG
    · exact nnls_kkt_active_zero hx₀ hp₀_sol hiJ
    · exact (mem_grazingSet_iff.mp hiG).2.2
  have hR_val : ∀ i ∈ R, ∀ τ : ℝ, (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i = b i := by
    intro i hiR τ
    have hiG : i ∈ G := grazingRidingSet_subset Q A d₀ J G hiR
    have hhas := hasSum_grazingCand_sub (Q := Q) (c := c) (p₀ := p₀) (hGE hiG) τ
    have hcoeff0 : ∀ k : ℕ, (A *ᵥ (grazingDir Q A d₀ J G k).ofLp) i = 0 := fun k ↦ by
      cases k with
      | zero => exact (grazingDir_zero Q A d₀ J G).symm ▸ (mem_grazingSet_iff.mp hiG).2.2
      | succ k =>
        have hiU := grazingRidingSet_subset_grazingUndecided (Nat.succ_pos (k + 1)) hiR
        rw [(lem_final_set hJG (Nat.succ_pos k)).2.2.2.2.1]
        exact (eq_undecided (Nat.succ_pos k) hiU).2
    have hzero : (fun k : ℕ ↦ (τ ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (A *ᵥ (grazingDir Q A d₀ J G k).ofLp) i) = 0 :=
      funext fun k ↦ by simp [hcoeff0 k]
    have hhas0 : HasSum (0 : ℕ → ℝ) ((A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i - b i) := by
      simpa only [← hzero] using hhas
    exact sub_eq_zero.mp (hhas0.unique hasSum_zero)
  have hDrop_neg : ∀ i ∈ G \ (K ∪ R), ∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ,
      (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i < b i := by
    intro i hi
    obtain ⟨r, hr1, _, hiD, hprev⟩ := exists_dropStage_of_mem_sdiff hi
    have hiG : i ∈ G := (Finset.mem_sdiff.mp hi).1
    have hzero : ∀ j < r, (A *ᵥ (grazingDir Q A d₀ J G j).ofLp) i = 0 := fun j hj ↦ by
      cases j with
      | zero => exact (grazingDir_zero Q A d₀ J G).symm ▸ (mem_grazingSet_iff.mp hiG).2.2
      | succ j =>
        rw [(lem_final_set hJG (Nat.succ_pos j)).2.2.2.2.1]
        exact (eq_undecided (Nat.succ_pos j) (hprev (j + 1) (Nat.succ_pos j) hj)).2
    have hr_neg : (A *ᵥ (grazingDir Q A d₀ J G r).ofLp) i < 0 := by
      rw [(lem_final_set hJG hr1).2.2.2.2.1, grazingStageZ_def]
      rw [grazingDrop_def] at hiD; exact (mem_grazingStepDrop_iff.mp hiD).2
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := eventually_neg_of_hasSum_first_neg
      (mul_nonneg (norm_nonneg (rowVec A i)) (norm_nonneg d₀)) (opNormMat_nonneg Q)
      (coeff_bound_grazingDir Q A d₀ J G hJG i)
      (hasSum_grazingCand_sub (hGE hiG)) hzero hr_neg
    exact ⟨δ, hδ_pos, fun τ hτ ↦ sub_neg.mp (hδ_lt τ hτ)⟩
  have hOutside_neg : ∀ i ∉ K ∪ R, ∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ,
      (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i < b i := fun i hiKR ↦ by
    by_cases hiG : i ∈ G
    · exact hDrop_neg i (Finset.mem_sdiff.mpr ⟨hiG, hiKR⟩)
    · refine cand_notMem_lt_b Q A b c x₀ K hx₀ fun hiE ↦
        lt_of_le_of_ne (nnls_kkt_primal hx₀ i hiE) fun h0 ↦ hiG (mem_grazingSet_iff.mpr
          ⟨hiE, fun hJ ↦ hiKR (Finset.mem_union_left _ (subset_grazingActiveSet _ _ _ _ _ hJ)),
            h0⟩)
  have hAll_neg : ∃ δ > 0, ∀ i ∉ K ∪ R, ∀ τ ∈ Ioo (0 : ℝ) δ,
      (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i < b i := by
    have hchoose : ∀ i : Fin m, ∃ δ : ℝ, 0 < δ ∧
        (i ∉ K ∪ R → ∀ τ ∈ Ioo (0 : ℝ) δ, (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i < b i) :=
      fun i ↦ by
        by_cases hi : i ∉ K ∪ R
        · obtain ⟨δ, hδ, hlt⟩ := hOutside_neg i hi; exact ⟨δ, hδ, fun _ ↦ hlt⟩
        · exact ⟨1, zero_lt_one, fun hnot ↦ absurd hnot hi⟩
    choose δf hδf_pos hδf_lt using hchoose
    by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
    · refine ⟨(Finset.univ : Finset (Fin m)).inf' hm δf,
        (Finset.lt_inf'_iff hm).mpr fun i _ ↦ hδf_pos i, fun i hi τ hτ ↦ ?_⟩
      exact hδf_lt i hi τ ⟨hτ.1, hτ.2.trans_le (Finset.inf'_le δf (Finset.mem_univ i))⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hm
      exact ⟨1, zero_lt_one, fun i _ _ _ ↦ absurd (Finset.mem_univ i)
        (by rw [hm]; exact Finset.notMem_empty _)⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_neg⟩ := hAll_neg
  have htauFeas_pos : 0 < grazingTauFeas Q A b c x₀ K := by
    have hle : ENNReal.ofReal δ₀ ≤ grazingTauFeas Q A b c x₀ K := by
      rw [grazingTauFeas_def, le_sInf_iff]
      rintro τ ⟨hτ_pos, hτ_top, i, hiK, ⟨s, hs0, hs_ne⟩, heq⟩
      by_contra! hlt
      have hiKR : i ∉ K ∪ R := fun hmem ↦ by
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hiK h1
        · exact hs_ne (hR_val i h2 s)
      exact (hδ₀_neg i hiKR τ.toReal ⟨ENNReal.toReal_pos hτ_pos.ne' hτ_top,
        (ENNReal.lt_ofReal_iff_toReal_lt hτ_top).mp hlt⟩).ne heq
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ₀_pos) hle
  have hstrict : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < grazingTauFeas Q A b c x₀ K →
      ∀ i ∉ K ∪ R, (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i < b i := by
    intro τ hτ_pos hτ_lt i hiKR
    let ε : ℝ := min (δ₀ / 2) (τ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ₀_pos) (half_pos hτ_pos)
    have hε_lt_δ : ε < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    have hε_lt_τ : ε < τ := (min_le_right _ _).trans_lt (half_lt_self hτ_pos)
    have hh_cont : Continuous fun s ↦ (A *ᵥ (candidateCurve Q A b c x₀ K s).ofLp) i - b i := by
      have heq : (fun s ↦ (A *ᵥ (candidateCurve Q A b c x₀ K s).ofLp) i - b i) =
          fun s ↦ ⟪rowVec A i, candidateCurve Q A b c x₀ K s⟫_ℝ - b i := funext fun _ ↦ by simp
      rw [heq]
      exact ((innerSL ℝ (rowVec A i)).continuous.comp
        (continuous_candidateCurve Q A b c x₀ K)).sub continuous_const
    by_contra hnot; push Not at hnot
    obtain ⟨s, hsI, hs0⟩ := intermediate_value_Icc hε_lt_τ.le hh_cont.continuousOn
      ⟨(sub_neg.mpr (hδ₀_neg i hiKR ε ⟨hε_pos, hε_lt_δ⟩)).le, sub_nonneg.mpr hnot⟩
    have hs_pos : 0 < s := hε_pos.trans_le hsI.1
    have hle : grazingTauFeas Q A b c x₀ K ≤ ENNReal.ofReal s := by
      rw [grazingTauFeas_def]
      exact sInf_le ⟨ENNReal.ofReal_pos.mpr hs_pos, ENNReal.ofReal_ne_top, i,
        fun hiK ↦ hiKR (Finset.mem_union_left _ hiK),
        ⟨ε, hε_pos.le, (hδ₀_neg i hiKR ε ⟨hε_pos, hε_lt_δ⟩).ne⟩,
        by rw [ENNReal.toReal_ofReal hs_pos.le]; exact sub_eq_zero.mp hs0⟩
    exact hle.not_gt (((ENNReal.ofReal_le_ofReal_iff hτ_pos.le).mpr hsI.2).trans_lt hτ_lt)
  refine ⟨hR_val, hDrop_neg, htauFeas_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  have hKR_eq : ∀ i ∈ K ∪ R, (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i = b i := fun i hi ↦ by
    rcases Finset.mem_union.mp hi with hiK | hiR
    · exact mulVec_grazingCand_of_mem hKE hdK τ i hiK
    · exact hR_val i hiR τ
  exact ⟨mem_qpPolyhedron_iff.mpr fun i ↦
      if hi : i ∈ K ∪ R then (hKR_eq i hi).le else (hstrict τ hτ_pos hτ_lt i hi).le,
    by ext i; rw [mem_equicorrelationSet_iff]
       exact ⟨fun heq ↦ by by_contra hi; exact (hstrict τ hτ_pos hτ_lt i hi).ne heq,
         fun hi ↦ hKR_eq i hi⟩⟩

/-- Strict positivity of `grazingMultiplier` on a sufficiently small right interval `(0, δ)`. -/
theorem grazingMultiplier_pos_small (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) :
    let d₀ := slowDirection Q A b c x₀
    let J := activeSet p₀
    let G := grazingSet Q A b c x₀ p₀
    let K := grazingActiveSet Q A d₀ J G
    ∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ, ∀ j : K, 0 < grazingMultiplier Q A b c x₀ p₀ τ j := by
  intro d₀ J G K
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  have hp₀_nonneg := (isNNLSFeasible_iff.mp (isNNLSSolution_iff.mp hp₀_sol).1).1
  have hJG : Disjoint J G := by
    rw [Finset.disjoint_right]; intro j hj; exact (mem_grazingSet_iff.mp hj).2.1
  let sBar := grazingStopStage Q A d₀ J G
  let P : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A K
  let M : Matrix (Fin n) (Fin n) ℝ := -(nullProj A K * Q)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -(P * Q).toEuclideanLin.toContinuousLinearMap
  have hL_step : ∀ k : ℕ, L ((M ^ k).toEuclideanLin d₀) =
      (submatrixRows A K)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (fun j : K ↦ grazingEta Q A d₀ J G (k + 1) j.1)) := fun k ↦ by
    have hlem := lem_final_set (Q := Q) (A := A) (d₀ := d₀) hJG (Nat.succ_pos k)
    have hdec := hlem.2.2.2.1 _ (grazingEta_mem hJG (k + 1))
    rw [Nat.succ_sub_one, grazingDir_eq_pow_neg_nullProj_mul hJG k] at hdec
    have hPT :=
      one_sub_nullProj_transpose_mul A K (fun j : K ↦ grazingEta Q A d₀ J G (k + 1) j.1)
    have h1 := congrArg P.toEuclideanLin hdec
    rw [map_add, show P.toEuclideanLin (grazingStageZ Q A d₀ J G (k + 1)) = 0 from
      one_sub_nullProj_apply_eq_zero A K hlem.2.2.1, zero_add] at h1
    change P.toEuclideanLin _ = _ at hPT
    rw [hPT] at h1
    calc L ((M ^ k).toEuclideanLin d₀)
        = P.toEuclideanLin
            (-Q.toEuclideanLin (((-(nullProj A K * Q)) ^ k).toEuclideanLin d₀)) := by
          apply WithLp.ofLp_injective 2
          change -((P * Q) *ᵥ _) = P *ᵥ (-(Q *ᵥ _))
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      _ = _ := h1
  let fTerm : ℝ → ℕ → EuclideanSpace ℝ (Fin n) := fun τ r ↦
    if r = 0 then (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 (fun j : K ↦ p₀ j.1))
    else (τ ^ r / (r.factorial : ℝ)) •
      (submatrixRows A K)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (fun j : K ↦ grazingEta Q A d₀ J G r j.1))
  have hM_bd : ∀ k : ℕ, ‖(M ^ k).toEuclideanLin d₀‖ ≤ opNormMat Q ^ k * ‖d₀‖ := fun k ↦ by
    have heq : (M ^ k).toEuclideanLin d₀ = grazingDir Q A d₀ J G k :=
      (grazingDir_eq_pow_neg_nullProj_mul hJG k).symm
    rw [heq]; clear heq
    induction k with
    | zero => simp
    | succ k ih =>
      have hlem := lem_final_set (Q := Q) (A := A) (d₀ := d₀) hJG (Nat.succ_pos k)
      rw [hlem.2.2.2.2.1, hlem.2.2.2.2.2, Nat.succ_sub_one, norm_neg, pow_succ', mul_assoc]
      exact (norm_nullProj_mul_apply_le Q A K _).trans
        (mul_le_mul_of_nonneg_left ih (opNormMat_nonneg Q))
  have hQ_nn : 0 ≤ opNormMat Q := opNormMat_nonneg Q
  have hsum_norm : ∀ τ : ℝ, Summable fun k : ℕ ↦ ‖fTerm τ k‖ := fun τ ↦ by
    have hL_nn : 0 ≤ ‖L‖ := norm_nonneg L
    have hd_nn : 0 ≤ ‖d₀‖ := norm_nonneg d₀
    have hbd : Summable fun k : ℕ ↦
        (‖L‖ * opNormMat Q ^ k * ‖d₀‖) * (|τ| ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      have heq : (fun k : ℕ ↦ (‖L‖ * opNormMat Q ^ k * ‖d₀‖) *
            (|τ| ^ (k + 1) / ((k + 1).factorial : ℝ))) =
          fun k : ℕ ↦
            (‖L‖ * ‖d₀‖ * |τ|) * ((|τ| * opNormMat Q) ^ k / ((k + 1).factorial : ℝ)) := by
        ext k; rw [mul_pow, pow_succ']; ring
      rw [heq]
      refine ((Real.summable_pow_div_factorial (|τ| * opNormMat Q)).mul_left
        (‖L‖ * ‖d₀‖ * |τ|)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))
          (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k)))) (by positivity)
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbd
    dsimp only [fTerm]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), norm_smul, Real.norm_eq_abs,
      abs_div_factorial, abs_pow, ← hL_step k]
    calc (|τ| ^ (k + 1) / ((k + 1).factorial : ℝ)) * ‖L ((M ^ k).toEuclideanLin d₀)‖
        ≤ (|τ| ^ (k + 1) / ((k + 1).factorial : ℝ)) * (‖L‖ * (opNormMat Q ^ k * ‖d₀‖)) :=
          mul_le_mul_of_nonneg_left
            ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM_bd k) hL_nn)) (by positivity)
      _ = (‖L‖ * opNormMat Q ^ k * ‖d₀‖) * (|τ| ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
  let Cpinv : ℝ := ‖(submatrixRows A K)ᵀ.pinv.toEuclideanLin.toContinuousLinearMap‖
  let Cρ : ℝ := ‖L‖ * ‖d₀‖ * (opNormMat Q) ^ sBar * Real.exp (opNormMat Q) + 1
  let tailC : ℝ := (Cpinv + 1) * Cρ
  have hCρ_pos : 0 < Cρ := by positivity
  have htailC_pos : 0 < tailC := by positivity
  have hrem_bound : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      ∀ j : K, |((submatrixRows A K)ᵀ.pinv *ᵥ
        (grazingNormalPart Q A b c x₀ K τ - (submatrixRows A K)ᵀ.toEuclideanLin
          (WithLp.toLp 2 fun j : K ↦ p₀ j.1 +
            ∑ r ∈ Finset.Icc 1 sBar,
              (τ ^ r / (r.factorial : ℝ)) * grazingEta Q A d₀ J G r j.1)).ofLp) j| ≤
        tailC * τ ^ (sBar + 1) := fun τ hτ0 hτ1 j ↦ by
    let base : K → ℝ := fun j ↦
      p₀ j.1 + ∑ r ∈ Finset.Icc 1 sBar, (τ ^ r / (r.factorial : ℝ)) * grazingEta Q A d₀ J G r j.1
    let ρ := grazingNormalPart Q A b c x₀ K τ -
      (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 base)
    have hbase_split : (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 base) =
        fTerm τ 0 + ∑ r ∈ Finset.Icc 1 sBar, fTerm τ r := by
      have h0 : (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 fun j : K ↦ p₀ j.1) =
          fTerm τ 0 := by simp [fTerm]
      rw [← h0, transpose_submatrixRows_toEuclideanLin, transpose_submatrixRows_toEuclideanLin]
      simp_rw [base, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr0 : r ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
      simp only [fTerm, hr0, ↓reduceIte, transpose_submatrixRows_toEuclideanLin, Finset.smul_sum,
        smul_smul]
    have hρ_tsum : ρ = ∑' k : ℕ, fTerm τ (k + (sBar + 1)) := by
      have hs := tsum_split_Icc (hsum_norm τ).of_norm sBar
      rw [(hasSum_grazingNormalPart hx₀ hp₀ τ).tsum_eq] at hs
      rw [show ρ = grazingNormalPart Q A b c x₀ K τ -
          (fTerm τ 0 + ∑ r ∈ Finset.Icc 1 sBar, fTerm τ r) by rw [← hbase_split]]
      exact sub_eq_of_eq_add' hs
    have hρ_norm : ‖ρ‖ ≤ Cρ * τ ^ (sBar + 1) := by
      have hs_shift : Summable fun k : ℕ ↦ fTerm τ (k + (sBar + 1)) :=
        (summable_nat_add_iff (sBar + 1)).mpr (hsum_norm τ).of_norm
      have hdom : Summable fun k : ℕ ↦
          (‖L‖ * ‖d₀‖ * (opNormMat Q) ^ sBar * (opNormMat Q ^ k / (k.factorial : ℝ))) *
            τ ^ (sBar + 1) :=
        ((Real.summable_pow_div_factorial (opNormMat Q)).mul_left _).mul_right _
      have hle_k : ∀ k : ℕ, ‖fTerm τ (k + (sBar + 1))‖ ≤
          (‖L‖ * ‖d₀‖ * (opNormMat Q) ^ sBar * (opNormMat Q ^ k / (k.factorial : ℝ))) *
            τ ^ (sBar + 1) := fun k ↦ by
        have hk0 : k + (sBar + 1) ≠ 0 := by omega
        have hstep_eq : k + (sBar + 1) = (k + sBar) + 1 := by omega
        dsimp only [fTerm]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), hstep_eq, norm_smul, Real.norm_eq_abs,
          abs_div_factorial, abs_pow, abs_of_nonneg hτ0, ← hL_step (k + sBar)]
        have hpow_le : τ ^ (k + sBar + 1) ≤ τ ^ (sBar + 1) := by
          rw [show k + sBar + 1 = (sBar + 1) + k by omega, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hτ0 _) (pow_le_one₀ hτ0 hτ1)
        have hfac : (k.factorial : ℝ) ≤ ((k + sBar + 1).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le (by omega))
        have hdiv : τ ^ (k + sBar + 1) / ((k + sBar + 1).factorial : ℝ) ≤
            τ ^ (sBar + 1) / (k.factorial : ℝ) :=
          div_le_div₀ (pow_nonneg hτ0 _) hpow_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
        calc (τ ^ (k + sBar + 1) / ((k + sBar + 1).factorial : ℝ)) *
              ‖L ((M ^ (k + sBar)).toEuclideanLin d₀)‖
            ≤ (τ ^ (sBar + 1) / (k.factorial : ℝ)) *
                (‖L‖ * (opNormMat Q ^ (k + sBar) * ‖d₀‖)) :=
              mul_le_mul hdiv ((L.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hM_bd (k + sBar)) (norm_nonneg L)))
                (norm_nonneg _) (by positivity)
          _ = (‖L‖ * ‖d₀‖ * (opNormMat Q) ^ sBar * (opNormMat Q ^ k / (k.factorial : ℝ))) *
                τ ^ (sBar + 1) := by rw [pow_add]; ring
      have hns := (norm_tsum_le_tsum_norm hs_shift.norm).trans
        (hs_shift.norm.tsum_le_tsum hle_k hdom)
      rw [tsum_mul_right, tsum_mul_left, ← real_exp_eq_tsum_div (opNormMat Q)] at hns
      rw [hρ_tsum]
      exact hns.trans (mul_le_mul_of_nonneg_right (by dsimp [Cρ]; linarith) (pow_nonneg hτ0 _))
    have hj_le : |((submatrixRows A K)ᵀ.pinv *ᵥ ρ.ofLp) j| ≤ Cpinv * ‖ρ‖ := by
      have hcoord := PiLp.norm_apply_le ((submatrixRows A K)ᵀ.pinv.toEuclideanLin ρ) j
      have hop := ((submatrixRows A K)ᵀ.pinv.toEuclideanLin.toContinuousLinearMap).le_opNorm ρ
      change ‖((submatrixRows A K)ᵀ.pinv *ᵥ ρ.ofLp) j‖ ≤ Cpinv * ‖ρ‖
      exact hcoord.trans hop
    calc |((submatrixRows A K)ᵀ.pinv *ᵥ ρ.ofLp) j|
        ≤ Cpinv * (Cρ * τ ^ (sBar + 1)) :=
          hj_le.trans (mul_le_mul_of_nonneg_left hρ_norm (norm_nonneg _))
      _ ≤ tailC * τ ^ (sBar + 1) := by dsimp [tailC]; nlinarith [pow_nonneg hτ0 (sBar + 1)]
  have hj_pos : ∀ j : K, ∃ δj > 0, ∀ τ ∈ Ioo (0 : ℝ) δj,
      0 < grazingMultiplier Q A b c x₀ p₀ τ j := fun j ↦ by
    by_cases hjJ : j.1 ∈ J
    · have hpj : 0 < p₀ j.1 := mem_activeSet_iff.mp hjJ
      let Sabs : ℝ := ∑ q ∈ Finset.Icc 1 sBar, |grazingEta Q A d₀ J G q j.1|
      let δj : ℝ := min 1 (p₀ j.1 / (2 * (Sabs + tailC)))
      have hS_nn : 0 ≤ Sabs := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hδj_pos : 0 < δj := lt_min zero_lt_one (div_pos hpj (by positivity))
      refine ⟨δj, hδj_pos, fun τ hτ ↦ ?_⟩
      have hτ1 : τ ≤ 1 := hτ.2.le.trans (min_le_left _ _)
      have hsum_bd : |∑ q ∈ Finset.Icc 1 sBar,
          (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1| ≤ τ * Sabs := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ q ∈ Finset.Icc 1 sBar,
              |(τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1|
            ≤ ∑ q ∈ Finset.Icc 1 sBar, τ * |grazingEta Q A d₀ J G q j.1| :=
              Finset.sum_le_sum fun q hq ↦ by
                rw [abs_mul, abs_div_factorial, abs_of_nonneg (pow_nonneg hτ.1.le _)]
                have hpow_le : τ ^ q ≤ τ := by
                  conv_rhs => rw [← pow_one τ]
                  exact pow_le_pow_of_le_one hτ.1.le hτ1 (Finset.mem_Icc.mp hq).1
                have hfac1 : (1 : ℝ) ≤ (q.factorial : ℝ) :=
                  Nat.one_le_cast.mpr (Nat.factorial_pos q)
                exact mul_le_mul_of_nonneg_right
                  ((div_le_self (pow_nonneg hτ.1.le _) hfac1).trans hpow_le) (abs_nonneg _)
          _ = τ * Sabs := by rw [← Finset.mul_sum]
      have htail_bd : |((submatrixRows A K)ᵀ.pinv *ᵥ
          (grazingNormalPart Q A b c x₀ K τ - (submatrixRows A K)ᵀ.toEuclideanLin
            (WithLp.toLp 2 fun j : K ↦ p₀ j.1 + ∑ q ∈ Finset.Icc 1 sBar,
              (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1)).ofLp) j| ≤
          τ * tailC := by
        have hpow_le : τ ^ (sBar + 1) ≤ τ := by
          conv_rhs => rw [← pow_one τ]
          exact pow_le_pow_of_le_one hτ.1.le hτ1 (Nat.succ_pos _)
        exact (hrem_bound τ hτ.1.le hτ1 j).trans
          ((mul_le_mul_of_nonneg_left hpow_le htailC_pos.le).trans_eq (mul_comm _ _))
      have hτ_bd : τ * (Sabs + tailC) < p₀ j.1 := by
        have h2 : τ * (2 * (Sabs + tailC)) < p₀ j.1 :=
          (lt_div_iff₀ (by positivity)).mp (hτ.2.trans_le (min_le_right _ _))
        linarith [mul_nonneg hτ.1.le (add_nonneg hS_nn htailC_pos.le)]
      rw [grazingMultiplier_def]; dsimp only
      linarith [neg_abs_le (∑ q ∈ Finset.Icc 1 sBar,
        (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1),
        neg_abs_le (((submatrixRows A K)ᵀ.pinv *ᵥ
          (grazingNormalPart Q A b c x₀ K τ - (submatrixRows A K)ᵀ.toEuclideanLin
            (WithLp.toLp 2 fun j : K ↦ p₀ j.1 + ∑ q ∈ Finset.Icc 1 sBar,
              (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1)).ofLp) j)]
    · obtain ⟨r, hr1, hrs, hiC, hprev⟩ :=
        exists_commitStage_of_mem_sdiff (Finset.mem_sdiff.mpr ⟨j.2, hjJ⟩)
      have hpj0 : p₀ j.1 = 0 := eq_zero_of_notMem_activeSet hp₀_nonneg hjJ
      have hη_prev : ∀ q ∈ Finset.Icc 1 sBar, q < r → grazingEta Q A d₀ J G q j.1 = 0 :=
        fun q hq hqr ↦ (eq_undecided (Finset.mem_Icc.mp hq).1
          (hprev q (Finset.mem_Icc.mp hq).1 hqr)).1 _ (grazingEta_mem hJG q)
      have hηr_pos : 0 < grazingEta Q A d₀ J G r j.1 := grazingEta_pos_of_mem_commit hJG r hiC
      let Sabs_gt : ℝ :=
        ∑ q ∈ (Finset.Icc 1 sBar).filter (fun q ↦ r < q), |grazingEta Q A d₀ J G q j.1|
      let Cgt : ℝ := Sabs_gt + tailC
      have hCgt_pos : 0 < Cgt :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) htailC_pos
      let δj : ℝ := min 1 ((grazingEta Q A d₀ J G r j.1 / (r.factorial : ℝ)) / (2 * Cgt))
      have hδj_pos : 0 < δj :=
        lt_min zero_lt_one (div_pos (div_pos hηr_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)))
          (by positivity))
      refine ⟨δj, hδj_pos, fun τ hτ ↦ ?_⟩
      have hτ1 : τ ≤ 1 := hτ.2.le.trans (min_le_left _ _)
      have hsum_split : ∑ q ∈ Finset.Icc 1 sBar,
          (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1 =
          (τ ^ r / (r.factorial : ℝ)) * grazingEta Q A d₀ J G r j.1 +
            ∑ q ∈ (Finset.Icc 1 sBar).filter (fun q ↦ r < q),
              (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1 := by
        have hr_mem : r ∈ Finset.Icc 1 sBar := Finset.mem_Icc.mpr ⟨hr1, hrs⟩
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 sBar) (fun q ↦ q ≤ r)
          (fun q ↦ (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1)).symm
        have hle_eq : ∑ q ∈ (Finset.Icc 1 sBar).filter (fun q ↦ q ≤ r),
            (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1 =
            (τ ^ r / (r.factorial : ℝ)) * grazingEta Q A d₀ J G r j.1 := by
          rw [Finset.sum_eq_single r]
          · intro q hq hqr
            have hq_mem := Finset.mem_filter.mp hq
            rw [hη_prev q hq_mem.1 (lt_of_le_of_ne hq_mem.2 hqr), mul_zero]
          · intro hrn; simp [hr_mem] at hrn
        rw [hpart, hle_eq]
        refine congrArg (_ + ·) (Finset.sum_congr (by ext q; simp [not_le]) fun _ _ ↦ rfl)
      have hgt_bd : |∑ q ∈ (Finset.Icc 1 sBar).filter (fun q ↦ r < q),
          (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1| ≤ τ ^ (r + 1) * Sabs_gt := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ q ∈ (Finset.Icc 1 sBar).filter (fun q ↦ r < q),
              |(τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1|
            ≤ ∑ q ∈ (Finset.Icc 1 sBar).filter (fun q ↦ r < q),
                τ ^ (r + 1) * |grazingEta Q A d₀ J G q j.1| :=
              Finset.sum_le_sum fun q hq ↦ by
                rw [abs_mul, abs_div_factorial, abs_of_nonneg (pow_nonneg hτ.1.le _)]
                have hpow_le : τ ^ q ≤ τ ^ (r + 1) :=
                  pow_le_pow_of_le_one hτ.1.le hτ1 (Nat.succ_le_of_lt (Finset.mem_filter.mp hq).2)
                have hfac1 : (1 : ℝ) ≤ (q.factorial : ℝ) :=
                  Nat.one_le_cast.mpr (Nat.factorial_pos q)
                exact mul_le_mul_of_nonneg_right
                  ((div_le_self (pow_nonneg hτ.1.le _) hfac1).trans hpow_le) (abs_nonneg _)
          _ = τ ^ (r + 1) * Sabs_gt := by rw [← Finset.mul_sum]
      have htail_bd : |((submatrixRows A K)ᵀ.pinv *ᵥ
          (grazingNormalPart Q A b c x₀ K τ - (submatrixRows A K)ᵀ.toEuclideanLin
            (WithLp.toLp 2 fun j : K ↦ p₀ j.1 + ∑ q ∈ Finset.Icc 1 sBar,
              (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1)).ofLp) j| ≤
          τ ^ (r + 1) * tailC := by
        have h1 : tailC * τ ^ (sBar + 1) ≤ τ ^ (r + 1) * tailC := by
          rw [mul_comm tailC]; exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hτ.1.le hτ1 (Nat.add_le_add_right hrs 1)) htailC_pos.le
        exact (hrem_bound τ hτ.1.le hτ1 j).trans h1
      have hτ_bd : τ * Cgt < grazingEta Q A d₀ J G r j.1 / (r.factorial : ℝ) := by
        have h2 : τ * (2 * Cgt) < grazingEta Q A d₀ J G r j.1 / (r.factorial : ℝ) :=
          (lt_div_iff₀ (by positivity)).mp (hτ.2.trans_le (min_le_right _ _))
        linarith [mul_nonneg hτ.1.le hCgt_pos.le]
      rw [grazingMultiplier_def]; dsimp only
      rw [hpj0, zero_add, hsum_split]
      have hlead : τ ^ r * (grazingEta Q A d₀ J G r j.1 / (r.factorial : ℝ) - τ * Cgt) > 0 :=
        mul_pos (pow_pos hτ.1 _) (sub_pos.mpr hτ_bd)
      have hring : τ ^ r * (grazingEta Q A d₀ J G r j.1 / (r.factorial : ℝ) - τ * Cgt) =
          (τ ^ r / (r.factorial : ℝ)) * grazingEta Q A d₀ J G r j.1 -
            (τ ^ (r + 1) * Sabs_gt + τ ^ (r + 1) * tailC) := by
        rw [pow_succ]; dsimp [Cgt]; ring
      linarith [neg_abs_le (∑ q ∈ (Finset.Icc 1 sBar).filter (fun q ↦ r < q),
        (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1),
        neg_abs_le (((submatrixRows A K)ᵀ.pinv *ᵥ
          (grazingNormalPart Q A b c x₀ K τ - (submatrixRows A K)ᵀ.toEuclideanLin
            (WithLp.toLp 2 fun j : K ↦ p₀ j.1 + ∑ q ∈ Finset.Icc 1 sBar,
              (τ ^ q / (q.factorial : ℝ)) * grazingEta Q A d₀ J G q j.1)).ofLp) j)]
  choose δf hδf_pos hδf_gt using hj_pos
  by_cases hK : (Finset.univ : Finset K).Nonempty
  · refine ⟨(Finset.univ : Finset K).inf' hK δf,
      (Finset.lt_inf'_iff hK).mpr fun j _ ↦ hδf_pos j, fun τ hτ j ↦ ?_⟩
    exact hδf_gt j τ ⟨hτ.1, hτ.2.trans_le (Finset.inf'_le δf (Finset.mem_univ j))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hK
    exact ⟨1, zero_lt_one, fun _ _ j ↦ absurd (Finset.mem_univ j)
      (by rw [hK]; exact Finset.notMem_empty _)⟩

/-- Positivity of `grazingTauJ` and `grazingTauStar` for `K = grazingActiveSet`. -/
theorem grazingTauJ_pos (hx₀ : x₀ ∈ qpPolyhedron A b) (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) :
    let d₀ := slowDirection Q A b c x₀
    let J := activeSet p₀
    let G := grazingSet Q A b c x₀ p₀
    let K := grazingActiveSet Q A d₀ J G
    0 < grazingTauJ Q A b c x₀ K ∧ 0 < grazingTauStar Q A b c x₀ K := by
  intro d₀ J G K
  have hact := eq_active_piece hx₀ hp₀
  have hfeas_pos : 0 < grazingTauFeas Q A b c x₀ K := hact.2.2.1
  obtain ⟨δ, hδ_pos, hδ_pos_w⟩ := grazingMultiplier_pos_small hx₀ hp₀
  have hmin_pos : 0 < min (ENNReal.ofReal δ) (grazingTauFeas Q A b c x₀ K) :=
    lt_min (ENNReal.ofReal_pos.mpr hδ_pos) hfeas_pos
  have hle : min (ENNReal.ofReal δ) (grazingTauFeas Q A b c x₀ K) ≤ grazingTauJ Q A b c x₀ K := by
    rw [grazingTauJ_def, le_sInf_iff]
    rintro τ ⟨hτ_pos, hτ_top, hmem, hnot⟩
    by_contra! hlt
    have hτ_real_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' hτ_top
    have hτ_lt_δ : τ.toReal < δ :=
      (ENNReal.lt_ofReal_iff_toReal_lt hτ_top).mp (hlt.trans_le (min_le_left _ _))
    have hτ_lt_feas : ENNReal.ofReal τ.toReal < grazingTauFeas Q A b c x₀ K := by
      rw [ENNReal.ofReal_toReal hτ_top]; exact hlt.trans_le (min_le_right _ _)
    have hE := (hact.2.2.2 τ.toReal hτ_real_pos hτ_lt_feas).2
    let pτ : Fin m → ℝ := fun i ↦
      if hi : i ∈ K then grazingMultiplier Q A b c x₀ p₀ τ.toReal ⟨i, hi⟩ else 0
    have hpτ_T : Aᵀ.toEuclideanLin (WithLp.toLp 2 pτ) =
        (submatrixRows A K)ᵀ.toEuclideanLin
          (WithLp.toLp 2 (grazingMultiplier Q A b c x₀ p₀ τ.toReal)) := by
      rw [transpose_toEuclideanLin_eq_submatrixRows A K pτ fun i hi ↦ by simp [pτ, hi]]
      congr 2; ext j; simp [pτ, j.2]
    apply hnot
    rw [grazingNormalPart_eq_mul_grazingMultiplier hx₀ hp₀ τ.toReal, ← hpτ_T]
    refine (mem_normalCone_qpPolyhedron_iff hmem).mpr ⟨pτ, fun i ↦ ?_, fun i hi ↦ ?_, rfl⟩
    · by_cases hiK : i ∈ K
      · simpa [pτ, hiK] using (hδ_pos_w τ.toReal ⟨hτ_real_pos, hτ_lt_δ⟩ ⟨i, hiK⟩).le
      · simp [pτ, hiK]
    · rw [hE] at hi
      have hiK : i ∉ K := fun h ↦ hi (Finset.mem_union_left _ h)
      simp [pτ, hiK]
  have hJ_pos : 0 < grazingTauJ Q A b c x₀ K := lt_of_lt_of_le hmin_pos hle
  rw [grazingTauStar_def]
  exact ⟨hJ_pos, lt_min hfeas_pos hJ_pos⟩

/-- Positivity of `grazingTauStar` for `K = grazingActiveSet`. -/
theorem grazingTauStar_pos (hx₀ : x₀ ∈ qpPolyhedron A b) (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) :
    0 < grazingTauStar Q A b c x₀
      (grazingActiveSet Q A (slowDirection Q A b c x₀) (activeSet p₀)
        (grazingSet Q A b c x₀ p₀)) :=
  (grazingTauJ_pos hx₀ hp₀).2

end ActivePieceAndBounds

end Papers.arxiv_2610_30300
