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

public import Papers.arxiv_2610_30300.BlockedTail

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Blocked-Tail Reduction and Exclusion for MSD

Formalization of the blocked-tail deviation coordinates, tail drifts, recurring blocking walls,
discrete deviation recursion, discrete iterated tail sums, and the blocked-tail exclusion
theorem for minimal selection descent (MSD) from Appendix B.3.2 of Gabriel P. Langlois,
Akwum Onwunta, and Jérôme Darbon (`arXiv:2610.30300`).

## Main declarations

- Deviation coordinates and tail drifts: `tailZeta`, `tailDrift`,
  `tailDrift_eq_compressedHessian`, `sub_limit_eq_neg_tsum`, `tailZeta_eq_neg_tsum`,
  `tailZeta_tendsto_zero`, `norm_tailZeta_eventually_le_mul_tailSigma`.
- Recurring walls and discrete deviation recursion: `lem_recurring_walls`, `lem_deviation`,
  `driven_eq_discrete`.
- Discrete iterated tail sums and blocked-tail exclusion: `iterTailSum`,
  `iterTailSum_nonneg_and_le`, `iterTailSum_summable`, `iterTailSum_pos`,
  `iterTailSum_antitone`, `iterTailSum_succ_le_mul`, `iterTailSum_le_pow`,
  `lem_discrete_tail`, `thm_no_blocked_tail`, `not_isBlockedTail_msdIter`.

## Source correspondence

Read against `sections/B_appendix_proofs.tex` (lines 650–774,
referencing lines 155–229 for the shared tail reduction), in `arXiv:2610.30300`:
- `\label{eq:tail_coords}`, `\label{eq:tail_drifts}`: `tailZeta`, `tailDrift`.
- `\label{lem:recurring_walls}`, `\label{thm:no_blocked_tail}`: `lem_recurring_walls`,
  `lem_deviation`, `driven_eq_discrete`, `iterTailSum`, `lem_discrete_tail`,
  `thm_no_blocked_tail`, `not_isBlockedTail_msdIter`.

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

private lemma bdd_norm_of_tendsto_zero {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (hf : Tendsto f atTop (𝓝 0)) : ∃ M : ℝ, ∀ k : ℕ, ‖f k‖ ≤ M := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  let S := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ fun k ↦ ‖f k‖
  refine ⟨max 1 S, fun k ↦ ?_⟩
  rcases le_or_gt k K with hk | hk
  · exact (Finset.le_sup' (fun j ↦ ‖f j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_max_right _ _)
  · exact (by simpa [dist_zero_right] using hK k hk.le : ‖f k‖ < 1).le.trans (le_max_left _ _)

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

private lemma mulVec_add_smul_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (s : ℝ) (i : Fin m) :
    (A *ᵥ (u + s • v).ofLp) i = (A *ᵥ u.ofLp) i + s * (A *ᵥ v.ofLp) i := by
  rw [← inner_rowVec_left, inner_add_right, inner_smul_right, inner_rowVec_left,
    inner_rowVec_left]

private lemma tendsto_mulVec_of_tendsto {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (hf : Tendsto f atTop (𝓝 z)) (i : Fin m) :
    Tendsto (fun k ↦ (A *ᵥ (f k).ofLp) i) atTop (𝓝 ((A *ᵥ z.ofLp) i)) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪rowVec A i, w⟫_ℝ) :=
    continuous_const.inner continuous_id
  simpa [inner_rowVec_left, Function.comp_def] using (hcont.tendsto z).comp hf

/-! ### Exact reduction, discrete iterated tail sums, and no blocked tails -/

section ExactReductionAndExclusion
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c : EuclideanSpace ℝ (Fin n)}

/-- Deviation coordinate `ζ^{(k)} = x^{(k)} - x̄ + σ_k v̄`. -/
def tailZeta (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (xBar vBar : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  xSeq k - xBar + tailSigma Q A b c xSeq k • vBar
theorem tailZeta_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (xBar vBar : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tailZeta Q A b c xSeq xBar vBar k =
      xSeq k - xBar + tailSigma Q A b c xSeq k • vBar := by
  rw [tailZeta]

/-- Tail drift `u_J = P^⊥_J Q v̄`. -/
def tailDrift (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (vBar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (nullProj A J).toEuclideanLin (Q.toEuclideanLin vBar)
theorem tailDrift_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (vBar : EuclideanSpace ℝ (Fin n)) :
    tailDrift Q A J vBar = (nullProj A J).toEuclideanLin (Q.toEuclideanLin vBar) := by
  rw [tailDrift]

theorem tailDrift_eq_compressedHessian {J : Finset (Fin m)} {vBar : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i ∈ J, (A *ᵥ vBar.ofLp) i = 0) :
    tailDrift Q A J vBar = (compressedHessian Q A J).toEuclideanLin vBar := by
  rw [tailDrift_def, compressedHessian_apply_of_mem_ker hv]

private lemma summable_msdStep_smul_slowDirection
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq) (k : ℕ) :
    Summable (fun l : ℕ ↦
      (msdStep Q A b c (xSeq (k + l))).toReal • slowDirection Q A b c (xSeq (k + l))) := by
  refine Summable.of_norm_bounded ((tailSigma_summable ht k).mul_left (tailBound Q A b c xSeq))
    fun l ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_slowDirection_le_tailBound ht (k + l))
    ENNReal.toReal_nonneg

/-- Telescoping expression `x^{(k)} - x̄ = -∑_{l ≥ k} Δ^{(l)} d^{(l)}`. -/
theorem sub_limit_eq_neg_tsum
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto xSeq atTop (𝓝 xBar)) (k : ℕ) :
    xSeq k - xBar = -∑' l : ℕ,
      (msdStep Q A b c (xSeq (k + l))).toReal • slowDirection Q A b c (xSeq (k + l)) := by
  have hsum := summable_msdStep_smul_slowDirection ht k
  have hpart : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N,
      (msdStep Q A b c (xSeq (k + l))).toReal • slowDirection Q A b c (xSeq (k + l)))
      atTop (𝓝 (xBar - xSeq k)) := by
    have heq : (fun N : ℕ ↦ ∑ l ∈ Finset.range N, (msdStep Q A b c (xSeq (k + l))).toReal •
        slowDirection Q A b c (xSeq (k + l))) = fun N : ℕ ↦ xSeq (k + N) - xSeq k := by
      funext N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show k + (N + 1) = (k + N) + 1 by omega,
          ht.succ_eq_add_smul (k + N)]; abel
    rw [heq]
    exact ((hxBar.comp (tendsto_add_atTop_nat k)).sub_const (xSeq k)).congr
      (fun N ↦ by simp [add_comm])
  have htsum := tendsto_nhds_unique hsum.tendsto_sum_tsum_nat hpart
  calc xSeq k - xBar = -(xBar - xSeq k) := by abel
    _ = _ := by rw [htsum]

/-- Series representation `ζ^{(k)} = -∑_{l ≥ k} Δ^{(l)} (d^{(l)} - v̄)`. -/
theorem tailZeta_eq_neg_tsum
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto xSeq atTop (𝓝 xBar))
    (vBar : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tailZeta Q A b c xSeq xBar vBar k = -∑' l : ℕ,
      (msdStep Q A b c (xSeq (k + l))).toReal •
        (slowDirection Q A b c (xSeq (k + l)) - vBar) := by
  have hsum₁ := summable_msdStep_smul_slowDirection ht k
  have hsum₂ := (tailSigma_summable ht k).smul_const vBar
  have htsum_sub : (∑' l : ℕ, (msdStep Q A b c (xSeq (k + l))).toReal •
      (slowDirection Q A b c (xSeq (k + l)) - vBar)) =
      (∑' l : ℕ, (msdStep Q A b c (xSeq (k + l))).toReal •
        slowDirection Q A b c (xSeq (k + l))) - tailSigma Q A b c xSeq k • vBar := by
    simp_rw [smul_sub]
    rw [hsum₁.tsum_sub hsum₂, (tailSigma_summable ht k).tsum_smul_const vBar, tailSigma_def]
  rw [tailZeta_def, sub_limit_eq_neg_tsum ht hxBar k, htsum_sub]; abel

theorem tailZeta_tendsto_zero {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (ht : IsBlockedTail Q A b c xSeq) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : Tendsto xSeq atTop (𝓝 xBar)) (vBar : EuclideanSpace ℝ (Fin n)) :
    Tendsto (tailZeta Q A b c xSeq xBar vBar) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k ↦ xSeq k - xBar) atTop (𝓝 0) := by
    simpa [sub_self] using hxBar.sub_const xBar
  have h2 : Tendsto (fun k ↦ tailSigma Q A b c xSeq k • vBar) atTop (𝓝 0) := by
    simpa using (tailSigma_tendsto_zero ht).smul_const vBar
  have hadd := h1.add h2; rw [add_zero] at hadd
  exact hadd.congr fun k ↦ (tailZeta_def Q A b c xSeq xBar vBar k).symm

/-- Little-o estimate `‖ζ^{(k)}‖ ≤ ε σ_k` eventually for every `ε > 0`. -/
theorem norm_tailZeta_eventually_le_mul_tailSigma
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    {xBar vBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto xSeq atTop (𝓝 xBar))
    (hvBar : Tendsto (fun k ↦ slowDirection Q A b c (xSeq k)) atTop (𝓝 vBar))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖tailZeta Q A b c xSeq xBar vBar k‖ ≤ ε * tailSigma Q A b c xSeq k := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp hvBar).eventually (Iic_mem_nhds hε))
  rw [Filter.eventually_atTop]; refine ⟨K, fun k hk ↦ ?_⟩
  rw [tailZeta_eq_neg_tsum ht hxBar vBar k, norm_neg]
  have hbd : ∀ l : ℕ, ‖(msdStep Q A b c (xSeq (k + l))).toReal •
      (slowDirection Q A b c (xSeq (k + l)) - vBar)‖ ≤
      ε * (msdStep Q A b c (xSeq (k + l))).toReal := fun l ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK (k + l) (hk.trans (Nat.le_add_right k l)))
      ENNReal.toReal_nonneg
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
    ((tailSigma_summable ht k).mul_left ε)
  calc ‖∑' l : ℕ, (msdStep Q A b c (xSeq (k + l))).toReal •
          (slowDirection Q A b c (xSeq (k + l)) - vBar)‖
      ≤ ∑' l : ℕ, ‖(msdStep Q A b c (xSeq (k + l))).toReal •
          (slowDirection Q A b c (xSeq (k + l)) - vBar)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' l : ℕ, ε * (msdStep Q A b c (xSeq (k + l))).toReal :=
        hsum_norm.tsum_le_tsum hbd ((tailSigma_summable ht k).mul_left ε)
    _ = ε * tailSigma Q A b c xSeq k := by rw [tsum_mul_left, tailSigma_def]

/-- Properties of any recurring blocking wall `i` along a blocked tail. -/
theorem lem_recurring_walls
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    {xBar vBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto xSeq atTop (𝓝 xBar))
    (hvBar : Tendsto (fun k ↦ slowDirection Q A b c (xSeq k)) atTop (𝓝 vBar))
    {i : Fin m} (hi_freq : ∃ᶠ k in atTop, IsBlockingWall Q A b c (xSeq k) i) :
    ((A *ᵥ xBar.ofLp) i = b i ∧ (A *ᵥ vBar.ofLp) i = 0) ∧
      ∀ k : ℕ, (A *ᵥ (tailZeta Q A b c xSeq xBar vBar k).ofLp) i = (A *ᵥ (xSeq k - xBar).ofLp) i ∧
        (A *ᵥ (tailZeta Q A b c xSeq xBar vBar k).ofLp) i ≤ 0 ∧
        (IsBlockingWall Q A b c (xSeq k) i →
          (A *ᵥ (tailZeta Q A b c xSeq xBar vBar k).ofLp) i < 0 ∧
          (A *ᵥ (tailZeta Q A b c xSeq xBar vBar (k + 1)).ofLp) i = 0) := by
  have hAx_eq : (A *ᵥ xBar.ofLp) i = b i :=
    eq_of_tendsto_of_frequently_eq
      (tendsto_mulVec_of_tendsto A (hxBar.comp (tendsto_add_atTop_nat 1)) i) tendsto_const_nhds
      (hi_freq.mono fun k hk ↦ by
        change (A *ᵥ (xSeq (k + 1)).ofLp) i = b i; rw [ht.succ_eq k]
        exact (isBlockingWall_iff.mp hk).2.2)
  have hAv_eq : (A *ᵥ vBar.ofLp) i = 0 := by
    by_contra hne
    have hpos : 0 < |(A *ᵥ vBar.ofLp) i| := abs_pos.mpr hne
    set ε : ℝ := |(A *ᵥ vBar.ofLp) i| / (2 * (‖rowVec A i‖ + 1))
    have hε : 0 < ε := by positivity
    have hev_shift := (tendsto_add_atTop_nat 1).eventually
      (norm_tailZeta_eventually_le_mul_tailSigma ht hxBar hvBar hε)
    obtain ⟨k, hk_wall, hk_le⟩ := (hi_freq.and_eventually hev_shift).exists
    have hnext_b : (A *ᵥ (xSeq (k + 1)).ofLp) i = b i := by
      rw [ht.succ_eq k]; exact (isBlockingWall_iff.mp hk_wall).2.2
    have hzero : (A *ᵥ (xSeq (k + 1) - xBar).ofLp) i = 0 := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hnext_b, hAx_eq, sub_self]
    have hσ_pos := tailSigma_pos ht (k + 1)
    have hsplit : tailSigma Q A b c xSeq (k + 1) * (A *ᵥ vBar.ofLp) i =
        ⟪rowVec A i, tailZeta Q A b c xSeq xBar vBar (k + 1)⟫_ℝ := by
      rw [inner_rowVec_left, tailZeta_def, mulVec_add_smul_apply, hzero, zero_add]
    have hbound : tailSigma Q A b c xSeq (k + 1) * |(A *ᵥ vBar.ofLp) i| ≤
        tailSigma Q A b c xSeq (k + 1) * (‖rowVec A i‖ * ε) := by
      calc tailSigma Q A b c xSeq (k + 1) * |(A *ᵥ vBar.ofLp) i|
          = |⟪rowVec A i, tailZeta Q A b c xSeq xBar vBar (k + 1)⟫_ℝ| := by
            rw [← hsplit, abs_mul, abs_of_pos hσ_pos]
        _ ≤ ‖rowVec A i‖ * ‖tailZeta Q A b c xSeq xBar vBar (k + 1)‖ := abs_real_inner_le_norm _ _
        _ ≤ tailSigma Q A b c xSeq (k + 1) * (‖rowVec A i‖ * ε) := by
            nlinarith [mul_le_mul_of_nonneg_left hk_le (norm_nonneg (rowVec A i))]
    have hcancel := le_of_mul_le_mul_left hbound hσ_pos
    have h1 : ‖rowVec A i‖ / (2 * (‖rowVec A i‖ + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [norm_nonneg (rowVec A i)]
    have hε_lt : ‖rowVec A i‖ * ε < |(A *ᵥ vBar.ofLp) i| := by
      have hmul := mul_lt_mul_of_pos_right h1 hpos
      exact (by dsimp [ε]; ring : ‖rowVec A i‖ * ε = _).trans_lt (hmul.trans_eq (one_mul _))
    linarith
  refine ⟨⟨hAx_eq, hAv_eq⟩, fun k ↦ ?_⟩
  have hzeta : (A *ᵥ (tailZeta Q A b c xSeq xBar vBar k).ofLp) i =
      (A *ᵥ (xSeq k - xBar).ofLp) i := by
    rw [tailZeta_def, mulVec_add_smul_apply, hAv_eq, mul_zero, add_zero]
  have hsub_le : (A *ᵥ (xSeq k - xBar).ofLp) i ≤ 0 := by
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hAx_eq, sub_nonpos]
    exact mem_qpPolyhedron_iff.mp (ht.mem_qpPolyhedron k) i
  refine ⟨hzeta, hzeta ▸ hsub_le, fun hw ↦ ⟨?_, ?_⟩⟩
  · rw [hzeta, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hAx_eq, sub_neg]
    exact lt_b_of_isBlockingWall (ht.mem_qpPolyhedron k) hw
  · rw [tailZeta_def, mulVec_add_smul_apply, hAv_eq, mul_zero, add_zero, WithLp.ofLp_sub,
      Matrix.mulVec_sub, Pi.sub_apply, ht.succ_eq k, (isBlockingWall_iff.mp hw).2.2, hAx_eq,
      sub_self]

/-- Discrete deviation recursion: on a blocked tail with recurring active
sets `J^{(k)}`, `ζ^{(k)}` and `ζ^{(k+1)}` lie in `ker A_{J^{(k)}}` and obey the discrete deviation
recursion. -/
theorem lem_deviation {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    {xBar vBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto xSeq atTop (𝓝 xBar))
    (hvBar : Tendsto (fun k ↦ slowDirection Q A b c (xSeq k)) atTop (𝓝 vBar))
    {pSeq : ℕ → Fin m → ℝ} (hp : ∀ k : ℕ, IsLINNLSSolution Q A b c (xSeq k) (pSeq k))
    (hJ_rec : IsRecurring (fun k ↦ activeSet (pSeq k))) (k : ℕ) :
    (∀ i ∈ activeSet (pSeq k),
      (A *ᵥ (tailZeta Q A b c xSeq xBar vBar k).ofLp) i = 0 ∧
      (A *ᵥ (tailZeta Q A b c xSeq xBar vBar (k + 1)).ofLp) i = 0) ∧
      tailZeta Q A b c xSeq xBar vBar (k + 1) =
        tailZeta Q A b c xSeq xBar vBar k +
          ((msdStep Q A b c (xSeq k)).toReal * tailSigma Q A b c xSeq k) •
            tailDrift Q A (activeSet (pSeq k)) vBar -
          (msdStep Q A b c (xSeq k)).toReal •
            (compressedHessian Q A (activeSet (pSeq k))).toEuclideanLin
              (tailZeta Q A b c xSeq xBar vBar k) := by
  have hp_nnls : ∀ l, IsNNLSSolution Q A b c (xSeq l) (pSeq l) := fun l ↦
    (isLINNLSSolution_iff.mp (hp l)).1
  have hp_feas : ∀ l, IsNNLSFeasible A b (xSeq l) (pSeq l) := fun l ↦
    (isNNLSSolution_iff.mp (hp_nnls l)).1
  obtain ⟨_, hv_proj, hv_ker⟩ := eq_of_tendsto_slowDirection ht hxBar hvBar hp hJ_rec
  have hbar_act : ∀ i ∈ activeSet (pSeq k), (A *ᵥ xBar.ofLp) i = b i := fun i hi ↦
    eq_of_tendsto_of_frequently_eq (tendsto_mulVec_of_tendsto A hxBar i) tendsto_const_nhds
      ((isRecurring_iff.mp hJ_rec k).mono fun l hl ↦ by
        exact mem_equicorrelationSet_iff.mp (activeSet_subset_equicorrelationSet (hp_feas l)
          (hl ▸ hi)))
  have hker_k : ∀ i ∈ activeSet (pSeq k),
      (A *ᵥ (tailZeta Q A b c xSeq xBar vBar k).ofLp) i = 0 := fun i hi ↦ by
    have hxk := mem_equicorrelationSet_iff.mp (activeSet_subset_equicorrelationSet (hp_feas k) hi)
    rw [tailZeta_def, mulVec_add_smul_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply,
      hxk, hbar_act i hi, hv_ker k i hi, sub_self, mul_zero, add_zero]
  have hker_succ : ∀ i ∈ activeSet (pSeq k),
      (A *ᵥ (tailZeta Q A b c xSeq xBar vBar (k + 1)).ofLp) i = 0 := fun i hi ↦ by
    have hx_next : (A *ᵥ (xSeq (k + 1)).ofLp) i = b i := by
      rw [ht.succ_eq k]
      exact mem_equicorrelationSet_iff.mp
        (activeSet_subset_equicorrelationSet_msdNext (ht.mem_qpPolyhedron k) (hp_nnls k) hi)
    rw [tailZeta_def, mulVec_add_smul_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply,
      hx_next, hbar_act i hi, hv_ker k i hi, sub_self, mul_zero, add_zero]
  refine ⟨fun i hi ↦ ⟨hker_k i hi, hker_succ i hi⟩, ?_⟩
  let P := (nullProj A (activeSet (pSeq k))).toEuclideanLin
  set Δk := (msdStep Q A b c (xSeq k)).toReal
  set σ := tailSigma Q A b c xSeq
  set ζ := tailZeta Q A b c xSeq xBar vBar
  have hd_eq : slowDirection Q A b c (xSeq k) =
      vBar + σ k • tailDrift Q A (activeSet (pSeq k)) vBar -
        (compressedHessian Q A (activeSet (pSeq k))).toEuclideanLin (ζ k) := by
    have hdk := slowDirection_eq_neg_nullProj_quadGrad (ht.mem_qpPolyhedron k) (hp k)
    have hsub : xSeq k - xBar = ζ k - σ k • vBar := by dsimp [ζ, σ]; rw [tailZeta_def]; abel
    have hcomp := (compressedHessian_apply_of_mem_ker (Q := Q) hker_k).symm
    have hgrad :
        quadGrad Q c (xSeq k) = quadGrad Q c xBar + Q.toEuclideanLin (xSeq k - xBar) := by
      rw [← quadGrad_sub]; abel
    rw [hdk, hgrad, map_add, neg_add, show -P (quadGrad Q c xBar) = vBar from hv_proj k, hsub]
    simp only [map_sub, map_smul, neg_sub]
    rw [hcomp, ← tailDrift_def]; abel
  have hσ : σ (k + 1) = σ k - Δk := by linarith [tailSigma_succ ht k]
  dsimp [ζ, σ, Δk] at hd_eq hσ ⊢
  rw [tailZeta_def, tailZeta_def, ht.succ_eq_add_smul k, hd_eq, tailZeta_def, hσ,
    sub_smul, smul_sub, smul_add, smul_smul]; abel

/-- Equation `\label{eq:driven_discrete}`: infinite-series identity for `ζ^{(k)}`. -/
theorem driven_eq_discrete {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    {xBar vBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto xSeq atTop (𝓝 xBar))
    (hvBar : Tendsto (fun k ↦ slowDirection Q A b c (xSeq k)) atTop (𝓝 vBar))
    {pSeq : ℕ → Fin m → ℝ} (hp : ∀ k : ℕ, IsLINNLSSolution Q A b c (xSeq k) (pSeq k))
    (hJ_rec : IsRecurring (fun k ↦ activeSet (pSeq k))) (k : ℕ) :
    tailZeta Q A b c xSeq xBar vBar k =
      -∑' l : ℕ, (msdStep Q A b c (xSeq (k + l))).toReal •
        (tailSigma Q A b c xSeq (k + l) • tailDrift Q A (activeSet (pSeq (k + l))) vBar -
          (compressedHessian Q A (activeSet (pSeq (k + l)))).toEuclideanLin
            (tailZeta Q A b c xSeq xBar vBar (k + l))) := by
  set ζ := tailZeta Q A b c xSeq xBar vBar
  set Δ : ℕ → ℝ := fun l ↦ (msdStep Q A b c (xSeq l)).toReal
  set σ := tailSigma Q A b c xSeq
  set J : ℕ → Finset (Fin m) := fun l ↦ activeSet (pSeq l)
  obtain ⟨M, hM⟩ := bdd_norm_of_tendsto_zero (tailZeta_tendsto_zero ht hxBar vBar)
  set C : ℝ := σ 0 * (opNormMat Q * ‖vBar‖) + opNormMat Q * M
  have hbd : ∀ l : ℕ, ‖Δ (k + l) • (σ (k + l) • tailDrift Q A (J (k + l)) vBar -
      (compressedHessian Q A (J (k + l))).toEuclideanLin (ζ (k + l)))‖ ≤ C * Δ (k + l) := by
    intro l; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    have h1 : ‖σ (k + l) • tailDrift Q A (J (k + l)) vBar‖ ≤ σ 0 * (opNormMat Q * ‖vBar‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tailSigma_pos ht (k + l)).le]
      have hu : ‖tailDrift Q A (J (k + l)) vBar‖ ≤ opNormMat Q * ‖vBar‖ := by
        rw [tailDrift_def]
        exact (norm_nullProj_apply_le A _ _).trans (norm_toEuclideanLin_le_opNormMat Q vBar)
      exact mul_le_mul (tailSigma_antitone ht (Nat.zero_le _)) hu (norm_nonneg _)
        (tailSigma_pos ht 0).le
    have h2 :
        ‖(compressedHessian Q A (J (k + l))).toEuclideanLin (ζ (k + l))‖ ≤ opNormMat Q * M :=
      (norm_compressedHessian_apply_le Q A _ _).trans
        (mul_le_mul_of_nonneg_left (hM (k + l)) (opNormMat_nonneg Q))
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hsum := Summable.of_norm_bounded ((tailSigma_summable ht k).mul_left C) hbd
  have hpart : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N, Δ (k + l) •
      (σ (k + l) • tailDrift Q A (J (k + l)) vBar -
        (compressedHessian Q A (J (k + l))).toEuclideanLin (ζ (k + l))))
      atTop (𝓝 (-ζ k)) := by
    have heq : (fun N : ℕ ↦ ∑ l ∈ Finset.range N, Δ (k + l) •
        (σ (k + l) • tailDrift Q A (J (k + l)) vBar -
          (compressedHessian Q A (J (k + l))).toEuclideanLin (ζ (k + l)))) =
        fun N : ℕ ↦ ζ (k + N) - ζ k := by
      funext N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show k + (N + 1) = (k + N) + 1 by omega]
        have hstep := (lem_deviation ht hxBar hvBar hp hJ_rec (k + N)).2
        rw [smul_sub, ← smul_assoc, smul_eq_mul]
        calc ζ (k + N) - ζ k + ((Δ (k + N) * σ (k + N)) • tailDrift Q A (J (k + N)) vBar -
              Δ (k + N) • (compressedHessian Q A (J (k + N))).toEuclideanLin (ζ (k + N)))
            = (ζ (k + N) + (Δ (k + N) * σ (k + N)) • tailDrift Q A (J (k + N)) vBar -
                Δ (k + N) • (compressedHessian Q A (J (k + N))).toEuclideanLin (ζ (k + N))) -
                ζ k := by abel
          _ = ζ (k + N + 1) - ζ k := by rw [← hstep]
    rw [heq]
    simpa [Function.comp_def, add_comm, zero_sub] using
      ((tailZeta_tendsto_zero ht hxBar vBar).comp (tendsto_add_atTop_nat k)).sub_const (ζ k)
  have htsum := tendsto_nhds_unique hsum.tendsto_sum_tsum_nat hpart
  calc ζ k = -(-ζ k) := by abel
    _ = _ := by rw [← htsum]

/-- Discrete iterated tail sums `σ^{[0]}_k = 1`, `σ^{[j+1]}_k = ∑_{l ≥ k} Δ_l σ^{[j]}_l`. -/
def iterTailSum (Δ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | j + 1, k => ∑' l : ℕ, Δ (k + l) * iterTailSum Δ j (k + l)
@[simp] theorem iterTailSum_zero (Δ : ℕ → ℝ) (k : ℕ) : iterTailSum Δ 0 k = 1 := by
  simp [iterTailSum]
theorem iterTailSum_succ (Δ : ℕ → ℝ) (j k : ℕ) :
    iterTailSum Δ (j + 1) k = ∑' l : ℕ, Δ (k + l) * iterTailSum Δ j (k + l) := by
  rw [iterTailSum]
@[simp] theorem iterTailSum_one (Δ : ℕ → ℝ) (k : ℕ) :
    iterTailSum Δ 1 k = ∑' l : ℕ, Δ (k + l) := by simp [iterTailSum_succ]

theorem iterTailSum_nonneg_and_le {Δ : ℕ → ℝ} (hΔ_pos : ∀ k, 0 ≤ Δ k) (hΔ_sum : Summable Δ) :
    ∀ j : ℕ, (∀ k : ℕ, 0 ≤ iterTailSum Δ j k) ∧
      (∀ k : ℕ, iterTailSum Δ j k ≤ (iterTailSum Δ 1 0) ^ j)
  | 0 => ⟨fun _ ↦ zero_le_one, fun _ ↦ by simp⟩
  | j + 1 => by
    obtain ⟨h0, hle⟩ := iterTailSum_nonneg_and_le hΔ_pos hΔ_sum j
    have hsum : ∀ k : ℕ, Summable (fun l : ℕ ↦ Δ (k + l) * iterTailSum Δ j (k + l)) := fun k ↦
      Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (hΔ_pos _) (h0 _))
        (fun l ↦ mul_le_mul_of_nonneg_left (hle _) (hΔ_pos _))
        ((summable_nat_add_tail hΔ_sum k).mul_right _)
    have h1_nonneg : 0 ≤ iterTailSum Δ 1 0 := by
      rw [iterTailSum_one]; exact tsum_nonneg fun _ ↦ hΔ_pos _
    refine ⟨fun k ↦ tsum_nonneg fun l ↦ mul_nonneg (hΔ_pos _) (h0 _), fun k ↦ ?_⟩
    rw [iterTailSum_succ, pow_succ]
    calc ∑' l : ℕ, Δ (k + l) * iterTailSum Δ j (k + l)
        ≤ ∑' l : ℕ, Δ (k + l) * (iterTailSum Δ 1 0) ^ j :=
          (hsum k).tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_left (hle _) (hΔ_pos _))
            ((summable_nat_add_tail hΔ_sum k).mul_right _)
      _ = (∑' l : ℕ, Δ (k + l)) * (iterTailSum Δ 1 0) ^ j := tsum_mul_right
      _ ≤ (∑' l : ℕ, Δ (0 + l)) * (iterTailSum Δ 1 0) ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1_nonneg j)
          have hadd : (∑ i ∈ Finset.range k, Δ i) + ∑' l : ℕ, Δ (k + l) = ∑' l : ℕ, Δ l := by
            simpa [add_comm] using hΔ_sum.sum_add_tsum_nat_add k
          have hnon := Finset.sum_nonneg fun i (_ : i ∈ Finset.range k) ↦ hΔ_pos i
          simp only [zero_add]; linarith
      _ = (iterTailSum Δ 1 0) ^ j * iterTailSum Δ 1 0 := by rw [iterTailSum_one, mul_comm]

theorem iterTailSum_summable {Δ : ℕ → ℝ} (hΔ_pos : ∀ k, 0 ≤ Δ k) (hΔ_sum : Summable Δ)
    (j k : ℕ) : Summable (fun l : ℕ ↦ Δ (k + l) * iterTailSum Δ j (k + l)) := by
  obtain ⟨h0, hle⟩ := iterTailSum_nonneg_and_le hΔ_pos hΔ_sum j
  exact Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (hΔ_pos _) (h0 _))
    (fun l ↦ mul_le_mul_of_nonneg_left (hle _) (hΔ_pos _))
    ((summable_nat_add_tail hΔ_sum k).mul_right _)

theorem iterTailSum_pos {Δ : ℕ → ℝ} (hΔ_pos : ∀ k, 0 < Δ k) (hΔ_sum : Summable Δ) :
    ∀ j k : ℕ, 0 < iterTailSum Δ j k
  | 0, _ => by simp
  | j + 1, k => by
    rw [iterTailSum_succ]
    have h0 := (iterTailSum_nonneg_and_le (fun r ↦ (hΔ_pos r).le) hΔ_sum j).1
    have hle := (iterTailSum_summable (fun l ↦ (hΔ_pos l).le) hΔ_sum j k).le_tsum 0 fun l _ ↦
      mul_nonneg (hΔ_pos _).le (h0 _)
    exact lt_of_lt_of_le (mul_pos (hΔ_pos _) (iterTailSum_pos hΔ_pos hΔ_sum j _)) hle

theorem iterTailSum_antitone {Δ : ℕ → ℝ} (hΔ_pos : ∀ k, 0 ≤ Δ k) (hΔ_sum : Summable Δ) :
    ∀ j : ℕ, Antitone (iterTailSum Δ j)
  | 0 => fun _ _ _ ↦ by simp
  | j + 1 => antitone_nat_of_succ_le fun k ↦ by
    conv_rhs => rw [iterTailSum_succ, (iterTailSum_summable hΔ_pos hΔ_sum j k).tsum_eq_zero_add,
      add_zero]
    have htail : iterTailSum Δ (j + 1) (k + 1) =
        ∑' l : ℕ, Δ (k + (l + 1)) * iterTailSum Δ j (k + (l + 1)) := by
      rw [iterTailSum_succ]
      exact tsum_congr fun l ↦ by rw [show k + 1 + l = k + (l + 1) by omega]
    have h0 : 0 ≤ Δ k * iterTailSum Δ j k :=
      mul_nonneg (hΔ_pos k) ((iterTailSum_nonneg_and_le hΔ_pos hΔ_sum j).1 k)
    linarith

theorem iterTailSum_succ_le_mul {Δ : ℕ → ℝ} (hΔ_pos : ∀ k, 0 ≤ Δ k) (hΔ_sum : Summable Δ)
    (j k : ℕ) : iterTailSum Δ (j + 1) k ≤ iterTailSum Δ 1 k * iterTailSum Δ j k := by
  rw [iterTailSum_succ, iterTailSum_one, ← tsum_mul_right]
  exact (iterTailSum_summable hΔ_pos hΔ_sum j k).tsum_le_tsum
    (fun l ↦ mul_le_mul_of_nonneg_left
      (iterTailSum_antitone hΔ_pos hΔ_sum j (Nat.le_add_right k l)) (hΔ_pos _))
    ((summable_nat_add_tail hΔ_sum k).mul_right _)

theorem iterTailSum_le_pow {Δ : ℕ → ℝ} (hΔ_pos : ∀ k, 0 ≤ Δ k) (hΔ_sum : Summable Δ) :
    ∀ j k : ℕ, iterTailSum Δ j k ≤ (iterTailSum Δ 1 k) ^ j
  | 0, _ => by simp
  | j + 1, k => by
    rw [pow_succ']
    have h1 : 0 ≤ iterTailSum Δ 1 k := by rw [iterTailSum_one]; exact tsum_nonneg fun _ ↦ hΔ_pos _
    exact (iterTailSum_succ_le_mul hΔ_pos hΔ_sum j k).trans
      (mul_le_mul_of_nonneg_left (iterTailSum_le_pow hΔ_pos hΔ_sum j k) h1)

private lemma discrete_driven_shared {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {Δ s : ℕ → ℝ} (hΔ_pos : ∀ k, 0 < Δ k) (hΔ_sum : Summable Δ)
    (hs_pos : ∀ k, 0 < s k) (hs_anti : Antitone s) {J : ℕ → Finset (Fin m)}
    (hJ_rec : IsRecurring J) (hVec : EuclideanSpace ℝ (Fin n))
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) (hω_bdd : ∃ M : ℝ, ∀ k : ℕ, ‖ω k‖ ≤ M)
    (hω_eq : ∀ k : ℕ, ω k = -∑' l : ℕ, Δ (k + l) •
      (s (k + l) • (nullProj A (J (k + l))).toEuclideanLin hVec -
        (compressedHessian Q A (J (k + l))).toEuclideanLin (ω (k + l))))
    (hω_ker : ∀ k : ℕ, ∀ i ∈ J k, (A *ᵥ (ω k).ofLp) i = 0) :
    ∃ uCom : EuclideanSpace ℝ (Fin n),
      (∀ k : ℕ, (nullProj A (J k)).toEuclideanLin hVec = uCom) ∧
      (∀ k : ℕ, ∀ i ∈ J k, (A *ᵥ uCom.ofLp) i = 0) ∧
      (∀ k : ℕ, opNormMat Q * iterTailSum Δ 1 k ≤ 1 / 2 →
        ‖ω k‖ ≤ 2 * ‖uCom‖ * ∑' l : ℕ, Δ (k + l) * s (k + l)) := by
  classical
  let σ : ℕ → ℝ := iterTailSum Δ 1
  let Λ : ℕ → ℝ := fun k ↦ ∑' l : ℕ, Δ (k + l) * s (k + l)
  have hΔ0 : ∀ k, 0 ≤ Δ k := fun k ↦ (hΔ_pos k).le
  have hsum_k : ∀ k, Summable (fun l : ℕ ↦ Δ (k + l)) := summable_nat_add_tail hΔ_sum
  have hΛ_sum : ∀ k, Summable (fun l : ℕ ↦ Δ (k + l) * s (k + l)) := fun k ↦
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (hΔ0 _) (hs_pos _).le)
      (fun l ↦ mul_le_mul_of_nonneg_left (hs_anti (Nat.zero_le _)) (hΔ0 _))
      ((hsum_k k).mul_right _)
  have hΛ_anti : Antitone Λ := antitone_nat_of_succ_le fun k ↦ by
    dsimp [Λ]; rw [(hΛ_sum k).tsum_eq_zero_add, add_zero]
    have htail : ∑' l : ℕ, Δ (k + (l + 1)) * s (k + (l + 1)) =
        ∑' l : ℕ, Δ (k + 1 + l) * s (k + 1 + l) :=
      tsum_congr fun l ↦ by rw [show k + (l + 1) = k + 1 + l by omega]
    linarith [mul_nonneg (hΔ0 k) (hs_pos k).le, htail]
  have hΛ_le : ∀ k, Λ k ≤ σ k * s k := fun k ↦ by
    dsimp [Λ, σ]; rw [iterTailSum_one, ← tsum_mul_right]
    exact (hΛ_sum k).tsum_le_tsum
      (fun l ↦ mul_le_mul_of_nonneg_left (hs_anti (Nat.le_add_right k l)) (hΔ0 _))
      ((hsum_k k).mul_right _)
  let u : Finset (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun J' ↦ (nullProj A J').toEuclideanLin hVec
  let 𝓙 : Finset (Finset (Fin m)) := Finset.univ.filter (fun J' ↦ ∃ k : ℕ, J k = J')
  have h𝓙_ne : 𝓙.Nonempty := ⟨J 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩
  let uMax : ℝ := 𝓙.sup' h𝓙_ne (fun J' ↦ ‖u J'‖)
  have hu_le : ∀ k : ℕ, ‖u (J k)‖ ≤ uMax := fun k ↦
    Finset.le_sup' (fun J' ↦ ‖u J'‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, rfl⟩)
  have huMax0 : 0 ≤ uMax := (norm_nonneg (u (J 0))).trans (hu_le 0)
  have hnorm_bd : ∀ (r : ℕ) (B : ℝ), (∀ q ≥ r, ‖ω q‖ ≤ B) → ∀ l : ℕ,
      ‖Δ (r + l) • (s (r + l) • u (J (r + l)) -
          (compressedHessian Q A (J (r + l))).toEuclideanLin (ω (r + l)))‖ ≤
        uMax * (Δ (r + l) * s (r + l)) + (opNormMat Q * B) * Δ (r + l) := by
    intro r B hB l; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hΔ0 _)]
    have h1 : ‖s (r + l) • u (J (r + l))‖ ≤ uMax * s (r + l) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hu_le (r + l)) (hs_pos _).le
    have h2 :
        ‖(compressedHessian Q A (J (r + l))).toEuclideanLin (ω (r + l))‖ ≤ opNormMat Q * B :=
      (norm_compressedHessian_apply_le Q A _ _).trans
        (mul_le_mul_of_nonneg_left (hB (r + l) (Nat.le_add_right r l)) (opNormMat_nonneg Q))
    linarith [mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h1 h2)) (hΔ0 (r + l))]
  have hpart1 : ∀ k : ℕ, opNormMat Q * σ k ≤ 1 / 2 → ‖ω k‖ ≤ 2 * uMax * Λ k := by
    intro k hk; obtain ⟨M, hM⟩ := hω_bdd
    let Ω : ℝ := sSup {r : ℝ | ∃ m ≥ k, r = ‖ω m‖}
    have hS_ne : {r : ℝ | ∃ m ≥ k, r = ‖ω m‖}.Nonempty := ⟨‖ω k‖, k, le_rfl, rfl⟩
    have hS_bdd : BddAbove {r : ℝ | ∃ m ≥ k, r = ‖ω m‖} :=
      ⟨M, by rintro r ⟨m, _, rfl⟩; exact hM m⟩
    have hΩ_ge : ∀ m ≥ k, ‖ω m‖ ≤ Ω := fun m hm ↦ le_csSup hS_bdd ⟨m, hm, rfl⟩
    have hΩ_nonneg : 0 ≤ Ω := (norm_nonneg (ω k)).trans (hΩ_ge k le_rfl)
    have hm_le : ∀ m ≥ k, ‖ω m‖ ≤ uMax * Λ k + (1 / 2 : ℝ) * Ω := fun m hm ↦ by
      have hbd := hnorm_bd m Ω (fun q hq ↦ hΩ_ge q (hm.trans hq))
      have hsum_maj := ((hΛ_sum m).mul_left uMax).add ((hsum_k m).mul_left (opNormMat Q * Ω))
      have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum_maj
      have htsum_le : ‖ω m‖ ≤ uMax * Λ m + (opNormMat Q * σ m) * Ω := by
        rw [hω_eq m, norm_neg]
        refine (norm_tsum_le_tsum_norm hsum_norm).trans
          ((hsum_norm.tsum_le_tsum hbd hsum_maj).trans_eq ?_)
        rw [((hΛ_sum m).mul_left uMax).tsum_add ((hsum_k m).mul_left (opNormMat Q * Ω)),
          tsum_mul_left, tsum_mul_left]
        dsimp [Λ, σ]; rw [iterTailSum_one]; ring
      have h1 : uMax * Λ m ≤ uMax * Λ k := mul_le_mul_of_nonneg_left (hΛ_anti hm) huMax0
      have h2 : opNormMat Q * σ m ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (iterTailSum_antitone hΔ0 hΔ_sum 1 hm)
          (opNormMat_nonneg Q)).trans hk
      nlinarith [mul_le_mul_of_nonneg_right h2 hΩ_nonneg]
    have hΩ_le : Ω ≤ uMax * Λ k + (1 / 2 : ℝ) * Ω :=
      csSup_le hS_ne (by rintro _ ⟨m, hm, rfl⟩; exact hm_le m hm)
    linarith [hΩ_ge k le_rfl]
  obtain ⟨JTilde, hJTilde_mem, hJTilde_min⟩ := 𝓙.exists_min_image (fun J' ↦ ‖u J'‖) h𝓙_ne
  obtain ⟨kMin, hkMin⟩ := (Finset.mem_filter.mp hJTilde_mem).2
  set uCom := u JTilde
  set qCom := hVec - uCom
  have hu_inner : ∀ J' : Finset (Fin m), ⟪hVec, u J'⟫_ℝ = ‖u J'‖ ^ 2 := fun J' ↦ by
    have hidem : (nullProj A J').toEuclideanLin (u J') = u J' :=
      nullProj_apply_eq_self fun i hi ↦ mulVec_nullProj_apply_of_mem hi
    have hs := isSymm_toEuclideanLin (isSymm_nullProj A J') hVec (u J')
    have horth : ⟪hVec - u J', u J'⟫_ℝ = 0 := by
      calc ⟪hVec - u J', u J'⟫_ℝ
          = ⟪hVec, u J'⟫_ℝ - ⟪(nullProj A J').toEuclideanLin hVec, u J'⟫_ℝ := inner_sub_left _ _ _
        _ = ⟪hVec, u J'⟫_ℝ - ⟪hVec, (nullProj A J').toEuclideanLin (u J')⟫_ℝ :=
            congrArg (⟪hVec, u J'⟫_ℝ - ·) hs.symm
        _ = 0 := by rw [hidem, sub_self]
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at horth; linarith
  have hq_test : ∀ J' ∈ 𝓙, (1 / 2 : ℝ) * ‖u J' - uCom‖ ^ 2 ≤ ⟪qCom, u J'⟫_ℝ := fun J' hJ' ↦ by
    have hmin_sq := pow_le_pow_left₀ (norm_nonneg _) (hJTilde_min J' hJ') 2
    have hq_id : ⟪qCom, u J'⟫_ℝ = (1 / 2 : ℝ) * ‖u J' - uCom‖ ^ 2 +
        (1 / 2 : ℝ) * (‖u J'‖ ^ 2 - ‖uCom‖ ^ 2) := by
      dsimp [qCom]
      rw [inner_sub_left, hu_inner J', norm_sub_sq_real, real_inner_comm uCom (u J')]
      ring
    linarith
  have hq_ker_tilde : ∀ v : EuclideanSpace ℝ (Fin n),
      (∀ i ∈ JTilde, (A *ᵥ v.ofLp) i = 0) → ⟪qCom, v⟫_ℝ = 0 := fun v hv ↦ by
    have hs := isSymm_toEuclideanLin (isSymm_nullProj A JTilde) hVec v
    calc ⟪qCom, v⟫_ℝ
        = ⟪hVec, v⟫_ℝ - ⟪(nullProj A JTilde).toEuclideanLin hVec, v⟫_ℝ := inner_sub_left _ _ _
      _ = ⟪hVec, v⟫_ℝ - ⟪hVec, (nullProj A JTilde).toEuclideanLin v⟫_ℝ :=
          congrArg (⟪hVec, v⟫_ℝ - ·) hs.symm
      _ = 0 := by rw [nullProj_apply_eq_self hv, sub_self]
  have hq_ann : ∀ J' : Finset (Fin m), u J' = uCom → ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪qCom, (compressedHessian Q A J').toEuclideanLin v⟫_ℝ = 0 := fun J' hJu v ↦ by
    have hPuCom : (nullProj A J').toEuclideanLin uCom = uCom :=
      nullProj_apply_eq_self fun i hi ↦ by rw [← hJu]; exact mulVec_nullProj_apply_of_mem hi
    have hPq : (nullProj A J').toEuclideanLin qCom = 0 := by
      dsimp [qCom]; rw [map_sub, hPuCom]; dsimp [u] at hJu; rw [hJu, sub_self]
    calc ⟪qCom, (compressedHessian Q A J').toEuclideanLin v⟫_ℝ
        = ⟪qCom, (nullProj A J').toEuclideanLin ((Q * nullProj A J').toEuclideanLin v)⟫_ℝ := by
          congr 1; apply WithLp.ofLp_injective 2
          simp [compressedHessian_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = ⟪(nullProj A J').toEuclideanLin qCom, (Q * nullProj A J').toEuclideanLin v⟫_ℝ :=
          isSymm_toEuclideanLin (isSymm_nullProj A J') _ _
      _ = 0 := by rw [hPq, inner_zero_left]
  have hall_eq : ∀ k : ℕ, u (J k) = uCom := by
    by_contra hnot; push Not at hnot; obtain ⟨kBad, hkBad⟩ := hnot
    let 𝓙_bad := 𝓙.filter (fun J' ↦ u J' ≠ uCom)
    have hbad_ne : 𝓙_bad.Nonempty := ⟨J kBad, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, kBad, rfl⟩, hkBad⟩⟩
    let β : ℝ := (1 / 2 : ℝ) * 𝓙_bad.inf' hbad_ne (fun J' ↦ ‖u J' - uCom‖ ^ 2)
    have hβ_pos : 0 < β := by
      rw [mul_pos_iff_of_pos_left (by norm_num), Finset.lt_inf'_iff]; intro J' hJ'
      exact sq_pos_of_ne_zero
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hJ').2))
    have hσ_lim : Tendsto σ atTop (𝓝 0) :=
      (tailSum_tendsto_zero hΔ_sum).congr fun k ↦ (iterTailSum_one Δ k).symm
    have hσ1 : Tendsto (fun k ↦ opNormMat Q * σ k) atTop (𝓝 0) := by
      simpa using hσ_lim.const_mul (opNormMat Q)
    have hσ2 : Tendsto (fun k ↦ 2 * opNormMat Q * uMax * ‖qCom‖ * σ k) atTop (𝓝 0) := by
      simpa using hσ_lim.const_mul (2 * opNormMat Q * uMax * ‖qCom‖)
    obtain ⟨k₀, hk₀_J, hk₀_σ, hk₀_β⟩ := ((isRecurring_iff.mp hJ_rec kMin).and_eventually
      ((hσ1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (hσ2.eventually (Iio_mem_nhds hβ_pos)))).exists
    have hωk₀_orth : ⟪qCom, ω k₀⟫_ℝ = 0 :=
      hq_ker_tilde (ω k₀) fun i hi ↦ hω_ker k₀ i ((hk₀_J.trans hkMin) ▸ hi)
    let T : ℕ → ℝ := fun l ↦ Δ (k₀ + l) * (s (k₀ + l) * ⟪qCom, u (J (k₀ + l))⟫_ℝ -
      ⟪qCom, (compressedHessian Q A (J (k₀ + l))).toEuclideanLin (ω (k₀ + l))⟫_ℝ)
    have hsum_ω : Summable (fun l : ℕ ↦ Δ (k₀ + l) • (s (k₀ + l) • u (J (k₀ + l)) -
        (compressedHessian Q A (J (k₀ + l))).toEuclideanLin (ω (k₀ + l)))) := by
      obtain ⟨M, hM⟩ := hω_bdd
      exact Summable.of_norm_bounded (((hΛ_sum k₀).mul_left uMax).add
        ((hsum_k k₀).mul_left (opNormMat Q * M))) (hnorm_bd k₀ M fun q _ ↦ hM q)
    have hsum_T : Summable T := by
      simpa [T, innerSL_apply_apply, inner_smul_right, inner_sub_right] using
        (innerSL ℝ qCom).summable hsum_ω
    have hT_tsum : ∑' l : ℕ, T l = 0 := by
      have hmap := (innerSL ℝ qCom).map_tsum hsum_ω
      have hneg := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪qCom, z⟫_ℝ) (hω_eq k₀)
      rw [hωk₀_orth, inner_neg_right] at hneg
      have hinner0 : (innerSL ℝ qCom) (∑' l : ℕ, Δ (k₀ + l) • (s (k₀ + l) • u (J (k₀ + l)) -
          (compressedHessian Q A (J (k₀ + l))).toEuclideanLin (ω (k₀ + l)))) = 0 := by
        simpa [innerSL_apply_apply] using neg_eq_zero.mp hneg.symm
      rw [hmap] at hinner0
      simpa [T, innerSL_apply_apply, inner_smul_right, inner_sub_right] using hinner0
    have hbad_pos : ∀ l : ℕ, J (k₀ + l) ∈ 𝓙_bad → 0 < T l := fun l hbad ↦ by
      have h1 : β ≤ ⟪qCom, u (J (k₀ + l))⟫_ℝ :=
        (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hbad) (by norm_num)).trans
          (hq_test _ (Finset.mem_filter.mp hbad).1)
      have hσ_kl : opNormMat Q * σ (k₀ + l) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (iterTailSum_antitone hΔ0 hΔ_sum 1 (Nat.le_add_right k₀ l))
          (opNormMat_nonneg Q)).trans hk₀_σ
      have hω_bd : ‖ω (k₀ + l)‖ ≤ 2 * uMax * (σ k₀ * s (k₀ + l)) :=
        (hpart1 (k₀ + l) hσ_kl).trans (mul_le_mul_of_nonneg_left
          ((hΛ_le (k₀ + l)).trans (mul_le_mul_of_nonneg_right
            (iterTailSum_antitone hΔ0 hΔ_sum 1 (Nat.le_add_right k₀ l)) (hs_pos _).le))
          (mul_nonneg zero_le_two huMax0))
      have hQ0 := opNormMat_nonneg Q
      have h2 : ⟪qCom, (compressedHessian Q A (J (k₀ + l))).toEuclideanLin (ω (k₀ + l))⟫_ℝ ≤
          2 * opNormMat Q * uMax * ‖qCom‖ * σ k₀ * s (k₀ + l) := by
        calc ⟪qCom, (compressedHessian Q A (J (k₀ + l))).toEuclideanLin (ω (k₀ + l))⟫_ℝ
            ≤ ‖qCom‖ * ‖(compressedHessian Q A (J (k₀ + l))).toEuclideanLin (ω (k₀ + l))‖ :=
              real_inner_le_norm _ _
          _ ≤ ‖qCom‖ * (opNormMat Q * ‖ω (k₀ + l)‖) :=
              mul_le_mul_of_nonneg_left (norm_compressedHessian_apply_le Q A _ _) (norm_nonneg _)
          _ ≤ ‖qCom‖ * (opNormMat Q * (2 * uMax * (σ k₀ * s (k₀ + l)))) := by gcongr
          _ = 2 * opNormMat Q * uMax * ‖qCom‖ * σ k₀ * s (k₀ + l) := by ring
      refine mul_pos (hΔ_pos _) ?_
      have hmul := mul_le_mul_of_nonneg_left h1 (hs_pos (k₀ + l)).le
      linarith [mul_pos (hs_pos (k₀ + l)) (sub_pos.mpr hk₀_β)]
    have hT_nonneg : ∀ l : ℕ, 0 ≤ T l := fun l ↦ by
      by_cases hu_eq : u (J (k₀ + l)) = uCom
      · dsimp [T]; rw [hu_eq, hq_ker_tilde uCom (fun _ hi ↦ mulVec_nullProj_apply_of_mem hi),
          hq_ann (J (k₀ + l)) hu_eq (ω (k₀ + l)), mul_zero, sub_self, mul_zero]
      · exact (hbad_pos l (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₀ + l, rfl⟩, hu_eq⟩)).le
    obtain ⟨m₀, hm₀, hJm₀⟩ := (Filter.frequently_atTop.mp (isRecurring_iff.mp hJ_rec kBad)) k₀
    have hTl_pos : 0 < T (m₀ - k₀) := by
      have hm₀_eq : k₀ + (m₀ - k₀) = m₀ := Nat.add_sub_cancel' hm₀
      exact hbad_pos (m₀ - k₀) (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₀ + (m₀ - k₀), rfl⟩,
          by rw [hm₀_eq, hJm₀]; exact hkBad⟩)
    linarith [hsum_T.le_tsum (m₀ - k₀) fun l _ ↦ hT_nonneg l]
  have huMax_eq : uMax = ‖uCom‖ := le_antisymm
    (Finset.sup'_le h𝓙_ne _ fun _ hJ' ↦ by
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hJ').2; rw [hall_eq k])
    (by rw [← hall_eq 0]; exact hu_le 0)
  refine ⟨uCom, hall_eq, fun k i hi ↦ ?_, fun k hk ↦ ?_⟩
  · rw [← hall_eq k]; exact mulVec_nullProj_apply_of_mem hi
  · exact (hpart1 k hk).trans_eq (by rw [huMax_eq])

/-- Discrete alignment hierarchy and eventual sign/vanishing dichotomy for `⟪a, ζ^{(k)}⟫`. -/
theorem lem_discrete_tail {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (ht : IsBlockedTail Q A b c xSeq)
    {xBar vBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto xSeq atTop (𝓝 xBar))
    (hvBar : Tendsto (fun k ↦ slowDirection Q A b c (xSeq k)) atTop (𝓝 vBar))
    {pSeq : ℕ → Fin m → ℝ} (hp : ∀ k : ℕ, IsLINNLSSolution Q A b c (xSeq k) (pSeq k))
    (hJ_rec : IsRecurring (fun k ↦ activeSet (pSeq k))) :
    let Δ : ℕ → ℝ := fun k ↦ (msdStep Q A b c (xSeq k)).toReal
    let σ := tailSigma Q A b c xSeq
    let ζ := tailZeta Q A b c xSeq xBar vBar
    (∃ uSeq : ℕ → EuclideanSpace ℝ (Fin n), uSeq 0 = vBar ∧
      (∀ k : ℕ, ∀ j : ℕ,
        (compressedHessian Q A (activeSet (pSeq k))).toEuclideanLin (uSeq j) = uSeq (j + 1) ∧
        ∀ i ∈ activeSet (pSeq k), (A *ᵥ (uSeq (j + 1)).ofLp) i = 0) ∧
      ∀ r : ℕ, ∀ k : ℕ, opNormMat Q * σ k ≤ 1 / 2 →
        ‖ζ k + ∑ j ∈ Finset.range r, iterTailSum Δ (j + 2) k • uSeq (j + 1)‖ ≤
          2 * ‖uSeq (r + 1)‖ * iterTailSum Δ (r + 2) k) ∧
      ∀ a : EuclideanSpace ℝ (Fin n), ∃ k_a : ℕ,
        (∀ k ≥ k_a, ⟪a, ζ k⟫_ℝ = 0) ∨ (∀ k ≥ k_a, ⟪a, ζ k⟫_ℝ ≠ 0) := by
  intro Δ σ ζ
  set J : ℕ → Finset (Fin m) := fun k ↦ activeSet (pSeq k)
  have hΔ_pos : ∀ k, 0 < Δ k := ht.msdStep_toReal_pos
  have hΔ0 : ∀ k, 0 ≤ Δ k := fun k ↦ (hΔ_pos k).le
  have hΔ_sum : Summable Δ := ht.summable_msdStep
  obtain ⟨_, _, hv_ker⟩ := eq_of_tendsto_slowDirection ht hxBar hvBar hp hJ_rec
  let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
    ((compressedHessian Q A (J 0)).toEuclideanLin)^[j] vBar
  let ω : ℕ → ℕ → EuclideanSpace ℝ (Fin n) := fun r k ↦
    ζ k + ∑ j ∈ Finset.range r, iterTailSum Δ (j + 2) k • uSeq (j + 1)
  have hω_step : ∀ r k, ω (r + 1) k = ω r k + iterTailSum Δ (r + 2) k • uSeq (r + 1) :=
    fun r k ↦ by dsimp [ω]; rw [Finset.sum_range_succ, ← add_assoc]
  have hinv_P : ∀ r : ℕ,
      (∀ k : ℕ, ∀ i ∈ J k, (A *ᵥ (uSeq r).ofLp) i = 0) ∧
      (∃ M : ℝ, ∀ k : ℕ, ‖ω r k‖ ≤ M) ∧
      (∀ k : ℕ, ∀ i ∈ J k, (A *ᵥ (ω r k).ofLp) i = 0) ∧
      (∀ k : ℕ, ω r k = -∑' l : ℕ, Δ (k + l) •
        (iterTailSum Δ (r + 1) (k + l) •
            (nullProj A (J (k + l))).toEuclideanLin (Q.toEuclideanLin (uSeq r)) -
          (compressedHessian Q A (J (k + l))).toEuclideanLin (ω r (k + l)))) := by
    intro r; induction r with
    | zero =>
      have hω0 : ω 0 = ζ := funext fun k ↦ by simp [ω]
      refine ⟨hv_ker, hω0 ▸ bdd_norm_of_tendsto_zero (tailZeta_tendsto_zero ht hxBar vBar),
        fun k i hi ↦ by rw [hω0]; exact (lem_deviation ht hxBar hvBar hp hJ_rec k).1 i hi |>.1,
        fun k ↦ ?_⟩
      rw [hω0]; dsimp [ζ, Δ, J, uSeq]
      simpa [iterTailSum_one, tailSigma_def, tailDrift_def] using
        driven_eq_discrete ht hxBar hvBar hp hJ_rec k
    | succ r ih =>
      obtain ⟨hu_ker, hM, hω_ker, hω_eq⟩ := ih
      obtain ⟨uCom, hu_eq, huCom_ker, _⟩ :=
        discrete_driven_shared hΔ_pos hΔ_sum (iterTailSum_pos hΔ_pos hΔ_sum (r + 1))
          (iterTailSum_antitone hΔ0 hΔ_sum (r + 1)) hJ_rec (Q.toEuclideanLin (uSeq r))
          (ω r) hM hω_eq hω_ker
      have huCom_eq : uCom = uSeq (r + 1) := by
        have h0 := hu_eq 0
        rw [← compressedHessian_apply_of_mem_ker (hu_ker 0)] at h0
        simpa [uSeq, Function.iterate_succ_apply'] using h0.symm
      subst huCom_eq
      obtain ⟨Mr, hMr⟩ := hM
      have hM_succ : ∃ M : ℝ, ∀ k : ℕ, ‖ω (r + 1) k‖ ≤ M := by
        refine ⟨Mr + (iterTailSum Δ 1 0) ^ (r + 2) * ‖uSeq (r + 1)‖, fun k ↦ ?_⟩
        rw [hω_step]
        obtain ⟨h0, hle⟩ := iterTailSum_nonneg_and_le hΔ0 hΔ_sum (r + 2)
        have hbd : ‖iterTailSum Δ (r + 2) k • uSeq (r + 1)‖ ≤
            (iterTailSum Δ 1 0) ^ (r + 2) * ‖uSeq (r + 1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 k)]
          exact mul_le_mul_of_nonneg_right (hle k) (norm_nonneg _)
        exact (norm_add_le _ _).trans (add_le_add (hMr k) hbd)
      have hω_succ_ker : ∀ k : ℕ, ∀ i ∈ J k, (A *ᵥ (ω (r + 1) k).ofLp) i = 0 := fun k i hi ↦ by
        rw [hω_step, mulVec_add_smul_apply, hω_ker k i hi, huCom_ker k i hi, mul_zero, add_zero]
      refine ⟨huCom_ker, hM_succ, hω_succ_ker, fun k ↦ ?_⟩
      have hsum_A : Summable (fun l : ℕ ↦ Δ (k + l) • (iterTailSum Δ (r + 1) (k + l) •
          (nullProj A (J (k + l))).toEuclideanLin (Q.toEuclideanLin (uSeq r)) -
          (compressedHessian Q A (J (k + l))).toEuclideanLin (ω r (k + l)))) := by
        obtain ⟨h0, hle⟩ := iterTailSum_nonneg_and_le hΔ0 hΔ_sum (r + 1)
        refine Summable.of_norm_bounded ((summable_nat_add_tail hΔ_sum k).mul_left
          ((iterTailSum Δ 1 0) ^ (r + 1) * ‖uSeq (r + 1)‖ + opNormMat Q * Mr)) fun l ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hΔ0 _), hu_eq (k + l)]
        have h1 : ‖iterTailSum Δ (r + 1) (k + l) • uSeq (r + 1)‖ ≤
            (iterTailSum Δ 1 0) ^ (r + 1) * ‖uSeq (r + 1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
          exact mul_le_mul_of_nonneg_right (hle _) (norm_nonneg _)
        have h2 : ‖(compressedHessian Q A (J (k + l))).toEuclideanLin (ω r (k + l))‖ ≤
            opNormMat Q * Mr :=
          (norm_compressedHessian_apply_le Q A _ _).trans
            (mul_le_mul_of_nonneg_left (hMr _) (opNormMat_nonneg Q))
        linarith [mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
          (hΔ0 (k + l))]
      have hsum_B := (iterTailSum_summable hΔ0 hΔ_sum (r + 1) k).smul_const (uSeq (r + 1))
      have htsum_B : iterTailSum Δ (r + 2) k • uSeq (r + 1) =
          ∑' l : ℕ, (Δ (k + l) * iterTailSum Δ (r + 1) (k + l)) • uSeq (r + 1) := by
        rw [iterTailSum_succ, ← (iterTailSum_summable hΔ0 hΔ_sum (r + 1) k).tsum_smul_const]
      rw [hω_step, hω_eq k, htsum_B, ← sub_eq_neg_add]
      calc (∑' l : ℕ, (Δ (k + l) * iterTailSum Δ (r + 1) (k + l)) • uSeq (r + 1)) -
            ∑' l : ℕ, Δ (k + l) • (iterTailSum Δ (r + 1) (k + l) •
                (nullProj A (J (k + l))).toEuclideanLin (Q.toEuclideanLin (uSeq r)) -
              (compressedHessian Q A (J (k + l))).toEuclideanLin (ω r (k + l)))
          = ∑' l : ℕ, Δ (k + l) • (compressedHessian Q A (J (k + l))).toEuclideanLin
              (ω r (k + l)) := by
            rw [← hsum_B.tsum_sub hsum_A]
            exact tsum_congr fun l ↦ by rw [hu_eq (k + l), mul_smul, smul_sub]; abel
        _ = -∑' l : ℕ, Δ (k + l) • (iterTailSum Δ (r + 2) (k + l) •
              (nullProj A (J (k + l))).toEuclideanLin (Q.toEuclideanLin (uSeq (r + 1))) -
              (compressedHessian Q A (J (k + l))).toEuclideanLin (ω (r + 1) (k + l))) := by
            rw [← tsum_neg]; refine tsum_congr fun l ↦ ?_
            have hr_eq : ω r (k + l) = ω (r + 1) (k + l) -
                iterTailSum Δ (r + 2) (k + l) • uSeq (r + 1) := by rw [hω_step]; abel
            rw [hr_eq, map_sub, map_smul, compressedHessian_apply_of_mem_ker (huCom_ker (k + l))]
            simp only [smul_sub]; abel
  have halign : ∀ r : ℕ,
      (∀ k : ℕ, (compressedHessian Q A (J k)).toEuclideanLin (uSeq r) = uSeq (r + 1) ∧
        ∀ i ∈ J k, (A *ᵥ (uSeq (r + 1)).ofLp) i = 0) ∧
      (∀ k : ℕ, opNormMat Q * σ k ≤ 1 / 2 →
        ‖ω r k‖ ≤ 2 * ‖uSeq (r + 1)‖ * iterTailSum Δ (r + 2) k) := fun r ↦ by
    obtain ⟨hu_ker, hM, hω_ker, hω_eq⟩ := hinv_P r
    obtain ⟨uCom, hu_eq, huCom_ker, hbd⟩ :=
      discrete_driven_shared hΔ_pos hΔ_sum (iterTailSum_pos hΔ_pos hΔ_sum (r + 1))
        (iterTailSum_antitone hΔ0 hΔ_sum (r + 1)) hJ_rec (Q.toEuclideanLin (uSeq r))
        (ω r) hM hω_eq hω_ker
    have huCom_eq : uCom = uSeq (r + 1) := by
      have h0 := hu_eq 0
      rw [← compressedHessian_apply_of_mem_ker (hu_ker 0)] at h0
      simpa [uSeq, Function.iterate_succ_apply'] using h0.symm
    subst huCom_eq
    refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
    · rw [compressedHessian_apply_of_mem_ker (hu_ker k)]; exact ⟨hu_eq k, huCom_ker k⟩
    · have hk' : opNormMat Q * iterTailSum Δ 1 k ≤ 1 / 2 := by
        simpa [σ, iterTailSum_one, tailSigma_def] using hk
      have hbd' := hbd k hk'; rwa [← iterTailSum_succ Δ (r + 1) k] at hbd'
  refine ⟨⟨uSeq, rfl, fun k j ↦ (halign j).1 k, fun r k hk ↦ (halign r).2 k hk⟩, fun a ↦ ?_⟩
  have hu_norm_le : ∀ j : ℕ, ‖uSeq j‖ ≤ (opNormMat Q) ^ j * ‖vBar‖ := fun j ↦ by
    induction j with
    | zero => simp [uSeq]
    | succ j ih =>
      dsimp only [uSeq] at ih ⊢; rw [Function.iterate_succ_apply', pow_succ']
      exact (norm_compressedHessian_apply_le Q A (J 0) _).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (opNormMat_nonneg Q))
  have hσ_lim : Tendsto σ atTop (𝓝 0) := tailSigma_tendsto_zero ht
  have hσQ : Tendsto (fun k ↦ opNormMat Q * σ k) atTop (𝓝 0) := by
    simpa using hσ_lim.const_mul (opNormMat Q)
  obtain ⟨k', hk'⟩ := Filter.eventually_atTop.mp
    (hσQ.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  by_cases hall_zero : ∀ j : ℕ, ⟪a, uSeq (j + 1)⟫_ℝ = 0
  · refine ⟨k', Or.inl fun k hk ↦ ?_⟩
    have hσ_eq : iterTailSum Δ 1 k = σ k := by dsimp [σ]; rw [iterTailSum_one, tailSigma_def]
    have hbd_r : ∀ r : ℕ, |⟪a, ζ k⟫_ℝ| ≤ (1 / 2 : ℝ) ^ r * (‖a‖ * ‖vBar‖ * σ k) := fun r ↦ by
      have hω_inner : ⟪a, ω r k⟫_ℝ = ⟪a, ζ k⟫_ℝ := by
        dsimp [ω]; rw [inner_add_right, inner_sum]; simp [inner_smul_right, hall_zero]
      have h1 : |⟪a, ζ k⟫_ℝ| ≤ ‖a‖ * ‖ω r k‖ := by
        rw [← hω_inner]; exact abs_real_inner_le_norm _ _
      have h2 := (halign r).2 k (hk' k hk)
      have h3 := hu_norm_le (r + 1)
      have h4 := iterTailSum_le_pow hΔ0 hΔ_sum (r + 2) k
      rw [hσ_eq] at h4
      have hhalf : (opNormMat Q * σ k) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ (r + 1) :=
        pow_le_pow_left₀ (mul_nonneg (opNormMat_nonneg Q) (tailSigma_pos ht k).le) (hk' k hk) _
      have hσ0 := (tailSigma_pos ht k).le
      have hit0 := (iterTailSum_nonneg_and_le hΔ0 hΔ_sum (r + 2)).1 k
      have h0_le : 0 ≤ 2 * ((opNormMat Q) ^ (r + 1) * ‖vBar‖) := by
        positivity [opNormMat_nonneg Q]
      calc |⟪a, ζ k⟫_ℝ| ≤ ‖a‖ * (2 * ‖uSeq (r + 1)‖ * iterTailSum Δ (r + 2) k) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg a))
        _ ≤ ‖a‖ * (2 * ((opNormMat Q) ^ (r + 1) * ‖vBar‖) * (σ k) ^ (r + 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two)
              h4 hit0 h0_le) (norm_nonneg a)
        _ = 2 * ‖a‖ * ‖vBar‖ * (σ k * (opNormMat Q * σ k) ^ (r + 1)) := by ring
        _ ≤ 2 * ‖a‖ * ‖vBar‖ * (σ k * (1 / 2 : ℝ) ^ (r + 1)) := by gcongr
        _ = (1 / 2 : ℝ) ^ r * (‖a‖ * ‖vBar‖ * σ k) := by rw [pow_succ']; ring
    have hlim0 : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r * (‖a‖ * ‖vBar‖ * σ k)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (‖a‖ * ‖vBar‖ * σ k)
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim0 (Eventually.of_forall hbd_r))
      (abs_nonneg _))
  · push Not at hall_zero
    let r₀ := Nat.find hall_zero
    have hr₀_lt : ∀ j < r₀, ⟪a, uSeq (j + 1)⟫_ℝ = 0 := fun j hj ↦
      not_ne_iff.mp (Nat.find_min hall_zero hj)
    have hα_pos : 0 < |⟪a, uSeq (r₀ + 1)⟫_ℝ| := abs_pos.mpr (Nat.find_spec hall_zero)
    have hσa : Tendsto (fun k ↦ 2 * ‖a‖ * ‖uSeq (r₀ + 2)‖ * σ k) atTop (𝓝 0) := by
      simpa using hσ_lim.const_mul (2 * ‖a‖ * ‖uSeq (r₀ + 2)‖)
    obtain ⟨k_a, hk_a⟩ := Filter.eventually_atTop.mp ((hσa.eventually (Iio_mem_nhds hα_pos)).and
      (Filter.eventually_atTop.mpr ⟨k', fun k hk ↦ hk' k hk⟩))
    refine ⟨k_a, Or.inr fun k hk ↦ ?_⟩
    have hω_inner : ⟪a, ω (r₀ + 1) k⟫_ℝ =
        ⟪a, ζ k⟫_ℝ + iterTailSum Δ (r₀ + 2) k * ⟪a, uSeq (r₀ + 1)⟫_ℝ := by
      dsimp [ω]
      rw [inner_add_right, inner_sum, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
        rw [inner_smul_right, hr₀_lt j (Finset.mem_range.mp hj), mul_zero], zero_add,
        inner_smul_right]
    have hω_bd : |⟪a, ω (r₀ + 1) k⟫_ℝ| ≤
        2 * ‖a‖ * ‖uSeq (r₀ + 2)‖ * σ k * iterTailSum Δ (r₀ + 2) k := by
      have h2 := (halign (r₀ + 1)).2 k (hk_a k hk).2
      have h3 := iterTailSum_succ_le_mul hΔ0 hΔ_sum (r₀ + 2) k
      have hσ_eq : iterTailSum Δ 1 k = σ k := by dsimp [σ]; rw [iterTailSum_one, tailSigma_def]
      rw [hσ_eq, show r₀ + 2 + 1 = r₀ + 3 by omega] at h3
      calc |⟪a, ω (r₀ + 1) k⟫_ℝ| ≤ ‖a‖ * ‖ω (r₀ + 1) k‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖a‖ * (2 * ‖uSeq (r₀ + 2)‖ * iterTailSum Δ (r₀ + 3) k) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg a)
        _ ≤ ‖a‖ * (2 * ‖uSeq (r₀ + 2)‖ * (σ k * iterTailSum Δ (r₀ + 2) k)) := by gcongr
        _ = 2 * ‖a‖ * ‖uSeq (r₀ + 2)‖ * σ k * iterTailSum Δ (r₀ + 2) k := by ring
    have hit_pos := iterTailSum_pos hΔ_pos hΔ_sum (r₀ + 2) k
    have htri : iterTailSum Δ (r₀ + 2) k * |⟪a, uSeq (r₀ + 1)⟫_ℝ| ≤
        |⟪a, ζ k⟫_ℝ| + |⟪a, ω (r₀ + 1) k⟫_ℝ| := by
      rw [← abs_of_pos hit_pos, ← abs_mul,
        show iterTailSum Δ (r₀ + 2) k * ⟪a, uSeq (r₀ + 1)⟫_ℝ = ⟪a, ω (r₀ + 1) k⟫_ℝ - ⟪a, ζ k⟫_ℝ
          by linarith]
      exact (abs_sub _ _).trans (by rw [add_comm])
    exact abs_pos.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr (hk_a k hk).1) hit_pos) (by linarith))

/-- Nonexistence of blocked tails: for any matrix `Q`, minimal
selection descent with exact step tolerance has no blocked tails. -/
theorem thm_no_blocked_tail
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : ¬ IsBlockedTail Q A b c xSeq := by
  intro ht
  let p₀ : ℕ → Fin m → ℝ := fun k ↦ nnlsSolLI Q A b c (xSeq k)
  let i₀ : ℕ → Fin m := fun k ↦
    (exists_isBlockingWall_of_isBlockedStep (ht.mem_qpPolyhedron k) (ht.isBlockedStep k)).choose
  have hi₀_wall : ∀ k : ℕ, IsBlockingWall Q A b c (xSeq k) (i₀ k) := fun k ↦
    (exists_isBlockingWall_of_isBlockedStep (ht.mem_qpPolyhedron k)
      (ht.isBlockedStep k)).choose_spec
  obtain ⟨K_rec, hJ_rec, hi_rec⟩ := exists_recurring_shift p₀ i₀
  let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xSeq (K_rec + k)
  let p' : ℕ → Fin m → ℝ := fun k ↦ p₀ (K_rec + k)
  let i' : ℕ → Fin m := fun k ↦ i₀ (K_rec + k)
  have ht' := ht.shift K_rec
  have hp' : ∀ k : ℕ, IsLINNLSSolution Q A b c (x' k) (p' k) := fun k ↦
    isLINNLSSolution_nnlsSolLI (ht'.mem_qpPolyhedron k)
  have hi'_wall : ∀ k : ℕ, IsBlockingWall Q A b c (x' k) (i' k) := fun k ↦ hi₀_wall (K_rec + k)
  obtain ⟨xBar, _, hxBar⟩ := exists_tendsto_of_isBlockedTail ht'
  obtain ⟨vBar, _, hvBar, _, _⟩ := prop_limit_velocity ht' hxBar hp' hJ_rec
  set iStar := i' 0
  have hiStar_freq : ∃ᶠ k in atTop, IsBlockingWall Q A b c (x' k) iStar :=
    (isRecurring_iff.mp hi_rec 0).mono fun k hk ↦ by
      change i' k = iStar at hk; exact hk ▸ hi'_wall k
  have hwall := (lem_recurring_walls ht' hxBar hvBar hiStar_freq).2
  obtain ⟨k_a, hcases⟩ := (lem_discrete_tail ht' hxBar hvBar hp' hJ_rec).2 (rowVec A iStar)
  obtain ⟨k, hk_ge, hk_wall⟩ := (Filter.frequently_atTop.mp hiStar_freq) k_a
  have hwall_k := (hwall k).2.2 hk_wall
  rcases hcases with hzero | hne
  · have hk0 := hzero k hk_ge; rw [inner_rowVec_left] at hk0; linarith [hwall_k.1]
  · have hk1 := hne (k + 1) (hk_ge.trans (Nat.le_succ k)); rw [inner_rowVec_left] at hk1
    exact hk1 hwall_k.2

/-- No tail of `msdIter Q A b c x₀` is a blocked tail for any matrix `Q`. -/
theorem not_isBlockedTail_msdIter (x₀ : EuclideanSpace ℝ (Fin n)) (K₀ : ℕ) :
    ¬ IsBlockedTail Q A b c (fun k ↦ msdIter Q A b c x₀ (K₀ + k)) :=
  thm_no_blocked_tail (fun k ↦ msdIter Q A b c x₀ (K₀ + k))

end ExactReductionAndExclusion

end Papers.arxiv_2610_30300
