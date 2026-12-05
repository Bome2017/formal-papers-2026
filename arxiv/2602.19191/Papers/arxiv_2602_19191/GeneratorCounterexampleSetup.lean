module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "An attractive analytic
   solution of the Maxwell's equation", arXiv:2602.19191, https://arxiv.org/abs/2602.19191.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2602_19191.GeneratorCurrent

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Setup for the Counterexample to Literal Theorem `\ref{theorem-main-3}`

Constructs the `2π`-periodic separable $C^1$ current generator `counterJg` (`genGPer` / `genG0`)
and its absolutely summable Fourier coefficients `counterA` (`cCoeff`) used in
`GeneratorCounterexample.lean` to refute literal Theorem `\ref{theorem-main-3}`
(`MAXWELL_CloseFormSolution_vacuum.tex:568--587`, `arXiv:2602.19191v2`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2602.19191».counterJg`, `contDiff_counterJg`, `counterJg_periodic`: $C^1$
  periodic generator current built from disjointly supported dyadic bumps.
* `Papers.«arxiv-2602.19191».counterA`, `summable_norm_counterA`, `fourier_counterA_eq`:
  absolutely summable Fourier expansion representing `counterJg`.
-/

public section

namespace Papers.arxiv_2602_19191

open Electromagnetism MeasureTheory
open scoped ContDiff Topology

/-! ### Section 1: Separable Periodic $C^1$ Current Generator `Jg` -/

/-- Periodic box dimensions $(2\pi, 2\pi, 2\pi) \in \mathbb{R}^3$ for the counterexample. -/
@[expose] noncomputable def bPer : Vec3R := ![2 * Real.pi, 2 * Real.pi, 2 * Real.pi]
lemma hbPer : ∀ i, 0 < bPer i := fun i ↦ by fin_cases i <;> exact Real.two_pi_pos
lemma latticeWaveVec_bPer (m : Fin 3 → ℤ) (i : Fin 3) :
    latticeWaveVec bPer m i = (m i : ℝ) := by
  have hbi : bPer i = 2 * Real.pi := by fin_cases i <;> rfl
  rw [latticeWaveVec_apply, hbi]; field_simp [Real.two_pi_pos.ne']

private noncomputable def bumpX : ContDiffBump (7 / 2 : ℝ) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
private noncomputable def bumpY : ContDiffBump (3 / 4 : ℝ) :=
    ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
private lemma bumpX_contDiff : ContDiff ℝ ∞ (bumpX : ℝ → ℝ) := bumpX.contDiff (n := ⊤)
private lemma bumpY_contDiff : ContDiff ℝ ∞ (bumpY : ℝ → ℝ) := bumpY.contDiff (n := ⊤)

private lemma mem_Ioo_of_bumpX_ne_zero {t : ℝ} (ht : bumpX t ≠ 0) : t ∈ Set.Ioo 3 4 := by
  have hm := bumpX.support_eq ▸ Function.mem_support.mpr ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm; dsimp [bumpX] at hm; exact ⟨by linarith,
    by linarith⟩
private lemma bumpX_eq_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (13 / 4) (15 / 4)) :
    bumpX t = 1 :=
  bumpX.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [bumpX]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
private lemma mem_Ioo_of_bumpY_ne_zero {t : ℝ} (ht : bumpY t ≠ 0) : t ∈ Set.Ioo (1 / 2) 1 := by
  have hm := bumpY.support_eq ▸ Function.mem_support.mpr ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm; dsimp [bumpY] at hm; exact ⟨by linarith,
    by linarith⟩
private lemma bumpY_eq_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (5 / 8) (7 / 8)) :
    bumpY t = 1 :=
  bumpY.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [bumpY]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- Dyadic scale factor $\rho_k = 16^{-(k+1)}$. -/
@[expose] noncomputable def dyadRho (k : ℕ) : ℝ := (16 : ℝ)⁻¹ ^ (k + 1)
lemma dyadRho_pos (k : ℕ) : 0 < dyadRho k := by dsimp [dyadRho]; positivity
lemma dyadRho_le_one_sixteenth (k : ℕ) : dyadRho k ≤ (16 : ℝ)⁻¹ :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k + 1)).trans_eq (pow_one _)
lemma dyadRho_succ (k : ℕ) : dyadRho (k + 1) = (16 : ℝ)⁻¹ * dyadRho k := pow_succ' _ _
lemma dyadRho_strictAnti : StrictAnti dyadRho :=
  strictAnti_nat_of_succ_lt fun k ↦ by rw [dyadRho_succ]; linarith [dyadRho_pos k]
private lemma dyadRho_eq_nat_inv (k : ℕ) : dyadRho k = ((16 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
  simp [dyadRho, inv_pow]
lemma summable_dyadRho : Summable dyadRho := by
  convert (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
    Summable fun k : ℕ ↦ ((16 : ℝ)⁻¹) ^ k).mul_left (16 : ℝ)⁻¹ using 1
  ext k; simp [dyadRho, pow_succ']
lemma tendsto_dyadRho : Filter.Tendsto dyadRho Filter.atTop (𝓝 0) :=
  summable_dyadRho.tendsto_atTop_zero

/-- Separable rescaled bump block $B_k(x, y) = \rho_k \beta_1(x/\rho_k)\beta_2(y/\rho_k)$. -/
noncomputable def blockB (k : ℕ) (x y : ℝ) : ℝ :=
  dyadRho k * bumpX (x / dyadRho k) * bumpY (y / dyadRho k)
lemma blockB_nonneg (k : ℕ) (x y : ℝ) : 0 ≤ blockB k x y :=
  mul_nonneg (mul_nonneg (dyadRho_pos k).le bumpX.nonneg) bumpY.nonneg
lemma blockB_le_dyadRho (k : ℕ) (x y : ℝ) : blockB k x y ≤ dyadRho k := by
  have hx : bumpX (x / dyadRho k) * bumpY (y / dyadRho k) ≤ 1 :=
    (mul_le_mul bumpX.le_one bumpY.le_one bumpY.nonneg zero_le_one).trans_eq (one_mul 1)
  rw [blockB, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx (dyadRho_pos k).le).trans_eq (mul_one _)
lemma mem_Ioo_of_blockB_ne_zero {k : ℕ} {x y : ℝ} (h : blockB k x y ≠ 0) :
    3 * dyadRho k < x ∧ x < 4 * dyadRho k ∧ (1 / 2) * dyadRho k < y ∧ y < dyadRho k := by
  have hρ := dyadRho_pos k
  have hx := mem_Ioo_of_bumpX_ne_zero (fun hz ↦ h (by dsimp [blockB]; rw [hz, mul_zero, zero_mul]))
  have hy := mem_Ioo_of_bumpY_ne_zero (fun hz ↦ h (by dsimp [blockB]; rw [hz, mul_zero]))
  rw [Set.mem_Ioo, lt_div_iff₀ hρ, div_lt_iff₀ hρ] at hx hy
  exact ⟨hx.1, hx.2, hy.1, by linarith [hy.2]⟩

/-- Supporting rectangle $[3\rho_k, 4\rho_k] \times [\rho_k/2, \rho_k]$ of `blockB k`. -/
noncomputable def blockBox (k : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (3 * dyadRho k) (4 * dyadRho k) ×ˢ Set.Icc ((1 / 2) * dyadRho k) (dyadRho k)
lemma isClosed_blockBox (k : ℕ) : IsClosed (blockBox k) := isClosed_Icc.prod isClosed_Icc
lemma blockBox_disjoint {j k : ℕ} (hjk : j ≠ k) : Disjoint (blockBox j) (blockBox k) := by
  rw [Set.disjoint_left]; intro p hpj hpk
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hlt
  · have := dyadRho_strictAnti.antitone (Nat.succ_le_of_lt hlt); have := dyadRho_succ j
    linarith [hpj.1.1, hpk.1.2, dyadRho_pos j]
  · have := dyadRho_strictAnti.antitone (Nat.succ_le_of_lt hlt); have := dyadRho_succ k
    linarith [hpk.1.1, hpj.1.2, dyadRho_pos k]
lemma mem_blockBox_of_blockB_ne_zero {k : ℕ} {x y : ℝ} (h : blockB k x y ≠ 0) :
    (x, y) ∈ blockBox k :=
  let hm := mem_Ioo_of_blockB_ne_zero h; ⟨⟨hm.1.le, hm.2.1.le⟩, ⟨hm.2.2.1.le, hm.2.2.2.le⟩⟩

private noncomputable def bumpBase2D (p : ℝ × ℝ) : ℝ := bumpX p.1 * bumpY p.2
private lemma contDiff_bumpBase2D : ContDiff ℝ ∞ bumpBase2D :=
  (bumpX_contDiff.comp contDiff_fst).mul (bumpY_contDiff.comp contDiff_snd)
private lemma exists_bound_fderiv_bumpBase2D :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, ‖fderiv ℝ bumpBase2D p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 5).exists_bound_of_continuousOn
    (contDiff_bumpBase2D.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun p ↦ ?_⟩
  by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) 5; · exact (hC p hp).trans (le_max_left C 0)
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hp
    have hzero : bumpBase2D =ᶠ[𝓝 p] 0 := by
      refine Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hp) fun q hq ↦ ?_
      rw [Set.mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hq
      rcases hq with hq1 | hq2
      · have hx : bumpX q.1 = 0 := by
          by_contra hne; have hm := mem_Ioo_of_bumpX_ne_zero hne
          rw [abs_of_pos (by linarith [hm.1])] at hq1; linarith [hm.2]
        simp [bumpBase2D, hx]
      · have hy : bumpY q.2 = 0 := by
          by_contra hne; have hm := mem_Ioo_of_bumpY_ne_zero hne
          rw [abs_of_pos (by linarith [hm.1])] at hq2; linarith [hm.2]
        simp [bumpBase2D, hy]
    simp [hzero.fderiv_eq, le_max_right C 0]

private lemma uncurry_blockB_eq (k : ℕ) :
    Function.uncurry (blockB k) = fun p : ℝ × ℝ ↦ dyadRho k * bumpBase2D ((dyadRho k)⁻¹ • p) :=
  funext fun p ↦ by simp [Function.uncurry, blockB, bumpBase2D, div_eq_inv_mul, mul_assoc]
lemma contDiff_blockB (k : ℕ) : ContDiff ℝ ∞ (Function.uncurry (blockB k)) := by
  rw [uncurry_blockB_eq]
  exact contDiff_const.mul (contDiff_bumpBase2D.comp
    ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ ↦ (dyadRho k)⁻¹).smul contDiff_id))
private lemma fderiv_blockB_eq (k : ℕ) (p : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry (blockB k)) p = fderiv ℝ bumpBase2D ((dyadRho k)⁻¹ • p) := by
  rw [uncurry_blockB_eq]
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (dyadRho k)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hd2 := (contDiff_bumpBase2D.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := (dyadRho k)⁻¹ • p)
  have hdc : HasFDerivAt (fun q : ℝ × ℝ ↦ dyadRho k * bumpBase2D ((dyadRho k)⁻¹ • q))
      ((dyadRho k) • ((fderiv ℝ bumpBase2D ((dyadRho k)⁻¹ • p)).comp S)) p :=
    (hd2.comp p S.hasFDerivAt).const_mul (dyadRho k)
  rw [hdc.fderiv]; apply ContinuousLinearMap.ext; intro v
  simp only [S, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, map_smul]
  rw [← mul_assoc, mul_inv_cancel₀ (dyadRho_pos k).ne', one_mul]

/-- Planar generator profile $G_0(x, y) = \sum_{k=0}^\infty (k+1)^{-1} B_k(x, y)$. -/
noncomputable def genG0 (x y : ℝ) : ℝ := ∑' k : ℕ, ((k + 1 : ℝ)⁻¹) * blockB k x y
lemma summable_genG0 (x y : ℝ) : Summable fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) * blockB k x y :=
  summable_dyadRho.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (blockB_nonneg k x y))
    fun k ↦ (mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) (blockB_le_dyadRho k x y)
      (blockB_nonneg k x y) zero_le_one).trans_eq (one_mul _)
lemma genG0_eq_of_mem_blockBox {k : ℕ} {x y : ℝ} (h : (x, y) ∈ blockBox k) :
    genG0 x y = ((k + 1 : ℝ)⁻¹) * blockB k x y := by
  rw [genG0, tsum_eq_single k]; intro j hj
  by_cases hjb : blockB j x y = 0; · simp [hjb]
  · exact absurd h
      (Set.disjoint_left.mp (blockBox_disjoint hj) (mem_blockBox_of_blockB_ne_zero hjb))
lemma genG0_eq_zero_of_forall_not_mem {x y : ℝ} (h : ∀ k : ℕ, (x, y) ∉ blockBox k) :
    genG0 x y = 0 := by
  have hz : ∀ k : ℕ, ((k + 1 : ℝ)⁻¹) * blockB k x y = 0 := fun k ↦ by
    have hb : blockB k x y = 0 := by by_contra hne; exact h k (mem_blockBox_of_blockB_ne_zero hne)
    simp [hb]
  rw [genG0]; simp_rw [hz]; exact tsum_zero
lemma mem_Ioo_of_genG0_ne_zero {x y : ℝ} (h : genG0 x y ≠ 0) :
    0 < x ∧ x < 1 / 4 ∧ 0 < y ∧ y < 1 / 16 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k + 1 : ℝ)⁻¹) * blockB k x y ≠ 0 := by
    by_contra hall; push Not at hall; exact h (by simp [genG0, hall])
  have hm := mem_Ioo_of_blockB_ne_zero (fun hz ↦ hk (by rw [hz, mul_zero]))
  have := dyadRho_pos k; have := dyadRho_le_one_sixteenth k
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
private lemma lt_of_norm_lt_mem_blockBox {K k : ℕ} {q : ℝ × ℝ}
    (hq : ‖q‖ < 3 * dyadRho K) (hqk : q ∈ blockBox k) : K < k := by
  have h1 : |q.1| ≤ ‖q‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  rw [abs_of_nonneg (by linarith [hqk.1.1, dyadRho_pos k])] at h1
  by_contra hle; have := dyadRho_strictAnti.antitone (Nat.le_of_not_lt hle); linarith [hqk.1.1]

private lemma genG0_eventuallyEq_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) :
    (∃ k : ℕ, p ∈ blockBox k ∧
        Function.uncurry genG0 =ᶠ[𝓝 p] fun q : ℝ × ℝ ↦ ((k + 1 : ℝ)⁻¹) * blockB k q.1 q.2) ∨
      Function.uncurry genG0 =ᶠ[𝓝 p] 0 := by
  have hr : 0 < ‖p‖ / 2 := half_pos (norm_pos_iff.mpr hp)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp tendsto_dyadRho) (‖p‖ / 8) (by positivity)
  have hlarge : ∀ k ≥ K, ∀ q ∈ Metric.ball p (‖p‖ / 2), q ∉ blockBox k := fun k hk q hq hbox ↦ by
    have hq_norm : ‖p‖ / 2 < ‖q‖ := by
      have := norm_sub_norm_le p q; rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hq; linarith
    have hq_le : ‖q‖ ≤ 4 * dyadRho k := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]; have := dyadRho_pos k
      exact ⟨by rw [abs_of_nonneg (by linarith [hbox.1.1])]; exact hbox.1.2,
        by rw [abs_of_nonneg (by linarith [hbox.2.1])]; linarith [hbox.2.2]⟩
    have hK_lt := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (dyadRho_pos k)] at hK_lt; linarith
  by_cases hex : ∃ k ∈ Finset.range K, p ∈ blockBox k
  · obtain ⟨k, _, hpk⟩ := hex; refine Or.inl ⟨k, hpk, ?_⟩
    have hopen := (Metric.isOpen_ball (x := p) (ε := ‖p‖ / 2)).inter
      (isOpen_biInter_finset fun j (_ : j ∈ (Finset.range K).erase k) ↦
        (isClosed_blockBox j).isOpen_compl)
    refine Filter.eventually_of_mem (hopen.mem_nhds ⟨Metric.mem_ball_self hr,
      Set.mem_iInter₂.mpr fun j hj ↦
        Set.disjoint_right.mp (blockBox_disjoint (Finset.mem_erase.mp hj).1) hpk⟩) fun q hq ↦ ?_
    change genG0 q.1 q.2 = ((k + 1 : ℝ)⁻¹) * blockB k q.1 q.2
    rw [genG0, tsum_eq_single k]; intro j hj
    have hnot : q ∉ blockBox j := by
      by_cases hjK : j < K
      · exact Set.mem_iInter₂.mp hq.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_range.mpr hjK⟩)
      · exact hlarge j (Nat.le_of_not_lt hjK) q hq.1
    by_cases hjb : blockB j q.1 q.2 = 0; · simp [hjb]
    · exact absurd (mem_blockBox_of_blockB_ne_zero hjb) hnot
  · push Not at hex; refine Or.inr ?_
    have hopen := (Metric.isOpen_ball (x := p) (ε := ‖p‖ / 2)).inter
      (isOpen_biInter_finset fun j (_ : j ∈ Finset.range K) ↦ (isClosed_blockBox j).isOpen_compl)
    refine Filter.eventually_of_mem (hopen.mem_nhds ⟨Metric.mem_ball_self hr,
      Set.mem_iInter₂.mpr fun j hj ↦ hex j hj⟩) fun q hq ↦ ?_
    change genG0 q.1 q.2 = 0; refine genG0_eq_zero_of_forall_not_mem fun j ↦ ?_
    by_cases hjK : j < K
    · exact Set.mem_iInter₂.mp hq.2 j (Finset.mem_range.mpr hjK)
    · exact hlarge j (Nat.le_of_not_lt hjK) q hq.1

private lemma hasFDerivAt_genG0_zero :
    HasFDerivAt (Function.uncurry genG0) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0 : ℝ × ℝ) := by
  have hg0 : Function.uncurry genG0 0 = 0 := by
    change genG0 0 0 = 0
    exact genG0_eq_zero_of_forall_not_mem fun k hk ↦ by linarith [hk.1.1, dyadRho_pos k]
  rw [hasFDerivAt_iff_tendsto, hg0, Metric.tendsto_nhds_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε; rw [one_div] at hK
  refine ⟨3 * dyadRho K, mul_pos (by norm_num) (dyadRho_pos K), fun q hq ↦ ?_⟩
  rw [dist_zero_right] at hq; simp only [zero_apply, sub_zero, Real.norm_eq_abs]
  by_cases hq0 : q = 0; · subst hq0; simp [hε]
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    by_cases hgz : Function.uncurry genG0 q = 0; · simp [hgz, hε]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k + 1 : ℝ)⁻¹) * blockB k q.1 q.2 ≠ 0 := by
        by_contra hall; push Not at hall; exact hgz (by simp [Function.uncurry, genG0, hall])
      have hbox := mem_blockBox_of_blockB_ne_zero (fun hz ↦ hk (by rw [hz, mul_zero]))
      have hk_gt := lt_of_norm_lt_mem_blockBox hq hbox
      dsimp only [Function.uncurry]
      rw [genG0_eq_of_mem_blockBox hbox, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_norm,
        abs_abs, abs_of_nonneg (mul_nonneg (by positivity) (blockB_nonneg k q.1 q.2))]
      have h1 : |q.1| ≤ ‖q‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      rw [abs_of_nonneg (by linarith [hbox.1.1, dyadRho_pos k])] at h1
      have hk_inv : ((k + 1 : ℝ)⁻¹) ≤ ((K + 1 : ℝ)⁻¹) := by gcongr
      calc ‖q‖⁻¹ * (((k + 1 : ℝ)⁻¹) * blockB k q.1 q.2)
          ≤ ‖q‖⁻¹ * (((K + 1 : ℝ)⁻¹) * dyadRho k) := mul_le_mul_of_nonneg_left
            (mul_le_mul hk_inv (blockB_le_dyadRho k q.1 q.2) (blockB_nonneg k q.1 q.2)
              (by positivity)) (by positivity)
        _ ≤ ‖q‖⁻¹ * (((K + 1 : ℝ)⁻¹) * (‖q‖ / 3)) := by gcongr; linarith [hbox.1.1]
        _ = ((K + 1 : ℝ)⁻¹) / 3 := by field_simp [hq_pos.ne']
        _ < ε := by linarith

lemma contDiff_genG0 : ContDiff ℝ 1 (Function.uncurry genG0) := by
  obtain ⟨C_B, _, hCB⟩ := exists_bound_fderiv_bumpBase2D
  have hdiff : Differentiable ℝ (Function.uncurry genG0) := fun p ↦ by
    by_cases hp : p = 0; · exact hp ▸ hasFDerivAt_genG0_zero.differentiableAt
    · rcases genG0_eventuallyEq_of_ne_zero hp with ⟨k, _, hev⟩ | hev
      · exact (((contDiff_const.mul (contDiff_blockB k)).contDiffAt).differentiableAt
          (by simp)).congr_of_eventuallyEq hev
      · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
  rw [contDiff_one_iff_fderiv]; refine ⟨hdiff, continuous_iff_continuousAt.mpr fun p ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp; rw [ContinuousAt, hasFDerivAt_genG0_zero.fderiv, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hε (by linarith : 0 < C_B + 1))
    have hK' : ((K + 1 : ℝ)⁻¹) * C_B < ε := by
      rw [one_div, lt_div_iff₀ (by linarith)] at hK
      have hle : C_B ≤ C_B + 1 := by linarith
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt (by linarith)
    refine Filter.eventually_of_mem
      (Metric.ball_mem_nhds (0 : ℝ × ℝ) (mul_pos (by norm_num : (0 : ℝ) < 3) (dyadRho_pos K)))
      fun q hq ↦ ?_
    rw [dist_zero_right]
    by_cases hq0 : q = 0; · subst hq0; simp [hasFDerivAt_genG0_zero.fderiv, hε]
    · rcases genG0_eventuallyEq_of_ne_zero hq0 with ⟨k, hqk, hev⟩ | hev
      · have hsmul : fderiv ℝ (Function.uncurry genG0) q =
            ((k + 1 : ℝ)⁻¹) • fderiv ℝ (Function.uncurry (blockB k)) q := by
          rw [hev.fderiv_eq]
          change fderiv ℝ (fun u : ℝ × ℝ ↦ ((k + 1 : ℝ)⁻¹) * Function.uncurry (blockB k) u) q = _
          rw [fderiv_const_mul ((contDiff_blockB k).differentiable (by simp)).differentiableAt]
        rw [Metric.mem_ball, dist_zero_right] at hq
        have hk_gt := lt_of_norm_lt_mem_blockBox hq hqk
        rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), fderiv_blockB_eq]
        have hk_inv : ((k + 1 : ℝ)⁻¹) ≤ ((K + 1 : ℝ)⁻¹) := by gcongr
        exact (mul_le_mul hk_inv (hCB _) (norm_nonneg _) (by positivity)).trans_lt hK'
      · have h0 : fderiv ℝ (0 : ℝ × ℝ → ℝ) q = 0 := by simp
        rw [hev.fderiv_eq, h0, norm_zero]; exact hε
  · rcases genG0_eventuallyEq_of_ne_zero hp with ⟨k, _, hev⟩ | hev
    · exact ((contDiff_const.mul (contDiff_blockB k)).continuous_fderiv
        (by simp)).continuousAt.congr_of_eventuallyEq
        (hev.eventuallyEq_nhds.mono fun _ hq ↦ hq.fderiv_eq)
    · exact (continuousAt_const :
        ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : (ℝ × ℝ) →L[ℝ] ℝ)) p).congr_of_eventuallyEq
        (hev.eventuallyEq_nhds.mono fun _ hq ↦ by simp [hq.fderiv_eq])

private lemma translate_unique_Ioo {x₀ x₁ x₂ : ℝ} {p₁ p₂ : ℤ}
    (hx₁ : |x₁ - x₀| < 1) (hx₂ : |x₂ - x₀| < 1)
    (h1 : 0 < x₁ - 2 * Real.pi * p₁ ∧ x₁ - 2 * Real.pi * p₁ < 1)
    (h2 : 0 < x₂ - 2 * Real.pi * p₂ ∧ x₂ - 2 * Real.pi * p₂ < 1) : p₁ = p₂ := by
  have hpi := Real.pi_gt_three
  have hdiff : |(2 * Real.pi) * ((p₁ : ℝ) - p₂)| < 2 * Real.pi := by
    rw [show (2 * Real.pi) * ((p₁ : ℝ) - p₂) =
        ((x₁ - x₀) - (x₂ - x₀)) - ((x₁ - 2 * Real.pi * p₁) - (x₂ - 2 * Real.pi * p₂)) by ring]
    have h12 : |(x₁ - 2 * Real.pi * p₁) - (x₂ - 2 * Real.pi * p₂)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (abs_sub _ _).trans_lt (by linarith [(abs_sub _ _).trans_lt (by linarith :
      |x₁ - x₀| + |x₂ - x₀| < 2)])
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at hdiff
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by
    exact_mod_cast (by simpa only [Int.cast_abs, Int.cast_sub] using
      (mul_lt_iff_lt_one_right Real.two_pi_pos).mp hdiff : ((|p₁ - p₂| : ℤ) : ℝ) < 1)))

private lemma translate_zero_Icc {x : ℝ} {p : ℤ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi)
    (h : 0 < x - 2 * Real.pi * p ∧ x - 2 * Real.pi * p < 1) : p = 0 := by
  have hpi := Real.pi_gt_three
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast
    (abs_lt.mpr ⟨by nlinarith [hx.1, h.2], by nlinarith [hx.2, h.1]⟩ : |(p : ℝ)| < 1))

/-- $2\pi$-periodic extension $G_{\mathrm{per}}(x, y)$ of `genG0`. -/
noncomputable def genGPer (x y : ℝ) : ℝ :=
  ∑' p : ℤ, ∑' q : ℤ, genG0 (x - 2 * Real.pi * p) (y - 2 * Real.pi * q)

lemma genGPer_eq_genG0_of_mem_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : y ∈ Set.Icc (-Real.pi) Real.pi) :
    genGPer x y = genG0 x y := by
  rw [genGPer, tsum_eq_single (0 : ℤ)]
  · simp only [Int.cast_zero, mul_zero, sub_zero]; rw [tsum_eq_single (0 : ℤ)]; · simp
    · intro q hq; by_contra hne; have hm := mem_Ioo_of_genG0_ne_zero hne
      exact hq (translate_zero_Icc hy ⟨hm.2.2.1, by linarith [hm.2.2.2]⟩)
  · intro p hp
    have hz : ∀ q : ℤ, genG0 (x - 2 * Real.pi * p) (y - 2 * Real.pi * q) = 0 := fun q ↦ by
      by_contra hne; have hm := mem_Ioo_of_genG0_ne_zero hne
      exact hp (translate_zero_Icc hx ⟨hm.1, by linarith [hm.2.1]⟩)
    simp_rw [hz]; exact tsum_zero

private lemma genGPer_eq_of_translate {x₀ y₀ x y : ℝ} {p₀ q₀ : ℤ}
    (hx : |x - x₀| < 1) (hy : |y - y₀| < 1)
    {zx zy : ℝ} (hzx : |zx - x₀| < 1) (hzy : |zy - y₀| < 1)
    (hz : genG0 (zx - 2 * Real.pi * p₀) (zy - 2 * Real.pi * q₀) ≠ 0) :
    genGPer x y = genG0 (x - 2 * Real.pi * p₀) (y - 2 * Real.pi * q₀) := by
  have hzm := mem_Ioo_of_genG0_ne_zero hz
  rw [genGPer, tsum_eq_single p₀]
  · rw [tsum_eq_single q₀]; intro q hq; by_contra hne
    have hum := mem_Ioo_of_genG0_ne_zero hne
    exact hq (translate_unique_Ioo hy hzy
      ⟨hum.2.2.1, by linarith [hum.2.2.2]⟩ ⟨hzm.2.2.1, by linarith [hzm.2.2.2]⟩)
  · intro p hp
    have hzq : ∀ q : ℤ, genG0 (x - 2 * Real.pi * p) (y - 2 * Real.pi * q) = 0 := fun q ↦ by
      by_contra hne; have hum := mem_Ioo_of_genG0_ne_zero hne
      exact hp (translate_unique_Ioo hx hzx ⟨hum.1, by linarith [hum.2.1]⟩
        ⟨hzm.1, by linarith [hzm.2.1]⟩)
    simp_rw [hzq]; exact tsum_zero

private lemma genGPer_periodic_x (x y : ℝ) : genGPer (x + 2 * Real.pi) y = genGPer x y := by
  dsimp [genGPer]
  rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq
    (fun p : ℤ ↦ ∑' q : ℤ, genG0 (x - 2 * Real.pi * p) (y - 2 * Real.pi * q))]
  refine tsum_congr fun p ↦ tsum_congr fun q ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]; ring_nf

private lemma genGPer_periodic_y (x y : ℝ) : genGPer x (y + 2 * Real.pi) = genGPer x y := by
  refine tsum_congr fun p ↦ ?_
  rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq
    (fun q : ℤ ↦ genG0 (x - 2 * Real.pi * p) (y - 2 * Real.pi * q))]
  refine tsum_congr fun q ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]; ring_nf

lemma contDiff_genGPer : ContDiff ℝ 1 (Function.uncurry genGPer) := by
  rw [contDiff_iff_contDiffAt]; intro w
  let U : Set (ℝ × ℝ) := Set.Ioo (w.1 - 1) (w.1 + 1) ×ˢ Set.Ioo (w.2 - 1) (w.2 + 1)
  have hwU : w ∈ U := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  by_cases hex : ∃ p₀ q₀ : ℤ, ∃ z ∈ U,
      genG0 (z.1 - 2 * Real.pi * p₀) (z.2 - 2 * Real.pi * q₀) ≠ 0
  · obtain ⟨p₀, q₀, z, hzU, hz_ne⟩ := hex
    have hev : Function.uncurry genGPer =ᶠ[𝓝 w] fun u : ℝ × ℝ ↦
        Function.uncurry genG0 (u.1 - 2 * Real.pi * p₀, u.2 - 2 * Real.pi * q₀) :=
      Filter.eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hwU) fun u hu ↦
        genGPer_eq_of_translate (x₀ := w.1) (y₀ := w.2)
          (abs_lt.mpr ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩)
          (abs_lt.mpr ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩)
          (abs_lt.mpr ⟨by linarith [hzU.1.1], by linarith [hzU.1.2]⟩)
          (abs_lt.mpr ⟨by linarith [hzU.2.1], by linarith [hzU.2.2]⟩) hz_ne
    exact (contDiff_genG0.comp
      ((contDiff_fst.sub contDiff_const).prodMk
        (contDiff_snd.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hev
  · push Not at hex
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hwU) fun u hu ↦ ?_)
    change genGPer u.1 u.2 = 0
    have hz : ∀ p : ℤ, (∑' q : ℤ, genG0 (u.1 - 2 * Real.pi * p) (u.2 - 2 * Real.pi * q)) = 0 :=
      fun p ↦ by simp_rw [fun q ↦ hex p q u hu]; exact tsum_zero
    rw [genGPer]; simp_rw [hz]; exact tsum_zero

/-- `2π`-periodic $C^1$ generator current $J^g(x) = (G_{\mathrm{per}}(x_0, x_1), 0, 0)^T$. -/
noncomputable def counterJg (x : Vec3R) : Vec3R := ![genGPer (x 0) (x 1), 0, 0]
lemma counterJg_periodic (i : Fin 3) (x : Vec3R) :
    counterJg (x + bPer i • stdBasisR i) = counterJg x := by
  ext j; fin_cases i <;> fin_cases j <;>
    simp [counterJg, bPer, stdBasisR_apply, genGPer_periodic_x, genGPer_periodic_y]
lemma contDiff_counterJg : ContDiff ℝ 1 counterJg := by
  rw [contDiff_pi]; intro i
  have hpair : ContDiff ℝ 1 (fun x : Vec3R ↦ (x 0, x 1)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
  fin_cases i <;> [exact contDiff_genGPer.comp hpair; exact contDiff_const; exact contDiff_const]

/-! ### Section 2: Fourier Coefficients of `counterJg` and $\ell^1$ Summability -/

private lemma neg_pi_lt_pi : -Real.pi < Real.pi := neg_lt_self Real.pi_pos
private lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp
private noncomputable def oneDimCoeff (β : ℝ → ℝ) (r : ℝ) (n : ℤ) : ℂ :=
  fourierCoeffOn neg_pi_lt_pi (fun t ↦ (β (t / r) : ℂ)) n
private lemma norm_fourier_coe (T : ℝ) (n : ℤ) (t : ℝ) : ‖fourier n (t : AddCircle T)‖ = 1 := by
  rw [fourier_coe_apply, show 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) / (T : ℂ) =
    Complex.I * ((2 * Real.pi * (n : ℝ) * t / T : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_real]

private lemma intervalIntegral_le_of_support_Ioo {g : ℝ → ℝ} (hg_cont : Continuous g)
    {K w : ℝ} (hgK : ∀ t, g t ≤ K) (hg_supp : ∀ t, g t ≠ 0 → t ∈ Set.Ioo 0 w)
    (hw0 : 0 ≤ w) (hw_pi : w ≤ Real.pi) : ∫ t in (-Real.pi)..Real.pi, g t ≤ K * w := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ hg_cont.intervalIntegrable a b
  have hleft : ∫ t in (-Real.pi)..0, g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ by
      rw [Set.uIcc_of_le (neg_nonpos.mpr Real.pi_pos.le)] at ht
      by_contra hne; exact absurd (hg_supp t hne).1 (not_lt.mpr ht.2)),
      intervalIntegral.integral_zero]
  have hright : ∫ t in w..Real.pi, g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ by
      rw [Set.uIcc_of_le hw_pi] at ht
      by_contra hne; exact absurd (hg_supp t hne).2 (not_lt.mpr ht.1)),
      intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) 0) (hint 0 Real.pi),
    hleft, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 w) (hint w Real.pi),
    hright, add_zero]
  exact (intervalIntegral.integral_mono_on hw0 (hint 0 w) intervalIntegrable_const fun t _ ↦
    hgK t).trans_eq (by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm])

private lemma fourierCoeffOn_norm_le_of_support {f : ℝ → ℂ} (hf_cont : Continuous f) {K w : ℝ}
    (hfK : ∀ t, ‖f t‖ ≤ K) (hf_supp : ∀ t, f t ≠ 0 → t ∈ Set.Ioo 0 w)
    (hw0 : 0 ≤ w) (hw_pi : w ≤ Real.pi) (n : ℤ) :
    ‖fourierCoeffOn neg_pi_lt_pi f n‖ ≤ (2 * Real.pi)⁻¹ * (K * w) := by
  rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_eq_abs, show Real.pi - (-Real.pi) =
    2 * Real.pi by ring, one_div, abs_inv, abs_of_pos Real.two_pi_pos]
  refine mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
    neg_pi_lt_pi.le).trans ?_) (by positivity)
  rw [intervalIntegral.integral_congr (g := fun t ↦ ‖f t‖)
    (fun t _ ↦ by rw [norm_smul, norm_fourier_coe, one_mul])]
  exact intervalIntegral_le_of_support_Ioo hf_cont.norm hfK
    (fun t ht ↦ hf_supp t (fun hz ↦ ht (by simp [hz]))) hw0 hw_pi

private lemma contDiff_deriv_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  rw [show deriv f = fun x ↦ fderiv ℝ f x (1 : ℝ) from funext fun _ ↦ rfl]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hf.fderiv_right (by simp))

private lemma deriv_support_Ioo {f : ℝ → ℝ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : ∀ t, f t ≠ 0 → t ∈ Set.Ioo 0 4) (t : ℝ) (ht : deriv f t ≠ 0) :
    t ∈ Set.Ioo 0 4 := by
  have hcont := (contDiff_deriv_of_top hf_cd).continuous
  have hzL : ∀ s < 0, (0 : ℝ) = deriv f s := fun s hs ↦ by
    have hev : f =ᶠ[𝓝 s] 0 := Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs) fun u hu ↦ by
      by_contra hne; exact absurd (hf_supp u hne).1 (not_lt.mpr (le_of_lt hu))
    simp [hev.deriv_eq]
  have hzR : ∀ s > 4, (0 : ℝ) = deriv f s := fun s hs ↦ by
    have hev : f =ᶠ[𝓝 s] 0 := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦ by
      by_contra hne; exact absurd (hf_supp u hne).2 (not_lt.mpr (le_of_lt hu))
    simp [hev.deriv_eq]
  by_contra hnot; rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  rcases hnot with ht0 | ht4
  · rcases lt_or_eq_of_le ht0 with hlt | rfl; · exact ht (hzL t hlt).symm
    · exact ht (tendsto_nhds_unique
        (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin hzL)))
  · rcases lt_or_eq_of_le ht4 with hlt | rfl; · exact ht (hzR t hlt).symm
    · exact ht (tendsto_nhds_unique
        (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 4)))
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin hzR)))

private lemma oneDimCoeff_norm_le {β : ℝ → ℝ} (hβ_cd : ContDiff ℝ ∞ β) (hβ0 : ∀ t, 0 ≤ β t)
    (hβ1 : ∀ t, β t ≤ 1) (hβ_supp : ∀ t, β t ≠ 0 → t ∈ Set.Ioo 0 4)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 16) (n : ℤ) : ‖oneDimCoeff β r n‖ ≤ r := by
  have hpi3 := Real.pi_gt_three
  have hcont : Continuous fun t : ℝ ↦ (β (t / r) : ℂ) :=
    Complex.continuous_ofReal.comp (hβ_cd.continuous.comp (continuous_id.div_const r))
  have hfc := fourierCoeffOn_norm_le_of_support hcont
    (fun t ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ0 _)]; exact hβ1 _)
    (fun t ht ↦ by
      have hm := hβ_supp (t / r) (fun hz ↦ ht (by simp [hz]))
      rw [Set.mem_Ioo, lt_div_iff₀ hr0, div_lt_iff₀ hr0] at hm; exact ⟨by linarith, hm.2⟩)
    (by positivity) (by linarith) n
  have hle_one : (2 * Real.pi)⁻¹ * 4 ≤ 1 := by rw [inv_mul_le_iff₀ Real.two_pi_pos]; linarith
  exact hfc.trans ((by ring : (2 * Real.pi)⁻¹ * (1 * (4 * r)) = ((2 * Real.pi)⁻¹ * 4) * r).le.trans
    ((mul_le_mul_of_nonneg_right hle_one hr0.le).trans_eq (one_mul r)))

private lemma oneDimCoeff_norm_le_div_sq {β : ℝ → ℝ} (hβ_cd : ContDiff ℝ ∞ β)
    (hβ_supp : ∀ t, β t ≠ 0 → t ∈ Set.Ioo 0 4) {C2 : ℝ} (hC2_0 : 0 ≤ C2)
    (hC2 : ∀ u : ℝ, ‖deriv (deriv β) u‖ ≤ C2) {M : ℕ} (hM : 16 ≤ M) {n : ℤ} (hn : n ≠ 0) :
    ‖oneDimCoeff β (M : ℝ)⁻¹ n‖ ≤ C2 * (M : ℝ) / (n : ℝ) ^ 2 := by
  have hpi3 := Real.pi_gt_three; let r : ℝ := (M : ℝ)⁻¹
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hr_pos : 0 < r := inv_pos.mpr hM_pos
  have hr_le : r ≤ 1 / 16 := by
    simpa [r, one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 16)
      (by exact_mod_cast hM : (16 : ℝ) ≤ M)
  have hβ'_cd := contDiff_deriv_of_top hβ_cd; have hβ''_cd := contDiff_deriv_of_top hβ'_cd
  let φ : ℝ → ℂ := fun t ↦ (β (t / r) : ℂ)
  let φ' : ℝ → ℂ := fun t ↦ ((r⁻¹ * deriv β (t / r) : ℝ) : ℂ)
  let φ'' : ℝ → ℂ := fun t ↦ ((r⁻¹ ^ 2 * deriv (deriv β) (t / r) : ℝ) : ℂ)
  have hd_arg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s / r) r⁻¹ t := fun t ↦ by
    simpa using (hasDerivAt_id t).div_const r
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (((hβ_cd.differentiable (by simp)).differentiableAt.hasDerivAt).comp t (hd_arg t))
    change HasDerivAt φ ((deriv β (t / r) * r⁻¹ : ℝ) : ℂ) t at hc
    rwa [show ((deriv β (t / r) * r⁻¹ : ℝ) : ℂ) = φ' t by dsimp [φ']; push_cast; ring] at hc
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((((hβ'_cd.differentiable (by simp)).differentiableAt.hasDerivAt).comp t (hd_arg t)).const_mul
        r⁻¹)
    change HasDerivAt φ' ((r⁻¹ * (deriv (deriv β) (t / r) * r⁻¹) : ℝ) : ℂ) t at hc
    rwa [show ((r⁻¹ * (deriv (deriv β) (t / r) * r⁻¹) : ℝ) : ℂ) = φ'' t by
      dsimp [φ'']; push_cast; ring] at hc
  have hvan : ∀ {f : ℝ → ℝ}, (∀ u, f u ≠ 0 → u ∈ Set.Ioo 0 4) →
      f (-Real.pi / r) = 0 ∧ f (Real.pi / r) = 0 := fun {f} hf_supp ↦
    ⟨by by_contra hne; have hm := hf_supp _ hne
        have := div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hr_pos; linarith [hm.1],
     by by_contra hne; have hm := hf_supp _ hne
        have : 4 < Real.pi / r := (lt_div_iff₀ hr_pos).mpr (by linarith); linarith [hm.2]⟩
  have hφ_bd := hvan hβ_supp; have hφ'_bd := hvan (deriv_support_Ioo hβ_cd hβ_supp)
  have hibp1 := fourierCoeffOn_of_hasDerivAt neg_pi_lt_pi hn (fun t _ ↦ hφ_deriv t)
    ((Complex.continuous_ofReal.comp ((hβ'_cd.continuous.comp
      (continuous_id.div_const r)).const_smul r⁻¹)).intervalIntegrable (-Real.pi) Real.pi)
  have hibp2 := fourierCoeffOn_of_hasDerivAt neg_pi_lt_pi hn (fun t _ ↦ hφ'_deriv t)
    ((Complex.continuous_ofReal.comp ((hβ''_cd.continuous.comp
      (continuous_id.div_const r)).const_smul (r⁻¹ ^ 2))).intervalIntegrable (-Real.pi) Real.pi)
  simp only [φ, hφ_bd.1, hφ_bd.2, Complex.ofReal_zero, mul_zero, sub_self, zero_sub,
    Complex.ofReal_neg, sub_neg_eq_add, ← two_mul] at hibp1
  simp only [φ', hφ'_bd.1, hφ'_bd.2, mul_zero, Complex.ofReal_zero, sub_self, zero_sub,
    Complex.ofReal_neg, sub_neg_eq_add, ← two_mul] at hibp2
  have hibp_eq : oneDimCoeff β r n =
      ((Complex.I * (n : ℂ))⁻¹) ^ 2 * fourierCoeffOn neg_pi_lt_pi φ'' n := by
    dsimp [oneDimCoeff]; rw [hibp1, hibp2]
    field_simp [Int.cast_ne_zero.mpr hn, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Complex.I_ne_zero]
  have hfc2 := fourierCoeffOn_norm_le_of_support
    (Complex.continuous_ofReal.comp ((hβ''_cd.continuous.comp
      (continuous_id.div_const r)).const_smul (r⁻¹ ^ 2)))
    (fun t ↦ by
      dsimp [φ'']; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC2 (t / r))
        (sq_nonneg r⁻¹))
    (fun t ht ↦ by
      have hm := deriv_support_Ioo hβ'_cd (deriv_support_Ioo hβ_cd hβ_supp) (t / r)
        (fun hz ↦ ht (by dsimp [φ'']; simp [hz]))
      rw [Set.mem_Ioo, lt_div_iff₀ hr_pos, div_lt_iff₀ hr_pos] at hm; exact ⟨by linarith, hm.2⟩)
    (by positivity) (by linarith) n
  have hnorm_fac : ‖((Complex.I * (n : ℂ))⁻¹) ^ 2‖ = ((n : ℝ) ^ 2)⁻¹ := by
    rw [norm_pow, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, inv_pow,
      sq_abs]
  have hle_one : (2 * Real.pi)⁻¹ * 4 ≤ 1 := by rw [inv_mul_le_iff₀ Real.two_pi_pos]; linarith
  have hle2 : ‖fourierCoeffOn neg_pi_lt_pi φ'' n‖ ≤ C2 * (M : ℝ) :=
    hfc2.trans ((by dsimp [r]; field_simp [hM_pos.ne'] :
      (2 * Real.pi)⁻¹ * (r⁻¹ ^ 2 * C2 * (4 * r)) = ((2 * Real.pi)⁻¹ * 4) * (C2 * (M : ℝ))).le.trans
      ((mul_le_mul_of_nonneg_right hle_one (mul_nonneg hC2_0 hM_pos.le)).trans_eq (one_mul _)))
  rw [hibp_eq, norm_mul, hnorm_fac]
  exact (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans_eq (by ring)

private lemma oneDimCoeff_summable_and_tsum_le {β : ℝ → ℝ} (hβ_cd : ContDiff ℝ ∞ β)
    (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    (hβ_supp : ∀ t, β t ≠ 0 → t ∈ Set.Ioo 0 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ), 16 ≤ M →
      (Summable fun n : ℤ ↦ ‖oneDimCoeff β (M : ℝ)⁻¹ n‖) ∧
        (∑' n : ℤ, ‖oneDimCoeff β (M : ℝ)⁻¹ n‖) ≤ C := by
  have hβ'_cd := contDiff_deriv_of_top hβ_cd; have hβ''_cd := contDiff_deriv_of_top hβ'_cd
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 4)).exists_bound_of_continuousOn
    hβ''_cd.continuous.continuousOn
  let C2 := max C₂ 0; have hC2_0 : 0 ≤ C2 := le_max_right C₂ 0
  have hC2_bd : ∀ u : ℝ, ‖deriv (deriv β) u‖ ≤ C2 := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 4; · exact (hC₂ u hu).trans (le_max_left C₂ 0)
    · have hz : deriv (deriv β) u = 0 := by
        by_contra hne; have hm := deriv_support_Ioo hβ'_cd (deriv_support_Ioo hβ_cd hβ_supp) u hne
        exact hu ⟨hm.1.le, hm.2.le⟩
      rw [hz, norm_zero]; exact hC2_0
  refine ⟨3 + 2 * C2, by positivity, fun M hM ↦ ?_⟩
  let r : ℝ := (M : ℝ)⁻¹
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hr_pos : 0 < r := inv_pos.mpr hM_pos
  have hr_le : r ≤ 1 / 16 := by
    simpa [r, one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 16) (by exact_mod_cast hM)
  have hIcc_eq : ∀ K : ℕ, ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖oneDimCoeff β r n‖ =
      ‖oneDimCoeff β r 0‖ + ∑ m ∈ Finset.Icc 1 K,
        (‖oneDimCoeff β r (m : ℤ)‖ + ‖oneDimCoeff β r (-(m : ℤ))‖) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [show Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
            insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ)))
            by ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
          show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K)
            by ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]; ring
  have htele : ∀ d : ℕ,
      ∑ m ∈ Finset.Ico (M + 1) (M + 1 + d), (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) =
        (M : ℝ)⁻¹ - ((M + d : ℕ) : ℝ)⁻¹ := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
        rw [show M + 1 + (d + 1) = (M + 1 + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
          ih, show M + 1 + d - 1 = M + d by omega]; push_cast; ring
  have hpos_sum : ∀ (sign : ℤ), (sign = 1 ∨ sign = -1) → ∀ K : ℕ,
      ∑ m ∈ Finset.Icc 1 K, ‖oneDimCoeff β r (sign * (m : ℤ))‖ ≤ 1 + C2 := fun sign hsign K ↦ by
    have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 M ∪ Finset.Ico (M + 1) (M + 1 + K) := fun m hm ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hm ⊢; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ico (M + 1) (M + 1 + K)) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
    have hpart1 : ∑ m ∈ Finset.Icc 1 M, ‖oneDimCoeff β r (sign * (m : ℤ))‖ ≤ 1 := by
      refine (Finset.sum_le_sum fun m _ ↦
        oneDimCoeff_norm_le hβ_cd hβ0 hβ1 hβ_supp hr_pos hr_le _).trans_eq ?_
      simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      exact mul_inv_cancel₀ hM_pos.ne'
    have hpart2 : ∑ m ∈ Finset.Ico (M + 1) (M + 1 + K),
        ‖oneDimCoeff β r (sign * (m : ℤ))‖ ≤ C2 := by
      have hsum_le : ∑ m ∈ Finset.Ico (M + 1) (M + 1 + K),
          ‖oneDimCoeff β r (sign * (m : ℤ))‖ ≤ (C2 * (M : ℝ)) *
            ∑ m ∈ Finset.Ico (M + 1) (M + 1 + K), (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        have hm_ne : sign * (m : ℤ) ≠ 0 := by rcases hsign with rfl | rfl <;> omega
        have hsq : ((sign * (m : ℤ) : ℤ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
          rcases hsign with rfl | rfl <;> simp
        have hinv_le : ((m : ℝ) ^ 2)⁻¹ ≤ ((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ := by
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
          rw [show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by simp [Nat.cast_sub (by omega : 1 ≤ m)],
            inv_eq_one_div, inv_eq_one_div, inv_eq_one_div,
            div_sub_div _ _ (by linarith) hm_pos.ne',
            div_le_div_iff₀ (sq_pos_of_pos hm_pos) (mul_pos (by linarith) hm_pos)]
          nlinarith
        exact (oneDimCoeff_norm_le_div_sq hβ_cd hβ_supp hC2_0 hC2_bd hM hm_ne).trans
          ((by rw [hsq, div_eq_mul_inv] : C2 * (M : ℝ) / ((sign * (m : ℤ) : ℤ) : ℝ) ^ 2 =
            (C2 * (M : ℝ)) * ((m : ℝ) ^ 2)⁻¹).le.trans
            (mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hC2_0 hM_pos.le)))
      rw [htele K] at hsum_le
      have hsub_le : (M : ℝ)⁻¹ - ((M + K : ℕ) : ℝ)⁻¹ ≤ (M : ℝ)⁻¹ := by
        linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((M + K : ℕ) : ℝ))]
      exact hsum_le.trans ((mul_le_mul_of_nonneg_left hsub_le
        (mul_nonneg hC2_0 hM_pos.le)).trans_eq (by rw [mul_assoc, mul_inv_cancel₀ hM_pos.ne',
          mul_one]))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans
      (by rw [Finset.sum_union hdisj]; linarith)
  have hsum_bd : ∀ s : Finset ℤ, ∑ n ∈ s, ‖oneDimCoeff β r n‖ ≤ 3 + 2 * C2 := fun s ↦ by
    let R : ℕ := s.sup Int.natAbs
    have hs_sub : s ⊆ Finset.Icc (-(R : ℤ)) (R : ℤ) := fun n hn ↦ by
      have hle : (n.natAbs : ℤ) ≤ R := Int.ofNat_le.mpr (Finset.le_sup hn)
      rw [Int.natCast_natAbs] at hle; exact Finset.mem_Icc.mpr (abs_le.mp hle)
    have hP : ∑ m ∈ Finset.Icc 1 R, ‖oneDimCoeff β r (m : ℤ)‖ ≤ 1 + C2 := by
      simpa using hpos_sum 1 (Or.inl rfl) R
    have hN : ∑ m ∈ Finset.Icc 1 R, ‖oneDimCoeff β r (-(m : ℤ))‖ ≤ 1 + C2 := by
      simpa using hpos_sum (-1) (Or.inr rfl) R
    have h0 : ‖oneDimCoeff β r 0‖ ≤ 1 :=
      (oneDimCoeff_norm_le hβ_cd hβ0 hβ1 hβ_supp hr_pos hr_le 0).trans (by linarith)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ norm_nonneg _).trans
      ((by rw [hIcc_eq R, Finset.sum_add_distrib] :
        ∑ n ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ‖oneDimCoeff β r n‖ =
        ‖oneDimCoeff β r 0‖ + (∑ m ∈ Finset.Icc 1 R, ‖oneDimCoeff β r (m : ℤ)‖ +
          ∑ m ∈ Finset.Icc 1 R, ‖oneDimCoeff β r (-(m : ℤ))‖)).le.trans (by linarith))
  exact ⟨summable_of_sum_le (fun _ ↦ norm_nonneg _) hsum_bd,
    Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hsum_bd⟩

private noncomputable def perBump (β : ℝ → ℝ) (r t : ℝ) : ℝ :=
  ∑' p : ℤ, β ((t - 2 * Real.pi * p) / r)

private lemma perBump_periodic (β : ℝ → ℝ) (r t : ℝ) :
    perBump β r (t + 2 * Real.pi) = perBump β r t := by
  dsimp [perBump]
  rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq (fun p : ℤ ↦ β ((t - 2 * Real.pi * p) / r))]
  refine tsum_congr fun p ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]; ring_nf

private lemma perBump_eq_of_mem_Icc {β : ℝ → ℝ} (hβ_supp : ∀ t, β t ≠ 0 → t ∈ Set.Ioo 0 4)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 16) {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    perBump β r t = β (t / r) := by
  rw [perBump, tsum_eq_single (0 : ℤ)]; · simp
  · intro p hp; by_contra hne
    have hm := hβ_supp ((t - 2 * Real.pi * p) / r) hne
    rw [Set.mem_Ioo, lt_div_iff₀ hr0, div_lt_iff₀ hr0] at hm
    exact hp (translate_zero_Icc ht ⟨by linarith [hm.1, hr0], by linarith [hm.2, hr1]⟩)

private lemma perBump_eq_of_translate {β : ℝ → ℝ} (hβ_supp : ∀ t, β t ≠ 0 → t ∈ Set.Ioo 0 4)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 16) {t : ℝ} {p₀ : ℤ}
    (hp₀ : 0 < t - 2 * Real.pi * p₀ ∧ t - 2 * Real.pi * p₀ < 1) :
    perBump β r t = β ((t - 2 * Real.pi * p₀) / r) := by
  rw [perBump, tsum_eq_single p₀]; intro p hp; by_contra hne
  have hm := hβ_supp ((t - 2 * Real.pi * p) / r) hne
  rw [Set.mem_Ioo, lt_div_iff₀ hr0, div_lt_iff₀ hr0] at hm
  exact hp (translate_unique_Ioo (x₀ := t) (x₁ := t) (x₂ := t) (by simp) (by simp)
    ⟨by linarith [hm.1, hr0], by linarith [hm.2, hr1]⟩ hp₀)

private lemma continuous_perBump {β : ℝ → ℝ} (hβ_cont : Continuous β)
    (hβ_supp : ∀ t, β t ≠ 0 → t ∈ Set.Ioo 0 4) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 16) :
    Continuous (perBump β r) := by
  rw [continuous_iff_continuousAt]; intro t₀
  let U : Set ℝ := Set.Ioo (t₀ - 1) (t₀ + 1)
  have ht₀U : t₀ ∈ U := ⟨by linarith, by linarith⟩
  by_cases hex : ∃ p₀ : ℤ, ∃ z ∈ U, β ((z - 2 * Real.pi * p₀) / r) ≠ 0
  · obtain ⟨p₀, z, hzU, hz_ne⟩ := hex
    have hzm := hβ_supp ((z - 2 * Real.pi * p₀) / r) hz_ne
    rw [Set.mem_Ioo, lt_div_iff₀ hr0, div_lt_iff₀ hr0] at hzm
    have hev : perBump β r =ᶠ[𝓝 t₀] fun t ↦ β ((t - 2 * Real.pi * p₀) / r) := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀U) fun t ht ↦ ?_
      rw [perBump, tsum_eq_single p₀]; intro p hp; by_contra hne
      have hum := hβ_supp ((t - 2 * Real.pi * p) / r) hne
      rw [Set.mem_Ioo, lt_div_iff₀ hr0, div_lt_iff₀ hr0] at hum
      exact hp (translate_unique_Ioo (x₀ := t₀) (x₁ := t) (x₂ := z)
        (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (abs_lt.mpr ⟨by linarith [hzU.1], by linarith [hzU.2]⟩)
        ⟨by linarith [hum.1, hr0], by linarith [hum.2, hr1]⟩
        ⟨by linarith [hzm.1, hr0], by linarith [hzm.2, hr1]⟩)
    exact (hβ_cont.comp
      ((continuous_id.sub continuous_const).div_const r)).continuousAt.congr_of_eventuallyEq hev
  · push Not at hex
    exact (continuousAt_const (x := t₀) (y := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀U) fun t ht ↦ by
        change perBump β r t = 0; rw [perBump]; simp_rw [fun p ↦ hex p t ht]; exact tsum_zero)

private lemma hasSum_perBump {β : ℝ → ℝ} (hβ_cd : ContDiff ℝ ∞ β)
    (hβ_supp : ∀ t, β t ≠ 0 → t ∈ Set.Ioo 0 4) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 16)
    (hsum : Summable fun n : ℤ ↦ ‖oneDimCoeff β r n‖) (t : ℝ) :
    HasSum (fun n : ℤ ↦ oneDimCoeff β r n * Complex.exp (Complex.I * ((n : ℂ) * (t : ℂ))))
      (perBump β r t : ℂ) := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let f : ℝ → ℂ := fun s ↦ (perBump β r s : ℂ)
  have hper : Function.Periodic f (2 * Real.pi) := fun s ↦ by dsimp [f]; rw [perBump_periodic]
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr
    (Complex.continuous_ofReal.comp (continuous_perBump hβ_cd.continuous hβ_supp hr0 hr1))⟩
  have hfc : ∀ n : ℤ, fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) n = oneDimCoeff β r n :=
    fun n ↦ by
    rw [fourierCoeff_eq_intervalIntegral (F : AddCircle (2 * Real.pi) → ℂ) n (-Real.pi)]
    dsimp [oneDimCoeff]; rw [fourierCoeffOn_eq_integral]
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, show Real.pi - (-Real.pi) =
      2 * Real.pi by ring]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le neg_pi_lt_pi.le] at hs
    change fourier (-n) (s : AddCircle (2 * Real.pi)) • f s =
      fourier (-n) (s : AddCircle (2 * Real.pi)) • (β (s / r) : ℂ)
    simp only [f, perBump_eq_of_mem_Icc hβ_supp hr0 hr1 hs]
  have hpt := has_pointwise_sum_fourier_series_of_summable
    (hsum.of_norm.congr fun n ↦ (hfc n).symm) (t : AddCircle (2 * Real.pi))
  change HasSum (fun n ↦ fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) n •
    fourier n (t : AddCircle (2 * Real.pi))) (perBump β r t : ℂ) at hpt
  refine hpt.congr_fun fun n ↦ ?_
  rw [hfc n, smul_eq_mul, fourier_coe_apply]; congr 2
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpiC]

private noncomputable def c1 (k : ℕ) (n : ℤ) : ℂ := oneDimCoeff bumpX (dyadRho k) n
private noncomputable def c2 (k : ℕ) (l : ℤ) : ℂ := oneDimCoeff bumpY (dyadRho k) l
private noncomputable def cBlock (k : ℕ) (n l : ℤ) : ℂ := (dyadRho k : ℂ) * c1 k n * c2 k l

private lemma c1_bound : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ k : ℕ,
    Summable (fun n : ℤ ↦ ‖c1 k n‖) ∧ (∑' n : ℤ, ‖c1 k n‖) ≤ M₁ := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := oneDimCoeff_summable_and_tsum_le bumpX_contDiff
    (fun _ ↦ bumpX.nonneg) (fun _ ↦ bumpX.le_one)
    (fun _ ht ↦ let hm := mem_Ioo_of_bumpX_ne_zero ht; ⟨by linarith [hm.1], hm.2⟩)
  exact ⟨M₁, hM₁0, fun k ↦ by
    have h := hM₁ (16 ^ (k + 1)) (Nat.le_self_pow (by omega) 16)
    rwa [← dyadRho_eq_nat_inv k] at h⟩

private lemma c2_bound : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ k : ℕ,
    Summable (fun l : ℤ ↦ ‖c2 k l‖) ∧ (∑' l : ℤ, ‖c2 k l‖) ≤ M₂ := by
  obtain ⟨M₂, hM₂0, hM₂⟩ := oneDimCoeff_summable_and_tsum_le bumpY_contDiff
    (fun _ ↦ bumpY.nonneg) (fun _ ↦ bumpY.le_one)
    (fun _ ht ↦ let hm := mem_Ioo_of_bumpY_ne_zero ht; ⟨by linarith [hm.1], by linarith [hm.2]⟩)
  exact ⟨M₂, hM₂0, fun k ↦ by
    have h := hM₂ (16 ^ (k + 1)) (Nat.le_self_pow (by omega) 16)
    rwa [← dyadRho_eq_nat_inv k] at h⟩

private lemma summable_norm_mul_pair {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ l, 0 ≤ g l) :
    Summable (fun p : ℤ × ℤ ↦ f p.1 * g p.2) ∧
      (∑' p : ℤ × ℤ, f p.1 * g p.2) = (∑' n : ℤ, f n) * (∑' l : ℤ, g l) := by
  have heq : (fun n : ℤ ↦ ∑' l : ℤ, f n * g l) = fun n ↦ f n * ∑' l : ℤ, g l :=
    funext fun n ↦ hg.tsum_mul_left (f n)
  have hprod : Summable fun p : ℤ × ℤ ↦ f p.1 * g p.2 :=
    (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))).mpr
      ⟨fun n ↦ hg.mul_left (f n), (hf.mul_right (∑' l : ℤ, g l)).congr fun n ↦
        (hg.tsum_mul_left (f n)).symm⟩
  refine ⟨hprod, ?_⟩
  rw [hprod.tsum_prod' (fun n ↦ hg.mul_left (f n)), heq]
  exact hf.tsum_mul_right (∑' l : ℤ, g l)

private lemma summable_norm_cTerm_prod :
    Summable fun kp : ℕ × (ℤ × ℤ) ↦ ‖((kp.1 + 1 : ℂ)⁻¹) * cBlock kp.1 kp.2.1 kp.2.2‖ := by
  obtain ⟨M₁, hM₁0, h1⟩ := c1_bound; obtain ⟨M₂, hM₂0, h2⟩ := c2_bound
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have hrow : ∀ k : ℕ, (Summable fun p : ℤ × ℤ ↦ ‖((k + 1 : ℂ)⁻¹) * cBlock k p.1 p.2‖) ∧
      (∑' p : ℤ × ℤ, ‖((k + 1 : ℂ)⁻¹) * cBlock k p.1 p.2‖) ≤ M₁ * M₂ * dyadRho k := fun k ↦ by
    obtain ⟨hmul, htsum⟩ := summable_norm_mul_pair (h1 k).1 (h2 k).1
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hnorm : (fun p : ℤ × ℤ ↦ ‖((k + 1 : ℂ)⁻¹) * cBlock k p.1 p.2‖) =
        fun p : ℤ × ℤ ↦ ((k + 1 : ℝ)⁻¹ * dyadRho k) * (‖c1 k p.1‖ * ‖c2 k p.2‖) := by
      ext p; rw [norm_mul, norm_inv, show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < k + 1),
        cBlock, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (dyadRho_pos k)]; ring
    rw [hnorm]; refine ⟨hmul.mul_left _, ?_⟩; rw [hmul.tsum_mul_left, htsum]
    have hk1 : ((k + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc ((k + 1 : ℝ)⁻¹ * dyadRho k) * ((∑' n, ‖c1 k n‖) * (∑' l, ‖c2 k l‖))
        ≤ (1 * dyadRho k) * (M₁ * M₂) := mul_le_mul
          (mul_le_mul_of_nonneg_right hk1 (dyadRho_pos k).le)
          (mul_le_mul (h1 k).2 (h2 k).2 (tsum_nonneg fun _ ↦ norm_nonneg _) hM₁0)
          (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _))
          (mul_nonneg zero_le_one (dyadRho_pos k).le)
      _ = M₁ * M₂ * dyadRho k := by ring
  exact ⟨fun k ↦ (hrow k).1, (summable_dyadRho.mul_left (M₁ * M₂)).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ (hrow k).2⟩

/-- 2D Fourier coefficient $c_{n,l}$ of `genGPer`. -/
noncomputable def cCoeff (n l : ℤ) : ℂ := ∑' k : ℕ, ((k + 1 : ℂ)⁻¹) * cBlock k n l

lemma summable_norm_cCoeff : Summable fun p : ℤ × ℤ ↦ ‖cCoeff p.1 p.2‖ := by
  have hcol := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
    ((Equiv.prodComm (ℤ × ℤ) ℕ).summable_iff.mpr summable_norm_cTerm_prod)
  exact hcol.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ norm_tsum_le_tsum_norm (hcol.1 p)

/-- 3D Fourier coefficient sequence `counterA m` representing `counterJg`. -/
@[expose] noncomputable def counterA (m : Fin 3 → ℤ) : Vec3C :=
  if m 2 = 0 then ![cCoeff (m 0) (m 1), 0, 0] else 0

lemma summable_norm_counterA : Summable fun m : Fin 3 → ℤ ↦ ‖counterA m‖ := by
  let emb : ℤ × ℤ → (Fin 3 → ℤ) := fun p ↦ ![p.1, p.2, 0]
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Prod.ext (congr_fun h 0) (congr_fun h 1)
  have hemb_norm : ∀ p : ℤ × ℤ, ‖counterA (emb p)‖ = ‖cCoeff p.1 p.2‖ := fun p ↦ by
    rw [show counterA (emb p) = ![cCoeff p.1 p.2, 0, 0] by simp [counterA, emb], Pi.norm_def]
    simp [Fin.univ_succ]
  rw [← hemb_inj.summable_iff]
  · simpa [Function.comp_def, hemb_norm] using summable_norm_cCoeff
  · intro m hm
    have hm2 : m 2 ≠ 0 := fun h2 ↦ hm ⟨(m 0, m 1), by ext i; fin_cases i <;> simp [emb, h2]⟩
    simp [counterA, hm2]

lemma fourier_cCoeff_eq_genGPer (x y : ℝ) :
    (∑' p : ℤ × ℤ, cCoeff p.1 p.2 *
      Complex.exp (Complex.I * ((p.1 : ℂ) * (x : ℂ) + (p.2 : ℂ) * (y : ℂ)))) =
      (genGPer x y : ℂ) := by
  obtain ⟨_, _, h1⟩ := c1_bound; obtain ⟨_, _, h2⟩ := c2_bound
  let f : ℕ × (ℤ × ℤ) → ℂ := fun kp ↦ ((kp.1 + 1 : ℂ)⁻¹) * cBlock kp.1 kp.2.1 kp.2.2 *
    Complex.exp (Complex.I * ((kp.2.1 : ℂ) * (x : ℂ) + (kp.2.2 : ℂ) * (y : ℂ)))
  have hf_norm_sum : Summable fun kp : ℕ × (ℤ × ℤ) ↦ ‖f kp‖ :=
    summable_norm_cTerm_prod.congr fun kp ↦ by
      have heq : Complex.I * ((kp.2.1 : ℂ) * (x : ℂ) + (kp.2.2 : ℂ) * (y : ℂ)) =
          Complex.I * (((kp.2.1 : ℝ) * x + (kp.2.2 : ℝ) * y : ℝ) : ℂ) := by push_cast; ring
      dsimp [f]; rw [heq, norm_mul _ (Complex.exp _), norm_exp_I_mul_real, mul_one]
  have hf_norm_swap : Summable fun pk : (ℤ × ℤ) × ℕ ↦ ‖f (pk.2, pk.1)‖ :=
    (Equiv.prodComm (ℤ × ℤ) ℕ).summable_iff.mpr hf_norm_sum
  have hcomm : (∑' p : ℤ × ℤ, ∑' k : ℕ, f (k, p)) = ∑' k : ℕ, ∑' p : ℤ × ℤ, f (k, p) := by
    rw [← hf_norm_swap.of_norm.tsum_prod' (fun p ↦
        (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hf_norm_swap).1 p).of_norm),
      ← hf_norm_sum.of_norm.tsum_prod' (fun k ↦
        (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hf_norm_sum).1 k).of_norm)]
    exact (Equiv.prodComm (ℤ × ℤ) ℕ).tsum_eq f
  have hcol : ∀ p : ℤ × ℤ, (∑' k : ℕ, f (k, p)) =
      cCoeff p.1 p.2 * Complex.exp (Complex.I * ((p.1 : ℂ) * (x : ℂ) + (p.2 : ℂ) * (y : ℂ))) :=
    fun p ↦ by
      have hsum_k : Summable fun k : ℕ ↦ ((k + 1 : ℂ)⁻¹) * cBlock k p.1 p.2 :=
        (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
          ((Equiv.prodComm (ℤ × ℤ) ℕ).summable_iff.mpr summable_norm_cTerm_prod)).1 p).of_norm
      simpa only [f, cCoeff] using
        hsum_k.tsum_mul_right (Complex.exp (Complex.I * ((p.1 : ℂ) * (x : ℂ) +
          (p.2 : ℂ) * (y : ℂ))))
  have hbx_supp : ∀ t, bumpX t ≠ 0 → t ∈ Set.Ioo 0 4 := fun _ ht ↦
    let hm := mem_Ioo_of_bumpX_ne_zero ht; ⟨by linarith [hm.1], hm.2⟩
  have hby_supp : ∀ t, bumpY t ≠ 0 → t ∈ Set.Ioo 0 4 := fun _ ht ↦
    let hm := mem_Ioo_of_bumpY_ne_zero ht; ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hρ_le : ∀ k : ℕ, dyadRho k ≤ 1 / 16 := fun k ↦ by
    simpa [one_div] using dyadRho_le_one_sixteenth k
  have hrow_k : ∀ k : ℕ, (∑' p : ℤ × ℤ, f (k, p)) = ((k + 1 : ℂ)⁻¹) * ((dyadRho k : ℂ) *
      ((perBump bumpX (dyadRho k) x : ℂ) * (perBump bumpY (dyadRho k) y : ℂ))) := fun k ↦ by
    have hx := hasSum_perBump bumpX_contDiff hbx_supp (dyadRho_pos k) (hρ_le k) (h1 k).1 x
    have hy := hasSum_perBump bumpY_contDiff hby_supp (dyadRho_pos k) (hρ_le k) (h2 k).1 y
    have hxy_sum : Summable fun p : ℤ × ℤ ↦
        (c1 k p.1 * Complex.exp (Complex.I * ((p.1 : ℂ) * (x : ℂ)))) *
        (c2 k p.2 * Complex.exp (Complex.I * ((p.2 : ℂ) * (y : ℂ)))) := by
      refine Summable.of_norm ?_
      rw [show (fun p : ℤ × ℤ ↦ ‖(c1 k p.1 * Complex.exp (Complex.I * ((p.1 : ℂ) * (x : ℂ)))) *
          (c2 k p.2 * Complex.exp (Complex.I * ((p.2 : ℂ) * (y : ℂ))))‖) =
          fun p : ℤ × ℤ ↦ ‖c1 k p.1‖ * ‖c2 k p.2‖ from funext fun p ↦ by
        have he1 : Complex.I * ((p.1 : ℂ) * (x : ℂ)) = Complex.I * (((p.1 : ℝ) * x : ℝ) : ℂ) := by
          push_cast; ring
        have he2 : Complex.I * ((p.2 : ℂ) * (y : ℂ)) = Complex.I * (((p.2 : ℝ) * y : ℝ) : ℂ) := by
          push_cast; ring
        rw [norm_mul, norm_mul, norm_mul, he1, he2, norm_exp_I_mul_real, norm_exp_I_mul_real,
          mul_one, mul_one]]
      exact (summable_norm_mul_pair (h1 k).1 (h2 k).1
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).1
    rw [show (fun p : ℤ × ℤ ↦ f (k, p)) = fun p : ℤ × ℤ ↦
        ((k + 1 : ℂ)⁻¹) * (dyadRho k : ℂ) *
          ((c1 k p.1 * Complex.exp (Complex.I * ((p.1 : ℂ) * (x : ℂ)))) *
            (c2 k p.2 * Complex.exp (Complex.I * ((p.2 : ℂ) * (y : ℂ))))) from funext fun p ↦ by
        dsimp [f, cBlock]; rw [mul_add, Complex.exp_add]; ring,
      hxy_sum.tsum_mul_left (((k + 1 : ℂ)⁻¹) * (dyadRho k : ℂ))]
    dsimp only [c1, c2] at hx hy ⊢; rw [(hx.mul hy hxy_sum).tsum_eq, mul_assoc]
  rw [show (fun p : ℤ × ℤ ↦ cCoeff p.1 p.2 *
      Complex.exp (Complex.I * ((p.1 : ℂ) * (x : ℂ) + (p.2 : ℂ) * (y : ℂ)))) =
      fun p : ℤ × ℤ ↦ ∑' k : ℕ, f (k, p) from funext fun p ↦ (hcol p).symm,
    hcomm, funext hrow_k]
  by_cases hex : ∃ p₀ q₀ : ℤ, genG0 (x - 2 * Real.pi * p₀) (y - 2 * Real.pi * q₀) ≠ 0
  · obtain ⟨p₀, q₀, hne⟩ := hex
    have hm := mem_Ioo_of_genG0_ne_zero hne
    have hxx : |x - x| < 1 := by simp
    have hyy : |y - y| < 1 := by simp
    have hG_eq := genGPer_eq_of_translate (x₀ := x) (y₀ := y) (x := x) (y := y)
      (zx := x) (zy := y) hxx hyy hxx hyy hne
    have hmap := Complex.ofRealCLM.map_tsum
      (summable_genG0 (x - 2 * Real.pi * p₀) (y - 2 * Real.pi * q₀))
    change (genG0 (x - 2 * Real.pi * p₀) (y - 2 * Real.pi * q₀) : ℂ) = _ at hmap
    rw [← hG_eq] at hmap; rw [hmap]; refine tsum_congr fun k ↦ ?_
    rw [perBump_eq_of_translate hbx_supp (dyadRho_pos k) (hρ_le k) ⟨hm.1, by linarith [hm.2.1]⟩,
      perBump_eq_of_translate hby_supp (dyadRho_pos k) (hρ_le k)
        ⟨hm.2.2.1, by linarith [hm.2.2.2]⟩]
    simp only [Complex.ofRealCLM_apply, blockB]; push_cast; ring
  · push Not at hex
    have hG0 : genGPer x y = 0 := by
      have hz : ∀ p : ℤ, (∑' q : ℤ, genG0 (x - 2 * Real.pi * p) (y - 2 * Real.pi * q)) = 0 :=
        fun p ↦ by simp_rw [fun q ↦ hex p q]; exact tsum_zero
      rw [genGPer]; simp_rw [hz]; exact tsum_zero
    have hz_tsum : ∀ k : ℕ, ((k + 1 : ℂ)⁻¹) * ((dyadRho k : ℂ) *
        ((perBump bumpX (dyadRho k) x : ℂ) * (perBump bumpY (dyadRho k) y : ℂ))) = 0 := fun k ↦ by
      by_cases hx0 : perBump bumpX (dyadRho k) x = 0; · simp [hx0]
      · obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℤ, bumpX ((x - 2 * Real.pi * p₀) / dyadRho k) ≠ 0 := by
          by_contra hall; push Not at hall; exact hx0 (by simp [perBump, hall])
        have hy0 : perBump bumpY (dyadRho k) y = 0 := by
          have hz : ∀ q : ℤ, bumpY ((y - 2 * Real.pi * q) / dyadRho k) = 0 := fun q ↦ by
            by_contra hq
            have hbx := mem_blockBox_of_blockB_ne_zero (k := k)
              (x := x - 2 * Real.pi * p₀) (y := y - 2 * Real.pi * q)
              (mul_ne_zero (mul_ne_zero (dyadRho_pos k).ne' hp₀) hq)
            have hne : genG0 (x - 2 * Real.pi * p₀) (y - 2 * Real.pi * q) ≠ 0 := by
              rw [genG0_eq_of_mem_blockBox hbx]
              exact mul_ne_zero (by positivity)
                (mul_ne_zero (mul_ne_zero (dyadRho_pos k).ne' hp₀) hq)
            exact hne (hex p₀ q)
          rw [perBump]; simp_rw [hz]; exact tsum_zero
        simp [hy0]
    simp_rw [hz_tsum]; rw [tsum_zero, hG0, Complex.ofReal_zero]

private lemma tsum_fin3_z0 {E : Type*} [NormedAddCommGroup E]
    {f : (Fin 3 → ℤ) → E} (hf : ∀ m : Fin 3 → ℤ, m 2 ≠ 0 → f m = 0) :
    (∑' m : Fin 3 → ℤ, f m) = ∑' p : ℤ × ℤ, f ![p.1, p.2, 0] := by
  let S : Set (Fin 3 → ℤ) := {m : Fin 3 → ℤ | m 2 = 0}
  have hsupp : Function.support f ⊆ S := fun m hm ↦ by by_contra hm2; exact hm (hf m hm2)
  let e : ℤ × ℤ ≃ S :=
    { toFun := fun p ↦ ⟨![p.1, p.2, 0], rfl⟩
      invFun := fun m ↦ (m.1 0, m.1 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext <| by
        have hm2 : m 2 = 0 := hm; ext j; fin_cases j <;> simp [hm2] }
  rw [← tsum_subtype_eq_of_support_subset hsupp, ← e.tsum_eq]; rfl

lemma fourier_counterA_eq (x : Vec3R) :
    (∑' m : Fin 3 → ℤ, modePlaneWave (latticeWaveVec bPer m) x • counterA m) =
      realToComplexVec (counterJg x) := by
  have hsum_m : Summable fun m : Fin 3 → ℤ ↦
      modePlaneWave (latticeWaveVec bPer m) x • counterA m :=
    .of_norm_bounded summable_norm_counterA fun m ↦ by rw [norm_smul, norm_modePlaneWave, one_mul]
  ext i
  let PiProj : Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i
  have hproj := PiProj.map_tsum hsum_m; dsimp [PiProj] at hproj; rw [hproj]
  fin_cases i
  · change (∑' m : Fin 3 → ℤ, (modePlaneWave (latticeWaveVec bPer m) x • counterA m) 0) =
      realToComplexVec (counterJg x) 0
    rw [tsum_fin3_z0 fun m hm2 ↦ by simp [counterA, hm2]]
    have heq : (fun p : ℤ × ℤ ↦
          (modePlaneWave (latticeWaveVec bPer ![p.1, p.2, 0]) x • counterA ![p.1, p.2, 0]) 0) =
        fun p : ℤ × ℤ ↦ cCoeff p.1 p.2 *
          Complex.exp (Complex.I * ((p.1 : ℂ) * (x 0 : ℂ) + (p.2 : ℂ) * (x 1 : ℂ))) := by
      ext p
      have hdot : latticeWaveVec bPer ![p.1, p.2, 0] ⬝ᵥ x = (p.1 : ℝ) * x 0 + (p.2 : ℝ) * x 1 := by
        simp only [dotProduct, Fin.sum_univ_three, latticeWaveVec_bPer]; simp
      simp only [Pi.smul_apply, smul_eq_mul, modePlaneWave_apply, hdot, counterA,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_comm, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_intCast, Complex.ofReal_intCast]
    rw [heq, fourier_cCoeff_eq_genGPer]; simp [counterJg, realToComplexVec_apply]
  · change (∑' m : Fin 3 → ℤ, (modePlaneWave (latticeWaveVec bPer m) x • counterA m) 1) =
      realToComplexVec (counterJg x) 1
    have hz : ∀ m : Fin 3 → ℤ, (modePlaneWave (latticeWaveVec bPer m) x • counterA m) 1 = 0 :=
      fun m ↦ by by_cases hm : m 2 = 0 <;> simp [counterA, hm]
    simp_rw [hz]; rw [tsum_zero]; simp [counterJg]
  · change (∑' m : Fin 3 → ℤ, (modePlaneWave (latticeWaveVec bPer m) x • counterA m) 2) =
      realToComplexVec (counterJg x) 2
    have hz : ∀ m : Fin 3 → ℤ, (modePlaneWave (latticeWaveVec bPer m) x • counterA m) 2 = 0 :=
      fun m ↦ by by_cases hm : m 2 = 0 <;> simp [counterA, hm]
    simp_rw [hz]; rw [tsum_zero]; simp [counterJg]


lemma blockB_eq_dyadRho_of_mem {k : ℕ} {x y : ℝ}
    (hx : x ∈ Set.Icc (13 / 4 * dyadRho k) (15 / 4 * dyadRho k))
    (hy : y ∈ Set.Icc (5 / 8 * dyadRho k) (7 / 8 * dyadRho k)) :
    blockB k x y = dyadRho k := by
  have hρ := dyadRho_pos k
  have hx' : x / dyadRho k ∈ Set.Icc (13 / 4 : ℝ) (15 / 4) :=
    ⟨(le_div_iff₀ hρ).mpr hx.1, (div_le_iff₀ hρ).mpr hx.2⟩
  have hy' : y / dyadRho k ∈ Set.Icc (5 / 8 : ℝ) (7 / 8) :=
    ⟨(le_div_iff₀ hρ).mpr hy.1, (div_le_iff₀ hρ).mpr hy.2⟩
  rw [blockB, bumpX_eq_one_of_mem_Icc hx', bumpY_eq_one_of_mem_Icc hy', mul_one, mul_one]

end Papers.arxiv_2602_19191
