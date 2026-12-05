module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Moiola, Nicola Galante, Emile
   Parolin, "Trefftz methods with evanescent plane waves", arXiv:2604.18175,
   https://arxiv.org/abs/2604.18175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18175.CircularWaves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexamples to the Unscaled Arbitrary-$P$ Quantifier Order in Theorem 1 (`arXiv:2604.18175`)

This module proves the erratum counterexamples and non-vacuity witness for Theorem 1 of Andrea
Moiola, Nicola Galante, and Emile Parolin, *Trefftz methods with
evanescent plane waves*, `arXiv:2604.18175v1`, under standard Lean axioms:

1. `thm_PPW_unscaled_arbitrary_P_counterexample`: for any $n \in \mathbb{N}$, $\kappa, \delta \in
   \mathbb{R}$, $M > 0$, and any target $u$ admitting a finite PPW approximation with error
   $\le \delta$, splitting each plane wave into $K$ equal copies yields a finite PPW approximation
   with the exact same error $\le \delta$ and $\|\boldsymbol{\mu}\|_{\mathbb{C}^P} < M$.
2. `thm_PPW_unscaled_arbitrary_P_counterexample_injective`: for $n \in \{2, 3\}$, $\kappa > 0$,
   $M > 0$, and any $C^1$ target $u$ admitting a finite PPW approximation with strict error
   $< \delta$, perturbing the split directions along orthogonal great circles on $\mathbb{S}^{n-1}$
   yields a finite PPW approximation with pairwise distinct directions on $\mathbb{S}^{n-1}$, error
   $\le \delta$, and $\|\boldsymbol{\mu}\|_{\mathbb{C}^P} < M$.
3. `thm_PPW_hypotheses_nonvacuous`: exhibits a concrete normalized global smooth Helmholtz
   solution on $\mathbb{R}^n$ ($n \in \{2, 3\}$) witnessing joint satisfiability of all hypotheses.
-/

public section

namespace Papers.arxiv_2604_18175

open MeasureTheory Complex Filter InnerProductSpace Laplacian Set
open scoped RealInnerProductSpace Topology ContDiff

/-! ## §1. Counterexample via Duplicate-Wave Splitting -/

/-- Counterexample to the unscaled arbitrary-$P$ quantifier order in Theorem 1: for any
$n \in \mathbb{N}$, $\kappa, \delta \in \mathbb{R}$, $M > 0$, and any target function $u$
admitting at least one PPW approximation of accuracy $\le \delta$, splitting each plane wave into
sufficiently many equal copies yields a finite PPW approximation of the exact same accuracy
$\le \delta$ whose unscaled Euclidean coefficient norm satisfies
$\|\boldsymbol{\mu}\|_{\mathbb{C}^P} < M$. -/
theorem thm_PPW_unscaled_arbitrary_P_counterexample {n : ℕ}
    {κ δ M : ℝ} (hM : 0 < M)
    (u : EuclideanSpace ℝ (Fin n) → ℂ)
    (P₀ : ℕ) (μ₀ : Fin P₀ → ℂ) (d₀ : Fin P₀ → EuclideanSpace ℝ (Fin n))
    (hd₀ : ∀ p, d₀ p ∈ unitSphere n) (happrox : h1BallNorm (u - ppwCombo κ P₀ μ₀ d₀) ≤ δ) :
    ∃ (P : ℕ) (μ : Fin P → ℂ) (d : Fin P → EuclideanSpace ℝ (Fin n)),
      (∀ p, d p ∈ unitSphere n) ∧
      h1BallNorm (u - ppwCombo κ P μ d) ≤ δ ∧
      coeffNorm P μ < M := by
  rcases exists_nat_gt (coeffNorm P₀ μ₀ ^ 2 / M ^ 2) with ⟨K₀, hK₀⟩
  let K : ℕ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hK_gt : coeffNorm P₀ μ₀ ^ 2 / M ^ 2 < (K : ℝ) :=
    lt_of_lt_of_le hK₀ (Nat.cast_le.mpr (le_max_left K₀ 1))
  let P : ℕ := P₀ * K
  let μ : Fin P → ℂ := fun q ↦ (K : ℂ)⁻¹ * μ₀ (finProdFinEquiv.symm q).1
  let d : Fin P → EuclideanSpace ℝ (Fin n) := fun q ↦ d₀ (finProdFinEquiv.symm q).1
  refine ⟨P, μ, d, fun q ↦ hd₀ _, ?_, ?_⟩
  · have hcombo : ppwCombo κ P μ d = ppwCombo κ P₀ μ₀ d₀ := by
      ext x
      simp only [ppwCombo_apply, μ, d]
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      field_simp [hKc]
    rw [hcombo]
    exact happrox
  · rw [coeffNorm_def]
    have hsum : ∑ q : Fin P, ‖μ q‖ ^ 2 = (K : ℝ)⁻¹ * ∑ p : Fin P₀, ‖μ₀ p‖ ^ 2 := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [μ, Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul, norm_inv,
        Complex.norm_natCast, mul_pow]
      have hK_ne : (K : ℝ) ≠ 0 := hK_real.ne'
      calc ∑ p : Fin P₀, ∑ _ : Fin K, ((K : ℝ)⁻¹ ^ 2 * ‖μ₀ p‖ ^ 2)
          = ∑ p : Fin P₀, (K : ℝ) * ((K : ℝ)⁻¹ ^ 2 * ‖μ₀ p‖ ^ 2) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (K : ℝ)⁻¹ * ∑ p : Fin P₀, ‖μ₀ p‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            field_simp [hK_ne]
    rw [hsum]
    have hsum_eq : ∑ p : Fin P₀, ‖μ₀ p‖ ^ 2 = coeffNorm P₀ μ₀ ^ 2 := by
      rw [coeffNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hsum_eq, Real.sqrt_lt' hM]
    have hmul : coeffNorm P₀ μ₀ ^ 2 < (K : ℝ) * M ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hM)).mp hK_gt
    rw [inv_mul_lt_iff₀ hK_real]
    linarith

/-! ## §2. Strengthened Counterexample with Pairwise Distinct Directions -/

private lemma one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    have hcs := Real.cos_sq_add_sin_sq (t / 2)
    linarith
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

private lemma exists_orthog_unit_vec {n : ℕ} (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ w : EuclideanSpace ℝ (Fin n), w ∈ unitSphere n ∧ ⟪v, w⟫_ℝ = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  by_cases h0 : v i0 = 0 ∧ v i1 = 0
  · refine ⟨EuclideanSpace.single i0 1, ?_, ?_⟩
    · rw [mem_unitSphere_iff, PiLp.norm_single]; simp
    · simp [EuclideanSpace.inner_single_right, h0.1]
  · let w₀ : EuclideanSpace ℝ (Fin n) :=
      (-v i1) • EuclideanSpace.single i0 1 + (v i0) • EuclideanSpace.single i1 1
    have hw₀_ne : w₀ ≠ 0 := by
      intro hzero
      have h_i0 : w₀ i0 = 0 := by
        have := congr_fun (congr_arg WithLp.ofLp hzero) i0
        simpa using this
      have h_i1 : w₀ i1 = 0 := by
        have := congr_fun (congr_arg WithLp.ofLp hzero) i1
        simpa using this
      simp only [w₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true,
        h01, h01.symm, ite_false, mul_one, mul_zero, add_zero, zero_add] at h_i0 h_i1
      exact h0 ⟨h_i1, neg_eq_zero.mp h_i0⟩
    have hw₀_orth : ⟪v, w₀⟫_ℝ = 0 := by
      simp only [w₀, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right,
        conj_trivial]
      ring
    refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_⟩
    · rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hw₀_ne), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
    · rw [inner_smul_right, hw₀_orth, mul_zero]

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hdiff : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let t : ℝ := a - b
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1).re =
        Real.cos t - 1 := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him : (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1).im =
        Real.sin t := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hre, him]
    nlinarith [Real.cos_sq_add_sin_sq t]
  have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := by linarith [one_sub_cos_le_half_sq t]
  have hle : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [hsq, sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

private lemma h1BallNorm_ppw_sub_le {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {v v₀ : EuclideanSpace ℝ (Fin n)} (hv₀ : v₀ ∈ unitSphere n) :
    h1BallNorm (ppw κ v - ppw κ v₀) ≤
      Real.sqrt ((κ ^ 2 + (n : ℝ) * (κ * (1 + κ)) ^ 2) * volume.real (unitBall n)) * ‖v - v₀‖ := by
  have hpt : ∀ x ∈ unitBall n,
      h1PointwiseNormSq (ppw κ v - ppw κ v₀) x ≤
        (κ ^ 2 + (n : ℝ) * (κ * (1 + κ)) ^ 2) * ‖v - v₀‖ ^ 2 := by
    intro x hx
    have hx_le : ‖x‖ ≤ 1 := ((mem_unitBall_iff x).mp hx).le
    have hval : ‖ppw κ v x - ppw κ v₀ x‖ ≤ κ * ‖v - v₀‖ := by
      simp only [ppw_apply]
      have h1 : Complex.I * (κ : ℂ) * (⟪v, x⟫_ℝ : ℂ) = ((κ * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : Complex.I * (κ : ℂ) * (⟪v₀, x⟫_ℝ : ℂ) =
          ((κ * ⟪v₀, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2]
      refine le_trans (norm_exp_ofReal_mul_I_sub_le _ _) ?_
      rw [← mul_sub, ← inner_sub_left, abs_mul, abs_of_pos hκ]
      calc κ * |⟪v - v₀, x⟫_ℝ|
          ≤ κ * (‖v - v₀‖ * ‖x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hκ.le
        _ ≤ κ * (‖v - v₀‖ * 1) := by gcongr
        _ = κ * ‖v - v₀‖ := by rw [mul_one]
    have hpart : ∀ i : Fin n,
        ‖coordPartial i (ppw κ v - ppw κ v₀) x‖ ≤ κ * (1 + κ) * ‖v - v₀‖ := by
      intro i
      rw [coordPartial_sub i ((contDiff_ppw κ v).differentiable (by simp) x)
        ((contDiff_ppw κ v₀).differentiable (by simp) x), coordPartial_ppw, coordPartial_ppw]
      have hsplit : Complex.I * (κ : ℂ) * (v i : ℂ) * ppw κ v x -
          Complex.I * (κ : ℂ) * (v₀ i : ℂ) * ppw κ v₀ x =
          Complex.I * (κ : ℂ) * (((v i - v₀ i : ℝ) : ℂ) * ppw κ v x +
            (v₀ i : ℂ) * (ppw κ v x - ppw κ v₀ x)) := by push_cast; ring
      rw [hsplit, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hκ.le]
      have hcoord : |v i - v₀ i| ≤ ‖v - v₀‖ := by
        have := PiLp.norm_apply_le (v - v₀) i
        simpa [Real.norm_eq_abs] using this
      have hv0i : |v₀ i| ≤ 1 := by
        have := PiLp.norm_apply_le v₀ i
        simpa [Real.norm_eq_abs, (mem_unitSphere_iff v₀).mp hv₀] using this
      have htri : ‖((v i - v₀ i : ℝ) : ℂ) * ppw κ v x + (v₀ i : ℂ) * (ppw κ v x - ppw κ v₀ x)‖ ≤
          (1 + κ) * ‖v - v₀‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul, norm_ppw, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have h2 : |v₀ i| * ‖ppw κ v x - ppw κ v₀ x‖ ≤ 1 * (κ * ‖v - v₀‖) :=
          mul_le_mul hv0i hval (norm_nonneg _) zero_le_one
        linarith
      calc κ * ‖((v i - v₀ i : ℝ) : ℂ) * ppw κ v x + (v₀ i : ℂ) * (ppw κ v x - ppw κ v₀ x)‖
          ≤ κ * ((1 + κ) * ‖v - v₀‖) := mul_le_mul_of_nonneg_left htri hκ.le
        _ = κ * (1 + κ) * ‖v - v₀‖ := by ring
    rw [h1PointwiseNormSq_def]
    have hval_sq : ‖(ppw κ v - ppw κ v₀) x‖ ^ 2 ≤ κ ^ 2 * ‖v - v₀‖ ^ 2 := by
      have : (κ * ‖v - v₀‖) ^ 2 = κ ^ 2 * ‖v - v₀‖ ^ 2 := by ring
      rw [Pi.sub_apply, ← this]
      exact pow_le_pow_left₀ (norm_nonneg _) hval 2
    have hsum_sq : ∑ i : Fin n, ‖coordPartial i (ppw κ v - ppw κ v₀) x‖ ^ 2 ≤
        (n : ℝ) * (κ * (1 + κ)) ^ 2 * ‖v - v₀‖ ^ 2 := by
      calc ∑ i : Fin n, ‖coordPartial i (ppw κ v - ppw κ v₀) x‖ ^ 2
          ≤ ∑ _ : Fin n, (κ * (1 + κ) * ‖v - v₀‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpart i) 2
        _ = (n : ℝ) * (κ * (1 + κ)) ^ 2 * ‖v - v₀‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  rw [h1BallNorm_def, h1BallNormSq_def]
  have hcd_diff : ContDiff ℝ 1 (ppw κ v - ppw κ v₀) :=
    ((contDiff_ppw κ v).sub (contDiff_ppw κ v₀)).of_le (by simp)
  have hint := setIntegral_mono_on
    (integrableOn_unitBall_of_continuous (continuous_h1PointwiseNormSq hcd_diff))
    (integrableOn_unitBall_of_continuous continuous_const)
    (by rw [unitBall_def]; exact measurableSet_ball) hpt
  rw [setIntegral_const, smul_eq_mul] at hint
  have h1 : Real.sqrt (∫ x in unitBall n, h1PointwiseNormSq (ppw κ v - ppw κ v₀) x) ≤
      Real.sqrt (((κ ^ 2 + (n : ℝ) * (κ * (1 + κ)) ^ 2) * volume.real (unitBall n)) *
        ‖v - v₀‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    linarith
  refine le_trans h1 ?_
  rw [Real.sqrt_mul (by
      have : 0 ≤ volume.real (unitBall n) := ENNReal.toReal_nonneg
      positivity), Real.sqrt_sq (norm_nonneg _)]

private lemma h1BallNorm_zero {n : ℕ} :
    h1BallNorm (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  have h := h1BallNorm_const_mul (0 : ℂ) (0 : EuclideanSpace ℝ (Fin n) → ℂ)
  have heq : (fun x ↦ (0 : ℂ) * (0 : EuclideanSpace ℝ (Fin n) → ℂ) x) = 0 := by ext x; simp
  rwa [heq, norm_zero, zero_mul] at h

/-- Strengthened counterexample to the unscaled arbitrary-$P$ quantifier order with pairwise
distinct propagation directions: for $n \in \{2, 3\}$, $\kappa > 0$, $M > 0$, whenever a $C^1$
target $u$ admits a finite PPW approximation with strict accuracy $< \delta$, there exists a
finite PPW approximation using pairwise distinct directions on $\mathbb{S}^{n-1}$ with accuracy
$\le \delta$ and $\|\boldsymbol{\mu}\|_{\mathbb{C}^P} < M$. -/
theorem thm_PPW_unscaled_arbitrary_P_counterexample_injective {n : ℕ} (hn : n ∈ ({2, 3} : Set ℕ))
    {κ δ M : ℝ} (hκ : 0 < κ) (hM : 0 < M)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (hu : ContDiff ℝ 1 u)
    (P₀ : ℕ) (μ₀ : Fin P₀ → ℂ) (d₀ : Fin P₀ → EuclideanSpace ℝ (Fin n))
    (hd₀ : ∀ p, d₀ p ∈ unitSphere n) (happrox : h1BallNorm (u - ppwCombo κ P₀ μ₀ d₀) < δ) :
    ∃ (P : ℕ) (μ : Fin P → ℂ) (d : Fin P → EuclideanSpace ℝ (Fin n)),
      (∀ p, d p ∈ unitSphere n) ∧
      Function.Injective d ∧
      h1BallNorm (u - ppwCombo κ P μ d) ≤ δ ∧
      coeffNorm P μ < M := by
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> omega
  rcases exists_nat_gt (coeffNorm P₀ μ₀ ^ 2 / M ^ 2) with ⟨K₀, hK₀⟩
  let K : ℕ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hK_gt : coeffNorm P₀ μ₀ ^ 2 / M ^ 2 < (K : ℝ) :=
    lt_of_lt_of_le hK₀ (Nat.cast_le.mpr (le_max_left K₀ 1))
  let P : ℕ := P₀ * K
  let μ : Fin P → ℂ := fun q ↦ (K : ℂ)⁻¹ * μ₀ (finProdFinEquiv.symm q).1
  let d_base : Fin P → EuclideanSpace ℝ (Fin n) := fun q ↦ d₀ (finProdFinEquiv.symm q).1
  have hgap : 0 < δ - h1BallNorm (u - ppwCombo κ P₀ μ₀ d₀) := sub_pos.mpr happrox
  let L : ℝ := Real.sqrt ((κ ^ 2 + (n : ℝ) * (κ * (1 + κ)) ^ 2) * volume.real (unitBall n)) + 1
  have hL_pos : 0 < L := by positivity
  let S_μ : ℝ := (∑ q : Fin P, ‖μ q‖) + 1
  have hS_pos : 0 < S_μ := by
    have : 0 ≤ ∑ q : Fin P, ‖μ q‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let ε : ℝ := (δ - h1BallNorm (u - ppwCombo κ P₀ μ₀ d₀)) / (S_μ * L)
  have hε_pos : 0 < ε := div_pos hgap (mul_pos hS_pos hL_pos)
  have hchoose : ∀ (m : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i, f i ∈ unitSphere n) →
      ∃ g : Fin m → EuclideanSpace ℝ (Fin n),
        (∀ i, g i ∈ unitSphere n) ∧ Function.Injective g ∧ (∀ i, ‖g i - f i‖ ≤ ε) := by
    intro m
    induction m with
    | zero =>
      intro f _
      exact ⟨f, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro f hf
      rcases ih (fun i : Fin m ↦ f i.castSucc) (fun i ↦ hf i.castSucc) with
        ⟨g₀, hg₀_sph, hg₀_inj, hg₀_close⟩
      let v := f (Fin.last m)
      have hv : v ∈ unitSphere n := hf (Fin.last m)
      rcases exists_orthog_unit_vec hn2 v with ⟨w, hw_sph, hvw⟩
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.cos t • v + Real.sin t • w
      have hγ_sph : ∀ t, γ t ∈ unitSphere n := fun t ↦ by
        rw [mem_unitSphere_iff]
        have hsq : ‖γ t‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            (mem_unitSphere_iff v).mp hv, (mem_unitSphere_iff w).mp hw_sph, mul_one, mul_one,
            inner_smul_left, inner_smul_right, hvw, mul_zero, mul_zero, mul_zero, add_zero,
            sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (γ t)]
      have hγ_close : ∀ t, 0 < t → t ≤ min (ε / 2) (Real.pi / 2) → ‖γ t - v‖ ≤ ε := by
        intro t ht0 ht1
        have h1 : γ t - v = (Real.cos t - 1) • v + Real.sin t • w := by
          simp only [γ, sub_smul, one_smul]; abel
        rw [h1]
        have htri : ‖(Real.cos t - 1) • v + Real.sin t • w‖ ≤
            |Real.cos t - 1| + |Real.sin t| := by
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            (mem_unitSphere_iff v).mp hv, (mem_unitSphere_iff w).mp hw_sph, mul_one, mul_one]
        have hsin : |Real.sin t| ≤ t := by
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le
            (le_trans (le_trans ht1 (min_le_right _ _)) (by linarith [Real.pi_pos])))]
          exact Real.sin_le ht0.le
        have hcos : |Real.cos t - 1| ≤ t := by
          have hle1 : Real.cos t ≤ 1 := Real.cos_le_one t
          rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
          by_cases ht2 : t ≤ 2
          · nlinarith [one_sub_cos_le_half_sq t]
          · linarith [Real.neg_one_le_cos t]
        have ht_eps : t ≤ ε / 2 := le_trans ht1 (min_le_left _ _)
        linarith
      have hγ_inj : Set.InjOn γ (Set.Ioo 0 (min (ε / 2) (Real.pi / 2))) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : ⟪γ t₁, w⟫_ℝ = Real.sin t₁ := by
          simp only [γ, inner_add_left, inner_smul_left, hvw, mul_zero,
            zero_add, real_inner_self_eq_norm_sq, (mem_unitSphere_iff w).mp hw_sph, one_pow,
            mul_one, conj_trivial]
        have h2 : ⟪γ t₂, w⟫_ℝ = Real.sin t₂ := by
          simp only [γ, inner_add_left, inner_smul_left, hvw, mul_zero,
            zero_add, real_inner_self_eq_norm_sq, (mem_unitSphere_iff w).mp hw_sph, one_pow,
            mul_one, conj_trivial]
        have hsin_eq : Real.sin t₁ = Real.sin t₂ := by rw [← h1, ← h2, heq]
        have hmem1 : t₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [ht₁.1, Real.pi_pos], le_trans ht₁.2.le (min_le_right _ _)⟩
        have hmem2 : t₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [ht₂.1, Real.pi_pos], le_trans ht₂.2.le (min_le_right _ _)⟩
        exact Real.injOn_sin hmem1 hmem2 hsin_eq
      have hIoo_inf : (Set.Ioo (0 : ℝ) (min (ε / 2) (Real.pi / 2))).Infinite :=
        Set.Ioo_infinite (lt_min (half_pos hε_pos) (half_pos Real.pi_pos))
      have himg_inf : (γ '' Set.Ioo (0 : ℝ) (min (ε / 2) (Real.pi / 2))).Infinite :=
        hIoo_inf.image hγ_inj
      have hfin : (Set.range g₀).Finite := Set.finite_range g₀
      rcases (himg_inf.sdiff hfin).nonempty with ⟨y, ⟨t, ht_mem, rfl⟩, hy_not⟩
      let g : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := Fin.snoc g₀ (γ t)
      refine ⟨g, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [g] using hγ_sph t
        · simpa [g] using hg₀_sph j
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
          intro hij
        · rfl
        · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (hy_not ⟨j', hij.symm⟩).elim
        · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (hy_not ⟨i', hij⟩).elim
        · simp only [g, Fin.snoc_castSucc] at hij
          rw [hg₀_inj hij]
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [g, v] using hγ_close t ht_mem.1 ht_mem.2.le
        · simpa [g] using hg₀_close j
  rcases hchoose P d_base (fun q ↦ hd₀ _) with ⟨d, hd_sph, hd_inj, hd_close⟩
  refine ⟨P, μ, d, hd_sph, hd_inj, ?_, ?_⟩
  · have hbase_eq : ppwCombo κ P μ d_base = ppwCombo κ P₀ μ₀ d₀ := by
      ext x
      simp only [ppwCombo_apply, μ, d_base]
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      field_simp [hKc]
    have hsplit : u - ppwCombo κ P μ d =
        (u - ppwCombo κ P₀ μ₀ d₀) + (ppwCombo κ P μ d_base - ppwCombo κ P μ d) := by
      rw [hbase_eq]; abel
    rw [hsplit]
    have hcd_a : ContDiff ℝ 1 (u - ppwCombo κ P₀ μ₀ d₀) :=
      hu.sub ((contDiff_ppwCombo κ P₀ μ₀ d₀).of_le (by simp))
    have hcd_b : ContDiff ℝ 1 (ppwCombo κ P μ d_base - ppwCombo κ P μ d) :=
      ((contDiff_ppwCombo κ P μ d_base).sub (contDiff_ppwCombo κ P μ d)).of_le (by simp)
    have htri := h1BallNorm_add_le hcd_a hcd_b
    have hpert : h1BallNorm (ppwCombo κ P μ d_base - ppwCombo κ P μ d) ≤
        δ - h1BallNorm (u - ppwCombo κ P₀ μ₀ d₀) := by
      have hsum_norm : ∀ (s : Finset (Fin P)),
          h1BallNorm (fun x ↦ ∑ q ∈ s, μ q * (ppw κ (d_base q) x - ppw κ (d q) x)) ≤
            ∑ q ∈ s, ‖μ q‖ * h1BallNorm (ppw κ (d_base q) - ppw κ (d q)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 : (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℂ)) = 0 := rfl
          rw [h0, h1BallNorm_zero]
        | cons q s hq ih =>
          simp only [Finset.sum_cons]
          have hcd1 : ContDiff ℝ 1 (fun x ↦ μ q * (ppw κ (d_base q) - ppw κ (d q)) x) :=
            (contDiff_const.mul ((contDiff_ppw κ (d_base q)).sub (contDiff_ppw κ (d q)))).of_le
              (by simp)
          have hcd2 : ContDiff ℝ 1
              (fun x ↦ ∑ r ∈ s, μ r * (ppw κ (d_base r) x - ppw κ (d r) x)) :=
            (ContDiff.sum fun r _ ↦
              contDiff_const.mul ((contDiff_ppw κ (d_base r)).sub (contDiff_ppw κ (d r)))).of_le
                (by simp)
          have hstep := h1BallNorm_add_le hcd1 hcd2
          have hmul := h1BallNorm_const_mul (μ q) (ppw κ (d_base q) - ppw κ (d q))
          have hfun_eq : (fun x ↦ μ q * (ppw κ (d_base q) x - ppw κ (d q) x) +
              ∑ r ∈ s, μ r * (ppw κ (d_base r) x - ppw κ (d r) x)) =
              (fun x ↦ μ q * (ppw κ (d_base q) - ppw κ (d q)) x) +
              (fun x ↦ ∑ r ∈ s, μ r * (ppw κ (d_base r) x - ppw κ (d r) x)) := rfl
          rw [hfun_eq]
          linarith
      have hdiff_eq : ppwCombo κ P μ d_base - ppwCombo κ P μ d =
          fun x ↦ ∑ q : Fin P, μ q * (ppw κ (d_base q) x - ppw κ (d q) x) := by
        ext x; simp [ppwCombo_apply, ← Finset.sum_sub_distrib, mul_sub]
      rw [hdiff_eq]
      refine le_trans (hsum_norm Finset.univ) ?_
      have hterm : ∀ q : Fin P,
          ‖μ q‖ * h1BallNorm (ppw κ (d_base q) - ppw κ (d q)) ≤ ‖μ q‖ * (L * ε) := by
        intro q
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hlip := h1BallNorm_ppw_sub_le (v := d_base q) hκ (hd_sph q)
        have hsym : ‖d_base q - d q‖ = ‖d q - d_base q‖ := norm_sub_rev _ _
        rw [hsym] at hlip
        calc h1BallNorm (ppw κ (d_base q) - ppw κ (d q))
            ≤ (L - 1) * ‖d q - d_base q‖ := by simpa [L] using hlip
          _ ≤ L * ε := by
              have hnn : 0 ≤ L - 1 := by simp only [L, add_sub_cancel_right]; positivity
              nlinarith [hd_close q, norm_nonneg (d q - d_base q)]
      calc ∑ q : Fin P, ‖μ q‖ * h1BallNorm (ppw κ (d_base q) - ppw κ (d q))
          ≤ ∑ q : Fin P, ‖μ q‖ * (L * ε) := Finset.sum_le_sum fun q _ ↦ hterm q
        _ = (∑ q : Fin P, ‖μ q‖) * (L * ε) := by rw [← Finset.sum_mul]
        _ ≤ S_μ * (L * ε) := mul_le_mul_of_nonneg_right (by simp [S_μ]) (by positivity)
        _ = δ - h1BallNorm (u - ppwCombo κ P₀ μ₀ d₀) := by
            simp only [ε]; field_simp [hS_pos.ne', hL_pos.ne']
    linarith
  · rw [coeffNorm_def]
    have hsum : ∑ q : Fin P, ‖μ q‖ ^ 2 = (K : ℝ)⁻¹ * ∑ p : Fin P₀, ‖μ₀ p‖ ^ 2 := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [μ, Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul, norm_inv,
        Complex.norm_natCast, mul_pow]
      have hK_ne : (K : ℝ) ≠ 0 := hK_real.ne'
      calc ∑ p : Fin P₀, ∑ _ : Fin K, ((K : ℝ)⁻¹ ^ 2 * ‖μ₀ p‖ ^ 2)
          = ∑ p : Fin P₀, (K : ℝ) * ((K : ℝ)⁻¹ ^ 2 * ‖μ₀ p‖ ^ 2) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (K : ℝ)⁻¹ * ∑ p : Fin P₀, ‖μ₀ p‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            field_simp [hK_ne]
    rw [hsum]
    have hsum_eq : ∑ p : Fin P₀, ‖μ₀ p‖ ^ 2 = coeffNorm P₀ μ₀ ^ 2 := by
      rw [coeffNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hsum_eq, Real.sqrt_lt' hM]
    have hmul : coeffNorm P₀ μ₀ ^ 2 < (K : ℝ) * M ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hM)).mp hK_gt
    rw [inv_mul_lt_iff₀ hK_real]
    linarith

/-! ## §3. Non-Vacuity Witness -/

/-- Non-vacuity witness for Theorem 1 and its counterexample: for $n \in \{2, 3\}$, $\kappa = 1$,
$\delta = 1/2$, and $M = 2$, there exists a smooth normalized global Helmholtz solution $u$ on
$\mathbb{R}^n$ that is exactly represented by a single PPW ($P_0 = 1$) and hence admits an
arbitrary-$P$ PPW approximation with pairwise distinct directions on $\mathbb{S}^{n-1}$, error
$\le 1/2$, and unscaled Euclidean coefficient norm $\|\boldsymbol{\mu}\|_{\mathbb{C}^P} < 2$. -/
theorem thm_PPW_hypotheses_nonvacuous {n : ℕ} (hn : n ∈ ({2, 3} : Set ℕ)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      IsHelmholtzSolution (1 : ℝ) u ∧ h1BallNorm u = 1 ∧
      (∃ (P₀ : ℕ) (μ₀ : Fin P₀ → ℂ) (d₀ : Fin P₀ → EuclideanSpace ℝ (Fin n)),
        (∀ p, d₀ p ∈ unitSphere n) ∧
        h1BallNorm (u - ppwCombo (1 : ℝ) P₀ μ₀ d₀) ≤ (1 / 2 : ℝ)) ∧
      (∃ (P : ℕ) (μ : Fin P → ℂ) (d : Fin P → EuclideanSpace ℝ (Fin n)),
        (∀ p, d p ∈ unitSphere n) ∧ Function.Injective d ∧
        h1BallNorm (u - ppwCombo (1 : ℝ) P μ d) ≤ (1 / 2 : ℝ) ∧
        coeffNorm P μ < (2 : ℝ)) := by
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> omega
  let d_init : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hd_init : d_init ∈ unitSphere n := by
    rw [mem_unitSphere_iff, PiLp.norm_single]; simp
  have hpos : 0 < h1BallNorm (ppw 1 d_init) := h1BallNorm_ppw_pos 1 hd_init
  let c : ℂ := ((h1BallNorm (ppw 1 d_init) : ℝ) : ℂ)⁻¹
  let u : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ c * ppw 1 d_init x
  have hu_sol : IsHelmholtzSolution 1 u :=
    isHelmholtzSolution_const_mul c (isHelmholtzSolution_ppw 1 hd_init)
  have hu_norm : h1BallNorm u = 1 := by
    rw [h1BallNorm_const_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have hexact : u - ppwCombo 1 1 (fun _ ↦ c) (fun _ ↦ d_init) = 0 := by
    ext x; simp [u, ppwCombo_apply]
  have hzero_err : h1BallNorm (u - ppwCombo 1 1 (fun _ ↦ c) (fun _ ↦ d_init)) = 0 := by
    rw [hexact, h1BallNorm_zero]
  have hlt : h1BallNorm (u - ppwCombo 1 1 (fun _ ↦ c) (fun _ ↦ d_init)) < (1 / 2 : ℝ) := by
    rw [hzero_err]; norm_num
  have hu_cd1 : ContDiff ℝ 1 u :=
    ((isHelmholtzSolution_iff 1 u).mp hu_sol).1.of_le (by simp)
  refine ⟨u, hu_sol, hu_norm, ⟨1, fun _ ↦ c, fun _ ↦ d_init, fun _ ↦ hd_init, hlt.le⟩, ?_⟩
  exact thm_PPW_unscaled_arbitrary_P_counterexample_injective hn zero_lt_one
    (by norm_num : (0 : ℝ) < 2) u hu_cd1 1 (fun _ ↦ c) (fun _ ↦ d_init) (fun _ ↦ hd_init) hlt

end Papers.arxiv_2604_18175
