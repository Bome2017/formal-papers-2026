module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Papers.arxiv_2608_25743.Optimization
public import Papers.arxiv_2608_25743.CoveringNumbers
public import Papers.arxiv_2608_25743.RiskDecomposition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gradient Descent Steps 1, 2, 7 and Polynomial Iteration Bound (Remark 1)

This module formalizes the deterministic optimization steps for Theorems 1 and 2, together with
Remark 1 (`alg2StopTime` polynomial upper bound), from Sections 3
and 5.4 of Kohler, Krzyżak, and Molinero Römer (`arXiv:2608.25743v1`):

- **Step 1 (`step1_armijo_accept_all`)**: on `goodSampleEvent Y β` (assuming `|Y_i| ≤ β_n`),
  whenever the logarithmic threshold holds, every Algorithm 2 step `s < alg2StopTime` satisfies the
  Armijo sufficient-decrease inequality (`armijoAccept`).
- **Step 2 (`step2_norm_sub_le`, `step2_isWeightBounded_gdIterate`)**: along the entire Algorithm 2
  trajectory `s ≤ alg2StopTime`, `‖gdIterate mask X Y w0 s - pruneProj mask w0‖ ≤ 2 * β_n`, so
  `evalNet (gdIterate mask X Y w0 (alg2StopTime mask X Y w0))` belongs to
  `maskedBoundedNetClass mask (A_n + 2 * β_n) (B + 2 * β_n) (2 * β_n * r_n)`.
- **Step 7 (`step7_riskTerm4_le`)**: applying `le11_optimization_error_le` and
  `le6_prunedEvalNet_gradient_lipschitz` to any target weight vector `wStar` sharing the inner
  weights of `pruneProj mask w0`, bounds `riskTerm4` in terms of the empirical risk excess of
  `wStar`, the quadratic parameter excess `‖wStar - pruneProj mask w0‖^2`, the initial empirical
  risk `F_n(pruneProj mask w0)`, and the bad-sample remainder on `(goodSampleEvent Y β)ᶜ`.
- **Remark 1 (`alg2StopTime_le_bound`)**: polynomial upper bound on `alg2StopTime` from the lower
  bound `alg2StepSize ≥ min (1 / n) (lambdaMin / 2)`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 3, Remark 1 (lines 1222–1227): `alg2StopTime_le_bound`.
- Section 5.4, Step 1 (lines 3997–4157) and Step 2 (lines 4159–4166): `step12_armijo_and_path`,
  `step1_armijo_accept_all`, `step2_norm_sub_le`, `step2_isWeightBounded_gdIterate`.
- Section 5.4, Step 7 (lines 4516–4642) and Section 5.8, Step 7 (lines 5320–5447):
  `step7_riskTerm4_le`.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25743

section CoordinateHelpers

private lemma abs_weightCoord_le_norm {d L r_n : ℕ} (v : WeightVec d L r_n)
    (e : WeightIdx d L r_n) : |v e| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v e

private lemma sum_sq_outputW_le_norm_sq {d L r_n : ℕ} (v : WeightVec d L r_n) :
    ∑ k : Fin r_n, (v (.outputW k)) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : WeightIdx d L r_n ↦ ℝ)]
  simp only [Real.norm_eq_abs, sq_abs]
  have hinj : Function.Injective (WeightIdx.outputW (d := d) (L := L) (r := r_n)) := by
    intro a b h
    cases h
    rfl
  calc ∑ k : Fin r_n, (v (.outputW k)) ^ 2
      = ∑ e ∈ Finset.univ.image (WeightIdx.outputW (d := d) (L := L) (r := r_n)), (v e) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    _ ≤ ∑ e : WeightIdx d L r_n, (v e) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private lemma sum_abs_outputW_le_of_sum_sq {d L r_n : ℕ} (v : WeightVec d L r_n) {γ : ℝ}
    (hγ : 0 ≤ γ) (hsq : ∑ k : Fin r_n, (v (.outputW k)) ^ 2 ≤ γ ^ 2) :
    ∑ k : Fin r_n, |v (.outputW k)| ≤ (r_n : ℝ) * γ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r_n))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ |v (.outputW k)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hr_sq : (r_n : ℝ) ≤ (r_n : ℝ) ^ 2 := by
    cases r_n with
    | zero => simp
    | succ m =>
      exact_mod_cast (by nlinarith : m + 1 ≤ (m + 1) ^ 2)
  have hbound : (∑ k : Fin r_n, |v (.outputW k)|) ^ 2 ≤ ((r_n : ℝ) * γ) ^ 2 := by
    calc (∑ k : Fin r_n, |v (.outputW k)|) ^ 2
        ≤ (r_n : ℝ) * ∑ k : Fin r_n, (v (.outputW k)) ^ 2 := hcs
      _ ≤ (r_n : ℝ) * γ ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg r_n)
      _ ≤ (r_n : ℝ) ^ 2 * γ ^ 2 := mul_le_mul_of_nonneg_right hr_sq (sq_nonneg γ)
      _ = ((r_n : ℝ) * γ) ^ 2 := by ring
  exact le_of_sq_le_sq hbound (mul_nonneg (Nat.cast_nonneg r_n) hγ)

private lemma r_n_three_halves_eq_mul_sqrt (r_n : ℕ) :
    (r_n : ℝ) ^ ((3 : ℝ) / 2) = (r_n : ℝ) * Real.sqrt (r_n : ℝ) := by
  have hr0 : (0 : ℝ) ≤ r_n := Nat.cast_nonneg r_n
  rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num]
  rcases eq_or_lt_of_le hr0 with h0 | hpos
  · rw [← h0, Real.zero_rpow (by norm_num), Real.sqrt_zero, zero_mul]
  · rw [Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma evalNet_zero_of_isZeroOutputInit {d L r_n : ℕ} {w0 : WeightVec d L r_n}
    (hw0 : IsZeroOutputInit w0) (mask : PruneMask L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    evalNet (pruneProj mask w0) x = 0 := by
  by_cases hL : L = 0
  · simp [evalNet_def, hL]
  · rw [evalNet_eq_sum (Nat.pos_of_ne_zero hL)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [pruneProj_apply, hw0 k]

private lemma prunedEmpiricalRisk_zero_init_le {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) {w0 : WeightVec d L r_n}
    (hw0 : IsZeroOutputInit w0) {β : ℝ} (_hβ : 0 ≤ β) (hY : ∀ i : Fin n, |Y i| ≤ β) :
    prunedEmpiricalRisk mask X Y (pruneProj mask w0) ≤ β ^ 2 := by
  rw [prunedEmpiricalRisk_def, pruneProj_idempotent, empiricalRisk_def]
  have hterm : ∀ i : Fin n, (evalNet (pruneProj mask w0) (X i) - Y i) ^ 2 ≤ β ^ 2 := fun i ↦ by
    rw [evalNet_zero_of_isZeroOutputInit hw0 mask (X i), zero_sub, neg_sq, ← sq_abs (Y i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hY i) 2
  have hsum : ∑ i : Fin n, (evalNet (pruneProj mask w0) (X i) - Y i) ^ 2 ≤ (n : ℝ) * β ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
  have hmul : (n : ℝ)⁻¹ * ∑ i : Fin n, (evalNet (pruneProj mask w0) (X i) - Y i) ^ 2 ≤
      (n : ℝ)⁻¹ * ((n : ℝ) * β ^ 2) :=
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine hmul.trans ?_
  cases n with
  | zero => simp [sq_nonneg β]
  | succ m =>
    have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

private lemma hiddenW_le_of_norm_sub_le {d L r_n : ℕ} {mask : PruneMask L r_n}
    {w0 w : WeightVec d L r_n} {B R : ℝ}
    (hw0 : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w0 (.hiddenW l i k)| ≤ B)
    (hB : 0 ≤ B) (hnorm : ‖w - pruneProj mask w0‖ ≤ R)
    (l : Fin (L - 1)) (i k : Fin r_n) :
    |w (.hiddenW l i k)| ≤ B + R := by
  have hbase : |(pruneProj mask w0) (.hiddenW l i k)| ≤ B := by
    rw [pruneProj_apply]
    split_ifs
    · exact hw0 l i k
    · simpa only [abs_zero] using hB
  have hdiff : |w (.hiddenW l i k) - (pruneProj mask w0) (.hiddenW l i k)| ≤ R :=
    (abs_weightCoord_le_norm (w - pruneProj mask w0) (.hiddenW l i k)).trans hnorm
  have htri : |w (.hiddenW l i k)| ≤
      |w (.hiddenW l i k) - (pruneProj mask w0) (.hiddenW l i k)| +
        |(pruneProj mask w0) (.hiddenW l i k)| := by
    simpa [sub_add_cancel] using
      abs_add_le (w (.hiddenW l i k) - (pruneProj mask w0) (.hiddenW l i k))
        ((pruneProj mask w0) (.hiddenW l i k))
  linarith

private lemma outputW_sum_sq_le_of_norm_sub_le {d L r_n : ℕ} {mask : PruneMask L r_n}
    {w0 w : WeightVec d L r_n} (hw0 : IsZeroOutputInit w0) {R : ℝ} (_hR : 0 ≤ R)
    (hnorm : ‖w - pruneProj mask w0‖ ≤ R) :
    ∑ k : Fin r_n, (w (.outputW k)) ^ 2 ≤ R ^ 2 := by
  have heq : ∀ k : Fin r_n, w (.outputW k) = (w - pruneProj mask w0) (.outputW k) := fun k ↦ by
    simp [PiLp.sub_apply, pruneProj_apply, hw0 k]
  simp_rw [heq]
  exact (sum_sq_outputW_le_norm_sq _).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

private lemma prunedEmpiricalRisk_quadratic_descent_ftc {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n)
    {lam M : ℝ} (hlam : 0 ≤ lam)
    (hlip : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient (prunedEmpiricalRisk mask X Y)
          (w + τ • ((-lam) • gradient (prunedEmpiricalRisk mask X Y) w)) -
        gradient (prunedEmpiricalRisk mask X Y) w‖ ≤
        M * ‖τ • ((-lam) • gradient (prunedEmpiricalRisk mask X Y) w)‖) :
    let g := gradient (prunedEmpiricalRisk mask X Y) w
    prunedEmpiricalRisk mask X Y (w - lam • g) - prunedEmpiricalRisk mask X Y w ≤
      (M * lam / 2 - 1) * lam * ‖g‖ ^ 2 := by
  intro g
  set v : WeightVec d L r_n := (-lam) • g
  let H : ℝ → ℝ := fun τ ↦ prunedEmpiricalRisk mask X Y (w + τ • v)
  let gradF : WeightVec d L r_n → WeightVec d L r_n :=
    fun u ↦ gradient (prunedEmpiricalRisk mask X Y) u
  have hderiv : ∀ τ : ℝ, HasDerivAt H ⟪gradF (w + τ • v), v⟫_ℝ τ := fun τ ↦ by
    have hf := ((contDiff_prunedEmpiricalRisk (d := d) (L := L) (r_n := r_n) mask X
      Y).differentiable (by simp) (w + τ • v)).hasGradientAt
    have hline : HasDerivAt (fun t : ℝ ↦ w + t • v) v τ := by
      simpa using ((hasDerivAt_id τ).smul_const v).const_add w
    have hcomp := hf.hasFDerivAt.comp_hasDerivAt τ hline
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hcont_grad : Continuous gradF := by
    have hfderiv_cont : Continuous (fderiv ℝ (prunedEmpiricalRisk mask X Y)) :=
      (contDiff_prunedEmpiricalRisk mask X Y).continuous_fderiv (by simp)
    exact (InnerProductSpace.toDual ℝ (WeightVec d L r_n)).symm.continuous.comp hfderiv_cont
  have hcont_integrand : Continuous fun τ : ℝ ↦ ⟪gradF (w + τ • v), v⟫_ℝ :=
    (hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hftc : (∫ τ in (0 : ℝ)..1, ⟪gradF (w + τ • v), v⟫_ℝ) = H 1 - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
      (hcont_integrand.intervalIntegrable 0 1)
  have hH1 : H 1 = prunedEmpiricalRisk mask X Y (w - lam • g) := by
    simp [H, v, neg_smul, sub_eq_add_neg]
  have hH0 : H 0 = prunedEmpiricalRisk mask X Y w := by simp [H]
  have heq : prunedEmpiricalRisk mask X Y (w - lam • g) - prunedEmpiricalRisk mask X Y w =
      (∫ τ in (0 : ℝ)..1, ⟪gradF (w + τ • v) - gradF w, v⟫_ℝ) + ⟪gradF w, v⟫_ℝ := by
    rw [← hH1, ← hH0, ← hftc]
    have hconst : ⟪gradF w, v⟫_ℝ = ∫ _ in (0 : ℝ)..1, ⟪gradF w, v⟫_ℝ := by simp
    have hsub : (∫ τ in (0 : ℝ)..1, ⟪gradF (w + τ • v), v⟫_ℝ) -
          ∫ _ in (0 : ℝ)..1, ⟪gradF w, v⟫_ℝ =
        ∫ τ in (0 : ℝ)..1, ⟪gradF (w + τ • v) - gradF w, v⟫_ℝ := by
      rw [← intervalIntegral.integral_sub (hcont_integrand.intervalIntegrable 0 1)
        intervalIntegrable_const]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp [inner_sub_left]
    linarith
  have hbd_int : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ⟪gradF (w + τ • v) - gradF w, v⟫_ℝ ≤ (M * ‖v‖ ^ 2) * τ := fun τ hτ_cc ↦ by
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (gradF (w + τ • v) - gradF w) v
    have hle1 : ⟪gradF (w + τ • v) - gradF w, v⟫_ℝ ≤ ‖gradF (w + τ • v) - gradF w‖ * ‖v‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hcs)
    have hτ_norm : ‖τ • v‖ = τ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hτ_cc.1]
    have h2 : ‖gradF (w + τ • v) - gradF w‖ ≤ M * (τ * ‖v‖) := by
      simpa only [gradF, v, hτ_norm] using hlip τ hτ_cc
    calc ⟪gradF (w + τ • v) - gradF w, v⟫_ℝ
        ≤ ‖gradF (w + τ • v) - gradF w‖ * ‖v‖ := hle1
      _ ≤ (M * (τ * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = (M * ‖v‖ ^ 2) * τ := by ring
  have hcont_sub : Continuous fun τ : ℝ ↦ ⟪gradF (w + τ • v) - gradF w, v⟫_ℝ :=
    ((hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).inner continuous_const
  have hint_le : ∫ τ in (0 : ℝ)..1, ⟪gradF (w + τ • v) - gradF w, v⟫_ℝ ≤
      ∫ τ in (0 : ℝ)..1, (M * ‖v‖ ^ 2) * τ :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_sub.intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hbd_int
  have hint_s : (∫ τ in (0 : ℝ)..1, τ) = 1 / 2 := by
    have hftc_id := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun τ : ℝ ↦ τ * τ / 2) (f' := fun τ : ℝ ↦ τ)
      (fun τ _ ↦ by
        have h := ((hasDerivAt_id τ).mul (hasDerivAt_id τ)).div_const 2
        convert h using 1; · funext x; rfl
        · simp only [id_eq]; ring)
      (continuous_id.intervalIntegrable 0 1)
    linarith
  have hint_rhs : ∫ τ in (0 : ℝ)..1, (M * ‖v‖ ^ 2) * τ = (M / 2) * ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, hint_s]; ring
  have hv_sq : ‖v‖ ^ 2 = lam ^ 2 * ‖g‖ ^ 2 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam, mul_pow]
  have hinner_val : ⟪gradF w, v⟫_ℝ = -lam * ‖g‖ ^ 2 := by
    dsimp [v, gradF, g]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [heq, hinner_val]
  calc (∫ τ in (0 : ℝ)..1, ⟪gradF (w + τ • v) - gradF w, v⟫_ℝ) + (-lam * ‖g‖ ^ 2)
      ≤ (M / 2) * (lam ^ 2 * ‖g‖ ^ 2) + (-lam * ‖g‖ ^ 2) :=
        add_le_add (hint_le.trans (by rw [hint_rhs, hv_sq])) le_rfl
    _ = (M * lam / 2 - 1) * lam * ‖g‖ ^ 2 := by ring

end CoordinateHelpers

/-! ### Steps 1 & 2: Armijo Acceptance and Uniform Path Bounds -/

section StepsOneAndTwo

/-- Combined deterministic optimization constant `max c14 c15` from Lemmas `le7` and `le9`. -/
noncomputable def optThresholdConst (d L r : ℕ) (a : ℝ) : ℝ :=
  if hL : 1 ≤ L then
    if ha : 1 ≤ a then
      max
        (Classical.choose (le7_prunedEmpiricalRisk_gradient_norm_le (d := d) (r := r) hL a))
        (Classical.choose (le9_prunedEmpiricalRisk_gradient_lipschitz (d := d) (r := r) hL ha))
    else 1
  else 1

theorem optThresholdConst_pos (d L r : ℕ) (a : ℝ) : 0 < optThresholdConst d L r a := by
  dsimp [optThresholdConst]
  split_ifs with hL ha
  · exact lt_max_of_lt_left
      (Classical.choose_spec
        (le7_prunedEmpiricalRisk_gradient_norm_le (d := d) (r := r) hL a)).1
  · exact zero_lt_one
  · exact zero_lt_one

private lemma optThresholdConst_ge_c14 {d L r : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 1 ≤ a) :
    Classical.choose (le7_prunedEmpiricalRisk_gradient_norm_le (d := d) (r := r) hL a) ≤
      optThresholdConst d L r a := by
  dsimp [optThresholdConst]
  simp only [hL, ha, ↓reduceDIte, le_max_left]

private lemma optThresholdConst_ge_c15 {d L r : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 1 ≤ a) :
    Classical.choose (le9_prunedEmpiricalRisk_gradient_lipschitz (d := d) (r := r) hL ha) ≤
      optThresholdConst d L r a := by
  dsimp [optThresholdConst]
  simp only [hL, ha, ↓reduceDIte, le_max_right]

/-- Inductive core of Steps 1 and 2 (, lines 3997–4166): along `t ≤ alg2StopTime`,
every earlier step `s < t` satisfies `armijoAccept` and `‖gdIterate s - pruneProj mask w0‖ ≤ 2 * β`.
-/
theorem step12_armijo_and_path {d L r r_n n : ℕ} (hL : 1 ≤ L) (_hr : 1 ≤ r) (hrn : 1 ≤ r_n)
    (hn : 2 ≤ n) {a B β : ℝ} (ha : 1 ≤ a) (hB : 1 ≤ B) (hβ : 1 ≤ β)
    {mask : PruneMask L r_n} (hmask : IsActiveBoundedBy mask r)
    {w0 : WeightVec d L r_n} (hw0_out : IsZeroOutputInit w0)
    (hw0_hid : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w0 (.hiddenW l i k)| ≤ B)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (hX : ∀ i : Fin n, X i ∈ closedCube d a) (hY : ∀ i : Fin n, |Y i| ≤ β)
    (hthresh : optThresholdConst d L r a * (B + 2 * β + 1) ^ (2 * L) * (2 * β + 1) ^ 2 ≤
      (Real.log (n : ℝ)) ^ (2 * L + 3)) :
    ∀ t : ℕ, t ≤ alg2StopTime mask X Y w0 →
      (∀ s < t, armijoAccept mask X Y (gdIterate mask X Y w0 s) (alg2StepSize mask X Y w0 s)) ∧
        ‖gdIterate mask X Y w0 t - pruneProj mask w0‖ ≤ 2 * β := by
  have hc14_spec :=
    Classical.choose_spec (le7_prunedEmpiricalRisk_gradient_norm_le (d := d) (r := r) hL a)
  have hc15_spec :=
    Classical.choose_spec (le9_prunedEmpiricalRisk_gradient_lipschitz (d := d) (r := r) hL ha)
  set c14 := Classical.choose (le7_prunedEmpiricalRisk_gradient_norm_le (d := d) (r := r) hL a)
  set c15 := Classical.choose (le9_prunedEmpiricalRisk_gradient_lipschitz (d := d) (r := r) hL ha)
  have hc14_le : c14 ≤ optThresholdConst d L r a := optThresholdConst_ge_c14 hL ha
  have hc15_le : c15 ≤ optThresholdConst d L r a := optThresholdConst_ge_c15 hL ha
  set Bn : ℝ := B + 2 * β + 1
  set γn : ℝ := 2 * β + 1
  have hBn1 : 1 ≤ Bn := by dsimp [Bn]; linarith
  have hγ1 : 1 ≤ γn := by dsimp [γn]; linarith
  have hβ_le : β ≤ (r_n : ℝ) * γn := by
    have hrn1 : (1 : ℝ) ≤ r_n := by exact_mod_cast hrn
    dsimp [γn]; nlinarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hstop := alg2StopTime_spec hrn hn mask X Y w0
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun s hs ↦ False.elim (Nat.not_lt_zero s hs), ?_⟩
    rw [gdIterate_zero, sub_self, norm_zero]
    linarith
  | succ t ih =>
    intro ht_le
    have hih := ih (Nat.le_of_lt ht_le)
    have hwt_ball : ‖gdIterate mask X Y w0 t - pruneProj mask w0‖ ≤ 2 * β := hih.2
    have hwt_out : ∑ k : Fin r_n, (gdIterate mask X Y w0 t (.outputW k)) ^ 2 ≤ γn ^ 2 := by
      refine (outputW_sum_sq_le_of_sum_sub hw0_out (by positivity : 0 ≤ 2 * β) hwt_ball).trans
        ?_
      dsimp [γn]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hwt_hid : ∀ (l : Fin (L - 1)) (i k : Fin r_n),
        |gdIterate mask X Y w0 t (.hiddenW l i k)| ≤ Bn := fun l i k ↦
      (hiddenW_le_of_norm_sub_le hw0_hid (by positivity) hwt_ball l i k).trans
        (by dsimp [Bn]; linarith)
    have hgrad_bd : ‖gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t)‖ ≤
        c14 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * γn ^ 2 * Bn ^ L :=
      hc14_spec.2 r_n n mask X Y (gdIterate mask X Y w0 t) β Bn γn hmask hBn1 hγ1 hX hY hwt_out
        hwt_hid hβ_le
    have harm_t : armijoAccept mask X Y (gdIterate mask X Y w0 t) (alg2StepSize mask X Y w0 t) := by
      rw [alg2StepSize_def]
      refine innerBacktrack_armijoAccept_of_forall hrn hn mask X Y (gdIterate mask X Y w0 t)
        fun lam hlam_pos hlam_le ↦ ?_
      have hrn_pos : (0 : ℝ) < r_n := Nat.cast_pos.mpr hrn
      have hrn_32_pos : (0 : ℝ) < (r_n : ℝ) * Real.sqrt (r_n : ℝ) := by positivity
      have hlam_grad_le : lam *
          ‖gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t)‖ ≤ 1 := by
        have h1 : lam * ‖gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t)‖ ≤
            lambdaMin L r_n n * (c14 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * γn ^ 2 * Bn ^ L) :=
          mul_le_mul hlam_le hgrad_bd (norm_nonneg _) (lambdaMin_pos hrn hn).le
        have hBn_pow : Bn ^ L ≤ Bn ^ (2 * L) := pow_le_pow_right₀ hBn1 (by omega)
        have h2 : c14 * γn ^ 2 * Bn ^ L ≤ optThresholdConst d L r a * Bn ^ (2 * L) * γn ^ 2 := by
          calc c14 * γn ^ 2 * Bn ^ L
              ≤ optThresholdConst d L r a * γn ^ 2 * Bn ^ L :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc14_le (sq_nonneg _))
                  (pow_nonneg (by linarith) L)
            _ ≤ optThresholdConst d L r a * γn ^ 2 * Bn ^ (2 * L) :=
                mul_le_mul_of_nonneg_left hBn_pow
                  (mul_nonneg (optThresholdConst_pos d L r a).le (sq_nonneg _))
            _ = optThresholdConst d L r a * Bn ^ (2 * L) * γn ^ 2 := by ring
        have h3 : lambdaMin L r_n n * (c14 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * γn ^ 2 * Bn ^ L) =
            (c14 * γn ^ 2 * Bn ^ L) / (Real.log (n : ℝ)) ^ (2 * L + 3) := by
          rw [lambdaMin_def, r_n_three_halves_eq_mul_sqrt r_n]
          field_simp [hrn_32_pos.ne', (pow_ne_zero (2 * L + 3) hlog_pos.ne')]
        refine h1.trans (h3 ▸ (div_le_one (pow_pos hlog_pos (2 * L + 3))).mpr (h2.trans hthresh))
      have hlip_tau : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ‖gradient (prunedEmpiricalRisk mask X Y)
              (gdIterate mask X Y w0 t +
                τ • ((-lam) • gradient (prunedEmpiricalRisk mask X Y)
                  (gdIterate mask X Y w0 t))) -
            gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t)‖ ≤
            (c15 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γn ^ 2) *
              ‖τ • ((-lam) • gradient (prunedEmpiricalRisk mask X Y)
                (gdIterate mask X Y w0 t))‖ := fun τ hτ ↦ by
        set u := gdIterate mask X Y w0 t +
          τ • ((-lam) • gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t))
        have hu_ball : ‖u - pruneProj mask w0‖ ≤ γn := by
          have hsub : u - pruneProj mask w0 =
              (gdIterate mask X Y w0 t - pruneProj mask w0) +
                τ • ((-lam) • gradient (prunedEmpiricalRisk mask X Y)
                  (gdIterate mask X Y w0 t)) := by
            dsimp [u]; abel
          rw [hsub]
          have htau_bd : ‖τ • ((-lam) • gradient (prunedEmpiricalRisk mask X Y)
              (gdIterate mask X Y w0 t))‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg hτ.1, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg hlam_pos.le]
            calc τ * (lam * ‖gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t)‖)
                ≤ 1 * 1 := mul_le_mul hτ.2 hlam_grad_le (by positivity) zero_le_one
              _ = 1 := mul_one 1
          exact (norm_add_le _ _).trans (by dsimp [γn]; linarith)
        have hu_out : ∑ k : Fin r_n, (u (.outputW k)) ^ 2 ≤ γn ^ 2 :=
          outputW_sum_sq_le_of_sum_sub hw0_out (by positivity) hu_ball
        have hu_hid : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |u (.hiddenW l i k)| ≤ Bn :=
          fun l i k ↦ (hiddenW_le_of_norm_sub_le hw0_hid (by positivity) hu_ball l i k).trans
            (by dsimp [Bn]; linarith)
        simpa [u, add_sub_cancel_left] using hc15_spec.2 r_n n mask X Y u
          (gdIterate mask X Y w0 t) β Bn γn hmask hBn1 hγ1 hX hY hu_out hwt_out hu_hid hwt_hid
          hβ_le
      have hftc := prunedEmpiricalRisk_quadratic_descent_ftc mask X Y (gdIterate mask X Y w0 t)
        hlam_pos.le hlip_tau
      have hcoef : (c15 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γn ^ 2) * lam ≤ 1 := by
        have hc15_nn : 0 ≤ c15 := hc15_spec.1.le
        have h1 : (c15 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γn ^ 2) * lam ≤
            (c15 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γn ^ 2) * lambdaMin L r_n n :=
          mul_le_mul_of_nonneg_left hlam_le (by positivity)
        have h2 : (c15 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γn ^ 2) *
            lambdaMin L r_n n =
            (c15 * Bn ^ (2 * L) * γn ^ 2) / (Real.log (n : ℝ)) ^ (2 * L + 3) := by
          rw [lambdaMin_def, r_n_three_halves_eq_mul_sqrt r_n]
          field_simp [hrn_32_pos.ne', (pow_ne_zero (2 * L + 3) hlog_pos.ne')]
        have h3 : c15 * Bn ^ (2 * L) * γn ^ 2 ≤ optThresholdConst d L r a * Bn ^ (2 * L) * γn ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc15_le (pow_nonneg (by linarith) (2 * L)))
            (sq_nonneg _)
        exact h1.trans (h2 ▸ (div_le_one (pow_pos hlog_pos (2 * L + 3))).mpr (h3.trans hthresh))
      have hneg_half : (c15 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γn ^ 2 * lam / 2 - 1) *
          lam * ‖gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t)‖ ^ 2 ≤
          -(lam / 2) * ‖gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t)‖ ^ 2 := by
        have hnn :
            0 ≤ lam * ‖gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t)‖ ^ 2 :=
          mul_nonneg hlam_pos.le (sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right (by linarith :
          c15 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γn ^ 2 * lam / 2 - 1 ≤ -(1 / 2)) hnn
        linarith
      rw [armijoAccept_def]
      linarith
    have harm_all : ∀ s < t + 1,
        armijoAccept mask X Y (gdIterate mask X Y w0 s) (alg2StepSize mask X Y w0 s) := by
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · exact hih.1 s hlt
      · exact harm_t
    have hpath := le13_path_length_le mask X Y (gdIterate mask X Y w0)
      (alg2StepSize mask X Y w0) (t + 1)
      (fun s hs ↦ (hstop.2.2.2 s (Finset.mem_range.mpr (hs.trans_le ht_le))).1.le)
      (fun _ _ ↦ rfl)
      (fun s hs ↦ harm_all s hs)
    have hsum_lam_le : ∑ s ∈ Finset.range (t + 1), alg2StepSize mask X Y w0 s ≤ 2 := by
      have hsub : Finset.range (t + 1) ⊆ Finset.range (alg2StopTime mask X Y w0) :=
        Finset.range_mono ht_le
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦
        (innerBacktrack_pos_and_le hrn hn mask X Y _).1.le).trans hstop.2.2.1
    have hrisk0 := prunedEmpiricalRisk_zero_init_le mask X Y hw0_out (zero_le_one.trans hβ)
      (fun i ↦ hY i)
    have hsqrt_lam : Real.sqrt (∑ s ∈ Finset.range (t + 1), alg2StepSize mask X Y w0 s) ≤
        Real.sqrt 2 := Real.sqrt_le_sqrt hsum_lam_le
    have hsqrt_risk : Real.sqrt (2 * prunedEmpiricalRisk mask X Y (gdIterate mask X Y w0 0)) ≤
        Real.sqrt 2 * β := by
      rw [gdIterate_zero]
      have h2r : 2 * prunedEmpiricalRisk mask X Y (pruneProj mask w0) ≤ 2 * β ^ 2 := by
        linarith
      exact (Real.sqrt_le_sqrt h2r).trans_eq
        (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by linarith)])
    have hnorm_t1 : ‖gdIterate mask X Y w0 (t + 1) - pruneProj mask w0‖ ≤ 2 * β := by
      rw [← gdIterate_zero mask X Y w0]
      calc ‖gdIterate mask X Y w0 (t + 1) - gdIterate mask X Y w0 0‖
          ≤ Real.sqrt (∑ s ∈ Finset.range (t + 1), alg2StepSize mask X Y w0 s) *
              Real.sqrt (2 * prunedEmpiricalRisk mask X Y (gdIterate mask X Y w0 0)) := hpath
        _ ≤ Real.sqrt 2 * (Real.sqrt 2 * β) :=
            mul_le_mul hsqrt_lam hsqrt_risk (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * β := by rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
    exact ⟨harm_all, hnorm_t1⟩
where
  outputW_sum_sq_le_of_sum_sub {d L r_n : ℕ} {mask : PruneMask L r_n}
      {w0 w : WeightVec d L r_n} (hw0 : IsZeroOutputInit w0) {R : ℝ} (hR : 0 ≤ R)
      (hnorm : ‖w - pruneProj mask w0‖ ≤ R) :
      ∑ k : Fin r_n, (w (.outputW k)) ^ 2 ≤ R ^ 2 :=
    outputW_sum_sq_le_of_norm_sub_le hw0 hR hnorm

/-- Step 1 corollary: every step `s < alg2StopTime` satisfies `armijoAccept` when
`optThresholdConst d L r a * (B + 2 * β + 1) ^ (2 * L) * (2 * β + 1) ^ 2 ≤ (Real.log n)^(2*L+3)`.
-/
theorem step1_armijo_accept_all {d L r r_n n : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r) (hrn : 1 ≤ r_n)
    (hn : 2 ≤ n) {a B β : ℝ} (ha : 1 ≤ a) (hB : 1 ≤ B) (hβ : 1 ≤ β)
    {mask : PruneMask L r_n} (hmask : IsActiveBoundedBy mask r)
    {w0 : WeightVec d L r_n} (hw0_out : IsZeroOutputInit w0)
    (hw0_hid : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w0 (.hiddenW l i k)| ≤ B)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (hX : ∀ i : Fin n, X i ∈ closedCube d a) (hY : ∀ i : Fin n, |Y i| ≤ β)
    (hthresh : optThresholdConst d L r a * (B + 2 * β + 1) ^ (2 * L) * (2 * β + 1) ^ 2 ≤
      (Real.log (n : ℝ)) ^ (2 * L + 3)) :
    ∀ s < alg2StopTime mask X Y w0,
      armijoAccept mask X Y (gdIterate mask X Y w0 s) (alg2StepSize mask X Y w0 s) :=
  (step12_armijo_and_path hL hr hrn hn ha hB hβ hmask hw0_out hw0_hid X Y hX hY
    hthresh (alg2StopTime mask X Y w0) le_rfl).1

/-- Step 2 path-length bound: `‖gdIterate mask X Y w0 s - pruneProj mask w0‖ ≤ 2 * β` for every
`s ≤ alg2StopTime`. -/
theorem step2_norm_sub_le {d L r r_n n : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r) (hrn : 1 ≤ r_n)
    (hn : 2 ≤ n) {a B β : ℝ} (ha : 1 ≤ a) (hB : 1 ≤ B) (hβ : 1 ≤ β)
    {mask : PruneMask L r_n} (hmask : IsActiveBoundedBy mask r)
    {w0 : WeightVec d L r_n} (hw0_out : IsZeroOutputInit w0)
    (hw0_hid : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w0 (.hiddenW l i k)| ≤ B)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (hX : ∀ i : Fin n, X i ∈ closedCube d a) (hY : ∀ i : Fin n, |Y i| ≤ β)
    (hthresh : optThresholdConst d L r a * (B + 2 * β + 1) ^ (2 * L) * (2 * β + 1) ^ 2 ≤
      (Real.log (n : ℝ)) ^ (2 * L + 3))
    {s : ℕ} (hs : s ≤ alg2StopTime mask X Y w0) :
    ‖gdIterate mask X Y w0 s - pruneProj mask w0‖ ≤ 2 * β :=
  (step12_armijo_and_path hL hr hrn hn ha hB hβ hmask hw0_out hw0_hid X Y hX hY
    hthresh s hs).2

/-- Weight-bound preservation (Step 2): under `IsInInitSupport A B w0`, the stopped iterate
`gdIterate mask X Y w0 (alg2StopTime mask X Y w0)` satisfies
`IsWeightBounded (A + 2 * β) (B + 2 * β) (2 * β * r_n)`. -/
theorem step2_isWeightBounded_gdIterate {d L r r_n n : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hrn : 1 ≤ r_n) (hn : 2 ≤ n) {a A B β : ℝ} (ha : 1 ≤ a) (_hA : 0 ≤ A) (hB : 1 ≤ B)
    (hβ : 1 ≤ β) {mask : PruneMask L r_n} (hmask : IsActiveBoundedBy mask r)
    {w0 : WeightVec d L r_n} (hw0_supp : IsInInitSupport A B w0)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (hX : ∀ i : Fin n, X i ∈ closedCube d a) (hY : ∀ i : Fin n, |Y i| ≤ β)
    (hthresh : optThresholdConst d L r a * (B + 2 * β + 1) ^ (2 * L) * (2 * β + 1) ^ 2 ≤
      (Real.log (n : ℝ)) ^ (2 * L + 3)) :
    IsWeightBounded (A + 2 * β) (B + 2 * β) (2 * β * (r_n : ℝ))
      (gdIterate mask X Y w0 (alg2StopTime mask X Y w0)) := by
  have hw0_out : IsZeroOutputInit w0 := hw0_supp.1
  have hw0_in : ∀ i j, |w0 (.inputW i j)| ≤ A := fun i j ↦ abs_le.mpr (hw0_supp.2.1 i j)
  have hw0_hid : ∀ l i k, |w0 (.hiddenW l i k)| ≤ B := fun l i k ↦
    abs_le.mpr (hw0_supp.2.2.2.1 l i k)
  have hball := step2_norm_sub_le hL hr hrn hn ha hB hβ hmask hw0_out hw0_hid X Y hX hY hthresh
    le_rfl
  refine ⟨?_, ?_, ?_⟩
  · have hsum_sq := outputW_sum_sq_le_of_norm_sub_le hw0_out (by positivity : 0 ≤ 2 * β) hball
    exact (sum_abs_outputW_le_of_sum_sq _ (by positivity) hsum_sq).trans_eq (mul_comm _ _)
  · exact hiddenW_le_of_norm_sub_le hw0_hid (by positivity) hball
  · intro i j
    have hbase : |(pruneProj mask w0) (.inputW i j)| ≤ A := by
      simpa [pruneProj_apply] using hw0_in i j
    have hdiff : |gdIterate mask X Y w0 (alg2StopTime mask X Y w0) (.inputW i j) -
        (pruneProj mask w0) (.inputW i j)| ≤ 2 * β :=
      (abs_weightCoord_le_norm _ (.inputW i j)).trans hball
    have htri := abs_add_le
      (gdIterate mask X Y w0 (alg2StopTime mask X Y w0) (.inputW i j) -
        (pruneProj mask w0) (.inputW i j))
      ((pruneProj mask w0) (.inputW i j))
    simpa [sub_add_cancel, add_comm (2 * β) A] using htri.trans (add_le_add hdiff hbase)

/-- Membership of `evalNet (gdIterate mask X Y w0 (alg2StopTime ...))` in
`maskedBoundedNetClass` on `goodSampleEvent`. -/
theorem step2_evalNet_mem_maskedBoundedNetClass {d L r r_n n : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hrn : 1 ≤ r_n) (hn : 2 ≤ n) {a A B β : ℝ} (ha : 1 ≤ a) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hβ : 1 ≤ β) {mask : PruneMask L r_n} (hmask : IsActiveBoundedBy mask r)
    {w0 : WeightVec d L r_n} (hw0_supp : IsInInitSupport A B w0)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (hX : ∀ i : Fin n, X i ∈ closedCube d a) (hY : ∀ i : Fin n, |Y i| ≤ β)
    (hthresh : optThresholdConst d L r a * (B + 2 * β + 1) ^ (2 * L) * (2 * β + 1) ^ 2 ≤
      (Real.log (n : ℝ)) ^ (2 * L + 3)) :
    evalNet (gdIterate mask X Y w0 (alg2StopTime mask X Y w0)) ∈
      maskedBoundedNetClass (d := d) mask (A + 2 * β) (B + 2 * β) (2 * β * (r_n : ℝ)) :=
  ⟨gdIterate mask X Y w0 (alg2StopTime mask X Y w0),
    step2_isWeightBounded_gdIterate hL hr hrn hn ha hA hB hβ hmask hw0_supp X Y hX hY hthresh,
    respectsMask_gdIterate mask X Y w0 _, rfl⟩

end StepsOneAndTwo

/-! ### Step 7: Empirical Risk Optimization Bound (`step7_riskTerm4_le`) -/

section StepSeven

/-- Explicit gradient-Lipschitz constant `c8` from `le6_prunedEvalNet_gradient_lipschitz`. -/
noncomputable def step7GradLipConst (d L r : ℕ) (a : ℝ) : ℝ :=
  if hL : 1 ≤ L then
    if ha : 1 ≤ a then
      Classical.choose (le6_prunedEvalNet_gradient_lipschitz (d := d) (r := r) hL ha)
    else 1
  else 1

theorem step7GradLipConst_pos (d L r : ℕ) (a : ℝ) : 0 < step7GradLipConst d L r a := by
  dsimp [step7GradLipConst]
  split_ifs with hL ha
  · exact (Classical.choose_spec
      (le6_prunedEvalNet_gradient_lipschitz (d := d) (r := r) hL ha)).1
  · exact zero_lt_one
  · exact zero_lt_one

/-- Helper assembling a `WeightVec d L r_n` from `pruneProj mask w0` on hidden/input weights and
`wStarOut` on output weights. -/
noncomputable def withOutputWeights {d L r_n : ℕ} (w : WeightVec d L r_n)
    (outW : Fin r_n → ℝ) : WeightVec d L r_n :=
  WithLp.toLp 2 fun e ↦ match e with
    | .outputW k => outW k
    | _ => w e

@[simp]
lemma withOutputWeights_apply_outputW {d L r_n : ℕ} (w : WeightVec d L r_n)
    (outW : Fin r_n → ℝ) (k : Fin r_n) :
    withOutputWeights w outW (.outputW k) = outW k := by
  simp [withOutputWeights]

lemma withOutputWeights_apply_hiddenW {d L r_n : ℕ} (w : WeightVec d L r_n)
    (outW : Fin r_n → ℝ) (l : Fin (L - 1)) (i k : Fin r_n) :
    withOutputWeights w outW (.hiddenW l i k) = w (.hiddenW l i k) := by
  simp [withOutputWeights]

lemma respectsMask_withOutputWeights {d L r_n : ℕ} {mask : PruneMask L r_n}
    {w : WeightVec d L r_n} (hw : RespectsMask mask w) (outW : Fin r_n → ℝ) :
    RespectsMask mask (withOutputWeights w outW) := by
  rw [respectsMask_iff] at hw ⊢
  intro l i k hk
  exact hw l i k hk

lemma measurable_withOutputWeights {d L r_n : ℕ} :
    Measurable (fun p : WeightVec d L r_n × (Fin r_n → ℝ) ↦ withOutputWeights p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun e ↦ ?_
  cases e with
  | outputW k => exact (measurable_pi_apply k).comp measurable_snd
  | inputW _ _ | inputB _ | hiddenW _ _ _ | hiddenB _ _ =>
    exact ((PiLp.continuous_apply 2 (fun _ : WeightIdx d L r_n ↦ ℝ) _).measurable).comp
      measurable_fst

lemma norm_sq_withOutputWeights_sub_of_isZeroOutputInit {d L r_n : ℕ} (mask : PruneMask L r_n)
    {w0 : WeightVec d L r_n} (hw0 : IsZeroOutputInit w0) (outW : Fin r_n → ℝ) :
    ‖withOutputWeights (pruneProj mask w0) outW - pruneProj mask w0‖ ^ 2 =
      ∑ k : Fin r_n, (outW k) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : WeightIdx d L r_n ↦ ℝ)]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hinj : Function.Injective (WeightIdx.outputW (d := d) (L := L) (r := r_n)) := by
    intro a b h; cases h; rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (WeightIdx.outputW (d := d)
      (L := L) (r := r_n))))]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [withOutputWeights, pruneProj_apply, hw0 k]
  · intro e _ he_not
    cases e with
    | outputW k => exact False.elim (he_not (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    | inputW _ _ | inputB _ | hiddenW _ _ _ | hiddenB _ _ => simp [withOutputWeights]

lemma evalNet_withOutputWeights {d L r_n : ℕ} (hL : 1 ≤ L) (w : WeightVec d L r_n)
    (outW : Fin r_n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalNet (withOutputWeights w outW) x = ∑ k : Fin r_n, outW k * evalLayerNet w (L - 1) k x := by
  rw [evalNet_eq_sum hL]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [withOutputWeights_apply_outputW]
  congr 1
  have hlayer : ∀ (l : ℕ) (hl : l < L) (i : Fin r_n),
      evalLayerNet (withOutputWeights w outW) l i x = evalLayerNet w l i x := by
    intro l
    induction l with
    | zero =>
      intro _ i
      simp [evalLayerNet_zero, withOutputWeights]
    | succ l' ih =>
      intro hl i
      have hlt : l' < L - 1 := by omega
      rw [evalLayerNet_succ _ hlt, evalLayerNet_succ _ hlt]
      congr 2
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [withOutputWeights_apply_hiddenW, ih (by omega) c]
  exact hlayer (L - 1) (by omega) k

/-- Step 7 deterministic bound ( lines 4516–4642,  lines 5320–5447):
for any `wStar := withOutputWeights (pruneProj mask w0) outW` satisfying the approximation and
norm hypotheses, bounds `riskTerm4` everywhere via `le11_optimization_error_le` and
`le6_prunedEvalNet_gradient_lipschitz`. -/
theorem step7_riskTerm4_le {Ω : Type*} {d L r r_n n : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hrn : 1 ≤ r_n) (hn : 2 ≤ n) {a B β M_m err_w : ℝ} (ha : 1 ≤ a) (hB : 1 ≤ B) (hβ : 1 ≤ β)
    (herr : M_m + err_w ≤ β) (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (w0 : Ω → WeightVec d L r_n) (mask : Ω → PruneMask L r_n) (outW : Ω → Fin r_n → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm_bd : ∀ x ∈ closedCube d a, |m x| ≤ M_m)
    (ω : Ω)
    (hmask : IsActiveBoundedBy (mask ω) r)
    (hw0_out : IsZeroOutputInit (w0 ω))
    (hw0_hid : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w0 ω (.hiddenW l i k)| ≤ B)
    (hX : ∀ i : Fin n, X i ω ∈ closedCube d a)
    (hthresh : optThresholdConst d L r a * (B + 2 * β + 1) ^ (2 * L) * (2 * β + 1) ^ 2 ≤
      (Real.log (n : ℝ)) ^ (2 * L + 3))
    (hout_sq : ∑ k : Fin r_n, (outW ω k) ^ 2 ≤ 1)
    (hout_err : ∀ x ∈ closedCube d a,
      |∑ k : Fin r_n, outW ω k * evalLayerNet (pruneProj (mask ω) (w0 ω)) (L - 1) k x - m x| ≤
        err_w)
    (hCn_bd : Real.sqrt (step7GradLipConst d L r a) * Real.sqrt (r_n : ℝ) *
        (B + 2) ^ (2 * L) * 2 * (∑ k : Fin r_n, (outW ω k) ^ 2) ≤ β) :
    let w0p := pruneProj (mask ω) (w0 ω)
    let wStar := withOutputWeights w0p (outW ω)
    let C_n := Real.sqrt (step7GradLipConst d L r a) * Real.sqrt (r_n : ℝ) *
      (B + 2) ^ (2 * L) * 2
    riskTerm4 Y X m β (fun ω' x ↦ trunc β (evalNet (gdIterate (mask ω') (fun i ↦ X i ω')
        (fun i ↦ Y i ω') (w0 ω') (alg2StopTime (mask ω') (fun i ↦ X i ω') (fun i ↦ Y i ω')
          (w0 ω'))) x)) ω ≤
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (evalNet wStar (X i ω) - Y i ω) ^ 2 -
          (n : ℝ)⁻¹ * ∑ i : Fin n, (m (X i ω) - Y i ω) ^ 2) +
        2 * (5 * β * C_n + 1 / 2) * (∑ k : Fin r_n, (outW ω k) ^ 2) +
        (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2) +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X i ω) - Y i ω) ^ 2) *
          (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ 1) ω := by
  intro w0p wStar C_n
  rw [riskTerm4_def]
  by_cases hω : ω ∈ goodSampleEvent Y β
  · have hmem : ω ∈ goodSampleEvent Y β := hω
    have hnot : ω ∉ (goodSampleEvent Y β)ᶜ := not_not.mpr hω
    simp only [hmem, indicator_of_mem, mul_one, hnot, not_false_eq_true, indicator_of_notMem,
      mul_zero, add_zero]
    have hY_abs : ∀ i : Fin n, |Y i ω| ≤ β := fun i ↦ by
      have hsq : |Y i ω| ^ 2 ≤ β ^ 2 := by
        rw [sq_abs]
        exact (hω i).trans (le_self_pow₀ hβ (by omega))
      exact le_of_sq_le_sq hsq (by linarith)
    set Xω : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω
    set Yω : Fin n → ℝ := fun i ↦ Y i ω
    set tn := alg2StopTime (mask ω) Xω Yω (w0 ω)
    have htrunc_le : ∀ i : Fin n,
        (trunc β (evalNet (gdIterate (mask ω) Xω Yω (w0 ω) tn) (Xω i)) - Yω i) ^ 2 ≤
          (prunedEvalNet (mask ω) (gdIterate (mask ω) Xω Yω (w0 ω) tn) (Xω i) - Yω i) ^ 2 :=
      fun i ↦ by
      have hresp := respectsMask_gdIterate (mask ω) Xω Yω (w0 ω) tn
      rw [prunedEvalNet_eq_of_respectsMask hresp, ← sq_abs (_ - Yω i), ← sq_abs (_ - Yω i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_trunc_sub_le (hY_abs i)) 2
    have hfn_le :
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((trunc β (evalNet (gdIterate (mask ω) Xω Yω (w0 ω) tn) (Xω i)) - Yω i) ^ 2 -
              (m (Xω i) - Yω i) ^ 2) ≤
          2 * prunedEmpiricalRisk (mask ω) Xω Yω (gdIterate (mask ω) Xω Yω (w0 ω) tn) -
            2 * (n : ℝ)⁻¹ * ∑ i : Fin n, (m (Xω i) - Yω i) ^ 2 := by
      rw [Finset.sum_sub_distrib, mul_sub, prunedEmpiricalRisk_eq_of_respectsMask
        (respectsMask_gdIterate (mask ω) Xω Yω (w0 ω) tn), empiricalRisk_def]
      have hsum_le : ∑ i : Fin n,
            (trunc β (evalNet (gdIterate (mask ω) Xω Yω (w0 ω) tn) (Xω i)) - Yω i) ^ 2 ≤
          ∑ i : Fin n,
            (prunedEvalNet (mask ω) (gdIterate (mask ω) Xω Yω (w0 ω) tn) (Xω i) - Yω i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ htrunc_le i
      have h2n : 0 ≤ 2 * (n : ℝ)⁻¹ := by positivity
      have hm1 := mul_le_mul_of_nonneg_left hsum_le h2n
      simp_rw [prunedEvalNet_eq_of_respectsMask
        (respectsMask_gdIterate (mask ω) Xω Yω (w0 ω) tn)] at hm1
      linarith
    have hstop := alg2StopTime_spec hrn hn (mask ω) Xω Yω (w0 ω)
    have harm := step1_armijo_accept_all hL hr hrn hn ha hB hβ hmask hw0_out hw0_hid Xω Yω hX
      hY_abs hthresh
    have hc8_spec :=
      Classical.choose_spec (le6_prunedEvalNet_gradient_lipschitz (d := d) (r := r) hL ha)
    have hwStar_norm_sq : ‖wStar - w0p‖ ^ 2 = ∑ k : Fin r_n, (outW ω k) ^ 2 :=
      norm_sq_withOutputWeights_sub_of_isZeroOutputInit (mask ω) hw0_out (outW ω)
    have hwStar_norm : ‖wStar - w0p‖ ≤ 1 :=
      le_of_sq_le_sq (hwStar_norm_sq ▸ hout_sq.trans_eq (one_pow 2).symm) zero_le_one
    have hlip : ∀ w₁ w₂ : WeightVec d L r_n,
        max ‖wStar - w₁‖ ‖wStar - w₂‖ ≤ ‖wStar - w0p‖ →
        ∀ i : Fin n,
          ‖gradient (fun u ↦ prunedEvalNet (mask ω) u (Xω i)) w₁ -
            gradient (fun u ↦ prunedEvalNet (mask ω) u (Xω i)) w₂‖ ^ 2 ≤
            C_n ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
      intro w₁ w₂ hmax i
      have hw1_ball : ‖w₁ - w0p‖ ≤ 2 := by
        have h1 : ‖wStar - w₁‖ ≤ 1 := (le_max_left _ _ |>.trans hmax).trans hwStar_norm
        exact (norm_sub_add_sub_le w₁ wStar w0p).trans (by
          rw [norm_sub_rev w₁ wStar]; linarith)
      have hw2_ball : ‖w₂ - w0p‖ ≤ 2 := by
        have h2 : ‖wStar - w₂‖ ≤ 1 := (le_max_right _ _ |>.trans hmax).trans hwStar_norm
        exact (norm_sub_add_sub_le w₂ wStar w0p).trans (by
          rw [norm_sub_rev w₂ wStar]; linarith)
      have hw2_out : ∑ k : Fin r_n, (w₂ (.outputW k)) ^ 2 ≤ (2 : ℝ) ^ 2 :=
        outputW_sum_sq_le_of_norm_sub_le hw0_out zero_le_two hw2_ball
      have hw1_hid : ∀ l i' k, |w₁ (.hiddenW l i' k)| ≤ B + 2 :=
        hiddenW_le_of_norm_sub_le hw0_hid (by positivity) hw1_ball
      have hw2_hid : ∀ l i' k, |w₂ (.hiddenW l i' k)| ≤ B + 2 :=
        hiddenW_le_of_norm_sub_le hw0_hid (by positivity) hw2_ball
      have hle6 := hc8_spec.2 r_n (mask ω) (B + 2) 2 w₁ w₂ (Xω i) hmask (by linarith)
        one_le_two hw2_out hw1_hid hw2_hid (hX i)
      refine hle6.trans_eq ?_
      dsimp only [C_n, step7GradLipConst]
      simp only [hL, ha, ↓reduceDIte]
      have hc8_nn : 0 ≤ Classical.choose
          (le6_prunedEvalNet_gradient_lipschitz (d := d) (r := r) hL ha) := hc8_spec.1.le
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc8_nn, Real.sq_sqrt (Nat.cast_nonneg r_n),
        ← pow_mul, mul_comm (2 * L) 2]
      ring
    have hwStar_eval_bd : ∀ i : Fin n, |prunedEvalNet (mask ω) wStar (Xω i)| ≤ β := fun i ↦ by
      have hresp_s : RespectsMask (mask ω) wStar :=
        respectsMask_withOutputWeights (pruneProj_idempotent (mask ω) (w0 ω)) (outW ω)
      rw [prunedEvalNet_eq_of_respectsMask hresp_s,
        evalNet_withOutputWeights hL w0p (outW ω) (Xω i)]
      have h1 := hout_err (Xω i) (hX i)
      have h2 := hm_bd (Xω i) (hX i)
      have htri : |∑ k : Fin r_n, outW ω k * evalLayerNet w0p (L - 1) k (Xω i)| ≤
          |∑ k : Fin r_n, outW ω k * evalLayerNet w0p (L - 1) k (Xω i) - m (Xω i)| +
            |m (Xω i)| := by
        simpa [sub_add_cancel] using
          abs_add_le (∑ k : Fin r_n, outW ω k * evalLayerNet w0p (L - 1) k (Xω i) - m (Xω i))
            (m (Xω i))
      linarith
    have hCβ' : C_n * ‖wStar - w0p‖ ^ 2 ≤ β := by
      rw [hwStar_norm_sq]
      exact hCn_bd
    have hopt := le11_optimization_error_le (mask ω) Xω Yω (gdIterate (mask ω) Xω Yω (w0 ω))
      wStar (alg2StepSize (mask ω) Xω Yω (w0 ω)) hstop.1 (by positivity)
      (fun s hs ↦ (hstop.2.2.2 s (Finset.mem_range.mpr hs)).1)
      (fun _ _ ↦ rfl)
      harm hlip hY_abs hwStar_eval_bd hCβ'
    have hsum_lam_ge : 1 ≤ ∑ s ∈ Finset.range tn, alg2StepSize (mask ω) Xω Yω (w0 ω) s :=
      hstop.2.1
    have hinv_sum_le : (2 * ∑ s ∈ Finset.range tn, alg2StepSize (mask ω) Xω Yω (w0 ω) s)⁻¹ ≤
        1 / 2 := by
      rw [one_div, inv_le_inv₀ (by linarith) two_pos]
      linarith
    have hsup_le : (Finset.range tn).sup' ⟨0, Finset.mem_range.mpr hstop.1⟩
        (alg2StepSize (mask ω) Xω Yω (w0 ω)) ≤ (n : ℝ)⁻¹ :=
      (Finset.sup'_le_iff _ _).mpr fun s hs ↦ (hstop.2.2.2 s hs).2
    have hratio_le : ((Finset.range tn).sup' ⟨0, Finset.mem_range.mpr hstop.1⟩
          (alg2StepSize (mask ω) Xω Yω (w0 ω)) /
        ∑ s ∈ Finset.range tn, alg2StepSize (mask ω) Xω Yω (w0 ω) s) ≤ (n : ℝ)⁻¹ := by
      rw [div_le_iff₀ (by linarith)]
      calc _ ≤ (n : ℝ)⁻¹ := hsup_le
        _ ≤ (n : ℝ)⁻¹ * ∑ s ∈ Finset.range tn, alg2StepSize (mask ω) Xω Yω (w0 ω) s :=
          le_mul_of_one_le_right (by positivity) hsum_lam_ge
    have hr0_eq : prunedEmpiricalRisk (mask ω) Xω Yω (gdIterate (mask ω) Xω Yω (w0 ω) 0) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2 := by
      rw [gdIterate_zero, prunedEmpiricalRisk_def, pruneProj_idempotent, empiricalRisk_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evalNet_zero_of_isZeroOutputInit hw0_out (mask ω) (Xω i), zero_sub, neg_sq]
    have hresp_s : RespectsMask (mask ω) wStar :=
      respectsMask_withOutputWeights (pruneProj_idempotent (mask ω) (w0 ω)) (outW ω)
    rw [prunedEmpiricalRisk_eq_of_respectsMask hresp_s, empiricalRisk_def] at hopt
    have hopt' : prunedEmpiricalRisk (mask ω) Xω Yω (gdIterate (mask ω) Xω Yω (w0 ω) tn) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (evalNet wStar (X i ω) - Y i ω) ^ 2 +
          (5 * β * C_n + 1 / 2) * (∑ k : Fin r_n, (outW ω k) ^ 2) +
          (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2) := by
      have hterm1 : (5 * β * C_n + (2 * ∑ s ∈ Finset.range tn,
            alg2StepSize (mask ω) Xω Yω (w0 ω) s)⁻¹) * ‖wStar - w0p‖ ^ 2 ≤
          (5 * β * C_n + 1 / 2) * (∑ k : Fin r_n, (outW ω k) ^ 2) := by
        rw [hwStar_norm_sq]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hinv_sum_le)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hterm2 : ((Finset.range tn).sup' ⟨0, Finset.mem_range.mpr hstop.1⟩
            (alg2StepSize (mask ω) Xω Yω (w0 ω)) /
          ∑ s ∈ Finset.range tn, alg2StepSize (mask ω) Xω Yω (w0 ω) s) *
            prunedEmpiricalRisk (mask ω) Xω Yω (gdIterate (mask ω) Xω Yω (w0 ω) 0) ≤
          (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2) := by
        rw [← hr0_eq]
        exact mul_le_mul_of_nonneg_right hratio_le (prunedEmpiricalRisk_nonneg _ _ _ _)
      have hopt0 : prunedEmpiricalRisk (mask ω) Xω Yω (gdIterate (mask ω) Xω Yω (w0 ω) tn) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, (evalNet wStar (Xω i) - Yω i) ^ 2 +
            (5 * β * C_n + (2 * ∑ s ∈ Finset.range tn,
              alg2StepSize (mask ω) Xω Yω (w0 ω) s)⁻¹) * ‖wStar - w0p‖ ^ 2 +
            ((Finset.range tn).sup' ⟨0, Finset.mem_range.mpr hstop.1⟩
              (alg2StepSize (mask ω) Xω Yω (w0 ω)) /
            ∑ s ∈ Finset.range tn, alg2StepSize (mask ω) Xω Yω (w0 ω) s) *
              prunedEmpiricalRisk (mask ω) Xω Yω (gdIterate (mask ω) Xω Yω (w0 ω) 0) := hopt
      linarith
    have h2div : (2 : ℝ) / (n : ℝ) = 2 * (n : ℝ)⁻¹ := div_eq_mul_inv 2 (n : ℝ)
    dsimp only [Xω, Yω] at hfn_le
    rw [h2div]
    linarith
  · have hnot : ω ∉ goodSampleEvent Y β := hω
    have hmem_c : ω ∈ (goodSampleEvent Y β)ᶜ := hω
    simp only [hnot, not_false_eq_true, indicator_of_notMem, mul_zero, hmem_c, indicator_of_mem,
      mul_one]
    have h1 : 0 ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (evalNet wStar (X i ω) - Y i ω) ^ 2) := by
      positivity
    have h2 : 0 ≤ 2 * (5 * β * C_n + 1 / 2) * (∑ k : Fin r_n, (outW ω k) ^ 2) := by positivity
    have h3 : 0 ≤ (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2) := by positivity
    linarith
where
  norm_sub_add_sub_le (a b c : WeightVec d L r_n) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ :=
    norm_sub_le_norm_sub_add_norm_sub a b c

end StepSeven

/-! ### Remark 1: Polynomial Upper Bound on `alg2StopTime` -/

section Remark1

/-- Explicit upper bound on the data-dependent number of gradient descent steps `alg2StopTime`
(Section 3, Remark 1 of `arXiv:2608.25743v1`): since `alg2StepSize ≥ min (1 / n) (lambdaMin / 2)`
at every iteration, `alg2StopTime ≤ max n (2 * (log n)^{2L + 3} * r_n^{3/2}) + 1`. -/
theorem alg2StopTime_le_bound {d L r_n n : ℕ} (hrn : 1 ≤ r_n) (hn : 2 ≤ n)
    (mask : PruneMask L r_n) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : WeightVec d L r_n) :
    (alg2StopTime mask X Y w0 : ℝ) ≤
      max (n : ℝ) (2 * (Real.log (n : ℝ)) ^ (2 * L + 3) * (r_n : ℝ) ^ ((3 : ℝ) / 2)) + 1 := by
  set tn := alg2StopTime mask X Y w0
  have hstop := alg2StopTime_spec hrn hn mask X Y w0
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hrn_pos : (0 : ℝ) < r_n := Nat.cast_pos.mpr hrn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases Nat.eq_or_lt_of_le hstop.1 with h1 | hgt
  · have htn1 : (tn : ℝ) = 1 := by exact_mod_cast h1.symm
    rw [htn1]
    have hm : 0 ≤ max (n : ℝ)
        (2 * (Real.log (n : ℝ)) ^ (2 * L + 3) * (r_n : ℝ) ^ ((3 : ℝ) / 2)) := by positivity
    linarith
  · have hhex : ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ ∑ s ∈ Finset.range t, alg2StepSize mask X Y w0 s := by
      exact ⟨tn, hstop.1, hstop.2.1⟩
    have hdef : tn = @Nat.find _ (fun _ ↦ Classical.propDecidable _) hhex := by
      dsimp [tn]; rw [alg2StopTime_def]; simp [hhex]
    have hprev_lt : ∑ s ∈ Finset.range (tn - 1), alg2StepSize mask X Y w0 s < 1 := by
      by_contra! hge
      have hmin := @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hhex (tn - 1)
        (hdef ▸ Nat.sub_lt hstop.1 Nat.one_pos)
      exact hmin ⟨by omega, hge⟩
    set δ := min ((n : ℝ)⁻¹) (lambdaMin L r_n n / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (lambdaMin_pos hrn hn) two_pos)
    have hstep_ge : ∀ s : ℕ, δ ≤ alg2StepSize mask X Y w0 s := fun s ↦
      (innerBacktrack_pos_and_le hrn hn mask X Y (gdIterate mask X Y w0 s)).2.2.2
    have hsum_ge : ((tn - 1 : ℕ) : ℝ) * δ ≤
        ∑ s ∈ Finset.range (tn - 1), alg2StepSize mask X Y w0 s := by
      calc ((tn - 1 : ℕ) : ℝ) * δ
          = ∑ _ ∈ Finset.range (tn - 1), δ := by simp
        _ ≤ ∑ s ∈ Finset.range (tn - 1), alg2StepSize mask X Y w0 s :=
          Finset.sum_le_sum fun s _ ↦ hstep_ge s
    have hinv_le : δ⁻¹ ≤ max (n : ℝ)
        (2 * (Real.log (n : ℝ)) ^ (2 * L + 3) * (r_n : ℝ) ^ ((3 : ℝ) / 2)) := by
      have h2lam : (lambdaMin L r_n n / 2)⁻¹ =
          2 * (Real.log (n : ℝ)) ^ (2 * L + 3) * (r_n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [lambdaMin_def, div_eq_mul_inv, mul_inv, inv_inv, inv_inv,
          r_n_three_halves_eq_mul_sqrt r_n]
        ring
      rw [← h2lam]
      have hδ_eq : δ = min ((n : ℝ)⁻¹) (lambdaMin L r_n n / 2) := rfl
      rcases le_total ((n : ℝ)⁻¹) (lambdaMin L r_n n / 2) with hle | hle
      · rw [hδ_eq, min_eq_left hle, inv_inv]
        exact le_max_left _ _
      · rw [hδ_eq, min_eq_right hle]
        exact le_max_right _ _
    have htn_sub : ((tn - 1 : ℕ) : ℝ) ≤ δ⁻¹ := by
      have h1 : ((tn - 1 : ℕ) : ℝ) * δ < 1 := hsum_ge.trans_lt hprev_lt
      exact (le_div_iff₀ hδ_pos).mpr (by simpa [one_div] using h1.le) |>.trans_eq (one_div δ)
    have hcast : (tn : ℝ) = ((tn - 1 : ℕ) : ℝ) + 1 := by
      have hsub1 : (tn - 1) + 1 = tn := Nat.sub_add_cancel hstop.1
      exact_mod_cast hsub1.symm
    linarith

/-- Polynomial upper bound corollary (Remark 1): whenever `(r_n : ℝ) ≤ C_r * (n : ℝ) ^ c5` with
`2 ≤ n`, `alg2StopTime` is bounded by a polynomial in `n`. -/
theorem alg2StopTime_poly_bound {d L r_n n : ℕ} (hrn : 1 ≤ r_n) (hn : 2 ≤ n)
    {C_r c5 : ℝ} (hCr : 1 ≤ C_r) (_hc5 : 0 ≤ c5) (hrn_poly : (r_n : ℝ) ≤ C_r * (n : ℝ) ^ c5)
    (mask : PruneMask L r_n) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : WeightVec d L r_n) :
    (alg2StopTime mask X Y w0 : ℝ) ≤
      (2 * C_r ^ ((3 : ℝ) / 2) + 2) * (n : ℝ) ^ (max 1 ((3 / 2 : ℝ) * c5 + (2 * L + 3 : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast hn)).le
  set E := max (1 : ℝ) ((3 / 2 : ℝ) * c5 + (2 * L + 3 : ℝ))
  have hE1 : 1 ≤ E := le_max_left _ _
  have hnE1 : 1 ≤ (n : ℝ) ^ E := Real.one_le_rpow hn1 (by linarith)
  have hn_le_E : (n : ℝ) ≤ (n : ℝ) ^ E := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hE1
  have hrn_32 : (r_n : ℝ) ^ ((3 : ℝ) / 2) ≤ C_r ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 / 2 : ℝ) * c5) := by
    calc (r_n : ℝ) ^ ((3 : ℝ) / 2)
        ≤ (C_r * (n : ℝ) ^ c5) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg r_n) hrn_poly (by norm_num)
      _ = C_r ^ ((3 : ℝ) / 2) * ((n : ℝ) ^ c5) ^ ((3 : ℝ) / 2) :=
          Real.mul_rpow (by linarith) (Real.rpow_nonneg hn_pos.le _)
      _ = C_r ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 / 2 : ℝ) * c5) := by
          rw [← Real.rpow_mul hn_pos.le, mul_comm c5]
  have hlog_pow : (Real.log (n : ℝ)) ^ (2 * L + 3) ≤ (n : ℝ) ^ ((2 * L + 3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ hlog_nn hlog_le _
  have hprod_le : 2 * (Real.log (n : ℝ)) ^ (2 * L + 3) * (r_n : ℝ) ^ ((3 : ℝ) / 2) ≤
      2 * C_r ^ ((3 : ℝ) / 2) * (n : ℝ) ^ E := by
    calc 2 * (Real.log (n : ℝ)) ^ (2 * L + 3) * (r_n : ℝ) ^ ((3 : ℝ) / 2)
        ≤ 2 * (n : ℝ) ^ ((2 * L + 3 : ℕ) : ℝ) *
            (C_r ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 / 2 : ℝ) * c5)) := by
          gcongr
      _ = 2 * C_r ^ ((3 : ℝ) / 2) * ((n : ℝ) ^ ((3 / 2 : ℝ) * c5) *
            (n : ℝ) ^ ((2 * L + 3 : ℕ) : ℝ)) := by ring
      _ = 2 * C_r ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 / 2 : ℝ) * c5 + (2 * L + 3 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; push_cast; ring_nf
      _ ≤ 2 * C_r ^ ((3 : ℝ) / 2) * (n : ℝ) ^ E := by
          gcongr; exact le_max_right _ _
  have hmax_le : max (n : ℝ) (2 * (Real.log (n : ℝ)) ^ (2 * L + 3) * (r_n : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (2 * C_r ^ ((3 : ℝ) / 2) + 1) * (n : ℝ) ^ E := by
    refine max_le ?_ ?_
    · have hC : 0 ≤ 2 * C_r ^ ((3 : ℝ) / 2) := by positivity
      calc (n : ℝ) ≤ (n : ℝ) ^ E := hn_le_E
        _ ≤ (2 * C_r ^ ((3 : ℝ) / 2) + 1) * (n : ℝ) ^ E :=
          le_mul_of_one_le_left (by positivity) (by linarith)
    · calc 2 * (Real.log (n : ℝ)) ^ (2 * L + 3) * (r_n : ℝ) ^ ((3 : ℝ) / 2)
          ≤ 2 * C_r ^ ((3 : ℝ) / 2) * (n : ℝ) ^ E := hprod_le
        _ ≤ (2 * C_r ^ ((3 : ℝ) / 2) + 1) * (n : ℝ) ^ E := by gcongr; linarith
  calc (alg2StopTime mask X Y w0 : ℝ)
      ≤ max (n : ℝ) (2 * (Real.log (n : ℝ)) ^ (2 * L + 3) * (r_n : ℝ) ^ ((3 : ℝ) / 2)) + 1 :=
        alg2StopTime_le_bound hrn hn mask X Y w0
    _ ≤ (2 * C_r ^ ((3 : ℝ) / 2) + 1) * (n : ℝ) ^ E + (n : ℝ) ^ E := add_le_add hmax_le hnE1
    _ = (2 * C_r ^ ((3 : ℝ) / 2) + 2) * (n : ℝ) ^ E := by ring

end Remark1

end Papers.arxiv_2608_25743

