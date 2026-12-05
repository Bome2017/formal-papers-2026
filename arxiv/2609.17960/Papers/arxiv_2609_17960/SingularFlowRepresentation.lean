module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett, Brendan K Beare, "The natural
   components of an autoregressive time series on Banach space", arXiv:2609.17960,
   https://arxiv.org/abs/2609.17960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17960.FlowRepresentation
import Mathlib.Analysis.Analytic.Binomial

/-!
# Unit-Circle Outward Flows (`|ζ| = 1`) for Banach-Space AR(1) Time Series

Outward two-branch flows on the unit circle ($|\zeta| = 1$), exact finite-sum reductions, and
universal subexponentiality for every initial state $c \in X_\zeta$ (Section 4, Theorem 1 `(iii)`
of Howlett and Beare, `arXiv:2609.17960`).

## Main declarations

* Outward two-branch flow for $|\zeta| = 1$ (`mr:thm1` `(iii)`):
  `Papers.arxiv_2609_17960.outwardFlowUnit`,
  `Papers.arxiv_2609_17960.outwardFlowUnit_self`,
  `Papers.arxiv_2609_17960.isSubexponentialSeries_outwardFlowUnit`, and
  `Papers.arxiv_2609_17960.flowRepresentation_unit`.

## Source correspondence

* Section 4, Theorem 1 (`mr:thm1` `(iii)`): `outwardFlowUnit`, `outwardFlowUnit_self`,
  `isSubexponentialSeries_outwardFlowUnit`, and `flowRepresentation_unit`.
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_2609_17960

/-! ### 1. Private operator, recursion, and growth helpers -/

section Helpers

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma IsSubexponentialSeries.congr_eq {E : Type*} [NormedAddCommGroup E]
    {x y : ℤ → E} (hx : IsSubexponentialSeries x) (h : ∀ t : ℤ, y t = x t) :
    IsSubexponentialSeries y := fun r hr =>
  (hx r hr).congr fun t => by rw [h t]

private lemma projX_comp_laurentCoeff_neg {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (k : ℕ) :
    (projX A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))) =
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) := by
  have h := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-((k + 1 : ℕ) : ℤ))
  rwa [ite_eq_left (by omega)] at h

private lemma ringInverse_propagatorFinite_mul_self {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0) :
    Ring.inverse (propagatorFinite A₀ A₁ ζ) * propagatorFinite A₀ A₁ ζ = 1 := by
  obtain ⟨u, hu⟩ := isUnit_propagatorFinite hr hsub hζ
  rw [← hu, Ring.inverse_unit, ← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma propagatorFinite_mul_ringInverse {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0) :
    propagatorFinite A₀ A₁ ζ * Ring.inverse (propagatorFinite A₀ A₁ ζ) = 1 := by
  obtain ⟨u, hu⟩ := isUnit_propagatorFinite hr hsub hζ
  rw [← hu, Ring.inverse_unit, ← Units.val_mul, mul_inv_cancel, Units.val_one]

omit [CompleteSpace X] in
private lemma clmZpow_neg_natCast (H : X →L[ℂ] X) (n : ℕ) :
    clmZpow H (-(n : ℤ)) = (Ring.inverse H) ^ n := by
  cases n with | zero => simp | succ m => rfl

private lemma mem_range_projX_iff {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {x : X} :
    x ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap ↔ projX A₀ A₁ ζ x = x := by
  refine ⟨?_, fun hx => ⟨x, hx⟩⟩
  rintro ⟨u, rfl⟩
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projX_mul_self hr hsub) u

omit [CompleteSpace X] in
private lemma fwd_recursion_iterate {H : X →L[ℂ] X} {y b : ℤ → X}
    (hrec : ∀ s : ℤ, y s = -((Ring.inverse H) (b s)) + (Ring.inverse H) (y (s - 1)))
    (t : ℤ) (n : ℕ) :
    y t = -∑ l ∈ Finset.range n, ((Ring.inverse H) ^ (l + 1)) (b (t - l)) +
      ((Ring.inverse H) ^ n) (y (t - n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hrec (t - n), map_add, map_neg, Finset.sum_range_succ, neg_add, ← add_assoc]
    congr 1
    rw [show t - (n : ℤ) - 1 = t - ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      pow_succ, mul_apply_eq_comp]

omit [CompleteSpace X] in
private lemma bwd_recursion_iterate {H : X →L[ℂ] X} {y b : ℤ → X}
    (hrec : ∀ s : ℤ, y s = b (s + 1) + H (y (s + 1))) (t : ℤ) (n : ℕ) :
    y t = ∑ m ∈ Finset.range n, (H ^ m) (b (t + (m + 1))) + (H ^ n) (y (t + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hrec (t + n), map_add, Finset.sum_range_succ, ← add_assoc]
    have hidx : t + (n : ℤ) + 1 = t + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, pow_succ, mul_apply_eq_comp]
    rfl

private lemma exists_norm_propagatorFinite_pow_le {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {α : ℝ} (hα : ‖ζ‖ < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(propagatorFinite A₀ A₁ ζ) ^ n‖ ≤ C * α ^ n := by
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  let δ : ℝ := (α - ‖ζ‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [norm_nonneg ζ]
  have hqn : IsQuasinilpotent N := isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub
  obtain ⟨C, hC0, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt N (r := δ)
    (by rw [isQuasinilpotent_iff.mp hqn]; exact hδ)
  refine ⟨C, hC0, fun n => ?_⟩
  have hcomm : Commute (ζ • (1 : X →L[ℂ] X)) (-N) := by rw [Commute, SemiconjBy]; ext x; simp
  have hpow : (propagatorFinite A₀ A₁ ζ) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n k : ℂ) * ζ ^ (n - k) * (-1 : ℂ) ^ k) • (N ^ k) := by
    have hsub_eq : propagatorFinite A₀ A₁ ζ = ζ • (1 : X →L[ℂ] X) + (-N) := sub_eq_add_neg _ _
    rw [hsub_eq, add_comm (ζ • (1 : X →L[ℂ] X)) (-N), hcomm.symm.add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have h1 : (ζ • (1 : X →L[ℂ] X)) ^ (n - k) = (ζ ^ (n - k)) • (1 : X →L[ℂ] X) := by
      rw [smul_pow, one_pow]
    have h2 : (-N) ^ k = ((-1 : ℂ) ^ k) • (N ^ k) := by rw [← neg_one_smul ℂ N, smul_pow]
    have hchoose :
        ((Nat.choose n k : ℕ) : X →L[ℂ] X) = (Nat.choose n k : ℂ) • (1 : X →L[ℂ] X) := by
      ext x; exact (Nat.cast_smul_eq_nsmul ℂ (Nat.choose n k) x).symm
    rw [h2, h1, hchoose, smul_mul_smul_comm, smul_mul_smul_comm, mul_one, mul_one]; congr 1; ring
  calc ‖(propagatorFinite A₀ A₁ ζ) ^ n‖
      ≤ ∑ k ∈ Finset.range (n + 1),
          ‖((Nat.choose n k : ℂ) * ζ ^ (n - k) * (-1 : ℂ) ^ k) • (N ^ k)‖ := by
        rw [hpow]; exact norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * ‖ζ‖ ^ (n - k) * (C * δ ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one,
          one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left (hC k) (by positivity)
    _ = C * ∑ k ∈ Finset.range (n + 1), δ ^ k * ‖ζ‖ ^ (n - k) * (Nat.choose n k : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = C * (δ + ‖ζ‖) ^ n := by rw [← add_pow δ ‖ζ‖ n]
    _ = C * (‖ζ‖ + δ) ^ n := by rw [add_comm δ ‖ζ‖]
    _ ≤ C * α ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by dsimp [δ]; linarith) n) hC0.le

private lemma summable_choose_mul_pow_real (a : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (Nat.choose (a + n) n : ℝ) * r ^ n) := by
  have hfps := Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero a (r := 1) one_ne_zero
  have hr' : r ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_pos zero_lt_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simpa [abs_of_nonneg hr0] using hr1
  refine (hfps.hasSum hr').summable.congr fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars, one_pow, inv_one, one_mul,
    smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [Nat.choose_symm_add]

private lemma tsum_choose_mul_pow_real_eq (a : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (Nat.choose (a + n) n : ℝ) * r ^ n = 1 / (1 - r) ^ (a + 1) := by
  have hfps := Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero a (r := 1) one_ne_zero
  have hr' : r ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_pos zero_lt_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simpa [abs_of_nonneg hr0] using hr1
  have hsum := hfps.hasSum hr'
  simp only [zero_add] at hsum; rw [← hsum.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars, one_pow, inv_one, one_mul,
    smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [Nat.choose_symm_add]

private lemma exists_norm_ringInverse_propagatorFinite_pow_le {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0)
    {β : ℝ} (hβ : ‖ζ‖⁻¹ < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ n‖ ≤ C * β ^ n := by
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hinv_pos : 0 < ‖ζ‖⁻¹ := inv_pos.mpr hζ_pos
  let γ : ℝ := (‖ζ‖⁻¹ + β) / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hinv_lt_γ : ‖ζ‖⁻¹ < γ := by dsimp [γ]; linarith
  have hγ_le_β : γ ≤ β := by dsimp [γ]; linarith
  let s : ℝ := 1 - ‖ζ‖⁻¹ / γ
  have hs0 : 0 < s := sub_pos.mpr ((div_lt_one hγ0).mpr hinv_lt_γ)
  have hs1 : s < 1 := sub_lt_self 1 (div_pos hinv_pos hγ0)
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  let δ : ℝ := s / ‖ζ‖⁻¹
  have hδ : 0 < δ := div_pos hs0 hinv_pos
  have hqn : IsQuasinilpotent N := isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub
  obtain ⟨C, hC0, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt N (r := δ)
    (by rw [isQuasinilpotent_iff.mp hqn]; exact hδ)
  refine ⟨max C 1, by positivity, fun n => ?_⟩
  cases n with
  | zero =>
      rw [pow_zero, pow_zero, mul_one]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_right C 1)
  | succ l =>
    have hsum := hasSum_ringInverse_propagatorFinite_pow hr hsub hζ l
    have hbin : Summable (fun j : ℕ => (Nat.choose (l + j) j : ℝ) * s ^ j) :=
      summable_choose_mul_pow_real l hs0.le hs1
    have hdom : Summable (fun j : ℕ =>
        (C * ‖ζ‖⁻¹ ^ (l + 1)) * ((Nat.choose (l + j) j : ℝ) * s ^ j)) :=
      hbin.mul_left (C * ‖ζ‖⁻¹ ^ (l + 1))
    have hle_j : ∀ j : ℕ,
        ‖((Nat.choose (l + j) j : ℂ) * ζ ^ (-((l : ℤ) + 1 + j))) • (N ^ j)‖ ≤
          (C * ‖ζ‖⁻¹ ^ (l + 1)) * ((Nat.choose (l + j) j : ℝ) * s ^ j) := by
      intro j
      have hexp : -((l : ℤ) + 1 + j) = -((l + 1 : ℕ) : ℤ) + -(j : ℤ) := by push_cast; ring
      simp only [norm_smul, norm_mul, Complex.norm_natCast, hexp, zpow_add₀ hζ, zpow_neg,
        zpow_natCast, norm_pow, norm_inv]
      have hδ_eq : ‖ζ‖⁻¹ * δ = s := mul_div_cancel₀ s hinv_pos.ne'
      calc (Nat.choose (l + j) j : ℝ) * ((‖ζ‖ ^ (l + 1))⁻¹ * (‖ζ‖ ^ j)⁻¹) * ‖N ^ j‖
          ≤ (Nat.choose (l + j) j : ℝ) * (‖ζ‖⁻¹ ^ (l + 1) * ‖ζ‖⁻¹ ^ j) * (C * δ ^ j) := by
            rw [inv_pow, inv_pow]; exact mul_le_mul_of_nonneg_left (hC j) (by positivity)
        _ = (C * ‖ζ‖⁻¹ ^ (l + 1)) * ((Nat.choose (l + j) j : ℝ) * (‖ζ‖⁻¹ * δ) ^ j) := by
            rw [mul_pow]; ring
        _ = _ := by rw [hδ_eq]
    have hnorm_le : ‖(Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1)‖ ≤
        ∑' j : ℕ, (C * ‖ζ‖⁻¹ ^ (l + 1)) * ((Nat.choose (l + j) j : ℝ) * s ^ j) :=
      hsum.norm_le_of_bounded hdom.hasSum hle_j
    rw [tsum_mul_left, tsum_choose_mul_pow_real_eq l hs0.le hs1] at hnorm_le
    have h1ms : 1 - s = ‖ζ‖⁻¹ / γ := by dsimp [s]; ring
    rw [h1ms, one_div, div_pow, inv_div, mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ hinv_pos.ne')] at hnorm_le
    exact hnorm_le.trans (mul_le_mul (le_max_left C 1)
      (pow_le_pow_left₀ hγ0.le hγ_le_β (l + 1)) (pow_nonneg hγ0.le _) (by positivity))

private lemma isSubexponentialSeries_of_bdd_norm_mul_pow {E : Type*} [NormedAddCommGroup E]
    {x : ℤ → E}
    (hbdd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ B : ℝ, ∀ t : ℤ, ‖x t‖ * r ^ t.natAbs ≤ B) :
    IsSubexponentialSeries x := by
  intro r hr
  let r₀ : ℝ := (r + 1) / 2
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [r₀]; linarith [hr.1], by dsimp [r₀]; linarith [hr.2]⟩
  have hr₀_pos : 0 < r₀ := hr₀_mem.1
  obtain ⟨B, hB⟩ := hbdd r₀ hr₀_mem
  let q : ℝ := r / r₀
  have hq0 : 0 ≤ q := div_nonneg hr.1.le hr₀_pos.le
  have hq1 : q < 1 := (div_lt_one hr₀_pos).mpr (by dsimp [r₀]; linarith [hr.2])
  have hdom : Summable (fun t : ℤ => max B 0 * q ^ t.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa only [Int.natAbs_natCast] using
        (summable_geometric_of_lt_one hq0 hq1).mul_left (max B 0)
    · rw [← summable_nat_add_iff 1]
      refine (((summable_geometric_of_lt_one hq0 hq1).mul_left (max B 0)).mul_right q).congr
        fun n => ?_
      have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      rw [habs, pow_succ]; ring
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) hdom
  have hr_eq : r ^ t.natAbs = r₀ ^ t.natAbs * q ^ t.natAbs := by
    rw [← mul_pow]; congr 1; dsimp [q]; field_simp [hr₀_pos.ne']
  rw [hr_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hB t).trans (le_max_left B 0)) (pow_nonneg hq0 _)

end Helpers

/-! ### 2. Theorem 1 (`mr:thm1`), Part `(iii)`: Outward flow for `‖ζ‖ = 1` -/

section FlowUnit

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Outward two-branch flow (`mr:e3`) for $|\zeta| = 1$ with initial value
$c = \mathbf{x}_{\zeta, t_0}$ at time $t_0$. -/
noncomputable def outwardFlowUnit (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) (ε : ℤ → Y) (t₀ : ℤ)
    (c : X) (t : ℤ) : X :=
  if t₀ < t then
    (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
        (invBwdWeightedDiff ζ (k + 1)
          (truncInnovationPos (fun s => projY A₀ A₁ ζ (ε s)) t₀) t)) +
      clmZpow (propagatorFinite A₀ A₁ ζ) (-(t - t₀)) c
  else
    (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
        (invFwdWeightedDiff ζ (k + 1)
          (truncInnovationNeg (fun s => projY A₀ A₁ ζ (ε s)) t₀) (t + (k + 1)))) +
      clmZpow (propagatorFinite A₀ A₁ ζ) (t₀ - t) c

omit [CompleteSpace X] [CompleteSpace Y] in
@[simp]
theorem outwardFlowUnit_self (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) (ε : ℤ → Y) (t₀ : ℤ) (c : X) :
    outwardFlowUnit A₀ A₁ ζ ε t₀ c t₀ = c := by
  simp only [outwardFlowUnit, lt_irrefl, ↓reduceIte, sub_self, clmZpow_zero, one_apply_eq_self]
  have h0 : ∀ k : ℕ,
      invFwdWeightedDiff ζ (k + 1)
        (truncInnovationNeg (fun s => projY A₀ A₁ ζ (ε s)) t₀) (t₀ + (k + 1)) = 0 := fun k =>
    invFwdWeightedDiff_truncInnovationNeg_eq_zero_of_gt ζ (k + 1)
      (fun s => projY A₀ A₁ ζ (ε s)) (t₀ := t₀) (t := t₀) (by omega)
  simp [h0]

omit [CompleteSpace Y] in
private lemma outwardFlowUnit_eq_finset_sum_pos {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : ‖ζ‖ = 1) (ε : ℤ → Y) (t₀ : ℤ) (c : X) {t : ℤ} (ht : t₀ < t) :
    outwardFlowUnit A₀ A₁ ζ ε t₀ c t =
      -∑ l ∈ Finset.range (t - t₀).toNat,
        ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
          (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t - l)))) +
      ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (t - t₀).toNat) c := by
  rw [outwardFlowUnit, ite_eq_left ht,
    ← particularCumulation_eq_invBwdWeightedDiff_unit_pos hr hsub hζ
      (fun s => projY A₀ A₁ ζ (ε s)) t₀ t,
    ← clmZpow_neg_natCast, show -((t - t₀).toNat : ℤ) = -(t - t₀) by omega]

omit [CompleteSpace Y] in
private lemma outwardFlowUnit_eq_finset_sum_neg {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : ‖ζ‖ = 1) (ε : ℤ → Y) (t₀ : ℤ) (c : X) {t : ℤ} (ht : t ≤ t₀) :
    outwardFlowUnit A₀ A₁ ζ ε t₀ c t =
      ∑ m ∈ Finset.range (t₀ - t).toNat,
        ((propagatorFinite A₀ A₁ ζ) ^ m)
          (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + (m + 1))))) +
      ((propagatorFinite A₀ A₁ ζ) ^ (t₀ - t).toNat) c := by
  rw [outwardFlowUnit, ite_eq_right (not_lt.mpr ht),
    ← particularCumulation_eq_invFwdWeightedDiff_unit_neg hr hsub hζ
      (fun s => projY A₀ A₁ ζ (ε s)) t₀ t,
    ← clmZpow_natCast, show ((t₀ - t).toNat : ℤ) = t₀ - t by omega]

omit [CompleteSpace Y] in
/-- Subexponentiality of the outward flow on the unit circle $|\zeta| = 1$ for every initial
value $c$. -/
theorem isSubexponentialSeries_outwardFlowUnit {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : ‖ζ‖ = 1) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t₀ : ℤ) (c : X) :
    IsSubexponentialSeries (outwardFlowUnit A₀ A₁ ζ ε t₀ c) := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  refine isSubexponentialSeries_of_bdd_norm_mul_pow fun ρ hρ => ?_
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ < 1 := hρ.2
  let εζ : ℤ → Y := fun s => projY A₀ A₁ ζ (ε s)
  have hεζ : IsSubexponentialSeries εζ := hε.map_clm (projY A₀ A₁ ζ)
  let q : ℝ := (ρ + 1) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hρ_lt_q : ρ < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  let γ : ℝ := (1 + q / ρ) / 2
  have hq_div_ρ : 1 < q / ρ := (one_lt_div hρ0).mpr hρ_lt_q
  have hγ_gt1 : 1 < γ := by dsimp [γ]; linarith
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ_gt1.le
  let u : ℝ := γ * (ρ / q)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    have hγ_lt : γ < q / ρ := by dsimp [γ]; linarith
    have h1 : γ * (ρ / q) < (q / ρ) * (ρ / q) :=
      mul_lt_mul_of_pos_right hγ_lt (div_pos hρ0 hq0)
    have h2 : (q / ρ) * (ρ / q) = 1 := by field_simp [hρ0.ne', hq0.ne']
    dsimp [u]; linarith
  have hγρ0 : 0 ≤ γ * ρ := mul_nonneg hγ0 hρ0.le
  have hγρ1 : γ * ρ < 1 := by
    have hle : γ * ρ ≤ u :=
      mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hq0).mpr (by simpa using mul_le_mul_of_nonneg_left hq1.le hρ0.le)) hγ0
    exact hle.trans_lt hu1
  obtain ⟨C₁, hC₁, hpow_inv⟩ := exists_norm_ringInverse_propagatorFinite_pow_le hr hsub hζ_ne
    (by rw [hζ, inv_one]; exact hγ_gt1)
  obtain ⟨C₂, hC₂, hpow_fwd⟩ := exists_norm_propagatorFinite_pow_le hr hsub
    (by rw [hζ]; exact hγ_gt1)
  let Mq : ℝ := ∑' s : ℤ, ‖εζ s‖ * q ^ s.natAbs
  let K_sum : ℝ := ∑' n : ℕ, (n : ℝ) * u ^ n
  have hK_sum : Summable (fun n : ℕ => (n : ℝ) * u ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := u)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hu0] using hu1)).summable
  let C_fwd : ℝ := C₁ * γ * ‖laurentCoeff A₀ A₁ ζ (-1)‖ * Mq * γ ^ t₀.natAbs * (q⁻¹) ^ t₀.natAbs
  let C_bwd : ℝ := C₂ * ‖laurentCoeff A₀ A₁ ζ (-1)‖ * Mq * γ ^ t₀.natAbs * (q⁻¹) ^ (t₀.natAbs + 1)
  let B₁ : ℝ := C_fwd * ((t₀.natAbs : ℝ) + K_sum) + C₁ * γ ^ t₀.natAbs * ‖c‖
  let B₂ : ℝ := C_bwd * ((t₀.natAbs : ℝ) + K_sum) + C₂ * γ ^ t₀.natAbs * ‖c‖
  refine ⟨max B₁ B₂, fun t => ?_⟩
  have hu_eq : γ ^ t.natAbs * ρ ^ t.natAbs = q ^ t.natAbs * u ^ t.natAbs := by
    calc γ ^ t.natAbs * ρ ^ t.natAbs
        = γ ^ t.natAbs * (q ^ t.natAbs * (ρ / q) ^ t.natAbs) := by
            congr 1; rw [← mul_pow, mul_div_cancel₀ _ hq0.ne']
      _ = q ^ t.natAbs * u ^ t.natAbs := by dsimp [u]; rw [mul_pow]; ring
  by_cases ht : t₀ < t
  · rw [outwardFlowUnit_eq_finset_sum_pos hr hsub hζ ε t₀ c ht]
    have hterm_c : ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (t - t₀).toNat) c‖ *
        ρ ^ t.natAbs ≤ C₁ * γ ^ t₀.natAbs * ‖c‖ := by
      have hγ_pow : γ ^ (t - t₀).toNat ≤ γ ^ t₀.natAbs * γ ^ t.natAbs := by
        rw [← pow_add, add_comm]; exact pow_le_pow_right₀ hγ_gt1.le (by omega)
      calc ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (t - t₀).toNat) c‖ * ρ ^ t.natAbs
          ≤ (C₁ * γ ^ (t - t₀).toNat * ‖c‖) * ρ ^ t.natAbs :=
            mul_le_mul_of_nonneg_right
              ((((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (t - t₀).toNat).le_opNorm c).trans
                (mul_le_mul_of_nonneg_right (hpow_inv _) (norm_nonneg _)))
              (pow_nonneg hρ0.le _)
        _ ≤ (C₁ * (γ ^ t₀.natAbs * γ ^ t.natAbs) * ‖c‖) * ρ ^ t.natAbs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hγ_pow hC₁.le) (norm_nonneg _)) (pow_nonneg hρ0.le _)
        _ = C₁ * γ ^ t₀.natAbs * ‖c‖ * (γ * ρ) ^ t.natAbs := by rw [mul_pow]; ring
        _ ≤ C₁ * γ ^ t₀.natAbs * ‖c‖ :=
            mul_le_of_le_one_right (by positivity) (pow_le_one₀ (n := t.natAbs) hγρ0 hγρ1.le)
    have hsum_le : (∑ l ∈ Finset.range (t - t₀).toNat,
        ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
          (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l)))‖) * ρ ^ t.natAbs ≤
        C_fwd * ((t₀.natAbs : ℝ) + K_sum) := by
      have hterm_l : ∀ l ∈ Finset.range (t - t₀).toNat,
          ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
            (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l)))‖ * ρ ^ t.natAbs ≤
          C_fwd * u ^ t.natAbs := by
        intro l hl; rw [Finset.mem_range] at hl
        have hl_le : l ≤ t₀.natAbs + t.natAbs := by omega
        have hγ_pow : γ ^ l ≤ γ ^ t₀.natAbs * γ ^ t.natAbs := by
          rw [← pow_add]; exact pow_le_pow_right₀ hγ_gt1.le hl_le
        have hs_abs : (t - (l : ℤ)).natAbs ≤ t.natAbs + t₀.natAbs := by omega
        have hq_pow : q ^ (t.natAbs + t₀.natAbs) ≤ q ^ (t - (l : ℤ)).natAbs :=
          pow_le_pow_of_le_one hq0.le hq1.le hs_abs
        have hε_le : ‖εζ (t - l)‖ * q ^ (t - (l : ℤ)).natAbs ≤ Mq :=
          (hεζ q ⟨hq0, hq1⟩).le_tsum (t - (l : ℤ)) (fun _ _ => by positivity)
        have hε_bnd : ‖εζ (t - l)‖ * q ^ t.natAbs ≤ Mq * (q⁻¹) ^ t₀.natAbs := by
          have h1 : ‖εζ (t - l)‖ * (q ^ t.natAbs * q ^ t₀.natAbs) ≤ Mq := by
            rw [← pow_add]; exact (mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _)).trans hε_le
          rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq0 _)]; linarith
        calc ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
                (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l)))‖ * ρ ^ t.natAbs
            ≤ ((C₁ * γ ^ (l + 1)) * (‖laurentCoeff A₀ A₁ ζ (-1)‖ * ‖εζ (t - l)‖)) *
                ρ ^ t.natAbs :=
              mul_le_mul_of_nonneg_right
                ((((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1)).le_opNorm_of_le
                  ((laurentCoeff A₀ A₁ ζ (-1)).le_opNorm _)).trans
                  (mul_le_mul_of_nonneg_right (hpow_inv (l + 1)) (by positivity)))
                (pow_nonneg hρ0.le _)
          _ ≤ ((C₁ * γ * (γ ^ t₀.natAbs * γ ^ t.natAbs)) *
                (‖laurentCoeff A₀ A₁ ζ (-1)‖ * ‖εζ (t - l)‖)) * ρ ^ t.natAbs := by
              rw [pow_succ', ← mul_assoc C₁]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hγ_pow (mul_nonneg hC₁.le hγ0)) (by positivity))
                (pow_nonneg hρ0.le _)
          _ = C₁ * γ * ‖laurentCoeff A₀ A₁ ζ (-1)‖ * γ ^ t₀.natAbs *
                ‖εζ (t - l)‖ * (γ ^ t.natAbs * ρ ^ t.natAbs) := by ring
          _ = C₁ * γ * ‖laurentCoeff A₀ A₁ ζ (-1)‖ * γ ^ t₀.natAbs *
                (‖εζ (t - l)‖ * q ^ t.natAbs) * u ^ t.natAbs := by rw [hu_eq]; ring
          _ ≤ C₁ * γ * ‖laurentCoeff A₀ A₁ ζ (-1)‖ * γ ^ t₀.natAbs *
                (Mq * (q⁻¹) ^ t₀.natAbs) * u ^ t.natAbs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_bnd (by positivity))
                (pow_nonneg hu0 _)
          _ = C_fwd * u ^ t.natAbs := by dsimp [C_fwd]; ring
      have hcount : ((t - t₀).toNat : ℝ) * (C_fwd * u ^ t.natAbs) ≤
          C_fwd * ((t₀.natAbs : ℝ) + K_sum) := by
        have hnat_le : ((t - t₀).toNat : ℝ) ≤ (t₀.natAbs : ℝ) + (t.natAbs : ℝ) := by
          exact_mod_cast (by omega : (t - t₀).toNat ≤ t₀.natAbs + t.natAbs)
        have hK_le : (t.natAbs : ℝ) * u ^ t.natAbs ≤ K_sum :=
          hK_sum.le_tsum t.natAbs (fun _ _ => by positivity)
        have hC_nn : 0 ≤ C_fwd := by dsimp [C_fwd]; positivity
        calc ((t - t₀).toNat : ℝ) * (C_fwd * u ^ t.natAbs)
            = C_fwd * (((t - t₀).toNat : ℝ) * u ^ t.natAbs) := by ring
          _ ≤ C_fwd * (((t₀.natAbs : ℝ) + (t.natAbs : ℝ)) * u ^ t.natAbs) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hnat_le (pow_nonneg hu0 _)) hC_nn
          _ = C_fwd * ((t₀.natAbs : ℝ) * u ^ t.natAbs + (t.natAbs : ℝ) * u ^ t.natAbs) := by ring
          _ ≤ C_fwd * ((t₀.natAbs : ℝ) * 1 + K_sum) :=
              mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left (pow_le_one₀ (n := t.natAbs) hu0 hu1.le)
                  (Nat.cast_nonneg _)) hK_le) hC_nn
          _ = C_fwd * ((t₀.natAbs : ℝ) + K_sum) := by ring
      calc (∑ l ∈ Finset.range (t - t₀).toNat,
            ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
              (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l)))‖) * ρ ^ t.natAbs
          = ∑ l ∈ Finset.range (t - t₀).toNat,
              ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
                (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l)))‖ * ρ ^ t.natAbs := Finset.sum_mul _ _ _
        _ ≤ ∑ _l ∈ Finset.range (t - t₀).toNat, C_fwd * u ^ t.natAbs :=
            Finset.sum_le_sum hterm_l
        _ = ((t - t₀).toNat : ℝ) * (C_fwd * u ^ t.natAbs) := by simp
        _ ≤ C_fwd * ((t₀.natAbs : ℝ) + K_sum) := hcount
    have htri : ‖-∑ l ∈ Finset.range (t - t₀).toNat,
            ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
              (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l))) +
            ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (t - t₀).toNat) c‖ ≤
        (∑ l ∈ Finset.range (t - t₀).toNat,
            ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
              (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l)))‖) +
          ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (t - t₀).toNat) c‖ := by
      refine (norm_add_le _ _).trans ?_; rw [norm_neg]; exact add_le_add_left (norm_sum_le _ _) _
    calc _ ≤ ((∑ l ∈ Finset.range (t - t₀).toNat,
            ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
              (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l)))‖) +
            ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (t - t₀).toNat) c‖) *
            ρ ^ t.natAbs := mul_le_mul_of_nonneg_right htri (pow_nonneg hρ0.le _)
      _ = (∑ l ∈ Finset.range (t - t₀).toNat,
            ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
              (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l)))‖) * ρ ^ t.natAbs +
          ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (t - t₀).toNat) c‖ * ρ ^ t.natAbs :=
            add_mul _ _ _
      _ ≤ max B₁ B₂ := (add_le_add hsum_le hterm_c).trans (le_max_left B₁ B₂)
  · rw [not_lt] at ht
    rw [outwardFlowUnit_eq_finset_sum_neg hr hsub hζ ε t₀ c ht]
    have hterm_c : ‖((propagatorFinite A₀ A₁ ζ) ^ (t₀ - t).toNat) c‖ *
        ρ ^ t.natAbs ≤ C₂ * γ ^ t₀.natAbs * ‖c‖ := by
      have hγ_pow : γ ^ (t₀ - t).toNat ≤ γ ^ t₀.natAbs * γ ^ t.natAbs := by
        rw [← pow_add, add_comm]; exact pow_le_pow_right₀ hγ_gt1.le (by omega)
      calc ‖((propagatorFinite A₀ A₁ ζ) ^ (t₀ - t).toNat) c‖ * ρ ^ t.natAbs
          ≤ (C₂ * γ ^ (t₀ - t).toNat * ‖c‖) * ρ ^ t.natAbs :=
            mul_le_mul_of_nonneg_right
              ((((propagatorFinite A₀ A₁ ζ) ^ (t₀ - t).toNat).le_opNorm c).trans
                (mul_le_mul_of_nonneg_right (hpow_fwd _) (norm_nonneg _)))
              (pow_nonneg hρ0.le _)
        _ ≤ (C₂ * (γ ^ t₀.natAbs * γ ^ t.natAbs) * ‖c‖) * ρ ^ t.natAbs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hγ_pow hC₂.le) (norm_nonneg _)) (pow_nonneg hρ0.le _)
        _ = C₂ * γ ^ t₀.natAbs * ‖c‖ * (γ * ρ) ^ t.natAbs := by rw [mul_pow]; ring
        _ ≤ C₂ * γ ^ t₀.natAbs * ‖c‖ :=
            mul_le_of_le_one_right (by positivity) (pow_le_one₀ (n := t.natAbs) hγρ0 hγρ1.le)
    have hsum_le : (∑ m ∈ Finset.range (t₀ - t).toNat,
        ‖((propagatorFinite A₀ A₁ ζ) ^ m)
          (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1))))‖) * ρ ^ t.natAbs ≤
        C_bwd * ((t₀.natAbs : ℝ) + K_sum) := by
      have hterm_m : ∀ m ∈ Finset.range (t₀ - t).toNat,
          ‖((propagatorFinite A₀ A₁ ζ) ^ m)
            (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1))))‖ * ρ ^ t.natAbs ≤
          C_bwd * u ^ t.natAbs := by
        intro m hm; rw [Finset.mem_range] at hm
        have hm_le : m ≤ t₀.natAbs + t.natAbs := by omega
        have hγ_pow : γ ^ m ≤ γ ^ t₀.natAbs * γ ^ t.natAbs := by
          rw [← pow_add]; exact pow_le_pow_right₀ hγ_gt1.le hm_le
        have hs_abs : (t + ((m : ℤ) + 1)).natAbs ≤ t.natAbs + (t₀.natAbs + 1) := by omega
        have hq_pow : q ^ (t.natAbs + (t₀.natAbs + 1)) ≤ q ^ (t + ((m : ℤ) + 1)).natAbs :=
          pow_le_pow_of_le_one hq0.le hq1.le hs_abs
        have hε_le : ‖εζ (t + (m + 1))‖ * q ^ (t + ((m : ℤ) + 1)).natAbs ≤ Mq :=
          (hεζ q ⟨hq0, hq1⟩).le_tsum (t + ((m : ℤ) + 1)) (fun _ _ => by positivity)
        have hε_bnd : ‖εζ (t + (m + 1))‖ * q ^ t.natAbs ≤ Mq * (q⁻¹) ^ (t₀.natAbs + 1) := by
          have h1 : ‖εζ (t + (m + 1))‖ * (q ^ t.natAbs * q ^ (t₀.natAbs + 1)) ≤ Mq := by
            rw [← pow_add]; exact (mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _)).trans hε_le
          rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq0 _)]; linarith
        calc ‖((propagatorFinite A₀ A₁ ζ) ^ m)
                (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1))))‖ * ρ ^ t.natAbs
            ≤ ((C₂ * γ ^ m) * (‖laurentCoeff A₀ A₁ ζ (-1)‖ * ‖εζ (t + (m + 1))‖)) *
                ρ ^ t.natAbs :=
              mul_le_mul_of_nonneg_right
                ((((propagatorFinite A₀ A₁ ζ) ^ m).le_opNorm_of_le
                  ((laurentCoeff A₀ A₁ ζ (-1)).le_opNorm _)).trans
                  (mul_le_mul_of_nonneg_right (hpow_fwd m) (by positivity)))
                (pow_nonneg hρ0.le _)
          _ ≤ ((C₂ * (γ ^ t₀.natAbs * γ ^ t.natAbs)) *
                (‖laurentCoeff A₀ A₁ ζ (-1)‖ * ‖εζ (t + (m + 1))‖)) * ρ ^ t.natAbs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hγ_pow hC₂.le) (by positivity)) (pow_nonneg hρ0.le _)
          _ = C₂ * ‖laurentCoeff A₀ A₁ ζ (-1)‖ * γ ^ t₀.natAbs *
                ‖εζ (t + (m + 1))‖ * (γ ^ t.natAbs * ρ ^ t.natAbs) := by ring
          _ = C₂ * ‖laurentCoeff A₀ A₁ ζ (-1)‖ * γ ^ t₀.natAbs *
                (‖εζ (t + (m + 1))‖ * q ^ t.natAbs) * u ^ t.natAbs := by rw [hu_eq]; ring
          _ ≤ C₂ * ‖laurentCoeff A₀ A₁ ζ (-1)‖ * γ ^ t₀.natAbs *
                (Mq * (q⁻¹) ^ (t₀.natAbs + 1)) * u ^ t.natAbs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_bnd (by positivity))
                (pow_nonneg hu0 _)
          _ = C_bwd * u ^ t.natAbs := by dsimp [C_bwd]; ring
      have hcount : ((t₀ - t).toNat : ℝ) * (C_bwd * u ^ t.natAbs) ≤
          C_bwd * ((t₀.natAbs : ℝ) + K_sum) := by
        have hnat_le : ((t₀ - t).toNat : ℝ) ≤ (t₀.natAbs : ℝ) + (t.natAbs : ℝ) := by
          exact_mod_cast (by omega : (t₀ - t).toNat ≤ t₀.natAbs + t.natAbs)
        have hK_le : (t.natAbs : ℝ) * u ^ t.natAbs ≤ K_sum :=
          hK_sum.le_tsum t.natAbs (fun _ _ => by positivity)
        have hC_nn : 0 ≤ C_bwd := by dsimp [C_bwd]; positivity
        calc ((t₀ - t).toNat : ℝ) * (C_bwd * u ^ t.natAbs)
            = C_bwd * (((t₀ - t).toNat : ℝ) * u ^ t.natAbs) := by ring
          _ ≤ C_bwd * (((t₀.natAbs : ℝ) + (t.natAbs : ℝ)) * u ^ t.natAbs) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hnat_le (pow_nonneg hu0 _)) hC_nn
          _ = C_bwd * ((t₀.natAbs : ℝ) * u ^ t.natAbs + (t.natAbs : ℝ) * u ^ t.natAbs) := by ring
          _ ≤ C_bwd * ((t₀.natAbs : ℝ) * 1 + K_sum) :=
              mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left (pow_le_one₀ (n := t.natAbs) hu0 hu1.le)
                  (Nat.cast_nonneg _)) hK_le) hC_nn
          _ = C_bwd * ((t₀.natAbs : ℝ) + K_sum) := by ring
      calc (∑ m ∈ Finset.range (t₀ - t).toNat,
            ‖((propagatorFinite A₀ A₁ ζ) ^ m)
              (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1))))‖) * ρ ^ t.natAbs
          = ∑ m ∈ Finset.range (t₀ - t).toNat,
              ‖((propagatorFinite A₀ A₁ ζ) ^ m)
                (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1))))‖ * ρ ^ t.natAbs :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _m ∈ Finset.range (t₀ - t).toNat, C_bwd * u ^ t.natAbs :=
            Finset.sum_le_sum hterm_m
        _ = ((t₀ - t).toNat : ℝ) * (C_bwd * u ^ t.natAbs) := by simp
        _ ≤ C_bwd * ((t₀.natAbs : ℝ) + K_sum) := hcount
    calc _ ≤ ((∑ m ∈ Finset.range (t₀ - t).toNat,
            ‖((propagatorFinite A₀ A₁ ζ) ^ m)
              (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1))))‖) +
            ‖((propagatorFinite A₀ A₁ ζ) ^ (t₀ - t).toNat) c‖) * ρ ^ t.natAbs :=
          mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
            (add_le_add_left (norm_sum_le _ _) _)) (pow_nonneg hρ0.le _)
      _ = (∑ m ∈ Finset.range (t₀ - t).toNat,
            ‖((propagatorFinite A₀ A₁ ζ) ^ m)
              (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1))))‖) * ρ ^ t.natAbs +
          ‖((propagatorFinite A₀ A₁ ζ) ^ (t₀ - t).toNat) c‖ * ρ ^ t.natAbs := add_mul _ _ _
      _ ≤ max B₁ B₂ := (add_le_add hsum_le hterm_c).trans (le_max_right B₁ B₂)

/-- Theorem 1 (`mr:thm1`, part `(iii)`): outward two-branch flow representation on $X_\zeta$ for
$|\zeta| = 1$, with universal subexponentiality for every $c \in X_\zeta$. -/
theorem flowRepresentation_unit {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : ‖ζ‖ = 1) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t₀ : ℤ) :
    let Xζ := LinearMap.range (projX A₀ A₁ ζ).toLinearMap
    let εζ := fun s => projY A₀ A₁ ζ (ε s)
    (∀ c ∈ Xζ,
      let xζ := outwardFlowUnit A₀ A₁ ζ ε t₀ c
      (∀ t : ℤ, xζ t ∈ Xζ) ∧
      IsAR1Solution A₀ A₁ xζ εζ ∧
      xζ t₀ = c ∧
      IsSubexponentialSeries xζ) ∧
    (∀ xζ : ℤ → X, (∀ t : ℤ, xζ t ∈ Xζ) → IsAR1Solution A₀ A₁ xζ εζ →
      ∀ t : ℤ, xζ t = outwardFlowUnit A₀ A₁ ζ ε t₀ (xζ t₀) t) := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  intro Xζ εζ
  refine ⟨?_, ?_⟩
  · intro c hc xζ
    have hxζ_mem : ∀ t : ℤ, xζ t ∈ Xζ := by
      intro t
      have hR1 : ∀ s : ℤ, laurentCoeff A₀ A₁ ζ (-1) (εζ s) ∈ Xζ := fun s => by
        rw [mem_range_projX_iff hr hsub]
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun
          (projX_comp_laurentCoeff_neg hr hsub 0) (εζ s)
      by_cases ht : t₀ < t
      · dsimp [xζ]
        rw [outwardFlowUnit_eq_finset_sum_pos hr hsub hζ ε t₀ c ht, ← clmZpow_neg_natCast]
        exact Xζ.add_mem (Xζ.neg_mem (Xζ.sum_mem fun l _ =>
          mapsTo_clmZpow_propagatorFinite_range_projX hr hsub hζ_ne (-((l + 1 : ℕ) : ℤ)) (hR1 _)))
          (mapsTo_clmZpow_propagatorFinite_range_projX hr hsub hζ_ne (-((t - t₀).toNat : ℤ)) hc)
      · rw [not_lt] at ht
        dsimp [xζ]; rw [outwardFlowUnit_eq_finset_sum_neg hr hsub hζ ε t₀ c ht, ← clmZpow_natCast]
        exact Xζ.add_mem (Xζ.sum_mem fun m _ =>
          mapsTo_clmZpow_propagatorFinite_range_projX hr hsub hζ_ne (m : ℤ) (hR1 _))
          (mapsTo_clmZpow_propagatorFinite_range_projX hr hsub hζ_ne ((t₀ - t).toNat : ℤ) hc)
    have hxζ_sol : IsAR1Solution A₀ A₁ xζ εζ := by
      change IsAR1Solution A₀ A₁ xζ (fun s => projY A₀ A₁ ζ (ε s))
      intro t
      by_cases ht : t₀ < t
      · rw [← (isAR1Solution_iff_projected_recursion_finite hr hsub hζ_ne hxζ_mem ε).mpr ?_ t]
        intro s
        by_cases hs : t₀ < s
        · have hcur := outwardFlowUnit_eq_finset_sum_pos hr hsub hζ ε t₀ c hs
          have hprev : outwardFlowUnit A₀ A₁ ζ ε t₀ c (s - 1) =
              -∑ l ∈ Finset.range (s - 1 - t₀).toNat,
                ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
                  (laurentCoeff A₀ A₁ ζ (-1) (εζ (s - 1 - l))) +
              ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (s - 1 - t₀).toNat) c := by
            by_cases hs1 : t₀ < s - 1
            · exact outwardFlowUnit_eq_finset_sum_pos hr hsub hζ ε t₀ c hs1
            · have heq : s - 1 = t₀ := by omega
              simp [heq]
          have hsplit : (s - t₀).toNat = (s - 1 - t₀).toNat + 1 := by omega
          calc outwardFlowUnit A₀ A₁ ζ ε t₀ c s
              = -∑ l ∈ Finset.range ((s - 1 - t₀).toNat + 1),
                  ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
                    (laurentCoeff A₀ A₁ ζ (-1) (εζ (s - l))) +
                ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ ((s - 1 - t₀).toNat + 1)) c := by
                  rw [hcur, hsplit]
            _ = -(((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (0 + 1))
                  (laurentCoeff A₀ A₁ ζ (-1) (εζ (s - (0 : ℕ)))) +
                ∑ k ∈ Finset.range (s - 1 - t₀).toNat,
                  ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (k + 1 + 1))
                    (laurentCoeff A₀ A₁ ζ (-1) (εζ (s - ((k + 1 : ℕ) : ℤ))))) +
                ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ ((s - 1 - t₀).toNat + 1)) c := by
                  rw [Finset.sum_range_succ', add_comm (∑ k ∈ Finset.range _, _)]
            _ = -((Ring.inverse (propagatorFinite A₀ A₁ ζ))
                  (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε s)))) +
                (Ring.inverse (propagatorFinite A₀ A₁ ζ))
                  (outwardFlowUnit A₀ A₁ ζ ε t₀ c (s - 1)) := by
                  rw [hprev, map_add, map_neg, map_sum]
                  have hterm0 : ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (0 + 1))
                      (laurentCoeff A₀ A₁ ζ (-1) (εζ (s - (0 : ℕ)))) =
                      (Ring.inverse (propagatorFinite A₀ A₁ ζ))
                        (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε s))) := by
                    simp [εζ]
                  have hsum_shift : ∑ k ∈ Finset.range (s - 1 - t₀).toNat,
                      ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (k + 1 + 1))
                        (laurentCoeff A₀ A₁ ζ (-1) (εζ (s - ((k + 1 : ℕ) : ℤ)))) =
                      ∑ k ∈ Finset.range (s - 1 - t₀).toNat,
                        (Ring.inverse (propagatorFinite A₀ A₁ ζ))
                          (((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (k + 1))
                            (laurentCoeff A₀ A₁ ζ (-1) (εζ (s - 1 - k)))) := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [show s - ((k + 1 : ℕ) : ℤ) = s - 1 - (k : ℤ) by push_cast; ring,
                      pow_succ', mul_apply_eq_comp]
                  have hc_shift : ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^
                      ((s - 1 - t₀).toNat + 1)) c =
                      (Ring.inverse (propagatorFinite A₀ A₁ ζ))
                        (((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (s - 1 - t₀).toNat) c) := by
                    rw [pow_succ', mul_apply_eq_comp]
                  rw [hterm0, hsum_shift, hc_shift]; abel
        · rw [not_lt] at hs
          have hcur := outwardFlowUnit_eq_finset_sum_neg hr hsub hζ ε t₀ c hs
          have hprev := outwardFlowUnit_eq_finset_sum_neg hr hsub hζ ε t₀ c (by omega : s - 1 ≤ t₀)
          have hsplit : (t₀ - (s - 1)).toNat = (t₀ - s).toNat + 1 := by omega
          have hinv := DFunLike.congr_fun
            (ringInverse_propagatorFinite_mul_self hr hsub hζ_ne)
            (laurentCoeff A₀ A₁ ζ (-1) (εζ s))
          simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv
          have hprev_expand : (Ring.inverse (propagatorFinite A₀ A₁ ζ))
              (outwardFlowUnit A₀ A₁ ζ ε t₀ c (s - 1)) =
              (Ring.inverse (propagatorFinite A₀ A₁ ζ))
                (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε s))) +
              outwardFlowUnit A₀ A₁ ζ ε t₀ c s := by
            rw [hprev, hsplit, Finset.sum_range_succ', map_add, map_add, map_sum, hcur]
            have h0 : (Ring.inverse (propagatorFinite A₀ A₁ ζ))
                (((propagatorFinite A₀ A₁ ζ) ^ 0)
                  (laurentCoeff A₀ A₁ ζ (-1) (εζ (s - 1 + ((0 : ℕ) + 1))))) =
                (Ring.inverse (propagatorFinite A₀ A₁ ζ))
                  (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε s))) := by
              have hidx : s - 1 + ((0 : ℕ) + 1) = s := by norm_num
              rw [hidx, pow_zero, one_apply_eq_self]
            have hsum_id : ∑ k ∈ Finset.range (t₀ - s).toNat,
                (Ring.inverse (propagatorFinite A₀ A₁ ζ))
                  (((propagatorFinite A₀ A₁ ζ) ^ (k + 1))
                    (laurentCoeff A₀ A₁ ζ (-1) (εζ (s - 1 + ((k + 1 : ℕ) + 1))))) =
                ∑ k ∈ Finset.range (t₀ - s).toNat,
                  ((propagatorFinite A₀ A₁ ζ) ^ k)
                    (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (s + (k + 1))))) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [show s - 1 + (((k + 1 : ℕ) : ℤ) + 1) = s + ((k : ℤ) + 1) by push_cast; ring,
                pow_succ', mul_apply_eq_comp]
              simpa [mul_apply_eq_comp] using
                DFunLike.congr_fun (ringInverse_propagatorFinite_mul_self hr hsub hζ_ne) _
            have hc_id : (Ring.inverse (propagatorFinite A₀ A₁ ζ))
                (((propagatorFinite A₀ A₁ ζ) ^ ((t₀ - s).toNat + 1)) c) =
                ((propagatorFinite A₀ A₁ ζ) ^ (t₀ - s).toNat) c := by
              rw [pow_succ', mul_apply_eq_comp]
              simpa [mul_apply_eq_comp] using
                DFunLike.congr_fun (ringInverse_propagatorFinite_mul_self hr hsub hζ_ne) _
            rw [h0, hsum_id, hc_id]; abel
          rw [hprev_expand]; abel
      · rw [not_lt] at ht
        rw [← (isAR1Solution_iff_projected_recursion_finite_bwd hr hsub hζ_ne hxζ_mem ε).mpr ?_ t]
        intro s
        by_cases hs : s + 1 ≤ t₀
        · have hcur := outwardFlowUnit_eq_finset_sum_neg hr hsub hζ ε t₀ c (by omega : s ≤ t₀)
          have hnext := outwardFlowUnit_eq_finset_sum_neg hr hsub hζ ε t₀ c hs
          have hsplit : (t₀ - s).toNat = (t₀ - (s + 1)).toNat + 1 := by omega
          calc outwardFlowUnit A₀ A₁ ζ ε t₀ c s
              = ∑ m ∈ Finset.range ((t₀ - (s + 1)).toNat + 1),
                  ((propagatorFinite A₀ A₁ ζ) ^ m)
                    (laurentCoeff A₀ A₁ ζ (-1) (εζ (s + (m + 1)))) +
                ((propagatorFinite A₀ A₁ ζ) ^ ((t₀ - (s + 1)).toNat + 1)) c := by
                  rw [hcur, hsplit]
            _ = laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (s + 1))) +
                (propagatorFinite A₀ A₁ ζ) (outwardFlowUnit A₀ A₁ ζ ε t₀ c (s + 1)) := by
                  rw [Finset.sum_range_succ', hnext, map_add, map_sum]
                  have hterm0 : ((propagatorFinite A₀ A₁ ζ) ^ 0)
                      (laurentCoeff A₀ A₁ ζ (-1) (εζ (s + ((0 : ℕ) + 1)))) =
                      laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (s + 1))) := by
                    have hidx : s + ((0 : ℕ) + 1) = s + 1 := by norm_num
                    rw [hidx, pow_zero, one_apply_eq_self]
                  have hsum_shift : ∑ k ∈ Finset.range (t₀ - (s + 1)).toNat,
                      ((propagatorFinite A₀ A₁ ζ) ^ (k + 1))
                        (laurentCoeff A₀ A₁ ζ (-1) (εζ (s + ((k + 1 : ℕ) + 1)))) =
                      ∑ k ∈ Finset.range (t₀ - (s + 1)).toNat,
                        (propagatorFinite A₀ A₁ ζ)
                          (((propagatorFinite A₀ A₁ ζ) ^ k)
                            (laurentCoeff A₀ A₁ ζ (-1) (εζ (s + 1 + (k + 1))))) := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    have hidx : s + (((k + 1 : ℕ) : ℤ) + 1) = s + 1 + ((k : ℤ) + 1) := by
                      push_cast; ring
                    rw [hidx, pow_succ', mul_apply_eq_comp]
                  have hc_shift : ((propagatorFinite A₀ A₁ ζ) ^ ((t₀ - (s + 1)).toNat + 1)) c =
                      (propagatorFinite A₀ A₁ ζ)
                        (((propagatorFinite A₀ A₁ ζ) ^ (t₀ - (s + 1)).toNat) c) := by
                    rw [pow_succ', mul_apply_eq_comp]
                  rw [hterm0, hsum_shift, hc_shift]; abel
        · rw [not_le] at hs
          have hnext := outwardFlowUnit_eq_finset_sum_pos hr hsub hζ ε t₀ c hs
          have hinv := DFunLike.congr_fun
            (propagatorFinite_mul_ringInverse hr hsub hζ_ne)
            (laurentCoeff A₀ A₁ ζ (-1) (εζ (s + 1)))
          simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv
          by_cases hs0 : t₀ < s
          · have hcur := outwardFlowUnit_eq_finset_sum_pos hr hsub hζ ε t₀ c hs0
            have hsplit : (s + 1 - t₀).toNat = (s - t₀).toNat + 1 := by omega
            have hnext_expand : (propagatorFinite A₀ A₁ ζ)
                (outwardFlowUnit A₀ A₁ ζ ε t₀ c (s + 1)) =
                -(laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (s + 1)))) +
                outwardFlowUnit A₀ A₁ ζ ε t₀ c s := by
              rw [hnext, hsplit, Finset.sum_range_succ', map_add, map_neg, map_add, map_sum, hcur]
              have h0 : (propagatorFinite A₀ A₁ ζ)
                  (((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (0 + 1))
                    (laurentCoeff A₀ A₁ ζ (-1) (εζ (s + 1 - (0 : ℕ))))) =
                  laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (s + 1))) := by
                simpa [εζ] using hinv
              have hsum_id : ∑ k ∈ Finset.range (s - t₀).toNat,
                  (propagatorFinite A₀ A₁ ζ)
                    (((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (k + 1 + 1))
                      (laurentCoeff A₀ A₁ ζ (-1) (εζ (s + 1 - ((k + 1 : ℕ) : ℤ))))) =
                  ∑ k ∈ Finset.range (s - t₀).toNat,
                    ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (k + 1))
                      (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (s - k)))) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [show s + 1 - ((k + 1 : ℕ) : ℤ) = s - (k : ℤ) by push_cast; ring,
                  pow_succ', mul_apply_eq_comp]
                simpa [mul_apply_eq_comp] using
                  DFunLike.congr_fun (propagatorFinite_mul_ringInverse hr hsub hζ_ne) _
              have hc_id : (propagatorFinite A₀ A₁ ζ)
                  (((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ ((s - t₀).toNat + 1)) c) =
                  ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (s - t₀).toNat) c := by
                rw [pow_succ', mul_apply_eq_comp]
                simpa [mul_apply_eq_comp] using
                  DFunLike.congr_fun (propagatorFinite_mul_ringInverse hr hsub hζ_ne) _
              rw [h0, hsum_id, hc_id]; abel
            rw [hnext_expand]; abel
          · have heq : s = t₀ := by omega
            subst heq
            have h1 : (s + 1 - s).toNat = 1 := by omega
            dsimp [xζ]
            rw [outwardFlowUnit_self, hnext, h1, Finset.sum_range_one, pow_one,
              map_add, map_neg]
            have h0 : (propagatorFinite A₀ A₁ ζ)
                ((Ring.inverse (propagatorFinite A₀ A₁ ζ))
                  (laurentCoeff A₀ A₁ ζ (-1) (εζ (s + 1 - (0 : ℕ))))) =
                laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (s + 1))) := by
              simpa [εζ] using hinv
            have hc1 : (propagatorFinite A₀ A₁ ζ)
                ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) c) = c := by
              simpa [mul_apply_eq_comp] using
                DFunLike.congr_fun (propagatorFinite_mul_ringInverse hr hsub hζ_ne) c
            rw [h0, hc1]; abel
    exact ⟨hxζ_mem, hxζ_sol, outwardFlowUnit_self A₀ A₁ ζ ε t₀ c,
      isSubexponentialSeries_outwardFlowUnit hr hsub hζ hε t₀ c⟩
  · intro xζ hxζ hsol t
    by_cases ht : t₀ < t
    · have hrec := (isAR1Solution_iff_projected_recursion_finite hr hsub hζ_ne hxζ ε).mp hsol
      have hit := fwd_recursion_iterate hrec t (t - t₀).toNat
      rw [show t - ((t - t₀).toNat : ℤ) = t₀ by omega] at hit
      rw [outwardFlowUnit_eq_finset_sum_pos hr hsub hζ ε t₀ (xζ t₀) ht, hit]
    · rw [not_lt] at ht
      have hrec := (isAR1Solution_iff_projected_recursion_finite_bwd hr hsub hζ_ne hxζ ε).mp hsol
      have hit := bwd_recursion_iterate
        (b := fun s => laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε s))) hrec t (t₀ - t).toNat
      rw [show t + ((t₀ - t).toNat : ℤ) = t₀ by omega] at hit
      rw [outwardFlowUnit_eq_finset_sum_neg hr hsub hζ ε t₀ (xζ t₀) ht, hit]

end FlowUnit

end Papers.arxiv_2609_17960
