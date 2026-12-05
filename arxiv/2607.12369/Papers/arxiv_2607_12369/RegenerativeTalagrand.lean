module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.HoffmannJorgensen
public import Papers.arxiv_2607_12369.RegenerativeOrlicz

import PaperLib.Probability.EmpiricalProcess.Bousquet
import PaperLib.Probability.EmpiricalProcess.Chaining
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import PaperLib.Probability.Independence.MontgomerySmith
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic

/-!
# Regenerative Talagrand Excursion Concentration (`lemma_talagrand`)

Formalizes the generalized monotone-class empirical process bounds, the truncated-plus-unbounded
i.i.d. excursion block tail inequality, and the regenerative excursion Talagrand concentration
inequality of Banerjee, Lei, and Mehrotra, *"Nonparametric Multi Change Point Detection for Markov
Chains via Adaptive Clustering"* (`arXiv:2607.12369v1`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Arithmetic, Logarithmic, and Exponential Absorption Helpers -/

private lemma dyadic_mono_log (k : ℕ) : 2 * ((k : ℝ) + 1) ≤ (2 * (3 / 2 : ℝ) ^ k) ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show (2 * (3 / 2 : ℝ) ^ (k + 1)) ^ 2 = (9 / 4) * (2 * (3 / 2 : ℝ) ^ k) ^ 2 by
      rw [pow_succ]; ring, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma quantize_unit_bnd {M : ℕ} (hM : 0 < M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let b := min (M - 1) ⌊(M : ℝ) * p⌋₊
    (b : ℝ) ≤ (M : ℝ) * p ∧ (M : ℝ) * p ≤ (b : ℝ) + 1 := by
  dsimp only
  have hm0 : 0 ≤ (M : ℝ) * p := mul_nonneg (Nat.cast_nonneg M) hp0
  rcases le_or_gt ⌊(M : ℝ) * p⌋₊ (M - 1) with hle | hgt
  · rw [min_eq_right hle]; exact ⟨Nat.floor_le hm0, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_left hgt.le, Nat.cast_sub hM, Nat.cast_one]
    have h1 := (Nat.cast_le.mpr (by omega : M ≤ ⌊(M : ℝ) * p⌋₊)).trans (Nat.floor_le hm0)
    have h2 := mul_le_of_le_one_right (Nat.cast_nonneg M) hp1
    exact ⟨by linarith, by linarith⟩

private lemma twelve_mul_four_pow_le_exp (k : ℕ) :
    (12 : ℝ) * 4 ^ k ≤ Real.exp (4 * ((k : ℝ) + 1)) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he4 : (12 : ℝ) ≤ Real.exp 4 :=
    (by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans ((pow_le_pow_left₀ zero_le_two he1 4).trans_eq (by
      rw [← Real.exp_nat_mul]; norm_num))
  have hpow : (4 : ℝ) ^ k ≤ Real.exp (4 * (k : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) he4) k).trans_eq (by
      rw [← Real.exp_nat_mul]; ring_nf)
  calc (12 : ℝ) * 4 ^ k ≤ Real.exp 4 * Real.exp (4 * (k : ℝ)) :=
        mul_le_mul he4 hpow (by positivity) (Real.exp_nonneg 4)
    _ = Real.exp (4 * ((k : ℝ) + 1)) := by rw [← Real.exp_add]; ring_nf

private lemma exists_dyadic_interval {D ε : ℝ} (hD : 0 < D) (hε0 : 0 < ε) (hεD : ε ≤ D) :
    ∃ k : ℕ, D / 2 ^ (k + 1) < ε ∧ ε ≤ D / 2 ^ k := by
  have hpos : 0 < D / ε := div_pos hD hε0
  let S : ℕ → Prop := fun m ↦ D / (2 : ℝ) ^ m < ε
  have hex : ∃ m, S m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (D / ε) one_lt_two
    refine ⟨m, ?_⟩
    change D / (2 : ℝ) ^ m < ε
    rw [div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hε0).mp hm).trans_eq (mul_comm _ _)
  classical
  let k₀ := Nat.find hex
  have hk₀_spec : D / (2 : ℝ) ^ k₀ < ε := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    rw [Nat.eq_zero_of_not_pos hk0, pow_zero, div_one] at hk₀_spec
    linarith
  refine ⟨k₀ - 1, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel hk₀_pos]
  · by_contra hlt; push Not at hlt
    exact Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one) hlt

private lemma prob_le_exp_of_le_half_and_mul_exp {p x : ℝ} (hp_half : p ≤ 1 / 2)
    (hx : 0 ≤ x) (hp_mul : p ≤ 50 * Real.exp (-x)) : p ≤ Real.exp (-x / 1000) := by
  rcases le_or_gt x (1000 * Real.log 2) with hle | hgt
  · calc p ≤ 1 / 2 := hp_half
      _ = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
      _ ≤ Real.exp (-x / 1000) := Real.exp_le_exp.mpr (by linarith)
  · have hlog50 : Real.log 50 ≤ 6 * Real.log 2 :=
      (Real.log_le_log (by norm_num) (by norm_num : (50 : ℝ) ≤ 2 ^ 6)).trans_eq (by
        rw [Real.log_pow]; norm_num)
    have hexp50 : (50 : ℝ) ≤ Real.exp ((999 / 1000) * x) :=
      (Real.exp_log (by norm_num)).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    calc p ≤ 50 * Real.exp (-x) := hp_mul
      _ ≤ Real.exp ((999 / 1000) * x) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hexp50 (Real.exp_nonneg _)
      _ = Real.exp (-x / 1000) := by rw [← Real.exp_add]; congr 1; ring

private lemma one_fifth_le_log_five_fourths : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hp : Real.exp (1 / 5 : ℝ) ^ 5 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (hp.trans_le (by linarith))
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h5)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hp : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (hp.trans_le (by linarith))
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 :=
  (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num)).le)

private lemma bddAbove_partialSum_of_le {E ι : Type*} {M : ℕ}
    {f : ι → (ℕ → E × Bool) → ℝ} {C : (ℕ → E × Bool) → ℝ} (hC : ∀ q b, |f q b| ≤ C b)
    (B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool)) (m : ℕ) (ω : ℕ → E × Bool) :
    BddAbove (Set.range fun q : ι ↦
      |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), f q (B k ω)|) := by
  refine ⟨∑ k : Fin M, C (B k ω), ?_⟩
  rintro _ ⟨q, rfl⟩
  calc |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), f q (B k ω)|
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), |f q (B k ω)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ, |f q (B k ω)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
          (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ ∑ k : Fin M, C (B k ω) := Finset.sum_le_sum fun k _ ↦ hC q (B k ω)

/-! ### 2. Generalized Monotone-Class Covering, Dudley Entropy, and Block Rademacher Bounds -/

private lemma coveringNumber_truncated_monotone {E ι : Type*} [MeasurableSpace E]
    [Nonempty ι] [LinearOrder ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (hmono : ∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x)
    {M : ℕ} (hM : 0 < M) (κ₁ ε : ℝ) (hε : 0 < ε)
    (π : Measure E) [IsProbabilityMeasure π] (x : Fin M → (ℕ → E × Bool)) (S_N : Finset ι) :
    let w_lo : (ℕ → E × Bool) → ℝ := fun b ↦ if regenCycleReal b ≤ κ₁ then regenCycleReal b else 0
    let W_sum := ∑ k : Fin M, w_lo (x k) ^ 2
    let σ_x := √((M : ℝ)⁻¹ * W_sum)
    let D := 2 * σ_x
    let φ_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦
      if regenCycleReal b ≤ κ₁ then
        regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b
      else 0
    let ℱ_set : Set ((ℕ → E × Bool) → ℝ) := insert 0 (φ_lo '' (S_N : Set ι))
    (∀ f ∈ ℱ_set, ∀ g ∈ ℱ_set, empiricalL2Dist x f g ≤ D) ∧
    (0 < D → ε ≤ D →
      ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ_set)).toNat : ℝ) ≤
        D ^ 2 / ε ^ 2 + 2) := by
  classical
  intro w_lo W_sum σ_x D φ_lo ℱ_set
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hw_nn (b : ℕ → E × Bool) : 0 ≤ w_lo b := by
    dsimp only [w_lo]; split_ifs <;> [exact regenCycleReal_nonneg b; exact le_rfl]
  have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun k _ ↦ sq_nonneg (w_lo (x k))
  have hσ_nn : 0 ≤ σ_x := Real.sqrt_nonneg _
  have hσ_sq : σ_x ^ 2 = (M : ℝ)⁻¹ * W_sum :=
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hMpos.le) hW_nn)
  have hφ_le_w (q : ι) (b : ℕ → E × Bool) : |φ_lo q b| ≤ w_lo b := by
    dsimp only [φ_lo, w_lo]; split_ifs
    · exact abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b
    · simp
  have hdist0 (q : ι) : empiricalL2Dist x 0 (φ_lo q) ≤ σ_x := by
    rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (inv_nonneg.mpr hMpos.le))
    simp only [Pi.zero_apply, zero_sub, neg_sq]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (hw_nn (x k))]; exact hφ_le_w q (x k))
  have hdiam : ∀ f ∈ ℱ_set, ∀ g ∈ ℱ_set, empiricalL2Dist x f g ≤ D := by
    intro f hf g hg
    have hle0 (u : (ℕ → E × Bool) → ℝ) (hu : u ∈ ℱ_set) : empiricalL2Dist x 0 u ≤ σ_x := by
      rcases Set.mem_insert_iff.mp hu with rfl | ⟨q, _, rfl⟩
      · rw [empiricalL2Dist_self]; exact hσ_nn
      · exact hdist0 q
    calc empiricalL2Dist x f g ≤ empiricalL2Dist x f 0 + empiricalL2Dist x 0 g :=
          empiricalL2Dist_triangle x f 0 g
      _ = empiricalL2Dist x 0 f + empiricalL2Dist x 0 g := by rw [empiricalL2Dist_comm x f 0]
      _ ≤ σ_x + σ_x := add_le_add (hle0 f hf) (hle0 g hg)
      _ = D := by ring
  refine ⟨hdiam, fun hD hεD ↦ ?_⟩
  have hWpos : 0 < W_sum := by
    by_contra hW0
    have hD0 : D = 0 := by simp [D, σ_x, le_antisymm (not_lt.mp hW0) hW_nn]
    linarith
  let G₁ : ι → ℝ := fun q ↦
    W_sum⁻¹ * ∑ k : Fin M, w_lo (x k) *
      ∑ i ∈ Finset.range (regenBlockEnd 1 0 (x k)), φ q (x k i).1
  let G₂ : ι → ℝ := fun q ↦ ∫ z, φ q z ∂π
  let G : ι → ℝ := fun q ↦ (G₁ q + G₂ q) / 2
  have hG₁_bnd (q : ι) : 0 ≤ G₁ q ∧ G₁ q ≤ 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hWpos.le) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hw_nn (x k)) (Finset.sum_nonneg fun _ _ ↦ h0 q _)), ?_⟩
    rw [inv_mul_le_one₀ hWpos]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsum_le_rcr : ∑ i ∈ Finset.range (regenBlockEnd 1 0 (x k)),
        φ q (x k i).1 ≤ regenCycleReal (x k) := by
      rw [regenCycleReal_eq_regenBlockEnd_zero]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ h1 q _).trans_eq (by simp)
    dsimp only [w_lo]; split_ifs
    · rw [sq]; exact mul_le_mul_of_nonneg_left hsum_le_rcr (regenCycleReal_nonneg _)
    · simp
  have hG₂_bnd (q : ι) : 0 ≤ G₂ q ∧ G₂ q ≤ 1 := (int_unit_bnds π (hφ q) (h0 q) (h1 q)).2
  have hG_bnd (q : ι) : 0 ≤ G q ∧ G q ≤ 1 := by
    dsimp only [G]; exact ⟨by linarith [(hG₁_bnd q).1, (hG₂_bnd q).1],
      by linarith [(hG₁_bnd q).2, (hG₂_bnd q).2]⟩
  have hG₁_mono : Monotone G₁ := fun q₁ q₂ hq ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ hmono q₁ q₂ hq (x k i).1) (hw_nn (x k)))
        (inv_nonneg.mpr hWpos.le)
  have hG₂_mono : Monotone G₂ := fun q₁ q₂ hq ↦
    integral_mono (int_unit_bnds π (hφ q₁) (h0 q₁) (h1 q₁)).1
      (int_unit_bnds π (hφ q₂) (h0 q₂) (h1 q₂)).1 (hmono q₁ q₂ hq)
  have hG_mono : Monotone G := fun _ _ hq ↦
    div_le_div_of_nonneg_right (add_le_add (hG₁_mono hq) (hG₂_mono hq)) zero_le_two
  have hL2_ord {q₁ q₂ : ι} (hq : q₁ ≤ q₂) :
      empiricalL2Dist x (φ_lo q₁) (φ_lo q₂) ≤ D * √(G q₂ - G q₁) := by
    rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
    have hsum_le : ∑ k : Fin M, (φ_lo q₁ (x k) - φ_lo q₂ (x k)) ^ 2 ≤
        4 * W_sum * (G q₂ - G q₁) := by
      have hterm (k : Fin M) : (φ_lo q₁ (x k) - φ_lo q₂ (x k)) ^ 2 ≤
          2 * w_lo (x k) * (∑ i ∈ Finset.range (regenBlockEnd 1 0 (x k)),
            (φ q₂ (x k i).1 - φ q₁ (x k i).1)) +
          2 * w_lo (x k) ^ 2 * (G₂ q₂ - G₂ q₁) := by
        dsimp only [φ_lo, w_lo]; split_ifs
        · let A := ∑ i ∈ Finset.range (regenBlockEnd 1 0 (x k)),
            (φ q₂ (x k i).1 - φ q₁ (x k i).1)
          let C := regenCycleReal (x k) * (G₂ q₂ - G₂ q₁)
          have hdiff : (regenInitSum 1 (fun y ↦ φ q₁ y - ∫ z, φ q₁ z ∂π) (x k) -
              regenInitSum 1 (fun y ↦ φ q₂ y - ∫ z, φ q₂ z ∂π) (x k)) = -(A - C) := by
            dsimp only [A, C, G₂]
            rw [regenInitSum_def, regenInitSum_def, ← Finset.sum_sub_distrib]
            simp_rw [show ∀ i, (φ q₁ (x k i).1 - ∫ z, φ q₁ z ∂π) -
                (φ q₂ (x k i).1 - ∫ z, φ q₂ z ∂π) =
                -((φ q₂ (x k i).1 - φ q₁ (x k i).1) -
                  ((∫ z, φ q₂ z ∂π) - ∫ z, φ q₁ z ∂π)) from fun _ ↦ by ring]
            rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, regenCycleReal_eq_regenBlockEnd_zero]
          rw [hdiff, neg_sq]
          have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦
            sub_nonneg.mpr (hmono q₁ q₂ hq (x k i).1)
          have hA_le : A ≤ regenCycleReal (x k) := by
            rw [regenCycleReal_eq_regenBlockEnd_zero]
            exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
              linarith [h1 q₂ (x k i).1, h0 q₁ (x k i).1]).trans_eq (by simp)
          have hG2_nn : 0 ≤ G₂ q₂ - G₂ q₁ := sub_nonneg.mpr (hG₂_mono hq)
          have hG2_le : G₂ q₂ - G₂ q₁ ≤ 1 := by linarith [(hG₂_bnd q₂).2, (hG₂_bnd q₁).1]
          have hsqA : A ^ 2 ≤ regenCycleReal (x k) * A := by nlinarith
          have hsqC : C ^ 2 ≤ regenCycleReal (x k) ^ 2 * (G₂ q₂ - G₂ q₁) := by
            dsimp only [C]; rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
          nlinarith [sq_nonneg (A + C)]
        · simp
      calc ∑ k : Fin M, (φ_lo q₁ (x k) - φ_lo q₂ (x k)) ^ 2
          ≤ ∑ k : Fin M, (2 * w_lo (x k) * (∑ i ∈ Finset.range (regenBlockEnd 1 0 (x k)),
              (φ q₂ (x k i).1 - φ q₁ (x k i).1)) +
              2 * w_lo (x k) ^ 2 * (G₂ q₂ - G₂ q₁)) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = 2 * (∑ k : Fin M, w_lo (x k) * ∑ i ∈ Finset.range (regenBlockEnd 1 0 (x k)),
              (φ q₂ (x k i).1 - φ q₁ (x k i).1)) +
              2 * W_sum * (G₂ q₂ - G₂ q₁) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 2 * W_sum * (G₁ q₂ - G₁ q₁) + 2 * W_sum * (G₂ q₂ - G₂ q₁) := by
            congr 1
            have hG1_diff : G₁ q₂ - G₁ q₁ = W_sum⁻¹ * ∑ k : Fin M, w_lo (x k) *
                ∑ i ∈ Finset.range (regenBlockEnd 1 0 (x k)),
                  (φ q₂ (x k i).1 - φ q₁ (x k i).1) := by
              dsimp only [G₁]; rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; refine Finset.sum_congr rfl fun k _ ↦ by
                rw [← mul_sub, ← Finset.sum_sub_distrib]
            rw [hG1_diff, mul_assoc (2 : ℝ) W_sum _, ← mul_assoc W_sum W_sum⁻¹ _,
              mul_inv_cancel₀ hWpos.ne', one_mul]
        _ = 4 * W_sum * (G q₂ - G q₁) := by dsimp only [G]; ring
    calc √((M : ℝ)⁻¹ * ∑ k : Fin M, (φ_lo q₁ (x k) - φ_lo q₂ (x k)) ^ 2)
        ≤ √((M : ℝ)⁻¹ * (4 * W_sum * (G q₂ - G q₁))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hMpos.le))
      _ = √(D ^ 2 * (G q₂ - G q₁)) := by
          congr 1; rw [show D ^ 2 = 4 * σ_x ^ 2 by dsimp only [D]; ring, hσ_sq]; ring
      _ = D * √(G q₂ - G q₁) := by rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]
  have hL2_abs (q₁ q₂ : ι) : empiricalL2Dist x (φ_lo q₁) (φ_lo q₂) ≤ D * √|G q₁ - G q₂| := by
    rcases le_total q₁ q₂ with h12 | h21
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hG_mono h12))]; exact hL2_ord h12
    · rw [empiricalL2Dist_comm, abs_of_nonneg (sub_nonneg.mpr (hG_mono h21))]; exact hL2_ord h21
  let B : ℕ := ⌈D ^ 2 / ε ^ 2⌉₊
  have hBpos : 0 < B := Nat.ceil_pos.mpr (div_pos (sq_pos_of_pos hD) (sq_pos_of_pos hε))
  have hB_ge : D ^ 2 / ε ^ 2 ≤ (B : ℝ) := Nat.le_ceil _
  let bin : ι → Fin B := fun q ↦ ⟨min (B - 1) ⌊(B : ℝ) * G q⌋₊, by omega⟩
  let imBins : Finset (Fin B) := S_N.image bin
  let pick : Fin B → ι := fun b ↦
    if hb : ∃ q ∈ S_N, bin q = b then hb.choose else Classical.arbitrary ι
  have hpick_mem {b : Fin B} (hb : b ∈ imBins) : pick b ∈ S_N ∧ bin (pick b) = b := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    have hex : ∃ q' ∈ S_N, bin q' = bin q := ⟨q, hq, rfl⟩
    dsimp only [pick]; rw [dite_eq_left hex]; exact hex.choose_spec
  let Rep : Finset ι := imBins.image pick
  have hRep_sub : Rep ⊆ S_N := fun q hq ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq; exact (hpick_mem hb).1
  let C_fin : Finset (EmpiricalL2 x) := (insert 0 (Rep.image φ_lo)).image (toEmpiricalL2 x)
  have hC_sub : (C_fin : Set (EmpiricalL2 x)) ⊆ toEmpiricalL2 x '' ℱ_set := by
    rintro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨f, hf, rfl⟩ := hy; refine ⟨f, ?_, rfl⟩
    dsimp only [ℱ_set]; rw [Finset.mem_insert] at hf
    rcases hf with rfl | hmem
    · exact Set.mem_insert 0 _
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hmem
      exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hRep_sub hq))
  have hC_cover : Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ_set) C_fin := by
    rintro _ ⟨f, hf, rfl⟩; dsimp only [ℱ_set] at hf
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨q, hq, rfl⟩
    · refine ⟨toEmpiricalL2 x 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finset.mem_insert_self 0 _)), by simp⟩
    · have hb : bin q ∈ imBins := Finset.mem_image_of_mem bin hq
      let q' := pick (bin q)
      refine ⟨toEmpiricalL2 x (φ_lo q'), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem pick hb)))),
          ?_⟩
      change edist (toEmpiricalL2 x (φ_lo q)) (toEmpiricalL2 x (φ_lo q')) ≤
        (Real.toNNReal ε : ℝ≥0∞)
      rw [edist_dist]
      change ENNReal.ofReal (dist (toEmpiricalL2 x (φ_lo q)) (toEmpiricalL2 x (φ_lo q'))) ≤
        ENNReal.ofReal ε
      refine ENNReal.ofReal_le_ofReal ?_; rw [dist_toEmpiricalL2]
      have hqb := quantize_unit_bnd hBpos (hG_bnd q).1 (hG_bnd q).2
      have hq'b := quantize_unit_bnd hBpos (hG_bnd q').1 (hG_bnd q').2
      have hbin_val : (bin q).1 = (bin q').1 := congrArg Fin.val (hpick_mem hb).2.symm
      change ((bin q).1 : ℝ) ≤ _ ∧ _ ≤ ((bin q).1 : ℝ) + 1 at hqb
      change ((bin q').1 : ℝ) ≤ _ ∧ _ ≤ ((bin q').1 : ℝ) + 1 at hq'b
      rw [← hbin_val] at hq'b
      have hB_pos_r : (0 : ℝ) < B := Nat.cast_pos.mpr hBpos
      have hG_diff : |G q - G q'| ≤ ε ^ 2 / D ^ 2 := by
        have h1 : |G q - G q'| ≤ 1 / (B : ℝ) := by
          rw [le_div_iff₀ hB_pos_r, ← abs_of_pos hB_pos_r, ← abs_mul,
            show |(G q - G q') * (B : ℝ)| = |(B : ℝ) * G q - (B : ℝ) * G q'| by congr 1; ring]
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        have h2 : 1 / (B : ℝ) ≤ ε ^ 2 / D ^ 2 := by
          rw [div_le_div_iff₀ hB_pos_r (sq_pos_of_pos hD), one_mul]
          exact ((div_le_iff₀ (sq_pos_of_pos hε)).mp hB_ge).trans_eq (mul_comm _ _)
        exact h1.trans h2
      calc empiricalL2Dist x (φ_lo q) (φ_lo q') ≤ D * √|G q - G q'| := hL2_abs q q'
        _ ≤ D * √(ε ^ 2 / D ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG_diff) hD.le
        _ = ε := by rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le, Real.sqrt_sq hD.le,
            mul_div_cancel₀ _ hD.ne']
  have hcov_le : Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ_set) ≤
      (B + 1 : ℕ) := by
    refine (hC_cover.coveringNumber_le_encard hC_sub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    calc C_fin.card ≤ (insert 0 (Rep.image φ_lo)).card := Finset.card_image_le
      _ ≤ (Rep.image φ_lo).card + 1 := Finset.card_insert_le _ _
      _ ≤ Rep.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ imBins.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (Finset.univ : Finset (Fin B)).card + 1 :=
          Nat.add_le_add_right (Finset.card_le_univ imBins) 1
      _ = B + 1 := by simp
  calc ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ_set)).toNat : ℝ)
      ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast ENat.toNat_le_of_le_natCast hcov_le
    _ = (B : ℝ) + 1 := by push_cast; ring
    _ ≤ D ^ 2 / ε ^ 2 + 2 := by
        linarith [(Nat.ceil_lt_add_one (div_nonneg (sq_nonneg D) (sq_nonneg ε))).le]

private lemma absDudley_truncated_monotone_le {E ι : Type*} [MeasurableSpace E]
    [Nonempty ι] [LinearOrder ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (hmono : ∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x)
    {M : ℕ} (hM : 0 < M) (κ₁ : ℝ) (π : Measure E) [IsProbabilityMeasure π]
    (x : Fin M → (ℕ → E × Bool)) (S_N : Finset ι) :
    let w_lo : (ℕ → E × Bool) → ℝ := fun b ↦ if regenCycleReal b ≤ κ₁ then regenCycleReal b else 0
    let σ_x := √((M : ℝ)⁻¹ * ∑ k : Fin M, w_lo (x k) ^ 2)
    let φ_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦
      if regenCycleReal b ≤ κ₁ then
        regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b
      else 0
    let ℱ_set : Set ((ℕ → E × Bool) → ℝ) := insert 0 (φ_lo '' (S_N : Set ι))
    absDudleyEntropyIntegral (2 * σ_x) (toEmpiricalL2 x '' ℱ_set) ≤ 12 * σ_x := by
  intro w_lo σ_x φ_lo ℱ_set
  set D : ℝ := 2 * σ_x
  rcases eq_or_lt_of_le (Real.sqrt_nonneg ((M : ℝ)⁻¹ * ∑ k : Fin M, w_lo (x k) ^ 2)) with
      hσ0 | hσpos
  · have hD0 : D = 0 := by simp [D, σ_x, ← hσ0]
    rw [hD0, absDudleyEntropyIntegral_of_nonpos le_rfl]; simp [σ_x, ← hσ0]
  · have hDpos : 0 < D := by positivity
    let S_im : Set (EmpiricalL2 x) := toEmpiricalL2 x '' ℱ_set
    let f : ℝ → ℝ := fun ε ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) S_im).toNat :
      ℝ)))
    have hint : IntegrableOn f (Set.Ioc 0 D) volume :=
      integrableOn_absDudleyEntropyIntegrand_of_finite
        (((Finset.finite_toSet S_N |>.image φ_lo).insert 0).image _) D
    let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k)
    have hI_meas (k : ℕ) : MeasurableSet (I k) := measurableSet_Ioc
    have hI_disj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂) := by
      intro k₁ k₂ hne
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      rw [Set.disjoint_left]; intro ε hε₁ hε₂
      have hle_div : D / (2 : ℝ) ^ k₂ ≤ D / (2 : ℝ) ^ (k₁ + 1) :=
        div_le_div_of_nonneg_left hDpos.le (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt))
      linarith [hε₁.1, hε₂.2]
    have hI_union : (⋃ k : ℕ, I k) = Set.Ioc 0 D := by
      ext ε; refine ⟨fun hε ↦ ?_, fun hε ↦ ?_⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hε
        exact ⟨(div_nonneg hDpos.le (by positivity)).trans_lt hk.1,
          hk.2.trans (div_le_self hDpos.le (one_le_pow₀ one_le_two))⟩
      · obtain ⟨k, hk1, hk2⟩ := exists_dyadic_interval hDpos hε.1 hε.2
        exact Set.mem_iUnion.mpr ⟨k, hk1, hk2⟩
    have hsum_int : HasSum (fun k : ℕ ↦ ∫ ε in I k, f ε) (∫ ε in Set.Ioc 0 D, f ε) := by
      rw [← hI_union] at hint ⊢; exact MeasureTheory.hasSum_integral_iUnion hI_meas hI_disj hint
    have hterm_le (k : ℕ) : ∫ ε in I k, f ε ≤ (3 / 2 : ℝ) * D * (3 / 4 : ℝ) ^ k := by
      have hbound_pt : ∀ ε ∈ I k, f ε ≤ 3 * (3 / 2 : ℝ) ^ k := by
        intro ε hε
        have hε_pos : 0 < ε := lt_of_le_of_lt (by positivity) hε.1
        have hcov := (coveringNumber_truncated_monotone hφ h0 h1 hmono hM κ₁ ε hε_pos π x S_N).2
          hDpos (hε.2.trans (div_le_self hDpos.le (one_le_pow₀ one_le_two)))
        have hinv : D ^ 2 / ε ^ 2 ≤ 4 * (4 : ℝ) ^ k := by
          have h1 : D < ε * (2 : ℝ) ^ (k + 1) := (div_lt_iff₀ (by positivity)).mp hε.1
          rw [div_le_iff₀ (sq_pos_of_pos hε_pos)]
          calc D ^ 2 ≤ (ε * (2 : ℝ) ^ (k + 1)) ^ 2 := pow_le_pow_left₀ hDpos.le h1.le 2
            _ = 4 * (4 : ℝ) ^ k * ε ^ 2 := by
                have h4k : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (4 : ℝ) ^ k := by
                  rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, pow_add, pow_mul]
                  norm_num; ring
                rw [mul_pow, h4k]; ring
        have h2N : 2 * ((Metric.coveringNumber (Real.toNNReal ε) S_im).toNat : ℝ) ≤
            (12 : ℝ) * 4 ^ k := by
          have h4pos : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
        have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) S_im).toNat : ℝ)) ≤
            4 * ((k : ℝ) + 1) := by
          rcases le_or_gt (2 * ((Metric.coveringNumber (Real.toNNReal ε) S_im).toNat : ℝ)) 0 with
              hle0 | hpos2N
          · rw [le_antisymm hle0 (by positivity), Real.log_zero]; positivity
          · exact ((Real.log_le_log hpos2N h2N).trans
              (Real.log_le_log (by positivity) (twelve_mul_four_pow_le_exp k))).trans_eq
              (Real.log_exp _)
        have hdy := dyadic_mono_log k
        exact (Real.sqrt_le_sqrt hlog_le).trans ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq
          (Real.sqrt_sq (by positivity)))
      have hmono := setIntegral_mono_on (hint.mono_set (hI_union ▸ Set.subset_iUnion I k))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hI_meas k) hbound_pt
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_left hDpos.le (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.le_succ k))))] at hmono
      refine hmono.trans_eq ?_
      rw [pow_succ, show D / (2 ^ k * 2) = D / (2 * 2 ^ k) by ring,
        show D / 2 ^ k - D / (2 * 2 ^ k) = D / (2 * 2 ^ k) by ring,
        show (3 / 2 : ℝ) ^ k = 3 ^ k / 2 ^ k from div_pow _ _ _,
        show (3 / 4 : ℝ) ^ k = 3 ^ k / 4 ^ k from div_pow _ _ _,
        show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k from by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]]
      field_simp
    have hgeom : HasSum (fun k : ℕ ↦ (3 / 2 : ℝ) * D * (3 / 4 : ℝ) ^ k) (6 * D) := by
      convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left
        ((3 / 2 : ℝ) * D) using 1
      ring
    rw [absDudleyEntropyIntegral_def]
    exact (hsum_int.tsum_eq.symm.trans_le
      ((Summable.tsum_le_tsum hterm_le hsum_int.summable hgeom.summable).trans_eq
        hgeom.tsum_eq)).trans_eq (by dsimp only [D]; ring)

/-- Expectation bound for the empirical supremum of `M` i.i.d. truncated excursion blocks over any
countable monotone `[0, 1]`-valued function class `φ : ι → E → ℝ`. -/
theorem expect_sup_truncated_block_le {E ι : Type*} [MeasurableSpace E]
    [Countable ι] [Nonempty ι] [LinearOrder ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (hmono : ∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x)
    {M : ℕ} (hM : 0 < M) (κ₁ : ℝ) (hκ₁ : 0 ≤ κ₁)
    {P_ex P₀ : Measure (ℕ → E × Bool)} [IsProbabilityMeasure P_ex] [IsProbabilityMeasure P₀]
    (hE2_int : Integrable (fun b ↦ regenCycleReal b ^ 2) P_ex)
    (E2 : ℝ) (hE2_eq : ∫ b, regenCycleReal b ^ 2 ∂P_ex ≤ E2)
    (π : Measure E) [IsProbabilityMeasure π]
    (B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool)) (hBm : ∀ k, Measurable (B k))
    (hB_law : ∀ k, P₀.map (B k) = P_ex) (hB_ind : iIndepFun B P₀) :
    let φ_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦
      if regenCycleReal b ≤ κ₁ then
        regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b
      else 0
    ∫ ω, ⨆ q : ι, |∑ k : Fin M, (φ_lo q (B k ω) - ∫ b, φ_lo q b ∂P_ex)| ∂P₀ ≤
      288 * √((M : ℝ) * E2) := by
  classical
  intro φ_lo
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hφ_m (q : ι) : Measurable (φ_lo q) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_regenCycleReal)
      (measurable_regenInitSum ((hφ q).sub measurable_const)) measurable_const
  have hφ_bdd (q : ι) (b : ℕ → E × Bool) : |φ_lo q b| ≤ κ₁ := by
    dsimp only [φ_lo]; split_ifs with hle
    · exact (abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b).trans hle
    · simpa using hκ₁
  have hφ_int (q : ι) : Integrable (φ_lo q) P_ex :=
    (integrable_const κ₁).mono' (hφ_m q).aestronglyMeasurable
      (Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd q b)
  have hE_φ_le (q : ι) : |∫ b, φ_lo q b ∂P_ex| ≤ κ₁ :=
    abs_integral_le_integral_abs.trans
      ((integral_mono (hφ_int q).abs (integrable_const κ₁) (hφ_bdd q)).trans_eq (by simp))
  have hsum_abs_le (ω : ℕ → E × Bool) (q : ι) :
      |∑ k : Fin M, (φ_lo q (B k ω) - ∫ b, φ_lo q b ∂P_ex)| ≤ 2 * (M : ℝ) * κ₁ :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
      (abs_sub (φ_lo q (B k ω)) (∫ b, φ_lo q b ∂P_ex)).trans
        (show |φ_lo q (B k ω)| + |∫ b, φ_lo q b ∂P_ex| ≤ 2 * κ₁ by
          linarith [hφ_bdd q (B k ω), hE_φ_le q])).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  obtain ⟨enum, henum⟩ := exists_surjective_nat ι
  let S_N : ℕ → Finset ι := fun N ↦ (Finset.range (N + 1)).image enum
  have hSN_ne (N : ℕ) : (S_N N).Nonempty :=
    ⟨enum 0, Finset.mem_image_of_mem enum (Finset.mem_range.mpr (Nat.zero_lt_succ N))⟩
  have hSN_mono : Monotone S_N := fun N₁ N₂ hN ↦
    Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hN 1))
  have hB_map_pi : P₀.map (fun ω k ↦ B k ω) = Measure.pi (fun _ : Fin M ↦ P_ex) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hBm k).aemeasurable)).mp hB_ind]
    congr 1; funext k; exact hB_law k
  let Z_N : ℕ → (ℕ → E × Bool) → ℝ := fun N ω ↦
    (S_N N).sup' (hSN_ne N) fun q ↦ |∑ k : Fin M, (φ_lo q (B k ω) - ∫ b, φ_lo q b ∂P_ex)|
  let Z : (ℕ → E × Bool) → ℝ := fun ω ↦
    ⨆ q : ι, |∑ k : Fin M, (φ_lo q (B k ω) - ∫ b, φ_lo q b ∂P_ex)|
  have hZ_N_bound (N : ℕ) : ∫ ω, Z_N N ω ∂P₀ ≤ 288 * √((M : ℝ) * E2) := by
    let ℱ_N' : Finset ((ℕ → E × Bool) → ℝ) := (S_N N).image φ_lo
    have hℱ_ne : ℱ_N'.Nonempty := (hSN_ne N).image φ_lo
    let ℱ_N : Finset ((ℕ → E × Bool) → ℝ) := insert 0 ℱ_N'
    have hterm_eq (x : Fin M → (ℕ → E × Bool)) (q : ι) :
        |∑ k : Fin M, (φ_lo q (x k) - ∫ b, φ_lo q b ∂P_ex)| =
          (M : ℝ) * |empiricalExpectation x (φ_lo q) - ∫ a, φ_lo q a ∂P_ex| := by
      rw [← abs_of_pos hMpos, ← abs_mul]; congr 1
      rw [empiricalExpectation_def, Fintype.card_fin, mul_sub,
        mul_inv_cancel_left₀ hMpos.ne', Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hZ_eq (ω : ℕ → E × Bool) : Z_N N ω =
        (M : ℝ) * empiricalSupDiscrepancy P_ex (ℱ_N' : Set _) (fun k ↦ B k ω) := by
      rw [empiricalSupDiscrepancy_def]
      refine le_antisymm (Finset.sup'_le _ _ fun q hq ↦ ?_) ?_
      · rw [hterm_eq (fun k ↦ B k ω) q]
        exact mul_le_mul_of_nonneg_left (le_csSup ((Finset.finite_toSet ℱ_N').image _).bddAbove
          ⟨φ_lo q, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq), rfl⟩) hMpos.le
      · rw [← le_div_iff₀' hMpos]
        refine csSup_le ⟨_, ⟨φ_lo (enum 0), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem enum (Finset.mem_range.mpr (Nat.zero_lt_succ N)))), rfl⟩⟩ ?_
        rintro _ ⟨f, hf, rfl⟩; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
        rw [le_div_iff₀' hMpos, ← hterm_eq (fun k ↦ B k ω) q]
        exact Finset.le_sup' (f := fun q ↦ |∑ k : Fin M, (φ_lo q (B k ω) - ∫ b, φ_lo q b ∂P_ex)|) hq
    have hmeas_esd : Measurable (empiricalSupDiscrepancy P_ex (ℱ_N' : Set _) :
        (Fin M → (ℕ → E × Bool)) → ℝ) := by
      have heq : (empiricalSupDiscrepancy P_ex (ℱ_N' : Set _) :
          (Fin M → (ℕ → E × Bool)) → ℝ) =
          ℱ_N'.sup' hℱ_ne fun f x ↦ |empiricalExpectation x f - ∫ a, f a ∂P_ex| := by
        ext x
        rw [Finset.sup'_apply, empiricalSupDiscrepancy_def,
          Finset.sup'_eq_csSup_image _ hℱ_ne, Set.image]
      rw [heq]
      refine Finset.measurable_sup' hℱ_ne fun f hf ↦ continuous_abs.measurable.comp ?_
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hf
      exact (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (hφ_m q).comp (measurable_pi_apply k))).sub measurable_const
    have hZ_int_eq : ∫ ω, Z_N N ω ∂P₀ =
        (M : ℝ) * ∫ x : Fin M → (ℕ → E × Bool),
          empiricalSupDiscrepancy P_ex (ℱ_N' : Set _) x ∂Measure.pi (fun _ ↦ P_ex) := by
      simp_rw [hZ_eq, integral_const_mul]; congr 1
      rw [← hB_map_pi, integral_map (measurable_pi_iff.mpr hBm).aemeasurable
        hmeas_esd.aestronglyMeasurable]
    have hsym := integral_empiricalSupDiscrepancy_finset_le (κ := Fin M) P_ex hℱ_ne
      (fun f hf ↦ by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hf; exact hφ_m q)
      (fun f hf ↦ by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hf; exact hφ_int q)
    let w_lo : (ℕ → E × Bool) → ℝ := fun b ↦ if regenCycleReal b ≤ κ₁ then regenCycleReal b else 0
    let σ_fun : (Fin M → (ℕ → E × Bool)) → ℝ := fun x ↦ √((M : ℝ)⁻¹ * ∑ k : Fin M, w_lo (x k) ^ 2)
    have hrad_pt (x : Fin M → (ℕ → E × Bool)) :
        absEmpiricalRademacherComplexity (ℱ_N' : Set _) x ≤ (12 / √(M : ℝ)) * (12 * σ_fun x) := by
      have hmono_rad : absEmpiricalRademacherComplexity (ℱ_N' : Set _) x ≤
          absEmpiricalRademacherComplexity (ℱ_N : Set _) x :=
        absEmpiricalRademacherComplexity_mono (Finset.subset_insert 0 ℱ_N')
          ⟨κ₁, fun g hg i ↦ by
            rw [Finset.mem_coe, Finset.mem_insert] at hg
            rcases hg with rfl | hmem
            · simp [hκ₁]
            · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hmem; exact hφ_bdd q (x i)⟩
      have hset_eq : (ℱ_N : Set ((ℕ → E × Bool) → ℝ)) = insert 0 (φ_lo '' (S_N N : Set ι)) := by
        dsimp only [ℱ_N, ℱ_N']; rw [Finset.coe_insert, Finset.coe_image]
      have hdiam :=
        (coveringNumber_truncated_monotone hφ h0 h1 hmono hM κ₁ 1 zero_lt_one π x (S_N N)).1
      dsimp only at hdiam; rw [← hset_eq] at hdiam
      have hch := absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral x
        (Finset.mem_insert_self 0 ℱ_N') (by positivity) hdiam
      rw [Fintype.card_fin] at hch
      have hdud := absDudley_truncated_monotone_le hφ h0 h1 hmono hM κ₁ π x (S_N N)
      dsimp only at hdud; rw [← hset_eq] at hdud
      exact hmono_rad.trans (hch.trans (mul_le_mul_of_nonneg_left hdud (by positivity)))
    have hPpi : IsProbabilityMeasure (Measure.pi fun _ : Fin M ↦ P_ex) := inferInstance
    have hw_m : Measurable w_lo :=
      Measurable.ite (measurableSet_Iic.preimage measurable_regenCycleReal)
        measurable_regenCycleReal measurable_const
    have hw_nn (b : ℕ → E × Bool) : 0 ≤ w_lo b := by
      dsimp only [w_lo]; split_ifs <;> [exact regenCycleReal_nonneg _; exact le_rfl]
    have hw_le_kap (b : ℕ → E × Bool) : w_lo b ≤ κ₁ := by
      dsimp only [w_lo]; split_ifs with hle <;> [exact hle; exact hκ₁]
    have hwsq_int_ex : Integrable (fun b ↦ w_lo b ^ 2) P_ex :=
      (integrable_const (κ₁ ^ 2)).mono' (hw_m.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun b ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hw_nn b) (hw_le_kap b) 2)
    have hσ_m : Measurable σ_fun :=
      ((Finset.measurable_sum _ fun k _ ↦ (hw_m.comp (measurable_pi_apply k)).pow_const 2).const_mul
        _).sqrt
    have hσ_bdd (x : Fin M → (ℕ → E × Bool)) : ‖σ_fun x‖ ≤ κ₁ := by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        pow_le_pow_left₀ (hw_nn (x k)) (hw_le_kap (x k)) 2) (inv_nonneg.mpr hMpos.le))).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
      exact Real.sqrt_sq hκ₁
    have hσ_int : Integrable σ_fun (Measure.pi fun _ : Fin M ↦ P_ex) :=
      (integrable_const κ₁).mono' hσ_m.aestronglyMeasurable (Eventually.of_forall hσ_bdd)
    have hσsq_int : Integrable (fun x ↦ σ_fun x ^ 2) (Measure.pi fun _ : Fin M ↦ P_ex) :=
      (integrable_const (κ₁ ^ 2)).mono' (hσ_m.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h := hσ_bdd x; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
    have hcs : (∫ x, σ_fun x ∂Measure.pi fun _ : Fin M ↦ P_ex) ^ 2 ≤ E2 := by
      refine (integral_sq_cs hσ_int hσsq_int).trans ?_
      have hsq_eq : (fun x : Fin M → (ℕ → E × Bool) ↦ σ_fun x ^ 2) =
          fun x ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, w_lo (x k) ^ 2 := funext fun x ↦
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hMpos.le)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hwk_int (k : Fin M) : Integrable (fun x : Fin M → (ℕ → E × Bool) ↦ w_lo (x k) ^ 2)
          (Measure.pi fun _ : Fin M ↦ P_ex) :=
        (measurePreserving_eval (fun _ : Fin M ↦ P_ex) k).integrable_comp_of_integrable
          hwsq_int_ex
      rw [hsq_eq, integral_const_mul,
        integral_finsetSum Finset.univ (f := fun k (x : Fin M → ℕ → E × Bool) ↦ w_lo (x k) ^ 2)
          fun k _ ↦ hwk_int k]
      have hk_int (k : Fin M) : ∫ x : Fin M → (ℕ → E × Bool), w_lo (x k) ^ 2
          ∂Measure.pi (fun _ : Fin M ↦ P_ex) ≤ E2 := by
        have heval := integral_map (Measurable.aemeasurable (measurable_pi_apply k))
          ((hw_m.pow_const 2).aestronglyMeasurable) (μ := Measure.pi fun _ : Fin M ↦ P_ex)
        rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ P_ex) k).map_eq] at heval
        exact heval.symm.trans_le ((integral_mono hwsq_int_ex hE2_int fun b ↦
          pow_le_pow_left₀ (hw_nn b) (by dsimp only [w_lo]; split_ifs <;>
            [exact le_rfl; exact regenCycleReal_nonneg _]) 2).trans hE2_eq)
      calc (M : ℝ)⁻¹ * ∑ k : Fin M, ∫ x, w_lo (x k) ^ 2 ∂Measure.pi (fun _ : Fin M ↦ P_ex)
          ≤ (M : ℝ)⁻¹ * ∑ _k : Fin M, E2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_int k)
              (inv_nonneg.mpr hMpos.le)
        _ = E2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
    have hrad_int : Integrable (fun x : Fin M → (ℕ → E × Bool) ↦
        absEmpiricalRademacherComplexity (ℱ_N' : Set _) x) (Measure.pi fun _ : Fin M ↦ P_ex) := by
      have hm_rad : Measurable (fun x : Fin M → (ℕ → E × Bool) ↦
          absEmpiricalRademacherComplexity (ℱ_N' : Set _) x) := by
        simp_rw [absEmpiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
        refine (Finset.measurable_sum _ fun ε _ ↦ ?_).div_const _
        have hsup_eq : (fun x : Fin M → (ℕ → E × Bool) ↦
            sSup ((fun f : (ℕ → E × Bool) → ℝ ↦ |(Fintype.card (Fin M) : ℝ)⁻¹ *
              ∑ k : Fin M, ((ε k : ℤ) : ℝ) * f (x k)|) '' (ℱ_N' : Set ((ℕ → E × Bool) → ℝ)))) =
            ℱ_N'.sup' hℱ_ne fun f x ↦ |(Fintype.card (Fin M) : ℝ)⁻¹ *
              ∑ k : Fin M, ((ε k : ℤ) : ℝ) * f (x k)| := by
          ext x; rw [Finset.sup'_apply, Finset.sup'_eq_csSup_image _ hℱ_ne]
        rw [hsup_eq]
        refine Finset.measurable_sup' hℱ_ne fun f hf ↦ continuous_abs.measurable.comp ?_
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hf
        exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
          measurable_const.mul ((hφ_m q).comp (measurable_pi_apply k)))
      refine (integrable_const ((12 / √(M : ℝ)) * (12 * κ₁))).mono' hm_rad.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)]
      have hbx := hσ_bdd x; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hbx
      exact (hrad_pt x).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbx (by norm_num)) (by positivity))
    have hint_rad : ∫ x, absEmpiricalRademacherComplexity (ℱ_N' : Set _) x
        ∂Measure.pi (fun _ : Fin M ↦ P_ex) ≤ (12 / √(M : ℝ)) * (12 * √E2) :=
      (integral_mono hrad_int ((hσ_int.const_mul 12).const_mul (12 / √(M : ℝ))) hrad_pt).trans
        (by rw [integral_const_mul, integral_const_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.le_sqrt_of_sq_le hcs) (by norm_num)) (by positivity))
    have hes_le : ∫ x : Fin M → (ℕ → E × Bool),
        empiricalSupDiscrepancy P_ex (ℱ_N' : Set _) x ∂Measure.pi (fun _ ↦ P_ex) ≤
        2 * ((12 / √(M : ℝ)) * (12 * √E2)) :=
      hsym.trans (by rw [absPopulationRademacherComplexity_def]
                     exact mul_le_mul_of_nonneg_left hint_rad zero_le_two)
    rw [hZ_int_eq]
    calc (M : ℝ) * ∫ x, empiricalSupDiscrepancy P_ex (ℱ_N' : Set _) x
          ∂Measure.pi (fun _ ↦ P_ex)
        ≤ (M : ℝ) * (2 * ((12 / √(M : ℝ)) * (12 * √E2))) :=
          mul_le_mul_of_nonneg_left hes_le hMpos.le
      _ = 288 * (((M : ℝ) / √(M : ℝ)) * √E2) := by ring
      _ = 288 * (√(M : ℝ) * √E2) := by rw [Real.div_sqrt]
      _ = 288 * √((M : ℝ) * E2) := by rw [← Real.sqrt_mul hMpos.le]
  have hZ_N_m (N : ℕ) : Measurable (Z_N N) := by
    have heq : Z_N N = (S_N N).sup' (hSN_ne N) fun q ω ↦
        |∑ k : Fin M, (φ_lo q (B k ω) - ∫ b, φ_lo q b ∂P_ex)| :=
      funext fun ω ↦ (Finset.sup'_apply (hSN_ne N)
        (fun q ω ↦ |∑ k : Fin M, (φ_lo q (B k ω) - ∫ b, φ_lo q b ∂P_ex)|) ω).symm
    rw [heq]
    exact Finset.measurable_sup' (hSN_ne N) fun q _ ↦ continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ ((hφ_m q).comp (hBm k)).sub measurable_const)
  have hZ_N_le_const (N : ℕ) (ω : ℕ → E × Bool) : Z_N N ω ≤ 2 * (M : ℝ) * κ₁ :=
    Finset.sup'_le _ _ fun q _ ↦ hsum_abs_le ω q
  have hZ_N_int (N : ℕ) : Integrable (Z_N N) P₀ :=
    (integrable_const (2 * (M : ℝ) * κ₁)).mono' (hZ_N_m N).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg ((abs_nonneg _).trans (Finset.le_sup' (fun q ↦
          |∑ k : Fin M, (φ_lo q (B k ω) - ∫ b, φ_lo q b ∂P_ex)|) (hSN_ne N).choose_spec))]
        exact hZ_N_le_const N ω)
  have hZ_N_mono : Monotone Z_N := fun N₁ N₂ hN ω ↦ Finset.sup'_mono _ (hSN_mono hN) (hSN_ne N₁)
  have hZ_bdd_pt (ω : ℕ → E × Bool) : BddAbove (Set.range fun q : ι ↦
      |∑ k : Fin M, (φ_lo q (B k ω) - ∫ b, φ_lo q b ∂P_ex)|) :=
    ⟨2 * (M : ℝ) * κ₁, by rintro _ ⟨q, rfl⟩; exact hsum_abs_le ω q⟩
  have hZ_tendsto (ω : ℕ → E × Bool) : Tendsto (fun N ↦ Z_N N ω) atTop (𝓝 (Z ω)) := by
    have hsup_eq : (⨆ N : ℕ, Z_N N ω) = Z ω := by
      refine le_antisymm (ciSup_le fun N ↦ Finset.sup'_le _ _ fun q _ ↦
        le_ciSup (hZ_bdd_pt ω) q) (ciSup_le fun q ↦ ?_)
      obtain ⟨n, hn⟩ := henum q
      exact (Finset.le_sup' (fun q' ↦ |∑ k : Fin M, (φ_lo q' (B k ω) - ∫ b, φ_lo q' b ∂P_ex)|)
        (hn ▸ Finset.mem_image_of_mem enum (Finset.mem_range.mpr (Nat.lt_succ_self n)))).trans
        (le_ciSup ⟨2 * (M : ℝ) * κ₁, by rintro _ ⟨N₁, rfl⟩; exact hZ_N_le_const N₁ ω⟩ n)
    exact (tendsto_atTop_ciSup (fun N₁ N₂ hN ↦ hZ_N_mono hN ω)
      ⟨2 * (M : ℝ) * κ₁, by rintro _ ⟨N₁, rfl⟩; exact hZ_N_le_const N₁ ω⟩).trans_eq
      (congrArg 𝓝 hsup_eq)
  have hZ_int : Integrable Z P₀ :=
    (integrable_const (2 * (M : ℝ) * κ₁)).mono'
      (measurable_of_tendsto_metrizable hZ_N_m
        (tendsto_pi_nhds.mpr hZ_tendsto)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
        exact ciSup_le fun q ↦ hsum_abs_le ω q)
  exact le_of_tendsto (MeasureTheory.integral_tendsto_of_tendsto_of_monotone
    hZ_N_int hZ_int (Eventually.of_forall fun ω _ _ h ↦ hZ_N_mono h ω)
    (Eventually.of_forall hZ_tendsto)) (Eventually.of_forall hZ_N_bound)

/-! ### 3. Truncated-Plus-Unbounded I.I.D. Excursion Block Tail and Expectation Bounds -/

/-- Measurability of the maximal partial supremum of centered regeneration-block sums. -/
lemma measurable_maxPartialSup_regenInitSum {E ι : Type*} [MeasurableSpace E]
    [Countable ι] {g : ι → E → ℝ} (hg : ∀ q, Measurable (g q)) {M : ℕ}
    {B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool)} (hBm : ∀ k, Measurable (B k)) :
    Measurable (maxPartialSup (fun q b ↦ regenInitSum 1 (g q) b) B) := by
  have heq : maxPartialSup (fun q b ↦ regenInitSum 1 (g q) b) B =
      (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun m ω ↦
        ⨆ q : ι, |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m),
          regenInitSum 1 (g q) (B k ω)| := funext fun ω ↦ by
    rw [Finset.sup'_apply]; simp_rw [maxPartialSup_def, partialSup_def]
  rw [heq]
  refine Finset.measurable_sup' Finset.nonempty_range_add_one fun m _ ↦
    Measurable.iSup fun q ↦ continuous_abs.measurable.comp ?_
  exact Finset.measurable_sum _ fun k _ ↦ (measurable_regenInitSum (hg q)).comp (hBm k)

/-- Truncation decomposition of the maximal partial supremum into bounded and tail parts. -/
lemma maxPartialSup_trunc_split {E ι : Type*} [MeasurableSpace E] [Nonempty ι]
    {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q)) (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    {M : ℕ} {P_ex : Measure (ℕ → E × Bool)}
    (hrcr_int : Integrable regenCycleReal P_ex) (π : Measure E) [IsProbabilityMeasure π]
    (hcenter : ∀ q : ι, ∫ b, regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b ∂P_ex = 0)
    (B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool)) (τ : ℝ) (ω : ℕ → E × Bool) :
    let f : ι → (ℕ → E × Bool) → ℝ := fun q b ↦
      regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b
    let φ_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ if regenCycleReal b ≤ τ then f q b else 0
    let φ_hi : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ if τ < regenCycleReal b then f q b else 0
    let f_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ φ_lo q b - ∫ b', φ_lo q b' ∂P_ex
    let f_hi : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ φ_hi q b - ∫ b', φ_hi q b' ∂P_ex
    maxPartialSup f B ω ≤ maxPartialSup f_lo B ω + maxPartialSup f_hi B ω := by
  intro f φ_lo φ_hi f_lo f_hi
  have hφ_lo_m (q : ι) : Measurable (φ_lo q) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_regenCycleReal)
      (measurable_regenInitSum ((hφ q).sub measurable_const)) measurable_const
  have hφ_hi_m (q : ι) : Measurable (φ_hi q) :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_regenCycleReal)
      (measurable_regenInitSum ((hφ q).sub measurable_const)) measurable_const
  have hlo_le (q : ι) (b : ℕ → E × Bool) : |φ_lo q b| ≤ regenCycleReal b := by
    dsimp only [φ_lo]; split_ifs
    · exact abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b
    · simp
  have hhi_le (q : ι) (b : ℕ → E × Bool) : |φ_hi q b| ≤ regenCycleReal b := by
    dsimp only [φ_hi]; split_ifs
    · exact abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b
    · simp
  have hφ_lo_int (q : ι) : Integrable (φ_lo q) P_ex :=
    hrcr_int.mono' (hφ_lo_m q).aestronglyMeasurable
      (Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact hlo_le q b)
  have hφ_hi_int (q : ι) : Integrable (φ_hi q) P_ex :=
    hrcr_int.mono' (hφ_hi_m q).aestronglyMeasurable
      (Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact hhi_le q b)
  have hf_lo_le (q : ι) (b : ℕ → E × Bool) :
      |f_lo q b| ≤ regenCycleReal b + ∫ b', regenCycleReal b' ∂P_ex :=
    (abs_sub _ _).trans (add_le_add (hlo_le q b) (abs_integral_le_integral_abs.trans
      (integral_mono (hφ_lo_int q).abs hrcr_int (hlo_le q))))
  have hf_hi_le (q : ι) (b : ℕ → E × Bool) :
      |f_hi q b| ≤ regenCycleReal b + ∫ b', regenCycleReal b' ∂P_ex :=
    (abs_sub _ _).trans (add_le_add (hhi_le q b) (abs_integral_le_integral_abs.trans
      (integral_mono (hφ_hi_int q).abs hrcr_int (hhi_le q))))
  simp_rw [maxPartialSup_def, partialSup_def]
  refine Finset.sup'_le _ _ fun m hm ↦ ciSup_le fun q ↦ ?_
  have hdecomp : f q = fun b ↦ f_lo q b + f_hi q b := funext fun b ↦ by
    have h1' : φ_lo q b + φ_hi q b = f q b := by
      dsimp only [φ_lo, φ_hi]; split_ifs with h1' h2' h2' <;> linarith
    have h2' : (∫ b', φ_lo q b' ∂P_ex) + (∫ b', φ_hi q b' ∂P_ex) = 0 := by
      rw [← integral_add (hφ_lo_int q) (hφ_hi_int q)]
      have hfn : (fun b' ↦ φ_lo q b' + φ_hi q b') = f q := funext fun b' ↦ by
        dsimp only [φ_lo, φ_hi]; split_ifs with h1' h2' h2' <;> linarith
      rw [hfn]; exact hcenter q
    dsimp only [f_lo, f_hi]; linarith
  rw [hdecomp]
  have htri : |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), (f_lo q (B k ω) +
    f_hi q (B k ω))| ≤
      |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), f_lo q (B k ω)| +
      |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), f_hi q (B k ω)| := by
    rw [Finset.sum_add_distrib]; exact abs_add_le _ _
  have hle1 := (le_ciSup (bddAbove_partialSum_of_le hf_lo_le B m ω) q).trans
    (Finset.le_sup' (fun m' ↦ ⨆ q' : ι,
      |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m'), f_lo q' (B k ω)|) hm)
  have hle2 := (le_ciSup (bddAbove_partialSum_of_le hf_hi_le B m ω) q).trans
    (Finset.le_sup' (fun m' ↦ ⨆ q' : ι,
      |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m'), f_hi q' (B k ω)|) hm)
  linarith

/-- Tail inequality for the maximal partial supremum of truncated centered excursion blocks. -/
lemma tail_truncated_excursionBlock_le {E ι : Type*} [MeasurableSpace E]
    [Countable ι] [Nonempty ι] [LinearOrder ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (hmono : ∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x)
    {M : ℕ} (hM : 0 < M) {κ₁ : ℝ} (hκ₁ : 0 < κ₁)
    {P_ex P₀ : Measure (ℕ → E × Bool)} [IsProbabilityMeasure P_ex] [IsProbabilityMeasure P₀]
    (hE2_int : Integrable (fun b ↦ regenCycleReal b ^ 2) P_ex)
    {E2 : ℝ} (hE2_pos : 0 < E2) (hE2_eq : ∫ b, regenCycleReal b ^ 2 ∂P_ex ≤ E2)
    (π : Measure E) [IsProbabilityMeasure π]
    (B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool)) (hBm : ∀ k, Measurable (B k))
    (hB_law : ∀ k, P₀.map (B k) = P_ex) (hB_ind : iIndepFun B P₀)
    {u : ℝ} (hu : 0 < u) :
    let φ_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦
      if regenCycleReal b ≤ κ₁ then
        regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b
      else 0
    let f_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ φ_lo q b - ∫ b', φ_lo q b' ∂P_ex
    P₀.real {ω | u + 9000 * √((M : ℝ) * E2) < maxPartialSup f_lo B ω} ≤
      30 * Real.exp (-(u ^ 2 / (7200 * ((M : ℝ) * E2) + 3060 * κ₁ * u))) := by
  intro φ_lo f_lo
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hφ_m (q : ι) : Measurable (φ_lo q) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_regenCycleReal)
      (measurable_regenInitSum ((hφ q).sub measurable_const)) measurable_const
  have hf_m (q : ι) : Measurable (f_lo q) := (hφ_m q).sub measurable_const
  have hφ_bdd (q : ι) (b : ℕ → E × Bool) : |φ_lo q b| ≤ κ₁ := by
    dsimp only [φ_lo]; split_ifs with hle
    · exact (abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b).trans hle
    · simp [hκ₁.le]
  have hφ_int (q : ι) : Integrable (φ_lo q) P_ex :=
    (integrable_const κ₁).mono' (hφ_m q).aestronglyMeasurable
      (Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd q b)
  have hf_bdd (q : ι) (b : ℕ → E × Bool) : |f_lo q b| ≤ 2 * κ₁ := by
    have h2 : |∫ b', φ_lo q b' ∂P_ex| ≤ κ₁ := abs_integral_le_integral_abs.trans
      ((integral_mono (hφ_int q).abs (integrable_const κ₁) (hφ_bdd q)).trans_eq (by simp))
    exact (abs_sub (φ_lo q b) (∫ b', φ_lo q b' ∂P_ex)).trans
      (show |φ_lo q b| + |∫ b', φ_lo q b' ∂P_ex| ≤ 2 * κ₁ by linarith [hφ_bdd q b])
  have hms := measureReal_maxPartialSup_gt_le_thirty_mul hf_m hB_ind
    (fun i j ↦ ⟨(hBm i).aemeasurable, (hBm j).aemeasurable, (hB_law i).trans (hB_law j).symm⟩)
    (fun i ↦ Eventually.of_forall fun ω ↦ ⟨2 * κ₁, by rintro _ ⟨q, rfl⟩; exact hf_bdd q (B i ω)⟩)
    (u + 9000 * √((M : ℝ) * E2))
  rw [show (u + 9000 * √((M : ℝ) * E2)) / 30 = u / 30 + 300 * √((M : ℝ) * E2) by ring] at hms
  let Z : (ℕ → E × Bool) → ℝ := fun ω ↦ ⨆ q : ι, |∑ k : Fin M, f_lo q (B k ω)|
  have hpart_eq : partialSup f_lo B M = Z := by
    ext ω; rw [partialSup_def]; congr 1; funext q; congr 1
    exact Finset.sum_congr (Finset.filter_true_of_mem fun k _ ↦ k.2) fun _ _ ↦ rfl
  have hEZ : ∫ ω, Z ω ∂P₀ ≤ 288 * √((M : ℝ) * E2) :=
    expect_sup_truncated_block_le hφ h0 h1 hmono hM κ₁ hκ₁.le hE2_int E2 hE2_eq π B hBm hB_law
      hB_ind
  have hf_mean (q : ι) (k : Fin M) : ∫ ω, f_lo q (B k ω) ∂P₀ = 0 := by
    have hev := integral_map (hBm k).aemeasurable (hf_m q).aestronglyMeasurable (μ := P₀)
    rw [hB_law k] at hev
    exact hev.symm.trans (by
      change ∫ b, (φ_lo q b - ∫ b', φ_lo q b' ∂P_ex) ∂P_ex = 0
      rw [integral_sub (hφ_int q) (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self])
  let v : ℝ := u / 30 + 12 * √((M : ℝ) * E2)
  have hv_pos : 0 < v := by positivity
  have hsub_ev : {ω | u / 30 + 300 * √((M : ℝ) * E2) < partialSup f_lo B M ω} ⊆
      {ω | ∫ ω', Z ω' ∂P₀ + v ≤ Z ω} := fun ω hω ↦ by
    rw [hpart_eq] at hω; change u / 30 + 300 * √((M : ℝ) * E2) < Z ω at hω
    change ∫ ω', Z ω' ∂P₀ + v ≤ Z ω; dsimp only [v]; linarith
  have hbq := measureReal_iSup_abs_sum_ge_le_bousquet hBm hB_ind hf_m (by positivity : 0 ≤ 2 * κ₁)
    hf_bdd hf_mean hv_pos.le
  let σsq : ℝ := ⨆ q : ι, ∑ k : Fin M, ∫ ω, (f_lo q (B k ω)) ^ 2 ∂P₀
  have hσ_le : σsq ≤ (M : ℝ) * E2 := by
    refine ciSup_le fun q ↦ ?_
    have hk_le (k : Fin M) : ∫ ω, (f_lo q (B k ω)) ^ 2 ∂P₀ ≤ E2 := by
      have hev := integral_map (hBm k).aemeasurable
        ((hf_m q).pow_const 2).aestronglyMeasurable (μ := P₀)
      rw [hB_law k] at hev; rw [hev.symm]
      set μq := ∫ b', φ_lo q b' ∂P_ex
      have hφsq_int : Integrable (fun b ↦ φ_lo q b ^ 2) P_ex :=
        (integrable_const (κ₁ ^ 2)).mono' ((hφ_m q).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun b ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd q b) 2)
      have hvar_eq : ∫ b, (f_lo q b) ^ 2 ∂P_ex = (∫ b, φ_lo q b ^ 2 ∂P_ex) - μq ^ 2 := by
        have hexp : (fun b ↦ (f_lo q b) ^ 2) =
            fun b ↦ (φ_lo q b ^ 2 - 2 * μq * φ_lo q b) + μq ^ 2 := funext fun b ↦ by
          dsimp only [f_lo, μq]; ring
        rw [hexp,
          integral_add (f := fun b ↦ φ_lo q b ^ 2 - 2 * μq * φ_lo q b) (g := fun _ ↦ μq ^ 2)
            (hφsq_int.sub ((hφ_int q).const_mul (2 * μq))) (integrable_const _),
          integral_sub hφsq_int ((hφ_int q).const_mul (2 * μq)), integral_const_mul,
          integral_const, probReal_univ, one_smul]
        change (∫ b, φ_lo q b ^ 2 ∂P_ex) - 2 * μq * μq + μq ^ 2 = _; ring
      rw [hvar_eq]
      have hle_rcr : ∫ b, φ_lo q b ^ 2 ∂P_ex ≤ E2 :=
        (integral_mono hφsq_int hE2_int fun b ↦ by
          dsimp only [φ_lo]; split_ifs
          · rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b) 2
          · simp).trans hE2_eq
      linarith [sq_nonneg μq]
    exact (Finset.sum_le_sum fun k _ ↦ hk_le k).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hEZ_nn : 0 ≤ ∫ ω', Z ω' ∂P₀ := integral_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hσ_nn : 0 ≤ σsq := Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have hden_pos : 0 < 2 * (σsq + 2 * (2 * κ₁) * ∫ ω', Z ω' ∂P₀) + (2 / 3) * (2 * κ₁) * v := by
    positivity
  have hden_le : 2 * (σsq + 2 * (2 * κ₁) * ∫ ω', Z ω' ∂P₀) + (2 / 3) * (2 * κ₁) * v ≤
      2 * ((M : ℝ) * E2) + 2320 * κ₁ * √((M : ℝ) * E2) + (4 / 3) * κ₁ * (u / 30) := by
    dsimp only [v]; nlinarith [hu.le, hκ₁.le]
  have hS_pos : 0 < √((M : ℝ) * E2) := Real.sqrt_pos.mpr (mul_pos hMpos hE2_pos)
  have hv_sq_ge : (u / 30) ^ 2 + 24 * (u / 30) * √((M : ℝ) * E2) ≤ v ^ 2 := by
    dsimp only [v]; nlinarith [sq_nonneg (12 * √((M : ℝ) * E2))]
  have hexp_ge : u ^ 2 / (7200 * ((M : ℝ) * E2) + 3060 * κ₁ * u) ≤
      v ^ 2 / (2 * (σsq + 2 * (2 * κ₁) * ∫ ω', Z ω' ∂P₀) + (2 / 3) * (2 * κ₁) * v) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg v) hden_pos hden_le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1' : u ^ 2 * (2 * ((M : ℝ) * E2) + 2320 * κ₁ * √((M : ℝ) * E2) +
        (4 / 3) * κ₁ * (u / 30)) ≤
        ((u / 30) ^ 2 + 24 * (u / 30) * √((M : ℝ) * E2)) *
          (7200 * ((M : ℝ) * E2) + 3060 * κ₁ * u) := by
      have hterm1 : u ^ 2 * (2 * ((M : ℝ) * E2)) ≤ (u / 30) ^ 2 * (7200 * ((M : ℝ) * E2)) := by
        nlinarith [mul_pos hMpos hE2_pos, sq_nonneg u]
      have hterm2 : u ^ 2 * (2320 * κ₁ * √((M : ℝ) * E2)) ≤
          24 * (u / 30) * √((M : ℝ) * E2) * (3060 * κ₁ * u) := by
        nlinarith [mul_pos (mul_pos hκ₁ hS_pos) (sq_pos_of_pos hu)]
      have hterm3 : u ^ 2 * ((4 / 3) * κ₁ * (u / 30)) ≤ (u / 30) ^ 2 * (3060 * κ₁ * u) := by
        nlinarith [mul_pos hκ₁ (pow_pos hu 3)]
      have hterm4 : 0 ≤ 24 * (u / 30) * √((M : ℝ) * E2) * (7200 * ((M : ℝ) * E2)) := by positivity
      linarith
    exact h1'.trans (mul_le_mul_of_nonneg_right hv_sq_ge (by positivity))
  exact hms.trans (mul_le_mul_of_nonneg_left ((measureReal_mono hsub_ev).trans (hbq.trans
    (Real.exp_le_exp.mpr (neg_le_neg hexp_ge)))) (by norm_num))

private lemma tail_unbounded_excursionBlock_le {E ι : Type*} [MeasurableSpace E]
    [Nonempty ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    {M : ℕ} (hM : 0 < M)
    {P_ex P₀ : Measure (ℕ → E × Bool)} [IsProbabilityMeasure P_ex] [IsProbabilityMeasure P₀]
    {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) (hMem_psi : MemOrliczPsi 1 regenCycleReal P_ex)
    (hNorm_psi : psiOrliczNorm 1 regenCycleReal P_ex ≤ ρ₀)
    (π : Measure E) [IsProbabilityMeasure π]
    (B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool)) (hBm : ∀ k, Measurable (B k))
    (hB_law : ∀ k, P₀.map (B k) = P_ex) (hB_ind : iIndepFun B P₀)
    {u : ℝ} (_hu : 0 < u) :
    let τ_cut := 2 * ρ₀ * Real.log (2 * (M : ℝ) + 2)
    let φ_hi : ι → (ℕ → E × Bool) → ℝ := fun q b ↦
      if τ_cut < regenCycleReal b then
        regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b
      else 0
    let f_hi : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ φ_hi q b - ∫ b', φ_hi q b' ∂P_ex
    P₀.real {ω | u + 2 * ρ₀ < maxPartialSup f_hi B ω} ≤ Real.exp (1 - u / (2 * ρ₀)) := by
  intro τ_cut φ_hi f_hi
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le zero_lt_one hρ₀
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (M : ℝ) + 2) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) (by linarith))
  have hτ_pos : 0 < τ_cut := by dsimp only [τ_cut]; positivity
  let W : (ℕ → E × Bool) → ℝ := fun b ↦ if τ_cut < regenCycleReal b then regenCycleReal b else 0
  have hW_m : Measurable W :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_regenCycleReal)
      measurable_regenCycleReal measurable_const
  have hW_nn (b : ℕ → E × Bool) : 0 ≤ W b := by
    dsimp only [W]; split_ifs <;> [exact regenCycleReal_nonneg b; exact le_rfl]
  have hW_le (b : ℕ → E × Bool) : W b ≤ regenCycleReal b := by
    dsimp only [W]; split_ifs <;> [exact le_rfl; exact regenCycleReal_nonneg b]
  have hrcr_int : Integrable regenCycleReal P_ex :=
    hMem_psi.integrable zero_lt_one measurable_regenCycleReal.aestronglyMeasurable
  have hW_int : Integrable W P_ex :=
    hrcr_int.mono' hW_m.aestronglyMeasurable (Eventually.of_forall fun b ↦ by
      rw [Real.norm_of_nonneg (hW_nn b)]; exact hW_le b)
  let θ : ℝ := (2 * ρ₀)⁻¹
  have hθ_pos : 0 < θ := by positivity
  have hmgf_W : Integrable (fun b ↦ Real.exp (θ * W b)) P_ex ∧
      ∫ b, Real.exp (θ * W b) ∂P_ex ≤ Real.exp ((M + 1 : ℝ)⁻¹) ∧
      ∫ b, W b ∂P_ex ≤ (2 * ρ₀) * (M + 1 : ℝ)⁻¹ := by
    let s := psiOrliczNorm 1 regenCycleReal P_ex
    rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 regenCycleReal P_ex) with hs0 | hs_pos
    · have hzero := measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero zero_lt_one
        measurable_regenCycleReal.aestronglyMeasurable hMem_psi hs0.symm hτ_pos
      have hae0 : ∀ᵐ b ∂P_ex, W b = 0 := by
        have hnull : P_ex {b | τ_cut ≤ |regenCycleReal b|} = 0 :=
          (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hzero
        filter_upwards [compl_mem_ae_iff.mpr hnull] with b hb
        simp only [mem_compl_iff, mem_ofPred_eq, not_le, abs_of_nonneg (regenCycleReal_nonneg b)]
          at hb
        dsimp only [W]; exact ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hb.le hlt).elim
      have hint1 : Integrable (fun b ↦ Real.exp (θ * W b)) P_ex :=
        (integrable_const (1 : ℝ)).congr (hae0.mono fun b hb ↦ by
          simp only [hb, mul_zero, Real.exp_zero])
      refine ⟨hint1, ?_, ?_⟩
      · rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ))
          (hae0.mono fun b hb ↦ by simp only [hb, mul_zero, Real.exp_zero]),
          integral_const, probReal_univ, one_smul]
        exact Real.one_le_exp (by positivity)
      · rw [integral_congr_ae hae0, integral_zero]; positivity
    · have hpsi_int := lintegral_psiOrlicz_div_psiOrliczNorm_le_one zero_lt_one
        measurable_regenCycleReal.aestronglyMeasurable hMem_psi hs_pos
      have hpsi_integrable : Integrable (fun b ↦ Real.exp (regenCycleReal b / s) - 1) P_ex := by
        have hnn_p : ∀ᵐ b ∂P_ex, 0 ≤ psiOrlicz 1 (|regenCycleReal b| / s) :=
          Eventually.of_forall fun b ↦ psiOrlicz_nonneg 1 (by positivity)
        have hint_p : Integrable (fun b ↦ psiOrlicz 1 (|regenCycleReal b| / s)) P_ex :=
          ⟨(((continuous_abs.measurable.comp measurable_regenCycleReal).div_const s).pow_const
              1 |>.exp.sub measurable_const).aestronglyMeasurable,
           (hasFiniteIntegral_iff_ofReal hnn_p).mpr (hpsi_int.trans_lt ENNReal.one_lt_top)⟩
        exact hint_p.congr (Eventually.of_forall fun b ↦ by
          dsimp only; rw [psiOrlicz_def, Real.rpow_one, abs_of_nonneg (regenCycleReal_nonneg b)])
      have hexp_s_le : ∫ b, Real.exp (regenCycleReal b / s) ∂P_ex ≤ 2 := by
        have hsub_le : ∫ b, (Real.exp (regenCycleReal b / s) - 1) ∂P_ex ≤ 1 := by
          have hcongr : (fun b : ℕ → E × Bool ↦ Real.exp (regenCycleReal b / s) - 1) =
              fun b ↦ psiOrlicz 1 (|regenCycleReal b| / s) := funext fun b ↦ by
            rw [psiOrlicz_def, Real.rpow_one, abs_of_nonneg (regenCycleReal_nonneg b)]
          rw [hcongr, integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ psiOrlicz_nonneg 1 (by positivity))
            (hcongr ▸ hpsi_integrable.1)]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa [ENNReal.ofReal_one] using hpsi_int)
        have hsum_eq : ∫ b, ((Real.exp (regenCycleReal b / s) - 1) + 1) ∂P_ex =
            ∫ b, Real.exp (regenCycleReal b / s) ∂P_ex := by congr 1; funext b; ring
        rw [← hsum_eq, integral_add hpsi_integrable (integrable_const 1), integral_const,
          probReal_univ, one_smul]
        linarith
      have hpt (b : ℕ → E × Bool) :
          Real.exp (θ * W b) - 1 ≤ (2 * (M : ℝ) + 2)⁻¹ * Real.exp (regenCycleReal b / s) := by
        dsimp only [W]; split_ifs with hlt
        · have hle_s : θ * regenCycleReal b ≤
              regenCycleReal b / s - Real.log (2 * (M : ℝ) + 2) := by
            have h1' : θ * regenCycleReal b ≤ (2 * s)⁻¹ * regenCycleReal b :=
              mul_le_mul_of_nonneg_right
                (inv_anti₀ (by positivity) (by linarith [show s ≤ ρ₀ from hNorm_psi]))
                (regenCycleReal_nonneg b)
            have h2' : (2 * ρ₀)⁻¹ * τ_cut = Real.log (2 * (M : ℝ) + 2) := by
              dsimp only [τ_cut]; field_simp [hρ_pos.ne']
            have h3' : (2 * ρ₀)⁻¹ * τ_cut ≤ (2 * s)⁻¹ * regenCycleReal b :=
              mul_le_mul (inv_anti₀ (by positivity) (by linarith [show s ≤ ρ₀ from hNorm_psi]))
                hlt.le hτ_pos.le (by positivity)
            have h4' : regenCycleReal b / s = 2 * ((2 * s)⁻¹ * regenCycleReal b) := by
              field_simp [hs_pos.ne']
            linarith
          calc Real.exp (θ * regenCycleReal b) - 1 ≤ Real.exp (θ * regenCycleReal b) := by linarith
            _ ≤ Real.exp (regenCycleReal b / s - Real.log (2 * (M : ℝ) + 2)) :=
                Real.exp_le_exp.mpr hle_s
            _ = (2 * (M : ℝ) + 2)⁻¹ * Real.exp (regenCycleReal b / s) := by
                rw [Real.exp_sub, Real.exp_log (by positivity), div_eq_inv_mul, mul_comm]
        · simp only [mul_zero, Real.exp_zero, sub_self]; positivity
      have hexp_s_int : Integrable (fun b ↦ Real.exp (regenCycleReal b / s)) P_ex :=
        (hpsi_integrable.add (integrable_const (1 : ℝ))).congr
          (Eventually.of_forall fun b ↦ by simp only [Pi.add_apply]; ring)
      have hdiff_int : Integrable (fun b ↦ Real.exp (θ * W b) - 1) P_ex :=
        (hexp_s_int.const_mul (2 * (M : ℝ) + 2)⁻¹).mono'
          (((hW_m.const_mul θ).exp).sub measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun b ↦ by
            rw [Real.norm_of_nonneg
              (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ_pos.le (hW_nn b))))]
            exact hpt b)
      have hdiff_le : ∫ b, (Real.exp (θ * W b) - 1) ∂P_ex ≤ (M + 1 : ℝ)⁻¹ :=
        (integral_mono hdiff_int (hexp_s_int.const_mul _) hpt).trans (by
          rw [integral_const_mul]
          exact (mul_le_mul_of_nonneg_left hexp_s_le (by positivity)).trans_eq (by field_simp))
      have hint_w : Integrable (fun b ↦ Real.exp (θ * W b)) P_ex :=
        (hdiff_int.add (integrable_const (1 : ℝ))).congr
          (Eventually.of_forall fun b ↦ by simp only [Pi.add_apply]; ring)
      refine ⟨hint_w, ?_, ?_⟩
      · have hsum_eq : ∫ b, ((Real.exp (θ * W b) - 1) + 1) ∂P_ex =
            ∫ b, Real.exp (θ * W b) ∂P_ex := by congr 1; funext b; ring
        rw [← hsum_eq, integral_add hdiff_int (integrable_const 1), integral_const, probReal_univ,
          one_smul]
        linarith [hdiff_le, Real.add_one_le_exp ((M + 1 : ℝ)⁻¹)]
      · have h1' := (integral_mono (hW_int.const_mul θ) hdiff_int fun b ↦ by
          linarith [Real.add_one_le_exp (θ * W b)]).trans hdiff_le
        rw [integral_const_mul, ← le_div_iff₀' hθ_pos] at h1'
        exact h1'.trans_eq (by dsimp only [θ]; field_simp)
  have hφ_bdd (q : ι) (b : ℕ → E × Bool) : |φ_hi q b| ≤ W b := by
    dsimp only [φ_hi, W]; split_ifs
    · exact abs_regenInitSum_centered_le_regenCycleReal (hφ q) (h0 q) (h1 q) π b
    · simp
  have hφ_int (q : ι) : Integrable (φ_hi q) P_ex :=
    hW_int.mono' (Measurable.ite (measurableSet_Ioi.preimage measurable_regenCycleReal)
      (measurable_regenInitSum ((hφ q).sub measurable_const)) measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd q b)
  let S_W : (ℕ → E × Bool) → ℝ := fun ω ↦ ∑ k : Fin M, W (B k ω)
  have hmax_le (ω : ℕ → E × Bool) : maxPartialSup f_hi B ω ≤ S_W ω + 2 * ρ₀ := by
    simp_rw [maxPartialSup_def, partialSup_def]
    refine Finset.sup'_le _ _ fun m _ ↦ ciSup_le fun q ↦ ?_
    have h2' := abs_integral_le_integral_abs.trans (integral_mono (hφ_int q).abs hW_int (hφ_bdd q))
    calc |∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m), f_hi q (B k ω)|
        ≤ ∑ k ∈ Finset.univ, |f_hi q (B k ω)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ Finset.univ) fun _ _ _ ↦ abs_nonneg _)
      _ ≤ ∑ k : Fin M, (W (B k ω) + ∫ b', W b' ∂P_ex) :=
          Finset.sum_le_sum fun k _ ↦
            (abs_sub (φ_hi q (B k ω)) (∫ b',
              φ_hi q b' ∂P_ex)).trans (by linarith [hφ_bdd q (B k ω)])
      _ = S_W ω + (M : ℝ) * ∫ b', W b' ∂P_ex := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ S_W ω + 2 * ρ₀ := by
          have : (M : ℝ) * ∫ b', W b' ∂P_ex ≤ 2 * ρ₀ :=
            (mul_le_mul_of_nonneg_left hmgf_W.2.2 hMpos.le).trans (by
              rw [show (M : ℝ) * ((2 * ρ₀) * (M + 1 : ℝ)⁻¹) =
                (2 * ρ₀) * ((M : ℝ) / (M + 1 : ℝ)) by ring]
              exact (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
                (by positivity)).trans_eq (mul_one _))
          linarith
  have hprod_int : Integrable (fun ω ↦ Real.exp (θ * S_W ω)) P₀ ∧
      ∫ ω, Real.exp (θ * S_W ω) ∂P₀ ≤ Real.exp 1 := by
    let WB : Fin M → (ℕ → E × Bool) → ℝ := fun k ω ↦ W (B k ω)
    have hWBi : iIndepFun WB P₀ := hB_ind.comp (fun _ b ↦ W b) fun _ ↦ hW_m
    let G : Fin M → (ℕ → E × Bool) → ℝ := fun k ω ↦ Real.exp (θ * W (B k ω))
    have hGi : iIndepFun G P₀ :=
      hB_ind.comp (fun _ b ↦ Real.exp (θ * W b)) fun _ ↦ (hW_m.const_mul θ).exp
    have hGk_int (k : Fin M) : Integrable (G k) P₀ ∧ ∫ ω, G k ω ∂P₀ ≤ Real.exp ((M + 1 : ℝ)⁻¹) := by
      have hev := integrable_map_measure ((hW_m.const_mul θ).exp.aestronglyMeasurable)
        (hBm k).aemeasurable (μ := P₀)
      have hi_eq := integral_map (hBm k).aemeasurable
        ((hW_m.const_mul θ).exp.aestronglyMeasurable) (μ := P₀)
      rw [hB_law k] at hev hi_eq
      exact ⟨hev.mp hmgf_W.1, hi_eq.symm.trans_le hmgf_W.2.1⟩
    have hint_exp : Integrable (fun ω ↦ Real.exp (θ * S_W ω)) P₀ :=
      (hWBi.integrable_exp_mul_sum (fun k ↦ hW_m.comp (hBm k)) (s := Finset.univ)
        (fun k _ ↦ (hGk_int k).1)).congr
        (Eventually.of_forall fun ω ↦ by simp only [S_W, WB, Finset.sum_apply])
    have hpe : (fun ω ↦ Real.exp (θ * S_W ω)) = fun ω ↦ ∏ k : Fin M, G k ω := funext fun ω ↦ by
      dsimp only [G, S_W]; rw [← Real.exp_sum, Finset.mul_sum]
    refine ⟨hint_exp, ?_⟩
    rw [hpe, hGi.integral_fun_prod_eq_prod_integral fun k ↦ (hGk_int k).1.1]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
      fun k _ ↦ (hGk_int k).2).trans (by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith))
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    hprod_int.1 (Real.exp (θ * u))
  have hev_eq : {ω | Real.exp (θ * u) ≤ Real.exp (θ * S_W ω)} = {ω | u ≤ S_W ω} := by
    ext ω; simp only [mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_of_pos_left hθ_pos]
  rw [hev_eq] at hmk
  have hmk' : P₀.real {ω | u ≤ S_W ω} ≤ Real.exp (1 - u / (2 * ρ₀)) := by
    have hdiv := (le_div_iff₀' (Real.exp_pos (θ * u))).mpr (hmk.trans hprod_int.2)
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add] at hdiv
    exact hdiv.trans_eq (by congr 1; dsimp only [θ]; ring)
  have hsub_u : {ω | u + 2 * ρ₀ < maxPartialSup f_hi B ω} ⊆ {ω | u ≤ S_W ω} := fun ω hω ↦ by
    have := hmax_le ω; change u + 2 * ρ₀ < maxPartialSup f_hi B ω at hω; change u ≤ S_W ω; linarith
  exact (measureReal_mono hsub_u).trans hmk'

/-- Truncated-plus-unbounded i.i.d. excursion block tail inequality: for `M` independent
excursion blocks `B k` with common law `P_ex` satisfying `∫ RCR^2 dP_ex ≤ E2` and
`psiOrliczNorm 1 RCR P_ex ≤ ρ₀` (`1 ≤ ρ₀`), the maximal partial empirical supremum over any
countable monotone `[0, 1]`-valued class `φ : ι → E → ℝ` satisfies a sub-Gaussian/sub-exponential
Bernstein-type upper tail bound. -/
theorem measureReal_excursionBlockSum_sup_gt_le {E ι : Type*} [MeasurableSpace E]
    [Countable ι] [Nonempty ι] [LinearOrder ι] {φ : ι → E → ℝ} (hφ : ∀ q, Measurable (φ q))
    (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1)
    (hmono : ∀ q₁ q₂, q₁ ≤ q₂ → ∀ x, φ q₁ x ≤ φ q₂ x)
    {M : ℕ} (hM : 0 < M)
    {P_ex P₀ : Measure (ℕ → E × Bool)} [IsProbabilityMeasure P_ex] [IsProbabilityMeasure P₀]
    (hE2_int : Integrable (fun b ↦ regenCycleReal b ^ 2) P_ex)
    {E2 : ℝ} (hE2_pos : 0 < E2) (hE2_eq : ∫ b, regenCycleReal b ^ 2 ∂P_ex ≤ E2)
    {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) (hMem_psi : MemOrliczPsi 1 regenCycleReal P_ex)
    (hNorm_psi : psiOrliczNorm 1 regenCycleReal P_ex ≤ ρ₀)
    (π : Measure E) [IsProbabilityMeasure π]
    (hcenter : ∀ q : ι, ∫ b, regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b ∂P_ex = 0)
    (B : Fin M → (ℕ → E × Bool) → (ℕ → E × Bool)) (hBm : ∀ k, Measurable (B k))
    (hB_law : ∀ k, P₀.map (B k) = P_ex) (hB_ind : iIndepFun B P₀)
    {u : ℝ} (hu : 0 < u) :
    let τ_cut := 2 * ρ₀ * Real.log (2 * (M : ℝ) + 2)
    P₀.real {ω | u + 9000 * √((M : ℝ) * E2) + 2 * ρ₀ <
        maxPartialSup (fun q b ↦ regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b) B ω} ≤
      30 * Real.exp (-((u / 2) ^ 2 / (7200 * ((M : ℝ) * E2) + 3060 * τ_cut * (u / 2)))) +
      Real.exp (1 - (u / 2) / (2 * ρ₀)) := by
  intro τ_cut
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le zero_lt_one hρ₀
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (M : ℝ) + 2) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) (by linarith))
  have hτ_pos : 0 < τ_cut := by dsimp only [τ_cut]; positivity
  have hrcr_int : Integrable regenCycleReal P_ex :=
    hMem_psi.integrable zero_lt_one measurable_regenCycleReal.aestronglyMeasurable
  let f : ι → (ℕ → E × Bool) → ℝ := fun q b ↦
    regenInitSum 1 (fun y ↦ φ q y - ∫ z, φ q z ∂π) b
  let φ_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ if regenCycleReal b ≤ τ_cut then f q b else 0
  let φ_hi : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ if τ_cut < regenCycleReal b then f q b else 0
  let f_lo : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ φ_lo q b - ∫ b', φ_lo q b' ∂P_ex
  let f_hi : ι → (ℕ → E × Bool) → ℝ := fun q b ↦ φ_hi q b - ∫ b', φ_hi q b' ∂P_ex
  have hsub_union :
      {ω | u + 9000 * √((M : ℝ) * E2) + 2 * ρ₀ < maxPartialSup f B ω} ⊆
      {ω | u / 2 + 9000 * √((M : ℝ) * E2) < maxPartialSup f_lo B ω} ∪
      {ω | u / 2 + 2 * ρ₀ < maxPartialSup f_hi B ω} := by
    intro ω hω
    have hsum := maxPartialSup_trunc_split hφ h0 h1 hrcr_int π hcenter B τ_cut ω
    change u + 9000 * √((M : ℝ) * E2) + 2 * ρ₀ < maxPartialSup f B ω at hω
    by_cases h1' : u / 2 + 9000 * √((M : ℝ) * E2) < maxPartialSup f_lo B ω
    · exact Or.inl h1'
    · refine Or.inr ?_; change u / 2 + 2 * ρ₀ < maxPartialSup f_hi B ω; linarith
  exact (measureReal_mono hsub_union).trans ((measureReal_union_le _ _).trans (add_le_add
    (tail_truncated_excursionBlock_le hφ h0 h1 hmono hM hτ_pos hE2_int hE2_pos hE2_eq
      π B hBm hB_law hB_ind (half_pos hu))
    (tail_unbounded_excursionBlock_le hφ h0 h1 hM hρ₀ hMem_psi hNorm_psi π B hBm hB_law
      hB_ind (half_pos hu))))


end Papers.arxiv_2607_12369
