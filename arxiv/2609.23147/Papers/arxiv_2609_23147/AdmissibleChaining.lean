module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafal Martynek, Rafal
   Meller, "A Gaussian Chain Rule Proof of the Banach Space Hanson Wright Bound",
   arXiv:2609.23147, https://arxiv.org/abs/2609.23147. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23147.Defs

import PaperLib.Probability.GenericChaining.SudakovGrowth
import PaperLib.Probability.LogSobolev.Gaussian

/-!
# Zero-Anchored Admissible Approximations, Retained-Step Pruning, and Multi-Scale Edge Tails

Formalizes the constructive admissible approximation sequences, geometric-error retained-step
pruning, seminorm Gaussian concentration, and simultaneous multi-scale edge tail bounds under
standard Lean axioms for Witold Bednorz, Rafal Martynek, and Rafal Meller,
*A Gaussian Chain-Rule Proof of the Banach-Space Hanson-Wright Bound* (`arXiv:2609.23147`,
Appendix A).

## Main declarations

- `Papers.arxiv_2609_23147.admissibleApproxConst`,
  `Papers.arxiv_2609_23147.exists_admissible_approx_zero`: admissible finite subsets
  `TSeq k ⊆ T` and maps `π k : ℝ^d → ℝ^d` with `TSeq 0 = {0}`, `|TSeq k| ≤ 2^(2^k)`, finite
  stabilization, and dyadic error series controlled by `setGaussianWidth T`.
- `Papers.arxiv_2609_23147.retainedStep`, `Papers.arxiv_2609_23147.retainedPrev`,
  `Papers.arxiv_2609_23147.retainedDiff`, `Papers.arxiv_2609_23147.retainedDiff_sum_eq`,
  `Papers.arxiv_2609_23147.retainedDiff_map_sum_eq`,
  `Papers.arxiv_2609_23147.tsum_norm_retainedDiff_le`,
  `Papers.arxiv_2609_23147.tsum_two_rpow_mul_norm_retainedDiff_le`: geometric-error
  retained-step pruning, exact finite telescoping, unweighted length budget `≤ 3 ‖t‖₂`, and
  weighted length budget `≤ 3 √2 Γ`.
- `Papers.arxiv_2609_23147.matrixSeminorm`,
  `Papers.arxiv_2609_23147.measureReal_matrixSeminorm_gt_le`: sharp one-sided Gaussian tail
  bound for `z ↦ sup_{A ∈ 𝒜} |⟪z, A v⟫|`.
- `Papers.arxiv_2609_23147.edgeSet`,
  `Papers.arxiv_2609_23147.measureReal_exists_edgeSet_matrixSeminorm_gt_le`: simultaneous
  multi-scale edge bound across `k ≥ 1` and `v ∈ 𝓔_k`.

## Source correspondence

- `arXiv:2609.23147`, Appendix A (`\label{app:chain}`, `\eqref{eq:admissible}`,
  `\eqref{eq:length-budget}`, `\eqref{eq:weighted-budget}`, `\eqref{eq:edge-concentration}`,
  `\eqref{eq:all-edges}`): `exists_admissible_approx_zero`, `retainedStep`, `retainedDiff`,
  `tsum_norm_retainedDiff_le`, `tsum_two_rpow_mul_norm_retainedDiff_le`, `matrixSeminorm`,
  `measureReal_matrixSeminorm_gt_le`, `edgeSet`,
  `measureReal_exists_edgeSet_matrixSeminorm_gt_le`.

## Formalization Notes

None.
-/
public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal ENNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2609_23147

/-! ### Private Euclidean, Gaussian, and Tail Helpers -/

private lemma two_rpow_half_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) :=
  Real.rpow_pos_of_pos zero_lt_two _

private lemma two_rpow_half_succ (k : ℕ) :
    (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) = Real.sqrt 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
  rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two,
    ← Real.sqrt_eq_rpow, mul_comm]

private lemma two_rpow_half_sq (k : ℕ) :
    ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
    show (k : ℝ) / 2 * (2 : ℕ) = (k : ℝ) by norm_num, Real.rpow_natCast]

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma nat_le_two_pow_two_pow (n : ℕ) : n ≤ 2 ^ (2 ^ (max 1 n)) := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : n ≤ max 1 n := le_max_right 1 n
  have h3 : 2 ^ n ≤ 2 ^ max 1 n := Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ max 1 n < 2 ^ (2 ^ max 1 n) := Nat.lt_two_pow_self
  omega

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := @Nat.one_le_two_pow n
    rw [pow_succ]
    omega

private lemma norm_toEuclideanLin_le_opNorm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin d)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm x
  rwa [← Matrix.l2_opNorm_def] at h

private lemma sSup_image_nonneg' {α : Type*} (S : Set α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ sSup (f '' S) :=
  Real.sSup_nonneg fun _ hy ↦ by obtain ⟨a, _, rfl⟩ := hy; exact hf a

private lemma csSup_image_le' {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ} {b : ℝ}
    (hf : ∀ a ∈ S, f a ≤ b) : sSup (f '' S) ≤ b :=
  csSup_le (hS.image f) fun _ hy ↦ by obtain ⟨a, ha, rfl⟩ := hy; exact hf a ha

private lemma sSup_image_le_of_nonneg' {α : Type*} {S : Set α} {f : α → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ a ∈ S, f a ≤ b) : sSup (f '' S) ≤ b := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hb
  · exact csSup_image_le' hS hf

private lemma lipschitzWith_sSup_of_forall {α X : Type*} [PseudoMetricSpace X] {S : Set α}
    (hS : S.Nonempty) {f : α → X → ℝ} {K : ℝ≥0}
    (hbdd : ∀ x, BddAbove ((fun a ↦ f a x) '' S))
    (hlip : ∀ a ∈ S, LipschitzWith K (f a)) :
    LipschitzWith K (fun x ↦ sSup ((fun a ↦ f a x) '' S)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, ?_⟩
  · rw [neg_le_sub_iff_le_add']
    refine csSup_image_le' hS fun a ha ↦ ?_
    have hd := (hlip a ha).dist_le_mul x y
    rw [Real.dist_eq, abs_le] at hd
    linarith [le_csSup (hbdd x) ⟨a, ha, rfl⟩]
  · rw [sub_le_iff_le_add']
    refine csSup_image_le' hS fun a ha ↦ ?_
    have hd := (hlip a ha).dist_le_mul x y
    rw [Real.dist_eq, abs_le] at hd
    linarith [le_csSup (hbdd y) ⟨a, ha, rfl⟩]

private lemma integral_sub_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {M A c : ℝ}
    (hZ_int : Integrable Z μ) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (htail : ∀ u : ℝ, 1 ≤ u → μ.real {ω | M + u * A < Z ω} ≤ c * Real.exp (-u ^ 2 / 2)) :
    ∫ ω, Z ω ∂μ ≤ M + (1 + c) * A := by
  let Y : Ω → ℝ := fun ω ↦ max 0 (Z ω - M)
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun _ ↦ le_max_left _ _
  have hY_int : Integrable Y μ := (integrable_const 0).sup (hZ_int.sub (integrable_const M))
  have hle_pt : ∀ ω, Z ω ≤ M + Y ω := fun ω ↦ by
    have : Z ω - M ≤ Y ω := le_max_right 0 (Z ω - M)
    linarith
  have hint_le : ∫ ω, Z ω ∂μ ≤ M + ∫ ω, Y ω ∂μ := by
    have h1 : ∫ ω, Z ω ∂μ ≤ ∫ ω, (M + Y ω) ∂μ :=
      integral_mono hZ_int ((integrable_const M).add hY_int) hle_pt
    have h2 : ∫ ω, (M + Y ω) ∂μ = M + ∫ ω, Y ω ∂μ := by
      rw [integral_add (integrable_const M) hY_int, integral_const, probReal_univ, one_smul]
    exact h1.trans_eq h2
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have hY0 : Y =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
      have hsub_ev : ∀ u : ℝ, 1 ≤ u → μ.real {ω | 0 < Y ω} ≤ c * Real.exp (-u ^ 2 / 2) := by
        intro u hu
        refine (measureReal_mono fun ω hω ↦ ?_).trans (htail u hu)
        change 0 < max 0 (Z ω - M) at hω
        have hpos : 0 < Z ω - M := by
          rcases max_cases 0 (Z ω - M) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h] at hω; exact absurd hω (lt_irrefl 0)
          · rwa [h] at hω
        change M + u * 0 < Z ω
        linarith
      have harg : Tendsto (fun u : ℝ ↦ -u ^ 2 / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
          two_pos)).congr fun u ↦ by dsimp; ring
      have hzero : μ.real {ω | 0 < Y ω} = 0 := le_antisymm
        (ge_of_tendsto (by simpa using (Real.tendsto_exp_atBot.comp harg).const_mul c)
          (eventually_atTop.mpr ⟨1, hsub_ev⟩)) measureReal_nonneg
      have hnull : μ {ω | Y ω ≠ 0} = 0 := by
        refine measure_mono_null (t := {ω | 0 < Y ω})
          (fun ω hω ↦ lt_of_le_of_ne (hY_nn ω) (Ne.symm hω)) ?_
        exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top _ _)
      exact ae_iff.mpr hnull
    rw [integral_congr_ae hY0] at hint_le
    simp only [integral_zero, add_zero, mul_zero] at hint_le ⊢
    exact hint_le
  · have hY_tail : ∀ u : ℝ, 1 ≤ u → μ.real {ω | u * A < Y ω} ≤ c * Real.exp (-u ^ 2 / 2) := by
      intro u hu
      refine (measureReal_mono fun ω hω ↦ ?_).trans (htail u hu)
      change u * A < max 0 (Z ω - M) at hω
      have huA : 0 < u * A := mul_pos (by linarith) hA_pos
      have hZM : u * A < Z ω - M := by
        rcases max_cases 0 (Z ω - M) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hω; exact absurd hω (not_lt_of_ge huA.le)
        · rwa [h] at hω
      change M + u * A < Z ω
      linarith
    have hcake := ProbabilityTheory.integral_le_of_subgaussian_tail
      (ae_of_all _ hY_nn) hY_int.aemeasurable hA_pos hc zero_lt_one hY_tail
    have hexp1 : Real.exp (-(1 : ℝ) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have hcexp : c * Real.exp (-(1 : ℝ) ^ 2 / 2) ≤ c :=
      (mul_le_mul_of_nonneg_left hexp1 hc).trans_eq (mul_one c)
    have hcalc : A * (1 + c * Real.exp (-(1 : ℝ) ^ 2 / 2) / 1) ≤ (1 + c) * A := by
      rw [div_one]
      exact (mul_le_mul_of_nonneg_left (by linarith) hA_pos.le).trans_eq (mul_comm _ _)
    linarith

private lemma summable_and_tsum_multiscale_edge_tail_le (c : ℝ) (hc : 1 ≤ c) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun k : ℕ ↦ c * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ (k + 1)) *
        Real.exp (-(3 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) + u) ^ 2 / 2)) ∧
      ∑' k : ℕ, c * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ (k + 1)) *
          Real.exp (-(3 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) + u) ^ 2 / 2) ≤
        c * Real.exp (-u ^ 2 / 2) := by
  have hc0 : 0 ≤ c := by linarith
  have hexp_decay : Real.exp (-(9 / 4 : ℝ)) ≤ 1 / 2 := by
    have hinv := (inv_le_inv₀ (Real.exp_pos (9 / 4 : ℝ)) (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith [Real.add_one_le_exp (9 / 4 : ℝ)])
    rw [← Real.exp_neg] at hinv
    simpa [neg_div] using hinv.trans_eq (by norm_num : (2 : ℝ)⁻¹ = 1 / 2)
  have hterm : ∀ k : ℕ,
      c * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ (k + 1)) *
          Real.exp (-(3 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) + u) ^ 2 / 2) ≤
        c * Real.exp (-u ^ 2 / 2) * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    set m : ℕ := k + 1
    have hpow2 : ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ m := two_rpow_half_sq m
    have hcross : 0 ≤ 3 * (2 : ℝ) ^ ((m : ℝ) / 2) * u :=
      mul_nonneg (mul_nonneg (by norm_num) (two_rpow_half_pos m).le) hu
    have hsq : -(3 * (2 : ℝ) ^ ((m : ℝ) / 2) + u) ^ 2 / 2 ≤
        -(9 / 2 : ℝ) * (2 : ℝ) ^ m - u ^ 2 / 2 := by
      have hexpand : (3 * (2 : ℝ) ^ ((m : ℝ) / 2) + u) ^ 2 =
          9 * ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 +
            2 * (3 * (2 : ℝ) ^ ((m : ℝ) / 2) * u) + u ^ 2 := by
        ring
      rw [hexpand, hpow2]
      linarith
    have hlog := log_two_lt_three_fourths
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      have := nat_add_one_le_two_pow m
      exact_mod_cast (by omega : m ≤ 2 ^ m)
    rw [mul_assoc, ← Real.exp_add]
    calc c * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ m + -(3 * (2 : ℝ) ^ ((m : ℝ) / 2) + u) ^ 2 / 2)
        ≤ c * Real.exp (-u ^ 2 / 2 + (-(9 / 4 : ℝ)) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc0
      _ = c * Real.exp (-u ^ 2 / 2) * (Real.exp (-(9 / 4 : ℝ))) ^ m := by
          rw [Real.exp_add, mul_comm (-(9 / 4 : ℝ)) (m : ℝ), Real.exp_nat_mul]; ring
      _ ≤ c * Real.exp (-u ^ 2 / 2) * (1 / 2 : ℝ) ^ m := by gcongr
  have hsum_dom : Summable (fun k : ℕ ↦ c * Real.exp (-u ^ 2 / 2) * (1 / 2 : ℝ) ^ (k + 1)) := by
    simp_rw [pow_succ', ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_lhs : Summable (fun k : ℕ ↦
      c * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ (k + 1)) *
        Real.exp (-(3 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) + u) ^ 2 / 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hsum_dom
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' k : ℕ, c * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ (k + 1)) *
          Real.exp (-(3 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) + u) ^ 2 / 2)
      ≤ ∑' k : ℕ, c * Real.exp (-u ^ 2 / 2) * (1 / 2 : ℝ) ^ (k + 1) :=
        hsum_lhs.tsum_le_tsum hterm hsum_dom
    _ = (c * Real.exp (-u ^ 2 / 2) * (1 / 2 : ℝ)) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
        simp_rw [pow_succ', ← mul_assoc]
        rw [tsum_mul_left]
    _ = c * Real.exp (-u ^ 2 / 2) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

/-! ### 1. Admissible Approximations and Retained-Step Pruning (Appendix A) -/

/-- Universal constant in the zero-anchored admissible chaining sequence, equal to
`2 * ProbabilityTheory.ferniqueTalagrandUpperConst + √(2 π)`. -/
def admissibleApproxConst : ℝ :=
  2 * ProbabilityTheory.ferniqueTalagrandUpperConst + Real.sqrt (2 * Real.pi)

theorem admissibleApproxConst_def :
    admissibleApproxConst =
      2 * ProbabilityTheory.ferniqueTalagrandUpperConst + Real.sqrt (2 * Real.pi) := by rfl

theorem admissibleApproxConst_pos : 0 < admissibleApproxConst := by
  rw [admissibleApproxConst_def]
  have := ProbabilityTheory.ferniqueTalagrandUpperConst_pos
  positivity

/-- **Admissible approximations anchored at `0`.**
For any finite subset `T ⊆ ℝ^d` containing `0`, there exist finite subsets `TSeq k ⊆ T` and
approximation maps `approx k : ℝ^d → ℝ^d` such that `TSeq 0 = {0}`, `|TSeq k| ≤ 2^(2^k)`,
`approx k t ∈ TSeq k` for all `t ∈ T`, `TSeq` and `approx` stabilize to `T` and `id` at all
sufficiently large levels, and
`∑' k, 2^(k / 2) * ‖t - approx k t‖ ≤ admissibleApproxConst * setGaussianWidth T` for all
`t ∈ T`. -/
theorem exists_admissible_approx_zero {d : ℕ} (T : Finset (EuclideanSpace ℝ (Fin d)))
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T) :
    ∃ (TSeq : ℕ → Finset (EuclideanSpace ℝ (Fin d)))
      (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      TSeq 0 = {0} ∧
      (∀ k, TSeq k ⊆ T) ∧
      (∀ k, (TSeq k).card ≤ 2 ^ (2 ^ k)) ∧
      (∀ k, ∀ t ∈ T, approx k t ∈ TSeq k) ∧
      (∃ K : ℕ, ∀ k ≥ K, TSeq k = T ∧ ∀ t ∈ T, approx k t = t) ∧
      ∀ t ∈ T, ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / 2) * ‖t - approx k t‖ ≤
        admissibleApproxConst * setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set K : ℕ := max 1 T.card
  by_cases hcard : T.card ≤ 1
  · have hT_eq : T = {0} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (le_antisymm hcard (Finset.card_pos.mpr ⟨0, h0⟩))
      have hx0 : 0 = x := Finset.mem_singleton.mp (hx ▸ h0)
      exact hx0 ▸ hx
    subst hT_eq
    refine ⟨fun _ ↦ {0}, fun _ _ ↦ 0, rfl, fun _ ↦ Finset.Subset.refl _,
      fun _ ↦ by rw [Finset.card_singleton]; exact Nat.one_le_two_pow,
      fun _ _ _ ↦ Finset.mem_singleton_self 0,
      ⟨1, fun _ _ ↦ ⟨rfl, fun t ht ↦ (Finset.mem_singleton.mp ht).symm⟩⟩,
      fun t ht ↦ ?_⟩
    rw [Finset.mem_singleton.mp ht]
    simp
  · push Not at hcard
    obtain ⟨t₁, ht₁, t₂, ht₂, hne12⟩ := Finset.one_lt_card.mp hcard
    have hw_pos : 0 < setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) := by
      have hd_pos : 0 < Metric.diam (T : Set (EuclideanSpace ℝ (Fin d))) := by
        have hd0 : (0 : ℝ) < dist t₁ t₂ := dist_pos.mpr hne12
        exact hd0.trans_le (Metric.dist_le_diam_of_mem T.finite_toSet.isBounded
          (Finset.mem_coe.mpr ht₁) (Finset.mem_coe.mpr ht₂))
      have hd_le := diam_le_sqrt_two_pi_mul_setGaussianWidth T.finite_toSet.isBounded
      by_contra hle
      push Not at hle
      have hmul : Real.sqrt (2 * Real.pi) *
          setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hle
      linarith
    have hgamma_le : ProbabilityTheory.gamma2 (T : Set (EuclideanSpace ℝ (Fin d))) dist ≤
        ProbabilityTheory.ferniqueTalagrandUpperConst *
          setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [setGaussianWidth_coe_finset]
      exact ProbabilityTheory.gamma2_le_const_mul_gaussianWidthFinset T
    have hfin : ProbabilityTheory.ennrealGamma2
        (T : Set (EuclideanSpace ℝ (Fin d))) dist < ⊤ :=
      ProbabilityTheory.isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite T.finite_toSet
    set B : ℝ := 2 * ProbabilityTheory.ferniqueTalagrandUpperConst *
      setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d)))
    have hB_pos : 0 < B := by
      dsimp only [B]
      have := ProbabilityTheory.ferniqueTalagrandUpperConst_pos
      positivity
    have hlt_B : ProbabilityTheory.ennrealGamma2 (T : Set (EuclideanSpace ℝ (Fin d))) dist <
        ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ProbabilityTheory.gamma2_def,
        ENNReal.ofReal_lt_ofReal_iff hB_pos]
      have hC_pos := ProbabilityTheory.ferniqueTalagrandUpperConst_pos
      dsimp only [B]
      nlinarith
    rw [ProbabilityTheory.ennrealGamma2_def] at hlt_B
    obtain ⟨A, hA_lt⟩ := iInf_lt_iff.mp hlt_B
    obtain ⟨hA, hcost_lt⟩ := iInf_lt_iff.mp hA_lt
    let repCell : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun C ↦
      if hC : (T.filter (· ∈ C)).Nonempty then Classical.choose hC else 0
    have hrep_mem : ∀ C : Set (EuclideanSpace ℝ (Fin d)),
        (T.filter (· ∈ C)).Nonempty → repCell C ∈ T ∧ repCell C ∈ C := fun C hC ↦ by
      have hspec := Classical.choose_spec hC
      simp only [repCell, dite_eq_left hC]
      exact Finset.mem_filter.mp hspec
    let TSeq : ℕ → Finset (EuclideanSpace ℝ (Fin d)) := fun k ↦
      if k = 0 then {0}
      else if k < K then ((A k).filter fun C ↦ (T.filter (· ∈ C)).Nonempty).image repCell
      else T
    let approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun k t ↦
      if k = 0 then 0
      else if k < K then repCell (ProbabilityTheory.cellOf A k t)
      else t
    refine ⟨TSeq, approx, by simp [TSeq], ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp only [TSeq]
      split_ifs with hk0 hkK
      · simpa using h0
      · intro x hx
        obtain ⟨C, hCf, rfl⟩ := Finset.mem_image.mp hx
        exact (hrep_mem C (Finset.mem_filter.mp hCf).2).1
      · exact Finset.Subset.refl T
    · intro k
      dsimp only [TSeq]
      split_ifs with hk0 hkK
      · rw [Finset.card_singleton]; exact Nat.one_le_two_pow
      · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        exact (hA.card_le k).trans (ProbabilityTheory.admissibleCard_le_two_pow_two_pow k)
      · have hk_ge : K ≤ k := Nat.le_of_not_lt hkK
        exact (nat_le_two_pow_two_pow T.card).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk_ge))
    · intro k t ht
      dsimp only [TSeq, approx]
      split_ifs with hk0 hkK
      · exact Finset.mem_singleton_self 0
      · refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · exact hA.cellOf_mem k (Finset.mem_coe.mpr ht)
        · exact ⟨t, Finset.mem_filter.mpr ⟨ht, hA.mem_cellOf_self k (Finset.mem_coe.mpr ht)⟩⟩
      · exact ht
    · refine ⟨K, fun k hk ↦ ?_⟩
      have hk0 : k ≠ 0 := by have : 1 ≤ K := le_max_left 1 T.card; omega
      have hkK : ¬ k < K := not_lt.mpr hk
      exact ⟨by simp [TSeq, hk0, hkK], fun t _ ↦ by simp [approx, hk0, hkK]⟩
    · intro t ht
      have hzero : ∀ k ∉ Finset.range K, (2 : ℝ) ^ ((k : ℝ) / 2) * ‖t - approx k t‖ = 0 := by
        intro k hk
        have hk_ge : K ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
        have hk0 : k ≠ 0 := by have : 1 ≤ K := le_max_left 1 T.card; omega
        have hkK : ¬ k < K := not_lt.mpr hk_ge
        simp [approx, hk0, hkK]
      rw [tsum_eq_sum hzero]
      have hK_pos : 1 ≤ K := le_max_left 1 T.card
      obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      rw [hM, Finset.sum_range_succ']
      have hk0_term : (2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2) * ‖t - approx 0 t‖ ≤
          Real.sqrt (2 * Real.pi) * setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) := by
        simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, approx, ↓reduceIte, sub_zero]
        have hd : ‖t‖ ≤ Metric.diam (T : Set (EuclideanSpace ℝ (Fin d))) := by
          simpa [dist_zero_right] using Metric.dist_le_diam_of_mem T.finite_toSet.isBounded
            (Finset.mem_coe.mpr ht) (Finset.mem_coe.mpr h0)
        exact hd.trans (diam_le_sqrt_two_pi_mul_setGaussianWidth T.finite_toSet.isBounded)
      have htail_le : ∑ m ∈ Finset.range M,
            (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * ‖t - approx (m + 1) t‖ ≤ B := by
        have hcost_t : ProbabilityTheory.ennrealCellCost dist A t ≤ ENNReal.ofReal B :=
          (le_iSup₂_of_le t (Finset.mem_coe.mpr ht) le_rfl).trans hcost_lt.le
        have hterm_enn : ∀ m ∈ Finset.range M,
            ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * ‖t - approx (m + 1) t‖) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) *
                ProbabilityTheory.quasiEDiam dist (ProbabilityTheory.cellOf A (m + 1) t) := by
          intro m hm
          have hm_lt : m + 1 < K := by rw [hM]; exact Nat.succ_lt_succ (Finset.mem_range.mp hm)
          rw [ENNReal.ofReal_mul (two_rpow_half_pos (m + 1)).le]
          refine mul_le_mul_right ?_ _
          dsimp only [approx]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hm_lt h), ← dist_eq_norm]
          have ht_cell : t ∈ ProbabilityTheory.cellOf A (m + 1) t :=
            hA.mem_cellOf_self (m + 1) (Finset.mem_coe.mpr ht)
          have hrep_cell : repCell (ProbabilityTheory.cellOf A (m + 1) t) ∈
              ProbabilityTheory.cellOf A (m + 1) t :=
            (hrep_mem _ ⟨t, Finset.mem_filter.mpr ⟨ht, ht_cell⟩⟩).2
          exact ProbabilityTheory.ofReal_le_quasiEDiam ht_cell hrep_cell
        have hsum_enn : ENNReal.ofReal (∑ m ∈ Finset.range M,
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * ‖t - approx (m + 1) t‖) ≤
            ENNReal.ofReal B := by
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦
            mul_nonneg (two_rpow_half_pos (m + 1)).le (norm_nonneg _)]
          refine (Finset.sum_le_sum hterm_enn).trans ?_
          have hsub_sum : ∑ m ∈ Finset.range M,
                ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) *
                  ProbabilityTheory.quasiEDiam dist (ProbabilityTheory.cellOf A (m + 1) t) ≤
              ∑ k ∈ Finset.range (M + 1),
                ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
                  ProbabilityTheory.quasiEDiam dist (ProbabilityTheory.cellOf A k t) := by
            rw [Finset.sum_range_succ']
            exact le_add_of_nonneg_right bot_le
          exact hsub_sum.trans ((sum_le_tsum (Finset.range (M + 1))).trans hcost_t)
        exact (ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp hsum_enn
      rw [admissibleApproxConst_def]
      dsimp only [B] at htail_le
      linarith

/-! ### Retained-Step Pruning -/

/-- Given approximations `approx : ℕ → ℝ^d → ℝ^d` stabilizing at horizon `K` and `t ∈ ℝ^d`, the
next retained index after `j` is the least `m ∈ (j, K]` with
`‖t - approx m t‖ ≤ (1 / 2) * ‖t - approx j t‖` whenever `approx j t ≠ t` and `j < K`, and `j`
once `approx j t = t` or `K ≤ j`. -/
def nextRetainedIndex {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℕ :=
  have := Classical.propDecidable
  if h : j < K ∧ approx j t ≠ t then
    let P : ℕ → Prop :=
      fun m ↦ j < m ∧ (m < K → ‖t - approx m t‖ ≤ (1 / 2 : ℝ) * ‖t - approx j t‖)
    have hex : ∃ m, P m := ⟨K, h.1, fun hlt ↦ absurd hlt (lt_irrefl K)⟩
    Nat.find hex
  else j

/-- Sequence `j_ℓ(t)` of retained chaining indices starting at `j_0(t) = 0`. -/
def retainedStep {d : ℕ} (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => nextRetainedIndex approx K t (retainedStep approx K t ℓ)

@[simp] theorem retainedStep_zero {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) : retainedStep approx K t 0 = 0 := by rfl

theorem retainedStep_succ {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) (ℓ : ℕ) :
    retainedStep approx K t (ℓ + 1) =
      nextRetainedIndex approx K t (retainedStep approx K t ℓ) := by rfl

private lemma nextRetainedIndex_props {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    (j < K ∧ approx j t ≠ t →
      j < nextRetainedIndex approx K t j ∧
      nextRetainedIndex approx K t j ≤ K ∧
      (nextRetainedIndex approx K t j < K →
        ‖t - approx (nextRetainedIndex approx K t j) t‖ ≤
          (1 / 2 : ℝ) * ‖t - approx j t‖) ∧
      ∀ m, j < m → m < nextRetainedIndex approx K t j →
        (1 / 2 : ℝ) * ‖t - approx j t‖ < ‖t - approx m t‖) ∧
    (¬(j < K ∧ approx j t ≠ t) → nextRetainedIndex approx K t j = j) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [nextRetainedIndex, h]⟩
  let P : ℕ → Prop :=
    fun m ↦ j < m ∧ (m < K → ‖t - approx m t‖ ≤ (1 / 2 : ℝ) * ‖t - approx j t‖)
  have hex : ∃ m, P m := ⟨K, h.1, fun hlt ↦ absurd hlt (lt_irrefl K)⟩
  have heq : nextRetainedIndex approx K t j = Nat.find hex := by
    simp [nextRetainedIndex, h, P]
  have hspec : P (Nat.find hex) := Nat.find_spec hex
  have hleK : Nat.find hex ≤ K := Nat.find_min' hex ⟨h.1, fun hlt ↦ absurd hlt (lt_irrefl K)⟩
  refine ⟨heq ▸ hspec.1, heq ▸ hleK, heq ▸ hspec.2, fun m hjm hm_lt ↦ ?_⟩
  rw [heq] at hm_lt
  have hnot : ¬P m := Nat.find_min hex hm_lt
  have hmK : m < K := lt_of_lt_of_le hm_lt hleK
  by_contra hle
  push Not at hle
  exact hnot ⟨hjm, fun _ ↦ hle⟩

theorem retainedStep_mono {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    Monotone (retainedStep approx K t) :=
  monotone_nat_of_le_succ fun ℓ ↦ by
    rw [retainedStep_succ]
    have hp := nextRetainedIndex_props approx K t (retainedStep approx K t ℓ)
    by_cases hc : retainedStep approx K t ℓ < K ∧ approx (retainedStep approx K t ℓ) t ≠ t
    · exact (hp.1 hc).1.le
    · exact (hp.2 hc).ge

theorem retainedStep_le_horizon {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) (ℓ : ℕ) :
    retainedStep approx K t ℓ ≤ K := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [retainedStep_succ]
    have hp := nextRetainedIndex_props approx K t (retainedStep approx K t ℓ)
    by_cases hc : retainedStep approx K t ℓ < K ∧ approx (retainedStep approx K t ℓ) t ≠ t
    · exact (hp.1 hc).2.1
    · rwa [hp.2 hc]

theorem approx_retainedStep_horizon_eq {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K : ℕ} {t : EuclideanSpace ℝ (Fin d)} (hK : approx K t = t) :
    approx (retainedStep approx K t K) t = t := by
  have hle : retainedStep approx K t K ≤ K := retainedStep_le_horizon approx K t K
  by_contra hne
  have hstrict : ∀ ℓ ≤ K, ℓ ≤ retainedStep approx K t ℓ := fun ℓ hℓ ↦ by
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      have hℓ_le : ℓ ≤ K := Nat.le_of_succ_le hℓ
      have ih' := ih hℓ_le
      have hnot_eq :
          ¬(retainedStep approx K t ℓ = K ∨ approx (retainedStep approx K t ℓ) t = t) := by
        rintro (heqK | heqt)
        · have h1 := retainedStep_mono approx K t hℓ_le
          have hidx : retainedStep approx K t K = K := by omega
          rw [hidx] at hne
          exact hne hK
        · have hstay : ∀ m ≥ ℓ, retainedStep approx K t m = retainedStep approx K t ℓ := by
            intro m hm
            induction hm with
            | refl => rfl
            | step _ ihm =>
              rw [retainedStep_succ, ihm, (nextRetainedIndex_props approx K t _).2]
              rintro ⟨_, hne'⟩
              exact hne' heqt
          rw [hstay K hℓ_le] at hne
          exact hne heqt
      push Not at hnot_eq
      have hltK : retainedStep approx K t ℓ < K :=
        lt_of_le_of_ne (retainedStep_le_horizon approx K t ℓ) hnot_eq.1
      have hstep := ((nextRetainedIndex_props approx K t _).1 ⟨hltK, hnot_eq.2⟩).1
      rw [retainedStep_succ]
      omega
  have hgeK : K ≤ retainedStep approx K t K := hstrict K le_rfl
  have heqK : retainedStep approx K t K = K := le_antisymm hle hgeK
  rw [heqK] at hne
  exact hne hK

theorem norm_sub_approx_retainedStep_le {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K : ℕ} {t : EuclideanSpace ℝ (Fin d)} (hK : approx K t = t) (ℓ : ℕ) :
    ‖t - approx (retainedStep approx K t ℓ) t‖ ≤
      (1 / 2 : ℝ) ^ ℓ * ‖t - approx 0 t‖ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [retainedStep_succ]
    set j := retainedStep approx K t ℓ
    have hp := nextRetainedIndex_props approx K t j
    by_cases hc : j < K ∧ approx j t ≠ t
    · obtain ⟨_, hleK, hlt_bound, _⟩ := hp.1 hc
      rcases lt_or_eq_of_le hleK with hlt | heq
      · calc ‖t - approx (nextRetainedIndex approx K t j) t‖
            ≤ (1 / 2 : ℝ) * ‖t - approx j t‖ := hlt_bound hlt
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ ℓ * ‖t - approx 0 t‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (ℓ + 1) * ‖t - approx 0 t‖ := by rw [pow_succ']; ring
      · rw [heq, hK, sub_self, norm_zero]
        positivity
    · have hj_le : j ≤ K := retainedStep_le_horizon approx K t ℓ
      have heqt : approx j t = t := by
        by_cases hjK : j < K
        · by_contra hne; exact hc ⟨hjK, hne⟩
        · have : j = K := le_antisymm hj_le (not_lt.mp hjK)
          rwa [this]
      rw [hp.2 hc, heqt, sub_self, norm_zero]
      positivity

theorem norm_approx_retainedStep_succ_sub_le {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K : ℕ} {t : EuclideanSpace ℝ (Fin d)} (hK : approx K t = t) (ℓ : ℕ) :
    ‖approx (retainedStep approx K t (ℓ + 1)) t - approx (retainedStep approx K t ℓ) t‖ ≤
      (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ * ‖t - approx 0 t‖ := by
  have h1 := norm_sub_approx_retainedStep_le approx hK ℓ
  have h2 := norm_sub_approx_retainedStep_le approx hK (ℓ + 1)
  have htri : ‖approx (retainedStep approx K t (ℓ + 1)) t -
        approx (retainedStep approx K t ℓ) t‖ ≤
      ‖t - approx (retainedStep approx K t ℓ) t‖ +
        ‖t - approx (retainedStep approx K t (ℓ + 1)) t‖ := by
    rw [show approx (retainedStep approx K t (ℓ + 1)) t -
        approx (retainedStep approx K t ℓ) t =
      (t - approx (retainedStep approx K t ℓ) t) -
        (t - approx (retainedStep approx K t (ℓ + 1)) t) by abel]
    exact norm_sub_le _ _
  rw [pow_succ'] at h2
  linarith

theorem norm_approx_retainedStep_succ_sub_le_three_mul_pred {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K : ℕ} {t : EuclideanSpace ℝ (Fin d)} (hK : approx K t = t) {ℓ : ℕ}
    (hstep : retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1)) :
    ‖approx (retainedStep approx K t (ℓ + 1)) t - approx (retainedStep approx K t ℓ) t‖ ≤
      3 * ‖t - approx (retainedStep approx K t (ℓ + 1) - 1) t‖ := by
  set j := retainedStep approx K t ℓ
  set k := retainedStep approx K t (ℓ + 1)
  have hk_eq : k = nextRetainedIndex approx K t j := rfl
  have hc : j < K ∧ approx j t ≠ t := by
    by_contra hnot
    have heq := (nextRetainedIndex_props approx K t j).2 hnot
    omega
  obtain ⟨hjk, hkK, hhalf, hmin⟩ := (nextRetainedIndex_props approx K t j).1 hc
  rw [← hk_eq] at hjk hkK hhalf hmin
  have hrk : ‖t - approx k t‖ ≤ (1 / 2 : ℝ) * ‖t - approx j t‖ := by
    rcases lt_or_eq_of_le hkK with hlt | heq
    · exact hhalf hlt
    · rw [heq, hK, sub_self, norm_zero]
      positivity
  have htri : ‖approx k t - approx j t‖ ≤ ‖t - approx j t‖ + ‖t - approx k t‖ := by
    rw [show approx k t - approx j t = (t - approx j t) - (t - approx k t) by abel]
    exact norm_sub_le _ _
  have hrj_le : ‖t - approx j t‖ ≤ 2 * ‖t - approx (k - 1) t‖ := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with heq1 | hgt1
    · have hkm1 : k - 1 = j := by omega
      rw [hkm1]
      linarith [norm_nonneg (t - approx j t)]
    · have hj_lt : j < k - 1 := by omega
      have hkm1_lt : k - 1 < k := by omega
      have hgt := hmin (k - 1) hj_lt hkm1_lt
      linarith
  linarith

/-- Preceding retained index `j_ℓ(t)` when `k = j_{ℓ+1}(t) > j_ℓ(t)` is a retained level, and `k`
otherwise. -/
def retainedPrev {d : ℕ} (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℕ :=
  have := Classical.propDecidable
  if hk : ∃ ℓ < K, retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1) ∧
      retainedStep approx K t (ℓ + 1) = k then
    retainedStep approx K t (Classical.choose hk)
  else k

/-- Retained difference vector `Δ_k(t) = approx k t - approx (retainedPrev approx K t k) t` (equal
to `approx (j_{ℓ+1}(t)) t - approx (j_ℓ(t)) t` at retained levels `k = j_{ℓ+1}(t) > j_ℓ(t)` and `0`
at all unretained levels). -/
def retainedDiff {d : ℕ} (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  approx k t - approx (retainedPrev approx K t k) t

theorem retainedDiff_def {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    retainedDiff approx K t k = approx k t - approx (retainedPrev approx K t k) t := by rfl

private lemma retainedStep_injective_on_active {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) {ℓ₁ ℓ₂ : ℕ}
    (h1 : retainedStep approx K t ℓ₁ < retainedStep approx K t (ℓ₁ + 1))
    (h2 : retainedStep approx K t ℓ₂ < retainedStep approx K t (ℓ₂ + 1))
    (heq : retainedStep approx K t (ℓ₁ + 1) = retainedStep approx K t (ℓ₂ + 1)) :
    ℓ₁ = ℓ₂ := by
  rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · have hm : retainedStep approx K t (ℓ₁ + 1) ≤ retainedStep approx K t ℓ₂ :=
      retainedStep_mono approx K t hlt
    omega
  · rfl
  · have hm : retainedStep approx K t (ℓ₂ + 1) ≤ retainedStep approx K t ℓ₁ :=
      retainedStep_mono approx K t hgt
    omega

theorem retainedPrev_eq_of_active {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) {ℓ : ℕ} (hℓ : ℓ < K)
    (hact : retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1)) :
    retainedPrev approx K t (retainedStep approx K t (ℓ + 1)) = retainedStep approx K t ℓ := by
  classical
  have hex : ∃ m < K, retainedStep approx K t m < retainedStep approx K t (m + 1) ∧
      retainedStep approx K t (m + 1) = retainedStep approx K t (ℓ + 1) :=
    ⟨ℓ, hℓ, hact, rfl⟩
  have hchoose := Classical.choose_spec hex
  have hm_eq : Classical.choose hex = ℓ :=
    retainedStep_injective_on_active approx K t hchoose.2.1 hact hchoose.2.2
  simp only [retainedPrev, dite_eq_left hex, hm_eq]

theorem retainedPrev_lt_or_eq {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    retainedPrev approx K t k < k ∨ retainedPrev approx K t k = k := by
  classical
  by_cases hk : ∃ ℓ < K, retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1) ∧
      retainedStep approx K t (ℓ + 1) = k
  · obtain ⟨_, hlt, heq⟩ := Classical.choose_spec hk
    left
    simp only [retainedPrev, dite_eq_left hk]
    omega
  · right
    simp [retainedPrev, hk]

@[simp] theorem retainedDiff_zero {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    retainedDiff approx K t 0 = 0 := by
  rcases retainedPrev_lt_or_eq approx K t 0 with hlt | heq
  · omega
  · simp [retainedDiff_def, heq]

theorem retainedDiff_of_gt_horizon {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (t : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : K < k) :
    retainedDiff approx K t k = 0 := by
  classical
  have hnot : ¬∃ ℓ < K, retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1) ∧
      retainedStep approx K t (ℓ + 1) = k := by
    rintro ⟨ℓ, _, _, rfl⟩
    have hle := retainedStep_le_horizon approx K t (ℓ + 1)
    omega
  simp [retainedDiff_def, retainedPrev, hnot]

/-- General finite telescoping of any map `f` into an additive commutative group along the retained
chaining levels `1 ≤ k ≤ K`. -/
theorem retainedDiff_map_sum_eq {d : ℕ} {G : Type*} [AddCommGroup G]
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K : ℕ} {t : EuclideanSpace ℝ (Fin d)} (h0 : approx 0 t = 0) (hK : approx K t = t)
    (f : EuclideanSpace ℝ (Fin d) → G) :
    f t - f 0 =
      ∑ k ∈ Finset.Icc 1 K, (f (approx k t) - f (approx (retainedPrev approx K t k) t)) := by
  classical
  let active : Finset ℕ := (Finset.range K).filter fun ℓ ↦
    retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1)
  let φ : ℕ → ℕ := fun ℓ ↦ retainedStep approx K t (ℓ + 1)
  have hφ_mem : ∀ ℓ ∈ active, φ ℓ ∈ Finset.Icc 1 K := fun ℓ hℓ ↦ by
    have hact := (Finset.mem_filter.mp hℓ).2
    have hle := retainedStep_le_horizon approx K t (ℓ + 1)
    exact Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, hle⟩
  have hφ_inj : Set.InjOn φ active := fun ℓ₁ h1 ℓ₂ h2 heq ↦
    retainedStep_injective_on_active approx K t
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 heq
  have hzero_off : ∀ k ∈ Finset.Icc 1 K, k ∉ active.image φ →
      f (approx k t) - f (approx (retainedPrev approx K t k) t) = 0 := by
    intro k _ hnot
    have hno_ex : ¬∃ ℓ < K, retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1) ∧
        retainedStep approx K t (ℓ + 1) = k := by
      rintro ⟨ℓ, hℓK, hact, rfl⟩
      exact hnot (Finset.mem_image.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓK, hact⟩,
        rfl⟩)
    have hprev : retainedPrev approx K t k = k := by simp [retainedPrev, hno_ex]
    rw [hprev, sub_self]
  have hsum_img : ∑ k ∈ Finset.Icc 1 K,
        (f (approx k t) - f (approx (retainedPrev approx K t k) t)) =
      ∑ ℓ ∈ active,
        (f (approx (retainedStep approx K t (ℓ + 1)) t) -
          f (approx (retainedStep approx K t ℓ) t)) := by
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hφ_mem) hzero_off,
      Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    obtain ⟨hℓr, hact⟩ := Finset.mem_filter.mp hℓ
    rw [retainedPrev_eq_of_active approx K t (Finset.mem_range.mp hℓr) hact]
  have hsum_full : ∑ ℓ ∈ active,
        (f (approx (retainedStep approx K t (ℓ + 1)) t) -
          f (approx (retainedStep approx K t ℓ) t)) =
      ∑ ℓ ∈ Finset.range K,
        (f (approx (retainedStep approx K t (ℓ + 1)) t) -
          f (approx (retainedStep approx K t ℓ) t)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ℓ hℓr hnot ↦ ?_
    have hle : retainedStep approx K t ℓ ≤ retainedStep approx K t (ℓ + 1) :=
      retainedStep_mono approx K t (Nat.le_succ ℓ)
    have hge : retainedStep approx K t (ℓ + 1) ≤ retainedStep approx K t ℓ := by
      by_contra hlt
      push Not at hlt
      exact hnot (Finset.mem_filter.mpr ⟨hℓr, hlt⟩)
    rw [le_antisymm hge hle, sub_self]
  have htele : ∑ ℓ ∈ Finset.range K,
        (f (approx (retainedStep approx K t (ℓ + 1)) t) -
          f (approx (retainedStep approx K t ℓ) t)) =
      f (approx (retainedStep approx K t K) t) - f (approx (retainedStep approx K t 0) t) :=
    Finset.sum_range_sub (fun ℓ ↦ f (approx (retainedStep approx K t ℓ) t)) K
  rw [hsum_img, hsum_full, htele, approx_retainedStep_horizon_eq approx hK,
    retainedStep_zero, h0]

/-- Exact finite telescoping `t = ∑_{1 ≤ k ≤ K} Δ_k(t)` of the retained differences. -/
theorem retainedDiff_sum_eq {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K : ℕ} {t : EuclideanSpace ℝ (Fin d)} (h0 : approx 0 t = 0) (hK : approx K t = t) :
    ∑ k ∈ Finset.Icc 1 K, retainedDiff approx K t k = t := by
  have h := retainedDiff_map_sum_eq approx h0 hK id
  simpa [retainedDiff_def] using h.symm

/-- **Unweighted retained-step length budget (`\eqref{eq:length-budget}`).**
If `approx 0 t = 0` and `approx K t = t`, then `∑' k, ‖Δ_k(t)‖₂ ≤ 3 * ‖t‖₂`. -/
theorem tsum_norm_retainedDiff_le {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K : ℕ} {t : EuclideanSpace ℝ (Fin d)} (h0 : approx 0 t = 0) (hK : approx K t = t) :
    ∑' k : ℕ, ‖retainedDiff approx K t k‖ ≤ 3 * ‖t‖ := by
  classical
  have hzero_out : ∀ k ∉ Finset.Icc 1 K, ‖retainedDiff approx K t k‖ = 0 := by
    intro k hk
    rw [Finset.mem_Icc, not_and_or] at hk
    rcases hk with hk0 | hkK
    · have : k = 0 := by omega
      subst this; simp
    · rw [retainedDiff_of_gt_horizon approx K t (not_le.mp hkK), norm_zero]
  rw [tsum_eq_sum hzero_out]
  let active : Finset ℕ := (Finset.range K).filter fun ℓ ↦
    retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1)
  let φ : ℕ → ℕ := fun ℓ ↦ retainedStep approx K t (ℓ + 1)
  have hφ_mem : ∀ ℓ ∈ active, φ ℓ ∈ Finset.Icc 1 K := fun ℓ hℓ ↦ by
    have hact := (Finset.mem_filter.mp hℓ).2
    exact Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, retainedStep_le_horizon approx K t (ℓ + 1)⟩
  have hφ_inj : Set.InjOn φ active := fun ℓ₁ h1 ℓ₂ h2 heq ↦
    retainedStep_injective_on_active approx K t
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 heq
  have hzero_off : ∀ k ∈ Finset.Icc 1 K, k ∉ active.image φ →
      ‖retainedDiff approx K t k‖ = 0 := by
    intro k _ hnot
    have hno_ex : ¬∃ ℓ < K, retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1) ∧
        retainedStep approx K t (ℓ + 1) = k := by
      rintro ⟨ℓ, hℓK, hact, rfl⟩
      exact hnot (Finset.mem_image.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓK, hact⟩,
        rfl⟩)
    simp [retainedDiff_def, retainedPrev, hno_ex]
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hφ_mem) hzero_off,
    Finset.sum_image hφ_inj]
  have hle_sum : ∑ ℓ ∈ active, ‖retainedDiff approx K t (φ ℓ)‖ ≤
      ∑ ℓ ∈ Finset.range K, (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ * ‖t‖ := by
    refine (Finset.sum_le_sum fun ℓ hℓ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
    obtain ⟨hℓr, hact⟩ := Finset.mem_filter.mp hℓ
    dsimp only [φ]
    rw [retainedDiff_def, retainedPrev_eq_of_active approx K t (Finset.mem_range.mp hℓr) hact]
    simpa [h0] using norm_approx_retainedStep_succ_sub_le approx hK ℓ
  have hgeom : ∑ ℓ ∈ Finset.range K, (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ * ‖t‖ ≤ 3 * ‖t‖ := by
    have h1 : ∑ ℓ ∈ Finset.range K, (1 / 2 : ℝ) ^ ℓ ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      linarith
    calc ∑ ℓ ∈ Finset.range K, (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ * ‖t‖
        = (3 / 2 : ℝ) * ‖t‖ * ∑ ℓ ∈ Finset.range K, (1 / 2 : ℝ) ^ ℓ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (3 / 2 : ℝ) * ‖t‖ * 2 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (norm_nonneg t))
      _ = 3 * ‖t‖ := by ring
  exact hle_sum.trans hgeom

/-- Unweighted retained-step length budget in terms of `Metric.diam` and `euclideanRadius` when
`0 ∈ T` and `t ∈ T`. -/
theorem tsum_norm_retainedDiff_le_diam_and_radius {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded T)
    (h0T : (0 : EuclideanSpace ℝ (Fin d)) ∈ T) {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ T)
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K : ℕ} (h0 : approx 0 t = 0) (hK : approx K t = t) :
    ∑' k : ℕ, ‖retainedDiff approx K t k‖ ≤ 3 * Metric.diam T ∧
      ∑' k : ℕ, ‖retainedDiff approx K t k‖ ≤ 3 * euclideanRadius T := by
  have h1 := tsum_norm_retainedDiff_le approx h0 hK
  have hd : ‖t‖ ≤ Metric.diam T := by
    simpa [dist_zero_right] using Metric.dist_le_diam_of_mem hbdd ht h0T
  have hr : ‖t‖ ≤ euclideanRadius T := norm_le_euclideanRadius hbdd ht
  exact ⟨h1.trans (by linarith), h1.trans (by linarith)⟩

/-- **Weighted retained-step length budget.**
If `∀ k ≥ K, approx k t = t`, then
`∑' k, 2^(k / 2) * ‖Δ_k(t)‖₂ ≤ 3 * √2 * ∑' k, 2^(k / 2) * ‖t - approx k t‖₂`. -/
theorem tsum_two_rpow_mul_norm_retainedDiff_le {d : ℕ}
    (approx : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K : ℕ} {t : EuclideanSpace ℝ (Fin d)}
    (hK : ∀ k ≥ K, approx k t = t) :
    ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖ ≤
      3 * Real.sqrt 2 * ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / 2) * ‖t - approx k t‖ := by
  classical
  have hzero_lhs : ∀ k ∉ Finset.Icc 1 K,
      (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖ = 0 := by
    intro k hk
    rw [Finset.mem_Icc, not_and_or] at hk
    rcases hk with hk0 | hkK
    · have : k = 0 := by omega
      subst this; simp
    · rw [retainedDiff_of_gt_horizon approx K t (not_le.mp hkK), norm_zero, mul_zero]
  have hzero_rhs : ∀ k ∉ Finset.range K,
      (2 : ℝ) ^ ((k : ℝ) / 2) * ‖t - approx k t‖ = 0 := by
    intro k hk
    rw [hK k (not_lt.mp (Finset.mem_range.not.mp hk)), sub_self, norm_zero, mul_zero]
  rw [tsum_eq_sum hzero_lhs, tsum_eq_sum hzero_rhs]
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖ ≤
        3 * Real.sqrt 2 * ((2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) * ‖t - approx (k - 1) t‖) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hact : ∃ ℓ < K, retainedStep approx K t ℓ < retainedStep approx K t (ℓ + 1) ∧
        retainedStep approx K t (ℓ + 1) = k
    · obtain ⟨hℓK, hlt, heqk⟩ := Classical.choose_spec hact
      set ℓ := Classical.choose hact
      have hprev : retainedPrev approx K t k = retainedStep approx K t ℓ := by
        rw [← heqk]
        exact retainedPrev_eq_of_active approx K t hℓK hlt
      have hbd := norm_approx_retainedStep_succ_sub_le_three_mul_pred approx (hK K le_rfl) hlt
      rw [heqk] at hbd
      have hdiff_le : ‖retainedDiff approx K t k‖ ≤ 3 * ‖t - approx (k - 1) t‖ := by
        rwa [retainedDiff_def, hprev]
      have hk_pow : (2 : ℝ) ^ ((k : ℝ) / 2) =
          Real.sqrt 2 * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
        have hk_succ : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
        conv_lhs => rw [hk_succ]
        exact two_rpow_half_succ (k - 1)
      calc (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖
          ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (3 * ‖t - approx (k - 1) t‖) :=
            mul_le_mul_of_nonneg_left hdiff_le (two_rpow_half_pos k).le
        _ = 3 * Real.sqrt 2 * ((2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) * ‖t - approx (k - 1) t‖) := by
            rw [hk_pow]; ring
    · have hprev : retainedPrev approx K t k = k := by simp [retainedPrev, hact]
      rw [retainedDiff_def, hprev, sub_self, norm_zero, mul_zero]
      positivity
  calc ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖
      ≤ ∑ k ∈ Finset.Icc 1 K,
          3 * Real.sqrt 2 * ((2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) * ‖t - approx (k - 1) t‖) :=
        Finset.sum_le_sum hterm
    _ = 3 * Real.sqrt 2 *
          ∑ m ∈ Finset.range K, (2 : ℝ) ^ ((m : ℝ) / 2) * ‖t - approx m t‖ := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr
            ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, by simp⟩)
          (fun _ _ ↦ rfl)

/-! ### 2. Matrix Seminorm Concentration and Multi-Scale Edge Event (Appendix A) -/

/-- Random Euclidean seminorm `N_z(v) = sup_{A ∈ 𝒜} |⟪z, A v⟫|` associated to a matrix family
`𝒜 ⊆ ℝ^{m × d}` and vector `z ∈ ℝ^m`. -/
def matrixSeminorm {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ))
    (z : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪z, A.toEuclideanLin v⟫|) '' 𝒜)

theorem matrixSeminorm_def {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ))
    (z : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) :
    matrixSeminorm 𝒜 z v =
      sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪z, A.toEuclideanLin v⟫|) '' 𝒜) := by rfl

@[simp] theorem matrixSeminorm_empty {m d : ℕ} (z : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin d)) :
    matrixSeminorm (∅ : Set (Matrix (Fin m) (Fin d) ℝ)) z v = 0 := by
  simp [matrixSeminorm_def]

@[simp] theorem matrixSeminorm_zero_right {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ))
    (z : EuclideanSpace ℝ (Fin m)) :
    matrixSeminorm 𝒜 z 0 = 0 := by
  rw [matrixSeminorm_def]
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · simp
  · simp [Set.Nonempty.image_const h𝒜]

theorem matrixSeminorm_nonneg {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ))
    (z : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ matrixSeminorm 𝒜 z v :=
  sSup_image_nonneg' 𝒜 fun _ ↦ abs_nonneg _

theorem matrixSeminorm_add_le {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) (z : EuclideanSpace ℝ (Fin m))
    (u v : EuclideanSpace ℝ (Fin d)) :
    matrixSeminorm 𝒜 z (u + v) ≤ matrixSeminorm 𝒜 z u + matrixSeminorm 𝒜 z v := by
  rw [matrixSeminorm_def]
  refine sSup_image_le_of_nonneg'
    (add_nonneg (matrixSeminorm_nonneg 𝒜 z u) (matrixSeminorm_nonneg 𝒜 z v)) fun A hA ↦ ?_
  have hsplit : ⟪z, A.toEuclideanLin (u + v)⟫ =
      ⟪z, A.toEuclideanLin u⟫ + ⟪z, A.toEuclideanLin v⟫ := by
    rw [map_add, inner_add_right]
  have h1 : |⟪z, A.toEuclideanLin u⟫| ≤ matrixSeminorm 𝒜 z u :=
    le_csSup (bddAbove_abs_inner_toEuclideanLin_image hbdd u z) ⟨A, hA, rfl⟩
  have h2 : |⟪z, A.toEuclideanLin v⟫| ≤ matrixSeminorm 𝒜 z v :=
    le_csSup (bddAbove_abs_inner_toEuclideanLin_image hbdd v z) ⟨A, hA, rfl⟩
  exact (hsplit ▸ abs_add_le _ _).trans (add_le_add h1 h2)

theorem matrixSeminorm_sum_le {m d : ℕ} {ι : Type*} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) (z : EuclideanSpace ℝ (Fin m)) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    matrixSeminorm 𝒜 z (∑ i ∈ s, f i) ≤ ∑ i ∈ s, matrixSeminorm 𝒜 z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrixSeminorm_add_le hbdd z (f a) _).trans (add_le_add_right ih _)

private lemma lipschitzWith_matrixSeminorm {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) (v : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (ProbabilityTheory.matrixOpRadius 𝒜 * ‖v‖).toNNReal
      (fun z ↦ matrixSeminorm 𝒜 z v) := by
  have hK_nn : 0 ≤ ProbabilityTheory.matrixOpRadius 𝒜 * ‖v‖ :=
    mul_nonneg (ProbabilityTheory.matrixOpRadius_nonneg 𝒜) (norm_nonneg v)
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp
  · refine lipschitzWith_sSup_of_forall h𝒜 (bddAbove_abs_inner_toEuclideanLin_image hbdd v)
      fun A hA ↦ LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.coe_toNNReal _ hK_nn, Real.dist_eq, dist_eq_norm]
    refine ((abs_abs_sub_abs_le _ _).trans_eq (by rw [← inner_sub_left])).trans ?_
    calc |⟪z₁ - z₂, A.toEuclideanLin v⟫|
        ≤ ‖z₁ - z₂‖ * (‖A‖ * ‖v‖) := (abs_real_inner_le_norm _ _).trans <|
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm A v) (norm_nonneg _)
      _ = ‖A‖ * ‖v‖ * ‖z₁ - z₂‖ := by ring
      _ ≤ ProbabilityTheory.matrixOpRadius 𝒜 * ‖v‖ * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
              (norm_nonneg v))
            (norm_nonneg _)

private lemma one_sided_gaussian_lipschitz_tail {m : ℕ} {F : EuclideanSpace ℝ (Fin m) → ℝ}
    {M L s : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hlip : LipschitzWith L.toNNReal F)
    (hmean : ∫ z, F z ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ M)
    (hzero : L = 0 → ∀ z, F z ≤ M) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).real {z | M + s * L < F z} ≤
      Real.exp (-s ^ 2 / 2) := by
  rcases eq_or_lt_of_le hL with hL0 | hL_pos
  · have hL0' : L = 0 := hL0.symm
    have hempty : {z | M + s * L < F z} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, hL0', mul_zero, add_zero]
      exact hzero hL0' z
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · have hsub : {z | M + s * L < F z} ⊆
        {z | s * L ≤ F z - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ (Fin m))} := by
      intro z hz
      rw [mem_ofPred_eq] at hz ⊢
      linarith
    have hconc := ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
      hlip (mul_nonneg hs hL_pos.le)
    rw [Real.coe_toNNReal L hL_pos.le] at hconc
    refine (measureReal_mono hsub).trans (hconc.trans_eq ?_)
    congr 1
    field_simp [hL_pos.ne']

/-- **One-sided Gaussian concentration for the matrix seminorm `N_z(v)`.**
For any bounded matrix family `𝒜 ⊆ ℝ^{m × d}`, vector `v ∈ ℝ^d`, and `s ≥ 0`,
`ℙ(N_z(v) > B(𝒜) ‖v‖₂ + s D(𝒜) ‖v‖₂) ≤ exp (-s² / 2)`. -/
theorem measureReal_matrixSeminorm_gt_le {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) (v : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).real
        {z | fixedInputWidth 𝒜 * ‖v‖ + s * ProbabilityTheory.matrixOpRadius 𝒜 * ‖v‖ <
          matrixSeminorm 𝒜 z v} ≤
      Real.exp (-s ^ 2 / 2) := by
  have hrew : fixedInputWidth 𝒜 * ‖v‖ + s * ProbabilityTheory.matrixOpRadius 𝒜 * ‖v‖ =
      fixedInputWidth 𝒜 * ‖v‖ + s * (ProbabilityTheory.matrixOpRadius 𝒜 * ‖v‖) := by ring
  rw [hrew]
  refine one_sided_gaussian_lipschitz_tail
    (mul_nonneg (ProbabilityTheory.matrixOpRadius_nonneg 𝒜) (norm_nonneg v)) hs
    (lipschitzWith_matrixSeminorm hbdd v)
    (integral_sSup_abs_inner_toEuclideanLin_le_fixedInputWidth_mul_norm hbdd v) ?_
  intro hDv0 z
  have hNv0 : matrixSeminorm 𝒜 z v ≤ 0 := by
    rw [matrixSeminorm_def]
    refine sSup_image_le_of_nonneg' le_rfl fun A hA ↦ ?_
    have hAv : ‖A.toEuclideanLin v‖ ≤ 0 := by
      calc ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := norm_toEuclideanLin_le_opNorm A v
        _ ≤ ProbabilityTheory.matrixOpRadius 𝒜 * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
              (norm_nonneg v)
        _ = 0 := hDv0
    have h0vec : A.toEuclideanLin v = 0 := norm_le_zero_iff.mp hAv
    simp [h0vec]
  exact hNv0.trans (mul_nonneg (fixedInputWidth_nonneg 𝒜) (norm_nonneg v))

/-- Multi-scale difference set `𝓔_k = ⋃_{0 ≤ j < k} (TSeq k - TSeq j)` at level `k`. -/
def edgeSet {d : ℕ} (TSeq : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  have := Classical.decEq (EuclideanSpace ℝ (Fin d))
  (Finset.range k).biUnion fun j ↦
    (TSeq k ×ˢ TSeq j).image fun p ↦ p.1 - p.2

theorem edgeSet_def {d : ℕ} (TSeq : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    edgeSet TSeq k =
      have := Classical.decEq (EuclideanSpace ℝ (Fin d))
      (Finset.range k).biUnion fun j ↦
        (TSeq k ×ˢ TSeq j).image fun p ↦ p.1 - p.2 := by rfl

theorem mem_edgeSet_of_lt {d : ℕ}
    (TSeq : ℕ → Finset (EuclideanSpace ℝ (Fin d))) {j k : ℕ} (hjk : j < k)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ TSeq k) (hy : y ∈ TSeq j) :
    x - y ∈ edgeSet TSeq k := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin d)) := Classical.decEq _
  have heq : edgeSet TSeq k = (Finset.range k).biUnion fun i ↦
      (TSeq k ×ˢ TSeq i).image fun p ↦ p.1 - p.2 := by
    rw [edgeSet_def]
  rw [heq]
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjk,
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩

theorem card_edgeSet_le {d : ℕ} {TSeq : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    (hcard : ∀ k, (TSeq k).card ≤ 2 ^ (2 ^ k)) (k : ℕ) :
    ((edgeSet TSeq k).card : ℝ) ≤ Real.exp (3 * Real.log 2 * (2 : ℝ) ^ k) := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin d)) := Classical.decEq _
  have heq : edgeSet TSeq k = (Finset.range k).biUnion fun j ↦
      (TSeq k ×ˢ TSeq j).image fun p ↦ p.1 - p.2 := by
    rw [edgeSet_def]
  have hnat : (edgeSet TSeq k).card ≤ k * 2 ^ (2 * 2 ^ k) := by
    have h1 : (edgeSet TSeq k).card ≤
        ∑ j ∈ Finset.range k, ((TSeq k ×ˢ TSeq j).image fun p ↦ p.1 - p.2).card := by
      rw [heq]
      exact Finset.card_biUnion_le
    refine h1.trans ?_
    calc ∑ j ∈ Finset.range k, ((TSeq k ×ˢ TSeq j).image fun p ↦ p.1 - p.2).card
        ≤ ∑ j ∈ Finset.range k, 2 ^ (2 * 2 ^ k) := Finset.sum_le_sum fun j hj ↦ by
          have hj_le : j ≤ k := (Finset.mem_range.mp hj).le
          have hprod : (TSeq k ×ˢ TSeq j).card ≤ 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
            rw [Finset.card_product]
            exact Nat.mul_le_mul (hcard k)
              ((hcard j).trans (Nat.pow_le_pow_right (by norm_num)
                (Nat.pow_le_pow_right (by norm_num) hj_le)))
          exact Finset.card_image_le.trans (hprod.trans_eq (by rw [← pow_add, two_mul]))
      _ = k * 2 ^ (2 * 2 ^ k) := by simp
  have hk_pow : k ≤ 2 ^ (2 ^ k) := by
    have h1 : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
    have h2 : 2 ^ k ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) h1
    exact h1.trans h2
  have h3 : k * 2 ^ (2 * 2 ^ k) ≤ 2 ^ (3 * 2 ^ k) := by
    calc k * 2 ^ (2 * 2 ^ k) ≤ 2 ^ (2 ^ k) * 2 ^ (2 * 2 ^ k) := Nat.mul_le_mul_right _ hk_pow
      _ = 2 ^ (3 * 2 ^ k) := by rw [← pow_add]; congr 1; omega
  have hcast : ((edgeSet TSeq k).card : ℝ) ≤ (2 : ℝ) ^ (3 * 2 ^ k) := by
    exact_mod_cast hnat.trans h3
  refine hcast.trans_eq ?_
  rw [show (2 : ℝ) ^ (3 * 2 ^ k) = Real.exp ((3 * 2 ^ k : ℕ) * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]]
  congr 1
  push_cast
  ring

private lemma measureReal_iUnion_nat_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} {f : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf_nn : ∀ n, 0 ≤ f n) (hle : ∀ n, μ.real (E n) ≤ f n) (htsum : ∑' n, f n ≤ b)
    (hsum : Summable f) :
    μ.real (⋃ n, E n) ≤ b := by
  have henn : μ (⋃ n, E n) ≤ ENNReal.ofReal b := by
    calc μ (⋃ n, E n) ≤ ∑' n, μ (E n) := measure_iUnion_le E
      _ ≤ ∑' n, ENNReal.ofReal (f n) := tsum_le_tsum fun n ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal (∑' n, f n) := (ENNReal.ofReal_tsum_of_nonneg hf_nn hsum).symm
      _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal htsum
  exact ENNReal.toReal_le_of_le_ofReal hb henn

/-- **Simultaneous multi-scale edge concentration.**
If `|TSeq k| ≤ 2^(2^k)` for all `k`, then for every bounded matrix family `𝒜` and `u ≥ 0`, with
Gaussian probability at least `1 - exp (-u² / 2)`, simultaneously for every `k ≥ 1` and every
`v ∈ edgeSet TSeq k`,
`N_z(v) ≤ (B(𝒜) + 3 D(𝒜) 2^(k / 2) + u D(𝒜)) ‖v‖₂`. -/
theorem measureReal_exists_edgeSet_matrixSeminorm_gt_le {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hbdd : Bornology.IsBounded 𝒜)
    {TSeq : ℕ → Finset (EuclideanSpace ℝ (Fin d))} (hcard : ∀ k, (TSeq k).card ≤ 2 ^ (2 ^ k))
    {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).real
        {z | ∃ k ≥ 1, ∃ v ∈ edgeSet TSeq k,
          (fixedInputWidth 𝒜 +
              3 * ProbabilityTheory.matrixOpRadius 𝒜 * (2 : ℝ) ^ ((k : ℝ) / 2) +
              u * ProbabilityTheory.matrixOpRadius 𝒜) * ‖v‖ <
            matrixSeminorm 𝒜 z v} ≤
      Real.exp (-u ^ 2 / 2) := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin m))
  set B := fixedInputWidth 𝒜
  set D := ProbabilityTheory.matrixOpRadius 𝒜
  let E_level : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun n ↦
    ⋃ v ∈ edgeSet TSeq (n + 1),
      {z | (B + 3 * D * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + u * D) * ‖v‖ <
        matrixSeminorm 𝒜 z v}
  have hsub : {z | ∃ k ≥ 1, ∃ v ∈ edgeSet TSeq k,
        (B + 3 * D * (2 : ℝ) ^ ((k : ℝ) / 2) + u * D) * ‖v‖ < matrixSeminorm 𝒜 z v} ⊆
      ⋃ n : ℕ, E_level n := by
    intro z ⟨k, hk1, v, hv, hgt⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨v, hv, hgt⟩⟩
  have hlevel_le : ∀ n : ℕ, μ.real (E_level n) ≤
      1 * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ (n + 1)) *
        Real.exp (-(3 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + u) ^ 2 / 2) := fun n ↦ by
    set s : ℝ := 3 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + u
    have hs : 0 ≤ s := add_nonneg (mul_nonneg (by norm_num) (two_rpow_half_pos _).le) hu
    have hbi : E_level n = ⋃ v ∈ edgeSet TSeq (n + 1),
        {z | B * ‖v‖ + s * D * ‖v‖ < matrixSeminorm 𝒜 z v} := by
      ext z; simp only [E_level, mem_iUnion, mem_ofPred_eq, s]; ring_nf
    rw [hbi]
    calc μ.real (⋃ v ∈ edgeSet TSeq (n + 1),
            {z | B * ‖v‖ + s * D * ‖v‖ < matrixSeminorm 𝒜 z v})
        ≤ ∑ v ∈ edgeSet TSeq (n + 1),
            μ.real {z | B * ‖v‖ + s * D * ‖v‖ < matrixSeminorm 𝒜 z v} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ edgeSet TSeq (n + 1), Real.exp (-s ^ 2 / 2) :=
          Finset.sum_le_sum fun v _ ↦ measureReal_matrixSeminorm_gt_le hbdd v hs
      _ = ((edgeSet TSeq (n + 1)).card : ℝ) * Real.exp (-s ^ 2 / 2) := by simp
      _ ≤ 1 * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ (n + 1)) * Real.exp (-s ^ 2 / 2) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (card_edgeSet_le hcard (n + 1)) (Real.exp_nonneg _)
  obtain ⟨hdom, htsum⟩ := summable_and_tsum_multiscale_edge_tail_le 1 le_rfl hu
  refine (measureReal_mono hsub).trans ?_
  exact measureReal_iUnion_nat_le (Real.exp_nonneg _) (fun _ ↦ by positivity) hlevel_le
    (htsum.trans_eq (one_mul _)) hdom


end Papers.arxiv_2609_23147
