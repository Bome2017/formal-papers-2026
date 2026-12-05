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

public import Papers.arxiv_2609_23147.AdmissibleChaining

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Maurer's Gaussian Chain Rule and the Linear Gaussian Chain Rule

Formalizes Maurer's Gaussian chain rule and the linear Gaussian chain rule in Lean with standard
axioms for Witold Bednorz, Rafal Martynek, and Rafal Meller,
*A Gaussian Chain-Rule Proof of the Banach-Space Hanson-Wright Bound* (`arXiv:2609.23147`,
Section 2).

## Main declarations

- `Papers.arxiv_2609_23147.familyLipOn`, `Papers.arxiv_2609_23147.incrementComplexity`,
  `Papers.arxiv_2609_23147.maurerChainConst`,
  `Papers.arxiv_2609_23147.maurer_gaussian_chain_rule`: Maurer's Gaussian chain rule on finite
  nonempty map families.
- `Papers.arxiv_2609_23147.signedLinearFamily`,
  `Papers.arxiv_2609_23147.familyLipOn_signedLinear_le`,
  `Papers.arxiv_2609_23147.incrementComplexity_signedLinear_le`: signed-linear complexity
  estimates `Lip(𝓕) ≤ D` and `𝓡(𝓕, T) ≤ B`.
- `Papers.arxiv_2609_23147.chainRuleConst`,
  `Papers.arxiv_2609_23147.linear_gaussian_chain_rule_sSup`,
  `Papers.arxiv_2609_23147.linear_gaussian_chain_rule`,
  `Papers.arxiv_2609_23147.exists_linear_gaussian_chain_rule`: linear Gaussian chain rule for
  finite matrix families and symmetric finite subsets containing `0`.

## Source correspondence

- `arXiv:2609.23147`, Section 2 (`\label{lem:chain}`, `\eqref{eq:linear-chain}`,
  `\eqref{eq:maurer}`): `familyLipOn`, `incrementComplexity`, `maurer_gaussian_chain_rule`,
  `signedLinearFamily`, `familyLipOn_signedLinear_le`, `incrementComplexity_signedLinear_le`,
  `linear_gaussian_chain_rule_sSup`, `linear_gaussian_chain_rule`,
  `exists_linear_gaussian_chain_rule`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal ENNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2609_23147

private lemma integrable_inner_stdGaussian {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun g ↦ ⟪g, x⟫) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  ((TauCeti.Probability.memLp_inner_stdGaussian x 1 (by simp)).integrable le_rfl).congr
    (ae_of_all _ fun g ↦ by dsimp only; exact real_inner_comm g x)

private lemma integrable_finset_sup'_stdGaussian {n : ℕ} {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun z ↦ s.sup' hs (fun i ↦ f i z)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      refine (h1.sup h2).congr (ae_of_all _ fun z ↦ ?_)
      exact (Finset.sup'_insert ht (f := fun i ↦ f i z)).symm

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


private lemma lipschitzWith_matrixSeminorm {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) (v : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (ProbabilityTheory.matrixOpRadius 𝒜 * ‖v‖).toNNReal
      (fun z ↦ matrixSeminorm 𝒜 z v) := by
  have hK_nn : 0 ≤ ProbabilityTheory.matrixOpRadius 𝒜 * ‖v‖ :=
    mul_nonneg (ProbabilityTheory.matrixOpRadius_nonneg 𝒜) (norm_nonneg v)
  simp_rw [matrixSeminorm_def]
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


/-! ### 3. Maurer's Gaussian Chain Rule and the Linear Gaussian Chain Rule (Section 2) -/

/-- Worst-case Lipschitz constant `Lip(𝓕)` of a map family `𝓕 ⊆ (ℝ^d → ℝ^m)` on `T ⊆ ℝ^d`:
`inf {L ≥ 0 | ∀ f ∈ 𝓕, ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖₂ ≤ L * ‖x - y‖₂}`. -/
def familyLipOn {d m : ℕ} (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))
    (T : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ f ∈ 𝓕, ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ L * ‖x - y‖}

theorem familyLipOn_def {d m : ℕ}
    (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))
    (T : Set (EuclideanSpace ℝ (Fin d))) :
    familyLipOn 𝓕 T =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ f ∈ 𝓕, ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ L * ‖x - y‖} := by rfl

theorem familyLipOn_nonneg {d m : ℕ}
    (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))
    (T : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ familyLipOn 𝓕 T :=
  Real.sInf_nonneg fun _ hL ↦ hL.1

theorem familyLipOn_le_of_forall {d m : ℕ}
    {𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))}
    {T : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ f ∈ 𝓕, ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    familyLipOn 𝓕 T ≤ L :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hL, h⟩

theorem norm_sub_le_familyLipOn_mul {d m : ℕ}
    {𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))}
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hex : ({L : ℝ | 0 ≤ L ∧ ∀ f ∈ 𝓕, ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ L * ‖x - y‖}).Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : f ∈ 𝓕)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T) (hy : y ∈ T) :
    ‖f x - f y‖ ≤ familyLipOn 𝓕 T * ‖x - y‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp [hε.le]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨L, hL_mem, hL_lt⟩ := exists_lt_of_csInf_lt hex
    (lt_add_of_pos_right (familyLipOn 𝓕 T) (div_pos hε hpos))
  calc ‖f x - f y‖ ≤ L * ‖x - y‖ := hL_mem.2 f hf x hx y hy
    _ ≤ (familyLipOn 𝓕 T + ε / ‖x - y‖) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hL_lt.le hpos.le
    _ = familyLipOn 𝓕 T * ‖x - y‖ + ε := by
        rw [add_mul, div_mul_cancel₀ ε hpos.ne']

/-- Maurer's increment complexity
`𝓡(𝓕, T) = inf {R ≥ 0 | ∀ x ∈ T, ∀ y ∈ T, 𝔼_z[sup_{f ∈ 𝓕} ⟪z, f x - f y⟫] ≤ R * ‖x - y‖₂}`. -/
def incrementComplexity {d m : ℕ}
    (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))
    (T : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ ∀ x ∈ T, ∀ y ∈ T,
    ∫ z, sSup ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
        ⟪z, f x - f y⟫) '' 𝓕)
      ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ R * ‖x - y‖}

theorem incrementComplexity_def {d m : ℕ}
    (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))
    (T : Set (EuclideanSpace ℝ (Fin d))) :
    incrementComplexity 𝓕 T =
      sInf {R : ℝ | 0 ≤ R ∧ ∀ x ∈ T, ∀ y ∈ T,
        ∫ z, sSup ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
            ⟪z, f x - f y⟫) '' 𝓕)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ R * ‖x - y‖} := by rfl

theorem incrementComplexity_nonneg {d m : ℕ}
    (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))
    (T : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ incrementComplexity 𝓕 T :=
  Real.sInf_nonneg fun _ hR ↦ hR.1

theorem incrementComplexity_le_of_forall {d m : ℕ}
    {𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))}
    {T : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x ∈ T, ∀ y ∈ T,
      ∫ z, sSup ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
          ⟪z, f x - f y⟫) '' 𝓕)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ R * ‖x - y‖) :
    incrementComplexity 𝓕 T ≤ R :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hR, h⟩

theorem integral_sup'_inner_sub_le_incrementComplexity {d m : ℕ}
    {𝓕 : Finset (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))} (h𝓕 : 𝓕.Nonempty)
    {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hex : ({L : ℝ | 0 ≤ L ∧
      ∀ f ∈ (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))),
        ∀ x ∈ (T : Set (EuclideanSpace ℝ (Fin d))),
          ∀ y ∈ (T : Set (EuclideanSpace ℝ (Fin d))), ‖f x - f y‖ ≤ L * ‖x - y‖}).Nonempty)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T) (hy : y ∈ T) :
    ∫ z, 𝓕.sup' h𝓕 (fun f ↦ ⟪z, f x - f y⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
      incrementComplexity (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))
        (T : Set (EuclideanSpace ℝ (Fin d))) * ‖x - y‖ := by
  let 𝓕s : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) := 𝓕
  let Ts : Set (EuclideanSpace ℝ (Fin d)) := T
  have heq : (∫ z, 𝓕.sup' h𝓕 (fun f ↦ ⟪z, f x - f y⟫)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ z, sSup ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
          ⟪z, f x - f y⟫) '' 𝓕s)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only [𝓕s]; exact Finset.sup'_eq_csSup_image 𝓕 h𝓕 (fun f ↦ ⟪z, f x - f y⟫))
  obtain ⟨L, hL0, hL⟩ := hex
  have hexR : ({R : ℝ | 0 ≤ R ∧ ∀ u ∈ Ts, ∀ v ∈ Ts,
      ∫ z, sSup ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
          ⟪z, f u - f v⟫) '' 𝓕s)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ R * ‖u - v‖}).Nonempty := by
    let Cg : ℝ := ∫ z : EuclideanSpace ℝ (Fin m), ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m))
    have hCg : 0 ≤ Cg := integral_nonneg fun _ ↦ norm_nonneg _
    refine ⟨Cg * L, mul_nonneg hCg hL0, fun u hu v hv ↦ ?_⟩
    have heq_uv : (∫ z, sSup ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
            ⟪z, f u - f v⟫) '' 𝓕s)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
        ∫ z, 𝓕.sup' h𝓕 (fun f ↦ ⟪z, f u - f v⟫)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only [𝓕s]; exact (Finset.sup'_eq_csSup_image 𝓕 h𝓕 (fun f ↦ ⟪z, f u - f v⟫)).symm)
    rw [heq_uv, mul_assoc, ← integral_mul_const]
    refine integral_mono
      (integrable_finset_sup'_stdGaussian h𝓕 fun f _ ↦ integrable_inner_stdGaussian (f u - f v))
      (((IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin m))) 1 (by simp)).integrable
        le_rfl).norm.mul_const _)
      fun z ↦ Finset.sup'_le h𝓕 _ fun f hf ↦ ?_
    calc ⟪z, f u - f v⟫ ≤ ‖z‖ * ‖f u - f v‖ := real_inner_le_norm _ _
      _ ≤ ‖z‖ * (L * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (hL f (Finset.mem_coe.mpr hf) u hu v hv) (norm_nonneg z)
  rw [heq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hxy : x = y
  · subst hxy; rw [← heq]; simp [hε.le]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨R, hR_mem, hR_lt⟩ := exists_lt_of_csInf_lt hexR
    (lt_add_of_pos_right (incrementComplexity 𝓕s Ts) (div_pos hε hpos))
  calc ∫ z, sSup ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
          ⟪z, f x - f y⟫) '' 𝓕s)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))
      ≤ R * ‖x - y‖ := hR_mem.2 x (Finset.mem_coe.mpr hx) y (Finset.mem_coe.mpr hy)
    _ ≤ (incrementComplexity 𝓕s Ts + ε / ‖x - y‖) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hR_lt.le hpos.le
    _ = incrementComplexity 𝓕s Ts * ‖x - y‖ + ε := by
        rw [add_mul, div_mul_cancel₀ _ hpos.ne']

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

/-- Universal constant in Maurer's Gaussian chain rule. -/
def maurerChainConst : ℝ :=
  max (9 * Real.sqrt 2 * admissibleApproxConst + 18) 3

theorem maurerChainConst_def :
    maurerChainConst = max (9 * Real.sqrt 2 * admissibleApproxConst + 18) 3 := by rfl

theorem maurerChainConst_pos : 0 < maurerChainConst := by
  rw [maurerChainConst_def]
  exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)

/-- **Maurer's Gaussian Chain Rule.**
For every finite subset `T ⊆ ℝ^d` containing `0` and finite nonempty family `𝓕` of maps
`ℝ^d → ℝ^m`,
`w(𝓕(T)) ≤ maurerChainConst * Lip(𝓕) * w(T) + maurerChainConst * diam(T) * 𝓡(𝓕, T) + w(𝓕(0))`. -/
theorem maurer_gaussian_chain_rule {d m : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T)
    {𝓕 : Finset (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))} (h𝓕 : 𝓕.Nonempty) :
    setGaussianWidth
        (⋃ f ∈ (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))),
          f '' (T : Set (EuclideanSpace ℝ (Fin d)))) ≤
      maurerChainConst *
          familyLipOn (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))
            (T : Set (EuclideanSpace ℝ (Fin d))) *
          setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) +
        maurerChainConst * Metric.diam (T : Set (EuclideanSpace ℝ (Fin d))) *
          incrementComplexity (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))
            (T : Set (EuclideanSpace ℝ (Fin d))) +
        setGaussianWidth ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦ f 0) ''
          (𝓕 : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)))) := by
  classical
  have hT : T.Nonempty := ⟨0, h0⟩
  let 𝓕s : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) := 𝓕
  let Ts : Set (EuclideanSpace ℝ (Fin d)) := T
  set U : Set (EuclideanSpace ℝ (Fin m)) := ⋃ f ∈ 𝓕s, f '' Ts
  set U₀ : Set (EuclideanSpace ℝ (Fin m)) :=
    (fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦ f 0) '' 𝓕s
  have hex_lip : ({L : ℝ | 0 ≤ L ∧ ∀ f ∈ 𝓕s, ∀ x ∈ Ts, ∀ y ∈ Ts,
      ‖f x - f y‖ ≤ L * ‖x - y‖}).Nonempty := by
    let pairs := (T ×ˢ T).filter fun p ↦ p.1 ≠ p.2
    by_cases hp : pairs.Nonempty
    · let L₀ : ℝ := (𝓕 ×ˢ pairs).sup' (h𝓕.product hp)
        (fun q ↦ ‖q.1 q.2.1 - q.1 q.2.2‖ / ‖q.2.1 - q.2.2‖)
      refine ⟨max 0 L₀, le_max_left _ _, fun f hf x hx y hy ↦ ?_⟩
      by_cases hxy : x = y
      · subst hxy; simp
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hmem : (f, (x, y)) ∈ 𝓕 ×ˢ pairs := Finset.mem_product.mpr
        ⟨Finset.mem_coe.mp hf, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩, hxy⟩⟩
      have hdiv : ‖f x - f y‖ / ‖x - y‖ ≤ max 0 L₀ :=
        (Finset.le_sup' (f := fun q : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            ‖q.1 q.2.1 - q.1 q.2.2‖ / ‖q.2.1 - q.2.2‖) hmem).trans (le_max_right 0 L₀)
      rwa [div_le_iff₀ hpos] at hdiv
    · refine ⟨0, le_rfl, fun _ _ x hx y hy ↦ ?_⟩
      by_cases hxy : x = y
      · subst hxy; simp
      exact False.elim (hp ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩, hxy⟩⟩)
  set L := familyLipOn 𝓕s Ts
  set R := incrementComplexity 𝓕s Ts
  set W := setGaussianWidth Ts
  set D_T := Metric.diam Ts
  have hL_nn : 0 ≤ L := familyLipOn_nonneg _ _
  have hR_nn : 0 ≤ R := incrementComplexity_nonneg _ _
  have hW_nn : 0 ≤ W := setGaussianWidth_nonneg T.finite_toSet.isBounded
  have hDT_nn : 0 ≤ D_T := Metric.diam_nonneg
  obtain ⟨TSeq, approx, hTSeq0, hTSeq_sub, hTSeq_card, happrox_mem, ⟨K, hK⟩, hchain⟩ :=
    exists_admissible_approx_zero T h0
  have happrox0 : ∀ t ∈ T, approx 0 t = 0 := fun t ht ↦ by
    have hm := happrox_mem 0 t ht
    rwa [hTSeq0, Finset.mem_singleton] at hm
  let stepSup : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin m) → ℝ := fun x y z ↦
    𝓕.sup' h𝓕 (fun f ↦ ⟪z, f x - f y⟫)
  have hstep_tail : ∀ {x y : EuclideanSpace ℝ (Fin d)}, x ∈ T → y ∈ T →
      ∀ {θ : ℝ}, 0 ≤ θ →
        (stdGaussian (EuclideanSpace ℝ (Fin m))).real
            {z | R * ‖x - y‖ + θ * L * ‖x - y‖ < stepSup x y z} ≤
          Real.exp (-θ ^ 2 / 2) := by
    intro x y hx hy θ hθ
    have hlip_xy : LipschitzWith (L * ‖x - y‖).toNNReal (stepSup x y) := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [Real.coe_toNNReal _ (mul_nonneg hL_nn (norm_nonneg _)), Real.dist_eq, dist_eq_norm,
        abs_le]
      have hdiff_le : ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin m)), ‖u₁ - u₂‖ = ‖z₁ - z₂‖ →
          ∀ f ∈ 𝓕, ⟪u₁, f x - f y⟫ - ⟪u₂, f x - f y⟫ ≤ L * ‖x - y‖ * ‖z₁ - z₂‖ := by
        intro u₁ u₂ hnorm f hf
        rw [← inner_sub_left]
        calc ⟪u₁ - u₂, f x - f y⟫
            ≤ ‖u₁ - u₂‖ * ‖f x - f y‖ := real_inner_le_norm _ _
          _ ≤ ‖u₁ - u₂‖ * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left
              (norm_sub_le_familyLipOn_mul hex_lip (Finset.mem_coe.mpr hf)
                (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)) (norm_nonneg _)
          _ = L * ‖x - y‖ * ‖z₁ - z₂‖ := by rw [hnorm]; ring
      refine ⟨?_, ?_⟩
      · rw [neg_le_sub_iff_le_add']
        refine Finset.sup'_le h𝓕 _ fun f hf ↦ ?_
        have h1 := hdiff_le z₂ z₁ (norm_sub_rev z₂ z₁) f hf
        linarith [Finset.le_sup' (fun g ↦ ⟪z₁, g x - g y⟫) hf]
      · rw [sub_le_iff_le_add']
        refine Finset.sup'_le h𝓕 _ fun f hf ↦ ?_
        have h1 := hdiff_le z₁ z₂ rfl f hf
        linarith [Finset.le_sup' (fun g ↦ ⟪z₂, g x - g y⟫) hf]
    have hmean_xy : ∫ z, stepSup x y z ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
        R * ‖x - y‖ :=
      integral_sup'_inner_sub_le_incrementComplexity h𝓕 hex_lip hx hy
    have hrew : R * ‖x - y‖ + θ * L * ‖x - y‖ = R * ‖x - y‖ + θ * (L * ‖x - y‖) := by ring
    rw [hrew]
    refine one_sided_gaussian_lipschitz_tail (mul_nonneg hL_nn (norm_nonneg _)) hθ hlip_xy
      hmean_xy fun hLxy0 z ↦ ?_
    refine (Finset.sup'_le h𝓕 _ fun f hf ↦ ?_).trans (mul_nonneg hR_nn (norm_nonneg _))
    have hfx : ‖f x - f y‖ ≤ 0 := by
      have hb := norm_sub_le_familyLipOn_mul hex_lip (Finset.mem_coe.mpr hf)
        (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
      rwa [hLxy0] at hb
    rw [norm_le_zero_iff.mp hfx, inner_zero_right]
  let Z : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦
    (T ×ˢ 𝓕).sup' (hT.product h𝓕) (fun p ↦ ⟪z, p.2 p.1 - p.2 0⟫)
  have hZ_int : Integrable Z (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    integrable_finset_sup'_stdGaussian (hT.product h𝓕) fun p _ ↦
      integrable_inner_stdGaussian (p.2 p.1 - p.2 0)
  have hwidth_le : setGaussianWidth U ≤
      (∫ z, Z z ∂stdGaussian (EuclideanSpace ℝ (Fin m))) + setGaussianWidth U₀ := by
    have hU_eq : U = (((T ×ˢ 𝓕).image fun p ↦ p.2 p.1 : Finset _) : Set _) := by
      ext y
      simp only [U, 𝓕s, Ts, Finset.mem_coe, Finset.mem_image, Finset.mem_product, Set.mem_iUnion,
        Set.mem_image, exists_prop]
      exact ⟨fun ⟨f, hf, x, hx, hEq⟩ ↦ ⟨(x, f), ⟨hx, hf⟩, hEq⟩,
        fun ⟨⟨x, f⟩, ⟨hx, hf⟩, hEq⟩ ↦ ⟨f, hf, x, hx, hEq⟩⟩
    have hU₀_eq : U₀ = ((𝓕.image fun f ↦ f 0 : Finset _) : Set _) := by
      ext y; simp [U₀, 𝓕s]
    rw [hU_eq, hU₀_eq, setGaussianWidth_coe_finset, setGaussianWidth_coe_finset,
      ProbabilityTheory.gaussianWidthFinset_of_nonempty ((hT.product h𝓕).image _),
      ProbabilityTheory.gaussianWidthFinset_of_nonempty (h𝓕.image _)]
    have hZ0_int : Integrable (fun z ↦ (𝓕.image (fun f ↦ f 0)).sup' (h𝓕.image _)
        (fun y ↦ ⟪y, z⟫)) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
      integrable_finset_sup'_stdGaussian (h𝓕.image _) fun y _ ↦ by
        simpa [real_inner_comm] using integrable_inner_stdGaussian y
    rw [← integral_add hZ_int hZ0_int]
    refine integral_mono
      (integrable_finset_sup'_stdGaussian ((hT.product h𝓕).image _) fun y _ ↦ by
        simpa [real_inner_comm] using integrable_inner_stdGaussian y)
      (hZ_int.add hZ0_int) fun z ↦ ?_
    dsimp only
    rw [Finset.sup'_image, Finset.sup'_image]
    refine Finset.sup'_le (hT.product h𝓕) _ fun p hp ↦ ?_
    have h1 := Finset.le_sup' (f := fun q : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) ↦ ⟪z, q.2 q.1 - q.2 0⟫) hp
    have h2 := Finset.le_sup' (f := fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
      ⟪f 0, z⟫) (Finset.mem_product.mp hp).2
    have hid : ⟪p.2 p.1, z⟫ = ⟪z, p.2 p.1 - p.2 0⟫ + ⟪p.2 0, z⟫ := by
      calc ⟪p.2 p.1, z⟫ = ⟪z, p.2 p.1⟫ := real_inner_comm _ _
        _ = ⟪z, (p.2 p.1 - p.2 0) + p.2 0⟫ := by rw [sub_add_cancel]
        _ = ⟪z, p.2 p.1 - p.2 0⟫ + ⟪z, p.2 0⟫ := inner_add_right _ _ _
        _ = ⟪z, p.2 p.1 - p.2 0⟫ + ⟪p.2 0, z⟫ := by rw [real_inner_comm z (p.2 0)]
    dsimp only [Z, Function.comp_apply]
    simp only [Function.comp_def]
    linarith [hid, h1, h2]
  set M_mean : ℝ := 3 * R * D_T + 9 * Real.sqrt 2 * admissibleApproxConst * L * W
  set A_scale : ℝ := 3 * L * D_T
  have hZ_tail : ∀ u : ℝ, 1 ≤ u →
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real {z | M_mean + u * A_scale < Z z} ≤
        1 * Real.exp (-u ^ 2 / 2) := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith
    set μ := stdGaussian (EuclideanSpace ℝ (Fin m))
    let pairSet : ℕ → Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := fun k ↦
      (Finset.range k).biUnion fun j ↦ TSeq k ×ˢ TSeq j
    let E_level : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun n ↦
      ⋃ p ∈ pairSet (n + 1),
        {z | (R + 3 * L * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + u * L) * ‖p.1 - p.2‖ <
          stepSup p.1 p.2 z}
    have hsub_ev : {z | M_mean + u * A_scale < Z z} ⊆ ⋃ n : ℕ, E_level n := by
      intro z hz
      rw [mem_ofPred_eq] at hz
      by_contra hgood
      have hall : ∀ k ≥ 1, ∀ p ∈ pairSet k,
          stepSup p.1 p.2 z ≤
            (R + 3 * L * (2 : ℝ) ^ ((k : ℝ) / 2) + u * L) * ‖p.1 - p.2‖ := by
        intro k hk1 p hp
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        by_contra hgt
        push Not at hgt
        exact hgood (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨p, hp, hgt⟩⟩)
      have hZ_le : Z z ≤ M_mean + u * A_scale := by
        refine Finset.sup'_le (hT.product h𝓕) _ fun q hq ↦ ?_
        rcases q with ⟨t, f⟩
        obtain ⟨ht, hf⟩ := Finset.mem_product.mp hq
        have htele : ⟪z, f t - f 0⟫ = ∑ k ∈ Finset.Icc 1 K,
            ⟪z, f (approx k t) - f (approx (retainedPrev approx K t k) t)⟫ := by
          have hm := retainedDiff_map_sum_eq approx (happrox0 t ht) ((hK K le_rfl).2 t ht)
            (fun x ↦ ⟪z, f x⟫)
          simpa only [inner_sub_right] using hm
        have hterm_le : ∀ k ∈ Finset.Icc 1 K,
            ⟪z, f (approx k t) - f (approx (retainedPrev approx K t k) t)⟫ ≤
              (R + u * L) * ‖retainedDiff approx K t k‖ +
                3 * L * ((2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖) := by
          intro k hk
          rcases retainedPrev_lt_or_eq approx K t k with hprev_lt | hprev_eq
          · have hpair_mem : (approx k t, approx (retainedPrev approx K t k) t) ∈ pairSet k :=
              Finset.mem_biUnion.mpr ⟨retainedPrev approx K t k, Finset.mem_range.mpr hprev_lt,
                Finset.mem_product.mpr ⟨happrox_mem k t ht, happrox_mem _ t ht⟩⟩
            have h1 : ⟪z, f (approx k t) - f (approx (retainedPrev approx K t k) t)⟫ ≤
                stepSup (approx k t) (approx (retainedPrev approx K t k) t) z :=
              Finset.le_sup'
                (fun g ↦ ⟪z, g (approx k t) - g (approx (retainedPrev approx K t k) t)⟫) hf
            have h2 := hall k (Finset.mem_Icc.mp hk).1 _ hpair_mem
            rw [← retainedDiff_def] at h2
            linarith [show (R + 3 * L * (2 : ℝ) ^ ((k : ℝ) / 2) + u * L) *
                ‖retainedDiff approx K t k‖ =
              (R + u * L) * ‖retainedDiff approx K t k‖ +
                3 * L * ((2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖) by ring]
          · simp [retainedDiff_def, hprev_eq]
        have hsum1 : ∑ k ∈ Finset.Icc 1 K, ‖retainedDiff approx K t k‖ ≤ 3 * D_T := by
          have hzero_out : ∀ k ∉ Finset.Icc 1 K, ‖retainedDiff approx K t k‖ = 0 := by
            intro k hk
            rw [Finset.mem_Icc, not_and_or] at hk
            rcases hk with hk0 | hkK
            · have : k = 0 := by omega
              subst this; simp
            · rw [retainedDiff_of_gt_horizon approx K t (not_le.mp hkK), norm_zero]
          have htsum1 : ∑ k ∈ Finset.Icc 1 K, ‖retainedDiff approx K t k‖ =
              ∑' k : ℕ, ‖retainedDiff approx K t k‖ := (tsum_eq_sum hzero_out).symm
          rw [htsum1]
          exact ((tsum_norm_retainedDiff_le_diam_and_radius T.finite_toSet.isBounded
            (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr ht) approx (happrox0 t ht)
            ((hK K le_rfl).2 t ht))).1
        have hsum2 : ∑ k ∈ Finset.Icc 1 K,
              (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖ ≤
            3 * Real.sqrt 2 * (admissibleApproxConst * W) := by
          have hzero_out : ∀ k ∉ Finset.Icc 1 K,
              (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖ = 0 := by
            intro k hk
            rw [Finset.mem_Icc, not_and_or] at hk
            rcases hk with hk0 | hkK
            · have : k = 0 := by omega
              subst this; simp
            · rw [retainedDiff_of_gt_horizon approx K t (not_le.mp hkK), norm_zero, mul_zero]
          have htsum2 : ∑ k ∈ Finset.Icc 1 K,
              (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖ =
              ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖ :=
            (tsum_eq_sum hzero_out).symm
          rw [htsum2]
          exact (tsum_two_rpow_mul_norm_retainedDiff_le approx fun k hk ↦ (hK k hk).2 t ht).trans
            (mul_le_mul_of_nonneg_left (hchain t ht) (by positivity))
        have hsum_split : ⟪z, f t - f 0⟫ ≤
            (R + u * L) * (∑ k ∈ Finset.Icc 1 K, ‖retainedDiff approx K t k‖) +
              (3 * L) * (∑ k ∈ Finset.Icc 1 K,
                (2 : ℝ) ^ ((k : ℝ) / 2) * ‖retainedDiff approx K t k‖) := by
          rw [htele, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hterm_le
        have hRuL_nn : 0 ≤ R + u * L := add_nonneg hR_nn (mul_nonneg hu0 hL_nn)
        calc ⟪z, f t - f 0⟫
            ≤ (R + u * L) * (3 * D_T) +
                (3 * L) * (3 * Real.sqrt 2 * (admissibleApproxConst * W)) :=
              hsum_split.trans (add_le_add (mul_le_mul_of_nonneg_left hsum1 hRuL_nn)
                (mul_le_mul_of_nonneg_left hsum2 (mul_nonneg (by norm_num) hL_nn)))
          _ = M_mean + u * A_scale := by dsimp only [M_mean, A_scale]; ring
      linarith
    have hcard_pair : ∀ k : ℕ, ((pairSet k).card : ℝ) ≤
        Real.exp (3 * Real.log 2 * (2 : ℝ) ^ k) := fun k ↦ by
      have hnat : (pairSet k).card ≤ k * 2 ^ (2 * 2 ^ k) := by
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ j ∈ Finset.range k, (TSeq k ×ˢ TSeq j).card
            ≤ ∑ _j ∈ Finset.range k, 2 ^ (2 * 2 ^ k) := Finset.sum_le_sum fun j hj ↦ by
              rw [Finset.card_product]
              exact (Nat.mul_le_mul (hTSeq_card k) ((hTSeq_card j).trans
                (Nat.pow_le_pow_right (by norm_num)
                  (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hj).le)))).trans_eq
                (by rw [← pow_add, two_mul])
          _ = k * 2 ^ (2 * 2 ^ k) := by simp
      have hk_pow : k ≤ 2 ^ (2 ^ k) :=
        (Nat.lt_two_pow_self (n := k)).le.trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := k)).le)
      have h3 : k * 2 ^ (2 * 2 ^ k) ≤ 2 ^ (3 * 2 ^ k) :=
        (Nat.mul_le_mul_right _ hk_pow).trans_eq (by rw [← pow_add]; congr 1; omega)
      have hcast : ((pairSet k).card : ℝ) ≤ (2 : ℝ) ^ (3 * 2 ^ k) := by
        exact_mod_cast (hnat.trans h3 : (pairSet k).card ≤ 2 ^ (3 * 2 ^ k))
      refine hcast.trans_eq ?_
      rw [show (2 : ℝ) ^ (3 * 2 ^ k) = Real.exp ((3 * 2 ^ k : ℕ) * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]]
      congr 1; push_cast; ring
    have hlevel_le : ∀ n : ℕ, μ.real (E_level n) ≤
        1 * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ (n + 1)) *
          Real.exp (-(3 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + u) ^ 2 / 2) := fun n ↦ by
      set s : ℝ := 3 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + u
      have hs : 0 ≤ s := add_nonneg (mul_nonneg (by norm_num) (two_rpow_half_pos _).le) hu0
      have hbi : E_level n = ⋃ p ∈ pairSet (n + 1),
          {z | R * ‖p.1 - p.2‖ + s * L * ‖p.1 - p.2‖ < stepSup p.1 p.2 z} := by
        ext z; simp only [E_level, mem_iUnion, mem_ofPred_eq, s]; ring_nf
      rw [hbi]
      calc μ.real (⋃ p ∈ pairSet (n + 1),
              {z | R * ‖p.1 - p.2‖ + s * L * ‖p.1 - p.2‖ < stepSup p.1 p.2 z})
          ≤ ∑ p ∈ pairSet (n + 1),
              μ.real {z | R * ‖p.1 - p.2‖ + s * L * ‖p.1 - p.2‖ < stepSup p.1 p.2 z} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ pairSet (n + 1), Real.exp (-s ^ 2 / 2) := Finset.sum_le_sum fun p hp ↦ by
            obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
            obtain ⟨hxk, hyj⟩ := Finset.mem_product.mp hpj
            exact hstep_tail (hTSeq_sub (n + 1) hxk) (hTSeq_sub j hyj) hs
        _ = ((pairSet (n + 1)).card : ℝ) * Real.exp (-s ^ 2 / 2) := by simp
        _ ≤ 1 * Real.exp (3 * Real.log 2 * (2 : ℝ) ^ (n + 1)) * Real.exp (-s ^ 2 / 2) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right (hcard_pair (n + 1)) (Real.exp_nonneg _)
    obtain ⟨hdom, htsum⟩ := summable_and_tsum_multiscale_edge_tail_le 1 le_rfl hu0
    exact (measureReal_mono hsub_ev).trans <|
      measureReal_iUnion_nat_le (by positivity) (fun _ ↦ by positivity) hlevel_le htsum hdom
  have hZ_mean : ∫ z, Z z ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ M_mean + 2 * A_scale := by
    have hb := integral_sub_le_of_tail hZ_int (mul_nonneg (mul_nonneg (by norm_num) hL_nn) hDT_nn)
      zero_le_one hZ_tail
    linarith
  have hDT_W : D_T ≤ 3 * W := by
    have hd := diam_le_sqrt_two_pi_mul_setGaussianWidth T.finite_toSet.isBounded
    have hs : Real.sqrt (2 * Real.pi) ≤ 3 :=
      (Real.sqrt_le_sqrt (by linarith [Real.pi_le_four] : 2 * Real.pi ≤ 9)).trans_eq
        (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    exact hd.trans (mul_le_mul_of_nonneg_right hs hW_nn)
  have hC1 : 9 * Real.sqrt 2 * admissibleApproxConst + 18 ≤ maurerChainConst := by
    rw [maurerChainConst_def]; exact le_max_left _ _
  have hC2 : 3 ≤ maurerChainConst := by
    rw [maurerChainConst_def]; exact le_max_right _ _
  have hLW : M_mean + 2 * A_scale ≤ maurerChainConst * L * W + maurerChainConst * D_T * R := by
    dsimp only [M_mean, A_scale]
    have h1 : 6 * L * D_T ≤ 18 * L * W := by
      calc 6 * L * D_T = 6 * L * D_T := rfl
        _ ≤ 6 * L * (3 * W) := mul_le_mul_of_nonneg_left hDT_W (mul_nonneg (by norm_num) hL_nn)
        _ = 18 * L * W := by ring
    have h2 : (9 * Real.sqrt 2 * admissibleApproxConst + 18) * L * W ≤
        maurerChainConst * L * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hL_nn) hW_nn
    have h3 : 3 * R * D_T ≤ maurerChainConst * D_T * R := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hDT_nn) hR_nn
      linarith
    linarith
  linarith

/-- Signed linear map family `{x ↦ σ • (A x) | A ∈ 𝒜, σ ∈ {-1, 1}}` associated to a matrix set
`𝒜 ⊆ ℝ^{m × d}`. -/
def signedLinearFamily {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :=
  (fun A : Matrix (Fin m) (Fin d) ℝ ↦ fun x ↦ A.toEuclideanLin x) '' 𝒜 ∪
    (fun A : Matrix (Fin m) (Fin d) ℝ ↦ fun x ↦ -A.toEuclideanLin x) '' 𝒜

theorem signedLinearFamily_def {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    signedLinearFamily 𝒜 =
      (fun A : Matrix (Fin m) (Fin d) ℝ ↦ fun x ↦ A.toEuclideanLin x) '' 𝒜 ∪
        (fun A : Matrix (Fin m) (Fin d) ℝ ↦ fun x ↦ -A.toEuclideanLin x) '' 𝒜 := by rfl

/-- Worst-case Lipschitz bound `Lip(signedLinearFamily 𝒜) ≤ D(𝒜)` on any subset `T ⊆ ℝ^d`. -/
theorem familyLipOn_signedLinear_le {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) (T : Set (EuclideanSpace ℝ (Fin d))) :
    familyLipOn (signedLinearFamily 𝒜) T ≤ ProbabilityTheory.matrixOpRadius 𝒜 := by
  refine familyLipOn_le_of_forall (ProbabilityTheory.matrixOpRadius_nonneg 𝒜) ?_
  rintro f (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩) x _ y _
  · rw [← map_sub]
    exact (norm_toEuclideanLin_le_opNorm A (x - y)).trans
      (mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
        (norm_nonneg _))
  · rw [show -A.toEuclideanLin x - -A.toEuclideanLin y = -A.toEuclideanLin (x - y) by
      rw [map_sub]; abel, norm_neg]
    exact (norm_toEuclideanLin_le_opNorm A (x - y)).trans
      (mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
        (norm_nonneg _))

/-- Increment complexity bound `𝓡(signedLinearFamily 𝒜, T) ≤ B(𝒜)` on any subset `T ⊆ ℝ^d`. -/
theorem incrementComplexity_signedLinear_le {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) (T : Set (EuclideanSpace ℝ (Fin d))) :
    incrementComplexity (signedLinearFamily 𝒜) T ≤ fixedInputWidth 𝒜 := by
  refine incrementComplexity_le_of_forall (fixedInputWidth_nonneg 𝒜) fun x _ y _ ↦ ?_
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · rw [signedLinearFamily_def]
    simp only [Set.image_empty, Set.union_self, Real.sSup_empty, integral_zero]
    exact mul_nonneg (fixedInputWidth_nonneg _) (norm_nonneg _)
  have heq : ∀ z : EuclideanSpace ℝ (Fin m),
      sSup ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
          ⟪z, f x - f y⟫) '' signedLinearFamily 𝒜) =
        sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦
          |⟪z, A.toEuclideanLin (x - y)⟫|) '' 𝒜) := fun z ↦ by
    have hbdd1 : BddAbove ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦
        ⟪z, f x - f y⟫) '' signedLinearFamily 𝒜) := by
      refine ⟨‖z‖ * (ProbabilityTheory.matrixOpRadius 𝒜 * ‖x - y‖), ?_⟩
      rintro _ ⟨f, ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩, rfl⟩
      · dsimp only
        rw [← map_sub]
        exact (real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
          ((norm_toEuclideanLin_le_opNorm A _).trans
            (mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
              (norm_nonneg _))) (norm_nonneg z)
      · dsimp only
        rw [show -A.toEuclideanLin x - -A.toEuclideanLin y = -A.toEuclideanLin (x - y) by
          rw [map_sub]; abel, inner_neg_right]
        exact (neg_le_abs _).trans <| (abs_real_inner_le_norm _ _).trans <|
          mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le_opNorm A _).trans
            (mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
              (norm_nonneg _))) (norm_nonneg z)
    have hbdd2 := bddAbove_abs_inner_toEuclideanLin_image hbdd (x - y) z
    have hne1 : (signedLinearFamily 𝒜).Nonempty := by
      obtain ⟨A₀, hA₀⟩ := h𝒜
      exact ⟨_, Or.inl ⟨A₀, hA₀, rfl⟩⟩
    refine le_antisymm (csSup_image_le' hne1 ?_) (csSup_image_le' h𝒜 fun A hA ↦ ?_)
    · rintro f (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
      · rw [← map_sub]
        exact (le_abs_self _).trans (le_csSup hbdd2 ⟨A, hA, rfl⟩)
      · rw [show -A.toEuclideanLin x - -A.toEuclideanLin y = -A.toEuclideanLin (x - y) by
          rw [map_sub]; abel, inner_neg_right]
        exact (neg_le_abs _).trans (le_csSup hbdd2 ⟨A, hA, rfl⟩)
    · rcases abs_cases ⟪z, A.toEuclideanLin (x - y)⟫ with ⟨habs, _⟩ | ⟨habs, _⟩
      · rw [habs]
        exact le_csSup hbdd1 ⟨fun u ↦ A.toEuclideanLin u, Or.inl ⟨A, hA, rfl⟩,
          by dsimp only; rw [← map_sub]⟩
      · rw [habs]
        exact le_csSup hbdd1 ⟨fun u ↦ -A.toEuclideanLin u, Or.inr ⟨A, hA, rfl⟩,
          by dsimp only; rw [show -A.toEuclideanLin x - -A.toEuclideanLin y =
            -A.toEuclideanLin (x - y) by rw [map_sub]; abel, inner_neg_right]⟩
  simp_rw [heq]
  exact integral_sSup_abs_inner_toEuclideanLin_le_fixedInputWidth_mul_norm hbdd (x - y)

/-- Universal constant in the linear Gaussian chain rule. -/
def chainRuleConst : ℝ := 2 * maurerChainConst

theorem chainRuleConst_def : chainRuleConst = 2 * maurerChainConst := by rfl

theorem chainRuleConst_pos : 0 < chainRuleConst := by
  rw [chainRuleConst_def]
  have := maurerChainConst_pos
  positivity

/-- **Linear Gaussian Chain Rule (`sSup` form).**
For any finite matrix family `𝒜 ⊆ ℝ^{m × d}` and finite symmetric subset `T ⊆ ℝ^d` containing `0`,
`𝔼_z[sup_{A ∈ 𝒜, x ∈ T} |⟪z, A x⟫|] ≤ chainRuleConst * (D(𝒜) * w(T) + B(𝒜) * rad(T))`. -/
theorem linear_gaussian_chain_rule_sSup {m d : ℕ}
    (cA : Finset (Matrix (Fin m) (Fin d) ℝ))
    (T : Finset (EuclideanSpace ℝ (Fin d)))
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T)
    (hsym : ∀ x ∈ T, -x ∈ T) :
    ∫ z, sSup ((fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
          |⟪z, p.1.toEuclideanLin p.2⟫|) ''
            ((cA : Set (Matrix (Fin m) (Fin d) ℝ)) ×ˢ (T : Set (EuclideanSpace ℝ (Fin d)))))
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
      chainRuleConst *
        (ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
            setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) +
          fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
            euclideanRadius (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  have _ := hsym
  let cAs : Set (Matrix (Fin m) (Fin d) ℝ) := cA
  let Ts : Set (EuclideanSpace ℝ (Fin d)) := T
  have hC_nn : 0 ≤ chainRuleConst := chainRuleConst_pos.le
  have hD_nn : 0 ≤ ProbabilityTheory.matrixOpRadius cAs :=
    ProbabilityTheory.matrixOpRadius_nonneg _
  have hB_nn : 0 ≤ fixedInputWidth cAs := fixedInputWidth_nonneg _
  have hW_nn : 0 ≤ setGaussianWidth Ts := setGaussianWidth_nonneg T.finite_toSet.isBounded
  have hR_nn : 0 ≤ euclideanRadius Ts := euclideanRadius_nonneg _
  rcases cA.eq_empty_or_nonempty with rfl | hcA
  · simp
  let 𝓕 : Finset (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :=
    cA.image (fun A x ↦ A.toEuclideanLin x) ∪ cA.image (fun A x ↦ -A.toEuclideanLin x)
  let 𝓕s : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) := 𝓕
  have h𝓕_coe : 𝓕s = signedLinearFamily cAs := by
    ext f; simp [𝓕s, 𝓕, cAs, signedLinearFamily_def]
  have h𝓕_ne : 𝓕.Nonempty := by
    obtain ⟨A₀, hA₀⟩ := hcA
    exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA₀)⟩
  have hU0 : ((fun f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) ↦ f 0) ''
      𝓕s) = {(0 : EuclideanSpace ℝ (Fin m))} := by
    ext y; rw [h𝓕_coe, signedLinearFamily_def]
    simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, ⟨A, _, rfl⟩ | ⟨A, _, rfl⟩, rfl⟩ <;> simp
    · rintro rfl
      obtain ⟨A₀, hA₀⟩ := hcA
      exact ⟨fun x ↦ A₀.toEuclideanLin x, Or.inl ⟨A₀, hA₀, rfl⟩, map_zero _⟩
  have hlhs_eq : (∫ z, sSup ((fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
          |⟪z, p.1.toEuclideanLin p.2⟫|) '' (cAs ×ˢ Ts))
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      setGaussianWidth (⋃ f ∈ 𝓕s, f '' Ts) := by
    set U : Finset (EuclideanSpace ℝ (Fin m)) := (T ×ˢ 𝓕).image (fun p ↦ p.2 p.1)
    have hU_coe : (⋃ f ∈ 𝓕s, f '' Ts) = (U : Set (EuclideanSpace ℝ (Fin m))) := by
      ext y
      simp only [U, 𝓕s, Ts, Finset.mem_coe, Finset.mem_image, Finset.mem_product, Set.mem_iUnion,
        Set.mem_image, exists_prop]
      exact ⟨fun ⟨f, hf, x, hx, hEq⟩ ↦ ⟨(x, f), ⟨hx, hf⟩, hEq⟩,
        fun ⟨⟨x, f⟩, ⟨hx, hf⟩, hEq⟩ ↦ ⟨f, hf, x, hx, hEq⟩⟩
    have hT_ne : T.Nonempty := ⟨0, h0⟩
    rw [hU_coe, setGaussianWidth_coe_finset,
      ProbabilityTheory.gaussianWidthFinset_of_nonempty ((hT_ne.product h𝓕_ne).image _)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [cAs, Ts]
    rw [← Finset.coe_product, ← Finset.sup'_eq_csSup_image _ (hcA.product hT_ne),
      Finset.sup'_image]
    let g₁ : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ |⟪z, q.1.toEuclideanLin q.2⟫|
    let g₂ : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun p ↦ ⟪p.2 p.1, z⟫
    change (cA ×ˢ T).sup' (hcA.product hT_ne) g₁ =
      (T ×ˢ 𝓕).sup' (hT_ne.product h𝓕_ne) g₂
    refine le_antisymm (Finset.sup'_le (hcA.product hT_ne) _ fun q hq ↦ ?_)
      (Finset.sup'_le (hT_ne.product h𝓕_ne) _ fun p hp ↦ ?_)
    · obtain ⟨hAq, hxq⟩ := Finset.mem_product.mp hq
      rcases abs_cases ⟪z, q.1.toEuclideanLin q.2⟫ with ⟨habs, _⟩ | ⟨habs, _⟩
      · let fA : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) := fun u ↦ q.1.toEuclideanLin u
        have hfA : fA ∈ 𝓕 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hAq)
        have hval : g₁ q = g₂ (q.2, fA) := by dsimp [g₁, g₂, fA]; rw [habs, real_inner_comm]
        rw [hval]
        exact Finset.le_sup' g₂ (Finset.mem_product.mpr ⟨hxq, hfA⟩)
      · let fA : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
          fun u ↦ -q.1.toEuclideanLin u
        have hfA : fA ∈ 𝓕 := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hAq)
        have hval : g₁ q = g₂ (q.2, fA) := by
          dsimp [g₁, g₂, fA]; rw [habs, ← inner_neg_right, real_inner_comm]
        rw [hval]
        exact Finset.le_sup' g₂ (Finset.mem_product.mpr ⟨hxq, hfA⟩)
    · obtain ⟨hxp, hfp⟩ := Finset.mem_product.mp hp
      rcases Finset.mem_union.mp hfp with hpos | hneg
      · obtain ⟨A, hA, hEq⟩ := Finset.mem_image.mp hpos
        have hval : g₂ p ≤ g₁ (A, p.1) := by
          dsimp [g₁, g₂]; rw [← hEq, real_inner_comm]; exact le_abs_self _
        exact hval.trans (Finset.le_sup' g₁ (Finset.mem_product.mpr ⟨hA, hxp⟩))
      · obtain ⟨A, hA, hEq⟩ := Finset.mem_image.mp hneg
        have hval : g₂ p ≤ g₁ (A, p.1) := by
          dsimp [g₁, g₂]; rw [← hEq, real_inner_comm, inner_neg_right]; exact neg_le_abs _
        exact hval.trans (Finset.le_sup' g₁ (Finset.mem_product.mpr ⟨hA, hxp⟩))
  rw [hlhs_eq]
  have hmaurer := maurer_gaussian_chain_rule h0 h𝓕_ne
  change setGaussianWidth (⋃ f ∈ 𝓕s, f '' Ts) ≤
    maurerChainConst * familyLipOn 𝓕s Ts * setGaussianWidth Ts +
      maurerChainConst * Metric.diam Ts * incrementComplexity 𝓕s Ts +
      setGaussianWidth ((fun f ↦ f 0) '' 𝓕s) at hmaurer
  rw [hU0, setGaussianWidth_singleton, add_zero, h𝓕_coe] at hmaurer
  have hLip : familyLipOn (signedLinearFamily cAs) Ts ≤ ProbabilityTheory.matrixOpRadius cAs :=
    familyLipOn_signedLinear_le cA.finite_toSet.isBounded Ts
  have hInc : incrementComplexity (signedLinearFamily cAs) Ts ≤ fixedInputWidth cAs :=
    incrementComplexity_signedLinear_le cA.finite_toSet.isBounded Ts
  have hdiam : Metric.diam Ts ≤ 2 * euclideanRadius Ts :=
    diam_le_two_mul_euclideanRadius T.finite_toSet.isBounded
  have h1 : maurerChainConst * familyLipOn (signedLinearFamily cAs) Ts * setGaussianWidth Ts ≤
      chainRuleConst * ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts := by
    rw [chainRuleConst_def]
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLip maurerChainConst_pos.le) hW_nn
    have hm2 : maurerChainConst * ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts ≤
        (2 * maurerChainConst) * ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts := by
      have hpos := maurerChainConst_pos
      have hprod_nn : 0 ≤ ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts :=
        mul_nonneg hD_nn hW_nn
      calc maurerChainConst * ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts
          = maurerChainConst * (ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts) := by
            ring
        _ ≤ (2 * maurerChainConst) *
              (ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts) :=
            mul_le_mul_of_nonneg_right (by linarith) hprod_nn
        _ = (2 * maurerChainConst) *
              ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts := by
            ring
    exact hm1.trans hm2
  have h2 : maurerChainConst * Metric.diam Ts *
      incrementComplexity (signedLinearFamily cAs) Ts ≤
      chainRuleConst * fixedInputWidth cAs * euclideanRadius Ts := by
    rw [chainRuleConst_def]
    have hd_inc : Metric.diam Ts * incrementComplexity (signedLinearFamily cAs) Ts ≤
        (2 * euclideanRadius Ts) * fixedInputWidth cAs :=
      mul_le_mul hdiam hInc (incrementComplexity_nonneg _ _) (by positivity)
    calc maurerChainConst * Metric.diam Ts *
          incrementComplexity (signedLinearFamily cAs) Ts
        = maurerChainConst *
            (Metric.diam Ts * incrementComplexity (signedLinearFamily cAs) Ts) :=
          by ring
      _ ≤ maurerChainConst * ((2 * euclideanRadius Ts) * fixedInputWidth cAs) :=
          mul_le_mul_of_nonneg_left hd_inc maurerChainConst_pos.le
      _ = (2 * maurerChainConst) * fixedInputWidth cAs * euclideanRadius Ts := by ring
  calc setGaussianWidth (⋃ f ∈ 𝓕s, f '' Ts)
      = setGaussianWidth (⋃ f ∈ signedLinearFamily cAs, f '' Ts) := by rw [h𝓕_coe]
    _ ≤ maurerChainConst * familyLipOn (signedLinearFamily cAs) Ts * setGaussianWidth Ts +
          maurerChainConst * Metric.diam Ts * incrementComplexity (signedLinearFamily cAs) Ts :=
        hmaurer
    _ ≤ chainRuleConst * ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts +
          chainRuleConst * fixedInputWidth cAs * euclideanRadius Ts := add_le_add h1 h2
    _ = chainRuleConst *
          (ProbabilityTheory.matrixOpRadius cAs * setGaussianWidth Ts +
            fixedInputWidth cAs * euclideanRadius Ts) := by ring

/-- **Linear Gaussian Chain Rule (`Finset.sup'` form).**
For any nonempty finite matrix family `cA ⊆ ℝ^{m × d}` and finite symmetric subset `T ⊆ ℝ^d`
containing `0`,
`𝔼_z[sup'_{(A, x) ∈ cA ×ˢ T} |⟪z, A x⟫|] ≤ chainRuleConst * (D(cA) * w(T) + B(cA) * rad(T))`. -/
theorem linear_gaussian_chain_rule {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty)
    {T : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T)
    (hsym : ∀ x ∈ T, -x ∈ T) :
    ∫ z, (cA ×ˢ T).sup' (hcA.product ⟨0, h0⟩) (fun p ↦ |⟪z, p.1.toEuclideanLin p.2⟫|)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
      chainRuleConst *
        (ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
            setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) +
          fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
            euclideanRadius (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  have heq : (∫ z, (cA ×ˢ T).sup' (hcA.product ⟨0, h0⟩)
          (fun p ↦ |⟪z, p.1.toEuclideanLin p.2⟫|)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ z, sSup ((fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
          |⟪z, p.1.toEuclideanLin p.2⟫|) ''
            ((cA : Set (Matrix (Fin m) (Fin d) ℝ)) ×ˢ (T : Set (EuclideanSpace ℝ (Fin d)))))
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only
      rw [← Finset.coe_product]
      exact Finset.sup'_eq_csSup_image (cA ×ˢ T) (hcA.product ⟨0, h0⟩)
        (fun p ↦ |⟪z, p.1.toEuclideanLin p.2⟫|))
  rw [heq]
  exact linear_gaussian_chain_rule_sSup cA T h0 hsym

/-- Existential universal-constant formulation of the linear Gaussian chain rule. -/
theorem exists_linear_gaussian_chain_rule :
    ∃ C > (0 : ℝ), ∀ {m d : ℕ}
      (cA : Finset (Matrix (Fin m) (Fin d) ℝ)) (hcA : cA.Nonempty)
      (T : Finset (EuclideanSpace ℝ (Fin d)))
      (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T),
      (∀ x ∈ T, -x ∈ T) →
      ∫ z, (cA ×ˢ T).sup' (hcA.product ⟨0, h0⟩) (fun p ↦ |⟪z, p.1.toEuclideanLin p.2⟫|)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
        C * (ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
              setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) +
            fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
              euclideanRadius (T : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨chainRuleConst, chainRuleConst_pos, fun _ hcA _ h0 hsym ↦
    linear_gaussian_chain_rule hcA h0 hsym⟩

end Papers.arxiv_2609_23147
