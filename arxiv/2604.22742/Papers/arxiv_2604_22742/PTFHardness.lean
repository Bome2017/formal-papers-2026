module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.CubeShapley
public import Papers.arxiv_2604_22742.FanAdversary
public import Papers.arxiv_2604_22742.PTFNoise
public import Papers.arxiv_2604_22742.RichTwoToOne

/-!
# Hardness for Polynomial Threshold PCSPs

This module formalizes Section 4.2 and Section 4.3 (`polynomials/s.hardness-over-cube.tex` and
`polynomials/s.hardness-over-shapley.tex`) of arXiv:2604.22742:

- `ptfs_are_low_degree_concentrated` (**Proposition 4.2**)
- `ptfs_have_sublinear_influence_biased` (**Proposition 4.3**)
- `ptfs_have_constant_number_of_indices_with_big_influence` (**Proposition 4.4**)
- `ptfs_minions_satisfy_random_2_to_1_condition` (**Proposition 4.5**)
- `hardness_for_ptfs_over_cube` (**Theorem 4.1**)
- `ptfs_have_small_total_shapley` (**Proposition 4.7**)
- `constant_number_of_influential_coordinates_shapley_ptfs` (**Lemma 4.8**)
- `hardness_for_ptfs_over_shapley` (**Theorem 4.6**)
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Cslib.BitString Cslib.Complexity

namespace Papers.arxiv_2604_22742

/-! ### Propositions 4.2–4.5 and Theorem 4.1: Hardness over Biased Distributions -/

/-- **Proposition 4.2** (*Low-degree concentration of PTFs*,
`polynomials/s.hardness-over-cube.tex:17-22`):
for `λ ∈ (0, 1/2)`, `ε > 0`, `k ≥ 1`, there exists `d = d(λ, ε, k)` such that for every
`p ∈ (λ, 1 - λ)` and `f ∈ PTF_k`, `∑_{|S| > d} f̂^{(p)}(S)^2 ≤ ε`. -/
theorem ptfs_are_low_degree_concentrated {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ d : ℕ, ∀ {n : ℕ} {p : ℝ}, lam < p → p < 1 - lam →
      ∀ f : (Fin n → Bool) → Bool, IsPTF k f →
        ∑ S : Finset (Fin n) with d < S.card,
          biasedFourierCoeff p (boolReal f) S ^ 2 ≤ ε := by
  obtain ⟨C, hC_pos, hns⟩ := ptf_noise_sensitivity_bound hlam0 hlam1 hk
  let δ : ℝ := min 1 ((ε / C) ^ (8 * k + 2))
  have hδ0 : 0 < δ := lt_min zero_lt_one (pow_pos (div_pos hε hC_pos) _)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  let d : ℕ := Nat.ceil (Real.log 2 / δ)
  refine ⟨d, fun {n p} hlp hpl f hf => ?_⟩
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  have hns_le : biasedNoiseSensitivity p δ f ≤ ε := by
    have h1 := hns hlp hpl hδ0 hδ1 f hf
    have hpow : δ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) ≤ ε / C := by
      have hle := Real.rpow_le_rpow hδ0.le (min_le_right 1 ((ε / C) ^ (8 * k + 2)))
        (by positivity : (0 : ℝ) ≤ ((8 * k + 2 : ℕ) : ℝ)⁻¹)
      rw [← Real.rpow_natCast (ε / C) (8 * k + 2), ← Real.rpow_mul (div_pos hε hC_pos).le,
        mul_inv_cancel₀ (by positivity : ((8 * k + 2 : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
      exact hle
    calc biasedNoiseSensitivity p δ f ≤ C * δ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) := h1
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hpow hC_pos.le
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  rw [biasedNoiseSensitivity_eq_two_mul_sum_fourier hp0 hp1] at hns_le
  have h1md : (1 - δ) ^ d ≤ 1 / 2 := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have hd_ge : Real.log 2 ≤ (d : ℝ) * δ := (div_le_iff₀ hδ0).1 (Nat.le_ceil _)
    calc (1 - δ) ^ d ≤ (Real.exp (-δ)) ^ d := pow_le_pow_left₀ (by linarith) h1 d
      _ = Real.exp (-(d : ℝ) * δ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have htail : (1 / 2 : ℝ) * ∑ S : Finset (Fin n) with d < S.card,
      biasedFourierCoeff p (boolReal f) S ^ 2 ≤
      ∑ S : Finset (Fin n), (1 - (1 - δ) ^ S.card) *
        biasedFourierCoeff p (boolReal f) S ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ S with d < S.card, (1 / 2 : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2
        ≤ ∑ S with d < S.card, (1 - (1 - δ) ^ S.card) *
            biasedFourierCoeff p (boolReal f) S ^ 2 := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSd : d ≤ S.card := (Finset.mem_filter.1 hS).2.le
          have hpow : (1 - δ) ^ S.card ≤ (1 - δ) ^ d :=
            pow_le_pow_of_le_one (by linarith) (by linarith) hSd
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ ∑ S : Finset (Fin n), (1 - (1 - δ) ^ S.card) *
            biasedFourierCoeff p (boolReal f) S ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S =>
            mul_nonneg (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))) (sq_nonneg _)
  linarith

/-- Parseval `L²`-norm bound `∑_S f̂^{(p)}(S)^2 ≤ 1` for Boolean functions. -/
private theorem sum_biasedFourierCoeff_sq_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → Bool) :
    ∑ S : Finset ι, biasedFourierCoeff p (boolReal f) S ^ 2 ≤ 1 := by
  rw [← biased_parseval hp0 hp1]
  have hsum_w : ∑ x : ι → Bool, bernoulliWeight p x = 1 := by
    simpa [prodWeight_const] using sum_prodWeight (ι := ι) (fun _ => p)
  calc bernoulliAverage p (fun x => boolReal f x ^ 2)
      ≤ ∑ x : ι → Bool, bernoulliWeight p x * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by simp only [boolReal_eq_bitVal, bitVal]; cases f x <;> norm_num)
          (bernoulliWeight_nonneg hp0.le hp1.le x)
    _ = 1 := by simp only [mul_one, hsum_w]

/-- **Proposition 4.3** (`polynomials/s.hardness-over-cube.tex:26-40`):
degree-`k` PTFs have sublinear `p`-biased total influence uniformly for `p ∈ (λ, 1 - λ)`. -/
theorem ptfs_have_sublinear_influence_biased {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n → ∀ {p : ℝ}, lam < p → p < 1 - lam →
      ∀ f : (Fin n → Bool) → Bool, IsPTF k f →
        biasedTotalInfluence p (boolReal f) ≤ γ * (n : ℝ) := by
  have hpp_lam : 0 < lam * (1 - lam) := mul_pos hlam0 (by linarith)
  let ε : ℝ := γ * lam * (1 - lam) / 2
  have hε : 0 < ε := by
    dsimp only [ε]; rw [mul_assoc]; exact div_pos (mul_pos hγ hpp_lam) zero_lt_two
  obtain ⟨d, hd⟩ := ptfs_are_low_degree_concentrated hlam0 hlam1 hε hk
  let N : ℕ := Nat.ceil ((d : ℝ) / ε)
  refine ⟨N, fun {n} hn {p} hlp hpl f hf => ?_⟩
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  have hpp_ge : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith
  have hpp_pos : 0 < p * (1 - p) := lt_of_lt_of_le hpp_lam hpp_ge
  rw [biasedTotalInfluence_eq_sum_card_fourierCoeff_sq hp0 hp1, inv_mul_eq_div]
  have hsplit : ∑ S : Finset (Fin n), (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 =
      (∑ S with S.card ≤ d, (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2) +
      ∑ S with d < S.card, (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset (Fin n) => S.card ≤ d)
      (fun S => (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2)).symm
  have hlow : ∑ S with S.card ≤ d, (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 ≤
      (d : ℝ) := by
    calc _ ≤ ∑ S with S.card ≤ d, (d : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 :=
          Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_filter.1 hS).2) (sq_nonneg _)
      _ = (d : ℝ) * ∑ S with S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (d : ℝ) * ∑ S : Finset (Fin n), biasedFourierCoeff p (boolReal f) S ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg d)
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left (sum_biasedFourierCoeff_sq_le_one hp0 hp1 f)
            (Nat.cast_nonneg d)
      _ = (d : ℝ) := mul_one _
  have hhigh : ∑ S with d < S.card, (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 ≤
      (n : ℝ) * ε := by
    calc _ ≤ ∑ S with d < S.card, (n : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ n)) (sq_nonneg _)
      _ = (n : ℝ) * ∑ S with d < S.card, biasedFourierCoeff p (boolReal f) S ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_left (hd hlp hpl f hf) (Nat.cast_nonneg n)
  have hd_le : (d : ℝ) ≤ ε * (n : ℝ) := by
    have h1 : (d : ℝ) / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact (div_le_iff₀ hε).1 h1 |> fun h => by linarith
  have hsum_le : ∑ S : Finset (Fin n), (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 ≤
      2 * ε * (n : ℝ) := by linarith
  have hnum_nn : 0 ≤ ∑ S : Finset (Fin n),
      (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  calc (∑ S : Finset (Fin n), (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2) /
        (p * (1 - p))
      ≤ (2 * ε * (n : ℝ)) / (lam * (1 - lam)) :=
        div_le_div₀ (by positivity) hsum_le hpp_lam hpp_ge
    _ = γ * (n : ℝ) := by
        dsimp only [ε]
        have h1ml : (1 - lam : ℝ) ≠ 0 := by linarith
        field_simp [hlam0.ne', h1ml]

/-- **Proposition 4.4** (`polynomials/s.hardness-over-cube.tex:44-57`):
a degree-`k` PTF has at most `C(λ, δ, k)` coordinates of `p`-biased influence `≥ δ`. -/
theorem ptfs_have_constant_number_of_indices_with_big_influence
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ {n : ℕ} {p : ℝ}, lam < p → p < 1 - lam →
      ∀ f : (Fin n → Bool) → Bool, IsPTF k f →
        (Finset.univ.filter fun i : Fin n => δ ≤ biasedInfluence p (boolReal f) i).card ≤ C := by
  have hpp_lam : 0 < lam * (1 - lam) := mul_pos hlam0 (by linarith)
  let ε : ℝ := lam * (1 - lam) * δ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨d, hd⟩ := ptfs_are_low_degree_concentrated hlam0 hlam1 hε hk
  refine ⟨Nat.floor ((d : ℝ) / ε), fun {n p} hlp hpl f hf => ?_⟩
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  have hpp_ge : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith
  have hpp_pos : 0 < p * (1 - p) := lt_of_lt_of_le hpp_lam hpp_ge
  set A := Finset.univ.filter fun i : Fin n => δ ≤ biasedInfluence p (boolReal f) i
  have hlow_i (i : Fin n) (hi : i ∈ A) :
      ε ≤ ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 := by
    have hinf := (Finset.mem_filter.1 hi).2
    rw [biasedInfluence_eq_sum_fourierCoeff_sq hp0 hp1, inv_mul_eq_div, le_div_iff₀ hpp_pos] at hinf
    have hsplit : ∑ S with i ∈ S, biasedFourierCoeff p (boolReal f) S ^ 2 =
        (∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2) +
        ∑ S with i ∈ S ∧ d < S.card, biasedFourierCoeff p (boolReal f) S ^ 2 := by
      have hdisj : Disjoint (Finset.univ.filter fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ d)
          (Finset.univ.filter fun S : Finset (Fin n) => i ∈ S ∧ d < S.card) := by
        rw [Finset.disjoint_filter]; intro S _ h1 h2; omega
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (le_or_gt S.card d).imp (fun h1 => ⟨h, h1⟩) (fun h2 => ⟨h, h2⟩),
        fun h => h.elim And.left And.left⟩
    have htail : ∑ S with i ∈ S ∧ d < S.card, biasedFourierCoeff p (boolReal f) S ^ 2 ≤ ε :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ S, (Finset.mem_filter.1 hS).2.2⟩)
        fun _ _ _ => sq_nonneg _).trans (hd hlp hpl f hf)
    have h1 : lam * (1 - lam) * δ ≤ δ * (p * (1 - p)) := by nlinarith
    dsimp only [ε] at htail ⊢; linarith
  have hsum_bound : (A.card : ℝ) * ε ≤ (d : ℝ) := by
    calc (A.card : ℝ) * ε
        = ∑ _i ∈ A, ε := by simp
      _ ≤ ∑ i ∈ A, ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 :=
          Finset.sum_le_sum fun i hi => hlow_i i hi
      _ ≤ ∑ i : Fin n, ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ S with S.card ≤ d, (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hSd : S.card ≤ d
          · simp only [hSd, and_true, ↓reduceIte, ← Finset.sum_filter]
            have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by ext i; simp
            rw [hfilt, Finset.sum_const, nsmul_eq_mul]
          · simp [hSd]
      _ ≤ ∑ S with S.card ≤ d, (d : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 :=
          Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_filter.1 hS).2) (sq_nonneg _)
      _ = (d : ℝ) * ∑ S with S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
              (sum_biasedFourierCoeff_sq_le_one hp0 hp1 f)) (Nat.cast_nonneg d)
      _ = (d : ℝ) := mul_one _
  exact Nat.le_floor ((le_div_iff₀ hε).2 hsum_bound)

/-- **Proposition 4.5** (`polynomials/s.hardness-over-cube.tex:61-87`):
a minion `M ⊆ PTF_k` whose members all have a coordinate with `p`-biased influence `≥ δ`
satisfies the random 2-to-1 hardness condition. -/
theorem ptfs_minions_satisfy_random_2_to_1_condition {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) {M : Minion Bool Bool} (hM : IsPTFMinion k M)
    (hinf : ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool), M.mem hn f →
      ∃ i : Fin n, δ ≤ biasedInfluence p (boolReal f) i) :
    RandomTwoToOneCondition M := by
  let lam : ℝ := min p (1 - p) / 2
  have hlam0 : 0 < lam := by dsimp only [lam]; positivity
  have hlam1 : lam < 1 / 2 := by
    dsimp only [lam]
    have : min p (1 - p) ≤ 1 / 2 := by
      rcases le_total p (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    linarith
  have hlp : lam < p := by
    have : lam ≤ p / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hpl : p < 1 - lam := by
    have : lam ≤ (1 - p) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  obtain ⟨N₁, γ, τ₀, hγ, hτ0, hpres⟩ := cube_influence_preservation hlam0 hlam1 hδ
  obtain ⟨N₂, hsublin⟩ := ptfs_have_sublinear_influence_biased hlam0 hlam1 hk hγ
  let N : ℕ := max N₁ N₂
  let τ : ℝ := min (min τ₀ δ) 1
  have hτ_pos : 0 < τ := lt_min (lt_min hτ0 hδ) zero_lt_one
  have hτ_le1 : τ ≤ 1 := min_le_right _ _
  have hτ_leτ0 : τ ≤ τ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hτ_leδ : τ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨C₀, hC0⟩ := ptfs_have_constant_number_of_indices_with_big_influence hlam0 hlam1 hτ_pos hk
  let C : ℕ := max C₀ N
  let Sel : ∀ {n : ℕ}, 0 < n → ((Fin n → Bool) → Bool) → Finset (Fin n) :=
    fun {n} _ f =>
      if N ≤ n then Finset.univ.filter fun i : Fin n => τ ≤ biasedInfluence p (boolReal f) i
      else Finset.univ
  refine ⟨C, τ, Sel, hτ_pos, ?_, ?_⟩
  · intro n hn f hf
    dsimp only [Sel]
    split_ifs with hN
    · exact (hC0 hlp hpl f (hM hn f hf)).trans (le_max_left _ _)
    · simp only [Finset.card_univ, Fintype.card_fin]
      exact (le_of_lt (not_le.1 hN)).trans (le_max_right _ _)
  · intro n hn f hf
    by_cases hN : N ≤ 2 * n
    · obtain ⟨i, hi⟩ := hinf (by omega) f hf
      have hi_sel : i ∈ Sel (by omega) f := by
        simp only [Sel, hN, ↓reduceIte]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hτ_leδ.trans hi⟩
      have htot := hsublin ((le_max_right N₁ N₂).trans hN) hlp hpl f (hM (by omega) f hf)
      have hp_res := hpres hlp hpl n ((le_max_left N₁ N₂).trans hN) f htot i hi
      refine hτ_leτ0.trans (hp_res.trans ?_)
      have hcard_pos : (0 : ℝ) < ((twoToOneMaps n).card : ℝ) :=
        Nat.cast_pos.2 (twoToOneMaps_nonempty n).card_pos
      refine div_le_div_of_nonneg_right ?_ hcard_pos.le
      exact_mod_cast Finset.card_le_card fun π hπ => by
        have hπ1 := (Finset.mem_filter.1 hπ).1
        have hπ2 := (Finset.mem_filter.1 hπ).2
        refine Finset.mem_filter.2 ⟨hπ1, ?_⟩
        refine ⟨π i, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem π hi_sel, ?_⟩⟩
        dsimp only [Sel]
        split_ifs with hNn
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ_leτ0.trans hπ2⟩
        · exact Finset.mem_univ _
    · -- `2 * n < N`, hence `n < N`, so `Sel (minor f π) = Finset.univ` for every `π`!
      have hnN : ¬ N ≤ n := by omega
      have hall : ((twoToOneMaps n).filter fun π =>
          ((Sel (by omega) f).image π ∩ Sel hn (minor f π)).Nonempty) =
          twoToOneMaps n := by
        ext π; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        obtain ⟨i, hi⟩ := hinf (by omega) f hf
        have hi_sel : i ∈ Sel (by omega) f := by simp [Sel, hN]
        refine ⟨π i, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem π hi_sel, ?_⟩⟩
        simp [Sel, hnN]
      rw [hall, div_self (Nat.cast_pos.2 (twoToOneMaps_nonempty n).card_pos).ne']
      exact hτ_le1

/-- **Theorem 4.1** (`polynomials/s.hardness-over-cube.tex:3-9`):
assuming the Rich 2-to-1 Conjecture, if `(𝒜, ℬ)` is a Polynomial Threshold PCSP template such
that for some `p ∈ (0, 1)` and `δ > 0` every polymorphism has a coordinate of `p`-biased
influence `≥ δ`, then `PCSP(𝒜, ℬ)` is NP-hard. -/
theorem hardness_for_ptfs_over_cube {sig : List ℕ}
    (𝒜 ℬ : RelStruct Bool sig) (hAB : HasHom 𝒜 ℬ)
    (hPTF : IsPTFPCSP 𝒜 ℬ) (hRich : Rich2To1Conjecture)
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ)
    (hinf : ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool), (Pol 𝒜 ℬ).mem hn f →
      ∃ i : Fin n, δ ≤ biasedInfluence p (boolReal f) i) :
    PromiseProblem.NPHard (FinRelInstance.encoding sig) (PCSP 𝒜 ℬ hAB) := by
  obtain ⟨k, hk, hM⟩ := hPTF
  exact pcsp_npHard_of_randomTwoToOneCondition 𝒜 ℬ hAB hRich
    (ptfs_minions_satisfy_random_2_to_1_condition hp0 hp1 hδ hk hM hinf)

/-! ### Propositions 4.7–4.8 and Theorem 4.6: Hardness over the Shapley Distribution -/

private theorem continuous_biasedInfluence_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    Continuous (fun p : ℝ => biasedInfluence p (boolReal f) i) := by
  simp only [biasedInfluence_eq_distExpect, distExpect_eq_sum]
  have hsum : ∀ s : Finset (Fin n → Bool),
      Continuous (fun p : ℝ => ∑ x ∈ s, bernoulliWeight p x *
        (boolReal f x - boolReal f (flipBit x i)) ^ 2) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine Continuous.add (Continuous.mul ?_ continuous_const) ih
      have hprod : ∀ t : Finset (Fin n),
          Continuous (fun p : ℝ => ∏ j ∈ t, if a j = true then p else 1 - p) := fun t => by
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert j t hj iht =>
          simp_rw [Finset.prod_insert hj]
          refine Continuous.mul ?_ iht
          cases a j <;> continuity
      simpa only [bernoulliWeight] using hprod Finset.univ
  exact hsum Finset.univ

private theorem biasedInfluence_le_one_of_bool {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) (i : Fin n) :
    biasedInfluence p (boolReal f) i ≤ 1 := by
  rw [biasedInfluence_eq_update]
  have hsum_w : ∑ x : Fin n → Bool, bernoulliWeight p x = 1 := by
    simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
  calc bernoulliAverage p _
      ≤ ∑ x : Fin n → Bool, bernoulliWeight p x * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by simp only [boolReal_eq_bitVal, bitVal]; cases f (Function.update x i true) <;>
                cases f (Function.update x i false) <;> norm_num)
          (bernoulliWeight_nonneg hp0 hp1 x)
    _ = 1 := by simp only [mul_one, hsum_w]

/-- **Proposition 4.7** (`polynomials/s.hardness-over-shapley.tex:13-27`):
degree-`k` PTFs have sublinear total Shapley influence (`I^Φ[f] ≤ o_k(n)`). -/
theorem ptfs_have_small_total_shapley {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n → ∀ f : (Fin n → Bool) → Bool, IsPTF k f →
      shapleyTotalInfluence (boolReal f) ≤ ε * (n : ℝ) := by
  let lam : ℝ := min (1 / 4) (ε / 4)
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam1 : lam < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨N, hsub⟩ := ptfs_have_sublinear_influence_biased (lam := lam / 2) (by linarith)
    (by linarith) hk (γ := ε / 2) (by positivity)
  refine ⟨N, fun {n} hn f hf => ?_⟩
  have hcont_i (i : Fin n) : Continuous (fun p : ℝ => biasedInfluence p (boolReal f) i) :=
    continuous_biasedInfluence_bool f i
  have hcont_s (s : Finset (Fin n)) :
      Continuous (fun p : ℝ => ∑ i ∈ s, biasedInfluence p (boolReal f) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hcont_i i).add ih
  have hcont : Continuous (fun p : ℝ => biasedTotalInfluence p (boolReal f)) := hcont_s Finset.univ
  have howen : shapleyTotalInfluence (boolReal f) =
      ∫ p in (0 : ℝ)..1, biasedTotalInfluence p (boolReal f) := by
    simp only [shapleyTotalInfluence_eq_sum, biasedTotalInfluence_eq_sum]
    simp_rw [shapleyInfluence_eq_integral_biasedInfluence]
    have hsum_int : ∀ s : Finset (Fin n),
        ∑ i ∈ s, ∫ p in (0 : ℝ)..1, biasedInfluence p (boolReal f) i =
          ∫ p in (0 : ℝ)..1, ∑ i ∈ s, biasedInfluence p (boolReal f) i := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        rw [ih, ← intervalIntegral.integral_add ((hcont_i i).intervalIntegrable 0 1)
          ((hcont_s s).intervalIntegrable 0 1)]
    exact hsum_int Finset.univ
  rw [howen]
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 lam)
    (hcont.intervalIntegrable (μ := volume) lam 1)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) lam (1 - lam))
    (hcont.intervalIntegrable (μ := volume) (1 - lam) 1)).symm
  rw [hsplit1, hsplit2]
  have htriv (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
      biasedTotalInfluence p (boolReal f) ≤ (n : ℝ) := by
    rw [biasedTotalInfluence_eq_sum]
    calc ∑ i : Fin n, biasedInfluence p (boolReal f) i
        ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => biasedInfluence_le_one_of_bool hp0 hp1 f i
      _ = (n : ℝ) := by simp
  have hleft : ∫ p in (0 : ℝ)..lam, biasedTotalInfluence p (boolReal f) ≤ lam * (n : ℝ) := by
    calc _ ≤ ∫ _p in (0 : ℝ)..lam, (n : ℝ) :=
          intervalIntegral.integral_mono_on hlam0.le (hcont.intervalIntegrable 0 lam)
            intervalIntegrable_const fun p hp => htriv p hp.1 (hp.2.trans (by linarith))
      _ = lam * (n : ℝ) := by simp
  have hright : ∫ p in (1 - lam)..1, biasedTotalInfluence p (boolReal f) ≤ lam * (n : ℝ) := by
    calc _ ≤ ∫ _p in (1 - lam)..1, (n : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable (1 - lam) 1)
            intervalIntegrable_const fun p hp => htriv p (by linarith [hp.1]) hp.2
      _ = lam * (n : ℝ) := by simp [sub_sub_cancel]
  have hmid : ∫ p in lam..(1 - lam), biasedTotalInfluence p (boolReal f) ≤
      (ε / 2) * (n : ℝ) := by
    calc _ ≤ ∫ _p in lam..(1 - lam), (ε / 2) * (n : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable lam (1 - lam))
            intervalIntegrable_const fun p hp =>
              hsub hn (by linarith [hp.1]) (by linarith [hp.2]) f hf
      _ = (1 - 2 * lam) * ((ε / 2) * (n : ℝ)) := by simp; ring
      _ ≤ 1 * ((ε / 2) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (ε / 2) * (n : ℝ) := one_mul _
  have hlam_le : lam ≤ ε / 4 := min_le_right _ _
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Lemma 4.8** (`polynomials/s.hardness-over-shapley.tex:31-58`):
a degree-`k` PTF has at most `C(δ, k)` coordinates of Shapley influence `≥ δ`. -/
theorem constant_number_of_influential_coordinates_shapley_ptfs {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ {n : ℕ} (f : (Fin n → Bool) → Bool), IsPTF k f →
      (Finset.univ.filter fun i : Fin n => δ ≤ shapleyInfluence (boolReal f) i).card ≤ C := by
  let lam : ℝ := min (1 / 4) (δ / 4)
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam1 : lam < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hpp_lam : 0 < lam * (1 - lam) := mul_pos hlam0 (by linarith)
  let Δ : ℝ := lam * (1 - lam) * (δ / 4)
  have hΔ : 0 < Δ := by positivity
  obtain ⟨d, hd⟩ := ptfs_are_low_degree_concentrated (lam := lam / 2) (by linarith)
    (by linarith) hΔ hk
  refine ⟨Nat.floor ((d : ℝ) / Δ), fun {n} f hf => ?_⟩
  set A := Finset.univ.filter fun i : Fin n => δ ≤ shapleyInfluence (boolReal f) i
  -- Continuity of `p ↦ biasedFourierCoeff p (boolReal f) S ^ 2` on `[lam, 1 - lam]`.
  have hcont_chi (S : Finset (Fin n)) (x : Fin n → Bool) :
      ContinuousOn (fun p : ℝ => biasedChi p S x) (Set.Icc lam (1 - lam)) := by
    have hprod : ∀ t : Finset (Fin n),
        ContinuousOn (fun p : ℝ => ∏ j ∈ t, biasedChiSingle p (x j)) (Set.Icc lam (1 - lam)) :=
      fun t => by
        induction t using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert j t hj ih =>
          simp_rw [Finset.prod_insert hj]
          refine ContinuousOn.mul ?_ ih
          simp only [biasedChiSingle_eq]
          refine ContinuousOn.div (continuousOn_const.sub continuousOn_id) ?_ fun p hp => ?_
          · exact Continuous.continuousOn (Real.continuous_sqrt.comp (continuous_id.mul
              (continuous_const.sub continuous_id)))
          · exact (Real.sqrt_pos.2 (mul_pos (lt_of_lt_of_le hlam0 hp.1)
              (by linarith [hp.2]))).ne'
    simpa only [biasedChi_eq_prod] using hprod S
  have hcont_fhat (S : Finset (Fin n)) :
      ContinuousOn (fun p : ℝ => biasedFourierCoeff p (boolReal f) S ^ 2)
        (Set.Icc lam (1 - lam)) := by
    refine ContinuousOn.pow ?_ 2
    simp only [biasedFourierCoeff_eq_inner, biasedInner_eq_bernoulliAverage, bernoulliAverage]
    have hterm (x : Fin n → Bool) :
        ContinuousOn (fun p : ℝ => bernoulliWeight p x * (boolReal f x * biasedChi p S x))
          (Set.Icc lam (1 - lam)) := by
      refine ContinuousOn.mul ?_ (continuousOn_const.mul (hcont_chi S x))
      refine Continuous.continuousOn ?_
      have hprod : ∀ t : Finset (Fin n),
          Continuous (fun p : ℝ => ∏ j ∈ t, if x j = true then p else 1 - p) := fun t => by
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert j t hj iht =>
          simp_rw [Finset.prod_insert hj]; refine Continuous.mul ?_ iht; cases x j <;> continuity
      simpa only [bernoulliWeight] using hprod Finset.univ
    have hsum : ∀ u : Finset (Fin n → Bool),
        ContinuousOn (fun p : ℝ => ∑ x ∈ u, bernoulliWeight p x * (boolReal f x * biasedChi p S x))
          (Set.Icc lam (1 - lam)) := fun u => by
      induction u using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert x u hx ih => simp_rw [Finset.sum_insert hx]; exact (hterm x).add ih
    exact hsum Finset.univ
  have hint_fhat (S : Finset (Fin n)) :
      IntervalIntegrable (fun p : ℝ => biasedFourierCoeff p (boolReal f) S ^ 2)
        volume lam (1 - lam) :=
    (hcont_fhat S).intervalIntegrable_of_Icc (by linarith)
  have hint_sum_S (T : Finset (Finset (Fin n))) :
      IntervalIntegrable (fun p : ℝ => ∑ S ∈ T, biasedFourierCoeff p (boolReal f) S ^ 2)
        volume lam (1 - lam) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert S T hST ih => simp_rw [Finset.sum_insert hST]; exact (hint_fhat S).add ih
  -- For each `i ∈ A`, `∫_{lam}^{1 - lam} ∑_{S ∋ i, |S| ≤ d} f̂^{(p)}(S)^2 dp ≥ Δ`.
  have hlow_i (i : Fin n) (hi : i ∈ A) :
      Δ ≤ ∫ p in lam..(1 - lam),
        ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 := by
    have hinf_sh := (Finset.mem_filter.1 hi).2
    rw [shapleyInfluence_eq_integral_biasedInfluence] at hinf_sh
    have hci := continuous_biasedInfluence_bool f i
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
      (hci.intervalIntegrable (μ := volume) 0 lam)
      (hci.intervalIntegrable (μ := volume) lam 1)).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
      (hci.intervalIntegrable (μ := volume) lam (1 - lam))
      (hci.intervalIntegrable (μ := volume) (1 - lam) 1)).symm
    rw [hsp1, hsp2] at hinf_sh
    have hL : ∫ p in (0 : ℝ)..lam, biasedInfluence p (boolReal f) i ≤ lam := by
      calc _ ≤ ∫ _p in (0 : ℝ)..lam, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hlam0.le (hci.intervalIntegrable 0 lam)
              intervalIntegrable_const fun p hp =>
                biasedInfluence_le_one_of_bool hp.1 (hp.2.trans (by linarith)) f i
        _ = lam := by simp
    have hR : ∫ p in (1 - lam)..1, biasedInfluence p (boolReal f) i ≤ lam := by
      calc _ ≤ ∫ _p in (1 - lam)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hci.intervalIntegrable (1 - lam) 1)
              intervalIntegrable_const fun p hp =>
                biasedInfluence_le_one_of_bool (by linarith [hp.1]) hp.2 f i
        _ = lam := by simp [sub_sub_cancel]
    have hlam_le : lam ≤ δ / 4 := min_le_right _ _
    have hmid_inf : δ / 2 ≤ ∫ p in lam..(1 - lam), biasedInfluence p (boolReal f) i := by linarith
    have hpt (p : ℝ) (hp : p ∈ Set.Icc lam (1 - lam)) :
        lam * (1 - lam) * (biasedInfluence p (boolReal f) i - δ / 4) ≤
          ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 := by
      have hp0 : 0 < p := lt_of_lt_of_le hlam0 hp.1
      have hp1 : p < 1 := lt_of_le_of_lt hp.2 (by linarith)
      have hpp_ge : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith [hp.1, hp.2]
      have hpp_pos : 0 < p * (1 - p) := lt_of_lt_of_le hpp_lam hpp_ge
      have hinf_eq := biasedInfluence_eq_sum_fourierCoeff_sq (f := boolReal f) hp0 hp1 i
      have hsum_ge : lam * (1 - lam) * biasedInfluence p (boolReal f) i ≤
          ∑ S with i ∈ S, biasedFourierCoeff p (boolReal f) S ^ 2 := by
        rw [hinf_eq, inv_mul_eq_div, mul_div_assoc']
        calc (lam * (1 - lam) * ∑ S with i ∈ S, biasedFourierCoeff p (boolReal f) S ^ 2) /
              (p * (1 - p))
            ≤ (p * (1 - p) * ∑ S with i ∈ S, biasedFourierCoeff p (boolReal f) S ^ 2) /
              (p * (1 - p)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpp_ge (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                hpp_pos.le
          _ = ∑ S with i ∈ S, biasedFourierCoeff p (boolReal f) S ^ 2 :=
              mul_div_cancel_left₀ _ hpp_pos.ne'
      have hsplit : ∑ S with i ∈ S, biasedFourierCoeff p (boolReal f) S ^ 2 =
          (∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2) +
          ∑ S with i ∈ S ∧ d < S.card, biasedFourierCoeff p (boolReal f) S ^ 2 := by
        have hdisj : Disjoint (Finset.univ.filter fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ d)
            (Finset.univ.filter fun S : Finset (Fin n) => i ∈ S ∧ d < S.card) := by
          rw [Finset.disjoint_filter]; intro S _ h1 h2; omega
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => (le_or_gt S.card d).imp (fun h1 => ⟨h, h1⟩) (fun h2 => ⟨h, h2⟩),
          fun h => h.elim And.left And.left⟩
      have htail : ∑ S with i ∈ S ∧ d < S.card, biasedFourierCoeff p (boolReal f) S ^ 2 ≤ Δ :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ S, (Finset.mem_filter.1 hS).2.2⟩)
          fun _ _ _ => sq_nonneg _).trans
          (hd (by linarith [hp.1]) (by linarith [hp.2]) f hf)
      dsimp only [Δ] at htail; linarith
    have hint_rhs : IntervalIntegrable (fun p : ℝ =>
        ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2)
        volume lam (1 - lam) := hint_sum_S _
    have hint_lhs : IntervalIntegrable (fun p : ℝ =>
        lam * (1 - lam) * (biasedInfluence p (boolReal f) i - δ / 4)) volume lam (1 - lam) :=
      ((hci.intervalIntegrable lam (1 - lam)).sub intervalIntegrable_const).const_mul _
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hci.intervalIntegrable lam (1 - lam)) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h12 : (1 - lam - lam) * (δ / 4) ≤ δ / 4 := by
      have : 1 - lam - lam ≤ 1 := by linarith
      nlinarith
    have hge : Δ ≤ lam * (1 - lam) *
        ((∫ p in lam..(1 - lam), biasedInfluence p (boolReal f) i) -
          (1 - lam - lam) * (δ / 4)) := by
      dsimp only [Δ]; nlinarith
    exact hge.trans hmono
  -- Sum over `i ∈ A` and exchange sum with integral.
  have hint_sum_A : ∀ B : Finset (Fin n),
      IntervalIntegrable (fun p : ℝ => ∑ i ∈ B,
        ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2)
        volume lam (1 - lam) := fun B => by
    induction B using Finset.induction_on with
    | empty => simp
    | insert i B hi ih => simp_rw [Finset.sum_insert hi]; exact (hint_sum_S _).add ih
  have hsum_int_A : ∀ B : Finset (Fin n),
      ∑ i ∈ B, ∫ p in lam..(1 - lam),
          ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 =
        ∫ p in lam..(1 - lam), ∑ i ∈ B,
          ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 := fun B => by
    induction B using Finset.induction_on with
    | empty => simp
    | insert i B hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [ih, ← intervalIntegral.integral_add (hint_sum_S _) (hint_sum_A B)]
  have hsum_le : (A.card : ℝ) * Δ ≤ (d : ℝ) := by
    calc (A.card : ℝ) * Δ
        = ∑ _i ∈ A, Δ := by simp
      _ ≤ ∑ i ∈ A, ∫ p in lam..(1 - lam),
            ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 :=
          Finset.sum_le_sum fun i hi => hlow_i i hi
      _ = ∫ p in lam..(1 - lam), ∑ i ∈ A,
            ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 := hsum_int_A A
      _ ≤ ∫ _p in lam..(1 - lam), (d : ℝ) := by
          refine intervalIntegral.integral_mono_on (by linarith) (hint_sum_A A)
            intervalIntegrable_const fun p hp => ?_
          have hp0 : 0 < p := lt_of_lt_of_le hlam0 hp.1
          have hp1 : p < 1 := lt_of_le_of_lt hp.2 (by linarith)
          calc ∑ i ∈ A, ∑ S with i ∈ S ∧ S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2
              ≤ ∑ i : Fin n, ∑ S with i ∈ S ∧ S.card ≤ d,
                  biasedFourierCoeff p (boolReal f) S ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            _ = ∑ S with S.card ≤ d, (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
                simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun S _ => ?_
                by_cases hSd : S.card ≤ d
                · simp only [hSd, and_true, ↓reduceIte, ← Finset.sum_filter]
                  have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by ext i; simp
                  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
                · simp [hSd]
            _ ≤ ∑ S with S.card ≤ d, (d : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 :=
                Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (Finset.mem_filter.1 hS).2) (sq_nonneg _)
            _ = (d : ℝ) * ∑ S with S.card ≤ d, biasedFourierCoeff p (boolReal f) S ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left
                  ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
                    (sum_biasedFourierCoeff_sq_le_one hp0 hp1 f)) (Nat.cast_nonneg d)
            _ = (d : ℝ) := mul_one _
      _ = (1 - 2 * lam) * (d : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 1 * (d : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)
      _ = (d : ℝ) := one_mul _
  exact Nat.le_floor ((le_div_iff₀ hΔ).2 hsum_le)

/-- **Theorem 4.6** (`polynomials/s.hardness-over-shapley.tex:3-9`):
assuming the Rich 2-to-1 Conjecture, if `(𝒜, ℬ)` is a Polynomial Threshold PCSP template such
that for some `δ > 0` every polymorphism has a coordinate of Shapley influence `≥ δ`, then
`PCSP(𝒜, ℬ)` is NP-hard. -/
theorem hardness_for_ptfs_over_shapley {sig : List ℕ}
    (𝒜 ℬ : RelStruct Bool sig) (hAB : HasHom 𝒜 ℬ)
    (hPTF : IsPTFPCSP 𝒜 ℬ) (hRich : Rich2To1Conjecture)
    {δ : ℝ} (hδ : 0 < δ)
    (hinf : ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool), (Pol 𝒜 ℬ).mem hn f →
      ∃ i : Fin n, δ ≤ shapleyInfluence (boolReal f) i) :
    PromiseProblem.NPHard (FinRelInstance.encoding sig) (PCSP 𝒜 ℬ hAB) := by
  obtain ⟨k, hk, hM⟩ := hPTF
  refine pcsp_npHard_of_randomTwoToOneCondition 𝒜 ℬ hAB hRich ?_
  obtain ⟨N₁, γ, τ₀, hγ, hτ0, hpres⟩ := shapley_influence_preservation hδ
  obtain ⟨N₂, hsublin⟩ := ptfs_have_small_total_shapley hk hγ
  let N : ℕ := max N₁ N₂
  let τ : ℝ := min (min τ₀ δ) 1
  have hτ_pos : 0 < τ := lt_min (lt_min hτ0 hδ) zero_lt_one
  have hτ_le1 : τ ≤ 1 := min_le_right _ _
  have hτ_leτ0 : τ ≤ τ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hτ_leδ : τ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨C₀, hC0⟩ := constant_number_of_influential_coordinates_shapley_ptfs hτ_pos hk
  let C : ℕ := max C₀ N
  let Sel : ∀ {n : ℕ}, 0 < n → ((Fin n → Bool) → Bool) → Finset (Fin n) :=
    fun {n} _ f =>
      if N ≤ n then Finset.univ.filter fun i : Fin n => τ ≤ shapleyInfluence (boolReal f) i
      else Finset.univ
  refine ⟨C, τ, Sel, hτ_pos, ?_, ?_⟩
  · intro n hn f hf
    dsimp only [Sel]
    split_ifs with hN
    · exact (hC0 f (hM hn f hf)).trans (le_max_left _ _)
    · simp only [Finset.card_univ, Fintype.card_fin]
      exact (le_of_lt (not_le.1 hN)).trans (le_max_right _ _)
  · intro n hn f hf
    by_cases hN : N ≤ 2 * n
    · obtain ⟨i, hi⟩ := hinf (by omega) f hf
      have hi_sel : i ∈ Sel (by omega) f := by
        simp only [Sel, hN, ↓reduceIte]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hτ_leδ.trans hi⟩
      have htot := hsublin ((le_max_right N₁ N₂).trans hN) f (hM (by omega) f hf)
      have hp_res := hpres n ((le_max_left N₁ N₂).trans hN) f htot i hi
      refine hτ_leτ0.trans (hp_res.trans ?_)
      have hcard_pos : (0 : ℝ) < ((twoToOneMaps n).card : ℝ) :=
        Nat.cast_pos.2 (twoToOneMaps_nonempty n).card_pos
      refine div_le_div_of_nonneg_right ?_ hcard_pos.le
      exact_mod_cast Finset.card_le_card fun π hπ => by
        have hπ1 := (Finset.mem_filter.1 hπ).1
        have hπ2 := (Finset.mem_filter.1 hπ).2
        refine Finset.mem_filter.2 ⟨hπ1, ?_⟩
        refine ⟨π i, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem π hi_sel, ?_⟩⟩
        dsimp only [Sel]
        split_ifs with hNn
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ_leτ0.trans hπ2⟩
        · exact Finset.mem_univ _
    · have hnN : ¬ N ≤ n := by omega
      have hall : ((twoToOneMaps n).filter fun π =>
          ((Sel (by omega) f).image π ∩ Sel hn (minor f π)).Nonempty) =
          twoToOneMaps n := by
        ext π; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        obtain ⟨i, hi⟩ := hinf (by omega) f hf
        have hi_sel : i ∈ Sel (by omega) f := by simp [Sel, hN]
        refine ⟨π i, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem π hi_sel, ?_⟩⟩
        simp [Sel, hnN]
      rw [hall, div_self (Nat.cast_pos.2 (twoToOneMaps_nonempty n).card_pos).ne']
      exact hτ_le1

end Papers.arxiv_2604_22742
