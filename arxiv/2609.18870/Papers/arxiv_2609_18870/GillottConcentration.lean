module

/-
Source paper attribution (adapted work):
- Title: A non-trivial bound for 3AP-intersecting families
- Author: Peter Keevash
- Source: arXiv:2609.18870v1, https://arxiv.org/abs/2609.18870
- Copyright: Copyright © 2026 Peter Keevash (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as is", without warranties or conditions of any kind
  (see Section 5 of CC BY 4.0).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
  from the source preprint above.
- Non-endorsement: Nothing in this formalization constitutes or implies endorsement by the
  licensor or original author.
-/

public import Papers.arxiv_2609_18870.Preliminaries

/-!
# Gillott's Inhomogeneous Bernoulli Concentration Inequality on $\mathbb{F}_2^\iota$

This module formalizes and proves the inhomogeneous Bernoulli concentration inequality on finite
Boolean cubes $\mathbb{F}_2^\iota$ (`ι → ZMod 2`) used in Peter Keevash, *A non-trivial bound for
3AP-intersecting families* (`arXiv:2609.18870v1`), following Gillott's two-point cubic potential
induction:

1. **Good-shift locus `Papers.arxiv_2609_18870.gillottGoodFinset`**:
   for a parameter budget $K \in \mathbb{R}$ and a family $F \subseteq \mathbb{F}_2^\iota$,
   `gillottGoodFinset K F` consists of all $x \in \mathbb{F}_2^\iota$ admitting an inhomogeneous
   Bernoulli profile $p : \iota \to [0, 1]$ with $\sum_{i \in \iota} p_i^2 \le K$ and
   $\mathbb{P}_p(x + Y_p \in F) > K^{3/2}$.
2. **Quantitative and asymptotic concentration bounds**:
   for every $0 < K \le 1/16$, any $F \subseteq \mathbb{F}_2^\iota$ of density at least
   $1/2 - K/20$ satisfies $|`gillottGoodFinset K F`| \ge (1/2 + K/20) 2^{|\iota|}$
   (`card_gillottGoodFinset_ge_of_le_one_sixteenth` and
   `cubeUniformMeasure_gillottGoodFinset_ge_of_le_one_sixteenth`), yielding both the explicit
   existential forms (`exists_eta_gillott_concentration`,
   `exists_eta_lt_quarter_gillott_concentration_fintype`) and the right-neighborhood filter
   formulation as $K \to 0^+$ (`eventually_exists_eta_gillott_concentration`), together with a
   concrete dictatorship benchmark on $\mathbb{F}_2^2$
   (`exists_dictatorship_gillottGoodFinset_witness`).

## Main declarations

- `Papers.arxiv_2609_18870.gillottGoodFinset`, `Papers.arxiv_2609_18870.gillottGoodFinset_def`,
  `Papers.arxiv_2609_18870.mem_gillottGoodFinset_iff`
- `Papers.arxiv_2609_18870.gillottGoodFinset_empty`,
  `Papers.arxiv_2609_18870.gillottGoodFinset_mono`,
  `Papers.arxiv_2609_18870.subset_gillottGoodFinset_of_nonneg_of_lt_one`
- `Papers.arxiv_2609_18870.card_gillottGoodFinset_ge_of_le_one_sixteenth`,
  `Papers.arxiv_2609_18870.cubeUniformMeasure_gillottGoodFinset_ge_of_le_one_sixteenth`
- `Papers.arxiv_2609_18870.exists_eta_gillott_concentration`,
  `Papers.arxiv_2609_18870.exists_eta_lt_quarter_gillott_concentration_fintype`,
  `Papers.arxiv_2609_18870.eventually_exists_eta_gillott_concentration`
- `Papers.arxiv_2609_18870.exists_dictatorship_gillottGoodFinset_witness`

## Source correspondence

All source citations refer to `3APint.tex` (`arXiv:2609.18870v1`):

- Section 2, Lemma 2.1 (Gillott's inhomogeneous Bernoulli concentration inequality on
  $\mathbb{F}_2^m$):
  `Papers.arxiv_2609_18870.gillottGoodFinset`,
  `Papers.arxiv_2609_18870.card_gillottGoodFinset_ge_of_le_one_sixteenth`,
  `Papers.arxiv_2609_18870.cubeUniformMeasure_gillottGoodFinset_ge_of_le_one_sixteenth`,
  `Papers.arxiv_2609_18870.exists_eta_gillott_concentration`,
  `Papers.arxiv_2609_18870.exists_eta_lt_quarter_gillott_concentration_fintype`,
  `Papers.arxiv_2609_18870.eventually_exists_eta_gillott_concentration`.
-/

public section

namespace Papers.arxiv_2609_18870

open Finset MeasureTheory ProbabilityTheory unitInterval

/-! ### Good-shift finset `gillottGoodFinset` and basic API -/

section DefsAndBasicAPI

/-- The finite subset of points `x : ι → ZMod 2` from which an inhomogeneous Bernoulli shift
`x + boolToZModTwo ω` lands in `F` with probability strictly exceeding `K ^ (3 / 2)` under some
parameter profile `p : ι → unitInterval` satisfying `∑ i, (p i : ℝ) ^ 2 ≤ K`. -/
noncomputable def gillottGoodFinset {ι : Type*} [Fintype ι] (K : ℝ)
    (F : Finset (ι → ZMod 2)) : Finset (ι → ZMod 2) :=
  (Set.toFinite {x : ι → ZMod 2 |
    ∃ p : ι → unitInterval,
      (∑ i : ι, (p i : ℝ) ^ 2 ≤ K) ∧
        K ^ ((3 : ℝ) / 2) <
          (bernoulliProdMeasure p).real
            {ω : ι → Bool | x + boolToZModTwo ω ∈ F}}).toFinset

/-- Definitional unfolding of `gillottGoodFinset`. -/
lemma gillottGoodFinset_def {ι : Type*} [Fintype ι] (K : ℝ)
    (F : Finset (ι → ZMod 2)) :
    gillottGoodFinset K F =
      (Set.toFinite {x : ι → ZMod 2 |
        ∃ p : ι → unitInterval,
          (∑ i : ι, (p i : ℝ) ^ 2 ≤ K) ∧
            K ^ ((3 : ℝ) / 2) <
              (bernoulliProdMeasure p).real
                {ω : ι → Bool | x + boolToZModTwo ω ∈ F}}).toFinset := by
  rfl

@[simp, grind =]
lemma mem_gillottGoodFinset_iff {ι : Type*} [Fintype ι] {K : ℝ}
    {F : Finset (ι → ZMod 2)} {x : ι → ZMod 2} :
    x ∈ gillottGoodFinset K F ↔
      ∃ p : ι → unitInterval,
        (∑ i : ι, (p i : ℝ) ^ 2 ≤ K) ∧
          K ^ ((3 : ℝ) / 2) <
            (bernoulliProdMeasure p).real
              {ω : ι → Bool | x + boolToZModTwo ω ∈ F} := by
  rw [gillottGoodFinset_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- For `0 ≤ K`, the empty family has no good inhomogeneous Bernoulli shift points. -/
@[simp]
theorem gillottGoodFinset_empty {ι : Type*} [Fintype ι] {K : ℝ} (hK : 0 ≤ K) :
    gillottGoodFinset K (∅ : Finset (ι → ZMod 2)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases mem_gillottGoodFinset_iff.mp hx with ⟨p, _, hprob⟩
  have hempty : {ω : ι → Bool | x + boolToZModTwo ω ∈ (∅ : Finset (ι → ZMod 2))} = ∅ := by
    ext ω
    simp
  rw [hempty, measureReal_empty] at hprob
  exact (Real.rpow_nonneg hK ((3 : ℝ) / 2)).not_gt hprob

/-- Monotonicity of `gillottGoodFinset K` with respect to set inclusion in `F`. -/
theorem gillottGoodFinset_mono {ι : Type*} [Fintype ι] (K : ℝ)
    {F G : Finset (ι → ZMod 2)} (hFG : F ⊆ G) :
    gillottGoodFinset K F ⊆ gillottGoodFinset K G := by
  intro x hx
  rcases mem_gillottGoodFinset_iff.mp hx with ⟨p, hpK, hprob⟩
  refine mem_gillottGoodFinset_iff.mpr ⟨p, hpK, hprob.trans_le (measureReal_mono ?_)⟩
  intro ω hω
  exact hFG hω

/-- For `0 ≤ K < 1`, every point of `F` already belongs to `gillottGoodFinset K F`, witnessed by
the identically zero Bernoulli parameter profile `p = 0`. -/
theorem subset_gillottGoodFinset_of_nonneg_of_lt_one {ι : Type*} [Fintype ι] {K : ℝ}
    (hK₀ : 0 ≤ K) (hK₁ : K < 1) (F : Finset (ι → ZMod 2)) :
    F ⊆ gillottGoodFinset K F := by
  intro x hx
  rw [mem_gillottGoodFinset_iff]
  refine ⟨0, by simp [hK₀], ?_⟩
  have hzero_shift : x + boolToZModTwo (fun _ : ι ↦ false) = x := by
    ext i
    simp [boolToZModTwo_apply]
  have hprob_eq_one :
      (bernoulliProdMeasure (0 : ι → unitInterval)).real
          {ω : ι → Bool | x + boolToZModTwo ω ∈ F} = 1 := by
    rw [bernoulliProdMeasure_zero, measureReal_def, Measure.dirac_apply_of_mem]
    · simp
    · simp [hzero_shift, hx]
  rw [hprob_eq_one]
  exact Real.rpow_lt_one hK₀ hK₁ (by norm_num)

end DefsAndBasicAPI

/-! ### Private cubic potential and two-point induction helpers -/

section PrivatePotentialInduction

private noncomputable def gillottU (δ μ : ℝ) : ℝ :=
  max 0 ((μ - δ) / (1 - δ))

private noncomputable def gillottPsi (δ μ L : ℝ) : ℝ :=
  gillottU δ μ + L * gillottU δ μ * (1 - gillottU δ μ)

private lemma gillottU_nonneg (δ μ : ℝ) : 0 ≤ gillottU δ μ :=
  le_max_left 0 _

private lemma gillottU_le_one {δ μ : ℝ} (hδ₁ : δ < 1) (hμ₁ : μ ≤ 1) :
    gillottU δ μ ≤ 1 := by
  refine max_le zero_le_one ?_
  rw [div_le_one (by linarith)]
  linarith

private lemma gillottU_eq_zero_of_le {δ μ : ℝ} (hδ₁ : δ < 1) (hμ : μ ≤ δ) :
    gillottU δ μ = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma gillottU_eq_div_of_le {δ μ : ℝ} (hδ₁ : δ < 1) (hμ : δ ≤ μ) :
    gillottU δ μ = (μ - δ) / (1 - δ) :=
  max_eq_right (div_nonneg (by linarith) (by linarith))

private lemma gillottU_mono {δ : ℝ} (hδ₁ : δ < 1) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    gillottU δ μ₁ ≤ gillottU δ μ₂ :=
  max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith))

private lemma gillottPsi_nonneg {δ μ L : ℝ} (hδ₁ : δ < 1) (hμ₁ : μ ≤ 1) (hL₀ : 0 ≤ L) :
    0 ≤ gillottPsi δ μ L := by
  have hu₀ : 0 ≤ gillottU δ μ := gillottU_nonneg δ μ
  have hu₁ : gillottU δ μ ≤ 1 := gillottU_le_one hδ₁ hμ₁
  have h1u : 0 ≤ 1 - gillottU δ μ := by linarith
  dsimp [gillottPsi]
  positivity

private lemma gillottPsi_eq_zero_of_le {δ μ L : ℝ} (hδ₁ : δ < 1) (hμ : μ ≤ δ) :
    gillottPsi δ μ L = 0 := by
  simp [gillottPsi, gillottU_eq_zero_of_le hδ₁ hμ]

private lemma gillottPsi_le_one {δ μ L : ℝ} (hδ₁ : δ < 1) (hμ₁ : μ ≤ 1)
    (hL₁ : L ≤ 1) :
    gillottPsi δ μ L ≤ 1 := by
  let u := gillottU δ μ
  have hu₀ : 0 ≤ u := gillottU_nonneg δ μ
  have hu₁ : u ≤ 1 := gillottU_le_one hδ₁ hμ₁
  have hLu : L * u ≤ 1 := (mul_le_mul_of_nonneg_right hL₁ hu₀).trans (by linarith)
  have hfactor : 1 - gillottPsi δ μ L = (1 - u) * (1 - L * u) := by
    dsimp [gillottPsi, u]
    ring
  have hnonneg : 0 ≤ (1 - u) * (1 - L * u) := mul_nonneg (by linarith) (by linarith)
  linarith

private lemma gillottPsi_mono {δ L : ℝ} (hδ₁ : δ < 1) (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (hμ₂ : μ₂ ≤ 1) :
    gillottPsi δ μ₁ L ≤ gillottPsi δ μ₂ L := by
  let u₁ := gillottU δ μ₁
  let u₂ := gillottU δ μ₂
  have hu_le : u₁ ≤ u₂ := gillottU_mono hδ₁ hμ
  have hu₂_le : u₂ ≤ 1 := gillottU_le_one hδ₁ hμ₂
  have hu₁_le : u₁ ≤ 1 := hu_le.trans hu₂_le
  have hdiff :
      gillottPsi δ μ₂ L - gillottPsi δ μ₁ L =
        (u₂ - u₁) * ((1 - L) + L * (2 - u₁ - u₂)) := by
    dsimp [gillottPsi, u₁, u₂]
    ring
  have h1 : 0 ≤ u₂ - u₁ := by linarith
  have h2 : 0 ≤ 1 - L := by linarith
  have h3 : 0 ≤ 2 - u₁ - u₂ := by linarith
  have hnonneg : 0 ≤ (u₂ - u₁) * ((1 - L) + L * (2 - u₁ - u₂)) := by positivity
  linarith

private lemma gillottPsi_two_point_of_le {δ μ₀ μ₁ L : ℝ} (hδ₁ : δ < 1)
    (hμ₀₁ : μ₀ ≤ μ₁) (hμ₁ : μ₁ ≤ 1) (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1 / 16) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q ^ 2 ≤ L ∧
      2 * gillottPsi δ ((μ₀ + μ₁) / 2) L ≤
        gillottPsi δ ((1 - q) * μ₀ + q * μ₁) (L - q ^ 2) + gillottPsi δ μ₁ L := by
  have h1δ : 0 < 1 - δ := by linarith
  by_cases havg : (μ₀ + μ₁) / 2 ≤ δ
  · refine ⟨0, le_rfl, zero_le_one, by simpa using hL₀, ?_⟩
    rw [gillottPsi_eq_zero_of_le hδ₁ havg]
    have h0 : 0 ≤ gillottPsi δ μ₀ L := gillottPsi_nonneg hδ₁ (hμ₀₁.trans hμ₁) hL₀
    have h1 : 0 ≤ gillottPsi δ μ₁ L := gillottPsi_nonneg hδ₁ hμ₁ hL₀
    simp only [sub_zero, one_mul, zero_mul, add_zero, sq, mul_zero]
    linarith
  · push Not at havg
    by_cases hμ₀δ : δ ≤ μ₀
    · let u₀ := (μ₀ - δ) / (1 - δ)
      let u₁ := (μ₁ - δ) / (1 - δ)
      let m := (u₀ + u₁) / 2
      let d := (u₁ - u₀) / 2
      let q := L * (u₁ - u₀)
      have hu₀₁ : u₀ ≤ u₁ := div_le_div_of_nonneg_right (by linarith) h1δ.le
      have hd₀ : 0 ≤ d := by dsimp [d]; linarith
      have hu₀_nonneg : 0 ≤ u₀ := div_nonneg (by linarith) h1δ.le
      have hu₁_le_one : u₁ ≤ 1 := (div_le_one h1δ).mpr (by linarith)
      have hm_le_one : m ≤ 1 := by dsimp [m]; linarith
      have hq₀ : 0 ≤ q := mul_nonneg hL₀ (by linarith)
      have hqL : q ≤ L := by dsimp [q]; nlinarith
      have hq₁ : q ≤ 1 := by linarith
      have hq_sq : q ^ 2 ≤ L := by nlinarith
      refine ⟨q, hq₀, hq₁, hq_sq, ?_⟩
      have hconv_ge : δ ≤ (1 - q) * μ₀ + q * μ₁ := by nlinarith
      have hU_conv :
          gillottU δ ((1 - q) * μ₀ + q * μ₁) = (1 - q) * u₀ + q * u₁ := by
        rw [gillottU_eq_div_of_le hδ₁ hconv_ge]
        dsimp [u₀, u₁]
        ring
      have hU_avg : gillottU δ ((μ₀ + μ₁) / 2) = m := by
        rw [gillottU_eq_div_of_le hδ₁ havg.le]
        dsimp [m, u₀, u₁]
        ring
      have hU₁ : gillottU δ μ₁ = u₁ := gillottU_eq_div_of_le hδ₁ (hμ₀δ.trans hμ₀₁)
      let u₀' := (1 - q) * u₀ + q * u₁
      have h_id :
          gillottPsi δ ((1 - q) * μ₀ + q * μ₁) (L - q ^ 2) + gillottPsi δ μ₁ L -
              2 * gillottPsi δ ((μ₀ + μ₁) / 2) L =
            L * (2 - 5 * L) * d ^ 2 + 8 * L ^ 2 * (1 - m) * d ^ 2 +
              4 * L * q * (1 - q) * d ^ 2 + q ^ 2 * (u₀' - 1 / 2) ^ 2 := by
        simp only [gillottPsi, hU_conv, hU₁, hU_avg]
        dsimp [u₀', q, m, d]
        ring
      have hterm1 : 0 ≤ L * (2 - 5 * L) * d ^ 2 :=
        mul_nonneg (mul_nonneg hL₀ (by linarith)) (sq_nonneg d)
      have hterm2 : 0 ≤ 8 * L ^ 2 * (1 - m) * d ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg d)
      have hterm3 : 0 ≤ 4 * L * q * (1 - q) * d ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hq₀) (by linarith)) (sq_nonneg d)
      have hterm4 : 0 ≤ q ^ 2 * (u₀' - 1 / 2) ^ 2 := by positivity
      linarith
    · push Not at hμ₀δ
      have hδμ₁ : δ < μ₁ := by linarith
      let u₁ := (μ₁ - δ) / (1 - δ)
      let u := ((μ₀ + μ₁) / 2 - δ) / (1 - δ)
      let s := (δ - μ₀) / (1 - δ)
      have hu₁_pos : 0 < u₁ := div_pos (by linarith) h1δ
      have hu₁_le_one : u₁ ≤ 1 := (div_le_one h1δ).mpr (by linarith)
      have hs_pos : 0 < s := div_pos (by linarith) h1δ
      have hu_eq : u = (u₁ - s) / 2 := by
        dsimp [u, u₁, s]
        ring
      have hU₁ : gillottU δ μ₁ = u₁ := gillottU_eq_div_of_le hδ₁ hδμ₁.le
      have hU_avg : gillottU δ ((μ₀ + μ₁) / 2) = u := gillottU_eq_div_of_le hδ₁ havg.le
      have hbase_diff :
          gillottPsi δ μ₁ L - 2 * gillottPsi δ ((μ₀ + μ₁) / 2) L =
            (s - (1 / 2) * L * u₁ ^ 2) + L * s * (1 - u₁) + (1 / 2) * L * s ^ 2 := by
        simp only [gillottPsi, hU₁, hU_avg, hu_eq]
        ring
      have hextra_nonneg : 0 ≤ L * s * (1 - u₁) + (1 / 2) * L * s ^ 2 :=
        add_nonneg (mul_nonneg (mul_nonneg hL₀ hs_pos.le) (by linarith)) (by positivity)
      by_cases hsub : (1 / 2) * L * u₁ ^ 2 ≤ s
      · refine ⟨0, le_rfl, zero_le_one, by simpa using hL₀, ?_⟩
        simp only [sub_zero, one_mul, zero_mul, add_zero, sq, mul_zero]
        rw [gillottPsi_eq_zero_of_le hδ₁ hμ₀δ.le, zero_add]
        linarith
      · push Not at hsub
        let q := L * u₁
        have hq₀ : 0 ≤ q := mul_nonneg hL₀ hu₁_pos.le
        have hqL : q ≤ L := by dsimp [q]; nlinarith
        have hq₁ : q ≤ 1 := by linarith
        have hq_sq : q ^ 2 ≤ L := by nlinarith
        refine ⟨q, hq₀, hq₁, hq_sq, ?_⟩
        have hdiv_conv :
            (((1 - q) * μ₀ + q * μ₁) - δ) / (1 - δ) = L * u₁ ^ 2 - s + s * L * u₁ := by
          dsimp [q, s, u₁]
          ring
        have hconv_pos : 0 < (((1 - q) * μ₀ + q * μ₁) - δ) / (1 - δ) := by
          rw [hdiv_conv]
          have hsu : 0 ≤ s * L * u₁ := mul_nonneg (mul_nonneg hs_pos.le hL₀) hu₁_pos.le
          nlinarith
        have hU_conv :
            gillottU δ ((1 - q) * μ₀ + q * μ₁) = L * u₁ ^ 2 - s + s * L * u₁ := by
          unfold gillottU
          rw [max_eq_right hconv_pos.le, hdiv_conv]
        have hconv_le_one : (1 - q) * μ₀ + q * μ₁ ≤ 1 := by nlinarith
        have hu₀'_le_one : gillottU δ ((1 - q) * μ₀ + q * μ₁) ≤ 1 :=
          gillottU_le_one hδ₁ hconv_le_one
        have hpsi_conv_ge :
            L * u₁ ^ 2 - s + s * L * u₁ ≤
              gillottPsi δ ((1 - q) * μ₀ + q * μ₁) (L - q ^ 2) := by
          dsimp [gillottPsi]
          have hquad_nonneg :
              0 ≤ (L - q ^ 2) * gillottU δ ((1 - q) * μ₀ + q * μ₁) *
                (1 - gillottU δ ((1 - q) * μ₀ + q * μ₁)) :=
            mul_nonneg
              (mul_nonneg (by linarith) (gillottU_nonneg _ _))
              (by linarith)
          linarith
        have hsu : 0 ≤ s * L * u₁ := mul_nonneg (mul_nonneg hs_pos.le hL₀) hu₁_pos.le
        nlinarith

private lemma gillottPsi_two_point {δ μ₀ μ₁ L : ℝ} (hδ₁ : δ < 1)
    (hμ₀_le : μ₀ ≤ 1) (hμ₁_le : μ₁ ≤ 1) (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1 / 16) :
    ∃ q₀ q₁ : ℝ, 0 ≤ q₀ ∧ q₀ ≤ 1 ∧ 0 ≤ q₁ ∧ q₁ ≤ 1 ∧ q₀ ^ 2 ≤ L ∧ q₁ ^ 2 ≤ L ∧
      2 * gillottPsi δ ((μ₀ + μ₁) / 2) L ≤
        gillottPsi δ ((1 - q₀) * μ₀ + q₀ * μ₁) (L - q₀ ^ 2) +
          gillottPsi δ ((1 - q₁) * μ₁ + q₁ * μ₀) (L - q₁ ^ 2) := by
  rcases le_total μ₀ μ₁ with hle | hge
  · rcases gillottPsi_two_point_of_le hδ₁ hle hμ₁_le hL₀ hL₁ with ⟨q, hq₀, hq₁, hq_sq, hineq⟩
    refine ⟨q, 0, hq₀, hq₁, le_rfl, zero_le_one, hq_sq, by simpa using hL₀, ?_⟩
    simpa using hineq
  · rcases gillottPsi_two_point_of_le hδ₁ hge hμ₀_le hL₀ hL₁ with ⟨q, hq₀, hq₁, hq_sq, hineq⟩
    refine ⟨0, q, le_rfl, zero_le_one, hq₀, hq₁, by simpa using hL₀, hq_sq, ?_⟩
    have hcomm : (μ₁ + μ₀) / 2 = (μ₀ + μ₁) / 2 := by ring
    rw [hcomm] at hineq
    simpa [add_comm] using hineq

private lemma gillottPsi_target_ge {K μ : ℝ} (hK₀ : 0 < K) (hK₁ : K ≤ 1 / 16)
    (hμ₀ : 1 / 2 - K / 20 ≤ μ) (hμ₁ : μ ≤ 1) :
    1 / 2 + K / 20 ≤ gillottPsi (K ^ ((3 : ℝ) / 2)) μ K := by
  let δ := K ^ ((3 : ℝ) / 2)
  have hδ_eq : δ = K * Real.sqrt K := by
    dsimp [δ]
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hK₀, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsqrt_nonneg : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsqrt_sq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK₀.le
  have hsqrt_le : Real.sqrt K ≤ 1 / 4 := by nlinarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hK₀ _
  have hδ_le_quarter_K : δ ≤ K / 4 := by
    rw [hδ_eq]
    nlinarith
  have hδ₁ : δ < 1 := by linarith
  have hmono :
      gillottPsi δ (1 / 2 - K / 20) K ≤ gillottPsi δ μ K :=
    gillottPsi_mono hδ₁ hK₀.le (by linarith) hμ₀ hμ₁
  let v : ℝ := 1 / 2 - (9 / 50) * K
  have hv_le_u : v ≤ gillottU δ (1 / 2 - K / 20) := by
    refine le_trans ?_ (le_max_right 0 _)
    rw [le_div_iff₀ (by linarith)]
    dsimp [v]
    nlinarith
  have hv_nonneg : 0 ≤ v := by dsimp [v]; linarith
  have hu_le_one : gillottU δ (1 / 2 - K / 20) ≤ 1 :=
    gillottU_le_one hδ₁ (by linarith)
  have hv_psi :
      v + K * v * (1 - v) ≤ gillottPsi δ (1 / 2 - K / 20) K := by
    let u := gillottU δ (1 / 2 - K / 20)
    have hdiff :
        gillottPsi δ (1 / 2 - K / 20) K - (v + K * v * (1 - v)) =
          (u - v) * ((1 - K) + K * (2 - v - u)) := by
      dsimp [gillottPsi, u]
      ring
    have hnonneg : 0 ≤ (u - v) * ((1 - K) + K * (2 - v - u)) :=
      mul_nonneg (by dsimp [u]; linarith)
        (add_nonneg (by linarith) (mul_nonneg hK₀.le (by dsimp [u, v]; linarith)))
    linarith
  have htarget : 1 / 2 + K / 20 ≤ v + K * v * (1 - v) := by
    have hid : v + K * v * (1 - v) - (1 / 2 + K / 20) = K * (1 / 50 - (81 / 2500) * K ^ 2) := by
      dsimp [v]
      ring
    have hKsq : K ^ 2 ≤ 1 / 256 := by nlinarith
    have hpos : 0 ≤ K * (1 / 50 - (81 / 2500) * K ^ 2) :=
      mul_nonneg hK₀.le (by linarith)
    linarith
  exact (htarget.trans hv_psi).trans hmono

/-! ### Finite induction on `Fin m → ZMod 2` -/

private def bernoulliWeight {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then (p i : ℝ) else 1 - (p i : ℝ)

private def shiftedBernoulliSum {m : ℕ} (p : Fin m → unitInterval)
    (f : (Fin m → ZMod 2) → ℝ) (x : Fin m → ZMod 2) : ℝ :=
  ∑ ω : Fin m → Bool, bernoulliWeight p ω * f (x + boolToZModTwo ω)

private noncomputable def gillottFuncGoodFinset {m : ℕ} (δ L : ℝ)
    (f : (Fin m → ZMod 2) → ℝ) : Finset (Fin m → ZMod 2) :=
  (Set.toFinite {x : Fin m → ZMod 2 |
    ∃ p : Fin m → unitInterval,
      (∑ i : Fin m, (p i : ℝ) ^ 2 ≤ L) ∧ δ < shiftedBernoulliSum p f x}).toFinset

private lemma mem_gillottFuncGoodFinset_iff {m : ℕ} {δ L : ℝ}
    {f : (Fin m → ZMod 2) → ℝ} {x : Fin m → ZMod 2} :
    x ∈ gillottFuncGoodFinset δ L f ↔
      ∃ p : Fin m → unitInterval,
        (∑ i : Fin m, (p i : ℝ) ^ 2 ≤ L) ∧ δ < shiftedBernoulliSum p f x := by
  rw [gillottFuncGoodFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private def finConsEquiv (m : ℕ) (β : Type*) : β × (Fin m → β) ≃ (Fin (m + 1) → β) where
  toFun z := @Fin.cons m (fun _ ↦ β) z.1 z.2
  invFun x := (x 0, Fin.tail x)
  left_inv z := by
    rcases z with ⟨a, y⟩
    ext i <;> simp [Fin.tail]
  right_inv := Fin.cons_self_tail

@[simp]
private lemma finConsEquiv_apply (m : ℕ) (β : Type*) (a : β) (y : Fin m → β) :
    finConsEquiv m β (a, y) = @Fin.cons m (fun _ ↦ β) a y :=
  rfl

private lemma sum_fin_succ_zmodTwo {m : ℕ} (g : (Fin (m + 1) → ZMod 2) → ℝ) :
    (∑ x : Fin (m + 1) → ZMod 2, g x) =
      (∑ y : Fin m → ZMod 2, g (Fin.cons 0 y)) +
        (∑ y : Fin m → ZMod 2, g (Fin.cons 1 y)) := by
  rw [← Equiv.sum_comp (finConsEquiv m (ZMod 2)), Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [finConsEquiv_apply]

private lemma shiftedBernoulliSum_cons {m : ℕ} (q : unitInterval) (p : Fin m → unitInterval)
    (f : (Fin (m + 1) → ZMod 2) → ℝ) (b : ZMod 2) (y : Fin m → ZMod 2) :
    shiftedBernoulliSum (Fin.cons q p) f (Fin.cons b y) =
      shiftedBernoulliSum p
        (fun z ↦ (1 - (q : ℝ)) * f (Fin.cons b z) + (q : ℝ) * f (Fin.cons (b + 1) z)) y := by
  unfold shiftedBernoulliSum
  rw [← Equiv.sum_comp (finConsEquiv m Bool), Fintype.sum_prod_type, Fintype.sum_bool]
  have hweight : ∀ (c : Bool) (ω : Fin m → Bool),
      bernoulliWeight (Fin.cons q p) (Fin.cons c ω) =
        (if c then (q : ℝ) else 1 - (q : ℝ)) * bernoulliWeight p ω := by
    intro c ω
    unfold bernoulliWeight
    rw [Fin.prod_univ_succ]
    simp
  have hshift : ∀ (c : Bool) (ω : Fin m → Bool),
      Fin.cons b y + boolToZModTwo (Fin.cons c ω) =
        Fin.cons (b + if c then 1 else 0) (y + boolToZModTwo ω) := by
    intro c ω
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [boolToZModTwo_apply]
    · intro j
      simp [boolToZModTwo_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [finConsEquiv_apply, finConsEquiv_apply, hweight, hweight, hshift, hshift]
  simp only [↓reduceIte, Bool.false_eq_true, add_zero]
  ring

private lemma card_cons_zero_one_le {m : ℕ} {s : Finset (Fin (m + 1) → ZMod 2)}
    {s₀ s₁ : Finset (Fin m → ZMod 2)}
    (hs₀ : ∀ y ∈ s₀, Fin.cons 0 y ∈ s) (hs₁ : ∀ y ∈ s₁, Fin.cons 1 y ∈ s) :
    #s₀ + #s₁ ≤ #s := by
  have hinj : ∀ b : ZMod 2,
      Function.Injective (@Fin.cons m (fun _ ↦ ZMod 2) b) := by
    intro b y₁ y₂ hEq
    have ht := congrArg Fin.tail hEq
    simpa [Fin.tail] using ht
  let emb₀ : (Fin m → ZMod 2) ↪ (Fin (m + 1) → ZMod 2) :=
    ⟨@Fin.cons m (fun _ ↦ ZMod 2) 0, hinj 0⟩
  let emb₁ : (Fin m → ZMod 2) ↪ (Fin (m + 1) → ZMod 2) :=
    ⟨@Fin.cons m (fun _ ↦ ZMod 2) 1, hinj 1⟩
  have hdisj : Disjoint (s₀.map emb₀) (s₁.map emb₁) := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rcases Finset.mem_map.mp hx₀ with ⟨y₀, _, rfl⟩
    rcases Finset.mem_map.mp hx₁ with ⟨y₁, _, hEq⟩
    have h0 := congrFun hEq 0
    simp [emb₀, emb₁] at h0
  have hsub : s₀.map emb₀ ∪ s₁.map emb₁ ⊆ s := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx₀ | hx₁
    · rcases Finset.mem_map.mp hx₀ with ⟨y, hy, rfl⟩
      exact hs₀ y hy
    · rcases Finset.mem_map.mp hx₁ with ⟨y, hy, rfl⟩
      exact hs₁ y hy
  calc #s₀ + #s₁
      = #(s₀.map emb₀) + #(s₁.map emb₁) := by simp
    _ = #(s₀.map emb₀ ∪ s₁.map emb₁) := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ #s := Finset.card_le_card hsub

private lemma gillottPsi_mul_two_pow_le_card_funcGoodFinset {δ : ℝ} (hδ₁ : δ < 1) :
    ∀ (m : ℕ) {L : ℝ} (_hL₀ : 0 ≤ L) (_hL₁ : L ≤ 1 / 16)
      (f : (Fin m → ZMod 2) → ℝ) (_hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1),
      gillottPsi δ ((∑ x : Fin m → ZMod 2, f x) / (2 : ℝ) ^ m) L * (2 : ℝ) ^ m ≤
        (#(gillottFuncGoodFinset δ L f) : ℝ)
  | 0, L, hL₀, hL₁, f, hf => by
    have huniv_zmod : (Finset.univ : Finset (Fin 0 → ZMod 2)) = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ _, fun x _ ↦ Subsingleton.elim x _⟩
    have hsum_f : (∑ x : Fin 0 → ZMod 2, f x) = f 0 := by
      rw [huniv_zmod, Finset.sum_singleton]
    rw [hsum_f, pow_zero, div_one, mul_one]
    by_cases hfδ : f 0 ≤ δ
    · rw [gillottPsi_eq_zero_of_le hδ₁ hfδ]
      exact Nat.cast_nonneg _
    · push Not at hfδ
      have hmem : (0 : Fin 0 → ZMod 2) ∈ gillottFuncGoodFinset δ L f := by
        rw [mem_gillottFuncGoodFinset_iff]
        refine ⟨0, by simp [hL₀], ?_⟩
        have huniv_bool : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i ↦ i.elim0} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_univ _, fun ω _ ↦ Subsingleton.elim ω _⟩
        have hshift : (0 : Fin 0 → ZMod 2) + boolToZModTwo (fun i ↦ i.elim0) = 0 :=
          Subsingleton.elim _ _
        have hprod : bernoulliWeight (0 : Fin 0 → unitInterval) (fun i ↦ i.elim0) = 1 := by
          simp [bernoulliWeight]
        unfold shiftedBernoulliSum
        rw [huniv_bool, Finset.sum_singleton, hprod, one_mul, hshift]
        exact hfδ
      have hcard : (1 : ℝ) ≤ (#(gillottFuncGoodFinset δ L f) : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr ⟨0, hmem⟩
      exact (gillottPsi_le_one hδ₁ (hf 0).2 (by linarith)).trans hcard
  | m + 1, L, hL₀, hL₁, f, hf => by
    let f₀ : (Fin m → ZMod 2) → ℝ := fun y ↦ f (Fin.cons 0 y)
    let f₁ : (Fin m → ZMod 2) → ℝ := fun y ↦ f (Fin.cons 1 y)
    let μ₀ : ℝ := (∑ y : Fin m → ZMod 2, f₀ y) / (2 : ℝ) ^ m
    let μ₁ : ℝ := (∑ y : Fin m → ZMod 2, f₁ y) / (2 : ℝ) ^ m
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hμ₀_le : μ₀ ≤ 1 := by
      dsimp [μ₀]
      rw [div_le_one hpow_pos]
      calc ∑ y : Fin m → ZMod 2, f₀ y
          ≤ ∑ _y : Fin m → ZMod 2, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ (hf (Fin.cons 0 y)).2
        _ = (2 : ℝ) ^ m := by simp
    have hμ₁_le : μ₁ ≤ 1 := by
      dsimp [μ₁]
      rw [div_le_one hpow_pos]
      calc ∑ y : Fin m → ZMod 2, f₁ y
          ≤ ∑ _y : Fin m → ZMod 2, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ (hf (Fin.cons 1 y)).2
        _ = (2 : ℝ) ^ m := by simp
    rcases gillottPsi_two_point hδ₁ hμ₀_le hμ₁_le hL₀ hL₁ with
      ⟨q₀, q₁, hq₀_nonneg, hq₀_le_one, hq₁_nonneg, hq₁_le_one, hq₀_sq, hq₁_sq, htwo⟩
    let g₀ : (Fin m → ZMod 2) → ℝ := fun y ↦ (1 - q₀) * f₀ y + q₀ * f₁ y
    let g₁ : (Fin m → ZMod 2) → ℝ := fun y ↦ (1 - q₁) * f₁ y + q₁ * f₀ y
    have hg₀_bounds : ∀ y, 0 ≤ g₀ y ∧ g₀ y ≤ 1 := fun y ↦ by
      have h0 := hf (Fin.cons 0 y)
      have h1 := hf (Fin.cons 1 y)
      dsimp [g₀, f₀, f₁]
      exact ⟨by nlinarith, by nlinarith⟩
    have hg₁_bounds : ∀ y, 0 ≤ g₁ y ∧ g₁ y ≤ 1 := fun y ↦ by
      have h0 := hf (Fin.cons 0 y)
      have h1 := hf (Fin.cons 1 y)
      dsimp [g₁, f₀, f₁]
      exact ⟨by nlinarith, by nlinarith⟩
    have hih₀ := gillottPsi_mul_two_pow_le_card_funcGoodFinset hδ₁ m
      (by linarith : 0 ≤ L - q₀ ^ 2) (by nlinarith : L - q₀ ^ 2 ≤ 1 / 16) g₀ hg₀_bounds
    have hih₁ := gillottPsi_mul_two_pow_le_card_funcGoodFinset hδ₁ m
      (by linarith : 0 ≤ L - q₁ ^ 2) (by nlinarith : L - q₁ ^ 2 ≤ 1 / 16) g₁ hg₁_bounds
    have havg_g₀ :
        (∑ y : Fin m → ZMod 2, g₀ y) / (2 : ℝ) ^ m = (1 - q₀) * μ₀ + q₀ * μ₁ := by
      dsimp [g₀, μ₀, μ₁]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div, mul_div_assoc,
        mul_div_assoc]
    have havg_g₁ :
        (∑ y : Fin m → ZMod 2, g₁ y) / (2 : ℝ) ^ m = (1 - q₁) * μ₁ + q₁ * μ₀ := by
      dsimp [g₁, μ₀, μ₁]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div, mul_div_assoc,
        mul_div_assoc]
    have havg_f :
        (∑ x : Fin (m + 1) → ZMod 2, f x) / (2 : ℝ) ^ (m + 1) = (μ₀ + μ₁) / 2 := by
      rw [sum_fin_succ_zmodTwo, pow_succ']
      dsimp [μ₀, μ₁, f₀, f₁]
      ring
    have hcons₀ : ∀ y ∈ gillottFuncGoodFinset δ (L - q₀ ^ 2) g₀,
        Fin.cons 0 y ∈ gillottFuncGoodFinset δ L f := by
      intro y hy
      rcases mem_gillottFuncGoodFinset_iff.mp hy with ⟨p, hp, hexp⟩
      let q₀_ui : unitInterval := ⟨q₀, hq₀_nonneg, hq₀_le_one⟩
      rw [mem_gillottFuncGoodFinset_iff]
      refine ⟨Fin.cons q₀_ui p, ?_, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, q₀_ui]
        linarith
      · rw [shiftedBernoulliSum_cons]
        simpa [q₀_ui, g₀, f₀, f₁] using hexp
    have hcons₁ : ∀ y ∈ gillottFuncGoodFinset δ (L - q₁ ^ 2) g₁,
        Fin.cons 1 y ∈ gillottFuncGoodFinset δ L f := by
      intro y hy
      rcases mem_gillottFuncGoodFinset_iff.mp hy with ⟨p, hp, hexp⟩
      let q₁_ui : unitInterval := ⟨q₁, hq₁_nonneg, hq₁_le_one⟩
      rw [mem_gillottFuncGoodFinset_iff]
      refine ⟨Fin.cons q₁_ui p, ?_, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, q₁_ui]
        linarith
      · rw [shiftedBernoulliSum_cons]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simpa [q₁_ui, h11, g₁, f₀, f₁] using hexp
    have hcard_le :
        (#(gillottFuncGoodFinset δ (L - q₀ ^ 2) g₀) : ℝ) +
          (#(gillottFuncGoodFinset δ (L - q₁ ^ 2) g₁) : ℝ) ≤
            (#(gillottFuncGoodFinset δ L f) : ℝ) := by
      exact_mod_cast card_cons_zero_one_le hcons₀ hcons₁
    rw [havg_f, pow_succ']
    rw [havg_g₀] at hih₀
    rw [havg_g₁] at hih₁
    calc gillottPsi δ ((μ₀ + μ₁) / 2) L * (2 * (2 : ℝ) ^ m)
        = (2 * gillottPsi δ ((μ₀ + μ₁) / 2) L) * (2 : ℝ) ^ m := by ring
      _ ≤ (gillottPsi δ ((1 - q₀) * μ₀ + q₀ * μ₁) (L - q₀ ^ 2) +
            gillottPsi δ ((1 - q₁) * μ₁ + q₁ * μ₀) (L - q₁ ^ 2)) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right htwo hpow_pos.le
      _ = gillottPsi δ ((1 - q₀) * μ₀ + q₀ * μ₁) (L - q₀ ^ 2) * (2 : ℝ) ^ m +
            gillottPsi δ ((1 - q₁) * μ₁ + q₁ * μ₀) (L - q₁ ^ 2) * (2 : ℝ) ^ m := by ring
      _ ≤ (#(gillottFuncGoodFinset δ (L - q₀ ^ 2) g₀) : ℝ) +
            (#(gillottFuncGoodFinset δ (L - q₁ ^ 2) g₁) : ℝ) := add_le_add hih₀ hih₁
      _ ≤ (#(gillottFuncGoodFinset δ L f) : ℝ) := hcard_le

private lemma gillottFuncGoodFinset_indicator_eq {m : ℕ} (K : ℝ)
    (F : Finset (Fin m → ZMod 2)) :
    gillottFuncGoodFinset (K ^ ((3 : ℝ) / 2)) K (fun x ↦ if x ∈ F then (1 : ℝ) else 0) =
      gillottGoodFinset K F := by
  ext x
  rw [mem_gillottFuncGoodFinset_iff, mem_gillottGoodFinset_iff]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  have hprob :
      (bernoulliProdMeasure p).real {ω : Fin m → Bool | x + boolToZModTwo ω ∈ F} =
        shiftedBernoulliSum p (fun z ↦ if z ∈ F then (1 : ℝ) else 0) x := by
    rw [bernoulliProdMeasure_real_apply, tsum_fintype]
    unfold shiftedBernoulliSum bernoulliWeight
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : x + boolToZModTwo ω ∈ F <;> simp [hω]
  rw [hprob]

private lemma card_gillottGoodFinset_fin_ge_of_le_one_sixteenth {m : ℕ} {K : ℝ}
    (hK₀ : 0 < K) (hK₁ : K ≤ 1 / 16) (F : Finset (Fin m → ZMod 2))
    (hF : (1 / 2 - K / 20) * (2 : ℝ) ^ m ≤ (#F : ℝ)) :
    (1 / 2 + K / 20) * (2 : ℝ) ^ m ≤ (#(gillottGoodFinset K F) : ℝ) := by
  let f : (Fin m → ZMod 2) → ℝ := fun x ↦ if x ∈ F then 1 else 0
  have hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦ by
    dsimp [f]
    split_ifs <;> norm_num
  have hsum_f : (∑ x : Fin m → ZMod 2, f x) = (#F : ℝ) := by
    dsimp [f]
    rw [Finset.sum_boole]
    have hfilt : Finset.univ.filter (· ∈ F) = F := by
      ext x
      simp
    rw [hfilt]
  have hδ₁ : K ^ ((3 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one hK₀.le (by linarith) (by norm_num)
  have hind := gillottPsi_mul_two_pow_le_card_funcGoodFinset hδ₁ m hK₀.le hK₁ f hf
  rw [hsum_f, gillottFuncGoodFinset_indicator_eq] at hind
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hF_le : (#F : ℝ) ≤ (2 : ℝ) ^ m := by
    have hle_nat : #F ≤ Fintype.card (Fin m → ZMod 2) := Finset.card_le_univ F
    have hcard_eq : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hcard_eq] at hle_nat
    exact_mod_cast hle_nat
  have hμ₀ : 1 / 2 - K / 20 ≤ (#F : ℝ) / (2 : ℝ) ^ m := (le_div_iff₀ hpow_pos).mpr hF
  have hμ₁ : (#F : ℝ) / (2 : ℝ) ^ m ≤ 1 := (div_le_one hpow_pos).mpr hF_le
  have hpsi := gillottPsi_target_ge hK₀ hK₁ hμ₀ hμ₁
  exact (mul_le_mul_of_nonneg_right hpsi hpow_pos.le).trans hind

private def reindexCube {α ι : Type*} (e : α ≃ ι) : (ι → ZMod 2) ≃ (α → ZMod 2) where
  toFun x a := x (e a)
  invFun y i := y (e.symm i)
  left_inv x := by ext i; simp
  right_inv y := by ext a; simp

private lemma card_gillottGoodFinset_le_map_reindexCube {α ι : Type*} [Fintype α] [Fintype ι]
    (e : α ≃ ι) (K : ℝ) (F : Finset (ι → ZMod 2)) :
    #(gillottGoodFinset K F) ≤
      #(gillottGoodFinset K (F.map (reindexCube e).toEmbedding)) := by
  suffices hsub :
      (gillottGoodFinset K F).map (reindexCube e).toEmbedding ⊆
        gillottGoodFinset K (F.map (reindexCube e).toEmbedding) by
    simpa using Finset.card_le_card hsub
  intro y hy
  rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
  rcases mem_gillottGoodFinset_iff.mp hx with ⟨p, hpK, hprob⟩
  rw [mem_gillottGoodFinset_iff]
  refine ⟨fun a ↦ p (e a), ?_, ?_⟩
  · rw [Equiv.sum_comp e fun i ↦ (p i : ℝ) ^ 2]
    exact hpK
  · let Ψ : (α → Bool) ≃ᵐ (ι → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
    have hmap_meas := map_piCongrLeft_bernoulliProdMeasure p e
    have hreal_eq :
        (bernoulliProdMeasure p).real {ω : ι → Bool | x + boolToZModTwo ω ∈ F} =
          (bernoulliProdMeasure (fun a ↦ p (e a))).real
            (Ψ ⁻¹' {ω : ι → Bool | x + boolToZModTwo ω ∈ F}) := by
      rw [← hmap_meas, measureReal_def, MeasurableEquiv.map_apply, measureReal_def]
    rw [hreal_eq] at hprob
    convert hprob using 2
    ext ω'
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hshift_eq :
        reindexCube e (x + boolToZModTwo (Ψ ω')) =
          reindexCube e x + boolToZModTwo ω' := by
      ext a
      have hΨa : Ψ ω' (e a) = ω' a := Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) e ω' a
      simp [reindexCube, boolToZModTwo_apply, hΨa]
    dsimp only [Equiv.coe_toEmbedding]
    rw [← hshift_eq]
    simp

private lemma card_gillottGoodFinset_reindexCube {α ι : Type*} [Fintype α] [Fintype ι]
    (e : α ≃ ι) (K : ℝ) (F : Finset (ι → ZMod 2)) :
    #(gillottGoodFinset K (F.map (reindexCube e).toEmbedding)) =
      #(gillottGoodFinset K F) := by
  refine le_antisymm ?_ (card_gillottGoodFinset_le_map_reindexCube e K F)
  have hle := card_gillottGoodFinset_le_map_reindexCube e.symm K
    (F.map (reindexCube e).toEmbedding)
  have hmap_inv :
      (F.map (reindexCube e).toEmbedding).map (reindexCube e.symm).toEmbedding = F := by
    ext x
    simp [reindexCube]
  rwa [hmap_inv] at hle

end PrivatePotentialInduction

/-! ### Main inhomogeneous Bernoulli concentration theorems -/

section MainConcentrationTheorems

/-- Quantitative inhomogeneous Bernoulli concentration on a finite Boolean cube `ι → ZMod 2`:
for `0 < K ≤ 1 / 16`, every subset `F` of cardinality at least
`(1 / 2 - K / 20) * 2 ^ |ι|` satisfies
`(1 / 2 + K / 20) * 2 ^ |ι| ≤ #(gillottGoodFinset K F)`. -/
theorem card_gillottGoodFinset_ge_of_le_one_sixteenth {ι : Type*} [Fintype ι] {K : ℝ}
    (hK₀ : 0 < K) (hK₁ : K ≤ 1 / 16) (F : Finset (ι → ZMod 2))
    (hF : (1 / 2 - K / 20) * (2 : ℝ) ^ Fintype.card ι ≤ (#F : ℝ)) :
    (1 / 2 + K / 20) * (2 : ℝ) ^ Fintype.card ι ≤ (#(gillottGoodFinset K F) : ℝ) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let F' : Finset (Fin (Fintype.card ι) → ZMod 2) := F.map (reindexCube e).toEmbedding
  have hcard_F' : (1 / 2 - K / 20) * (2 : ℝ) ^ Fintype.card ι ≤ (#F' : ℝ) := by
    simpa [F'] using hF
  have hfin := card_gillottGoodFinset_fin_ge_of_le_one_sixteenth hK₀ hK₁ F' hcard_F'
  rwa [card_gillottGoodFinset_reindexCube e K F] at hfin

/-- Uniform-measure form of inhomogeneous Bernoulli concentration on `ι → ZMod 2`: for
`0 < K ≤ 1 / 16`, if `(cubeUniformMeasure ι).real F ≥ 1 / 2 - K / 20`, then
`(cubeUniformMeasure ι).real (gillottGoodFinset K F) ≥ 1 / 2 + K / 20`. -/
theorem cubeUniformMeasure_gillottGoodFinset_ge_of_le_one_sixteenth {ι : Type*} [Fintype ι]
    {K : ℝ} (hK₀ : 0 < K) (hK₁ : K ≤ 1 / 16) (F : Finset (ι → ZMod 2))
    (hF : 1 / 2 - K / 20 ≤ (cubeUniformMeasure ι).real (F : Set (ι → ZMod 2))) :
    1 / 2 + K / 20 ≤
      (cubeUniformMeasure ι).real
        ((gillottGoodFinset K F : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [cubeUniformMeasure_real_coe, le_div_iff₀ hpow_pos] at hF ⊢
  exact card_gillottGoodFinset_ge_of_le_one_sixteenth hK₀ hK₁ F hF

/-- For every `0 < K ≤ 1 / 16`, there exists `η > 0` such that across all dimensions `m : ℕ`,
every `F : Finset (Fin m → ZMod 2)` with `(1 / 2 - η) * 2 ^ m ≤ #F` satisfies
`(1 / 2 + η) * 2 ^ m ≤ #(gillottGoodFinset K F)`. -/
theorem exists_eta_gillott_concentration {K : ℝ} (hK₀ : 0 < K) (hK₁ : K ≤ 1 / 16) :
    ∃ η > 0, ∀ (m : ℕ) (F : Finset (Fin m → ZMod 2)),
      (1 / 2 - η) * (2 : ℝ) ^ m ≤ (#F : ℝ) →
        (1 / 2 + η) * (2 : ℝ) ^ m ≤ (#(gillottGoodFinset K F) : ℝ) := by
  refine ⟨K / 20, by linarith, fun m F hF ↦ ?_⟩
  have hcard := card_gillottGoodFinset_ge_of_le_one_sixteenth hK₀ hK₁ F
    (by simpa [Fintype.card_fin] using hF)
  simpa [Fintype.card_fin] using hcard

/-- General finite-index concentration witness with `0 < η < 1 / 4`: for every `0 < K ≤ 1 / 16`,
there exists `η` with `0 < η < 1 / 4` such that on every finite index type `ι`, any
`F : Finset (ι → ZMod 2)` with `(1 / 2 - η) * 2 ^ |ι| ≤ #F` satisfies
`(1 / 2 + η) * 2 ^ |ι| ≤ #(gillottGoodFinset K F)`. -/
theorem exists_eta_lt_quarter_gillott_concentration_fintype {K : ℝ} (hK₀ : 0 < K)
    (hK₁ : K ≤ 1 / 16) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      ∀ {ι : Type*} [Fintype ι] (F : Finset (ι → ZMod 2)),
        (1 / 2 - η) * (2 : ℝ) ^ Fintype.card ι ≤ (#F : ℝ) →
          (1 / 2 + η) * (2 : ℝ) ^ Fintype.card ι ≤ (#(gillottGoodFinset K F) : ℝ) :=
  ⟨K / 20, by linarith, by linarith, fun F hF ↦
    card_gillottGoodFinset_ge_of_le_one_sixteenth hK₀ hK₁ F hF⟩

/-- Filter formulation of inhomogeneous Bernoulli concentration on `Fin m → ZMod 2`: for all
sufficiently small `K > 0`, there exists `η > 0` such that for every `m : ℕ` and
`F : Finset (Fin m → ZMod 2)` with `(1 / 2 - η) * 2 ^ m ≤ #F`, one has
`(1 / 2 + η) * 2 ^ m ≤ #(gillottGoodFinset K F)`. -/
theorem eventually_exists_eta_gillott_concentration :
    ∀ᶠ K : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∃ η > 0, ∀ (m : ℕ) (F : Finset (Fin m → ZMod 2)),
        (1 / 2 - η) * (2 : ℝ) ^ m ≤ (#F : ℝ) →
          (1 / 2 + η) * (2 : ℝ) ^ m ≤ (#(gillottGoodFinset K F) : ℝ) := by
  rw [Filter.Eventually, mem_nhdsWithin]
  refine ⟨Set.Iio (1 / 16 : ℝ), isOpen_Iio, by norm_num, ?_⟩
  intro K ⟨hK_lt, hK_pos⟩
  exact exists_eta_gillott_concentration hK_pos (le_of_lt hK_lt)

/-- Non-vacuity benchmark on `Fin 2 → ZMod 2`: at `K = 1 / 16`, the coordinate dictatorship
`F = {x | x 0 = 0}` has cardinality `#F = 2` (satisfying `(1 / 2 - K / 20) * 2 ^ 2 ≤ #F`) and
expands strictly under inhomogeneous Bernoulli shifts to the full cube
`gillottGoodFinset (1 / 16) F = Finset.univ` of cardinality `4`, whereas
`gillottGoodFinset (1 / 16) ∅ = ∅`. -/
theorem exists_dictatorship_gillottGoodFinset_witness :
    let F : Finset (Fin 2 → ZMod 2) := Finset.univ.filter (fun x ↦ x 0 = 0);
    #F = 2 ∧
      ((1 / 2 - (1 / 16 : ℝ) / 20) * (2 : ℝ) ^ 2 ≤ (#F : ℝ)) ∧
      gillottGoodFinset (1 / 16) F = Finset.univ ∧
      #(gillottGoodFinset (1 / 16) F) = 4 ∧
      gillottGoodFinset (1 / 16) (∅ : Finset (Fin 2 → ZMod 2)) = ∅ := by
  let F : Finset (Fin 2 → ZMod 2) := Finset.univ.filter (fun x ↦ x 0 = 0)
  have hcard_F : #F = 2 := by decide
  have hgood_univ : gillottGoodFinset (1 / 16) F = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_cases hx0 : x 0 = 0
    · exact subset_gillottGoodFinset_of_nonneg_of_lt_one (by norm_num) (by norm_num) F
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩)
    · have hor : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have hx1 : x 0 = 1 := (hor (x 0)).resolve_left hx0
      rw [mem_gillottGoodFinset_iff]
      let p : Fin 2 → unitInterval :=
        Fin.cons ⟨1 / 4, by norm_num, by norm_num⟩ (fun _ ↦ 0)
      refine ⟨p, ?_, ?_⟩
      · rw [Fin.sum_univ_two]
        norm_num [p]
      · have hevent :
            {ω : Fin 2 → Bool | x + boolToZModTwo ω ∈ F} = {ω : Fin 2 → Bool | ω 0 = true} := by
          ext ω
          simp only [Set.mem_ofPred_eq, F, Finset.mem_filter, Finset.mem_univ, true_and,
            Pi.add_apply, hx1, boolToZModTwo_apply]
          cases ω 0 <;> decide
        rw [hevent, bernoulliProdMeasure_real_eval_true]
        have hrpow : ((1 / 16 : ℝ) ^ ((3 : ℝ) / 2)) = 1 / 64 := by
          have h16 : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h16, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [hrpow]
        norm_num [p]
  refine ⟨hcard_F, ?_, hgood_univ, ?_, gillottGoodFinset_empty (by norm_num)⟩
  · rw [hcard_F]
    norm_num
  · rw [hgood_univ, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num

end MainConcentrationTheorems

end Papers.arxiv_2609_18870
